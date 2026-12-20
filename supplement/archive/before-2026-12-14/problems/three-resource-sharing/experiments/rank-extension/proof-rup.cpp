// Checks the propositional RUP layer. Lines marked 'a' are externally verified
// premises; this kernel cannot certify their theory or input provenance.
// Input: a/r/d followed by signed literals and a terminating zero, one clause
// per line. Deletions are ignored: all verified consequences remain available.
// Success requires a verified "r 0". Compile with c++ -O2 -std=c++17.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

class Kernel {
    using Clause = std::vector<int>;
    std::vector<Clause> clauses;
    std::vector<std::vector<size_t>> watches;
    std::vector<signed char> assigned{0};
    std::vector<int> trail;
    size_t head = 0;
    bool inconsistent = false;

    static size_t index(int l) {
        return 2 * static_cast<size_t>(std::abs(l)) + (l < 0);
    }
    int value(int l) const {
        return l > 0 ? assigned[l] : -assigned[-l];
    }
    bool enqueue(int l) {
        if (value(l) != 0) return value(l) > 0;
        assigned[std::abs(l)] = l > 0 ? 1 : -1;
        trail.push_back(l);
        return true;
    }
    bool propagate() {
        while (head < trail.size()) {
            const int falsified = -trail[head++];
            auto& bucket = watches[index(falsified)];
            size_t pos = 0;
            while (pos < bucket.size()) {
                const size_t id = bucket[pos];
                Clause& c = clauses[id];
                if (c[1] != falsified) std::swap(c[0], c[1]);
                if (c[1] != falsified) throw std::logic_error("invalid watch");
                if (value(c[0]) > 0) { ++pos; continue; }

                size_t alternative = 2;
                while (alternative < c.size() && value(c[alternative]) < 0)
                    ++alternative;
                if (alternative == c.size()) {
                    if (!enqueue(c[0])) return false;
                    ++pos;
                } else {
                    std::swap(c[1], c[alternative]);
                    watches[index(c[1])].push_back(id);
                    bucket[pos] = bucket.back();
                    bucket.pop_back();
                }
            }
        }
        return true;
    }
public:
    void prepare(int max_var) {
        if (static_cast<size_t>(max_var) >= assigned.size()) {
            assigned.resize(static_cast<size_t>(max_var) + 1);
            watches.resize(assigned.size() * 2);
        }
    }
    bool rup(const Clause& clause) {
        if (inconsistent) return true;
        const size_t root = trail.size();
        bool consistent = true;
        for (int l : clause) {
            if (!enqueue(-l)) { consistent = false; break; }
        }
        if (consistent) consistent = propagate();
        while (trail.size() > root) {
            assigned[std::abs(trail.back())] = 0;
            trail.pop_back();
        }
        head = root;
        return !consistent;
    }
    void add(Clause clause) {
        if (inconsistent) return;
        // At permanent root, remove falsified literals and discard satisfied
        // clauses. Root assignments are sound unit consequences, never undone.
        for (int l : clause) if (value(l) > 0) return;
        clause.erase(std::remove_if(clause.begin(), clause.end(),
                                    [&](int l) { return value(l) < 0; }), clause.end());
        if (clause.empty()) { inconsistent = true; return; }
        if (clause.size() == 1) {
            inconsistent = !enqueue(clause.front()) || !propagate();
            return;
        }
        for (size_t i = 0; i < 2; ++i) watches[index(clause[i])].push_back(clauses.size());
        clauses.push_back(std::move(clause));
    }
};

static int check(std::istream& input) {
    Kernel kernel;
    std::string line;
    size_t line_no = 0, assumptions = 0, derived = 0;
    bool empty_proved = false;
    while (std::getline(input, line)) {
        ++line_no;
        std::istringstream words(line);
        std::string action;
        if (!(words >> action)) continue;
        if (action != "a" && action != "r" && action != "d")
            throw std::runtime_error("unknown action at " + std::to_string(line_no));
        std::vector<int> clause;
        int max_var = 0;
        std::string token;
        bool end = false;
        while (words >> token) {
            int literal = 0;
            auto parsed = std::from_chars(token.data(), token.data() + token.size(), literal);
            if (end || parsed.ec != std::errc() || parsed.ptr != token.data() + token.size()
                || literal == std::numeric_limits<int>::min())
                throw std::runtime_error("invalid literal at " + std::to_string(line_no));
            if (literal == 0) { end = true; continue; }
            clause.push_back(literal);
            max_var = std::max(max_var, std::abs(literal));
        }
        if (!end) throw std::runtime_error("missing terminator at " + std::to_string(line_no));
        if (action == "d") continue;
        std::sort(clause.begin(), clause.end(), [](int a, int b) {
            return std::abs(a) != std::abs(b) ? std::abs(a) < std::abs(b) : a < b;
        });
        clause.erase(std::unique(clause.begin(), clause.end()), clause.end());
        const bool tautology = std::adjacent_find(clause.begin(), clause.end(),
                [](int a, int b) { return a == -b; }) != clause.end();
        if (action == "a") ++assumptions; else ++derived;
        if (tautology) continue;
        kernel.prepare(max_var);
        if (action == "r") {
            if (!kernel.rup(clause))
                throw std::runtime_error("RUP failed at input line " + std::to_string(line_no));
            if (clause.empty()) empty_proved = true;
        }
        kernel.add(std::move(clause));
    }
    if (input.bad()) throw std::runtime_error("input read failed");
    if (!empty_proved) throw std::runtime_error("missing certified empty RUP clause");
    std::cout << "PASS: " << assumptions << " externally checked premises, "
              << derived << " RUP clauses; certified empty clause.\n";
    return 0;
}

int main(int argc, char** argv) {
    try {
        if (argc == 1) return check(std::cin);
        if (argc != 2) throw std::runtime_error("usage: proof-rup [trace-file]");
        std::ifstream in(argv[1]);
        if (!in) throw std::runtime_error("unable to open input");
        return check(in);
    } catch (const std::exception& e) {
        std::cerr << "FAIL: " << e.what() << '\n';
        return 1;
    }
}
