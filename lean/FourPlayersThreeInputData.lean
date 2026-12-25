import FourPlayersThreeInputs
import Mathlib.Data.Fin.VecNotation

/-!
Input group records transcribed mechanically from the original Python
catalogue. Each record identifies its mathematical condition and the exact
literal numbers used in the original derivation.
-/

namespace Ponds.FourPlayersThree

open Certificates

private def inputPart0 : List InputGroup := [
  .truth,
  .reward true 2,
  .reward false 3,
  .order 0 1 4,
  .order 0 2 5,
  .order 0 3 6
]

private def inputPart1 : List InputGroup := [
  .order 1 2 7,
  .order 1 3 8,
  .order 2 3 9,
  .growth 0 1 1 10,
  .growth 0 1 2 11,
  .growth 0 1 3 12
]

private def inputPart2 : List InputGroup := [
  .contraction 0 1 1 2 13 14 16 17 15 18 19,
  .contraction 0 1 1 3 20 21 23 24 22 25 26,
  .contraction 0 1 2 3 27 28 30 31 29 32 33,
  .growth 0 2 0 34,
  .growth 0 2 2 35,
  .growth 0 2 3 36
]

private def inputPart3 : List InputGroup := [
  .contraction 0 2 0 2 37 38 40 41 39 42 43,
  .contraction 0 2 0 3 44 45 47 48 46 49 50,
  .contraction 0 2 2 3 51 52 54 55 53 56 57,
  .growth 0 3 2 58,
  .growth 0 3 3 59,
  .contraction 0 3 2 3 60 61 63 64 62 65 66
]

private def inputPart4 : List InputGroup := [
  .growth 0 4 0 67,
  .growth 0 4 1 68,
  .growth 0 4 3 69,
  .contraction 0 4 0 1 70 71 73 74 72 75 76,
  .contraction 0 4 0 3 77 78 80 81 79 82 83,
  .contraction 0 4 1 3 84 85 87 88 86 89 90
]

private def inputPart5 : List InputGroup := [
  .growth 0 5 1 91,
  .growth 0 5 3 92,
  .contraction 0 5 1 3 93 94 96 97 95 98 99,
  .growth 0 6 0 100,
  .growth 0 6 3 101,
  .contraction 0 6 0 3 102 103 105 106 104 107 108
]

private def inputPart6 : List InputGroup := [
  .growth 0 7 3 109,
  .growth 0 8 0 110,
  .growth 0 8 1 111,
  .growth 0 8 2 112,
  .contraction 0 8 0 1 113 114 116 117 115 118 119,
  .contraction 0 8 0 2 120 121 123 124 122 125 126
]

private def inputPart7 : List InputGroup := [
  .contraction 0 8 1 2 127 128 130 131 129 132 133,
  .growth 0 9 1 134,
  .growth 0 9 2 135,
  .contraction 0 9 1 2 136 137 139 140 138 141 142,
  .growth 0 10 0 143,
  .growth 0 10 2 144
]

private def inputPart8 : List InputGroup := [
  .contraction 0 10 0 2 145 146 148 149 147 150 151,
  .growth 0 11 2 152,
  .growth 0 12 0 153,
  .growth 0 12 1 154,
  .contraction 0 12 0 1 155 156 158 159 157 160 161,
  .growth 0 13 1 162
]

private def inputPart9 : List InputGroup := [
  .growth 0 14 0 163,
  .growth 1 1 1 164,
  .growth 1 1 2 165,
  .growth 1 1 3 166,
  .contraction 1 1 1 2 167 168 170 171 169 172 173,
  .contraction 1 1 1 3 174 175 177 178 176 179 180
]

private def inputPart10 : List InputGroup := [
  .contraction 1 1 2 3 181 182 184 185 183 186 187,
  .growth 1 2 0 188,
  .growth 1 2 2 189,
  .growth 1 2 3 190,
  .contraction 1 2 0 2 191 192 194 195 193 196 197,
  .contraction 1 2 0 3 198 199 201 202 200 203 204
]

private def inputPart11 : List InputGroup := [
  .contraction 1 2 2 3 205 206 208 209 207 210 211,
  .growth 1 3 2 212,
  .growth 1 3 3 213,
  .contraction 1 3 2 3 214 215 217 218 216 219 220,
  .growth 1 4 0 221,
  .growth 1 4 1 222
]

private def inputPart12 : List InputGroup := [
  .growth 1 4 3 223,
  .contraction 1 4 0 1 224 225 227 228 226 229 230,
  .contraction 1 4 0 3 231 232 234 235 233 236 237,
  .contraction 1 4 1 3 238 239 241 242 240 243 244,
  .growth 1 5 1 245,
  .growth 1 5 3 246
]

private def inputPart13 : List InputGroup := [
  .contraction 1 5 1 3 247 248 250 251 249 252 253,
  .growth 1 6 0 254,
  .growth 1 6 3 255,
  .contraction 1 6 0 3 256 257 259 260 258 261 262,
  .growth 1 7 3 263,
  .growth 1 8 0 264
]

private def inputPart14 : List InputGroup := [
  .growth 1 8 1 265,
  .growth 1 8 2 266,
  .contraction 1 8 0 1 267 268 270 271 269 272 273,
  .contraction 1 8 0 2 274 275 277 278 276 279 280,
  .contraction 1 8 1 2 281 282 284 285 283 286 287,
  .growth 1 9 1 288
]

private def inputPart15 : List InputGroup := [
  .growth 1 9 2 289,
  .contraction 1 9 1 2 290 291 293 294 292 295 296,
  .growth 1 10 0 297,
  .growth 1 10 2 298,
  .contraction 1 10 0 2 299 300 302 303 301 304 305,
  .growth 1 11 2 306
]

private def inputPart16 : List InputGroup := [
  .growth 1 12 0 307,
  .growth 1 12 1 308,
  .contraction 1 12 0 1 309 310 312 313 311 314 315,
  .growth 1 13 1 316,
  .growth 1 14 0 317,
  .growth 2 1 1 318
]

private def inputPart17 : List InputGroup := [
  .growth 2 1 2 319,
  .growth 2 1 3 320,
  .contraction 2 1 1 2 321 322 324 325 323 326 327,
  .contraction 2 1 1 3 328 329 331 332 330 333 334,
  .contraction 2 1 2 3 335 336 338 339 337 340 341,
  .growth 2 2 0 342
]

private def inputPart18 : List InputGroup := [
  .growth 2 2 2 343,
  .growth 2 2 3 344,
  .contraction 2 2 0 2 345 346 348 349 347 350 351,
  .contraction 2 2 0 3 352 353 355 356 354 357 358,
  .contraction 2 2 2 3 359 360 362 363 361 364 365,
  .growth 2 3 2 366
]

private def inputPart19 : List InputGroup := [
  .growth 2 3 3 367,
  .contraction 2 3 2 3 368 369 371 372 370 373 374,
  .growth 2 4 0 375,
  .growth 2 4 1 376,
  .growth 2 4 3 377,
  .contraction 2 4 0 1 378 379 381 382 380 383 384
]

private def inputPart20 : List InputGroup := [
  .contraction 2 4 0 3 385 386 388 389 387 390 391,
  .contraction 2 4 1 3 392 393 395 396 394 397 398,
  .growth 2 5 1 399,
  .growth 2 5 3 400,
  .contraction 2 5 1 3 401 402 404 405 403 406 407,
  .growth 2 6 0 408
]

private def inputPart21 : List InputGroup := [
  .growth 2 6 3 409,
  .contraction 2 6 0 3 410 411 413 414 412 415 416,
  .growth 2 7 3 417,
  .growth 2 8 0 418,
  .growth 2 8 1 419,
  .growth 2 8 2 420
]

private def inputPart22 : List InputGroup := [
  .contraction 2 8 0 1 421 422 424 425 423 426 427,
  .contraction 2 8 0 2 428 429 431 432 430 433 434,
  .contraction 2 8 1 2 435 436 438 439 437 440 441,
  .growth 2 9 1 442,
  .growth 2 9 2 443,
  .contraction 2 9 1 2 444 445 447 448 446 449 450
]

private def inputPart23 : List InputGroup := [
  .growth 2 10 0 451,
  .growth 2 10 2 452,
  .contraction 2 10 0 2 453 454 456 457 455 458 459,
  .growth 2 11 2 460,
  .growth 2 12 0 461,
  .growth 2 12 1 462
]

private def inputPart24 : List InputGroup := [
  .contraction 2 12 0 1 463 464 466 467 465 468 469,
  .growth 2 13 1 470,
  .growth 2 14 0 471,
  .profile ![0, 0, 0, 0] [⟨0, 1, 472⟩, ⟨0, 2, 473⟩, ⟨1, 1, 474⟩, ⟨1, 2, 475⟩, ⟨2, 1, 476⟩, ⟨2, 2, 477⟩, ⟨3, 1, 478⟩, ⟨3, 2, 479⟩] 480,
  .profile ![0, 0, 0, 1] [⟨0, 1, 481⟩, ⟨0, 2, 482⟩, ⟨1, 1, 483⟩, ⟨1, 2, 484⟩, ⟨2, 1, 485⟩, ⟨2, 2, 486⟩, ⟨3, 0, 487⟩, ⟨3, 2, 3⟩] 488,
  .profile ![0, 0, 0, 2] [⟨0, 1, 489⟩, ⟨0, 2, 490⟩, ⟨1, 1, 491⟩, ⟨1, 2, 492⟩, ⟨2, 1, 493⟩, ⟨2, 2, 494⟩, ⟨3, 0, 495⟩, ⟨3, 1, 496⟩] 497
]

private def inputPart25 : List InputGroup := [
  .profile ![0, 0, 1, 0] [⟨0, 1, 498⟩, ⟨0, 2, 499⟩, ⟨1, 1, 500⟩, ⟨1, 2, 501⟩, ⟨2, 0, 502⟩, ⟨2, 2, 3⟩, ⟨3, 1, 503⟩, ⟨3, 2, 504⟩] 505,
  .profile ![0, 0, 1, 1] [⟨0, 1, 506⟩, ⟨0, 2, 507⟩, ⟨1, 1, 508⟩, ⟨1, 2, 509⟩, ⟨2, 0, 510⟩, ⟨2, 2, 511⟩, ⟨3, 0, 512⟩, ⟨3, 2, 513⟩] 514,
  .profile ![0, 0, 1, 2] [⟨0, 1, 515⟩, ⟨0, 2, 516⟩, ⟨1, 1, 517⟩, ⟨1, 2, 518⟩, ⟨2, 0, 519⟩, ⟨2, 2, 520⟩, ⟨3, 0, 521⟩, ⟨3, 1, 522⟩] 523,
  .profile ![0, 0, 2, 0] [⟨0, 1, 524⟩, ⟨0, 2, 525⟩, ⟨1, 1, 526⟩, ⟨1, 2, 527⟩, ⟨2, 0, 528⟩, ⟨2, 1, 496⟩, ⟨3, 1, 529⟩, ⟨3, 2, 530⟩] 531,
  .profile ![0, 0, 2, 1] [⟨0, 1, 532⟩, ⟨0, 2, 533⟩, ⟨1, 1, 534⟩, ⟨1, 2, 535⟩, ⟨2, 0, 536⟩, ⟨2, 1, 537⟩, ⟨3, 0, 538⟩, ⟨3, 2, 539⟩] 540,
  .profile ![0, 0, 2, 2] [⟨0, 1, 541⟩, ⟨0, 2, 542⟩, ⟨1, 1, 543⟩, ⟨1, 2, 544⟩, ⟨2, 0, 545⟩, ⟨2, 1, 546⟩, ⟨3, 0, 547⟩, ⟨3, 1, 548⟩] 549
]

private def inputPart26 : List InputGroup := [
  .profile ![0, 1, 0, 0] [⟨0, 1, 550⟩, ⟨0, 2, 551⟩, ⟨1, 0, 552⟩, ⟨1, 2, 3⟩, ⟨2, 1, 553⟩, ⟨2, 2, 554⟩, ⟨3, 1, 555⟩, ⟨3, 2, 556⟩] 557,
  .profile ![0, 1, 0, 1] [⟨0, 1, 558⟩, ⟨0, 2, 559⟩, ⟨1, 0, 560⟩, ⟨1, 2, 561⟩, ⟨2, 1, 562⟩, ⟨2, 2, 563⟩, ⟨3, 0, 564⟩, ⟨3, 2, 565⟩] 566,
  .profile ![0, 1, 0, 2] [⟨0, 1, 567⟩, ⟨0, 2, 568⟩, ⟨1, 0, 569⟩, ⟨1, 2, 570⟩, ⟨2, 1, 571⟩, ⟨2, 2, 572⟩, ⟨3, 0, 573⟩, ⟨3, 1, 574⟩] 575,
  .profile ![0, 1, 1, 0] [⟨0, 1, 576⟩, ⟨0, 2, 577⟩, ⟨1, 0, 578⟩, ⟨1, 2, 579⟩, ⟨2, 0, 580⟩, ⟨2, 2, 581⟩, ⟨3, 1, 582⟩, ⟨3, 2, 583⟩] 584,
  .profile ![0, 1, 1, 1] [⟨0, 1, 585⟩, ⟨0, 2, 586⟩, ⟨1, 0, 587⟩, ⟨1, 2, 588⟩, ⟨2, 0, 589⟩, ⟨2, 2, 590⟩, ⟨3, 0, 591⟩, ⟨3, 2, 592⟩] 593,
  .profile ![0, 1, 1, 2] [⟨0, 1, 594⟩, ⟨0, 2, 595⟩, ⟨1, 0, 596⟩, ⟨1, 2, 597⟩, ⟨2, 0, 598⟩, ⟨2, 2, 599⟩, ⟨3, 0, 600⟩, ⟨3, 1, 601⟩] 602
]

private def inputPart27 : List InputGroup := [
  .profile ![0, 1, 2, 0] [⟨0, 1, 603⟩, ⟨0, 2, 604⟩, ⟨1, 0, 605⟩, ⟨1, 2, 606⟩, ⟨2, 0, 607⟩, ⟨2, 1, 608⟩, ⟨3, 1, 609⟩, ⟨3, 2, 610⟩] 611,
  .profile ![0, 1, 2, 1] [⟨0, 1, 612⟩, ⟨0, 2, 613⟩, ⟨1, 0, 614⟩, ⟨1, 2, 615⟩, ⟨2, 0, 616⟩, ⟨2, 1, 617⟩, ⟨3, 0, 618⟩, ⟨3, 2, 619⟩] 620,
  .profile ![0, 1, 2, 2] [⟨0, 1, 621⟩, ⟨0, 2, 622⟩, ⟨1, 0, 623⟩, ⟨1, 2, 624⟩, ⟨2, 0, 625⟩, ⟨2, 1, 626⟩, ⟨3, 0, 627⟩, ⟨3, 1, 628⟩] 629,
  .profile ![0, 2, 0, 0] [⟨0, 1, 630⟩, ⟨0, 2, 631⟩, ⟨1, 0, 632⟩, ⟨1, 1, 496⟩, ⟨2, 1, 633⟩, ⟨2, 2, 634⟩, ⟨3, 1, 635⟩, ⟨3, 2, 636⟩] 637,
  .profile ![0, 2, 0, 1] [⟨0, 1, 638⟩, ⟨0, 2, 639⟩, ⟨1, 0, 640⟩, ⟨1, 1, 641⟩, ⟨2, 1, 642⟩, ⟨2, 2, 643⟩, ⟨3, 0, 644⟩, ⟨3, 2, 645⟩] 646,
  .profile ![0, 2, 0, 2] [⟨0, 1, 647⟩, ⟨0, 2, 648⟩, ⟨1, 0, 649⟩, ⟨1, 1, 650⟩, ⟨2, 1, 651⟩, ⟨2, 2, 652⟩, ⟨3, 0, 653⟩, ⟨3, 1, 654⟩] 655
]

private def inputPart28 : List InputGroup := [
  .profile ![0, 2, 1, 0] [⟨0, 1, 656⟩, ⟨0, 2, 657⟩, ⟨1, 0, 658⟩, ⟨1, 1, 659⟩, ⟨2, 0, 660⟩, ⟨2, 2, 661⟩, ⟨3, 1, 662⟩, ⟨3, 2, 663⟩] 664,
  .profile ![0, 2, 1, 1] [⟨0, 1, 665⟩, ⟨0, 2, 666⟩, ⟨1, 0, 667⟩, ⟨1, 1, 668⟩, ⟨2, 0, 669⟩, ⟨2, 2, 670⟩, ⟨3, 0, 671⟩, ⟨3, 2, 672⟩] 673,
  .profile ![0, 2, 1, 2] [⟨0, 1, 674⟩, ⟨0, 2, 675⟩, ⟨1, 0, 676⟩, ⟨1, 1, 677⟩, ⟨2, 0, 678⟩, ⟨2, 2, 679⟩, ⟨3, 0, 680⟩, ⟨3, 1, 681⟩] 682,
  .profile ![0, 2, 2, 0] [⟨0, 1, 683⟩, ⟨0, 2, 684⟩, ⟨1, 0, 685⟩, ⟨1, 1, 686⟩, ⟨2, 0, 687⟩, ⟨2, 1, 688⟩, ⟨3, 1, 689⟩, ⟨3, 2, 690⟩] 691,
  .profile ![0, 2, 2, 1] [⟨0, 1, 692⟩, ⟨0, 2, 693⟩, ⟨1, 0, 694⟩, ⟨1, 1, 695⟩, ⟨2, 0, 696⟩, ⟨2, 1, 697⟩, ⟨3, 0, 698⟩, ⟨3, 2, 699⟩] 700,
  .profile ![0, 2, 2, 2] [⟨0, 1, 2⟩, ⟨0, 2, 701⟩, ⟨1, 0, 702⟩, ⟨1, 1, 703⟩, ⟨2, 0, 704⟩, ⟨2, 1, 705⟩, ⟨3, 0, 706⟩, ⟨3, 1, 707⟩] 708
]

private def inputPart29 : List InputGroup := [
  .profile ![1, 0, 0, 0] [⟨0, 0, 709⟩, ⟨0, 2, 3⟩, ⟨1, 1, 710⟩, ⟨1, 2, 711⟩, ⟨2, 1, 712⟩, ⟨2, 2, 713⟩, ⟨3, 1, 714⟩, ⟨3, 2, 715⟩] 716,
  .profile ![1, 0, 0, 1] [⟨0, 0, 717⟩, ⟨0, 2, 718⟩, ⟨1, 1, 719⟩, ⟨1, 2, 720⟩, ⟨2, 1, 721⟩, ⟨2, 2, 722⟩, ⟨3, 0, 723⟩, ⟨3, 2, 724⟩] 725,
  .profile ![1, 0, 0, 2] [⟨0, 0, 726⟩, ⟨0, 2, 727⟩, ⟨1, 1, 728⟩, ⟨1, 2, 729⟩, ⟨2, 1, 730⟩, ⟨2, 2, 731⟩, ⟨3, 0, 732⟩, ⟨3, 1, 733⟩] 734,
  .profile ![1, 0, 1, 0] [⟨0, 0, 735⟩, ⟨0, 2, 736⟩, ⟨1, 1, 737⟩, ⟨1, 2, 738⟩, ⟨2, 0, 739⟩, ⟨2, 2, 740⟩, ⟨3, 1, 741⟩, ⟨3, 2, 742⟩] 743,
  .profile ![1, 0, 1, 1] [⟨0, 0, 744⟩, ⟨0, 2, 745⟩, ⟨1, 1, 746⟩, ⟨1, 2, 586⟩, ⟨2, 0, 747⟩, ⟨2, 2, 748⟩, ⟨3, 0, 749⟩, ⟨3, 2, 750⟩] 751,
  .profile ![1, 0, 1, 2] [⟨0, 0, 752⟩, ⟨0, 2, 753⟩, ⟨1, 1, 754⟩, ⟨1, 2, 755⟩, ⟨2, 0, 756⟩, ⟨2, 2, 757⟩, ⟨3, 0, 758⟩, ⟨3, 1, 759⟩] 760
]

private def inputPart30 : List InputGroup := [
  .profile ![1, 0, 2, 0] [⟨0, 0, 761⟩, ⟨0, 2, 762⟩, ⟨1, 1, 763⟩, ⟨1, 2, 764⟩, ⟨2, 0, 765⟩, ⟨2, 1, 766⟩, ⟨3, 1, 767⟩, ⟨3, 2, 768⟩] 769,
  .profile ![1, 0, 2, 1] [⟨0, 0, 770⟩, ⟨0, 2, 771⟩, ⟨1, 1, 772⟩, ⟨1, 2, 773⟩, ⟨2, 0, 774⟩, ⟨2, 1, 775⟩, ⟨3, 0, 776⟩, ⟨3, 2, 777⟩] 778,
  .profile ![1, 0, 2, 2] [⟨0, 0, 779⟩, ⟨0, 2, 780⟩, ⟨1, 1, 781⟩, ⟨1, 2, 782⟩, ⟨2, 0, 783⟩, ⟨2, 1, 784⟩, ⟨3, 0, 785⟩, ⟨3, 1, 786⟩] 787,
  .profile ![1, 1, 0, 0] [⟨0, 0, 788⟩, ⟨0, 2, 789⟩, ⟨1, 0, 790⟩, ⟨1, 2, 791⟩, ⟨2, 1, 792⟩, ⟨2, 2, 793⟩, ⟨3, 1, 794⟩, ⟨3, 2, 795⟩] 796,
  .profile ![1, 1, 0, 1] [⟨0, 0, 797⟩, ⟨0, 2, 798⟩, ⟨1, 0, 799⟩, ⟨1, 2, 800⟩, ⟨2, 1, 801⟩, ⟨2, 2, 586⟩, ⟨3, 0, 802⟩, ⟨3, 2, 803⟩] 804,
  .profile ![1, 1, 0, 2] [⟨0, 0, 805⟩, ⟨0, 2, 806⟩, ⟨1, 0, 807⟩, ⟨1, 2, 808⟩, ⟨2, 1, 809⟩, ⟨2, 2, 810⟩, ⟨3, 0, 811⟩, ⟨3, 1, 812⟩] 813
]

private def inputPart31 : List InputGroup := [
  .profile ![1, 1, 1, 0] [⟨0, 0, 814⟩, ⟨0, 2, 815⟩, ⟨1, 0, 816⟩, ⟨1, 2, 817⟩, ⟨2, 0, 818⟩, ⟨2, 2, 819⟩, ⟨3, 1, 820⟩, ⟨3, 2, 586⟩] 821,
  .profile ![1, 1, 1, 1] [⟨0, 0, 822⟩, ⟨0, 2, 823⟩, ⟨1, 0, 824⟩, ⟨1, 2, 825⟩, ⟨2, 0, 826⟩, ⟨2, 2, 827⟩, ⟨3, 0, 828⟩, ⟨3, 2, 829⟩] 830,
  .profile ![1, 1, 1, 2] [⟨0, 0, 831⟩, ⟨0, 2, 832⟩, ⟨1, 0, 833⟩, ⟨1, 2, 834⟩, ⟨2, 0, 835⟩, ⟨2, 2, 836⟩, ⟨3, 0, 837⟩, ⟨3, 1, 838⟩] 839,
  .profile ![1, 1, 2, 0] [⟨0, 0, 840⟩, ⟨0, 2, 841⟩, ⟨1, 0, 842⟩, ⟨1, 2, 843⟩, ⟨2, 0, 844⟩, ⟨2, 1, 845⟩, ⟨3, 1, 846⟩, ⟨3, 2, 847⟩] 848,
  .profile ![1, 1, 2, 1] [⟨0, 0, 849⟩, ⟨0, 2, 850⟩, ⟨1, 0, 851⟩, ⟨1, 2, 852⟩, ⟨2, 0, 837⟩, ⟨2, 1, 853⟩, ⟨3, 0, 854⟩, ⟨3, 2, 855⟩] 856,
  .profile ![1, 1, 2, 2] [⟨0, 0, 857⟩, ⟨0, 2, 858⟩, ⟨1, 0, 859⟩, ⟨1, 2, 860⟩, ⟨2, 0, 861⟩, ⟨2, 1, 862⟩, ⟨3, 0, 863⟩, ⟨3, 1, 864⟩] 865
]

private def inputPart32 : List InputGroup := [
  .profile ![1, 2, 0, 0] [⟨0, 0, 866⟩, ⟨0, 2, 867⟩, ⟨1, 0, 868⟩, ⟨1, 1, 869⟩, ⟨2, 1, 870⟩, ⟨2, 2, 871⟩, ⟨3, 1, 872⟩, ⟨3, 2, 873⟩] 874,
  .profile ![1, 2, 0, 1] [⟨0, 0, 875⟩, ⟨0, 2, 876⟩, ⟨1, 0, 877⟩, ⟨1, 1, 878⟩, ⟨2, 1, 879⟩, ⟨2, 2, 880⟩, ⟨3, 0, 881⟩, ⟨3, 2, 882⟩] 883,
  .profile ![1, 2, 0, 2] [⟨0, 0, 884⟩, ⟨0, 2, 885⟩, ⟨1, 0, 886⟩, ⟨1, 1, 887⟩, ⟨2, 1, 888⟩, ⟨2, 2, 889⟩, ⟨3, 0, 890⟩, ⟨3, 1, 891⟩] 892,
  .profile ![1, 2, 1, 0] [⟨0, 0, 893⟩, ⟨0, 2, 894⟩, ⟨1, 0, 895⟩, ⟨1, 1, 896⟩, ⟨2, 0, 897⟩, ⟨2, 2, 898⟩, ⟨3, 1, 899⟩, ⟨3, 2, 900⟩] 901,
  .profile ![1, 2, 1, 1] [⟨0, 0, 902⟩, ⟨0, 2, 903⟩, ⟨1, 0, 837⟩, ⟨1, 1, 904⟩, ⟨2, 0, 905⟩, ⟨2, 2, 906⟩, ⟨3, 0, 907⟩, ⟨3, 2, 908⟩] 909,
  .profile ![1, 2, 1, 2] [⟨0, 0, 910⟩, ⟨0, 2, 911⟩, ⟨1, 0, 912⟩, ⟨1, 1, 913⟩, ⟨2, 0, 914⟩, ⟨2, 2, 915⟩, ⟨3, 0, 916⟩, ⟨3, 1, 917⟩] 918
]

private def inputPart33 : List InputGroup := [
  .profile ![1, 2, 2, 0] [⟨0, 0, 919⟩, ⟨0, 2, 920⟩, ⟨1, 0, 921⟩, ⟨1, 1, 922⟩, ⟨2, 0, 923⟩, ⟨2, 1, 924⟩, ⟨3, 1, 925⟩, ⟨3, 2, 926⟩] 927,
  .profile ![1, 2, 2, 1] [⟨0, 0, 928⟩, ⟨0, 2, 929⟩, ⟨1, 0, 930⟩, ⟨1, 1, 931⟩, ⟨2, 0, 932⟩, ⟨2, 1, 933⟩, ⟨3, 0, 934⟩, ⟨3, 2, 935⟩] 936,
  .profile ![1, 2, 2, 2] [⟨0, 0, 937⟩, ⟨0, 2, 938⟩, ⟨1, 0, 939⟩, ⟨1, 1, 940⟩, ⟨2, 0, 941⟩, ⟨2, 1, 942⟩, ⟨3, 0, 943⟩, ⟨3, 1, 944⟩] 945,
  .profile ![2, 0, 0, 0] [⟨0, 0, 946⟩, ⟨0, 1, 496⟩, ⟨1, 1, 947⟩, ⟨1, 2, 948⟩, ⟨2, 1, 949⟩, ⟨2, 2, 950⟩, ⟨3, 1, 951⟩, ⟨3, 2, 952⟩] 953,
  .profile ![2, 0, 0, 1] [⟨0, 0, 954⟩, ⟨0, 1, 955⟩, ⟨1, 1, 956⟩, ⟨1, 2, 957⟩, ⟨2, 1, 958⟩, ⟨2, 2, 959⟩, ⟨3, 0, 960⟩, ⟨3, 2, 961⟩] 962,
  .profile ![2, 0, 0, 2] [⟨0, 0, 963⟩, ⟨0, 1, 964⟩, ⟨1, 1, 965⟩, ⟨1, 2, 966⟩, ⟨2, 1, 967⟩, ⟨2, 2, 968⟩, ⟨3, 0, 969⟩, ⟨3, 1, 970⟩] 971
]

private def inputPart34 : List InputGroup := [
  .profile ![2, 0, 1, 0] [⟨0, 0, 972⟩, ⟨0, 1, 973⟩, ⟨1, 1, 974⟩, ⟨1, 2, 975⟩, ⟨2, 0, 976⟩, ⟨2, 2, 977⟩, ⟨3, 1, 978⟩, ⟨3, 2, 979⟩] 980,
  .profile ![2, 0, 1, 1] [⟨0, 0, 981⟩, ⟨0, 1, 982⟩, ⟨1, 1, 983⟩, ⟨1, 2, 984⟩, ⟨2, 0, 985⟩, ⟨2, 2, 986⟩, ⟨3, 0, 987⟩, ⟨3, 2, 988⟩] 989,
  .profile ![2, 0, 1, 2] [⟨0, 0, 990⟩, ⟨0, 1, 991⟩, ⟨1, 1, 992⟩, ⟨1, 2, 993⟩, ⟨2, 0, 994⟩, ⟨2, 2, 995⟩, ⟨3, 0, 996⟩, ⟨3, 1, 997⟩] 998,
  .profile ![2, 0, 2, 0] [⟨0, 0, 999⟩, ⟨0, 1, 1000⟩, ⟨1, 1, 1001⟩, ⟨1, 2, 1002⟩, ⟨2, 0, 1003⟩, ⟨2, 1, 1004⟩, ⟨3, 1, 1005⟩, ⟨3, 2, 1006⟩] 1007,
  .profile ![2, 0, 2, 1] [⟨0, 0, 1008⟩, ⟨0, 1, 1009⟩, ⟨1, 1, 1010⟩, ⟨1, 2, 1011⟩, ⟨2, 0, 1012⟩, ⟨2, 1, 1013⟩, ⟨3, 0, 1014⟩, ⟨3, 2, 1015⟩] 1016,
  .profile ![2, 0, 2, 2] [⟨0, 0, 1017⟩, ⟨0, 1, 1018⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1019⟩, ⟨2, 0, 1020⟩, ⟨2, 1, 1021⟩, ⟨3, 0, 1022⟩, ⟨3, 1, 1023⟩] 1024
]

private def inputPart35 : List InputGroup := [
  .profile ![2, 1, 0, 0] [⟨0, 0, 1025⟩, ⟨0, 1, 1026⟩, ⟨1, 0, 1027⟩, ⟨1, 2, 1028⟩, ⟨2, 1, 1029⟩, ⟨2, 2, 1030⟩, ⟨3, 1, 1031⟩, ⟨3, 2, 1032⟩] 1033,
  .profile ![2, 1, 0, 1] [⟨0, 0, 1034⟩, ⟨0, 1, 1035⟩, ⟨1, 0, 1036⟩, ⟨1, 2, 1037⟩, ⟨2, 1, 1038⟩, ⟨2, 2, 1039⟩, ⟨3, 0, 1040⟩, ⟨3, 2, 1041⟩] 1042,
  .profile ![2, 1, 0, 2] [⟨0, 0, 1043⟩, ⟨0, 1, 1044⟩, ⟨1, 0, 1045⟩, ⟨1, 2, 1046⟩, ⟨2, 1, 1047⟩, ⟨2, 2, 1048⟩, ⟨3, 0, 1049⟩, ⟨3, 1, 1050⟩] 1051,
  .profile ![2, 1, 1, 0] [⟨0, 0, 1052⟩, ⟨0, 1, 1053⟩, ⟨1, 0, 1054⟩, ⟨1, 2, 1055⟩, ⟨2, 0, 1056⟩, ⟨2, 2, 1057⟩, ⟨3, 1, 1058⟩, ⟨3, 2, 1059⟩] 1060,
  .profile ![2, 1, 1, 1] [⟨0, 0, 837⟩, ⟨0, 1, 1061⟩, ⟨1, 0, 1062⟩, ⟨1, 2, 1063⟩, ⟨2, 0, 1064⟩, ⟨2, 2, 1065⟩, ⟨3, 0, 1066⟩, ⟨3, 2, 1067⟩] 1068,
  .profile ![2, 1, 1, 2] [⟨0, 0, 1069⟩, ⟨0, 1, 1070⟩, ⟨1, 0, 1071⟩, ⟨1, 2, 1072⟩, ⟨2, 0, 1073⟩, ⟨2, 2, 1074⟩, ⟨3, 0, 1075⟩, ⟨3, 1, 1076⟩] 1077
]

private def inputPart36 : List InputGroup := [
  .profile ![2, 1, 2, 0] [⟨0, 0, 1078⟩, ⟨0, 1, 1079⟩, ⟨1, 0, 1080⟩, ⟨1, 2, 1081⟩, ⟨2, 0, 1082⟩, ⟨2, 1, 1083⟩, ⟨3, 1, 1084⟩, ⟨3, 2, 1085⟩] 1086,
  .profile ![2, 1, 2, 1] [⟨0, 0, 1087⟩, ⟨0, 1, 1088⟩, ⟨1, 0, 1089⟩, ⟨1, 2, 1090⟩, ⟨2, 0, 1091⟩, ⟨2, 1, 1092⟩, ⟨3, 0, 1093⟩, ⟨3, 2, 1094⟩] 1095,
  .profile ![2, 1, 2, 2] [⟨0, 0, 1096⟩, ⟨0, 1, 1097⟩, ⟨1, 0, 937⟩, ⟨1, 2, 1098⟩, ⟨2, 0, 1099⟩, ⟨2, 1, 1100⟩, ⟨3, 0, 1101⟩, ⟨3, 1, 1102⟩] 1103,
  .profile ![2, 2, 0, 0] [⟨0, 0, 1104⟩, ⟨0, 1, 1105⟩, ⟨1, 0, 1106⟩, ⟨1, 1, 1107⟩, ⟨2, 1, 1108⟩, ⟨2, 2, 1109⟩, ⟨3, 1, 1110⟩, ⟨3, 2, 1111⟩] 1112,
  .profile ![2, 2, 0, 1] [⟨0, 0, 1113⟩, ⟨0, 1, 1114⟩, ⟨1, 0, 1115⟩, ⟨1, 1, 1116⟩, ⟨2, 1, 1117⟩, ⟨2, 2, 1118⟩, ⟨3, 0, 1119⟩, ⟨3, 2, 1120⟩] 1121,
  .profile ![2, 2, 0, 2] [⟨0, 0, 1122⟩, ⟨0, 1, 1123⟩, ⟨1, 0, 1124⟩, ⟨1, 1, 1125⟩, ⟨2, 1, 2⟩, ⟨2, 2, 1126⟩, ⟨3, 0, 1127⟩, ⟨3, 1, 1128⟩] 1129
]

private def inputPart37 : List InputGroup := [
  .profile ![2, 2, 1, 0] [⟨0, 0, 1130⟩, ⟨0, 1, 1131⟩, ⟨1, 0, 1132⟩, ⟨1, 1, 1133⟩, ⟨2, 0, 1134⟩, ⟨2, 2, 1135⟩, ⟨3, 1, 1136⟩, ⟨3, 2, 1137⟩] 1138,
  .profile ![2, 2, 1, 1] [⟨0, 0, 1139⟩, ⟨0, 1, 1140⟩, ⟨1, 0, 1141⟩, ⟨1, 1, 1142⟩, ⟨2, 0, 1143⟩, ⟨2, 2, 1144⟩, ⟨3, 0, 1145⟩, ⟨3, 2, 1146⟩] 1147,
  .profile ![2, 2, 1, 2] [⟨0, 0, 1148⟩, ⟨0, 1, 1149⟩, ⟨1, 0, 1150⟩, ⟨1, 1, 1151⟩, ⟨2, 0, 937⟩, ⟨2, 2, 1152⟩, ⟨3, 0, 1153⟩, ⟨3, 1, 1154⟩] 1155,
  .profile ![2, 2, 2, 0] [⟨0, 0, 1156⟩, ⟨0, 1, 1157⟩, ⟨1, 0, 1158⟩, ⟨1, 1, 1159⟩, ⟨2, 0, 1160⟩, ⟨2, 1, 1161⟩, ⟨3, 1, 2⟩, ⟨3, 2, 1162⟩] 1163,
  .profile ![2, 2, 2, 1] [⟨0, 0, 1164⟩, ⟨0, 1, 1165⟩, ⟨1, 0, 1166⟩, ⟨1, 1, 1167⟩, ⟨2, 0, 1168⟩, ⟨2, 1, 1169⟩, ⟨3, 0, 937⟩, ⟨3, 2, 1170⟩] 1171,
  .profile ![2, 2, 2, 2] [⟨0, 0, 1172⟩, ⟨0, 1, 1173⟩, ⟨1, 0, 1174⟩, ⟨1, 1, 1175⟩, ⟨2, 0, 1176⟩, ⟨2, 1, 1177⟩, ⟨3, 0, 1178⟩, ⟨3, 1, 1179⟩] 1180
]

def inputGroups : List InputGroup :=
  inputPart0 ++ inputPart1 ++ inputPart2 ++ inputPart3 ++ inputPart4 ++ inputPart5 ++ inputPart6 ++ inputPart7 ++ inputPart8 ++ inputPart9 ++ inputPart10 ++ inputPart11 ++ inputPart12 ++ inputPart13 ++ inputPart14 ++ inputPart15 ++ inputPart16 ++ inputPart17 ++ inputPart18 ++ inputPart19 ++ inputPart20 ++ inputPart21 ++ inputPart22 ++ inputPart23 ++ inputPart24 ++ inputPart25 ++ inputPart26 ++ inputPart27 ++ inputPart28 ++ inputPart29 ++ inputPart30 ++ inputPart31 ++ inputPart32 ++ inputPart33 ++ inputPart34 ++ inputPart35 ++ inputPart36 ++ inputPart37


private theorem valid_append {A B : List InputGroup}
    (hA : ∀ g ∈ A, g.Matches) (hB : ∀ g ∈ B, g.Matches) :
    ∀ g ∈ A ++ B, g.Matches := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact hA g h
  · exact hB g h

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private theorem checkedInputPart0 : ∀ g ∈ inputPart0, g.Matches := by decide

private theorem checkedInputPart1 : ∀ g ∈ inputPart1, g.Matches := by decide

private theorem checkedInputPart2 : ∀ g ∈ inputPart2, g.Matches := by decide

private theorem checkedInputPart3 : ∀ g ∈ inputPart3, g.Matches := by decide

private theorem checkedInputPart4 : ∀ g ∈ inputPart4, g.Matches := by decide

private theorem checkedInputPart5 : ∀ g ∈ inputPart5, g.Matches := by decide

private theorem checkedInputPart6 : ∀ g ∈ inputPart6, g.Matches := by decide

private theorem checkedInputPart7 : ∀ g ∈ inputPart7, g.Matches := by decide

private theorem checkedInputPart8 : ∀ g ∈ inputPart8, g.Matches := by decide

private theorem checkedInputPart9 : ∀ g ∈ inputPart9, g.Matches := by decide

private theorem checkedInputPart10 : ∀ g ∈ inputPart10, g.Matches := by decide

private theorem checkedInputPart11 : ∀ g ∈ inputPart11, g.Matches := by decide

private theorem checkedInputPart12 : ∀ g ∈ inputPart12, g.Matches := by decide

private theorem checkedInputPart13 : ∀ g ∈ inputPart13, g.Matches := by decide

private theorem checkedInputPart14 : ∀ g ∈ inputPart14, g.Matches := by decide

private theorem checkedInputPart15 : ∀ g ∈ inputPart15, g.Matches := by decide

private theorem checkedInputPart16 : ∀ g ∈ inputPart16, g.Matches := by decide

private theorem checkedInputPart17 : ∀ g ∈ inputPart17, g.Matches := by decide

private theorem checkedInputPart18 : ∀ g ∈ inputPart18, g.Matches := by decide

private theorem checkedInputPart19 : ∀ g ∈ inputPart19, g.Matches := by decide

private theorem checkedInputPart20 : ∀ g ∈ inputPart20, g.Matches := by decide

private theorem checkedInputPart21 : ∀ g ∈ inputPart21, g.Matches := by decide

private theorem checkedInputPart22 : ∀ g ∈ inputPart22, g.Matches := by decide

private theorem checkedInputPart23 : ∀ g ∈ inputPart23, g.Matches := by decide

private theorem checkedInputPart24 : ∀ g ∈ inputPart24, g.Matches := by decide

private theorem checkedInputPart25 : ∀ g ∈ inputPart25, g.Matches := by decide

private theorem checkedInputPart26 : ∀ g ∈ inputPart26, g.Matches := by decide

private theorem checkedInputPart27 : ∀ g ∈ inputPart27, g.Matches := by decide

private theorem checkedInputPart28 : ∀ g ∈ inputPart28, g.Matches := by decide

private theorem checkedInputPart29 : ∀ g ∈ inputPart29, g.Matches := by decide

private theorem checkedInputPart30 : ∀ g ∈ inputPart30, g.Matches := by decide

private theorem checkedInputPart31 : ∀ g ∈ inputPart31, g.Matches := by decide

private theorem checkedInputPart32 : ∀ g ∈ inputPart32, g.Matches := by decide

private theorem checkedInputPart33 : ∀ g ∈ inputPart33, g.Matches := by decide

private theorem checkedInputPart34 : ∀ g ∈ inputPart34, g.Matches := by decide

private theorem checkedInputPart35 : ∀ g ∈ inputPart35, g.Matches := by decide

private theorem checkedInputPart36 : ∀ g ∈ inputPart36, g.Matches := by decide

private theorem checkedInputPart37 : ∀ g ∈ inputPart37, g.Matches := by decide

theorem checkedInputGroups : ∀ g ∈ inputGroups, g.Matches :=
  valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (valid_append (checkedInputPart0) checkedInputPart1) checkedInputPart2) checkedInputPart3) checkedInputPart4) checkedInputPart5) checkedInputPart6) checkedInputPart7) checkedInputPart8) checkedInputPart9) checkedInputPart10) checkedInputPart11) checkedInputPart12) checkedInputPart13) checkedInputPart14) checkedInputPart15) checkedInputPart16) checkedInputPart17) checkedInputPart18) checkedInputPart19) checkedInputPart20) checkedInputPart21) checkedInputPart22) checkedInputPart23) checkedInputPart24) checkedInputPart25) checkedInputPart26) checkedInputPart27) checkedInputPart28) checkedInputPart29) checkedInputPart30) checkedInputPart31) checkedInputPart32) checkedInputPart33) checkedInputPart34) checkedInputPart35) checkedInputPart36) checkedInputPart37


private def initialBlockGroups0 : List InputGroup :=
  inputPart0 ++ inputPart1 ++ inputPart2 ++ inputPart3 ++ inputPart4

private theorem initialBlockMatches0 : ∀ g ∈ initialBlockGroups0, g.Matches := valid_append (valid_append (valid_append (valid_append (checkedInputPart0) checkedInputPart1) checkedInputPart2) checkedInputPart3) checkedInputPart4

private theorem initialBlockMap0 :
    (initialClauseBlock 0).toList =
      ((initialBlockGroups0.flatMap InputGroup.clauses).drop 0).take 100 := by decide

private def initialBlockGroups1 : List InputGroup :=
  inputPart4 ++ inputPart5 ++ inputPart6 ++ inputPart7 ++ inputPart8

private theorem initialBlockMatches1 : ∀ g ∈ initialBlockGroups1, g.Matches := valid_append (valid_append (valid_append (valid_append (checkedInputPart4) checkedInputPart5) checkedInputPart6) checkedInputPart7) checkedInputPart8

private theorem initialBlockMap1 :
    (initialClauseBlock 1).toList =
      ((initialBlockGroups1.flatMap InputGroup.clauses).drop 13).take 100 := by decide

private def initialBlockGroups2 : List InputGroup :=
  inputPart8 ++ inputPart9 ++ inputPart10 ++ inputPart11 ++ inputPart12

private theorem initialBlockMatches2 : ∀ g ∈ initialBlockGroups2, g.Matches := valid_append (valid_append (valid_append (valid_append (checkedInputPart8) checkedInputPart9) checkedInputPart10) checkedInputPart11) checkedInputPart12

private theorem initialBlockMap2 :
    (initialClauseBlock 2).toList =
      ((initialBlockGroups2.flatMap InputGroup.clauses).drop 8).take 100 := by decide

private def initialBlockGroups3 : List InputGroup :=
  inputPart12 ++ inputPart13 ++ inputPart14 ++ inputPart15

private theorem initialBlockMatches3 : ∀ g ∈ initialBlockGroups3, g.Matches := valid_append (valid_append (valid_append (checkedInputPart12) checkedInputPart13) checkedInputPart14) checkedInputPart15

private theorem initialBlockMap3 :
    (initialClauseBlock 3).toList =
      ((initialBlockGroups3.flatMap InputGroup.clauses).drop 3).take 100 := by decide

private def initialBlockGroups4 : List InputGroup :=
  inputPart15 ++ inputPart16 ++ inputPart17 ++ inputPart18 ++ inputPart19

private theorem initialBlockMatches4 : ∀ g ∈ initialBlockGroups4, g.Matches := valid_append (valid_append (valid_append (valid_append (checkedInputPart15) checkedInputPart16) checkedInputPart17) checkedInputPart18) checkedInputPart19

private theorem initialBlockMap4 :
    (initialClauseBlock 4).toList =
      ((initialBlockGroups4.flatMap InputGroup.clauses).drop 13).take 100 := by decide

private def initialBlockGroups5 : List InputGroup :=
  inputPart19 ++ inputPart20 ++ inputPart21 ++ inputPart22

private theorem initialBlockMatches5 : ∀ g ∈ initialBlockGroups5, g.Matches := valid_append (valid_append (valid_append (checkedInputPart19) checkedInputPart20) checkedInputPart21) checkedInputPart22

private theorem initialBlockMap5 :
    (initialClauseBlock 5).toList =
      ((initialBlockGroups5.flatMap InputGroup.clauses).drop 8).take 100 := by decide

private def initialBlockGroups6 : List InputGroup :=
  inputPart22 ++ inputPart23 ++ inputPart24 ++ inputPart25

private theorem initialBlockMatches6 : ∀ g ∈ initialBlockGroups6, g.Matches := valid_append (valid_append (valid_append (checkedInputPart22) checkedInputPart23) checkedInputPart24) checkedInputPart25

private theorem initialBlockMap6 :
    (initialClauseBlock 6).toList =
      ((initialBlockGroups6.flatMap InputGroup.clauses).drop 36).take 100 := by decide

private def initialBlockGroups7 : List InputGroup :=
  inputPart25 ++ inputPart26 ++ inputPart27

private theorem initialBlockMatches7 : ∀ g ∈ initialBlockGroups7, g.Matches := valid_append (valid_append (checkedInputPart25) checkedInputPart26) checkedInputPart27

private theorem initialBlockMap7 :
    (initialClauseBlock 7).toList =
      ((initialBlockGroups7.flatMap InputGroup.clauses).drop 37).take 100 := by decide

private def initialBlockGroups8 : List InputGroup :=
  inputPart27 ++ inputPart28

private theorem initialBlockMatches8 : ∀ g ∈ initialBlockGroups8, g.Matches := valid_append (checkedInputPart27) checkedInputPart28

private theorem initialBlockMap8 :
    (initialClauseBlock 8).toList =
      ((initialBlockGroups8.flatMap InputGroup.clauses).drop 17).take 100 := by decide

private def initialBlockGroups9 : List InputGroup :=
  inputPart28 ++ inputPart29 ++ inputPart30

private theorem initialBlockMatches9 : ∀ g ∈ initialBlockGroups9, g.Matches := valid_append (valid_append (checkedInputPart28) checkedInputPart29) checkedInputPart30

private theorem initialBlockMap9 :
    (initialClauseBlock 9).toList =
      ((initialBlockGroups9.flatMap InputGroup.clauses).drop 57).take 100 := by decide

private def initialBlockGroups10 : List InputGroup :=
  inputPart30 ++ inputPart31 ++ inputPart32

private theorem initialBlockMatches10 : ∀ g ∈ initialBlockGroups10, g.Matches := valid_append (valid_append (checkedInputPart30) checkedInputPart31) checkedInputPart32

private theorem initialBlockMap10 :
    (initialClauseBlock 10).toList =
      ((initialBlockGroups10.flatMap InputGroup.clauses).drop 37).take 100 := by decide

private def initialBlockGroups11 : List InputGroup :=
  inputPart32 ++ inputPart33

private theorem initialBlockMatches11 : ∀ g ∈ initialBlockGroups11, g.Matches := valid_append (checkedInputPart32) checkedInputPart33

private theorem initialBlockMap11 :
    (initialClauseBlock 11).toList =
      ((initialBlockGroups11.flatMap InputGroup.clauses).drop 17).take 100 := by decide

private def initialBlockGroups12 : List InputGroup :=
  inputPart33 ++ inputPart34 ++ inputPart35

private theorem initialBlockMatches12 : ∀ g ∈ initialBlockGroups12, g.Matches := valid_append (valid_append (checkedInputPart33) checkedInputPart34) checkedInputPart35

private theorem initialBlockMap12 :
    (initialClauseBlock 12).toList =
      ((initialBlockGroups12.flatMap InputGroup.clauses).drop 57).take 100 := by decide

private def initialBlockGroups13 : List InputGroup :=
  inputPart35 ++ inputPart36 ++ inputPart37

private theorem initialBlockMatches13 : ∀ g ∈ initialBlockGroups13, g.Matches := valid_append (valid_append (checkedInputPart35) checkedInputPart36) checkedInputPart37

private theorem initialBlockMap13 :
    (initialClauseBlock 13).toList =
      ((initialBlockGroups13.flatMap InputGroup.clauses).drop 37).take 100 := by decide

private def initialBlockGroups14 : List InputGroup :=
  inputPart37

private theorem initialBlockMatches14 : ∀ g ∈ initialBlockGroups14, g.Matches := checkedInputPart37

private theorem initialBlockMap14 :
    (initialClauseBlock 14).toList =
      ((initialBlockGroups14.flatMap InputGroup.clauses).drop 17).take 43 := by decide

private theorem initialBlockSound {p : Resource → ℝ} {Y : Resource → Finset Player → ℝ}
    (h : Relaxation p Y) {block : Fin 15} {groups : List InputGroup} {skip count : ℕ}
    (hmatch : ∀ g ∈ groups, g.Matches)
    (hmap : (initialClauseBlock block).toList =
      ((groups.flatMap InputGroup.clauses).drop skip).take count)
    {c : Clause} (hc : c ∈ initialClauseBlock block) :
    c.Holds (certificateValuation p Y) := by
  have hm := Array.mem_def.mp hc
  rw [hmap] at hm
  have hc' := List.mem_of_mem_drop (List.mem_of_mem_take hm)
  obtain ⟨g, hg, hc⟩ := List.mem_flatMap.mp hc'
  exact InputGroup.sound h (hmatch g hg) hc

theorem initialClauses_sound {p : Resource → ℝ} {Y : Resource → Finset Player → ℝ}
    (h : Relaxation p Y) : ∀ c ∈ initialClauses, c.Holds (certificateValuation p Y) := by
  intro c hc
  obtain ⟨block, hc⟩ := initialClauses_mem_block hc
  fin_cases block
  · exact initialBlockSound h initialBlockMatches0 initialBlockMap0 hc
  · exact initialBlockSound h initialBlockMatches1 initialBlockMap1 hc
  · exact initialBlockSound h initialBlockMatches2 initialBlockMap2 hc
  · exact initialBlockSound h initialBlockMatches3 initialBlockMap3 hc
  · exact initialBlockSound h initialBlockMatches4 initialBlockMap4 hc
  · exact initialBlockSound h initialBlockMatches5 initialBlockMap5 hc
  · exact initialBlockSound h initialBlockMatches6 initialBlockMap6 hc
  · exact initialBlockSound h initialBlockMatches7 initialBlockMap7 hc
  · exact initialBlockSound h initialBlockMatches8 initialBlockMap8 hc
  · exact initialBlockSound h initialBlockMatches9 initialBlockMap9 hc
  · exact initialBlockSound h initialBlockMatches10 initialBlockMap10 hc
  · exact initialBlockSound h initialBlockMatches11 initialBlockMap11 hc
  · exact initialBlockSound h initialBlockMatches12 initialBlockMap12 hc
  · exact initialBlockSound h initialBlockMatches13 initialBlockMap13 hc
  · exact initialBlockSound h initialBlockMatches14 initialBlockMap14 hc

end Ponds.FourPlayersThree
