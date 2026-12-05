module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignEngine

/-!
# Certified Critical-Line Zero Block 0

Pure-`Nat` kernel-verified sign-change certificate block 0 for `hardyZ` on
`[13312/1024, 1273139/1024]`, yielding 849 distinct critical-line zeros.
-/

@[expose] public section

namespace ExplicitPrimeAbundancy

private def lf (m t a n : ℕ) (b : Bool) : CertTree := .leaf m t a n b

private def nd2 (x y : CertTree) : CertTree := .node x y

private def nd3 (x y z : CertTree) : CertTree := .node (.node x y) z

private def nd4 (w x y z : CertTree) : CertTree := .node (.node w x) (.node y z)

private def certTree0a : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 0 13312 0 3 false) (lf 0 18309 0 3 true))
          (nd2 (lf 0 23654 0 4 false) (lf 0 28406 0 4 true))
          (nd2 (lf 0 32461 0 6 false) (lf 0 36250 0 5 true))
          (nd2 (lf 0 40120 0 7 false) (lf 0 43192 0 8 true)))
        (nd4
          (nd2 (lf 0 46735 0 7 false) (lf 0 50053 0 11 true))
          (nd2 (lf 0 52756 0 9 false) (lf 0 56013 0 9 true))
          (nd2 (lf 0 59167 0 10 false) (lf 0 61563 0 14 true))
          (nd2 (lf 0 64573 0 9 false) (lf 0 67625 0 13 true)))
        (nd4
          (nd2 (lf 0 70001 0 13 false) (lf 0 72581 0 12 true))
          (nd2 (lf 0 75530 0 11 false) (lf 0 78234 0 18 true))
          (nd2 (lf 0 80241 0 15 false) (lf 0 83067 0 12 true))
          (nd2 (lf 0 85791 0 16 false) (lf 0 88105 0 15 true)))
        (nd4
          (nd2 (lf 0 90255 0 20 false) (lf 0 92897 0 13 true))
          (nd2 (lf 0 95683 0 18 false) (lf 0 97567 0 24 true))
          (nd2 (lf 0 99860 0 16 false) (lf 0 102461 0 17 true))
          (nd2 (lf 0 104899 0 18 false) (lf 0 107069 0 22 true))))
      (nd4
        (nd4
          (nd2 (lf 0 108933 0 21 false) (lf 0 111596 0 16 true))
          (nd2 (lf 0 114115 0 33 false) (lf 0 115917 0 21 true))
          (nd2 (lf 0 118088 0 22 false) (lf 0 120381 0 19 true))
          (nd2 (lf 0 122839 0 20 false) (lf 0 125030 0 27 true)))
        (nd4
          (nd2 (lf 0 126628 0 30 false) (lf 0 129024 0 19 true))
          (nd2 (lf 0 131523 0 23 false) (lf 0 133468 0 29 true))
          (nd2 (lf 0 135475 0 24 false) (lf 0 137380 0 30 true))
          (nd2 (lf 0 139735 0 20 false) (lf 0 142172 0 29 true)))
        (nd4
          (nd2 (lf 0 143811 0 34 false) (lf 0 145654 0 26 true))
          (nd2 (lf 0 148009 0 22 false) (lf 0 150200 0 31 true))
          (nd2 (lf 0 152207 0 26 false) (lf 0 154092 0 44 true))
          (nd2 (lf 0 155791 0 28 false) (lf 0 158208 0 23 true)))
        (nd4
          (nd2 (lf 0 160522 0 35 false) (lf 0 162058 0 40 true))
          (nd2 (lf 0 163963 0 28 false) (lf 0 166031 0 29 true))
          (nd2 (lf 0 168182 0 27 false) (lf 0 170291 0 34 true))
          (nd2 (lf 0 172114 0 35 false) (lf 0 173588 0 50 true))))
      (nd4
        (nd4
          (nd2 (lf 0 175882 0 25 false) (lf 0 178196 0 38 true))
          (nd2 (lf 0 179835 0 37 false) (lf 0 181678 0 34 true))
          (nd2 (lf 0 183480 0 37 false) (lf 0 185487 0 30 true))
          (nd2 (lf 0 187740 0 30 false) (lf 0 189665 0 62 true)))
        (nd4
          (nd2 (lf 0 190996 0 42 false) (lf 0 192963 0 32 true))
          (nd2 (lf 0 195195 0 30 false) (lf 0 197161 0 48 true))
          (nd2 (lf 0 198861 0 36 false) (lf 0 200745 0 42 true))
          (nd2 (lf 0 202240 0 48 false) (lf 0 204452 0 29 true)))
        (nd4
          (nd2 (lf 0 206664 0 47 false) (lf 0 208220 0 44 true))
          (nd2 (lf 0 209756 0 50 false) (lf 0 211702 0 34 true))
          (nd2 (lf 0 213729 0 39 false) (lf 0 215654 0 37 true))
          (nd2 (lf 0 217539 0 45 false) (lf 0 219095 0 54 true)))
        (nd4
          (nd2 (lf 0 220631 0 44 false) (lf 0 222822 0 32 true))
          (nd2 (lf 0 225014 0 46 false) (lf 0 226386 0 73 true))
          (nd2 (lf 0 228147 0 39 false) (lf 0 229888 0 58 true))
          (nd2 (lf 0 231731 0 37 false) (lf 0 233800 0 40 true))))
      (nd4
        (nd4
          (nd2 (lf 0 235684 0 46 false) (lf 0 237179 0 78 true))
          (nd2 (lf 0 238592 0 48 false) (lf 0 240742 0 36 true))
          (nd2 (lf 0 242790 0 53 false) (lf 0 244388 0 48 true))
          (nd2 (lf 0 246067 0 53 false) (lf 0 247747 0 49 true)))
        (nd4
          (nd2 (lf 0 249344 0 54 false) (lf 0 251433 0 36 true))
          (nd2 (lf 0 253522 0 68 false) (lf 0 254833 0 59 true))
          (nd2 (lf 0 256369 0 56 false) (lf 0 258171 0 43 true))
          (nd2 (lf 0 260198 0 43 false) (lf 0 261980 0 62 true)))
        (nd4
          (nd2 (lf 0 263660 0 46 false) (lf 0 265421 0 65 true))
          (nd2 (lf 0 266629 0 73 false) (lf 0 268636 0 40 true))
          (nd2 (lf 0 270766 0 47 false) (lf 0 272445 0 72 true))
          (nd2 (lf 0 273736 0 65 false) (lf 0 275476 0 49 true)))
        (nd4
          (nd2 (lf 0 277238 0 54 false) (lf 0 279040 0 47 true))
          (nd2 (lf 0 280965 0 49 false) (lf 0 282624 0 82 true))
          (nd2 (lf 0 284037 0 60 false) (lf 0 285471 0 72 true))
          (nd2 (lf 0 287560 0 41 false) (lf 0 289608 0 86 true)))))
    (nd3
      (nd4
        (nd4
          (nd2 (lf 0 290898 0 62 false) (lf 0 292598 0 57 true))
          (nd2 (lf 0 294195 0 68 false) (lf 0 295752 0 56 true))
          (nd2 (lf 0 297677 0 47 false) (lf 0 299622 0 58 true))
          (nd2 (lf 0 301240 0 73 false) (lf 0 302367 0 110 true)))
        (nd4
          (nd2 (lf 0 304108 0 50 false) (lf 0 306053 0 52 true))
          (nd2 (lf 0 307876 0 57 false) (lf 0 309432 0 77 true))
          (nd2 (lf 0 311030 0 57 false) (lf 0 312627 0 90 true))
          (nd2 (lf 0 313958 0 65 false) (lf 0 316006 0 46 true)))
        (nd4
          (nd2 (lf 0 318034 0 80 false) (lf 0 319304 0 79 true))
          (nd2 (lf 0 320778 0 69 false) (lf 0 322335 0 65 true))
          (nd2 (lf 0 324178 0 53 false) (lf 0 325919 0 73 true))
          (nd2 (lf 0 327619 0 56 false) (lf 0 329339 0 90 true)))
        (nd4
          (nd2 (lf 0 330588 0 81 false) (lf 0 332022 0 70 true))
          (nd2 (lf 0 334008 0 50 false) (lf 0 335995 0 67 true))
          (nd2 (lf 0 337388 0 96 false) (lf 0 338719 0 74 true))
          (nd2 (lf 0 340480 0 60 false) (lf 0 341955 0 114 true))))
      (nd4
        (nd4
          (nd2 (lf 0 343695 0 53 false) (lf 0 345620 0 68 true))
          (nd2 (lf 0 347177 0 76 false) (lf 0 348611 0 91 true))
          (nd2 (lf 0 349798 0 92 false) (lf 0 351703 0 53 true))
          (nd2 (lf 0 353690 0 67 false) (lf 0 355123 0 95 true)))
        (nd4
          (nd2 (lf 0 356659 0 67 false) (lf 0 358257 0 90 true))
          (nd2 (lf 0 359629 0 77 false) (lf 0 361226 0 67 true))
          (nd2 (lf 0 363151 0 56 false) (lf 0 365056 0 94 true))
          (nd2 (lf 0 366141 0 118 false) (lf 0 367575 0 74 true)))
        (nd4
          (nd2 (lf 0 369213 0 71 false) (lf 0 370995 0 62 true))
          (nd2 (lf 0 372736 0 76 false) (lf 0 374231 0 78 true))
          (nd2 (lf 0 375849 0 76 false) (lf 0 377303 0 106 true))
          (nd2 (lf 0 378450 0 95 false) (lf 1 380457 12 10 true)))
        (nd4
          (nd2 (lf 1 382403 12 14 false) (lf 1 383775 12 12 true))
          (nd2 (lf 2 385106 12 16 false) (lf 1 386580 12 12 true))
          (nd2 (lf 1 388260 12 12 false) (lf 1 389837 12 12 true))
          (nd2 (lf 1 391598 12 10 false) (lf 1 393318 12 12 true))))
      (nd3
        (nd4
          (nd2 (lf 1 394650 10 16 false) (lf 1 395899 12 12 true))
          (nd2 (lf 1 397455 12 12 false) (lf 1 399380 12 10 true))
          (nd2 (lf 1 401224 12 16 false) (lf 1 402309 12 12 true))
          (nd2 (lf 1 403948 12 12 false) (lf 1 405484 12 16 true)))
        (nd4
          (nd2 (lf 1 406794 12 12 false) (lf 1 408556 12 10 true))
          (nd2 (lf 1 410419 12 12 false) (lf 1 411976 12 14 true))
          (nd2 (lf 1 413225 12 12 false) (lf 1 414433 12 14 true))
          (nd2 (lf 1 416215 12 10 false) (lf 1 418017 12 12 true)))
        (nd2
          (nd2 (lf 1 419533 12 12 false) (lf 1 421089 12 12 true))
          (nd2 (lf 1 422523 12 12 false) (lf 1 424018 12 12 true)))))

private theorem certTree0a_ok :
    checkCertTree certTree0a = some (13312, false, 424018, true, 211) := by
  decide

private def certTree0b : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 2 425206 12 17 false) (lf 1 427069 12 10 true))
          (nd2 (lf 1 429056 12 12 false) (lf 2 430326 14 13 true))
          (nd2 (lf 1 431555 14 12 false) (lf 1 433091 14 12 true))
          (nd2 (lf 1 434606 14 12 false) (lf 1 436326 14 10 true)))
        (nd4
          (nd2 (lf 1 437924 14 12 false) (lf 1 439460 14 12 true))
          (nd2 (lf 1 441098 14 14 false) (lf 2 442122 14 13 true))
          (nd2 (lf 1 443556 14 12 false) (lf 1 445440 14 10 true))
          (nd2 (lf 1 447263 14 12 false) (lf 1 448594 14 14 true)))
        (nd4
          (nd2 (lf 1 449864 14 12 false) (lf 1 451400 14 12 true))
          (nd2 (lf 1 452915 14 12 false) (lf 1 454328 14 12 true))
          (nd2 (lf 1 456151 14 10 false) (lf 2 457871 14 13 true))
          (nd2 (lf 1 459080 14 12 false) (lf 1 460431 14 14 true)))
        (nd4
          (nd2 (lf 1 461681 14 12 false) (lf 1 463544 14 10 true))
          (nd2 (lf 1 465347 14 12 false) (lf 1 466596 14 12 true))
          (nd2 (lf 1 468091 14 12 false) (lf 1 469627 14 12 true))
          (nd2 (lf 2 470835 14 13 false) (lf 1 472310 14 12 true))))
      (nd4
        (nd4
          (nd2 (lf 1 474132 14 11 false) (lf 1 475894 14 13 true))
          (nd2 (lf 1 477266 12 17 false) (lf 1 478249 12 17 true))
          (nd2 (lf 1 479846 14 11 false) (lf 1 481444 14 13 true))
          (nd2 (lf 1 483082 14 11 false) (lf 1 484659 14 13 true)))
        (nd4
          (nd2 (lf 1 486093 14 13 false) (lf 1 487588 14 13 true))
          (nd2 (lf 1 488878 14 13 false) (lf 1 490045 14 13 true))
          (nd2 (lf 1 491930 16 11 false) (lf 1 493834 16 13 true))
          (nd2 (lf 1 494961 16 13 false) (lf 1 496353 16 13 true)))
        (nd4
          (nd2 (lf 1 497725 16 13 false) (lf 1 499220 16 11 true))
          (nd2 (lf 1 500756 16 13 false) (lf 1 502313 16 11 true))
          (nd2 (lf 1 504013 16 11 false) (lf 2 505467 16 14 true))
          (nd2 (lf 1 506593 16 13 false) (lf 1 507843 16 13 true)))
        (nd4
          (nd2 (lf 1 509542 16 11 false) (lf 1 511345 16 11 true))
          (nd2 (lf 1 512881 16 13 false) (lf 2 514007 16 14 true))
          (nd2 (lf 1 515502 16 11 false) (lf 1 517059 16 13 true))
          (nd2 (lf 1 518144 16 13 false) (lf 1 519885 16 11 true))))
      (nd4
        (nd4
          (nd2 (lf 1 521687 16 13 false) (lf 1 523121 16 13 true))
          (nd2 (lf 1 524370 16 13 false) (lf 1 525517 16 13 true))
          (nd2 (lf 1 527012 16 11 false) (lf 1 528794 16 11 true))
          (nd2 (lf 1 530330 14 15 false) (lf 1 531681 16 13 true)))
        (nd4
          (nd2 (lf 1 533258 16 13 false) (lf 1 534528 16 15 true))
          (nd2 (lf 1 535818 16 13 false) (lf 1 537170 16 13 true))
          (nd2 (lf 1 538993 16 11 false) (lf 2 540815 16 14 true))
          (nd2 (lf 1 541839 16 13 false) (lf 1 543089 16 13 true)))
        (nd4
          (nd2 (lf 1 544584 16 13 false) (lf 1 546038 16 13 true))
          (nd2 (lf 1 547574 16 11 false) (lf 1 549192 16 13 true))
          (nd2 (lf 1 550646 16 13 false) (lf 1 552120 16 13 true))
          (nd2 (lf 2 553390 16 19 false) (lf 1 554373 16 13 true)))
        (nd4
          (nd2 (lf 1 556196 16 11 false) (lf 1 557998 16 13 true))
          (nd2 (lf 1 559370 16 13 false) (lf 1 560620 16 15 true))
          (nd2 (lf 1 561930 16 13 false) (lf 1 563425 16 13 true))
          (nd2 (lf 1 564777 16 13 false) (lf 1 566252 16 13 true))))
      (nd4
        (nd4
          (nd2 (lf 1 567972 16 13 false) (lf 1 569610 16 13 true))
          (nd2 (lf 2 570614 16 15 false) (lf 1 571924 16 13 true))
          (nd2 (lf 1 573256 16 13 false) (lf 1 574935 16 11 true))
          (nd2 (lf 1 576696 16 13 false) (lf 2 577884 16 19 true)))
        (nd4
          (nd2 (lf 1 579256 16 13 false) (lf 1 580792 16 13 true))
          (nd2 (lf 1 581980 16 13 false) (lf 1 583229 16 13 true))
          (nd2 (lf 1 584970 16 12 false) (lf 1 586711 16 14 true))
          (nd2 (lf 1 588063 16 14 false) (lf 2 589251 16 15 true)))
        (nd4
          (nd2 (lf 1 590356 16 14 false) (lf 1 591974 16 12 true))
          (nd2 (lf 1 593531 16 14 false) (lf 1 594985 16 12 true))
          (nd2 (lf 1 596541 16 14 false) (lf 1 597893 16 14 true))
          (nd2 (lf 1 599265 16 14 false) (lf 1 600453 14 16 true)))
        (nd4
          (nd2 (lf 1 601661 16 14 false) (lf 1 603505 16 12 true))
          (nd2 (lf 1 605286 16 14 false) (lf 1 606372 16 16 true))
          (nd2 (lf 1 607580 16 14 false) (lf 1 609075 16 14 true))
          (nd2 (lf 1 610365 14 16 false) (lf 1 611840 16 12 true)))))
    (nd3
      (nd4
        (nd4
          (nd2 (lf 1 613396 16 14 false) (lf 1 614912 16 12 true))
          (nd2 (lf 1 616489 16 14 false) (lf 1 617574 16 14 true))
          (nd2 (lf 1 618680 16 14 false) (lf 1 620155 16 12 true))
          (nd2 (lf 1 621896 16 12 false) (lf 1 623473 16 14 true)))
        (nd4
          (nd2 (lf 1 624742 16 14 false) (lf 1 625992 16 14 true))
          (nd2 (lf 1 627405 16 14 false) (lf 1 628838 16 14 true))
          (nd2 (lf 1 629903 16 14 false) (lf 1 631644 16 12 true))
          (nd2 (lf 1 633426 16 14 false) (lf 1 634593 16 14 true)))
        (nd4
          (nd2 (lf 1 635863 16 14 false) (lf 1 636989 14 18 true))
          (nd2 (lf 1 638423 16 12 false) (lf 1 640102 16 12 true))
          (nd2 (lf 1 641638 16 14 false) (lf 1 642867 16 14 true))
          (nd2 (lf 1 644362 16 14 false) (lf 2 645775 16 21 true)))
        (nd4
          (nd2 (lf 1 646799 16 14 false) (lf 1 648151 16 14 true))
          (nd2 (lf 1 649789 16 12 false) (lf 1 651530 16 14 true))
          (nd2 (lf 2 652943 16 16 false) (lf 1 653824 16 16 true))
          (nd2 (lf 1 655237 16 14 false) (lf 1 656712 16 14 true))))
      (nd4
        (nd4
          (nd2 (lf 1 658063 16 14 false) (lf 1 659599 16 14 true))
          (nd2 (lf 1 661135 16 14 false) (lf 1 662528 16 14 true))
          (nd2 (lf 1 663818 16 14 false) (lf 1 665047 16 14 true))
          (nd2 (lf 2 666051 16 16 false) (lf 1 667873 16 12 true)))
        (nd4
          (nd2 (lf 1 669655 16 16 false) (lf 1 670740 16 14 true))
          (nd2 (lf 1 672092 16 14 false) (lf 1 673362 16 14 true))
          (nd2 (lf 1 674734 16 14 false) (lf 1 676045 16 14 true))
          (nd2 (lf 1 677458 16 14 false) (lf 1 679117 16 14 true)))
        (nd4
          (nd2 (lf 1 680673 16 14 false) (lf 1 681861 16 16 true))
          (nd2 (lf 2 682865 16 16 false) (lf 1 684237 16 14 true))
          (nd2 (lf 1 685752 16 14 false) (lf 1 687370 16 14 true))
          (nd2 (lf 1 688886 14 20 false) (lf 1 689930 16 14 true)))
        (nd4
          (nd2 (lf 1 691425 16 14 false) (lf 1 692859 16 16 true))
          (nd2 (lf 2 693801 16 16 false) (lf 1 695255 16 14 true))
          (nd2 (lf 1 697016 16 14 false) (lf 1 698593 16 16 true))
          (nd2 (lf 1 699699 16 14 false) (lf 1 700928 16 16 true))))
      (nd3
        (nd4
          (nd2 (lf 1 702095 16 14 false) (lf 1 703611 16 14 true))
          (nd2 (lf 1 705167 16 14 false) (lf 1 706478 16 15 true))
          (nd2 (lf 1 707973 16 13 false) (lf 1 709427 16 17 true))
          (nd2 (lf 1 710533 16 15 false) (lf 1 711823 16 15 true)))
        (nd4
          (nd2 (lf 1 712929 16 15 false) (lf 1 714650 16 13 true))
          (nd2 (lf 1 716411 16 15 false) (lf 1 717599 16 15 true))
          (nd2 (lf 1 718643 16 15 false) (lf 1 720056 16 13 true))
          (nd2 (lf 1 721469 16 15 false) (lf 1 722637 16 15 true)))
        (nd3
          (nd2 (lf 1 724214 16 13 false) (lf 1 725750 16 15 true))
          (nd2 (lf 1 727122 16 13 false) (lf 1 728556 16 17 true))
          (lf 1 729457 16 17 false))))

private theorem certTree0b_ok :
    checkCertTree certTree0b = some (425206, false, 729457, false, 212) := by
  decide

private def certTree0c : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 730665 16 15 true) (lf 1 732303 16 13 false))
          (nd2 (lf 1 733942 16 15 true) (lf 1 735293 16 15 false))
          (nd2 (lf 1 736481 16 15 true) (lf 1 737812 16 15 false))
          (nd2 (lf 1 739144 16 15 true) (lf 1 740413 16 15 false)))
        (nd4
          (nd2 (lf 1 741601 16 15 true) (lf 1 743260 16 13 false))
          (nd2 (lf 1 745021 16 15 true) (lf 2 746066 16 22 false))
          (nd2 (lf 1 747192 16 15 true) (lf 1 748483 16 15 false))
          (nd2 (lf 1 749773 16 15 true) (lf 1 751370 16 13 false)))
        (nd4
          (nd2 (lf 1 752886 16 15 true) (lf 1 754094 16 15 false))
          (nd2 (lf 1 755507 16 15 true) (lf 1 756900 16 15 false))
          (nd2 (lf 1 758006 14 19 true) (lf 1 759071 16 15 false))
          (nd2 (lf 1 760730 16 13 true) (lf 1 762409 16 15 false)))
        (nd4
          (nd2 (lf 1 763761 16 15 true) (lf 1 764969 16 15 false))
          (nd2 (lf 2 765932 16 17 true) (lf 1 767447 16 13 false))
          (nd2 (lf 2 768840 16 17 true) (lf 1 770109 16 15 false))
          (nd2 (lf 1 771666 16 15 true) (lf 1 773120 16 15 false))))
      (nd4
        (nd4
          (nd2 (lf 1 774431 16 17 true) (lf 1 775598 16 15 false))
          (nd2 (lf 1 776724 16 17 true) (lf 1 777933 16 15 false))
          (nd2 (lf 1 779694 16 13 true) (lf 1 781394 16 17 false))
          (nd2 (lf 1 782295 16 17 true) (lf 1 783626 16 15 false)))
        (nd4
          (nd2 (lf 1 785019 16 15 true) (lf 1 786207 16 15 false))
          (nd2 (lf 1 787497 16 15 true) (lf 1 788910 16 15 false))
          (nd2 (lf 1 790487 16 15 true) (lf 1 792023 16 15 false))
          (nd2 (lf 1 793149 16 17 true) (lf 1 794173 16 17 false)))
        (nd4
          (nd2 (lf 1 795382 16 15 true) (lf 1 796938 16 15 false))
          (nd2 (lf 1 798454 16 15 true) (lf 1 799867 16 15 false))
          (nd2 (lf 2 801137 16 17 true) (lf 1 802324 16 15 false))
          (nd2 (lf 1 803779 16 15 true) (lf 1 804966 16 17 false)))
        (nd4
          (nd2 (lf 1 805949 16 15 true) (lf 1 807690 16 13 false))
          (nd2 (lf 1 809390 16 17 true) (lf 1 810537 16 15 false))
          (nd2 (lf 2 811684 16 17 true) (lf 1 812831 16 15 false))
          (nd2 (lf 1 814162 16 15 true) (lf 1 815575 16 15 false))))
      (nd4
        (nd4
          (nd2 (lf 1 817091 16 15 true) (lf 1 818360 16 15 false))
          (nd2 (lf 1 819794 16 15 true) (lf 1 821268 16 17 false))
          (nd2 (lf 1 822170 16 19 true) (lf 1 823398 16 15 false))
          (nd2 (lf 1 824689 16 15 true) (lf 1 826327 16 13 false)))
        (nd4
          (nd2 (lf 1 828006 16 15 true) (lf 1 829071 16 17 false))
          (nd2 (lf 1 830136 16 17 true) (lf 1 831488 16 15 false))
          (nd2 (lf 1 832901 16 15 true) (lf 1 834028 16 17 false))
          (nd2 (lf 1 835461 16 15 true) (lf 1 837079 16 15 false)))
        (nd4
          (nd2 (lf 1 838431 16 17 true) (lf 1 839619 16 15 false))
          (nd2 (lf 1 840868 16 18 true) (lf 2 841708 16 18 false))
          (nd2 (lf 1 843305 16 14 true) (lf 1 844984 16 14 false))
          (nd2 (lf 1 846295 16 16 true) (lf 1 847483 16 16 false)))
        (nd4
          (nd2 (lf 1 848773 16 16 true) (lf 1 850063 16 16 false))
          (nd2 (lf 1 851292 16 16 true) (lf 1 852439 16 16 false))
          (nd2 (lf 1 853914 16 14 true) (lf 1 855552 16 14 false))
          (nd2 (lf 1 857068 16 20 true) (lf 1 857928 16 18 false))))
      (nd4
        (nd4
          (nd2 (lf 1 859054 16 16 true) (lf 1 860447 16 16 false))
          (nd2 (lf 1 861757 16 16 true) (lf 1 863273 16 14 false))
          (nd2 (lf 1 864748 16 18 true) (lf 1 865853 16 16 false))
          (nd2 (lf 1 867308 16 16 true) (lf 2 868577 16 18 false)))
        (nd4
          (nd2 (lf 1 869622 16 16 true) (lf 1 870707 16 16 false))
          (nd2 (lf 1 872387 16 14 true) (lf 1 874066 16 16 false))
          (nd2 (lf 1 875192 16 16 true) (lf 1 876401 16 16 false))
          (nd2 (lf 1 877486 16 18 true) (lf 1 878776 16 16 false)))
        (nd4
          (nd2 (lf 1 880251 16 16 true) (lf 1 881459 16 16 false))
          (nd2 (lf 1 882893 16 14 true) (lf 1 884449 16 16 false))
          (nd2 (lf 1 885678 16 16 true) (lf 1 886784 16 18 false))
          (nd2 (lf 1 887910 16 16 true) (lf 1 889078 16 16 false)))
        (nd4
          (nd2 (lf 1 890675 16 14 true) (lf 1 892334 16 16 false))
          (nd2 (lf 1 893542 16 18 true) (lf 1 894505 16 18 false))
          (nd2 (lf 1 895918 16 16 true) (lf 1 897311 16 20 false))
          (nd2 (lf 1 898253 16 16 true) (lf 1 899686 16 16 false)))))
    (nd3
      (nd4
        (nd4
          (nd2 (lf 1 901202 16 16 true) (lf 1 902676 16 16 false))
          (nd2 (lf 1 904028 16 18 true) (lf 1 905032 16 18 false))
          (nd2 (lf 1 906035 16 16 true) (lf 1 907428 16 16 false))
          (nd2 (lf 1 908943 16 16 true) (lf 1 910397 16 16 false)))
        (nd4
          (nd2 (lf 1 911626 16 16 true) (lf 1 912957 16 16 false))
          (nd2 (lf 1 914186 16 18 true) (lf 1 915436 16 16 false))
          (nd2 (lf 1 916623 12 24 true) (lf 1 917647 16 16 false))
          (nd2 (lf 1 919388 16 14 true) (lf 1 921088 16 18 false)))
        (nd4
          (nd2 (lf 1 921989 16 18 true) (lf 1 923197 16 16 false))
          (nd2 (lf 1 924344 16 18 true) (lf 1 925655 16 16 false))
          (nd2 (lf 1 927007 16 16 true) (lf 1 928440 16 16 false))
          (nd2 (lf 1 929792 16 18 true) (lf 1 931082 16 16 false)))
        (nd4
          (nd2 (lf 1 932516 16 16 true) (lf 1 933622 16 18 false))
          (nd2 (lf 2 934502 16 19 true) (lf 1 935895 16 16 false))
          (nd2 (lf 1 937492 16 16 true) (lf 1 939008 16 16 false))
          (nd2 (lf 1 940298 16 18 true) (lf 1 941220 16 20 false))))
      (nd4
        (nd4
          (nd2 (lf 1 942490 16 16 true) (lf 1 943903 16 16 false))
          (nd2 (lf 1 945050 16 18 true) (lf 1 946299 16 16 false))
          (nd2 (lf 1 947835 16 16 true) (lf 1 949350 16 16 false))
          (nd2 (lf 1 950518 16 18 true) (lf 1 951603 16 18 false)))
        (nd4
          (nd2 (lf 1 952771 16 18 true) (lf 1 953836 16 18 false))
          (nd2 (lf 1 955494 16 14 true) (lf 1 957092 16 18 false))
          (nd2 (lf 1 958095 16 16 true) (lf 1 959386 16 16 false))
          (nd2 (lf 1 960737 16 16 true) (lf 1 961884 16 20 false)))
        (nd4
          (nd2 (lf 1 963031 16 16 true) (lf 1 964239 16 16 false))
          (nd2 (lf 1 965775 16 16 true) (lf 1 967373 16 16 false))
          (nd2 (lf 1 968622 16 16 true) (lf 2 969646 16 25 false))
          (nd2 (lf 1 970609 16 18 true) (lf 1 972063 16 16 false)))
        (nd4
          (nd2 (lf 1 973414 16 16 true) (lf 1 974746 16 16 false))
          (nd2 (lf 1 976220 16 16 true) (lf 1 977388 16 18 false))
          (nd2 (lf 1 978678 16 16 true) (lf 1 980029 16 18 false))
          (nd2 (lf 1 980972 16 18 true) (lf 1 982036 16 18 false))))
      (nd3
        (nd4
          (nd2 (lf 1 983675 16 16 true) (lf 1 985354 16 16 false))
          (nd2 (lf 2 986501 16 19 true) (lf 1 987525 16 17 false))
          (nd2 (lf 1 988774 16 17 true) (lf 1 989983 16 17 false))
          (nd2 (lf 1 991273 16 17 true) (lf 1 992645 16 17 false)))
        (nd4
          (nd2 (lf 1 993915 16 17 true) (lf 1 995369 16 15 false))
          (nd2 (lf 1 996864 16 19 true) (lf 1 997724 16 19 false))
          (nd2 (lf 1 998912 16 17 true) (lf 1 1000018 16 19 false))
          (nd2 (lf 1 1001431 16 15 true) (lf 1 1003049 16 15 false)))
        (nd2
          (nd2 (lf 1 1004442 16 19 true) (lf 1 1005425 16 17 false))
          (nd2 (lf 1 1006612 16 17 true) (lf 1 1007985 16 17 false)))))

private theorem certTree0c_ok :
    checkCertTree certTree0c = some (730665, true, 1007985, false, 211) := by
  decide

private def certTree0d : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 1009275 16 19 true) (lf 1 1010156 16 19 false))
          (nd2 (lf 1 1011692 16 15 true) (lf 1 1013289 16 17 false))
          (nd2 (lf 1 1014538 16 17 true) (lf 1 1015767 16 17 false))
          (nd2 (lf 2 1016812 16 20 true) (lf 1 1017774 16 17 false)))
        (nd4
          (nd2 (lf 1 1019269 16 15 true) (lf 1 1020744 16 17 false))
          (nd2 (lf 1 1022075 16 17 true) (lf 1 1023283 16 17 false))
          (nd2 (lf 1 1024573 16 17 true) (lf 1 1025884 16 17 false))
          (nd2 (lf 1 1026929 16 19 true) (lf 1 1028116 16 17 false)))
        (nd4
          (nd2 (lf 1 1029263 16 17 true) (lf 1 1030881 16 15 false))
          (nd2 (lf 1 1032540 16 19 true) (lf 1 1033503 16 19 false))
          (nd2 (lf 1 1034465 16 19 true) (lf 1 1035796 16 17 false))
          (nd2 (lf 1 1037046 16 19 true) (lf 1 1038295 16 17 false)))
        (nd4
          (nd2 (lf 1 1039729 16 17 true) (lf 1 1041039 16 17 false))
          (nd2 (lf 1 1042350 16 17 true) (lf 1 1043661 16 17 false))
          (nd2 (lf 1 1044849 16 19 true) (lf 1 1045750 16 21 false))
          (nd2 (lf 1 1046897 16 17 true) (lf 1 1048556 16 15 false))))
      (nd4
        (nd4
          (nd2 (lf 1 1050092 16 21 true) (lf 1 1051197 16 17 false))
          (nd2 (lf 1 1052447 16 19 true) (lf 1 1053430 16 17 false))
          (nd2 (lf 1 1054781 16 17 true) (lf 1 1056092 16 17 false))
          (nd2 (lf 1 1057137 16 17 true) (lf 1 1058591 16 17 false)))
        (nd4
          (nd2 (lf 1 1060147 16 17 true) (lf 1 1061458 16 19 false))
          (nd2 (lf 1 1062461 16 19 true) (lf 1 1063526 16 19 false))
          (nd2 (lf 1 1064673 16 17 true) (lf 1 1065984 16 17 false))
          (nd2 (lf 1 1067561 16 15 true) (lf 1 1069056 16 19 false)))
        (nd4
          (nd2 (lf 1 1069896 16 21 true) (lf 1 1071247 16 17 false))
          (nd2 (lf 1 1072640 16 19 true) (lf 1 1073644 16 19 false))
          (nd2 (lf 1 1074729 16 17 true) (lf 1 1076081 16 17 false))
          (nd2 (lf 1 1077617 16 17 true) (lf 1 1079112 16 17 false)))
        (nd4
          (nd2 (lf 2 1080193 16 27 true) (lf 1 1081242 16 17 false))
          (nd2 (lf 2 1082266 16 20 true) (lf 1 1083638 16 17 false))
          (nd2 (lf 1 1085051 16 17 true) (lf 1 1086300 16 17 false))
          (nd2 (lf 1 1087672 16 17 true) (lf 1 1088983 16 17 false))))
      (nd4
        (nd4
          (nd2 (lf 1 1090150 16 19 true) (lf 1 1091359 16 17 false))
          (nd2 (lf 1 1092526 16 19 true) (lf 1 1093366 16 21 false))
          (nd2 (lf 1 1095025 16 15 true) (lf 1 1096704 16 17 false))
          (nd2 (lf 1 1097789 16 19 true) (lf 1 1098834 16 19 false)))
        (nd4
          (nd2 (lf 1 1099981 16 17 true) (lf 1 1101292 16 17 false))
          (nd2 (lf 1 1102438 16 19 true) (lf 1 1103729 16 17 false))
          (nd2 (lf 1 1105121 16 17 true) (lf 1 1106412 16 17 false))
          (nd2 (lf 1 1107845 16 17 true) (lf 2 1109115 16 21 false)))
        (nd4
          (nd2 (lf 1 1109832 16 19 true) (lf 1 1111060 16 17 false))
          (nd2 (lf 1 1112392 16 17 true) (lf 1 1113907 16 17 false))
          (nd2 (lf 1 1115361 16 17 true) (lf 1 1116467 16 19 false))
          (nd2 (lf 1 1117512 16 19 true) (lf 1 1118802 16 17 false)))
        (nd4
          (nd2 (lf 1 1120092 16 19 true) (lf 1 1121157 16 19 false))
          (nd2 (lf 1 1122284 16 17 true) (lf 1 1123881 16 15 false))
          (nd2 (lf 1 1125458 16 21 true) (lf 1 1126400 16 19 false))
          (nd2 (lf 1 1127608 16 19 true) (lf 1 1128653 16 21 false))))
      (nd4
        (nd4
          (nd2 (lf 1 1129718 16 17 true) (lf 1 1131213 16 17 false))
          (nd2 (lf 1 1132687 16 17 true) (lf 1 1133855 16 19 false))
          (nd2 (lf 1 1135084 16 17 true) (lf 1 1136394 16 17 false))
          (nd2 (lf 1 1137582 16 19 true) (lf 1 1138627 16 19 false)))
        (nd4
          (nd2 (lf 1 1139671 16 19 true) (lf 1 1141064 16 17 false))
          (nd2 (lf 1 1142620 16 17 true) (lf 1 1144095 16 18 false))
          (nd2 (lf 1 1145139 16 20 true) (lf 1 1145979 16 20 false))
          (nd2 (lf 1 1147290 16 18 true) (lf 1 1148682 16 18 false)))
        (nd4
          (nd2 (lf 1 1149747 16 20 true) (lf 1 1151160 16 16 false))
          (nd2 (lf 1 1152553 16 22 true) (lf 1 1153761 16 18 false))
          (nd2 (lf 1 1155092 16 20 true) (lf 1 1156157 16 18 false))
          (nd2 (lf 1 1157181 16 20 true) (lf 1 1158185 16 18 false)))
        (nd4
          (nd2 (lf 1 1159803 16 16 true) (lf 1 1161421 16 18 false))
          (nd2 (lf 1 1162465 16 20 true) (lf 1 1163551 16 18 false))
          (nd2 (lf 1 1164820 16 18 true) (lf 1 1165906 16 20 false))
          (nd2 (lf 1 1167196 16 18 true) (lf 1 1168384 16 20 false)))))
    (nd3
      (nd4
        (nd4
          (nd2 (lf 1 1169592 16 18 true) (lf 1 1171149 16 16 false))
          (nd2 (lf 1 1172582 16 20 true) (lf 1 1173545 16 20 false))
          (nd2 (lf 1 1174589 16 20 true) (lf 1 1175675 16 18 false))
          (nd2 (lf 1 1176945 16 18 true) (lf 1 1178399 16 18 false)))
        (nd4
          (nd2 (lf 1 1179832 16 18 true) (lf 1 1181061 16 20 false))
          (nd2 (lf 1 1182024 16 20 true) (lf 1 1183375 16 18 false))
          (nd2 (lf 1 1184748 16 20 true) (lf 1 1185526 16 22 false))
          (nd2 (lf 1 1186714 16 18 true) (lf 1 1188270 16 16 false)))
        (nd4
          (nd2 (lf 1 1189765 16 18 true) (lf 1 1190953 16 18 false))
          (nd2 (lf 1 1192100 16 20 true) (lf 1 1192980 16 24 false))
          (nd2 (lf 1 1194209 16 18 true) (lf 1 1195540 16 18 false))
          (nd2 (lf 1 1196913 16 18 true) (lf 1 1198162 16 20 false)))
        (nd4
          (nd2 (lf 1 1199411 16 18 true) (lf 1 1200804 16 18 false))
          (nd2 (lf 1 1201910 16 20 true) (lf 1 1202934 16 20 false))
          (nd2 (lf 1 1204142 16 18 true) (lf 1 1205125 16 22 false))
          (nd2 (lf 1 1206723 16 16 true) (lf 1 1208402 16 20 false))))
      (nd4
        (nd4
          (nd2 (lf 1 1209303 16 22 true) (lf 1 1210348 16 18 false))
          (nd2 (lf 1 1211556 16 18 true) (lf 1 1212846 16 18 false))
          (nd2 (lf 1 1213972 16 20 true) (lf 1 1215181 16 18 false))
          (nd2 (lf 1 1216594 16 18 true) (lf 1 1217925 16 18 false)))
        (nd4
          (nd2 (lf 1 1219215 16 18 true) (lf 1 1220424 16 20 false))
          (nd2 (lf 1 1221386 16 20 true) (lf 1 1222267 16 22 false))
          (nd2 (lf 1 1223762 16 16 true) (lf 1 1225257 16 18 false))
          (nd2 (lf 1 1226547 16 18 true) (lf 1 1227776 16 20 false)))
        (nd4
          (nd2 (lf 1 1228780 16 18 true) (lf 1 1230008 16 18 false))
          (nd2 (lf 1 1231299 16 18 true) (lf 1 1232384 16 20 false))
          (nd2 (lf 1 1233408 16 18 true) (lf 1 1234903 16 16 false))
          (nd2 (lf 1 1236480 16 18 true) (lf 1 1237729 14 26 false)))
        (nd4
          (nd2 (lf 1 1238528 16 20 true) (lf 1 1239736 16 18 false))
          (nd2 (lf 1 1240863 16 20 true) (lf 1 1242071 16 18 false))
          (nd2 (lf 1 1243566 16 18 true) (lf 1 1244938 16 20 false))
          (nd2 (lf 1 1245921 16 20 true) (lf 1 1247273 16 18 false))))
      (nd3
        (nd4
          (nd2 (lf 1 1248584 16 22 true) (lf 1 1249526 16 20 false))
          (nd2 (lf 1 1250591 16 20 true) (lf 1 1251758 16 18 false))
          (nd2 (lf 1 1253315 16 16 true) (lf 1 1254810 16 20 false))
          (nd2 (lf 1 1255916 16 18 true) (lf 1 1257021 16 22 false)))
        (nd4
          (nd2 (lf 1 1257902 16 20 true) (lf 1 1259254 16 18 false))
          (nd2 (lf 1 1260605 16 20 true) (lf 1 1261650 16 20 false))
          (nd2 (lf 1 1263022 16 18 true) (lf 1 1264456 16 18 false))
          (nd2 (lf 1 1265603 16 20 true) (lf 1 1266790 16 18 false)))
        (nd3
          (nd2 (lf 2 1267937 16 22 true) (lf 1 1268797 16 20 false))
          (nd2 (lf 1 1270026 16 18 true) (lf 1 1271624 16 16 false))
          (lf 1 1273139 16 22 true))))

private theorem certTree0d_ok :
    checkCertTree certTree0d = some (1009275, true, 1273139, true, 212) := by
  decide

/-- Block 0 yields 849 distinct critical-line zeros of `hardyZ` strictly inside
`(13312 / 1024, 1273139 / 1024)`. -/
theorem zetaCert0_zeros :
    13312 ≤ 1273139 ∧
      (if false then 0 < hardyZ (((13312 : ℕ) : ℝ) / 1024)
        else hardyZ (((13312 : ℕ) : ℝ) / 1024) < 0) ∧
      (if true then 0 < hardyZ (((1273139 : ℕ) : ℝ) / 1024)
        else hardyZ (((1273139 : ℕ) : ℝ) / 1024) < 0) ∧
      ∃ Z : Finset ℝ, Z.card = 849 ∧
        ∀ t ∈ Z, ((13312 : ℕ) : ℝ) / 1024 < t ∧ t < ((1273139 : ℕ) : ℝ) / 1024 ∧ hardyZ t = 0 := by
  have ha := certTree_zeros certTree0a certTree0a_ok
  have hb := certTree_zeros certTree0b certTree0b_ok
  have hc := certTree_zeros certTree0c certTree0c_ok
  have hd := certTree_zeros certTree0d certTree0d_ok
  have hab := stitch_cert_zeros (by omega) (by decide) ha hb
  have hcd := stitch_cert_zeros (by omega) (by decide) hc hd
  simpa only [Nat.reduceAdd] using stitch_cert_zeros (by omega) (by decide) hab hcd

end ExplicitPrimeAbundancy
