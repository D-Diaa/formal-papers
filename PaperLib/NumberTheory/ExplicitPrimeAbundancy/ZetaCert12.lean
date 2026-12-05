module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignEngine

/-!
# Certified Critical-Line Zero Block 12

Pure-`Nat` kernel-verified sign-change certificate block 12 for `hardyZ` on
`[7686308/1024, 8089825/1024]`, yielding 446 distinct critical-line zeros.
-/

@[expose] public section

namespace ExplicitPrimeAbundancy

private def lf (m t a n : ℕ) (b : Bool) : CertTree := .leaf m t a n b

private def nd2 (x y : CertTree) : CertTree := .node x y

private def nd3 (x y z : CertTree) : CertTree := .node (.node x y) z

private def nd4 (w x y z : CertTree) : CertTree := .node (.node w x) (.node y z)

private def certTree12a : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 7686308 16 48 true) (lf 1 7687311 16 44 false))
        (nd2 (lf 1 7688294 16 50 true) (lf 1 7689073 16 46 false))
        (nd2 (lf 1 7689953 16 48 true) (lf 1 7690895 16 46 false))
        (nd2 (lf 1 7691817 16 50 true) (lf 1 7692554 16 48 false)))
      (nd4
        (nd2 (lf 1 7693292 16 48 true) (lf 1 7694213 16 44 false))
        (nd2 (lf 1 7695462 16 40 true) (lf 1 7696691 16 48 false))
        (nd2 (lf 1 7697408 16 50 true) (lf 1 7698207 16 48 false))
        (nd2 (lf 1 7699046 16 48 true) (lf 1 7699722 16 50 false)))
      (nd4
        (nd2 (lf 1 7700767 16 44 true) (lf 1 7701770 16 54 false))
        (nd2 (lf 1 7702426 16 46 true) (lf 1 7703491 16 42 false))
        (nd2 (lf 1 7704596 16 44 true) (lf 1 7705436 16 48 false))
        (nd2 (lf 1 7706255 16 46 true) (lf 1 7707320 16 44 false)))
      (nd4
        (nd2 (lf 1 7708365 16 48 true) (lf 1 7709123 16 56 false))
        (nd2 (lf 1 7709819 16 48 true) (lf 1 7710536 16 52 false))
        (nd2 (lf 1 7711539 16 44 true) (lf 1 7712461 16 48 false))
        (nd2 (lf 1 7713587 16 40 true) (lf 1 7714734 16 48 false))))
    (nd4
      (nd4
        (nd2 (lf 1 7715533 16 46 true) (lf 1 7716372 16 50 false))
        (nd2 (lf 1 7717192 16 46 true) (lf 1 7717990 16 52 false))
        (nd2 (lf 1 7718892 16 44 true) (lf 1 7719916 16 46 false))
        (nd2 (lf 1 7720817 16 48 true) (lf 1 7721574 16 48 false)))
      (nd4
        (nd2 (lf 1 7722373 16 46 true) (lf 1 7723540 16 42 false))
        (nd2 (lf 1 7724708 16 46 true) (lf 1 7725588 16 48 false))
        (nd2 (lf 1 7726326 16 52 true) (lf 1 7727165 16 46 false))
        (nd2 (lf 1 7728087 16 48 true) (lf 1 7728886 16 48 false)))
      (nd4
        (nd2 (lf 1 7729480 16 54 true) (lf 1 7730627 16 42 false))
        (nd2 (lf 1 7731794 16 44 true) (lf 1 7732777 16 44 false))
        (nd2 (lf 1 7733699 16 46 true) (lf 1 7734456 16 50 false))
        (nd2 (lf 1 7735276 16 46 true) (lf 1 7736300 16 44 false)))
      (nd4
        (nd2 (lf 1 7737262 16 50 true) (lf 1 7738020 16 48 false))
        (nd2 (lf 1 7738819 16 50 true) (lf 1 7739638 16 46 false))
        (nd2 (lf 1 7740600 16 44 true) (lf 1 7741686 16 42 false))
        (nd2 (lf 1 7742710 16 44 true) (lf 1 7743734 16 44 false))))
    (nd4
      (nd4
        (nd2 (lf 1 7744840 16 60 true) (lf 2 7745163 16 72 false))
        (nd2 (lf 1 7746028 16 46 true) (lf 1 7746949 16 48 false))
        (nd2 (lf 1 7747912 16 44 true) (lf 1 7748936 16 44 false))
        (nd2 (lf 1 7749714 16 50 true) (lf 1 7750738 16 42 false)))
      (nd4
        (nd2 (lf 1 7751823 16 46 true) (lf 1 7752622 16 48 false))
        (nd2 (lf 1 7753503 16 46 true) (lf 1 7754486 16 46 false))
        (nd2 (lf 1 7755387 16 48 true) (lf 1 7756186 16 48 false))
        (nd2 (lf 1 7757025 16 48 true) (lf 1 7757804 16 50 false)))
      (nd4
        (nd2 (lf 1 7758479 16 48 true) (lf 1 7759790 16 40 false))
        (nd2 (lf 1 7761101 16 46 true) (lf 1 7761838 16 48 false))
        (nd2 (lf 1 7762575 16 48 true) (lf 1 7763456 16 46 false))
        (nd2 (lf 1 7764378 16 48 true) (lf 1 7765135 16 48 false)))
      (nd4
        (nd2 (lf 1 7766036 16 46 true) (lf 1 7767020 16 46 false))
        (nd2 (lf 1 7767921 16 46 true) (lf 1 7768842 16 44 false))
        (nd2 (lf 1 7769702 16 48 true) (lf 1 7770747 16 42 false))
        (nd2 (lf 1 7771853 16 46 true) (lf 1 7772672 16 48 false))))
    (nd2
      (nd4
        (nd2 (lf 1 7773553 16 48 true) (lf 1 7774331 16 58 false))
        (nd2 (lf 1 7774986 16 48 true) (lf 1 7775908 16 46 false))
        (nd2 (lf 1 7776891 16 44 true) (lf 1 7777874 16 44 false))
        (nd2 (lf 1 7778959 16 42 true) (lf 1 7780024 16 48 false)))
      (nd4
        (nd2 (lf 1 7780823 16 46 true) (lf 1 7781642 16 50 false))
        (nd2 (lf 1 7782277 16 50 true) (lf 1 7783383 16 44 false))
        (nd2 (lf 1 7784489 16 50 true) (lf 1 7785165 16 50 false))
        (lf 1 7785800 16 50 true)))

private theorem certTree12a_ok :
    checkCertTree certTree12a = some (7686308, true, 7785800, true, 110) := by
  decide

private def certTree12b : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 7786803 16 44 false) (lf 1 7787889 16 44 true))
        (nd2 (lf 1 7788954 16 44 false) (lf 1 7789998 16 46 true))
        (nd2 (lf 1 7790817 16 52 false) (lf 1 7791636 16 46 true))
        (nd2 (lf 1 7792497 16 54 false) (lf 1 7793172 16 50 true)))
      (nd4
        (nd2 (lf 1 7794053 16 46 false) (lf 1 7794975 16 46 true))
        (nd2 (lf 1 7796040 16 42 false) (lf 1 7797125 16 44 true))
        (nd2 (lf 1 7798006 16 48 false) (lf 1 7798784 16 46 true))
        (nd2 (lf 1 7799747 16 44 false) (lf 1 7800771 16 46 true)))
      (nd4
        (nd2 (lf 1 7801631 16 50 false) (lf 1 7802327 16 50 true))
        (nd2 (lf 1 7803269 16 46 false) (lf 1 7804211 16 50 true))
        (nd2 (lf 1 7804785 16 54 false) (lf 1 7805829 16 42 true))
        (nd2 (lf 1 7807078 16 42 false) (lf 1 7808246 16 48 true)))
      (nd4
        (nd2 (lf 1 7808942 16 50 false) (lf 1 7809720 16 48 true))
        (nd2 (lf 1 7810478 16 50 false) (lf 1 7811338 16 46 true))
        (nd2 (lf 1 7812301 16 46 false) (lf 1 7813222 16 46 true))
        (nd2 (lf 1 7814164 16 46 false) (lf 1 7814943 16 48 true))))
    (nd4
      (nd4
        (nd2 (lf 1 7816028 16 42 false) (lf 1 7817155 16 48 true))
        (nd2 (lf 1 7817789 16 50 false) (lf 1 7818813 16 44 true))
        (nd2 (lf 1 7819878 16 52 false) (lf 1 7820636 16 48 true))
        (nd2 (lf 1 7821394 16 58 false) (lf 1 7822049 16 50 true)))
      (nd4
        (nd2 (lf 1 7822909 16 46 false) (lf 1 7824097 16 42 true))
        (nd2 (lf 1 7825224 16 46 false) (lf 1 7826125 16 44 true))
        (nd2 (lf 1 7827087 16 48 false) (lf 1 7827907 16 48 true))
        (nd2 (lf 1 7828623 16 54 false) (lf 1 7829524 16 46 true)))
      (nd4
        (nd2 (lf 1 7830487 16 46 false) (lf 1 7831347 16 48 true))
        (nd2 (lf 1 7832269 16 46 false) (lf 1 7833088 16 48 true))
        (nd2 (lf 1 7833948 16 44 false) (lf 1 7835013 16 42 true))
        (nd2 (lf 1 7836160 16 42 false) (lf 1 7837204 16 54 true)))
      (nd4
        (nd2 (lf 1 7837839 16 50 false) (lf 1 7838577 16 52 true))
        (nd2 (lf 1 7839457 16 46 false) (lf 1 7840358 16 48 true))
        (nd2 (lf 1 7841157 16 48 false) (lf 1 7842038 16 44 true))
        (nd2 (lf 1 7843226 16 42 false) (lf 1 7844372 16 48 true))))
    (nd4
      (nd4
        (nd2 (lf 1 7845089 16 48 false) (lf 1 7845868 16 48 true))
        (nd2 (lf 1 7846810 16 46 false) (lf 1 7847752 16 48 true))
        (nd2 (lf 1 7848694 16 46 false) (lf 1 7849595 16 54 true))
        (nd2 (lf 1 7850189 16 50 false) (lf 1 7851090 16 46 true)))
      (nd4
        (nd2 (lf 1 7852032 16 46 false) (lf 1 7853179 16 42 true))
        (nd2 (lf 1 7854305 16 48 false) (lf 1 7855104 16 46 true))
        (nd2 (lf 1 7856026 16 46 false) (lf 1 7856886 16 50 true))
        (nd2 (lf 1 7857582 16 52 false) (lf 1 7858196 16 52 true)))
      (nd4
        (nd2 (lf 1 7859384 16 42 false) (lf 1 7860449 16 52 true))
        (nd2 (lf 1 7861166 16 46 false) (lf 1 7862170 16 44 true))
        (nd2 (lf 1 7863173 16 46 false) (lf 1 7864115 16 44 true))
        (nd2 (lf 1 7865037 16 48 false) (lf 1 7865856 16 46 true)))
      (nd4
        (nd2 (lf 1 7866819 16 46 false) (lf 1 7867679 16 52 true))
        (nd2 (lf 1 7868334 16 50 false) (lf 1 7869235 16 46 true))
        (nd2 (lf 1 7870013 16 50 false) (lf 1 7871201 16 40 true))
        (nd2 (lf 1 7872451 16 44 false) (lf 1 7873372 16 50 true))))
    (nd2
      (nd4
        (nd2 (lf 1 7874048 16 50 false) (lf 1 7874724 16 50 true))
        (nd2 (lf 1 7875727 16 44 false) (lf 1 7876669 16 50 true))
        (nd2 (lf 1 7877530 16 46 false) (lf 1 7878349 16 52 true))
        (nd2 (lf 1 7879250 16 44 false) (lf 1 7880294 16 44 true)))
      (nd4
        (nd2 (lf 1 7881175 16 48 false) (lf 1 7882117 16 44 true))
        (nd2 (lf 1 7883182 16 44 false) (lf 1 7884227 16 48 true))
        (nd2 (lf 2 7884898 16 73 false) (lf 1 7885599 16 50 true))
        (nd2 (lf 1 7886500 16 48 false) (lf 1 7887258 16 52 true))))

private theorem certTree12b_ok :
    checkCertTree certTree12b = some (7786803, false, 7887258, true, 111) := by
  decide

private def certTree12c : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 7888200 16 44 false) (lf 1 7889367 16 42 true))
        (nd2 (lf 1 7890371 16 48 false) (lf 1 7891272 16 44 true))
        (nd2 (lf 1 7892275 16 48 false) (lf 1 7892972 16 52 true))
        (nd2 (lf 1 7893791 16 46 false) (lf 1 7894733 16 46 true)))
      (nd4
        (nd2 (lf 1 7895695 16 46 false) (lf 1 7896637 16 48 true))
        (nd2 (lf 1 7897395 16 50 false) (lf 2 7897923 16 73 true))
        (nd2 (lf 1 7899218 16 40 false) (lf 1 7900447 16 44 true))
        (nd2 (lf 1 7901307 16 48 false) (lf 1 7902147 16 48 true)))
      (nd4
        (nd2 (lf 1 7903027 16 48 false) (lf 1 7903785 16 50 true))
        (nd2 (lf 1 7904604 16 48 false) (lf 1 7905382 16 48 true))
        (nd2 (lf 1 7906345 16 44 false) (lf 1 7907389 16 44 true))
        (nd2 (lf 1 7908413 16 44 false) (lf 1 7909376 16 46 true)))
      (nd4
        (nd2 (lf 1 7910216 16 48 false) (lf 1 7910994 16 48 true))
        (nd2 (lf 1 7912038 16 44 false) (lf 1 7913124 16 50 true))
        (nd2 (lf 2 7913713 16 73 false) (lf 1 7914516 16 48 true))
        (nd2 (lf 1 7915377 16 48 false) (lf 1 7916319 16 44 true))))
    (nd4
      (nd4
        (nd2 (lf 1 7917199 16 48 false) (lf 1 7918326 16 42 true))
        (nd2 (lf 1 7919555 16 46 false) (lf 2 7920328 16 73 true))
        (nd2 (lf 1 7921050 16 48 false) (lf 1 7921828 16 52 true))
        (nd2 (lf 1 7922586 16 48 false) (lf 1 7923651 16 44 true)))
      (nd4
        (nd2 (lf 1 7924613 16 52 false) (lf 1 7925391 16 46 true))
        (nd2 (lf 1 7926313 16 46 false) (lf 1 7927316 16 44 true))
        (nd2 (lf 1 7928300 16 46 false) (lf 1 7929283 16 44 true))
        (nd2 (lf 1 7930204 16 52 false) (lf 1 7930982 16 46 true)))
      (nd4
        (nd2 (lf 1 7931945 16 46 false) (lf 1 7932826 16 52 true))
        (nd2 (lf 1 7933379 16 56 false) (lf 1 7934157 16 46 true))
        (nd2 (lf 1 7935324 16 42 false) (lf 1 7936532 16 42 true))
        (nd2 (lf 1 7937597 16 54 false) (lf 1 7938171 16 50 true)))
      (nd4
        (nd2 (lf 1 7939154 16 46 false) (lf 1 7940076 16 54 true))
        (nd2 (lf 1 7940772 16 48 false) (lf 1 7941734 16 46 true))
        (nd2 (lf 1 7942697 16 48 false) (lf 1 7943537 16 48 true))
        (nd2 (lf 1 7944315 16 48 false) (lf 1 7945277 16 44 true))))
    (nd4
      (nd4
        (nd2 (lf 1 7946281 16 44 false) (lf 1 7947366 16 44 true))
        (nd2 (lf 1 7948431 16 48 false) (lf 1 7949210 16 50 true))
        (nd2 (lf 1 7949947 16 52 false) (lf 1 7950643 16 50 true))
        (nd2 (lf 1 7951524 16 46 false) (lf 1 7952507 16 46 true)))
      (nd4
        (nd2 (lf 1 7953408 16 46 false) (lf 1 7954350 16 44 true))
        (nd2 (lf 1 7955497 16 42 false) (lf 1 7956562 16 54 true))
        (nd2 (lf 1 7957156 16 50 false) (lf 1 7957955 16 48 true))
        (nd2 (lf 1 7958999 16 44 false) (lf 1 7960064 16 48 true)))
      (nd4
        (nd2 (lf 1 7960740 16 58 false) (lf 1 7961539 16 48 true))
        (nd2 (lf 1 7962337 16 50 false) (lf 1 7963197 16 46 true))
        (nd2 (lf 1 7964406 16 42 false) (lf 1 7965553 16 48 true))
        (nd2 (lf 1 7966392 16 46 false) (lf 1 7967273 16 52 true)))
      (nd4
        (nd2 (lf 1 7968010 16 48 false) (lf 1 7968850 16 50 true))
        (nd2 (lf 1 7969690 16 48 false) (lf 1 7970427 16 50 true))
        (nd2 (lf 1 7971553 16 42 false) (lf 1 7972598 16 50 true))
        (nd2 (lf 1 7973356 16 46 false) (lf 1 7974298 16 46 true))))
    (nd2
      (nd4
        (nd2 (lf 1 7975301 16 44 false) (lf 1 7976305 16 46 true))
        (nd2 (lf 1 7977165 16 48 false) (lf 1 7978004 16 48 true))
        (nd2 (lf 1 7978783 16 52 false) (lf 1 7979663 16 46 true))
        (nd2 (lf 1 7980503 16 52 false) (lf 1 7981138 16 50 true)))
      (nd4
        (nd2 (lf 1 7982387 16 42 false) (lf 1 7983596 16 46 true))
        (nd2 (lf 1 7984497 16 46 false) (lf 1 7985398 16 50 true))
        (nd2 (lf 1 7986012 16 56 false) (lf 1 7986811 16 48 true))
        (nd2 (lf 1 7987794 16 46 false) (lf 1 7988818 16 46 true))))

private theorem certTree12c_ok :
    checkCertTree certTree12c = some (7888200, false, 7988818, true, 111) := by
  decide

private def certTree12d : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 7989678 16 57 false) (lf 1 7990313 16 49 true))
        (nd2 (lf 1 7991357 16 43 false) (lf 1 7992443 16 45 true))
        (nd2 (lf 1 7993344 16 47 false) (lf 1 7994286 16 45 true))
        (nd2 (lf 1 7995310 16 45 false) (lf 1 7996211 16 51 true)))
      (nd4
        (nd2 (lf 1 7996948 16 51 false) (lf 1 7997542 16 59 true))
        (nd2 (lf 1 7998423 16 47 false) (lf 1 7999427 16 45 true))
        (nd2 (lf 1 8000451 16 43 false) (lf 1 8001516 16 45 true))
        (nd2 (lf 1 8002540 16 47 false) (lf 1 8003297 16 57 true)))
      (nd4
        (nd2 (lf 1 8004137 16 45 false) (lf 1 8005079 16 49 true))
        (nd2 (lf 1 8005878 16 47 false) (lf 1 8006820 16 47 true))
        (nd2 (lf 1 8007762 16 47 false) (lf 1 8008520 16 51 true))
        (nd2 (lf 1 8009339 16 47 false) (lf 1 8010179 16 47 true)))
      (nd4
        (nd2 (lf 1 8011407 16 41 false) (lf 1 8012698 16 49 true))
        (nd2 (lf 1 8013353 16 53 false) (lf 1 8014008 16 51 true))
        (nd2 (lf 1 8014950 16 47 false) (lf 1 8015831 16 57 true))
        (nd2 (lf 1 8016527 16 49 false) (lf 1 8017510 16 45 true))))
    (nd4
      (nd4
        (nd2 (lf 1 8018452 16 47 false) (lf 1 8019497 16 43 true))
        (nd2 (lf 1 8020521 16 49 false) (lf 1 8021361 16 47 true))
        (nd2 (lf 1 8022180 16 51 false) (lf 1 8023122 16 45 true))
        (nd2 (lf 1 8024146 16 49 false) (lf 1 8024986 16 49 true)))
      (nd4
        (nd2 (lf 1 8025805 16 51 false) (lf 1 8026419 16 55 true))
        (nd2 (lf 1 8027279 16 45 false) (lf 1 8028385 16 43 true))
        (nd2 (lf 1 8029471 16 43 false) (lf 1 8030474 16 45 true))
        (nd2 (lf 1 8031437 16 47 false) (lf 1 8032317 16 51 true)))
      (nd4
        (nd2 (lf 1 8033034 16 53 false) (lf 1 8033649 16 53 true))
        (nd2 (lf 1 8034673 16 45 false) (lf 1 8035738 16 47 true))
        (nd2 (lf 1 8036598 16 47 false) (lf 1 8037376 16 49 true))
        (nd2 (lf 1 8038298 16 45 false) (lf 1 8039404 16 43 true)))
      (nd4
        (nd2 (lf 1 8040346 16 53 false) (lf 1 8041247 16 45 true))
        (nd2 (lf 1 8042271 16 51 false) (lf 1 8042926 16 51 true))
        (nd2 (lf 1 8043766 16 47 false) (lf 1 8044687 16 49 true))
        (nd2 (lf 1 8045363 16 53 false) (lf 1 8046203 16 45 true))))
    (nd4
      (nd4
        (nd2 (lf 1 8047473 16 41 false) (lf 1 8048722 16 51 true))
        (nd2 (lf 1 8049377 16 49 false) (lf 1 8050196 16 49 true))
        (nd2 (lf 1 8050975 16 49 false) (lf 1 8051958 16 45 true))
        (nd2 (lf 1 8052961 16 49 false) (lf 1 8053637 16 55 true)))
      (nd4
        (nd2 (lf 1 8054538 16 45 false) (lf 1 8055521 16 47 true))
        (nd2 (lf 1 8056259 16 49 false) (lf 1 8057283 16 43 true))
        (nd2 (lf 1 8058409 16 45 false) (lf 1 8059412 16 47 true))
        (nd2 (lf 1 8060314 16 49 false) (lf 1 8061071 16 53 true)))
      (nd4
        (nd2 (lf 1 8061809 16 51 false) (lf 1 8062546 16 51 true))
        (nd2 (lf 1 8063447 16 47 false) (lf 1 8064492 16 45 true))
        (nd2 (lf 1 8065475 16 47 false) (lf 1 8066396 16 45 true))
        (nd2 (lf 1 8067420 16 45 false) (lf 1 8068383 16 47 true)))
      (nd4
        (nd2 (lf 1 8069140 16 53 false) (lf 1 8069898 16 47 true))
        (nd2 (lf 1 8070943 16 45 false) (lf 1 8071967 16 49 true))
        (nd2 (lf 1 8072684 16 53 false) (lf 1 8073318 16 51 true))
        (nd2 (lf 1 8074179 16 47 false) (lf 1 8075325 16 43 true))))
    (nd2
      (nd4
        (nd2 (lf 1 8076493 16 43 false) (lf 1 8077517 16 49 true))
        (nd2 (lf 1 8078254 16 51 false) (lf 1 8079073 16 49 true))
        (nd2 (lf 1 8079892 16 51 false) (lf 1 8080691 16 49 true))
        (nd2 (lf 1 8081551 16 49 false) (lf 1 8082534 16 45 true)))
      (nd4
        (nd2 (lf 1 8083415 16 51 false) (lf 1 8084419 16 43 true))
        (nd2 (lf 1 8085504 16 51 false) (lf 1 8086098 16 51 true))
        (nd2 (lf 1 8087183 16 43 false) (lf 1 8088330 16 49 true))
        (nd2 (lf 1 8089047 16 51 false) (lf 1 8089825 16 49 true))))

private theorem certTree12d_ok :
    checkCertTree certTree12d = some (7989678, false, 8089825, true, 111) := by
  decide

/-- Block 12 yields 446 distinct critical-line zeros of `hardyZ` strictly inside
`(7686308 / 1024, 8089825 / 1024)`. -/
theorem zetaCert12_zeros :
    7686308 ≤ 8089825 ∧
      (if true then 0 < hardyZ (((7686308 : ℕ) : ℝ) / 1024)
        else hardyZ (((7686308 : ℕ) : ℝ) / 1024) < 0) ∧
      (if true then 0 < hardyZ (((8089825 : ℕ) : ℝ) / 1024)
        else hardyZ (((8089825 : ℕ) : ℝ) / 1024) < 0) ∧
      ∃ Z : Finset ℝ, Z.card = 446 ∧
        ∀ t ∈ Z, ((7686308 : ℕ) : ℝ) / 1024 < t ∧
          t < ((8089825 : ℕ) : ℝ) / 1024 ∧ hardyZ t = 0 := by
  have ha := certTree_zeros certTree12a certTree12a_ok
  have hb := certTree_zeros certTree12b certTree12b_ok
  have hc := certTree_zeros certTree12c certTree12c_ok
  have hd := certTree_zeros certTree12d certTree12d_ok
  have hab := stitch_cert_zeros (by omega) (by decide) ha hb
  have hcd := stitch_cert_zeros (by omega) (by decide) hc hd
  simpa only [Nat.reduceAdd] using stitch_cert_zeros (by omega) (by decide) hab hcd

end ExplicitPrimeAbundancy
