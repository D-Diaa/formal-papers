module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignEngine

/-!
# Certified Critical-Line Zero Block 11

Pure-`Nat` kernel-verified sign-change certificate block 11 for `hardyZ` on
`[7267901/1024, 7685530/1024]`, yielding 458 distinct critical-line zeros.
-/

@[expose] public section

namespace ExplicitPrimeAbundancy

private def lf (m t a n : ℕ) (b : Bool) : CertTree := .leaf m t a n b

private def nd2 (x y : CertTree) : CertTree := .node x y

private def nd3 (x y z : CertTree) : CertTree := .node (.node x y) z

private def nd4 (w x y z : CertTree) : CertTree := .node (.node w x) (.node y z)

private def certTree11a : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 7267901 16 39 false) (lf 1 7269171 16 47 true))
        (nd2 (lf 1 7269949 16 45 false) (lf 1 7270666 16 57 true))
        (nd2 (lf 1 7271567 16 43 false) (lf 1 7272509 16 49 true))
        (nd2 (lf 1 7273185 16 47 false) (lf 1 7274230 16 43 true)))
      (nd4
        (nd2 (lf 1 7275192 16 51 false) (lf 1 7275950 16 45 true))
        (nd2 (lf 1 7277015 16 41 false) (lf 1 7277978 16 45 true))
        (nd2 (lf 1 7278879 16 43 false) (lf 1 7279964 16 43 true))
        (nd2 (lf 1 7281009 16 47 false) (lf 1 7281705 16 55 true)))
      (nd4
        (nd2 (lf 1 7282463 16 47 false) (lf 1 7283200 16 51 true))
        (nd2 (lf 1 7284122 16 43 false) (lf 1 7285187 16 43 true))
        (nd2 (lf 1 7286108 16 45 false) (lf 1 7287235 16 41 true))
        (nd2 (lf 1 7288381 16 51 false) (lf 1 7288996 16 47 true)))
      (nd4
        (nd2 (lf 1 7289795 16 47 false) (lf 1 7290675 16 45 true))
        (nd2 (lf 1 7291699 16 43 false) (lf 1 7292682 16 47 true))
        (nd2 (lf 1 7293399 16 49 false) (lf 1 7294218 16 45 true))
        (nd2 (lf 1 7295099 16 45 false) (lf 1 7296225 16 41 true))))
    (nd4
      (nd4
        (nd2 (lf 1 7297413 16 43 false) (lf 1 7298335 16 49 true))
        (nd2 (lf 1 7299133 16 45 false) (lf 1 7299932 16 49 true))
        (nd2 (lf 1 7300813 16 45 false) (lf 1 7301652 16 53 true))
        (nd2 (lf 1 7302308 16 47 false) (lf 1 7303414 16 41 true)))
      (nd4
        (nd2 (lf 1 7304581 16 43 false) (lf 1 7305564 16 45 true))
        (nd2 (lf 1 7306301 16 47 false) (lf 1 7307284 16 43 true))
        (nd2 (lf 1 7308247 16 47 false) (lf 1 7309148 16 43 true))
        (nd2 (lf 1 7310070 16 49 false) (lf 1 7310807 16 47 true)))
      (nd4
        (nd2 (lf 1 7311708 16 45 false) (lf 1 7312568 16 47 true))
        (nd2 (lf 1 7313306 16 47 false) (lf 1 7314534 16 39 true))
        (nd2 (lf 1 7315743 16 45 false) (lf 1 7316603 16 45 true))
        (nd2 (lf 1 7317524 16 49 false) (lf 1 7318262 16 49 true)))
      (nd4
        (nd2 (lf 1 7318835 16 57 false) (lf 1 7319921 16 43 true))
        (nd2 (lf 1 7320965 16 47 false) (lf 1 7321784 16 45 true))
        (nd2 (lf 1 7322604 16 47 false) (lf 1 7323648 16 41 true))
        (nd2 (lf 1 7324774 16 43 false) (lf 1 7325594 16 47 true))))
    (nd4
      (nd4
        (nd2 (lf 1 7326454 16 43 false) (lf 1 7327519 16 43 true))
        (nd2 (lf 1 7328502 16 49 false) (lf 1 7329096 16 51 true))
        (nd2 (lf 1 7329874 16 47 false) (lf 1 7330714 16 45 true))
        (nd2 (lf 1 7331697 16 43 false) (lf 1 7332884 16 41 true)))
      (nd4
        (nd2 (lf 1 7334052 16 45 false) (lf 1 7334789 16 49 true))
        (nd2 (lf 1 7335649 16 45 false) (lf 1 7336489 16 53 true))
        (nd2 (lf 1 7337370 16 43 false) (lf 1 7338271 16 49 true))
        (nd2 (lf 1 7339131 16 45 false) (lf 1 7340114 16 45 true)))
      (nd4
        (nd2 (lf 1 7340974 16 47 false) (lf 1 7341814 16 43 true))
        (nd2 (lf 1 7342776 16 43 false) (lf 1 7343964 16 41 true))
        (nd2 (lf 1 7345172 16 51 false) (lf 1 7345664 16 59 true))
        (nd2 (lf 1 7346524 16 45 false) (lf 1 7347425 16 49 true)))
      (nd4
        (nd2 (lf 1 7348204 16 47 false) (lf 1 7349043 16 45 true))
        (nd2 (lf 1 7350026 16 43 false) (lf 1 7351112 16 41 true))
        (nd2 (lf 1 7352197 16 43 false) (lf 1 7353160 16 47 true))
        (nd2 (lf 1 7353876 16 47 false) (lf 1 7354716 16 45 true))))
    (nd3
      (nd4
        (nd2 (lf 1 7355699 16 43 false) (lf 1 7356682 16 45 true))
        (nd2 (lf 1 7357583 16 47 false) (lf 1 7358341 16 55 true))
        (nd2 (lf 1 7358915 16 49 false) (lf 1 7360102 16 41 true))
        (nd2 (lf 1 7361249 16 43 false) (lf 1 7362232 16 43 true)))
      (nd4
        (nd2 (lf 1 7363215 16 45 false) (lf 1 7364076 16 47 true))
        (nd2 (lf 1 7364915 16 49 false) (lf 1 7365591 16 51 true))
        (nd2 (lf 1 7366349 16 47 false) (lf 1 7367434 16 43 true))
        (nd2 (lf 1 7368479 16 45 false) (lf 1 7369318 16 45 true)))
      (nd2 (lf 1 7370301 16 43 false) (lf 1 7371305 16 45 true)))

private theorem certTree11a_ok :
    checkCertTree certTree11a = some (7267901, false, 7371305, true, 113) := by
  decide

private def certTree11b : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 7372165 16 45 false) (lf 1 7373148 16 43 true))
        (nd2 (lf 1 7374131 16 49 false) (lf 1 7374889 16 47 true))
        (nd2 (lf 1 7375708 16 47 false) (lf 1 7376609 16 45 true))
        (nd2 (lf 1 7377428 16 49 false) (lf 1 7378145 16 45 true)))
      (nd4
        (nd2 (lf 1 7379436 16 39 false) (lf 1 7380726 16 45 true))
        (nd2 (lf 1 7381524 16 47 false) (lf 1 7382180 16 51 true))
        (nd2 (lf 1 7382999 16 45 false) (lf 1 7383941 16 45 true))
        (nd2 (lf 1 7384904 16 45 false) (lf 1 7385764 16 47 true)))
      (nd4
        (nd2 (lf 1 7386563 16 45 false) (lf 1 7387587 16 43 true))
        (nd2 (lf 1 7388488 16 49 false) (lf 1 7389471 16 41 true))
        (nd2 (lf 1 7390536 16 45 false) (lf 1 7391437 16 45 true))
        (nd2 (lf 1 7392420 16 45 false) (lf 1 7393300 16 49 true)))
      (nd4
        (nd2 (lf 1 7393915 16 55 false) (lf 1 7394714 16 45 true))
        (nd2 (lf 1 7395574 16 47 false) (lf 1 7396659 16 41 true))
        (nd2 (lf 1 7397806 16 43 false) (lf 1 7398707 16 45 true))
        (nd2 (lf 1 7399649 16 43 false) (lf 1 7400632 16 47 true))))
    (nd4
      (nd4
        (nd2 (lf 1 7401349 16 51 false) (lf 1 7402086 16 47 true))
        (nd2 (lf 1 7403192 16 43 false) (lf 1 7404216 16 61 true))
        (nd2 (lf 1 7404872 16 47 false) (lf 1 7405711 16 47 true))
        (nd2 (lf 1 7406551 16 45 false) (lf 1 7407759 16 39 true)))
      (nd4
        (nd2 (lf 1 7408927 16 47 false) (lf 1 7409766 16 45 true))
        (nd2 (lf 1 7410668 16 49 false) (lf 1 7411323 16 49 true))
        (nd2 (lf 1 7412244 16 45 false) (lf 1 7413043 16 51 true))
        (nd2 (lf 1 7413944 16 43 false) (lf 1 7414866 16 45 true)))
      (nd4
        (nd2 (lf 1 7415931 16 41 false) (lf 1 7417078 16 43 true))
        (nd2 (lf 1 7417897 16 53 false) (lf 1 7418573 16 47 true))
        (nd2 (lf 1 7419658 16 43 false) (lf 1 7420744 16 47 true))
        (nd2 (lf 1 7421501 16 47 false) (lf 1 7422239 16 49 true)))
      (nd4
        (nd2 (lf 1 7423078 16 45 false) (lf 1 7423959 16 47 true))
        (nd2 (lf 1 7424860 16 43 false) (lf 1 7425966 16 41 true))
        (nd2 (lf 1 7427154 16 43 false) (lf 1 7428137 16 49 true))
        (nd2 (lf 1 7428833 16 49 false) (lf 1 7429612 16 47 true))))
    (nd4
      (nd4
        (nd2 (lf 1 7430472 16 47 false) (lf 1 7431250 16 47 true))
        (nd2 (lf 1 7432315 16 43 false) (lf 1 7433380 16 47 true))
        (nd2 (lf 1 7433994 16 49 false) (lf 1 7434998 16 43 true))
        (nd2 (lf 1 7436124 16 43 false) (lf 1 7437087 16 45 true)))
      (nd4
        (nd2 (lf 1 7437988 16 45 false) (lf 1 7438848 16 49 true))
        (nd2 (lf 1 7439729 16 45 false) (lf 1 7440691 16 49 true))
        (nd2 (lf 2 7441301 16 71 false) (lf 1 7441981 16 47 true))
        (nd2 (lf 1 7443128 16 41 false) (lf 1 7444357 16 41 true)))
      (nd4
        (nd2 (lf 1 7445402 16 47 false) (lf 1 7446221 16 45 true))
        (nd2 (lf 1 7447060 16 51 false) (lf 1 7447839 16 45 true))
        (nd2 (lf 1 7448760 16 45 false) (lf 1 7449723 16 45 true))
        (nd2 (lf 1 7450563 16 49 false) (lf 1 7451423 16 45 true)))
      (nd4
        (nd2 (lf 1 7452283 16 47 false) (lf 1 7453266 16 43 true))
        (nd2 (lf 1 7454208 16 47 false) (lf 1 7455273 16 41 true))
        (nd2 (lf 1 7456420 16 45 false) (lf 1 7457239 16 49 true))
        (nd2 (lf 1 7457956 16 51 false) (lf 1 7458591 16 51 true))))
    (nd3
      (nd4
        (nd2 (lf 1 7459553 16 45 false) (lf 1 7460557 16 45 true))
        (nd2 (lf 1 7461356 16 47 false) (lf 1 7462441 16 41 true))
        (nd2 (lf 1 7463567 16 45 false) (lf 1 7464448 16 45 true))
        (nd2 (lf 1 7465308 16 47 false) (lf 1 7466045 16 49 true)))
      (nd4
        (nd2 (lf 1 7467049 16 43 false) (lf 1 7468073 16 47 true))
        (nd2 (lf 1 7468851 16 47 false) (lf 1 7469691 16 47 true))
        (nd2 (lf 1 7470408 16 49 false) (lf 1 7471288 16 43 true))
        (nd2 (lf 1 7472558 16 39 false) (lf 1 7473828 16 47 true)))
      (nd2
        (nd2 (lf 1 7474422 16 61 false) (lf 1 7475302 16 45 true))
        (lf 1 7476326 16 49 false)))

private theorem certTree11b_ok :
    checkCertTree certTree11b = some (7372165, false, 7476326, false, 114) := by
  decide

private def certTree11c : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 7476961 16 59 true) (lf 1 7477740 16 45 false))
        (nd2 (lf 1 7478702 16 45 true) (lf 1 7479747 16 43 false))
        (nd2 (lf 1 7480750 16 45 true) (lf 1 7481590 16 45 false))
        (nd2 (lf 1 7482532 16 43 true) (lf 1 7483535 16 43 false)))
      (nd4
        (nd2 (lf 1 7484477 16 45 true) (lf 1 7485399 16 45 false))
        (nd2 (lf 1 7486280 16 49 true) (lf 1 7487017 16 49 false))
        (nd2 (lf 1 7487836 16 47 true) (lf 1 7488696 16 45 false))
        (nd2 (lf 1 7489597 16 45 true) (lf 1 7490703 16 41 false)))
      (nd4
        (nd2 (lf 1 7491891 16 43 true) (lf 1 7492915 16 51 false))
        (nd2 (lf 1 7493571 16 49 true) (lf 1 7494267 16 51 false))
        (nd2 (lf 1 7495127 16 45 true) (lf 1 7496212 16 43 false))
        (nd2 (lf 1 7497175 16 49 true) (lf 1 7497892 16 47 false)))
      (nd4
        (nd2 (lf 1 7498691 16 47 true) (lf 1 7499817 16 41 false))
        (nd2 (lf 1 7500841 16 49 true) (lf 1 7501701 16 43 false))
        (nd2 (lf 1 7502766 16 43 true) (lf 1 7503729 16 47 false))
        (nd2 (lf 1 7504466 16 51 true) (lf 1 7505265 16 47 false))))
    (nd4
      (nd4
        (nd2 (lf 1 7506104 16 49 true) (lf 1 7506739 16 51 false))
        (nd2 (lf 1 7507907 16 41 true) (lf 1 7509053 16 43 false))
        (nd2 (lf 1 7510036 16 43 true) (lf 1 7510938 16 49 false))
        (nd2 (lf 1 7511695 16 47 true) (lf 1 7512678 16 45 false)))
      (nd4
        (nd2 (lf 1 7513580 16 53 true) (lf 1 7514317 16 45 false))
        (nd2 (lf 1 7515320 16 45 true) (lf 1 7516262 16 47 false))
        (nd2 (lf 1 7517020 16 49 true) (lf 1 7517716 16 47 false))
        (nd2 (lf 1 7518925 16 41 true) (lf 1 7520154 16 43 false)))
      (nd4
        (nd2 (lf 1 7521096 16 45 true) (lf 1 7521874 16 55 false))
        (nd2 (lf 1 7522591 16 47 true) (lf 1 7523471 16 47 false))
        (nd2 (lf 1 7524270 16 49 true) (lf 1 7525171 16 45 false))
        (nd2 (lf 1 7526195 16 43 true) (lf 1 7527096 16 45 false)))
      (nd4
        (nd2 (lf 1 7528161 16 41 true) (lf 1 7529226 16 55 false))
        (nd2 (lf 1 7529923 16 45 true) (lf 1 7530762 16 47 false))
        (nd2 (lf 1 7531807 16 43 true) (lf 1 7532892 16 49 false))
        (nd2 (lf 1 7533568 16 51 true) (lf 1 7534182 16 51 false))))
    (nd4
      (nd4
        (nd2 (lf 1 7535124 16 45 true) (lf 1 7536087 16 45 false))
        (nd2 (lf 1 7537193 16 41 true) (lf 1 7538299 16 45 false))
        (nd2 (lf 1 7539220 16 45 true) (lf 1 7540142 16 49 false))
        (nd2 (lf 1 7540879 16 49 true) (lf 1 7541576 16 49 false)))
      (nd4
        (nd2 (lf 1 7542497 16 45 true) (lf 1 7543542 16 43 false))
        (nd2 (lf 1 7544402 16 53 true) (lf 1 7545324 16 43 false))
        (nd2 (lf 1 7546245 16 51 true) (lf 1 7547126 16 43 false))
        (nd2 (lf 1 7548252 16 43 true) (lf 1 7549276 16 47 false)))
      (nd4
        (nd2 (lf 1 7550054 16 49 true) (lf 1 7550874 16 47 false))
        (nd2 (lf 1 7551754 16 47 true) (lf 1 7552553 16 49 false))
        (nd2 (lf 1 7553413 16 47 true) (lf 1 7554089 16 51 false))
        (nd2 (lf 1 7555379 16 39 true) (lf 1 7556710 16 47 false)))
      (nd4
        (nd2 (lf 1 7557345 16 51 true) (lf 1 7558164 16 45 false))
        (nd2 (lf 1 7559045 16 47 true) (lf 1 7559905 16 45 false))
        (nd2 (lf 1 7560868 16 45 true) (lf 1 7561789 16 47 false))
        (nd2 (lf 1 7562588 16 47 true) (lf 1 7563407 16 46 false))))
    (nd3
      (nd4
        (nd2 (lf 1 7564349 16 44 true) (lf 1 7565394 16 42 false))
        (nd2 (lf 1 7566418 16 44 true) (lf 1 7567442 16 44 false))
        (nd2 (lf 1 7568384 16 48 true) (lf 1 7569183 16 50 false))
        (nd2 (lf 1 7569940 16 50 true) (lf 2 7570489 16 72 false)))
      (nd4
        (nd2 (lf 1 7571579 16 42 true) (lf 1 7572664 16 44 false))
        (nd2 (lf 1 7573565 16 46 true) (lf 1 7574508 16 44 false))
        (nd2 (lf 1 7575593 16 44 true) (lf 1 7576535 16 50 false))
        (nd2 (lf 1 7577149 16 50 true) (lf 1 7578173 16 44 false)))
      (nd2
        (nd2 (lf 1 7579136 16 54 true) (lf 1 7579996 16 44 false))
        (lf 1 7580897 16 52 true)))

private theorem certTree11c_ok :
    checkCertTree certTree11c = some (7476961, true, 7580897, true, 114) := by
  decide

private def certTree11d : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 7581512 16 50 false) (lf 1 7582392 16 44 true))
        (nd2 (lf 1 7583539 16 42 false) (lf 1 7584748 16 42 true))
        (nd2 (lf 1 7585812 16 50 false) (lf 1 7586447 16 50 true))
        (nd2 (lf 1 7587185 16 48 false) (lf 1 7588127 16 46 true)))
      (nd4
        (nd2 (lf 1 7589028 16 48 false) (lf 1 7589765 16 48 true))
        (nd2 (lf 1 7590728 16 44 false) (lf 1 7591793 16 44 true))
        (nd2 (lf 1 7592755 16 46 false) (lf 1 7593677 16 44 true))
        (nd2 (lf 1 7594496 16 50 false) (lf 1 7595520 16 42 true)))
      (nd4
        (nd2 (lf 1 7596646 16 48 false) (lf 1 7597322 16 50 true))
        (nd2 (lf 1 7598080 16 48 false) (lf 1 7599002 16 46 true))
        (nd2 (lf 1 7599739 16 52 false) (lf 1 7600620 16 44 true))
        (nd2 (lf 1 7601746 16 42 false) (lf 1 7602893 16 42 true)))
      (nd4
        (nd2 (lf 1 7603855 16 46 false) (lf 1 7604716 16 46 true))
        (nd2 (lf 1 7605555 16 50 false) (lf 1 7606170 16 52 true))
        (nd2 (lf 1 7607112 16 44 false) (lf 1 7608218 16 44 true))
        (nd2 (lf 1 7609160 16 50 false) (lf 1 7609774 16 50 true))))
    (nd4
      (nd4
        (nd2 (lf 1 7610675 16 44 false) (lf 1 7611802 16 42 true))
        (nd2 (lf 1 7612908 16 44 false) (lf 1 7613768 16 48 true))
        (nd2 (lf 1 7614648 16 44 false) (lf 1 7615631 16 48 true))
        (nd2 (lf 1 7616389 16 52 false) (lf 1 7617065 16 50 true)))
      (nd4
        (nd2 (lf 1 7617905 16 46 false) (lf 1 7618847 16 44 true))
        (nd2 (lf 1 7619953 16 42 false) (lf 1 7621079 16 44 true))
        (nd2 (lf 1 7622021 16 50 false) (lf 1 7622717 16 48 true))
        (nd2 (lf 1 7623660 16 44 false) (lf 1 7624561 16 48 true)))
      (nd4
        (nd2 (lf 1 7625503 16 44 false) (lf 1 7626424 16 52 true))
        (nd2 (lf 1 7627059 16 48 false) (lf 1 7628063 16 44 true))
        (nd2 (lf 1 7628964 16 54 false) (lf 1 7629722 16 44 true))
        (nd2 (lf 1 7630971 16 40 false) (lf 1 7632220 16 50 true)))
      (nd4
        (nd2 (lf 1 7632916 16 48 false) (lf 1 7633715 16 50 true))
        (nd2 (lf 1 7634391 16 50 false) (lf 1 7635313 16 46 true))
        (nd2 (lf 1 7636214 16 48 false) (lf 1 7637156 16 44 true))
        (nd2 (lf 1 7638057 16 48 false) (lf 1 7639081 16 42 true))))
    (nd4
      (nd4
        (nd2 (lf 1 7640125 16 46 false) (lf 1 7640965 16 46 true))
        (nd2 (lf 1 7641887 16 46 false) (lf 1 7642726 16 48 true))
        (nd2 (lf 1 7643709 16 44 false) (lf 1 7644692 16 50 true))
        (nd2 (lf 1 7645389 16 50 false) (lf 1 7646106 16 48 true)))
      (nd4
        (nd2 (lf 1 7646843 16 48 false) (lf 1 7648113 16 40 true))
        (nd2 (lf 1 7649321 16 46 false) (lf 1 7650140 16 46 true))
        (nd2 (lf 1 7651062 16 46 false) (lf 1 7651901 16 48 true))
        (nd2 (lf 1 7652721 16 48 false) (lf 1 7653458 16 50 true)))
      (nd4
        (nd2 (lf 1 7654359 16 44 false) (lf 1 7655424 16 44 true))
        (nd2 (lf 1 7656325 16 50 false) (lf 1 7657083 16 46 true))
        (nd2 (lf 1 7658148 16 42 false) (lf 1 7659110 16 48 true))
        (nd2 (lf 1 7660073 16 42 false) (lf 1 7661179 16 46 true)))
      (nd4
        (nd2 (lf 1 7661978 16 50 false) (lf 1 7662592 16 52 true))
        (nd2 (lf 1 7663493 16 46 false) (lf 1 7664394 16 48 true))
        (nd2 (lf 1 7665152 16 46 false) (lf 1 7666156 16 42 true))
        (nd2 (lf 1 7667323 16 42 false) (lf 1 7668470 16 44 true))))
    (nd3
      (nd4
        (nd2 (lf 1 7669330 16 54 false) (lf 1 7669842 16 52 true))
        (nd2 (lf 1 7670764 16 44 false) (lf 1 7671849 16 44 true))
        (nd2 (lf 2 7672746 16 72 false) (lf 1 7673508 16 46 true))
        (nd2 (lf 1 7674388 16 48 false) (lf 1 7675187 16 46 true)))
      (nd4
        (nd2 (lf 1 7676232 16 42 false) (lf 1 7677317 16 44 true))
        (nd2 (lf 1 7678341 16 44 false) (lf 1 7679283 16 48 true))
        (nd2 (lf 1 7680082 16 48 false) (lf 1 7680942 16 48 true))
        (nd2 (lf 1 7681679 16 52 false) (lf 1 7682355 16 48 true)))
      (nd2
        (nd2 (lf 1 7683379 16 44 false) (lf 1 7684485 16 42 true))
        (lf 1 7685530 16 46 false)))

private theorem certTree11d_ok :
    checkCertTree certTree11d = some (7581512, false, 7685530, false, 114) := by
  decide

/-- Block 11 yields 458 distinct critical-line zeros of `hardyZ` strictly inside
`(7267901 / 1024, 7685530 / 1024)`. -/
theorem zetaCert11_zeros :
    7267901 ≤ 7685530 ∧
      (if false then 0 < hardyZ (((7267901 : ℕ) : ℝ) / 1024)
        else hardyZ (((7267901 : ℕ) : ℝ) / 1024) < 0) ∧
      (if false then 0 < hardyZ (((7685530 : ℕ) : ℝ) / 1024)
        else hardyZ (((7685530 : ℕ) : ℝ) / 1024) < 0) ∧
      ∃ Z : Finset ℝ, Z.card = 458 ∧
        ∀ t ∈ Z, ((7267901 : ℕ) : ℝ) / 1024 < t ∧
          t < ((7685530 : ℕ) : ℝ) / 1024 ∧ hardyZ t = 0 := by
  have ha := certTree_zeros certTree11a certTree11a_ok
  have hb := certTree_zeros certTree11b certTree11b_ok
  have hc := certTree_zeros certTree11c certTree11c_ok
  have hd := certTree_zeros certTree11d certTree11d_ok
  have hab := stitch_cert_zeros (by omega) (by decide) ha hb
  have hcd := stitch_cert_zeros (by omega) (by decide) hc hd
  simpa only [Nat.reduceAdd] using stitch_cert_zeros (by omega) (by decide) hab hcd

end ExplicitPrimeAbundancy
