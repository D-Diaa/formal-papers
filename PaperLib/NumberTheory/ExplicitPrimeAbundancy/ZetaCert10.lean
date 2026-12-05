module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignEngine

/-!
# Certified Critical-Line Zero Block 10

Pure-`Nat` kernel-verified sign-change certificate block 10 for `hardyZ` on
`[6835057/1024, 7266591/1024]`, yielding 470 distinct critical-line zeros.
-/

@[expose] public section

namespace ExplicitPrimeAbundancy

private def lf (m t a n : ℕ) (b : Bool) : CertTree := .leaf m t a n b

private def nd2 (x y : CertTree) : CertTree := .node x y

private def nd3 (x y z : CertTree) : CertTree := .node (.node x y) z

private def nd4 (w x y z : CertTree) : CertTree := .node (.node w x) (.node y z)

private def certTree10a : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 6835057 16 42 true) (lf 1 6836019 16 50 false))
        (nd2 (lf 1 6836777 16 44 true) (lf 1 6837658 16 46 false))
        (nd2 (lf 1 6838395 16 46 true) (lf 1 6839153 16 44 false))
        (nd2 (lf 1 6840402 16 38 true) (lf 1 6841651 16 42 false)))
      (nd4
        (nd2 (lf 1 6842573 16 46 true) (lf 1 6843269 16 46 false))
        (nd2 (lf 1 6844170 16 42 true) (lf 1 6845133 16 44 false))
        (nd2 (lf 1 6845972 16 44 true) (lf 1 6846792 16 44 false))
        (nd2 (lf 1 6847816 16 42 true) (lf 1 6848778 16 48 false)))
      (nd4
        (nd2 (lf 1 6849475 16 44 true) (lf 1 6850519 16 40 false))
        (nd2 (lf 1 6851645 16 40 true) (lf 1 6852731 16 42 false))
        (nd2 (lf 1 6853652 16 46 true) (lf 1 6854390 16 50 false))
        (nd2 (lf 1 6855107 16 46 true) (lf 1 6856049 16 44 false)))
      (nd4
        (nd2 (lf 1 6856827 16 50 true) (lf 1 6857851 16 40 false))
        (nd2 (lf 1 6858895 16 42 true) (lf 1 6859919 16 40 false))
        (nd2 (lf 1 6861025 16 42 true) (lf 1 6861926 16 48 false))
        (nd2 (lf 1 6862438 16 50 true) (lf 1 6863503 16 40 false))))
    (nd4
      (nd4
        (nd2 (lf 1 6864630 16 44 true) (lf 1 6865469 16 48 false))
        (nd2 (lf 1 6866186 16 46 true) (lf 1 6866903 16 46 false))
        (nd2 (lf 1 6867948 16 40 true) (lf 1 6869115 16 40 false))
        (nd2 (lf 1 6870200 16 42 true) (lf 1 6871142 16 44 false)))
      (nd4
        (nd2 (lf 1 6872044 16 44 true) (lf 1 6872863 16 48 false))
        (nd2 (lf 1 6873539 16 48 true) (lf 1 6874440 16 44 false))
        (nd2 (lf 1 6875361 16 44 true) (lf 1 6876385 16 40 false))
        (nd2 (lf 1 6877389 16 44 true) (lf 1 6878351 16 42 false)))
      (nd4
        (nd2 (lf 1 6879232 16 48 true) (lf 1 6880174 16 40 false))
        (nd2 (lf 1 6881280 16 42 true) (lf 1 6882120 16 50 false))
        (nd2 (lf 1 6882898 16 44 true) (lf 1 6883820 16 44 false))
        (nd2 (lf 1 6884639 16 46 true) (lf 1 6885499 16 44 false)))
      (nd4
        (nd2 (lf 1 6886236 16 46 true) (lf 1 6887547 16 38 false))
        (nd2 (lf 1 6888919 16 46 true) (lf 1 6889492 16 52 false))
        (nd2 (lf 1 6890353 16 44 true) (lf 1 6891213 16 50 false))
        (nd2 (lf 1 6892012 16 44 true) (lf 1 6893015 16 42 false))))
    (nd4
      (nd4
        (nd2 (lf 1 6893998 16 44 true) (lf 1 6894776 16 50 false))
        (nd2 (lf 1 6895636 16 42 true) (lf 1 6896742 16 40 false))
        (nd2 (lf 1 6897746 16 44 true) (lf 1 6898688 16 42 false))
        (nd2 (lf 1 6899671 16 46 true) (lf 1 6900593 16 42 false)))
      (nd4
        (nd2 (lf 1 6901576 16 48 true) (lf 2 6902104 16 68 false))
        (nd2 (lf 1 6902825 16 46 true) (lf 1 6903910 16 40 false))
        (nd2 (lf 1 6905016 16 42 true) (lf 1 6906040 16 42 false))
        (nd2 (lf 1 6907044 16 42 true) (lf 1 6907986 16 44 false)))
      (nd4
        (nd2 (lf 1 6908826 16 46 true) (lf 1 6909604 16 46 false))
        (nd2 (lf 1 6910525 16 44 true) (lf 1 6911549 16 42 false))
        (nd2 (lf 1 6912410 16 50 true) (lf 1 6913249 16 44 false))
        (nd2 (lf 1 6914048 16 48 true) (lf 1 6914990 16 40 false)))
      (nd4
        (nd2 (lf 1 6916178 16 40 true) (lf 1 6917366 16 42 false))
        (nd2 (lf 1 6918267 16 50 true) (lf 1 6918861 16 48 false))
        (nd2 (lf 1 6919700 16 44 true) (lf 1 6920684 16 44 false))
        (nd2 (lf 1 6921503 16 48 true) (lf 1 6922301 16 44 false))))
    (nd3
      (nd4
        (nd2 (lf 1 6923387 16 40 true) (lf 1 6924534 16 42 false))
        (nd2 (lf 1 6925496 16 44 true) (lf 1 6926275 16 44 false))
        (nd2 (lf 1 6927135 16 44 true) (lf 1 6928200 16 42 false))
        (nd2 (lf 1 6929224 16 50 true) (lf 1 6929879 16 46 false)))
      (nd4
        (nd2 (lf 1 6930760 16 44 true) (lf 1 6931640 16 44 false))
        (nd2 (lf 1 6932337 16 46 true) (lf 1 6933565 16 38 false))
        (nd2 (lf 1 6934733 16 44 true) (lf 1 6935634 16 42 false))
        (nd2 (lf 1 6936658 16 46 true) (lf 1 6937375 16 50 false)))
      (nd3
        (nd2 (lf 1 6938173 16 44 true) (lf 1 6938890 16 58 false))
        (nd2 (lf 1 6939976 16 40 true) (lf 1 6941061 16 46 false))
        (lf 1 6941839 16 44 true)))

private theorem certTree10a_ok :
    checkCertTree certTree10a = some (6835057, true, 6941839, true, 116) := by
  decide

private def certTree10b : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 6942638 16 44 false) (lf 1 6943785 16 40 true))
        (nd2 (lf 1 6944891 16 46 false) (lf 1 6945669 16 44 true))
        (nd2 (lf 1 6946652 16 44 false) (lf 1 6947594 16 46 true))
        (nd2 (lf 1 6948352 16 48 false) (lf 1 6949192 16 44 true)))
      (nd4
        (nd2 (lf 1 6949929 16 52 false) (lf 1 6950830 16 42 true))
        (nd2 (lf 1 6952018 16 40 false) (lf 1 6953226 16 42 true))
        (nd2 (lf 1 6954189 16 50 false) (lf 1 6954824 16 46 true))
        (nd2 (lf 1 6955684 16 44 false) (lf 1 6956626 16 44 true)))
      (nd4
        (nd2 (lf 1 6957609 16 44 false) (lf 1 6958510 16 44 true))
        (nd2 (lf 1 6959206 16 50 false) (lf 1 6960230 16 42 true))
        (nd2 (lf 1 6961213 16 46 false) (lf 1 6962053 16 42 true))
        (nd2 (lf 1 6963180 16 40 false) (lf 1 6964367 16 44 true)))
      (nd4
        (nd2 (lf 1 6965166 16 48 false) (lf 1 6965862 16 48 true))
        (nd2 (lf 1 6966702 16 46 false) (lf 1 6967460 16 48 true))
        (nd2 (lf 1 6968443 16 42 false) (lf 1 6969426 16 44 true))
        (nd2 (lf 1 6970429 16 40 false) (lf 1 6971535 16 42 true))))
    (nd4
      (nd4
        (nd2 (lf 1 6972457 16 44 false) (lf 1 6973317 16 44 true))
        (nd2 (lf 1 6974198 16 46 false) (lf 1 6974996 16 46 true))
        (nd2 (lf 1 6976020 16 42 false) (lf 1 6977065 16 46 true))
        (nd2 (lf 1 6977741 16 50 false) (lf 1 6978376 16 48 true)))
      (nd4
        (nd2 (lf 1 6979420 16 40 false) (lf 1 6980669 16 38 true))
        (nd2 (lf 1 6981857 16 46 false) (lf 1 6982554 16 46 true))
        (nd2 (lf 1 6983455 16 44 false) (lf 1 6984376 16 48 true))
        (nd2 (lf 1 6985093 16 48 false) (lf 1 6985892 16 46 true)))
      (nd4
        (nd2 (lf 1 6986895 16 42 false) (lf 1 6987919 16 42 true))
        (nd2 (lf 1 6988841 16 44 false) (lf 1 6989844 16 42 true))
        (nd2 (lf 1 6990787 16 46 false) (lf 1 6991626 16 42 true))
        (nd2 (lf 1 6992712 16 42 false) (lf 1 6993736 16 48 true)))
      (nd4
        (nd2 (lf 1 6994412 16 46 false) (lf 1 6995169 16 48 true))
        (nd2 (lf 1 6996070 16 44 false) (lf 1 6996972 16 44 true))
        (nd2 (lf 1 6997832 16 44 false) (lf 1 6999020 16 38 true))
        (nd2 (lf 1 7000228 16 44 false) (lf 1 7001129 16 46 true))))
    (nd4
      (nd4
        (nd2 (lf 1 7001887 16 54 false) (lf 1 7002440 16 48 true))
        (nd2 (lf 1 7003546 16 42 false) (lf 1 7004549 16 48 true))
        (nd2 (lf 1 7005368 16 44 false) (lf 1 7006310 16 44 true))
        (nd2 (lf 1 7007089 16 46 false) (lf 1 7008133 16 40 true)))
      (nd4
        (nd2 (lf 1 7009219 16 42 false) (lf 1 7010181 16 42 true))
        (nd2 (lf 1 7011144 16 44 false) (lf 1 7012024 16 44 true))
        (nd2 (lf 1 7012844 16 48 false) (lf 1 7013683 16 46 true))
        (nd2 (lf 1 7014400 16 58 false) (lf 1 7015178 16 44 true)))
      (nd4
        (nd2 (lf 1 7016448 16 38 false) (lf 1 7017636 16 48 true))
        (nd2 (lf 1 7018394 16 44 false) (lf 1 7019336 16 44 true))
        (nd2 (lf 1 7020278 16 44 false) (lf 1 7021076 16 48 true))
        (nd2 (lf 1 7021998 16 42 false) (lf 1 7022899 16 48 true)))
      (nd4
        (nd2 (lf 1 7023821 16 42 false) (lf 1 7024701 16 54 true))
        (nd2 (lf 1 7025398 16 44 false) (lf 1 7026422 16 42 true))
        (nd2 (lf 1 7027610 16 40 false) (lf 1 7028756 16 44 true))
        (nd2 (lf 1 7029596 16 46 false) (lf 1 7030395 16 48 true))))
    (nd3
      (nd4
        (nd2 (lf 1 7031091 16 48 false) (lf 1 7031910 16 44 true))
        (nd2 (lf 1 7032914 16 42 false) (lf 1 7033897 16 44 true))
        (nd2 (lf 1 7034675 16 46 false) (lf 1 7035802 16 40 true))
        (nd2 (lf 1 7036969 16 46 false) (lf 1 7037686 16 46 true)))
      (nd4
        (nd2 (lf 1 7038505 16 44 false) (lf 1 7039529 16 42 true))
        (nd2 (lf 1 7040594 16 44 false) (lf 1 7041434 16 50 true))
        (nd2 (lf 1 7042048 16 50 false) (lf 1 7042888 16 44 true))
        (nd2 (lf 1 7043809 16 44 false) (lf 1 7044895 16 40 true)))
      (nd3
        (nd2 (lf 1 7046083 16 40 false) (lf 1 7047168 16 46 true))
        (nd2 (lf 1 7047823 16 50 false) (lf 1 7048724 16 44 true))
        (nd2 (lf 1 7049646 16 50 false) (lf 1 7050260 16 48 true))))

private theorem certTree10b_ok :
    checkCertTree certTree10b = some (6942638, false, 7050260, true, 117) := by
  decide

private def certTree10c : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 7051284 16 42 false) (lf 1 7052349 16 44 true))
        (nd2 (lf 1 7053210 16 44 false) (lf 1 7054111 16 42 true))
        (nd2 (lf 1 7055012 16 44 false) (lf 1 7056097 16 40 true))
        (nd2 (lf 1 7057224 16 46 false) (lf 1 7057981 16 46 true)))
      (nd4
        (nd2 (lf 1 7058801 16 46 false) (lf 1 7059702 16 44 true))
        (nd2 (lf 1 7060603 16 46 false) (lf 1 7061238 16 58 true))
        (nd2 (lf 1 7062139 16 42 false) (lf 1 7063347 16 40 true))
        (nd2 (lf 1 7064535 16 42 false) (lf 1 7065477 16 46 true)))
      (nd4
        (nd2 (lf 1 7066194 16 48 false) (lf 1 7067013 16 44 true))
        (nd2 (lf 1 7067873 16 46 false) (lf 1 7068897 16 42 true))
        (nd2 (lf 1 7069901 16 48 false) (lf 1 7070577 16 48 true))
        (nd2 (lf 1 7071416 16 44 false) (lf 1 7072420 16 42 true)))
      (nd4
        (nd2 (lf 1 7073526 16 40 false) (lf 1 7074488 16 46 true))
        (nd2 (lf 1 7075471 16 42 false) (lf 1 7076577 16 48 true))
        (nd2 (lf 1 7077274 16 48 false) (lf 1 7077908 16 54 true))
        (nd2 (lf 1 7078748 16 44 false) (lf 1 7079711 16 44 true))))
    (nd4
      (nd4
        (nd2 (lf 1 7080735 16 42 false) (lf 1 7081759 16 42 true))
        (nd2 (lf 1 7082721 16 42 false) (lf 1 7083745 16 42 true))
        (nd2 (lf 1 7084626 16 48 false) (lf 1 7085384 16 44 true))
        (nd2 (lf 1 7086408 16 42 false) (lf 1 7087329 16 48 true)))
      (nd4
        (nd2 (lf 1 7088128 16 44 false) (lf 1 7089050 16 46 true))
        (nd2 (lf 1 7089889 16 46 false) (lf 1 7090504 16 50 true))
        (nd2 (lf 1 7091835 16 38 false) (lf 1 7093166 16 46 true))
        (nd2 (lf 1 7093924 16 46 false) (lf 1 7094682 16 48 true)))
      (nd4
        (nd2 (lf 1 7095501 16 46 false) (lf 1 7096402 16 46 true))
        (nd2 (lf 1 7097283 16 46 false) (lf 1 7098081 16 46 true))
        (nd2 (lf 1 7099085 16 42 false) (lf 1 7100129 16 44 true))
        (nd2 (lf 1 7101051 16 44 false) (lf 1 7102013 16 42 true)))
      (nd4
        (nd2 (lf 1 7102894 16 46 false) (lf 1 7103898 16 42 true))
        (nd2 (lf 1 7104922 16 48 false) (lf 1 7105720 16 46 true))
        (nd2 (lf 1 7106560 16 50 false) (lf 1 7107154 16 50 true))
        (nd2 (lf 1 7108137 16 42 false) (lf 1 7109140 16 42 true))))
    (nd4
      (nd4
        (nd2 (lf 1 7110246 16 40 false) (lf 1 7111332 16 44 true))
        (nd2 (lf 1 7112274 16 44 false) (lf 1 7113196 16 52 true))
        (nd2 (lf 1 7113830 16 48 false) (lf 1 7114588 16 46 true))
        (nd2 (lf 1 7115674 16 42 false) (lf 1 7116780 16 44 true)))
      (nd4
        (nd2 (lf 1 7117476 16 58 false) (lf 1 7118193 16 44 true))
        (nd2 (lf 1 7119319 16 40 false) (lf 1 7120364 16 44 true))
        (nd2 (lf 1 7121367 16 42 false) (lf 1 7122432 16 48 true))
        (nd2 (lf 1 7123128 16 46 false) (lf 1 7124050 16 44 true)))
      (nd4
        (nd2 (lf 1 7124890 16 56 false) (lf 1 7125586 16 46 true))
        (nd2 (lf 1 7126467 16 44 false) (lf 1 7127470 16 42 true))
        (nd2 (lf 1 7128678 16 40 false) (lf 1 7129846 16 54 true))
        (nd2 (lf 1 7130440 16 46 false) (lf 1 7131279 16 44 true)))
      (nd4
        (nd2 (lf 1 7132303 16 42 false) (lf 1 7133286 16 46 true))
        (nd2 (lf 1 7134024 16 48 false) (lf 1 7134945 16 44 true))
        (nd2 (lf 1 7135805 16 48 false) (lf 1 7136686 16 44 true))
        (nd2 (lf 1 7137546 16 46 false) (lf 1 7138673 16 40 true))))
    (nd3
      (nd4
        (nd2 (lf 1 7139881 16 42 false) (lf 1 7140803 16 50 true))
        (nd2 (lf 1 7141519 16 46 false) (lf 1 7142339 16 48 true))
        (nd2 (lf 1 7143096 16 48 false) (lf 1 7143956 16 44 true))
        (nd2 (lf 1 7145021 16 42 false) (lf 1 7145984 16 46 true)))
      (nd4
        (nd2 (lf 1 7146844 16 44 false) (lf 1 7147889 16 42 true))
        (nd2 (lf 1 7148974 16 43 false) (lf 1 7149752 16 49 true))
        (nd2 (lf 1 7150551 16 45 false) (lf 1 7151636 16 43 true))
        (nd2 (lf 1 7152620 16 53 false) (lf 1 7153275 16 47 true)))
      (nd3
        (nd2 (lf 1 7154094 16 47 false) (lf 1 7154770 16 49 true))
        (nd2 (lf 1 7155978 16 39 false) (lf 1 7157228 16 41 true))
        (nd2 (lf 1 7158149 16 47 false) (lf 1 7159030 16 43 true))))

private theorem certTree10c_ok :
    checkCertTree certTree10c = some (7051284, false, 7159030, true, 117) := by
  decide

private def certTree10d : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 7159910 16 53 false) (lf 1 7160607 16 47 true))
        (nd2 (lf 1 7161508 16 45 false) (lf 1 7162450 16 45 true))
        (nd2 (lf 1 7163331 16 45 false) (lf 1 7164293 16 43 true))
        (nd2 (lf 1 7165276 16 43 false) (lf 1 7166116 16 45 true)))
      (nd4
        (nd2 (lf 1 7167099 16 41 false) (lf 1 7168164 16 43 true))
        (nd2 (lf 1 7169208 16 43 false) (lf 1 7170109 16 51 true))
        (nd2 (lf 1 7170601 16 55 false) (lf 1 7171543 16 43 true))
        (nd2 (lf 1 7172567 16 45 false) (lf 2 7173193 12 126 true)))
      (nd4
        (nd2 (lf 1 7174267 16 41 false) (lf 1 7175516 16 41 true))
        (nd2 (lf 1 7176602 16 45 false) (lf 1 7177318 16 49 true))
        (nd2 (lf 1 7178117 16 45 false) (lf 1 7178957 16 47 true))
        (nd2 (lf 1 7179919 16 43 false) (lf 1 7180943 16 45 true)))
      (nd4
        (nd2 (lf 1 7181763 16 49 false) (lf 1 7182541 16 45 true))
        (nd2 (lf 1 7183340 16 45 false) (lf 1 7184445 16 41 true))
        (nd2 (lf 1 7185613 16 41 false) (lf 1 7186575 16 45 true))
        (nd2 (lf 1 7187415 16 45 false) (lf 1 7188357 16 45 true))))
    (nd4
      (nd4
        (nd2 (lf 1 7189197 16 49 false) (lf 1 7189873 16 49 true))
        (nd2 (lf 1 7190569 16 47 false) (lf 1 7191757 16 41 true))
        (nd2 (lf 1 7192822 16 47 false) (lf 1 7193702 16 43 true))
        (nd2 (lf 1 7194747 16 43 false) (lf 1 7195607 16 45 true)))
      (nd4
        (nd2 (lf 1 7196529 16 43 false) (lf 1 7197430 16 47 true))
        (nd2 (lf 1 7198310 16 43 false) (lf 1 7199252 16 47 true))
        (nd2 (lf 1 7200072 16 47 false) (lf 1 7200829 16 47 true))
        (nd2 (lf 1 7201710 16 43 false) (lf 1 7202693 16 43 true)))
      (nd4
        (nd2 (lf 1 7203901 16 39 false) (lf 1 7205151 16 47 true))
        (nd2 (lf 1 7205806 16 49 false) (lf 1 7206482 16 49 true))
        (nd2 (lf 1 7207342 16 45 false) (lf 1 7208264 16 45 true))
        (nd2 (lf 1 7209226 16 43 false) (lf 1 7210086 16 47 true)))
      (nd4
        (nd2 (lf 1 7210947 16 43 false) (lf 1 7212032 16 41 true))
        (nd2 (lf 1 7213117 16 45 false) (lf 1 7213814 16 57 true))
        (nd2 (lf 1 7214817 16 41 false) (lf 1 7215944 16 45 true))
        (nd2 (lf 1 7216722 16 47 false) (lf 1 7217562 16 47 true))))
    (nd4
      (nd4
        (nd2 (lf 1 7218299 16 53 false) (lf 1 7219077 16 45 true))
        (nd2 (lf 1 7219978 16 43 false) (lf 1 7221166 16 39 true))
        (nd2 (lf 1 7222354 16 43 false) (lf 1 7223173 16 45 true))
        (nd2 (lf 1 7224074 16 43 false) (lf 1 7224996 16 49 true)))
      (nd4
        (nd2 (lf 1 7225672 16 49 false) (lf 1 7226552 16 45 true))
        (nd2 (lf 1 7227535 16 43 false) (lf 1 7228559 16 43 true))
        (nd2 (lf 2 7229374 16 70 false) (lf 1 7230034 16 45 true))
        (nd2 (lf 1 7231201 16 41 false) (lf 1 7232389 16 43 true)))
      (nd4
        (nd2 (lf 1 7233331 16 47 false) (lf 1 7234150 16 45 true))
        (nd2 (lf 1 7235031 16 49 false) (lf 1 7235830 16 47 true))
        (nd2 (lf 1 7236588 16 49 false) (lf 1 7237489 16 43 true))
        (nd2 (lf 1 7238328 16 47 false) (lf 1 7239475 16 39 true)))
      (nd4
        (nd2 (lf 1 7240622 16 45 false) (lf 1 7241503 16 43 true))
        (nd2 (lf 1 7242424 16 49 false) (lf 1 7243018 16 49 true))
        (nd2 (lf 1 7244083 16 41 false) (lf 1 7245210 16 47 true))
        (nd2 (lf 1 7245947 16 51 false) (lf 1 7246602 16 47 true))))
    (nd3
      (nd4
        (nd2 (lf 1 7247585 16 43 false) (lf 1 7248507 16 45 true))
        (nd2 (lf 1 7249490 16 41 false) (lf 1 7250616 16 41 true))
        (nd2 (lf 1 7251702 16 43 false) (lf 1 7252582 16 47 true))
        (nd2 (lf 1 7253320 16 49 false) (lf 1 7254016 16 49 true)))
      (nd4
        (nd2 (lf 1 7254876 16 45 false) (lf 1 7255859 16 43 true))
        (nd2 (lf 1 7256842 16 43 false) (lf 1 7257784 16 43 true))
        (nd2 (lf 1 7258747 16 43 false) (lf 1 7259689 16 43 true))
        (nd2 (lf 1 7260672 16 43 false) (lf 1 7261594 16 45 true)))
      (nd3
        (nd2 (lf 1 7262474 16 45 false) (lf 1 7263334 16 45 true))
        (nd2 (lf 1 7264276 16 45 false) (lf 1 7265157 16 53 true))
        (nd2 (lf 1 7265751 16 49 false) (lf 1 7266591 16 43 true))))

private theorem certTree10d_ok :
    checkCertTree certTree10d = some (7159910, false, 7266591, true, 117) := by
  decide

/-- Block 10 yields 470 distinct critical-line zeros of `hardyZ` strictly inside
`(6835057 / 1024, 7266591 / 1024)`. -/
theorem zetaCert10_zeros :
    6835057 ≤ 7266591 ∧
      (if true then 0 < hardyZ (((6835057 : ℕ) : ℝ) / 1024)
        else hardyZ (((6835057 : ℕ) : ℝ) / 1024) < 0) ∧
      (if true then 0 < hardyZ (((7266591 : ℕ) : ℝ) / 1024)
        else hardyZ (((7266591 : ℕ) : ℝ) / 1024) < 0) ∧
      ∃ Z : Finset ℝ, Z.card = 470 ∧
        ∀ t ∈ Z, ((6835057 : ℕ) : ℝ) / 1024 < t ∧
          t < ((7266591 : ℕ) : ℝ) / 1024 ∧ hardyZ t = 0 := by
  have ha := certTree_zeros certTree10a certTree10a_ok
  have hb := certTree_zeros certTree10b certTree10b_ok
  have hc := certTree_zeros certTree10c certTree10c_ok
  have hd := certTree_zeros certTree10d certTree10d_ok
  have hab := stitch_cert_zeros (by omega) (by decide) ha hb
  have hcd := stitch_cert_zeros (by omega) (by decide) hc hd
  simpa only [Nat.reduceAdd] using stitch_cert_zeros (by omega) (by decide) hab hcd

end ExplicitPrimeAbundancy
