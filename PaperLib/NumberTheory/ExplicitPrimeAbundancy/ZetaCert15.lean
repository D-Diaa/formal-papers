module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignEngine

/-!
# Certified Critical-Line Zero Block 15

Pure-`Nat` kernel-verified sign-change certificate block 15 for `hardyZ` on
`[8865546/1024, 9235456/1024]`, yielding 417 distinct critical-line zeros.
-/

@[expose] public section

namespace ExplicitPrimeAbundancy

private def lf (m t a n : ℕ) (b : Bool) : CertTree := .leaf m t a n b

private def nd2 (x y : CertTree) : CertTree := .node x y

private def nd3 (x y z : CertTree) : CertTree := .node (.node x y) z

private def nd4 (w x y z : CertTree) : CertTree := .node (.node w x) (.node y z)

private def certTree15a : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 8865546 16 48 true) (lf 1 8866447 16 48 false))
        (nd2 (lf 1 8867471 16 46 true) (lf 1 8868516 16 58 false))
        (nd2 (lf 1 8869069 16 56 true) (lf 1 8869765 16 54 false))
        (nd2 (lf 1 8870625 16 50 true) (lf 1 8871567 16 48 false)))
      (nd4
        (nd2 (lf 1 8872468 16 48 true) (lf 1 8873472 16 46 false))
        (nd2 (lf 1 8874557 16 46 true) (lf 1 8875602 16 50 false))
        (nd2 (lf 1 8876278 16 61 true) (lf 1 8876974 16 51 false))
        (nd2 (lf 1 8877875 16 49 true) (lf 1 8878920 16 47 false)))
      (nd4
        (nd2 (lf 1 8879841 16 69 true) (lf 1 8880497 16 51 false))
        (nd2 (lf 1 8881336 16 51 true) (lf 1 8882156 16 49 false))
        (nd2 (lf 1 8883220 16 45 true) (lf 1 8884388 16 45 false))
        (nd2 (lf 1 8885432 16 53 true) (lf 1 8886026 16 55 false)))
      (nd4
        (nd2 (lf 1 8886907 16 49 true) (lf 1 8887828 16 55 false))
        (nd2 (lf 1 8888525 16 53 true) (lf 1 8889242 16 53 false))
        (nd2 (lf 1 8890225 16 47 true) (lf 1 8891310 16 47 false))
        (nd2 (lf 1 8892314 16 49 true) (lf 1 8893174 16 49 false))))
    (nd4
      (nd4
        (nd2 (lf 1 8893952 16 51 true) (lf 1 8894935 16 47 false))
        (nd2 (lf 1 8895959 16 53 true) (lf 1 8896655 16 51 false))
        (nd2 (lf 1 8897556 16 49 true) (lf 1 8898458 16 51 false))
        (nd2 (lf 1 8899092 16 59 true) (lf 1 8899994 16 47 false)))
      (nd4
        (nd2 (lf 1 8900854 16 49 true) (lf 1 8902001 16 43 false))
        (nd2 (lf 1 8903188 16 49 true) (lf 1 8904008 16 49 false))
        (nd2 (lf 1 8904786 16 59 true) (lf 1 8905523 16 51 false))
        (nd2 (lf 1 8906220 16 59 true) (lf 1 8907203 16 47 false)))
      (nd4
        (nd2 (lf 1 8908268 16 49 true) (lf 1 8909066 16 51 false))
        (nd2 (lf 1 8909742 16 53 true) (lf 1 8910848 16 45 false))
        (nd2 (lf 1 8911954 16 51 true) (lf 1 8912650 16 51 false))
        (nd2 (lf 1 8913613 16 47 true) (lf 1 8914637 16 49 false)))
      (nd4
        (nd2 (lf 1 8915497 16 51 true) (lf 1 8916255 16 55 false))
        (nd2 (lf 1 8916869 16 55 true) (lf 1 8917729 16 49 false))
        (nd2 (lf 1 8918630 16 49 true) (lf 1 8919757 16 45 false))
        (nd2 (lf 1 8920883 16 49 true) (lf 1 8921723 16 51 false))))
    (nd4
      (nd4
        (nd2 (lf 1 8922583 16 49 true) (lf 1 8923341 16 57 false))
        (nd2 (lf 1 8924180 16 49 true) (lf 1 8925143 16 51 false))
        (nd2 (lf 1 8925901 16 51 true) (lf 1 8926822 16 49 false))
        (nd2 (lf 1 8927805 16 49 true) (lf 1 8928502 16 57 false)))
      (nd4
        (nd2 (lf 1 8929321 16 47 true) (lf 1 8930488 16 45 false))
        (nd2 (lf 1 8931635 16 49 true) (lf 1 8932475 16 51 false))
        (nd2 (lf 1 8933212 16 55 true) (lf 1 8933908 16 53 false))
        (nd2 (lf 1 8934830 16 49 true) (lf 1 8935670 16 53 false)))
      (nd4
        (nd2 (lf 1 8936387 16 51 true) (lf 1 8937411 16 45 false))
        (nd2 (lf 1 8938516 16 47 true) (lf 1 8939479 16 49 false))
        (nd2 (lf 1 8940380 16 49 true) (lf 1 8941220 16 55 false))
        (nd2 (lf 1 8941875 16 51 true) (lf 1 8942940 16 47 false)))
      (nd4
        (nd2 (lf 1 8943964 16 53 true) (lf 1 8944681 16 53 false))
        (nd2 (lf 1 8945418 16 53 true) (lf 1 8946135 16 51 false))
        (nd2 (lf 1 8947118 16 47 true) (lf 1 8948285 16 45 false))
        (nd2 (lf 1 8949289 16 55 true) (lf 1 8950170 16 47 false))))
    (nd4
      (nd2 (lf 1 8951153 16 53 true) (lf 1 8951890 16 53 false))
      (nd2 (lf 1 8952586 16 57 true) (lf 1 8953283 16 53 false))
      (nd2 (lf 1 8954327 16 47 true) (lf 1 8955351 16 49 false))
      (nd2 (lf 1 8956129 16 53 true) (lf 1 8957092 16 47 false)))

private theorem certTree15a_ok :
    checkCertTree certTree15a = some (8865546, true, 8957092, false, 103) := by
  decide

private def certTree15b : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 8958054 16 51 true) (lf 1 8958935 16 47 false))
        (nd2 (lf 1 8959898 16 49 true) (lf 1 8960819 16 49 false))
        (nd2 (lf 1 8961700 16 53 true) (lf 1 8962417 16 53 false))
        (nd2 (lf 1 8963297 16 49 true) (lf 1 8964116 16 55 false)))
      (nd4
        (nd2 (lf 1 8964813 16 51 true) (lf 1 8965755 16 47 false))
        (nd2 (lf 1 8967004 16 43 true) (lf 1 8968274 16 55 false))
        (nd2 (lf 1 8968786 16 57 true) (lf 1 8969482 16 53 false))
        (nd2 (lf 1 8970445 16 49 true) (lf 1 8971325 16 53 false)))
      (nd4
        (nd2 (lf 1 8972145 16 49 true) (lf 1 8973107 16 49 false))
        (nd2 (lf 1 8973844 16 59 true) (lf 1 8974766 16 47 false))
        (nd2 (lf 1 8975749 16 49 true) (lf 1 8976630 16 47 false))
        (nd2 (lf 1 8977654 16 47 true) (lf 1 8978678 16 49 false)))
      (nd4
        (nd2 (lf 1 8979538 16 53 true) (lf 1 8980316 16 51 false))
        (nd2 (lf 1 8981135 16 55 true) (lf 1 8981729 16 59 false))
        (nd2 (lf 1 8982548 16 49 true) (lf 1 8983695 16 45 false))
        (nd2 (lf 1 8984699 16 53 true) (lf 1 8985600 16 47 false))))
    (nd4
      (nd4
        (nd2 (lf 1 8986624 16 49 true) (lf 1 8987484 16 49 false))
        (nd2 (lf 1 8988303 16 53 true) (lf 1 8988979 16 55 false))
        (nd2 (lf 1 8989962 16 47 true) (lf 1 8990986 16 51 false))
        (nd2 (lf 1 8991805 16 53 true) (lf 1 8992481 16 53 false)))
      (nd4
        (nd2 (lf 1 8993219 16 51 true) (lf 1 8994304 16 45 false))
        (nd2 (lf 1 8995471 16 45 true) (lf 1 8996495 16 51 false))
        (nd2 (lf 1 8997294 16 51 true) (lf 1 8998093 16 55 false))
        (nd2 (lf 1 8998810 16 53 true) (lf 1 8999649 16 51 false)))
      (nd4
        (nd2 (lf 1 9000550 16 51 true) (lf 1 9001308 16 53 false))
        (nd2 (lf 1 9002291 16 47 true) (lf 1 9003377 16 47 false))
        (nd2 (lf 1 9004339 16 49 true) (lf 1 9005179 16 51 false))
        (nd2 (lf 1 9005916 16 53 true) (lf 1 9006940 16 47 false)))
      (nd4
        (nd2 (lf 1 9008026 16 53 true) (lf 1 9008742 16 55 false))
        (nd2 (lf 1 9009377 16 55 true) (lf 1 9010278 16 49 false))
        (nd2 (lf 1 9011200 16 51 true) (lf 1 9011876 16 53 false))
        (nd2 (lf 1 9013064 16 43 true) (lf 1 9014252 16 49 false))))
    (nd4
      (nd4
        (nd2 (lf 1 9015091 16 51 true) (lf 1 9015951 16 51 false))
        (nd2 (lf 1 9016709 16 57 true) (lf 1 9017324 16 53 false))
        (nd2 (lf 1 9018286 16 49 true) (lf 1 9019249 16 51 false))
        (nd2 (lf 1 9020191 16 49 true) (lf 1 9021051 16 55 false)))
      (nd4
        (nd2 (lf 1 9021727 16 51 true) (lf 1 9022853 16 45 false))
        (nd2 (lf 1 9023918 16 51 true) (lf 1 9024758 16 49 false))
        (nd2 (lf 1 9025618 16 53 true) (lf 1 9026499 16 49 false))
        (nd2 (lf 1 9027482 16 53 true) (lf 1 9028055 16 65 false)))
      (nd4
        (nd2 (lf 1 9028813 16 51 true) (lf 1 9029612 16 51 false))
        (nd2 (lf 1 9030758 16 45 true) (lf 1 9031946 16 47 false))
        (nd2 (lf 1 9032827 16 51 true) (lf 1 9033626 16 49 false))
        (nd2 (lf 1 9034445 16 53 true) (lf 1 9035244 16 51 false)))
      (nd4
        (nd2 (lf 1 9036165 16 49 true) (lf 1 9037066 16 49 false))
        (nd2 (lf 1 9037926 16 51 true) (lf 1 9038705 16 51 false))
        (nd2 (lf 1 9039565 16 49 true) (lf 1 9040548 16 47 false))
        (nd2 (lf 1 9041408 16 51 true) (lf 1 9042493 16 45 false))))
    (nd2
      (nd4
        (nd2 (lf 1 9043681 16 53 true) (lf 1 9044357 16 55 false))
        (nd2 (lf 1 9045012 16 55 true) (lf 1 9045832 16 51 false))
        (nd2 (lf 1 9046630 16 53 true) (lf 1 9047593 16 47 false))
        (nd2 (lf 1 9048474 16 53 true) (lf 1 9049375 16 47 false)))
      (lf 1 9050481 16 45 true))

private theorem certTree15b_ok :
    checkCertTree certTree15b = some (8958054, true, 9050481, true, 104) := by
  decide

private def certTree15c : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 9051525 16 51 false) (lf 1 9052160 16 57 true))
        (nd2 (lf 1 9053020 16 49 false) (lf 1 9053983 16 51 true))
        (nd2 (lf 1 9054863 16 49 false) (lf 1 9055805 16 51 true))
        (nd2 (lf 1 9056584 16 67 false) (lf 1 9057260 16 51 true)))
      (nd4
        (nd2 (lf 1 9057997 16 53 false) (lf 1 9059144 16 45 true))
        (nd2 (lf 1 9060352 16 47 false) (lf 1 9061315 16 53 true))
        (nd2 (lf 1 9062011 16 53 false) (lf 1 9062871 16 51 true))
        (nd2 (lf 1 9063793 16 51 false) (lf 1 9064468 16 65 true)))
      (nd4
        (nd2 (lf 1 9065165 16 51 false) (lf 1 9066271 16 47 true))
        (nd2 (lf 1 9067274 16 55 false) (lf 1 9068073 16 49 true))
        (nd2 (lf 1 9068974 16 51 false) (lf 1 9069937 16 47 true))
        (nd2 (lf 1 9070899 16 51 false) (lf 1 9071800 16 49 true)))
      (nd4
        (nd2 (lf 1 9072742 16 51 false) (lf 1 9073521 16 59 true))
        (nd2 (lf 1 9074237 16 51 false) (lf 1 9075098 16 51 true))
        (nd2 (lf 1 9075896 16 51 false) (lf 1 9076736 16 49 true))
        (nd2 (lf 1 9077842 16 45 false) (lf 1 9078989 16 47 true))))
    (nd4
      (nd4
        (nd2 (lf 1 9079972 16 51 false) (lf 1 9080750 16 61 true))
        (nd2 (lf 1 9081303 16 55 false) (lf 1 9082163 16 51 true))
        (nd2 (lf 1 9083228 16 47 false) (lf 1 9084252 16 55 true))
        (nd2 (lf 1 9084785 16 59 false) (lf 1 9085706 16 47 true)))
      (nd4
        (nd2 (lf 1 9086648 16 49 false) (lf 1 9087611 16 47 true))
        (nd2 (lf 1 9088635 16 47 false) (lf 1 9089536 16 49 true))
        (nd2 (lf 1 9090499 16 49 false) (lf 2 9091436 16 78 true))
        (nd2 (lf 1 9091973 16 55 false) (lf 1 9092874 16 51 true)))
      (nd4
        (nd2 (lf 1 9093612 16 59 false) (lf 1 9094451 16 49 true))
        (nd2 (lf 1 9095578 16 45 false) (lf 1 9096684 16 47 true))
        (nd2 (lf 1 9097523 16 57 false) (lf 1 9098322 16 49 true))
        (nd2 (lf 1 9099305 16 49 false) (lf 1 9100104 16 55 true)))
      (nd4
        (nd2 (lf 1 9100923 16 49 false) (lf 1 9101824 16 51 true))
        (nd2 (lf 1 9102725 16 49 false) (lf 1 9103606 16 53 true))
        (nd2 (lf 1 9104323 16 51 false) (lf 1 9105019 16 53 true))
        (nd2 (lf 1 9106248 16 43 false) (lf 1 9107497 16 49 true))))
    (nd4
      (nd4
        (nd2 (lf 1 9108296 16 55 false) (lf 1 9109053 16 51 true))
        (nd2 (lf 1 9109832 16 57 false) (lf 1 9110651 16 51 true))
        (nd2 (lf 1 9111409 16 57 false) (lf 1 9112330 16 49 true))
        (nd2 (lf 1 9113293 16 49 false) (lf 1 9114132 16 49 true)))
      (nd4
        (nd2 (lf 1 9115177 16 45 false) (lf 1 9116242 16 51 true))
        (nd2 (lf 1 9116938 16 55 false) (lf 1 9117737 16 49 true))
        (nd2 (lf 1 9118802 16 47 false) (lf 1 9119785 16 55 true))
        (nd2 (lf 1 9120522 16 53 false) (lf 1 9121239 16 61 true)))
      (nd4
        (nd2 (lf 1 9121874 16 53 false) (lf 1 9122939 16 47 true))
        (nd2 (lf 1 9123922 16 49 false) (lf 1 9124946 16 45 true))
        (nd2 (lf 1 9126052 16 49 false) (lf 1 9126912 16 53 true))
        (nd2 (lf 1 9127649 16 53 false) (lf 1 9128387 16 55 true)))
      (nd4
        (nd2 (lf 1 9129185 16 51 false) (lf 1 9130086 16 49 true))
        (nd2 (lf 1 9131069 16 49 false) (lf 1 9132012 16 53 true))
        (nd2 (lf 1 9132687 16 53 false) (lf 1 9133691 16 47 true))
        (nd2 (lf 1 9134633 16 51 false) (lf 1 9135636 16 45 true))))
    (nd4
      (nd2 (lf 1 9136742 16 53 false) (lf 1 9137357 16 57 true))
      (nd2 (lf 1 9138156 16 51 false) (lf 1 9139118 16 51 true))
      (nd2 (lf 1 9139896 16 57 false) (lf 1 9140531 16 53 true))
      (nd2 (lf 1 9141412 16 49 false) (lf 1 9142641 16 45 true)))

private theorem certTree15c_ok :
    checkCertTree certTree15c = some (9051525, false, 9142641, true, 103) := by
  decide

private def certTree15d : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 9143828 16 53 false) (lf 1 9144525 16 51 true))
        (nd2 (lf 1 9145344 16 53 false) (lf 1 9146143 16 51 true))
        (nd2 (lf 1 9147044 16 49 false) (lf 1 9147986 16 51 true))
        (nd2 (lf 1 9148805 16 51 false) (lf 1 9149665 16 51 true)))
      (nd4
        (nd2 (lf 1 9150444 16 53 false) (lf 1 9151263 16 49 true))
        (nd2 (lf 1 9152307 16 47 false) (lf 1 9153331 16 47 true))
        (nd2 (lf 1 9154314 16 49 false) (lf 1 9155256 16 51 true))
        (nd2 (lf 1 9156137 16 53 false) (lf 1 9156854 16 61 true)))
      (nd4
        (nd2 (lf 1 9157345 16 59 false) (lf 1 9158369 16 47 true))
        (nd2 (lf 1 9159352 16 49 false) (lf 1 9160294 16 47 true))
        (nd2 (lf 1 9161196 16 51 false) (lf 1 9162179 16 47 true))
        (nd2 (lf 1 9163203 16 51 false) (lf 1 9164022 16 51 true)))
      (nd4
        (nd2 (lf 1 9164677 16 55 false) (lf 1 9165701 16 47 true))
        (nd2 (lf 1 9166725 16 55 false) (lf 1 9167401 16 53 true))
        (nd2 (lf 1 9168179 16 53 false) (lf 1 9169019 16 51 true))
        (nd2 (lf 1 9169736 16 53 false) (lf 1 9170964 16 43 true))))
    (nd4
      (nd4
        (nd2 (lf 1 9172214 16 49 false) (lf 1 9172992 16 53 true))
        (nd2 (lf 1 9173709 16 53 false) (lf 1 9174508 16 53 true))
        (nd2 (lf 1 9175368 16 51 false) (lf 1 9176207 16 51 true))
        (nd2 (lf 1 9177047 16 51 false) (lf 1 9177887 16 51 true)))
      (nd4
        (nd2 (lf 1 9178931 16 47 false) (lf 1 9179914 16 53 true))
        (nd2 (lf 1 9180672 16 49 false) (lf 1 9181594 16 49 true))
        (nd2 (lf 1 9182618 16 47 false) (lf 1 9183621 16 53 true))
        (nd2 (lf 1 9184379 16 53 false) (lf 1 9185137 16 55 true)))
      (nd4
        (nd2 (lf 1 9185915 16 53 false) (lf 1 9186775 16 51 true))
        (nd2 (lf 1 9187512 16 53 false) (lf 1 9188557 16 45 true))
        (nd2 (lf 1 9189663 16 47 false) (lf 1 9190687 16 47 true))
        (nd2 (lf 1 9191608 16 59 false) (lf 1 9192284 16 51 true)))
      (nd4
        (nd2 (lf 1 9193144 16 53 false) (lf 1 9193800 16 57 true))
        (nd2 (lf 1 9194844 16 47 false) (lf 1 9195930 16 53 true))
        (nd2 (lf 1 9196626 16 55 false) (lf 1 9197220 16 55 true))
        (nd2 (lf 1 9198285 16 47 false) (lf 1 9199432 16 47 true))))
    (nd4
      (nd4
        (nd2 (lf 1 9200353 16 53 false) (lf 1 9201234 16 49 true))
        (nd2 (lf 1 9202176 16 55 false) (lf 1 9202934 16 51 true))
        (nd2 (lf 1 9203794 16 53 false) (lf 1 9204470 16 59 true))
        (nd2 (lf 1 9205166 16 51 false) (lf 1 9206272 16 47 true)))
      (nd4
        (nd2 (lf 1 9207296 16 49 false) (lf 1 9208279 16 47 true))
        (nd2 (lf 1 9209324 16 53 false) (lf 1 9209938 16 57 true))
        (nd2 (lf 1 9210798 16 49 false) (lf 1 9211822 16 49 true))
        (nd2 (lf 1 9212682 16 55 false) (lf 1 9213460 16 51 true)))
      (nd4
        (nd2 (lf 1 9214280 16 53 false) (lf 1 9215160 16 49 true))
        (nd2 (lf 1 9215980 16 53 false) (lf 1 9216778 16 49 true))
        (nd2 (lf 1 9217925 16 45 false) (lf 1 9219133 16 47 true))
        (nd2 (lf 2 9220030 16 79 false) (lf 1 9220588 16 55 true)))
      (nd4
        (nd2 (lf 1 9221366 16 53 false) (lf 1 9222246 16 51 true))
        (nd2 (lf 1 9223086 16 51 false) (lf 1 9223987 16 49 true))
        (nd2 (lf 1 9224909 16 51 false) (lf 1 9225830 16 49 true))
        (nd2 (lf 1 9226813 16 49 false) (lf 1 9227776 16 49 true))))
    (nd2
      (nd4
        (nd2 (lf 1 9228636 16 53 false) (lf 1 9229435 16 51 true))
        (nd2 (lf 1 9230377 16 49 false) (lf 1 9231360 16 51 true))
        (nd2 (lf 1 9232159 16 59 false) (lf 1 9232814 16 53 true))
        (nd2 (lf 1 9233510 16 55 false) (lf 1 9234432 16 47 true)))
      (lf 1 9235456 16 45 false))

private theorem certTree15d_ok :
    checkCertTree certTree15d = some (9143828, false, 9235456, false, 104) := by
  decide

/-- Block 15 yields 417 distinct critical-line zeros of `hardyZ` strictly inside
`(8865546 / 1024, 9235456 / 1024)`. -/
theorem zetaCert15_zeros :
    8865546 ≤ 9235456 ∧
      (if true then 0 < hardyZ (((8865546 : ℕ) : ℝ) / 1024)
        else hardyZ (((8865546 : ℕ) : ℝ) / 1024) < 0) ∧
      (if false then 0 < hardyZ (((9235456 : ℕ) : ℝ) / 1024)
        else hardyZ (((9235456 : ℕ) : ℝ) / 1024) < 0) ∧
      ∃ Z : Finset ℝ, Z.card = 417 ∧
        ∀ t ∈ Z, ((8865546 : ℕ) : ℝ) / 1024 < t ∧
          t < ((9235456 : ℕ) : ℝ) / 1024 ∧ hardyZ t = 0 := by
  have ha := certTree_zeros certTree15a certTree15a_ok
  have hb := certTree_zeros certTree15b certTree15b_ok
  have hc := certTree_zeros certTree15c certTree15c_ok
  have hd := certTree_zeros certTree15d certTree15d_ok
  have hab := stitch_cert_zeros (by omega) (by decide) ha hb
  have hcd := stitch_cert_zeros (by omega) (by decide) hc hd
  simpa only [Nat.reduceAdd] using stitch_cert_zeros (by omega) (by decide) hab hcd

end ExplicitPrimeAbundancy
