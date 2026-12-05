module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignEngine

/-!
# Certified Critical-Line Zero Block 14

Pure-`Nat` kernel-verified sign-change certificate block 14 for `hardyZ` on
`[8483185/1024, 8864522/1024]`, yielding 427 distinct critical-line zeros.
-/

@[expose] public section

namespace ExplicitPrimeAbundancy

private def lf (m t a n : ℕ) (b : Bool) : CertTree := .leaf m t a n b

private def nd2 (x y : CertTree) : CertTree := .node x y

private def nd3 (x y z : CertTree) : CertTree := .node (.node x y) z

private def nd4 (w x y z : CertTree) : CertTree := .node (.node w x) (.node y z)

private def certTree14a : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 8483185 16 46 true) (lf 1 8484311 16 44 false))
        (nd2 (lf 1 8485274 16 50 true) (lf 1 8486113 16 46 false))
        (nd2 (lf 1 8487178 16 46 true) (lf 1 8488100 16 56 false))
        (nd2 (lf 1 8488755 16 52 true) (lf 1 8489533 16 52 false)))
      (nd4
        (nd2 (lf 1 8490168 16 54 true) (lf 1 8491274 16 44 false))
        (nd2 (lf 1 8492319 16 48 true) (lf 1 8493261 16 44 false))
        (nd2 (lf 1 8494264 16 48 true) (lf 1 8495186 16 48 false))
        (nd2 (lf 1 8496067 16 54 true) (lf 1 8496701 16 52 false)))
      (nd4
        (nd2 (lf 1 8497664 16 46 true) (lf 1 8498688 16 48 false))
        (nd2 (lf 1 8499487 16 52 true) (lf 1 8500285 16 48 false))
        (nd2 (lf 1 8501125 16 50 true) (lf 1 8501903 16 48 false))
        (nd2 (lf 1 8503071 16 42 true) (lf 1 8504300 16 46 false)))
      (nd4
        (nd2 (lf 1 8505180 16 52 true) (lf 1 8505795 16 54 false))
        (nd2 (lf 1 8506634 16 50 true) (lf 1 8507494 16 52 false))
        (nd2 (lf 1 8508334 16 48 true) (lf 1 8509194 16 50 false))
        (nd2 (lf 1 8510013 16 48 true) (lf 1 8511140 16 44 false))))
    (nd4
      (nd4
        (nd2 (lf 1 8512266 16 50 true) (lf 1 8512901 16 54 false))
        (nd2 (lf 1 8513843 16 46 true) (lf 1 8514785 16 50 false))
        (nd2 (lf 1 8515727 16 46 true) (lf 2 8516644 16 76 false))
        (nd2 (lf 1 8517366 16 50 true) (lf 1 8518144 16 52 false)))
      (nd4
        (nd2 (lf 1 8518963 16 48 true) (lf 1 8519823 16 48 false))
        (nd2 (lf 1 8520929 16 44 true) (lf 1 8522097 16 46 false))
        (nd2 (lf 1 8522998 16 52 true) (lf 1 8523817 16 48 false))
        (nd2 (lf 1 8524739 16 54 true) (lf 1 8525332 16 56 false)))
      (nd4
        (nd2 (lf 1 8526090 16 50 true) (lf 1 8527196 16 46 false))
        (nd2 (lf 1 8528241 16 50 true) (lf 1 8528896 16 52 false))
        (nd2 (lf 1 8529736 16 48 true) (lf 1 8530821 16 44 false))
        (nd2 (lf 1 8531866 16 48 true) (lf 1 8532726 16 48 false)))
      (nd4
        (nd2 (lf 1 8533647 16 48 true) (lf 1 8534528 16 48 false))
        (nd2 (lf 1 8535368 16 52 true) (lf 1 8536125 16 50 false))
        (nd2 (lf 1 8536863 16 52 true) (lf 1 8537641 16 48 false))
        (nd2 (lf 1 8538747 16 44 true) (lf 1 8539914 16 44 false))))
    (nd4
      (nd4
        (nd2 (lf 1 8540938 16 48 true) (lf 1 8541757 16 52 false))
        (nd2 (lf 1 8542372 16 56 true) (lf 1 8543314 16 46 false))
        (nd2 (lf 1 8544338 16 48 true) (lf 1 8545137 16 56 false))
        (nd2 (lf 1 8545915 16 48 true) (lf 1 8546836 16 48 false)))
      (nd4
        (nd2 (lf 1 8547697 16 48 true) (lf 1 8548618 16 46 false))
        (nd2 (lf 1 8549540 16 48 true) (lf 1 8550646 16 44 false))
        (nd2 (lf 1 8551793 16 52 true) (lf 1 8552468 16 52 false))
        (nd2 (lf 1 8553165 16 54 true) (lf 1 8553943 16 50 false)))
      (nd4
        (nd2 (lf 1 8554865 16 48 true) (lf 1 8555622 16 54 false))
        (nd2 (lf 1 8556687 16 44 true) (lf 1 8557670 16 52 false))
        (nd2 (lf 1 8558592 16 46 true) (lf 1 8559657 16 48 false))
        (nd2 (lf 1 8560456 16 56 true) (lf 1 8561234 16 48 false)))
      (nd4
        (nd2 (lf 1 8562135 16 50 true) (lf 1 8563077 16 48 false))
        (nd2 (lf 1 8564040 16 50 true) (lf 1 8564818 16 58 false))
        (nd2 (lf 1 8565391 16 52 true) (lf 1 8566252 16 48 false))
        (nd2 (lf 1 8567501 16 42 true) (lf 1 8568709 16 48 false))))
    (nd2
      (nd4
        (nd2 (lf 1 8569446 16 50 true) (lf 1 8570307 16 48 false))
        (nd2 (lf 1 8571228 16 50 true) (lf 1 8571945 16 54 false))
        (nd2 (lf 1 8572662 16 50 true) (lf 1 8573604 16 48 false))
        (nd2 (lf 1 8574587 16 48 true) (lf 1 8575508 16 48 false)))
      (nd2
        (nd2 (lf 1 8576430 16 48 true) (lf 1 8577393 16 46 false))
        (lf 1 8578232 16 52 true)))

private theorem certTree14a_ok :
    checkCertTree certTree14a = some (8483185, true, 8578232, true, 106) := by
  decide

private def certTree14b : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 8579195 16 46 false) (lf 1 8580239 16 50 true))
        (nd2 (lf 1 8581059 16 50 false) (lf 1 8581898 16 56 true))
        (nd2 (lf 1 8582451 16 54 false) (lf 1 8583455 16 46 true))
        (nd2 (lf 1 8584356 16 52 false) (lf 1 8585114 16 48 true)))
      (nd4
        (nd2 (lf 1 8586322 16 42 false) (lf 1 8587571 16 50 true))
        (nd2 (lf 1 8588268 16 54 false) (lf 1 8589025 16 50 true))
        (nd2 (lf 1 8589742 16 54 false) (lf 1 8590623 16 48 true))
        (nd2 (lf 1 8591688 16 46 false) (lf 1 8592589 16 58 true)))
      (nd4
        (nd2 (lf 1 8593244 16 50 false) (lf 1 8594186 16 48 true))
        (nd2 (lf 1 8595108 16 48 false) (lf 1 8596132 16 46 true))
        (nd2 (lf 1 8597197 16 46 false) (lf 1 8598098 16 50 true))
        (nd2 (lf 1 8598917 16 50 false) (lf 1 8599798 16 50 true)))
      (nd4
        (nd2 (lf 1 8600658 16 52 false) (lf 2 8601231 16 76 true))
        (nd2 (lf 1 8602010 16 48 false) (lf 1 8603116 16 44 true))
        (nd2 (lf 1 8604262 16 46 false) (lf 1 8605225 16 52 true))
        (nd2 (lf 1 8606003 16 48 false) (lf 1 8606925 16 48 true))))
    (nd4
      (nd4
        (nd2 (lf 1 8607846 16 50 false) (lf 1 8608604 16 52 true))
        (nd2 (lf 1 8609505 16 48 false) (lf 1 8610427 16 52 true))
        (nd2 (lf 1 8611287 16 48 false) (lf 1 8612086 16 60 true))
        (nd2 (lf 1 8612782 16 48 false) (lf 1 8613888 16 44 true)))
      (nd4
        (nd2 (lf 1 8615035 16 46 false) (lf 1 8616059 16 48 true))
        (nd2 (lf 1 8617001 16 54 false) (lf 1 8617533 16 60 true))
        (nd2 (lf 1 8618353 16 50 false) (lf 1 8619233 16 50 true))
        (nd2 (lf 1 8620114 16 48 false) (lf 1 8621076 16 48 true)))
      (nd4
        (nd2 (lf 1 8621875 16 52 false) (lf 1 8622899 16 44 true))
        (nd2 (lf 1 8624005 16 48 false) (lf 1 8624886 16 50 true))
        (nd2 (lf 2 8625455 16 76 false) (lf 1 8626545 16 44 true))
        (nd2 (lf 1 8627712 16 52 false) (lf 1 8628285 16 56 true)))
      (nd4
        (nd2 (lf 1 8629064 16 50 false) (lf 1 8629924 16 50 true))
        (nd2 (lf 1 8630641 16 50 false) (lf 1 8631706 16 44 true))
        (nd2 (lf 1 8632873 16 44 false) (lf 1 8633876 16 48 true))
        (nd2 (lf 1 8634757 16 48 false) (lf 1 8635535 16 58 true))))
    (nd4
      (nd4
        (nd2 (lf 1 8636314 16 50 false) (lf 1 8637174 16 52 true))
        (nd2 (lf 1 8637932 16 50 false) (lf 1 8638935 16 46 true))
        (nd2 (lf 1 8639939 16 48 false) (lf 1 8640758 16 50 true))
        (nd2 (lf 1 8641495 16 50 false) (lf 1 8642560 16 44 true)))
      (nd4
        (nd2 (lf 1 8643666 16 46 false) (lf 1 8644588 16 50 true))
        (nd2 (lf 1 8645386 16 50 false) (lf 1 8646164 16 52 true))
        (nd2 (lf 1 8647066 16 50 false) (lf 1 8647864 16 58 true))
        (nd2 (lf 1 8648540 16 50 false) (lf 1 8649441 16 48 true)))
      (nd4
        (nd2 (lf 1 8650609 16 44 false) (lf 1 8651776 16 48 true))
        (nd2 (lf 1 8652616 16 50 false) (lf 1 8653394 16 50 true))
        (nd2 (lf 1 8654172 16 52 false) (lf 1 8654991 16 50 true))
        (nd2 (lf 1 8656015 16 46 false) (lf 1 8656998 16 52 true)))
      (nd4
        (nd2 (lf 1 8657674 16 52 false) (lf 1 8658371 16 52 true))
        (nd2 (lf 1 8659436 16 44 false) (lf 1 8660398 16 54 true))
        (nd2 (lf 1 8661361 16 44 false) (lf 1 8662446 16 48 true))
        (nd2 (lf 1 8663347 16 48 false) (lf 1 8664269 16 54 true))))
    (nd2
      (nd4
        (nd2 (lf 1 8664904 16 56 false) (lf 1 8665498 16 54 true))
        (nd2 (lf 1 8666481 16 46 false) (lf 1 8667525 16 48 true))
        (nd2 (lf 1 8668385 16 50 false) (lf 1 8669368 16 46 true))
        (nd2 (lf 1 8670413 16 48 false) (lf 1 8671252 16 50 true)))
      (nd2
        (nd2 (lf 1 8672092 16 50 false) (lf 1 8673014 16 48 true))
        (lf 1 8673874 16 52 false)))

private theorem certTree14b_ok :
    checkCertTree certTree14b = some (8579195, false, 8673874, false, 106) := by
  decide

private def certTree14c : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 8674775 16 48 true) (lf 1 8675676 16 54 false))
        (nd2 (lf 1 8676393 16 50 true) (lf 1 8677192 16 50 false))
        (nd2 (lf 1 8677949 16 50 true) (lf 1 8679240 16 42 false))
        (nd2 (lf 1 8680550 16 54 true) (lf 1 8681124 16 54 false)))
      (nd4
        (nd2 (lf 1 8681902 16 50 true) (lf 1 8682783 16 50 false))
        (nd2 (lf 1 8683622 16 50 true) (lf 1 8684442 16 50 false))
        (nd2 (lf 1 8685240 16 50 true) (lf 1 8686285 16 46 false))
        (nd2 (lf 1 8687206 16 58 true) (lf 1 8688108 16 46 false)))
      (nd4
        (nd2 (lf 1 8689070 16 50 true) (lf 1 8689910 16 48 false))
        (nd2 (lf 1 8690913 16 46 true) (lf 1 8691896 16 50 false))
        (nd2 (lf 1 8692736 16 52 true) (lf 1 8693453 16 52 false))
        (nd2 (lf 1 8694211 16 52 true) (lf 1 8694989 16 50 false)))
      (nd4
        (nd2 (lf 1 8695931 16 46 true) (lf 1 8697037 16 44 false))
        (nd2 (lf 1 8698040 16 48 true) (lf 1 8699044 16 46 false))
        (nd2 (lf 1 8700068 16 62 true) (lf 1 8700621 16 54 false))
        (nd2 (lf 1 8701317 16 54 true) (lf 1 8702321 16 46 false))))
    (nd4
      (nd4
        (nd2 (lf 1 8703345 16 48 true) (lf 1 8704205 16 50 false))
        (nd2 (lf 1 8704963 16 52 true) (lf 1 8705679 16 50 false))
        (nd2 (lf 1 8706806 16 44 true) (lf 1 8707891 16 50 false))
        (nd2 (lf 1 8708772 16 46 true) (lf 1 8709796 16 50 false)))
      (nd4
        (nd2 (lf 1 8710574 16 54 true) (lf 1 8711311 16 50 false))
        (nd2 (lf 1 8712151 16 52 true) (lf 1 8712970 16 50 false))
        (nd2 (lf 1 8713646 16 54 true) (lf 1 8714752 16 44 false))
        (nd2 (lf 1 8715919 16 46 true) (lf 1 8716923 16 48 false)))
      (nd4
        (nd2 (lf 1 8717619 16 60 true) (lf 1 8718438 16 48 false))
        (nd2 (lf 1 8719401 16 48 true) (lf 1 8720343 16 48 false))
        (nd2 (lf 1 8721183 16 54 true) (lf 1 8721900 16 50 false))
        (nd2 (lf 1 8722842 16 48 true) (lf 1 8723722 16 52 false)))
      (nd4
        (nd2 (lf 1 8724398 16 50 true) (lf 1 8725524 16 44 false))
        (nd2 (lf 1 8726733 16 46 true) (lf 1 8727736 16 52 false))
        (nd2 (lf 1 8728392 16 54 true) (lf 1 8729211 16 50 false))
        (nd2 (lf 1 8729989 16 58 true) (lf 1 8730685 16 50 false))))
    (nd4
      (nd4
        (nd2 (lf 1 8731750 16 46 true) (lf 1 8732733 16 52 false))
        (nd2 (lf 1 8733491 16 48 true) (lf 1 8734495 16 46 false))
        (nd2 (lf 1 8735519 16 48 true) (lf 1 8736440 16 48 false))
        (nd2 (lf 1 8737239 16 58 true) (lf 1 8738079 16 48 false)))
      (nd4
        (nd2 (lf 1 8739123 16 48 true) (lf 1 8740086 16 58 false))
        (nd2 (lf 1 8740639 16 56 true) (lf 1 8741315 16 52 false))
        (nd2 (lf 1 8742257 16 48 true) (lf 1 8743363 16 44 false))
        (nd2 (lf 1 8744509 16 46 true) (lf 1 8745492 16 50 false)))
      (nd4
        (nd2 (lf 1 8746250 16 52 true) (lf 1 8747069 16 50 false))
        (nd2 (lf 1 8747950 16 52 true) (lf 1 8748605 16 56 false))
        (nd2 (lf 1 8749609 16 46 true) (lf 1 8750551 16 56 false))
        (nd2 (lf 1 8751329 16 48 true) (lf 1 8752312 16 48 false)))
      (nd4
        (nd2 (lf 1 8753193 16 50 true) (lf 1 8754053 16 48 false))
        (nd2 (lf 1 8755159 16 44 true) (lf 1 8756265 16 52 false))
        (nd2 (lf 1 8756982 16 54 true) (lf 1 8757658 16 54 false))
        (nd2 (lf 1 8758497 16 50 true) (lf 1 8759398 16 50 false))))
    (nd2
      (nd4
        (nd2 (lf 1 8760177 16 52 true) (lf 1 8761016 16 48 false))
        (nd2 (lf 1 8762163 16 44 true) (lf 1 8763331 16 48 false))
        (nd2 (lf 1 8764170 16 58 true) (lf 1 8764887 16 50 false))
        (nd2 (lf 1 8765645 16 54 true) (lf 1 8766607 16 48 false)))
      (nd2
        (nd2 (lf 1 8767570 16 52 true) (lf 1 8768430 16 48 false))
        (lf 1 8769270 16 58 true)))

private theorem certTree14c_ok :
    checkCertTree certTree14c = some (8674775, true, 8769270, true, 106) := by
  decide

private def certTree14d : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 8769946 16 50 false) (lf 1 8770806 16 48 true))
        (nd2 (lf 1 8771973 16 44 false) (lf 1 8773079 16 50 true))
        (nd2 (lf 1 8773878 16 48 false) (lf 1 8774840 16 50 true))
        (nd2 (lf 1 8775721 16 52 false) (lf 1 8776417 16 56 true)))
      (nd4
        (nd2 (lf 1 8777134 16 52 false) (lf 1 8777892 16 52 true))
        (nd2 (lf 1 8778977 16 46 false) (lf 1 8780083 16 48 true))
        (nd2 (lf 1 8780841 16 56 false) (lf 1 8781804 16 46 true))
        (nd2 (lf 1 8782868 16 50 false) (lf 1 8783565 16 52 true)))
      (nd4
        (nd2 (lf 1 8784486 16 48 false) (lf 1 8785469 16 52 true))
        (nd2 (lf 1 8786248 16 52 false) (lf 1 8787067 16 50 true))
        (nd2 (lf 1 8787886 16 52 false) (lf 1 8788664 16 50 true))
        (nd2 (lf 1 8789524 16 48 false) (lf 1 8790753 16 44 true)))
      (nd4
        (nd2 (lf 1 8791941 16 52 false) (lf 1 8792699 16 50 true))
        (nd2 (lf 1 8793518 16 56 false) (lf 1 8794030 16 58 true))
        (nd2 (lf 1 8795054 16 46 false) (lf 1 8796037 16 54 true))
        (nd2 (lf 1 8796815 16 50 false) (lf 1 8797655 16 50 true))))
    (nd4
      (nd4
        (nd2 (lf 1 8798618 16 46 false) (lf 1 8799662 16 46 true))
        (nd2 (lf 1 8800543 16 52 false) (lf 1 8801362 16 48 true))
        (nd2 (lf 1 8802406 16 46 false) (lf 1 8803389 16 52 true))
        (nd2 (lf 1 8804147 16 52 false) (lf 1 8804966 16 52 true)))
      (nd4
        (nd2 (lf 1 8805622 16 56 false) (lf 1 8806461 16 48 true))
        (nd2 (lf 1 8807383 16 48 false) (lf 1 8808509 16 44 true))
        (nd2 (lf 1 8809636 16 48 false) (lf 1 8810435 16 52 true))
        (nd2 (lf 1 8811295 16 48 false) (lf 1 8812216 16 52 true)))
      (nd4
        (nd2 (lf 1 8812892 16 54 false) (lf 1 8813670 16 50 true))
        (nd2 (lf 1 8814735 16 46 false) (lf 1 8815759 16 52 true))
        (nd2 (lf 1 8816374 16 54 false) (lf 1 8817172 16 48 true))
        (nd2 (lf 1 8818176 16 46 false) (lf 1 8819323 16 44 true)))
      (nd4
        (nd2 (lf 1 8820408 16 50 false) (lf 1 8821105 16 56 true))
        (nd2 (lf 1 8821944 16 50 false) (lf 1 8822825 16 54 true))
        (nd2 (lf 1 8823562 16 52 false) (lf 1 8824259 16 54 true))
        (nd2 (lf 1 8825262 16 46 false) (lf 1 8826184 16 50 true))))
    (nd4
      (nd4
        (nd2 (lf 1 8827249 16 44 false) (lf 1 8828396 16 50 true))
        (nd2 (lf 1 8829092 16 54 false) (lf 1 8829829 16 50 true))
        (nd2 (lf 1 8830751 16 48 false) (lf 1 8831775 16 48 true))
        (nd2 (lf 1 8832737 16 54 false) (lf 1 8833352 16 54 true)))
      (nd4
        (nd2 (lf 1 8834130 16 50 false) (lf 1 8835052 16 48 true))
        (nd2 (lf 1 8835973 16 48 false) (lf 1 8836956 16 46 true))
        (nd2 (lf 1 8838062 16 46 false) (lf 1 8839148 16 50 true))
        (nd2 (lf 1 8839885 16 54 false) (lf 1 8840540 16 56 true)))
      (nd4
        (nd2 (lf 1 8841339 16 50 false) (lf 1 8842158 16 52 true))
        (nd2 (lf 1 8843121 16 48 false) (lf 1 8844083 16 50 true))
        (nd2 (lf 1 8844984 16 48 false) (lf 1 8845865 16 48 true))
        (nd2 (lf 1 8846848 16 46 false) (lf 1 8847831 16 48 true)))
      (nd4
        (nd2 (lf 1 8848671 16 50 false) (lf 1 8849551 16 48 true))
        (nd2 (lf 1 8850452 16 50 false) (lf 1 8851272 16 52 true))
        (nd2 (lf 1 8852152 16 50 false) (lf 1 8852951 16 62 true))
        (nd2 (lf 1 8853361 16 58 false) (lf 1 8854753 16 42 true))))
    (nd2
      (nd4
        (nd2 (lf 1 8856003 16 50 false) (lf 1 8856801 16 48 true))
        (nd2 (lf 1 8857600 16 54 false) (lf 1 8858419 16 50 true))
        (nd2 (lf 1 8859259 16 54 false) (lf 1 8860058 16 50 true))
        (nd2 (lf 1 8861000 16 50 false) (lf 1 8861860 16 50 true)))
      (nd2
        (nd2 (lf 1 8862781 16 48 false) (lf 1 8863601 16 54 true))
        (lf 1 8864522 16 46 false)))

private theorem certTree14d_ok :
    checkCertTree certTree14d = some (8769946, false, 8864522, false, 106) := by
  decide

/-- Block 14 yields 427 distinct critical-line zeros of `hardyZ` strictly inside
`(8483185 / 1024, 8864522 / 1024)`. -/
theorem zetaCert14_zeros :
    8483185 ≤ 8864522 ∧
      (if true then 0 < hardyZ (((8483185 : ℕ) : ℝ) / 1024)
        else hardyZ (((8483185 : ℕ) : ℝ) / 1024) < 0) ∧
      (if false then 0 < hardyZ (((8864522 : ℕ) : ℝ) / 1024)
        else hardyZ (((8864522 : ℕ) : ℝ) / 1024) < 0) ∧
      ∃ Z : Finset ℝ, Z.card = 427 ∧
        ∀ t ∈ Z, ((8483185 : ℕ) : ℝ) / 1024 < t ∧
          t < ((8864522 : ℕ) : ℝ) / 1024 ∧ hardyZ t = 0 := by
  have ha := certTree_zeros certTree14a certTree14a_ok
  have hb := certTree_zeros certTree14b certTree14b_ok
  have hc := certTree_zeros certTree14c certTree14c_ok
  have hd := certTree_zeros certTree14d certTree14d_ok
  have hab := stitch_cert_zeros (by omega) (by decide) ha hb
  have hcd := stitch_cert_zeros (by omega) (by decide) hc hd
  simpa only [Nat.reduceAdd] using stitch_cert_zeros (by omega) (by decide) hab hcd

end ExplicitPrimeAbundancy
