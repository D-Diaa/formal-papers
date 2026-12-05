module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignEngine

/-!
# Certified Critical-Line Zero Block 13

Pure-`Nat` kernel-verified sign-change certificate block 13 for `hardyZ` on
`[8090583/1024, 8482324/1024]`, yielding 436 distinct critical-line zeros.
-/

@[expose] public section

namespace ExplicitPrimeAbundancy

private def lf (m t a n : ℕ) (b : Bool) : CertTree := .leaf m t a n b

private def nd2 (x y : CertTree) : CertTree := .node x y

private def nd3 (x y z : CertTree) : CertTree := .node (.node x y) z

private def nd4 (w x y z : CertTree) : CertTree := .node (.node w x) (.node y z)

private def certTree13a : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 8090583 16 53 false) (lf 1 8091484 16 47 true))
        (nd2 (lf 1 8092303 16 51 false) (lf 1 8093225 16 45 true))
        (nd2 (lf 1 8094413 16 43 false) (lf 1 8095580 16 47 true))
        (nd2 (lf 1 8096379 16 51 false) (lf 1 8097034 16 53 true)))
      (nd4
        (nd2 (lf 1 8097915 16 47 false) (lf 1 8098734 16 55 true))
        (nd2 (lf 1 8099676 16 45 false) (lf 1 8100721 16 49 true))
        (nd2 (lf 1 8101499 16 49 false) (lf 1 8102175 16 51 true))
        (nd2 (lf 1 8103240 16 43 false) (lf 1 8104346 16 45 true)))
      (nd4
        (nd2 (lf 1 8105349 16 45 false) (lf 2 8106164 16 74 true))
        (nd2 (lf 1 8107069 16 45 false) (lf 1 8108052 16 55 true))
        (nd2 (lf 1 8108687 16 51 false) (lf 1 8109445 16 51 true))
        (nd2 (lf 1 8110182 16 49 false) (lf 1 8111370 16 43 true)))
      (nd4
        (nd2 (lf 1 8112497 16 47 false) (lf 1 8113357 16 45 true))
        (nd2 (lf 1 8114299 16 47 false) (lf 1 8115159 16 49 true))
        (nd2 (lf 1 8115958 16 49 false) (lf 1 8116879 16 45 true))
        (nd2 (lf 1 8117842 16 49 false) (lf 1 8118620 16 49 true))))
    (nd4
      (nd4
        (nd2 (lf 1 8119439 16 49 false) (lf 1 8120381 16 47 true))
        (nd2 (lf 1 8121119 16 53 false) (lf 1 8122184 16 43 true))
        (nd2 (lf 1 8123372 16 43 false) (lf 1 8124416 16 47 true))
        (nd2 (lf 1 8125235 16 51 false) (lf 1 8125850 16 57 true)))
      (nd4
        (nd2 (lf 1 8126566 16 49 false) (lf 1 8127590 16 45 true))
        (nd2 (lf 1 8128532 16 51 false) (lf 1 8129270 16 47 true))
        (nd2 (lf 1 8130314 16 43 false) (lf 1 8131359 16 45 true))
        (nd2 (lf 1 8132321 16 47 false) (lf 1 8133140 16 53 true)))
      (nd4
        (nd2 (lf 1 8133960 16 47 false) (lf 1 8135004 16 45 true))
        (nd2 (lf 1 8135987 16 49 false) (lf 1 8136684 16 53 true))
        (nd2 (lf 1 8137482 16 49 false) (lf 1 8138260 16 53 true))
        (nd2 (lf 1 8139039 16 47 false) (lf 1 8140268 16 41 true)))
      (nd4
        (nd2 (lf 1 8141476 16 45 false) (lf 1 8142275 16 55 true))
        (nd2 (lf 1 8143073 16 47 false) (lf 1 8144036 16 49 true))
        (nd2 (lf 1 8144835 16 51 false) (lf 1 8145449 16 53 true))
        (nd2 (lf 1 8146473 16 45 false) (lf 1 8147517 16 47 true))))
    (nd4
      (nd4
        (nd2 (lf 1 8148398 16 47 false) (lf 1 8149135 16 53 true))
        (nd2 (lf 1 8150118 16 43 false) (lf 1 8151204 16 45 true))
        (nd2 (lf 1 8152187 16 45 false) (lf 1 8153129 16 49 true))
        (nd2 (lf 1 8153866 16 55 false) (lf 1 8154706 16 47 true)))
      (nd4
        (nd2 (lf 1 8155587 16 53 false) (lf 1 8156201 16 51 true))
        (nd2 (lf 1 8157204 16 45 false) (lf 1 8158147 16 47 true))
        (nd2 (lf 1 8159273 16 43 false) (lf 1 8160461 16 49 true))
        (nd2 (lf 1 8161178 16 51 false) (lf 1 8161853 16 51 true)))
      (nd4
        (nd2 (lf 1 8162693 16 47 false) (lf 1 8163738 16 45 true))
        (nd2 (lf 1 8164721 16 49 false) (lf 1 8165499 16 51 true))
        (nd2 (lf 1 8166154 16 51 false) (lf 1 8167117 16 45 true))
        (nd2 (lf 1 8168182 16 45 false) (lf 1 8169103 16 47 true)))
      (nd4
        (nd2 (lf 1 8170148 16 43 false) (lf 1 8171254 16 49 true))
        (nd2 (lf 1 8171950 16 57 false) (lf 1 8172708 16 49 true))
        (nd2 (lf 1 8173568 16 51 false) (lf 1 8174203 16 51 true))
        (nd2 (lf 1 8175227 16 45 false) (lf 1 8176271 16 45 true))))
    (nd2
      (nd4
        (nd2 (lf 1 8177234 16 45 false) (lf 1 8178217 16 47 true))
        (nd2 (lf 1 8179077 16 47 false) (lf 1 8179999 16 47 true))
        (nd2 (lf 1 8180900 16 49 false) (lf 1 8181760 16 47 true))
        (nd2 (lf 1 8182600 16 49 false) (lf 1 8183542 16 47 true)))
      (nd3
        (nd2 (lf 1 8184422 16 57 false) (lf 1 8185057 16 51 true))
        (nd2 (lf 1 8185815 16 47 false) (lf 1 8187126 16 41 true))
        (lf 1 8188416 16 53 false)))

private theorem certTree13a_ok :
    checkCertTree certTree13a = some (8090583, false, 8188416, false, 108) := by
  decide

private def certTree13b : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 8189071 16 49 true) (lf 1 8189952 16 49 false))
        (nd2 (lf 1 8190710 16 53 true) (lf 1 8191549 16 47 false))
        (nd2 (lf 1 8192389 16 51 true) (lf 1 8193311 16 45 false))
        (nd2 (lf 1 8194232 16 49 true) (lf 1 8195133 16 45 false)))
      (nd4
        (nd2 (lf 1 8196116 16 45 true) (lf 1 8197100 16 45 false))
        (nd2 (lf 1 8197960 16 49 true) (lf 1 8198820 16 45 false))
        (nd2 (lf 1 8199905 16 45 true) (lf 1 8200909 16 55 false))
        (nd2 (lf 1 8201441 16 59 true) (lf 1 8202117 16 51 false)))
      (nd4
        (nd2 (lf 1 8203121 16 45 true) (lf 1 8204001 16 51 false))
        (nd2 (lf 1 8205046 16 43 true) (lf 1 8206172 16 45 false))
        (nd2 (lf 1 8207114 16 45 true) (lf 1 8208077 16 49 false))
        (nd2 (lf 1 8208732 16 59 true) (lf 1 8209428 16 49 false)))
      (nd4
        (nd2 (lf 1 8210452 16 45 true) (lf 1 8211436 16 49 false))
        (nd2 (lf 1 8212296 16 47 true) (lf 1 8213074 16 51 false))
        (nd2 (lf 1 8213934 16 47 true) (lf 1 8214876 16 47 false))
        (nd2 (lf 1 8216003 16 43 true) (lf 1 8217129 16 55 false))))
    (nd4
      (nd4
        (nd2 (lf 1 8217825 16 47 true) (lf 1 8218685 16 51 false))
        (nd2 (lf 1 8219505 16 49 true) (lf 1 8220365 16 49 false))
        (nd2 (lf 1 8221123 16 51 true) (lf 1 8221839 16 49 false))
        (nd2 (lf 1 8223027 16 43 true) (lf 1 8224195 16 45 false)))
      (nd4
        (nd2 (lf 1 8225096 16 49 true) (lf 1 8225833 16 51 false))
        (nd2 (lf 1 8226693 16 47 true) (lf 1 8227697 16 47 false))
        (nd2 (lf 1 8228557 16 51 true) (lf 1 8229396 16 47 false))
        (nd2 (lf 1 8230298 16 49 true) (lf 1 8231035 16 51 false)))
      (nd4
        (nd2 (lf 1 8231854 16 47 true) (lf 1 8232837 16 45 false))
        (nd2 (lf 1 8233902 16 43 true) (lf 1 8235008 16 45 false))
        (nd2 (lf 1 8236012 16 53 true) (lf 1 8236749 16 49 false))
        (nd2 (lf 1 8237527 16 55 true) (lf 1 8238182 16 51 false)))
      (nd4
        (nd2 (lf 1 8239043 16 47 true) (lf 1 8240148 16 45 false))
        (nd2 (lf 1 8241132 16 57 true) (lf 1 8241766 16 47 false))
        (nd2 (lf 1 8242934 16 43 true) (lf 1 8244040 16 59 false))
        (nd2 (lf 1 8244675 16 49 true) (lf 1 8245617 16 47 false))))
    (nd4
      (nd4
        (nd2 (lf 1 8246600 16 47 true) (lf 1 8247521 16 49 false))
        (nd2 (lf 1 8248320 16 51 true) (lf 1 8249057 16 51 false))
        (nd2 (lf 1 8249733 16 51 true) (lf 1 8250737 16 45 false))
        (nd2 (lf 1 8251904 16 43 true) (lf 1 8253051 16 45 false)))
      (nd4
        (nd2 (lf 1 8253972 16 59 true) (lf 1 8254566 16 51 false))
        (nd2 (lf 1 8255488 16 47 true) (lf 1 8256348 16 51 false))
        (nd2 (lf 1 8257208 16 47 true) (lf 1 8258048 16 51 false))
        (nd2 (lf 1 8258970 16 45 true) (lf 1 8259973 16 47 false)))
      (nd4
        (nd2 (lf 1 8260792 16 49 true) (lf 1 8261673 16 45 false))
        (nd2 (lf 1 8262717 16 45 true) (lf 1 8263803 16 45 false))
        (nd2 (lf 1 8264745 16 57 true) (lf 1 8265359 16 51 false))
        (nd2 (lf 1 8266199 16 49 true) (lf 1 8267039 16 49 false)))
      (nd4
        (nd2 (lf 1 8267878 16 49 true) (lf 1 8268677 16 47 false))
        (nd2 (lf 1 8269783 16 43 true) (lf 1 8270930 16 45 false))
        (nd2 (lf 1 8271872 16 49 true) (lf 1 8272691 16 47 false))
        (nd2 (lf 1 8273572 16 51 true) (lf 1 8274145 16 57 false))))
    (nd2
      (nd4
        (nd2 (lf 1 8275231 16 45 true) (lf 1 8276337 16 51 false))
        (nd2 (lf 1 8276951 16 53 true) (lf 1 8277791 16 47 false))
        (nd2 (lf 1 8278528 16 55 true) (lf 1 8279675 16 43 false))
        (nd2 (lf 1 8280842 16 47 true) (lf 1 8281682 16 47 false)))
      (nd3
        (nd2 (lf 1 8282604 16 47 true) (lf 1 8283546 16 49 false))
        (nd2 (lf 1 8284324 16 61 true) (lf 1 8284897 16 53 false))
        (lf 1 8285778 16 47 true)))

private theorem certTree13b_ok :
    checkCertTree certTree13b = some (8189071, true, 8285778, true, 108) := by
  decide

private def certTree13c : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 8286781 16 45 false) (lf 1 8287764 16 45 true))
        (nd2 (lf 1 8288788 16 45 false) (lf 1 8289731 16 51 true))
        (nd2 (lf 1 8290570 16 45 false) (lf 1 8291492 16 51 true))
        (nd2 (lf 1 8292372 16 47 false) (lf 1 8293376 16 49 true)))
      (nd4
        (nd2 (lf 1 8294154 16 53 false) (lf 1 8294912 16 49 true))
        (nd2 (lf 1 8295813 16 47 false) (lf 1 8296694 16 49 true))
        (nd2 (lf 1 8297349 16 51 false) (lf 1 8298598 16 41 true))
        (nd2 (lf 1 8299868 16 47 false) (lf 1 8300749 16 55 true)))
      (nd4
        (nd2 (lf 1 8301302 16 55 false) (lf 1 8302121 16 49 true))
        (nd2 (lf 1 8303043 16 49 false) (lf 1 8303903 16 49 true))
        (nd2 (lf 1 8304824 16 47 false) (lf 1 8305705 16 47 true))
        (nd2 (lf 1 8306565 16 47 false) (lf 1 8307610 16 45 true)))
      (nd4
        (nd2 (lf 1 8308572 16 49 false) (lf 1 8309412 16 47 true))
        (nd2 (lf 1 8310415 16 45 false) (lf 1 8311337 16 51 true))
        (nd2 (lf 1 8312197 16 47 false) (lf 1 8313057 16 55 true))
        (nd2 (lf 1 8313733 16 51 false) (lf 1 8314348 16 55 true))))
    (nd4
      (nd4
        (nd2 (lf 1 8315474 16 43 false) (lf 1 8316662 16 45 true))
        (nd2 (lf 1 8317624 16 49 false) (lf 1 8318525 16 47 true))
        (nd2 (lf 1 8319468 16 51 false) (lf 1 8320184 16 51 true))
        (nd2 (lf 1 8321044 16 49 false) (lf 1 8321802 16 53 true)))
      (nd4
        (nd2 (lf 1 8322847 16 45 false) (lf 1 8323912 16 53 true))
        (nd2 (lf 1 8324424 16 55 false) (lf 1 8325345 16 45 true))
        (nd2 (lf 1 8326390 16 45 false) (lf 1 8327434 16 45 true))
        (nd2 (lf 1 8328499 16 47 false) (lf 1 8329400 16 53 true)))
      (nd4
        (nd2 (lf 1 8330097 16 51 false) (lf 1 8330854 16 51 true))
        (nd2 (lf 1 8331735 16 49 false) (lf 1 8332595 16 51 true))
        (nd2 (lf 1 8333394 16 47 false) (lf 1 8334397 16 45 true))
        (nd2 (lf 1 8335544 16 43 false) (lf 1 8336609 16 49 true)))
      (nd4
        (nd2 (lf 1 8337326 16 51 false) (lf 1 8337981 16 51 true))
        (nd2 (lf 1 8339046 16 45 false) (lf 1 8340091 16 51 true))
        (nd2 (lf 1 8340869 16 49 false) (lf 1 8341606 16 57 true))
        (nd2 (lf 1 8342426 16 47 false) (lf 1 8343347 16 47 true))))
    (nd4
      (nd4
        (nd2 (lf 1 8344207 16 47 false) (lf 1 8345375 16 43 true))
        (nd2 (lf 1 8346501 16 55 false) (lf 1 8347259 16 47 true))
        (nd2 (lf 1 8348201 16 51 false) (lf 1 8348897 16 55 true))
        (nd2 (lf 1 8349614 16 51 false) (lf 1 8350474 16 49 true)))
      (nd4
        (nd2 (lf 1 8351478 16 45 false) (lf 1 8352481 16 47 true))
        (nd2 (lf 1 8353362 16 47 false) (lf 1 8354202 16 47 true))
        (nd2 (lf 1 8355226 16 45 false) (lf 1 8356291 16 49 true))
        (nd2 (lf 1 8357028 16 53 false) (lf 1 8357888 16 47 true)))
      (nd4
        (nd2 (lf 1 8358892 16 49 false) (lf 1 8359690 16 51 true))
        (nd2 (lf 1 8360448 16 51 false) (lf 1 8361144 16 51 true))
        (nd2 (lf 1 8362045 16 45 false) (lf 1 8363295 16 41 true))
        (nd2 (lf 1 8364503 16 53 false) (lf 1 8365199 16 49 true)))
      (nd4
        (nd2 (lf 1 8366060 16 49 false) (lf 1 8366858 16 51 true))
        (nd2 (lf 1 8367616 16 49 false) (lf 1 8368599 16 47 true))
        (nd2 (lf 1 8369562 16 51 false) (lf 1 8370258 16 51 true))
        (nd2 (lf 1 8371200 16 45 false) (lf 1 8372204 16 47 true))))
    (nd2
      (nd4
        (nd2 (lf 1 8373125 16 47 false) (lf 1 8374006 16 47 true))
        (nd2 (lf 1 8375071 16 45 false) (lf 1 8376156 16 55 true))
        (nd2 (lf 1 8376832 16 51 false) (lf 1 8377508 16 61 true))
        (nd2 (lf 1 8378307 16 49 false) (lf 1 8379187 16 49 true)))
      (nd3
        (nd2 (lf 1 8380150 16 45 false) (lf 1 8381092 16 47 true))
        (nd2 (lf 1 8382198 16 43 false) (lf 1 8383283 16 53 true))
        (lf 1 8383980 16 49 false)))

private theorem certTree13c_ok :
    checkCertTree certTree13c = some (8286781, false, 8383980, false, 108) := by
  decide

private def certTree13d : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 8384819 16 49 true) (lf 1 8385618 16 49 false))
        (nd2 (lf 1 8386560 16 47 true) (lf 1 8387502 16 49 false))
        (nd2 (lf 1 8388403 16 49 true) (lf 1 8389243 16 53 false))
        (nd2 (lf 1 8389755 16 59 true) (lf 1 8390922 16 43 false)))
      (nd4
        (nd2 (lf 1 8392131 16 45 true) (lf 1 8393155 16 47 false))
        (nd2 (lf 1 8393953 16 53 true) (lf 1 8394650 16 51 false))
        (nd2 (lf 1 8395612 16 47 true) (lf 1 8396513 16 61 false))
        (nd2 (lf 1 8396964 16 55 true) (lf 1 8398029 16 45 false)))
      (nd4
        (nd2 (lf 1 8399135 16 45 true) (lf 1 8400077 16 49 false))
        (nd2 (lf 1 8400998 16 45 true) (lf 1 8401920 16 51 false))
        (nd2 (lf 1 8402719 16 47 true) (lf 1 8403702 16 47 false))
        (nd2 (lf 1 8404664 16 49 true) (lf 1 8405484 16 51 false)))
      (nd4
        (nd2 (lf 1 8406221 16 51 true) (lf 1 8407081 16 49 false))
        (nd2 (lf 1 8407839 16 51 true) (lf 1 8408822 16 45 false))
        (nd2 (lf 1 8409866 16 45 true) (lf 1 8410993 16 45 false))
        (nd2 (lf 1 8412078 16 51 true) (lf 1 8412754 16 53 false))))
    (nd4
      (nd4
        (nd2 (lf 1 8413430 16 55 true) (lf 1 8414147 16 51 false))
        (nd2 (lf 1 8415191 16 45 true) (lf 1 8416215 16 49 false))
        (nd2 (lf 1 8416973 16 49 true) (lf 1 8417792 16 49 false))
        (nd2 (lf 1 8418836 16 45 true) (lf 1 8419860 16 47 false)))
      (nd4
        (nd2 (lf 1 8420721 16 47 true) (lf 1 8421663 16 47 false))
        (nd2 (lf 1 8422605 16 49 true) (lf 1 8423506 16 49 false))
        (nd2 (lf 1 8424264 16 55 true) (lf 1 8424960 16 51 false))
        (nd2 (lf 1 8425820 16 49 true) (lf 1 8426557 16 51 false)))
      (nd4
        (nd2 (lf 1 8427827 16 42 true) (lf 1 8429076 16 52 false))
        (nd2 (lf 1 8429732 16 50 true) (lf 1 8430572 16 48 false))
        (nd2 (lf 1 8431493 16 48 true) (lf 1 8432333 16 54 false))
        (nd2 (lf 1 8433111 16 48 true) (lf 1 8434053 16 48 false)))
      (nd4
        (nd2 (lf 1 8434954 16 48 true) (lf 1 8435855 16 48 false))
        (nd2 (lf 1 8436654 16 52 true) (lf 1 8437473 16 46 false))
        (nd2 (lf 1 8438661 16 42 true) (lf 1 8439828 16 52 false))
        (nd2 (lf 1 8440525 16 50 true) (lf 1 8441405 16 50 false))))
    (nd4
      (nd4
        (nd2 (lf 1 8442184 16 56 true) (lf 1 8442839 16 52 false))
        (nd2 (lf 1 8443802 16 48 true) (lf 1 8444703 16 48 false))
        (nd2 (lf 1 8445645 16 46 true) (lf 1 8446669 16 46 false))
        (nd2 (lf 1 8447713 16 46 true) (lf 1 8448696 16 54 false)))
      (nd4
        (nd2 (lf 1 8449311 16 52 true) (lf 1 8450150 16 48 false))
        (nd2 (lf 1 8451195 16 46 true) (lf 1 8452219 16 50 false))
        (nd2 (lf 1 8452977 16 52 true) (lf 1 8453509 16 60 false))
        (nd2 (lf 1 8454451 16 46 true) (lf 1 8455475 16 46 false)))
      (nd4
        (nd2 (lf 1 8456561 16 44 true) (lf 1 8457626 16 46 false))
        (nd2 (lf 1 8458527 16 48 true) (lf 1 8459387 16 50 false))
        (nd2 (lf 1 8460063 16 56 true) (lf 1 8460902 16 48 false))
        (nd2 (lf 1 8461681 16 54 true) (lf 1 8462602 16 46 false)))
      (nd4
        (nd2 (lf 1 8463667 16 46 true) (lf 1 8464548 16 50 false))
        (nd2 (lf 1 8465449 16 46 true) (lf 1 8466391 16 48 false))
        (nd2 (lf 1 8467272 16 46 true) (lf 1 8468316 16 46 false))
        (nd2 (lf 1 8469320 16 54 true) (lf 1 8469852 16 56 false))))
    (nd2
      (nd4
        (nd2 (lf 1 8470815 16 46 true) (lf 1 8471736 16 56 false))
        (nd2 (lf 1 8472433 16 50 true) (lf 1 8473129 16 52 false))
        (nd2 (lf 1 8474358 16 42 true) (lf 1 8475587 16 46 false))
        (nd2 (lf 1 8476529 16 50 true) (lf 1 8477204 16 56 false)))
      (nd3
        (nd2 (lf 1 8477942 16 50 true) (lf 1 8478843 16 48 false))
        (nd2 (lf 1 8479744 16 48 true) (lf 1 8480645 16 48 false))
        (nd2 (lf 1 8481587 16 48 true) (lf 1 8482324 16 56 false))))

private theorem certTree13d_ok :
    checkCertTree certTree13d = some (8384819, true, 8482324, false, 109) := by
  decide

/-- Block 13 yields 436 distinct critical-line zeros of `hardyZ` strictly inside
`(8090583 / 1024, 8482324 / 1024)`. -/
theorem zetaCert13_zeros :
    8090583 ≤ 8482324 ∧
      (if false then 0 < hardyZ (((8090583 : ℕ) : ℝ) / 1024)
        else hardyZ (((8090583 : ℕ) : ℝ) / 1024) < 0) ∧
      (if false then 0 < hardyZ (((8482324 : ℕ) : ℝ) / 1024)
        else hardyZ (((8482324 : ℕ) : ℝ) / 1024) < 0) ∧
      ∃ Z : Finset ℝ, Z.card = 436 ∧
        ∀ t ∈ Z, ((8090583 : ℕ) : ℝ) / 1024 < t ∧
          t < ((8482324 : ℕ) : ℝ) / 1024 ∧ hardyZ t = 0 := by
  have ha := certTree_zeros certTree13a certTree13a_ok
  have hb := certTree_zeros certTree13b certTree13b_ok
  have hc := certTree_zeros certTree13c certTree13c_ok
  have hd := certTree_zeros certTree13d certTree13d_ok
  have hab := stitch_cert_zeros (by omega) (by decide) ha hb
  have hcd := stitch_cert_zeros (by omega) (by decide) hc hd
  simpa only [Nat.reduceAdd] using stitch_cert_zeros (by omega) (by decide) hab hcd

end ExplicitPrimeAbundancy
