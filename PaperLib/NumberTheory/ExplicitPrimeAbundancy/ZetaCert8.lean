module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignEngine

/-!
# Certified Critical-Line Zero Block 8

Pure-`Nat` kernel-verified sign-change certificate block 8 for `hardyZ` on
`[5911224/1024, 6382100/1024]`, yielding 502 distinct critical-line zeros.
-/

@[expose] public section

namespace ExplicitPrimeAbundancy

private def lf (m t a n : ℕ) (b : Bool) : CertTree := .leaf m t a n b

private def nd2 (x y : CertTree) : CertTree := .node x y

private def nd3 (x y z : CertTree) : CertTree := .node (.node x y) z

private def nd4 (w x y z : CertTree) : CertTree := .node (.node w x) (.node y z)

private def certTree8a : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 5911224 16 41 true) (lf 1 5912289 16 37 false))
        (nd2 (lf 1 5913395 16 39 true) (lf 1 5914337 16 41 false))
        (nd2 (lf 1 5915341 16 39 true) (lf 1 5916385 16 43 false))
        (nd2 (lf 1 5917204 16 41 true) (lf 1 5918024 16 45 false)))
      (nd4
        (nd2 (lf 1 5918761 16 43 true) (lf 1 5919621 16 41 false))
        (nd2 (lf 1 5920666 16 37 true) (lf 1 5921894 16 37 false))
        (nd2 (lf 1 5923062 16 45 true) (lf 1 5923717 16 43 false))
        (nd2 (lf 1 5924700 16 39 true) (lf 1 5925683 16 43 false)))
      (nd4
        (nd2 (lf 1 5926482 16 41 true) (lf 1 5927424 16 41 false))
        (nd2 (lf 1 5928407 16 41 true) (lf 1 5929288 16 41 false))
        (nd2 (lf 1 5930127 16 41 true) (lf 1 5930967 16 41 false))
        (nd2 (lf 1 5932237 16 35 true) (lf 1 5933527 16 45 false)))
      (nd4
        (nd2 (lf 1 5934203 16 41 true) (lf 1 5935084 16 43 false))
        (nd2 (lf 1 5935944 16 43 true) (lf 1 5936722 16 43 false))
        (nd2 (lf 1 5937644 16 39 true) (lf 1 5938688 16 39 false))
        (nd2 (lf 1 5939610 16 41 true) (lf 1 5940716 16 37 false))))
    (nd4
      (nd4
        (nd2 (lf 1 5941821 16 45 true) (lf 1 5942620 16 41 false))
        (nd2 (lf 1 5943439 16 43 true) (lf 1 5944463 16 39 false))
        (nd2 (lf 1 5945569 16 41 true) (lf 1 5946429 16 45 false))
        (nd2 (lf 1 5946982 16 47 true) (lf 1 5947904 16 39 false)))
      (nd4
        (nd2 (lf 1 5948969 16 39 true) (lf 1 5950116 16 37 false))
        (nd2 (lf 1 5951222 16 39 true) (lf 1 5952205 16 39 false))
        (nd2 (lf 1 5953147 16 45 true) (lf 1 5953782 16 45 false))
        (nd2 (lf 1 5954662 16 41 true) (lf 1 5955564 16 43 false)))
      (nd4
        (nd2 (lf 1 5956608 16 39 true) (lf 1 5957612 16 43 false))
        (nd2 (lf 1 5958472 16 39 true) (lf 1 5959475 16 39 false))
        (nd2 (lf 1 5960458 16 39 true) (lf 1 5961544 16 39 false))
        (nd2 (lf 1 5962588 16 43 true) (lf 1 5963346 16 43 false)))
      (nd4
        (nd2 (lf 1 5964145 16 43 true) (lf 1 5965107 16 39 false))
        (nd2 (lf 1 5966049 16 47 true) (lf 1 5966541 16 45 false))
        (nd2 (lf 1 5967892 16 35 true) (lf 1 5969203 16 39 false))
        (nd2 (lf 1 5970125 16 43 true) (lf 1 5970903 16 43 false))))
    (nd4
      (nd4
        (nd2 (lf 1 5971661 16 43 true) (lf 1 5972664 16 39 false))
        (nd2 (lf 1 5973647 16 43 true) (lf 1 5974508 16 41 false))
        (nd2 (lf 1 5975470 16 41 true) (lf 1 5976269 16 44 false))
        (nd2 (lf 1 5977231 16 38 true) (lf 1 5978378 16 38 false)))
      (nd4
        (nd2 (lf 1 5979402 16 40 true) (lf 1 5980385 16 38 false))
        (nd2 (lf 1 5981430 16 42 true) (lf 1 5982208 16 46 false))
        (nd2 (lf 1 5982884 16 44 true) (lf 1 5983662 16 42 false))
        (nd2 (lf 1 5984727 16 38 true) (lf 1 5985853 16 38 false)))
      (nd4
        (nd2 (lf 1 5986816 16 40 true) (lf 1 5987840 16 38 false))
        (nd2 (lf 1 5988905 16 42 true) (lf 1 5989704 16 44 false))
        (nd2 (lf 1 5990502 16 42 true) (lf 1 5991526 16 40 false))
        (nd2 (lf 1 5992571 16 42 true) (lf 1 5993349 16 46 false)))
      (nd4
        (nd2 (lf 1 5994168 16 40 true) (lf 1 5994988 16 44 false))
        (nd2 (lf 1 5996052 16 38 true) (lf 1 5997343 16 36 false))
        (nd2 (lf 1 5998551 16 52 true) (lf 1 5999104 16 44 false))
        (nd2 (lf 1 5999985 16 42 true) (lf 1 6000906 16 42 false))))
    (nd4
      (nd4
        (nd2 (lf 1 6001725 16 42 true) (lf 1 6002688 16 40 false))
        (nd2 (lf 1 6003548 16 42 true) (lf 1 6004634 16 38 false))
        (nd2 (lf 1 6005801 16 40 true) (lf 1 6006559 16 44 false))
        (nd2 (lf 1 6007480 16 38 true) (lf 1 6008607 16 38 false)))
      (nd4
        (nd2 (lf 1 6009610 16 46 true) (lf 1 6010368 16 42 false))
        (nd2 (lf 1 6011249 16 44 true) (lf 1 6012006 16 44 false))
        (nd2 (lf 1 6012908 16 40 true) (lf 1 6013891 16 38 false))
        (nd2 (lf 1 6015078 16 36 true) (lf 1 6016266 16 40 false)))
      (nd4
        (nd2 (lf 1 6017106 16 44 true) (lf 1 6017987 16 40 false))
        (nd2 (lf 1 6018826 16 50 true) (lf 1 6019461 16 44 false))
        (nd2 (lf 1 6020628 16 38 true) (lf 1 6021714 16 50 false))
        (nd2 (lf 1 6022451 16 40 true) (lf 1 6023229 16 44 false)))
      (nd3
        (nd2 (lf 1 6024397 16 36 true) (lf 1 6025564 16 42 false))
        (nd2 (lf 1 6026445 16 40 true) (lf 1 6027428 16 42 false))
        (lf 1 6028329 16 42 true)))

private theorem certTree8a_ok :
    checkCertTree certTree8a = some (5911224, true, 6028329, true, 124) := by
  decide

private def certTree8b : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 6029210 16 42 false) (lf 1 6029947 16 46 true))
        (nd2 (lf 1 6030684 16 42 false) (lf 1 6031729 16 38 true))
        (nd2 (lf 1 6032916 16 38 false) (lf 1 6034043 16 40 true))
        (nd2 (lf 1 6034985 16 40 false) (lf 1 6035784 16 46 true)))
      (nd4
        (nd2 (lf 1 6036603 16 40 false) (lf 1 6037668 16 40 true))
        (nd2 (lf 1 6038671 16 44 false) (lf 1 6039347 16 46 true))
        (nd2 (lf 1 6040310 16 40 false) (lf 1 6041272 16 42 true))
        (nd2 (lf 1 6042092 16 40 false) (lf 1 6043177 16 38 true)))
      (nd4
        (nd2 (lf 1 6044385 16 38 false) (lf 1 6045491 16 42 true))
        (nd2 (lf 1 6046269 16 48 false) (lf 1 6046843 16 46 true))
        (nd2 (lf 1 6047805 16 40 false) (lf 1 6048748 16 42 true))
        (nd2 (lf 1 6049649 16 40 false) (lf 1 6050693 16 38 true)))
      (nd4
        (nd2 (lf 1 6051697 16 40 false) (lf 1 6052721 16 38 true))
        (nd2 (lf 1 6053745 16 42 false) (lf 1 6054543 16 44 true))
        (nd2 (lf 1 6055485 16 40 false) (lf 1 6056489 16 40 true))
        (nd2 (lf 1 6057452 16 42 false) (lf 1 6058250 16 50 true))))
    (nd4
      (nd4
        (nd2 (lf 1 6058988 16 42 false) (lf 1 6059745 16 42 true))
        (nd2 (lf 1 6061076 16 36 false) (lf 1 6062367 16 44 true))
        (nd2 (lf 1 6063104 16 42 false) (lf 1 6064067 16 40 true))
        (nd2 (lf 1 6064968 16 44 false) (lf 1 6065746 16 42 true)))
      (nd4
        (nd2 (lf 1 6066524 16 44 false) (lf 1 6067569 16 38 true))
        (nd2 (lf 1 6068634 16 40 false) (lf 1 6069432 16 42 true))
        (nd2 (lf 1 6070456 16 38 false) (lf 1 6071419 16 44 true))
        (nd2 (lf 1 6072443 16 38 false) (lf 1 6073528 16 42 true)))
      (nd4
        (nd2 (lf 1 6074429 16 42 false) (lf 1 6075269 16 52 true))
        (nd2 (lf 1 6075986 16 42 false) (lf 1 6076867 16 42 true))
        (nd2 (lf 1 6077850 16 40 false) (lf 1 6078689 16 42 true))
        (nd2 (lf 1 6079898 16 36 false) (lf 1 6081188 16 40 true)))
      (nd4
        (nd2 (lf 1 6082007 16 48 false) (lf 1 6082642 16 44 true))
        (nd2 (lf 1 6083543 16 40 false) (lf 1 6084567 16 40 true))
        (nd2 (lf 1 6085591 16 40 false) (lf 1 6086472 16 44 true))
        (nd2 (lf 1 6087127 16 44 false) (lf 1 6088192 16 38 true))))
    (nd4
      (nd4
        (nd2 (lf 1 6089196 16 40 false) (lf 1 6090281 16 38 true))
        (nd2 (lf 1 6091428 16 42 false) (lf 1 6092247 16 44 true))
        (nd2 (lf 1 6093148 16 42 false) (lf 1 6094029 16 48 true))
        (nd2 (lf 1 6094725 16 44 false) (lf 1 6095483 16 44 true)))
      (nd4
        (nd2 (lf 1 6096650 16 38 false) (lf 1 6097797 16 40 true))
        (nd2 (lf 1 6098760 16 40 false) (lf 1 6099661 16 42 true))
        (nd2 (lf 1 6100623 16 40 false) (lf 1 6101606 16 44 true))
        (nd2 (lf 1 6102426 16 42 false) (lf 1 6103368 16 42 true)))
      (nd4
        (nd2 (lf 1 6104310 16 40 false) (lf 1 6105231 16 44 true))
        (nd2 (lf 1 6105887 16 48 false) (lf 1 6106808 16 38 true))
        (nd2 (lf 1 6108078 16 36 false) (lf 1 6109307 16 40 true))
        (nd2 (lf 1 6110188 16 42 false) (lf 1 6111007 16 44 true)))
      (nd4
        (nd2 (lf 1 6111724 16 46 false) (lf 1 6112584 16 42 true))
        (nd2 (lf 1 6113608 16 40 false) (lf 1 6114529 16 42 true))
        (nd2 (lf 1 6115410 16 40 false) (lf 1 6116434 16 38 true))
        (nd2 (lf 1 6117560 16 38 false) (lf 1 6118502 16 44 true))))
    (nd4
      (nd4
        (nd2 (lf 1 6119219 16 42 false) (lf 1 6120366 16 38 true))
        (nd2 (lf 2 6121529 16 64 false) (lf 1 6122045 16 46 true))
        (nd2 (lf 1 6122906 16 42 false) (lf 1 6123766 16 42 true))
        (nd2 (lf 1 6124667 16 40 false) (lf 1 6125814 16 38 true)))
      (nd4
        (nd2 (lf 1 6127002 16 38 false) (lf 1 6127985 16 42 true))
        (nd2 (lf 1 6128845 16 42 false) (lf 1 6129705 16 44 true))
        (nd2 (lf 1 6130442 16 44 false) (lf 1 6131425 16 40 true))
        (nd2 (lf 1 6132367 16 42 false) (lf 1 6133350 16 40 true)))
      (nd4
        (nd2 (lf 1 6134313 16 44 false) (lf 1 6134989 16 42 true))
        (nd2 (lf 1 6136156 16 38 false) (lf 1 6137364 16 40 true))
        (nd2 (lf 1 6138327 16 42 false) (lf 1 6139105 16 48 true))
        (nd2 (lf 1 6139945 16 42 false) (lf 1 6140908 16 44 true)))
      (nd3
        (nd2 (lf 1 6141665 16 44 false) (lf 1 6142403 16 42 true))
        (nd2 (lf 1 6143508 16 38 false) (lf 1 6144737 16 38 true))
        (nd2 (lf 1 6145823 16 42 false) (lf 1 6146601 16 42 true))))

private theorem certTree8b_ok :
    checkCertTree certTree8b = some (6029210, false, 6146601, true, 125) := by
  decide

private def certTree8c : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 6147482 16 42 false) (lf 1 6148342 16 42 true))
        (nd2 (lf 1 6149345 16 40 false) (lf 1 6150369 16 42 true))
        (nd2 (lf 1 6151168 16 44 false) (lf 1 6151864 16 44 true))
        (nd2 (lf 1 6152868 16 40 false) (lf 1 6153933 16 40 true)))
      (nd4
        (nd2 (lf 1 6154977 16 38 false) (lf 1 6156104 16 38 true))
        (nd2 (lf 1 6157148 16 48 false) (lf 1 6157865 16 42 true))
        (nd2 (lf 1 6158684 16 46 false) (lf 1 6159299 16 46 true))
        (nd2 (lf 1 6160425 16 38 false) (lf 1 6161510 16 42 true)))
      (nd4
        (nd2 (lf 1 6162309 16 42 false) (lf 1 6163374 16 38 true))
        (nd2 (lf 1 6164500 16 42 false) (lf 1 6165279 16 44 true))
        (nd2 (lf 1 6166262 16 40 false) (lf 1 6167224 16 46 true))
        (nd2 (lf 1 6168105 16 40 false) (lf 1 6169068 16 46 true)))
      (nd4
        (nd2 (lf 1 6169825 16 42 false) (lf 1 6170644 16 44 true))
        (nd2 (lf 1 6171464 16 40 false) (lf 1 6172774 16 36 true))
        (nd2 (lf 1 6174106 16 42 false) (lf 1 6174843 16 46 true))
        (nd2 (lf 1 6175560 16 44 false) (lf 1 6176502 16 42 true))))
    (nd4
      (nd4
        (nd2 (lf 1 6177464 16 42 false) (lf 1 6178202 16 46 true))
        (nd2 (lf 1 6179185 16 40 false) (lf 1 6180209 16 40 true))
        (nd2 (lf 1 6181130 16 40 false) (lf 1 6182072 16 40 true))
        (nd2 (lf 1 6183055 16 40 false) (lf 1 6184120 16 40 true)))
      (nd4
        (nd2 (lf 1 6185165 16 42 false) (lf 1 6186045 16 44 true))
        (nd2 (lf 1 6186865 16 44 false) (lf 1 6187561 16 52 true))
        (nd2 (lf 1 6188462 16 40 false) (lf 1 6189363 16 42 true))
        (nd2 (lf 1 6190490 16 38 false) (lf 1 6191596 16 42 true)))
      (nd4
        (nd2 (lf 1 6192599 16 38 false) (lf 1 6193705 16 44 true))
        (nd2 (lf 1 6194278 16 54 false) (lf 1 6195057 16 42 true))
        (nd2 (lf 1 6196163 16 40 false) (lf 1 6197228 16 42 true))
        (nd2 (lf 1 6198006 16 44 false) (lf 1 6198743 16 44 true)))
      (nd4
        (nd2 (lf 1 6199665 16 40 false) (lf 1 6200852 16 38 true))
        (nd2 (lf 1 6201999 16 40 false) (lf 1 6202900 16 40 true))
        (nd2 (lf 1 6203884 16 42 false) (lf 1 6204723 16 50 true))
        (nd2 (lf 1 6205399 16 44 false) (lf 1 6206362 16 42 true))))
    (nd4
      (nd4
        (nd2 (lf 1 6207119 16 48 false) (lf 1 6208164 16 38 true))
        (nd2 (lf 1 6209372 16 38 false) (lf 1 6210396 16 44 true))
        (nd2 (lf 1 6211215 16 40 false) (lf 1 6212096 16 42 true))
        (nd2 (lf 1 6213100 16 40 false) (lf 1 6214124 16 44 true)))
      (nd4
        (nd2 (lf 1 6214902 16 44 false) (lf 1 6215721 16 42 true))
        (nd2 (lf 1 6216704 16 40 false) (lf 1 6217523 16 46 true))
        (nd2 (lf 1 6218342 16 40 false) (lf 1 6219633 16 36 true))
        (nd2 (lf 1 6220902 16 42 false) (lf 1 6221681 16 42 true)))
      (nd4
        (nd2 (lf 1 6222438 16 46 false) (lf 1 6223278 16 42 true))
        (nd2 (lf 1 6224077 16 46 false) (lf 1 6225060 16 40 true))
        (nd2 (lf 1 6226145 16 40 false) (lf 1 6226944 16 46 true))
        (nd2 (lf 1 6227907 16 38 false) (lf 1 6229012 16 40 true)))
      (nd4
        (nd2 (lf 1 6230016 16 42 false) (lf 1 6230856 16 42 true))
        (nd2 (lf 1 6231839 16 40 false) (lf 1 6232842 16 42 true))
        (nd2 (lf 1 6233743 16 44 false) (lf 1 6234460 16 50 true))
        (nd2 (lf 1 6235034 16 46 false) (lf 1 6236221 16 38 true))))
    (nd4
      (nd4
        (nd2 (lf 1 6237389 16 38 false) (lf 1 6238495 16 38 true))
        (nd2 (lf 2 6239453 16 65 false) (lf 1 6240236 16 42 true))
        (nd2 (lf 1 6241198 16 44 false) (lf 1 6241935 16 44 true))
        (nd2 (lf 1 6242877 16 40 false) (lf 1 6243901 16 42 true)))
      (nd4
        (nd2 (lf 1 6244782 16 42 false) (lf 1 6245642 16 42 true))
        (nd2 (lf 1 6246625 16 40 false) (lf 1 6247567 16 40 true))
        (nd2 (lf 1 6248714 16 38 false) (lf 1 6249902 16 44 true))
        (nd2 (lf 1 6250619 16 48 false) (lf 1 6251274 16 44 true)))
      (nd4
        (nd2 (lf 1 6252257 16 40 false) (lf 1 6253117 16 50 true))
        (nd2 (lf 1 6253978 16 40 false) (lf 1 6254920 16 40 true))
        (nd2 (lf 1 6256128 16 36 false) (lf 1 6257336 16 48 true))
        (nd2 (lf 1 6258033 16 42 false) (lf 1 6258852 16 44 true)))
      (nd3
        (nd2 (lf 1 6259773 16 40 false) (lf 1 6260838 16 40 true))
        (nd2 (lf 1 6261760 16 46 false) (lf 1 6262518 16 42 true))
        (nd2 (lf 1 6263419 16 42 false) (lf 1 6264156 16 44 true))))

private theorem certTree8c_ok :
    checkCertTree certTree8c = some (6147482, false, 6264156, true, 125) := by
  decide

private def certTree8d : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 6265324 16 38 false) (lf 1 6266552 16 40 true))
        (nd2 (lf 1 6267494 16 42 false) (lf 1 6268396 16 40 true))
        (nd2 (lf 1 6269358 16 44 false) (lf 1 6270054 16 48 true))
        (nd2 (lf 1 6270771 16 44 false) (lf 1 6271713 16 40 true)))
      (nd4
        (nd2 (lf 1 6272860 16 38 false) (lf 1 6273884 16 44 true))
        (nd2 (lf 1 6274683 16 40 false) (lf 1 6275748 16 40 true))
        (nd2 (lf 1 6276813 16 40 false) (lf 1 6277632 16 46 true))
        (nd2 (lf 1 6278574 16 40 false) (lf 1 6279598 16 44 true)))
      (nd4
        (nd2 (lf 1 6280335 16 44 false) (lf 1 6281196 16 42 true))
        (nd2 (lf 1 6282056 16 44 false) (lf 1 6282834 16 42 true))
        (nd2 (lf 1 6284124 16 36 false) (lf 1 6285394 16 42 true))
        (nd2 (lf 1 6286234 16 42 false) (lf 2 6287053 16 65 true)))
      (nd4
        (nd2 (lf 1 6287688 16 44 false) (lf 1 6288712 16 40 true))
        (nd2 (lf 1 6289756 16 42 false) (lf 1 6290575 16 46 true))
        (nd2 (lf 1 6291415 16 40 false) (lf 1 6292460 16 40 true))
        (nd2 (lf 1 6293504 16 40 false) (lf 1 6294364 16 44 true))))
    (nd4
      (nd4
        (nd2 (lf 1 6295388 16 38 false) (lf 1 6296515 16 42 true))
        (nd2 (lf 1 6297395 16 44 false) (lf 1 6298173 16 46 true))
        (nd2 (lf 1 6298890 16 46 false) (lf 1 6299771 16 42 true))
        (nd2 (lf 1 6300672 16 42 false) (lf 1 6301798 16 38 true)))
      (nd4
        (nd2 (lf 1 6302945 16 40 false) (lf 1 6303928 16 40 true))
        (nd2 (lf 1 6304809 16 44 false) (lf 1 6305669 16 42 true))
        (nd2 (lf 1 6306550 16 44 false) (lf 1 6307328 16 44 true))
        (nd2 (lf 1 6308413 16 40 false) (lf 1 6309499 16 48 true)))
      (nd4
        (nd2 (lf 1 6310052 16 46 false) (lf 1 6310912 16 42 true))
        (nd2 (lf 1 6312059 16 38 false) (lf 1 6313288 16 38 true))
        (nd2 (lf 1 6314332 16 50 false) (lf 1 6315028 16 42 true))
        (nd2 (lf 1 6315950 16 42 false) (lf 1 6316851 16 44 true)))
      (nd4
        (nd2 (lf 2 6317502 16 65 false) (lf 1 6318428 16 40 true))
        (nd2 (lf 1 6319493 16 40 false) (lf 1 6320517 16 40 true))
        (nd2 (lf 1 6321603 16 38 false) (lf 1 6322647 16 46 true))
        (nd2 (lf 1 6323261 16 46 false) (lf 1 6324285 16 40 true))))
    (nd4
      (nd4
        (nd2 (lf 1 6325391 16 42 false) (lf 1 6326272 16 44 true))
        (nd2 (lf 1 6327050 16 46 false) (lf 1 6327767 16 44 true))
        (nd2 (lf 1 6328771 16 40 false) (lf 1 6329713 16 42 true))
        (nd2 (lf 1 6330798 16 38 false) (lf 1 6332006 16 38 true)))
      (nd4
        (nd2 (lf 1 6333071 16 44 false) (lf 1 6333727 16 50 true))
        (nd2 (lf 1 6334464 16 44 false) (lf 1 6335304 16 44 true))
        (nd2 (lf 1 6336328 16 40 false) (lf 1 6337311 16 42 true))
        (nd2 (lf 1 6338212 16 40 false) (lf 1 6339133 16 42 true)))
      (nd4
        (nd2 (lf 1 6340137 16 40 false) (lf 1 6341202 16 40 true))
        (nd2 (lf 1 6342144 16 42 false) (lf 1 6343066 16 42 true))
        (nd2 (lf 1 6343987 16 44 false) (lf 1 6344868 16 42 true))
        (nd2 (lf 1 6345748 16 44 false) (lf 1 6346486 16 46 true)))
      (nd4
        (nd2 (lf 1 6347162 16 44 false) (lf 1 6348513 16 36 true))
        (nd2 (lf 1 6349844 16 42 false) (lf 1 6350561 16 52 true))
        (nd2 (lf 1 6351421 16 40 false) (lf 1 6352384 16 44 true))
        (nd2 (lf 1 6353142 16 44 false) (lf 1 6354104 16 42 true))))
    (nd4
      (nd4
        (nd2 (lf 1 6355067 16 42 false) (lf 1 6355927 16 43 true))
        (nd2 (lf 1 6356910 16 41 false) (lf 1 6357709 16 49 true))
        (nd2 (lf 1 6358774 16 39 false) (lf 1 6359880 16 41 true))
        (nd2 (lf 1 6360883 16 39 false) (lf 1 6361928 16 45 true)))
      (nd4
        (nd2 (lf 1 6362624 16 47 false) (lf 1 6363320 16 45 true))
        (nd2 (lf 1 6364180 16 43 false) (lf 1 6365225 16 39 true))
        (nd2 (lf 1 6366147 16 43 false) (lf 1 6367150 16 39 true))
        (nd2 (lf 1 6368317 16 39 false) (lf 1 6369321 16 47 true)))
      (nd4
        (nd2 (lf 1 6370079 16 43 false) (lf 1 6370816 16 51 true))
        (nd2 (lf 1 6371901 16 39 false) (lf 1 6373007 16 47 true))
        (nd2 (lf 1 6373704 16 43 false) (lf 1 6374523 16 45 true))
        (nd2 (lf 1 6375322 16 43 false) (lf 1 6376366 16 39 true)))
      (nd3
        (nd2 (lf 1 6377574 16 37 false) (lf 1 6378721 16 41 true))
        (nd2 (lf 1 6379540 16 45 false) (lf 1 6380319 16 43 true))
        (nd2 (lf 1 6381240 16 43 false) (lf 1 6382100 16 47 true))))

private theorem certTree8d_ok :
    checkCertTree certTree8d = some (6265324, false, 6382100, true, 125) := by
  decide

/-- Block 8 yields 502 distinct critical-line zeros of `hardyZ` strictly inside
`(5911224 / 1024, 6382100 / 1024)`. -/
theorem zetaCert8_zeros :
    5911224 ≤ 6382100 ∧
      (if true then 0 < hardyZ (((5911224 : ℕ) : ℝ) / 1024)
        else hardyZ (((5911224 : ℕ) : ℝ) / 1024) < 0) ∧
      (if true then 0 < hardyZ (((6382100 : ℕ) : ℝ) / 1024)
        else hardyZ (((6382100 : ℕ) : ℝ) / 1024) < 0) ∧
      ∃ Z : Finset ℝ, Z.card = 502 ∧
        ∀ t ∈ Z, ((5911224 : ℕ) : ℝ) / 1024 < t ∧
          t < ((6382100 : ℕ) : ℝ) / 1024 ∧ hardyZ t = 0 := by
  have ha := certTree_zeros certTree8a certTree8a_ok
  have hb := certTree_zeros certTree8b certTree8b_ok
  have hc := certTree_zeros certTree8c certTree8c_ok
  have hd := certTree_zeros certTree8d certTree8d_ok
  have hab := stitch_cert_zeros (by omega) (by decide) ha hb
  have hcd := stitch_cert_zeros (by omega) (by decide) hc hd
  simpa only [Nat.reduceAdd] using stitch_cert_zeros (by omega) (by decide) hab hcd

end ExplicitPrimeAbundancy
