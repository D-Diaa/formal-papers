module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignEngine

/-!
# Certified Critical-Line Zero Block 9

Pure-`Nat` kernel-verified sign-change certificate block 9 for `hardyZ` on
`[6382756/1024, 6834074/1024]`, yielding 486 distinct critical-line zeros.
-/

@[expose] public section

namespace ExplicitPrimeAbundancy

private def lf (m t a n : ℕ) (b : Bool) : CertTree := .leaf m t a n b

private def nd2 (x y : CertTree) : CertTree := .node x y

private def nd3 (x y z : CertTree) : CertTree := .node (.node x y) z

private def nd4 (w x y z : CertTree) : CertTree := .node (.node w x) (.node y z)

private def certTree9a : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 6382756 16 45 false) (lf 1 6383862 16 39 true))
        (nd2 (lf 1 6384927 16 41 false) (lf 1 6385910 16 41 true))
        (nd2 (lf 1 6386831 16 45 false) (lf 1 6387712 16 41 true))
        (nd2 (lf 1 6388797 16 39 false) (lf 1 6389821 16 43 true)))
      (nd4
        (nd2 (lf 1 6390538 16 47 false) (lf 1 6391439 16 41 true))
        (nd2 (lf 1 6392402 16 45 false) (lf 1 6393098 16 45 true))
        (nd2 (lf 1 6393938 16 41 false) (lf 1 6395105 16 37 true))
        (nd2 (lf 1 6396334 16 39 false) (lf 1 6397399 16 45 true)))
      (nd4
        (nd2 (lf 1 6398136 16 43 false) (lf 1 6398894 16 45 true))
        (nd2 (lf 1 6399713 16 43 false) (lf 1 6400696 16 41 true))
        (nd2 (lf 1 6401741 16 41 false) (lf 1 6402683 16 45 true))
        (nd2 (lf 1 6403256 16 47 false) (lf 1 6404444 16 37 true)))
      (nd4
        (nd2 (lf 1 6405571 16 45 false) (lf 1 6406410 16 41 true))
        (nd2 (lf 1 6407434 16 41 false) (lf 1 6408458 16 41 true))
        (nd2 (lf 1 6409359 16 47 false) (lf 1 6409994 16 49 true))
        (nd2 (lf 1 6410772 16 43 false) (lf 1 6411674 16 41 true))))
    (nd4
      (nd4
        (nd2 (lf 1 6412780 16 39 false) (lf 1 6413926 16 39 true))
        (nd2 (lf 1 6414950 16 41 false) (lf 1 6415852 16 43 true))
        (nd2 (lf 1 6416691 16 45 false) (lf 1 6417531 16 43 true))
        (nd2 (lf 1 6418514 16 41 false) (lf 1 6419395 16 45 true)))
      (nd4
        (nd2 (lf 1 6420296 16 41 false) (lf 1 6421238 16 43 true))
        (nd2 (lf 1 6422077 16 43 false) (lf 1 6422856 16 43 true))
        (nd2 (lf 1 6424125 16 37 false) (lf 1 6425436 16 45 true))
        (nd2 (lf 1 6426112 16 45 false) (lf 1 6426972 16 43 true)))
      (nd4
        (nd2 (lf 1 6427730 16 51 false) (lf 1 6428631 16 41 true))
        (nd2 (lf 1 6429553 16 45 false) (lf 1 6430331 16 43 true))
        (nd2 (lf 1 6431457 16 39 false) (lf 1 6432584 16 41 true))
        (nd2 (lf 1 6433505 16 41 false) (lf 1 6434427 16 43 true)))
      (nd4
        (nd2 (lf 1 6435267 16 43 false) (lf 1 6436209 16 41 true))
        (nd2 (lf 1 6437274 16 41 false) (lf 1 6438195 16 57 true))
        (nd2 (lf 1 6438789 16 45 false) (lf 1 6439649 16 43 true))
        (nd2 (lf 1 6440591 16 41 false) (lf 1 6441759 16 37 true))))
    (nd4
      (nd4
        (nd2 (lf 1 6442906 16 41 false) (lf 1 6443827 16 41 true))
        (nd2 (lf 1 6444790 16 43 false) (lf 1 6445691 16 47 true))
        (nd2 (lf 2 6446178 16 66 false) (lf 1 6447145 16 41 true))
        (nd2 (lf 1 6448271 16 41 false) (lf 1 6449254 16 43 true)))
      (nd4
        (nd2 (lf 1 6450012 16 43 false) (lf 1 6451016 16 39 true))
        (nd2 (lf 1 6452081 16 41 false) (lf 1 6453043 16 41 true))
        (nd2 (lf 1 6454047 16 41 false) (lf 1 6454989 16 47 true))
        (nd2 (lf 1 6455747 16 43 false) (lf 1 6456648 16 43 true)))
      (nd4
        (nd2 (lf 1 6457508 16 45 false) (lf 1 6458245 16 45 true))
        (nd2 (lf 1 6459187 16 39 false) (lf 1 6460457 16 37 true))
        (nd2 (lf 1 6461727 16 43 false) (lf 1 6462484 16 51 true))
        (nd2 (lf 1 6463078 16 45 false) (lf 1 6464102 16 41 true)))
      (nd4
        (nd2 (lf 1 6465085 16 45 false) (lf 1 6465966 16 41 true))
        (nd2 (lf 1 6466826 16 47 false) (lf 1 6467748 16 41 true))
        (nd2 (lf 1 6468628 16 45 false) (lf 1 6469612 16 39 true))
        (nd2 (lf 1 6470656 16 41 false) (lf 1 6471741 16 39 true))))
    (nd4
      (nd4
        (nd2 (lf 1 6472847 16 47 false) (lf 1 6473503 16 45 true))
        (nd2 (lf 1 6474383 16 43 false) (lf 1 6475203 16 47 true))
        (nd2 (lf 1 6475858 16 45 false) (lf 1 6477025 16 39 true))
        (nd2 (lf 1 6478090 16 43 false) (lf 1 6479012 16 39 true)))
      (nd4
        (nd2 (lf 1 6480077 16 41 false) (lf 1 6481060 16 43 true))
        (nd2 (lf 1 6481859 16 45 false) (lf 1 6482657 16 43 true))
        (nd2 (lf 1 6483681 16 41 false) (lf 1 6484705 16 43 true))
        (nd2 (lf 1 6485545 16 45 false) (lf 1 6486200 16 47 true)))
      (nd4
        (nd2 (lf 1 6487020 16 41 false) (lf 1 6488289 16 37 true))
        (nd2 (lf 1 6489498 16 41 false) (lf 1 6490440 16 41 true))
        (nd2 (lf 2 6491279 16 66 false) (lf 1 6492058 16 43 true))
        (nd2 (lf 1 6492918 16 45 false) (lf 1 6493737 16 43 true)))
      (lf 1 6494720 16 41 false))

private theorem certTree9a_ok :
    checkCertTree certTree9a = some (6382756, false, 6494720, false, 120) := by
  decide

private def certTree9b : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 6495580 16 43 true) (lf 1 6496666 16 39 false))
        (nd2 (lf 1 6497731 16 43 true) (lf 1 6498570 16 43 false))
        (nd2 (lf 1 6499451 16 43 true) (lf 1 6500516 16 39 false))
        (nd2 (lf 1 6501601 16 43 true) (lf 1 6502400 16 47 false)))
      (nd4
        (nd2 (lf 1 6503014 16 49 true) (lf 1 6503977 16 41 false))
        (nd2 (lf 1 6504919 16 43 true) (lf 1 6505677 16 43 false))
        (nd2 (lf 1 6506926 16 37 true) (lf 1 6508175 16 45 false))
        (nd2 (lf 1 6508974 16 43 true) (lf 1 6509855 16 45 false)))
      (nd4
        (nd2 (lf 1 6510572 16 45 true) (lf 1 6511411 16 43 false))
        (nd2 (lf 1 6512456 16 41 true) (lf 1 6513459 16 45 false))
        (nd2 (lf 1 6514278 16 43 true) (lf 1 6515098 16 45 false))
        (nd2 (lf 1 6516081 16 39 true) (lf 1 6517268 16 39 false)))
      (nd4
        (nd2 (lf 1 6518313 16 45 true) (lf 1 6519071 16 43 false))
        (nd2 (lf 1 6520074 16 41 true) (lf 1 6521016 16 49 false))
        (nd2 (lf 1 6521713 16 45 true) (lf 1 6522409 16 47 false))
        (nd2 (lf 1 6523351 16 41 true) (lf 1 6524559 16 39 false))))
    (nd4
      (nd4
        (nd2 (lf 1 6525706 16 43 true) (lf 1 6526566 16 43 false))
        (nd2 (lf 1 6527488 16 43 true) (lf 1 6528328 16 45 false))
        (nd2 (lf 1 6529229 16 41 true) (lf 1 6530191 16 43 false))
        (nd2 (lf 1 6531092 16 43 true) (lf 1 6531973 16 45 false)))
      (nd4
        (nd2 (lf 1 6532751 16 45 true) (lf 1 6533734 16 41 false))
        (nd2 (lf 1 6534676 16 41 true) (lf 1 6535803 16 39 false))
        (nd2 (lf 1 6537032 16 41 true) (lf 1 6537892 16 49 false))
        (nd2 (lf 1 6538506 16 47 true) (lf 1 6539284 16 45 false)))
      (nd4
        (nd2 (lf 1 6540247 16 41 true) (lf 1 6541189 16 43 false))
        (nd2 (lf 1 6542131 16 41 true) (lf 1 6543053 16 43 false))
        (nd2 (lf 1 6544159 16 39 true) (lf 1 6545306 16 47 false))
        (nd2 (lf 1 6545900 16 47 true) (lf 1 6546883 16 41 false)))
      (nd4
        (nd2 (lf 1 6547968 16 43 true) (lf 1 6548828 16 45 false))
        (nd2 (lf 1 6549688 16 43 true) (lf 1 6550548 16 47 false))
        (nd2 (lf 1 6551142 16 49 true) (lf 1 6552207 16 39 false))
        (nd2 (lf 1 6553477 16 37 true) (lf 1 6554624 16 45 false))))
    (nd4
      (nd4
        (nd2 (lf 1 6555382 16 43 true) (lf 1 6556283 16 43 false))
        (nd2 (lf 1 6557164 16 45 true) (lf 1 6558003 16 45 false))
        (nd2 (lf 1 6558700 16 47 true) (lf 1 6559785 16 39 false))
        (nd2 (lf 1 6560891 16 43 true) (lf 1 6561649 16 47 false)))
      (nd4
        (nd2 (lf 1 6562570 16 41 true) (lf 1 6563635 16 41 false))
        (nd2 (lf 1 6564700 16 41 true) (lf 1 6565663 16 43 false))
        (nd2 (lf 1 6566523 16 45 true) (lf 1 6567342 16 45 false))
        (nd2 (lf 1 6568161 16 45 true) (lf 1 6569001 16 43 false)))
      (nd4
        (nd2 (lf 1 6569841 16 43 true) (lf 1 6570865 16 39 false))
        (nd2 (lf 1 6572052 16 39 true) (lf 1 6573220 16 43 false))
        (nd2 (lf 1 6573998 16 47 true) (lf 1 6574797 16 43 false))
        (nd2 (lf 1 6575493 16 53 true) (lf 1 6576599 16 39 false)))
      (nd4
        (nd2 (lf 1 6577746 16 51 true) (lf 1 6578299 16 47 false))
        (nd2 (lf 1 6579180 16 43 true) (lf 1 6580183 16 41 false))
        (nd2 (lf 1 6581207 16 41 true) (lf 1 6582252 16 39 false))
        (nd2 (lf 1 6583296 16 41 true) (lf 1 6584279 16 43 false))))
    (nd4
      (nd4
        (nd2 (lf 2 6585139 16 67 true) (lf 1 6585836 16 45 false))
        (nd2 (lf 1 6586593 16 49 true) (lf 1 6587515 16 41 false))
        (nd2 (lf 1 6588518 16 41 true) (lf 1 6589583 16 39 false))
        (nd2 (lf 1 6590689 16 41 true) (lf 1 6591508 16 53 false)))
      (nd4
        (nd2 (lf 1 6592451 16 41 true) (lf 1 6593475 16 47 false))
        (nd2 (lf 1 6594232 16 43 true) (lf 1 6595195 16 43 false))
        (nd2 (lf 1 6596116 16 45 true) (lf 1 6596997 16 43 false))
        (nd2 (lf 1 6597857 16 45 true) (lf 1 6598451 16 47 false)))
      (nd4
        (nd2 (lf 1 6599762 16 37 true) (lf 1 6601093 16 41 false))
        (nd2 (lf 1 6601974 16 47 true) (lf 1 6602629 16 45 false))
        (nd2 (lf 1 6603551 16 43 true) (lf 1 6604411 16 47 false))
        (nd2 (lf 1 6605189 16 43 true) (lf 1 6606213 16 41 false)))
      (nd2 (lf 1 6607155 16 43 true) (lf 1 6608077 16 41 false)))

private theorem certTree9b_ok :
    checkCertTree certTree9b = some (6495580, true, 6608077, false, 121) := by
  decide

private def certTree9c : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 6609142 16 41 true) (lf 1 6610166 16 43 false))
        (nd2 (lf 1 6610924 16 45 true) (lf 1 6611927 16 41 false))
        (nd2 (lf 1 6613053 16 43 true) (lf 1 6613873 16 49 false))
        (nd2 (lf 1 6614569 16 45 true) (lf 1 6615306 16 47 false)))
      (nd4
        (nd2 (lf 1 6616228 16 41 true) (lf 1 6617354 16 39 false))
        (nd2 (lf 1 6618399 16 41 true) (lf 1 6619484 16 39 false))
        (nd2 (lf 1 6620570 16 47 true) (lf 1 6621204 16 47 false))
        (nd2 (lf 1 6621983 16 45 true) (lf 1 6622904 16 43 false)))
      (nd4
        (nd2 (lf 1 6623867 16 41 true) (lf 1 6624891 16 43 false))
        (nd2 (lf 1 6625731 16 47 true) (lf 1 6626509 16 43 false))
        (nd2 (lf 1 6627553 16 39 true) (lf 1 6628639 16 41 false))
        (nd2 (lf 1 6629704 16 41 true) (lf 1 6630728 16 45 false)))
      (nd4
        (nd2 (lf 1 6631342 16 51 true) (lf 1 6632264 16 43 false))
        (nd2 (lf 1 6633206 16 47 true) (lf 1 6633943 16 45 false))
        (nd2 (lf 1 6634680 16 45 true) (lf 1 6635930 16 37 false))
        (nd2 (lf 1 6637158 16 43 true) (lf 1 6638019 16 43 false))))
    (nd4
      (nd4
        (nd2 (lf 1 6638817 16 47 true) (lf 1 6639657 16 43 false))
        (nd2 (lf 1 6640701 16 41 true) (lf 1 6641603 16 47 false))
        (nd2 (lf 1 6642483 16 43 true) (lf 1 6643343 16 49 false))
        (nd2 (lf 1 6644163 16 43 true) (lf 1 6645043 16 43 false)))
      (nd4
        (nd2 (lf 1 6646088 16 39 true) (lf 1 6647276 16 39 false))
        (nd2 (lf 1 6648300 16 45 true) (lf 1 6649180 16 43 false))
        (nd2 (lf 1 6650122 16 49 true) (lf 2 6650634 16 67 false))
        (nd2 (lf 1 6651474 16 43 true) (lf 1 6652580 16 41 false)))
      (nd4
        (nd2 (lf 1 6653583 16 43 true) (lf 1 6654423 16 43 false))
        (nd2 (lf 1 6655447 16 41 true) (lf 1 6656553 16 41 false))
        (nd2 (lf 1 6657454 16 47 true) (lf 1 6658212 16 43 false))
        (nd2 (lf 1 6659215 16 41 true) (lf 1 6660239 16 43 false)))
      (nd4
        (nd2 (lf 1 6661140 16 47 true) (lf 1 6661673 16 57 false))
        (nd2 (lf 1 6662656 16 41 true) (lf 1 6663496 16 47 false))
        (nd2 (lf 1 6664745 16 37 true) (lf 1 6666056 16 47 false))
        (nd2 (lf 1 6666732 16 45 true) (lf 1 6667571 16 45 false))))
    (nd4
      (nd4
        (nd2 (lf 1 6668431 16 45 true) (lf 1 6669292 16 45 false))
        (nd2 (lf 1 6670213 16 43 true) (lf 1 6671094 16 45 false))
        (nd2 (lf 1 6672036 16 41 true) (lf 1 6673080 16 41 false))
        (nd2 (lf 1 6673981 16 45 true) (lf 1 6674821 16 41 false)))
      (nd4
        (nd2 (lf 1 6675968 16 39 true) (lf 1 6677074 16 45 false))
        (nd2 (lf 1 6677832 16 45 true) (lf 1 6678610 16 47 false))
        (nd2 (lf 1 6679450 16 43 true) (lf 1 6680310 16 45 false))
        (nd2 (lf 1 6681129 16 43 true) (lf 1 6682173 16 39 false)))
      (nd4
        (nd2 (lf 1 6683341 16 39 true) (lf 1 6684426 16 43 false))
        (nd2 (lf 1 6685286 16 43 true) (lf 1 6686126 16 47 false))
        (nd2 (lf 1 6686843 16 45 true) (lf 1 6687805 16 41 false))
        (nd2 (lf 1 6688870 16 41 true) (lf 1 6689833 16 45 false)))
      (nd4
        (nd2 (lf 1 6690488 16 49 true) (lf 1 6691246 16 43 false))
        (nd2 (lf 1 6692475 16 39 true) (lf 1 6693622 16 43 false))
        (nd2 (lf 1 6694502 16 41 true) (lf 1 6695506 16 43 false))
        (nd2 (lf 1 6696387 16 47 true) (lf 1 6697144 16 45 false))))
    (nd4
      (nd4
        (nd2 (lf 1 6697984 16 47 true) (lf 1 6698639 16 47 false))
        (nd2 (lf 1 6699786 16 39 true) (lf 1 6700872 16 43 false))
        (nd2 (lf 1 6701834 16 41 true) (lf 1 6702858 16 43 false))
        (nd2 (lf 1 6703677 16 45 true) (lf 1 6704558 16 43 false)))
      (nd4
        (nd2 (lf 1 6705582 16 41 true) (lf 1 6706565 16 47 false))
        (nd2 (lf 1 6707220 16 47 true) (lf 1 6708183 16 41 false))
        (nd2 (lf 1 6709105 16 47 true) (lf 1 6709801 16 45 false))
        (nd2 (lf 1 6710886 16 39 true) (lf 1 6712156 16 39 false)))
      (nd4
        (nd2 (lf 1 6713344 16 47 true) (lf 1 6713958 16 47 false))
        (nd2 (lf 1 6714634 16 47 true) (lf 1 6715576 16 43 false))
        (nd2 (lf 1 6716498 16 45 true) (lf 1 6717420 16 43 false))
        (nd2 (lf 1 6718341 16 43 true) (lf 1 6719263 16 41 false)))
      (nd2 (lf 1 6720307 16 41 true) (lf 1 6721290 16 43 false)))

private theorem certTree9c_ok :
    checkCertTree certTree9c = some (6609142, true, 6721290, false, 121) := by
  decide

private def certTree9d : CertTree :=
  nd4
    (nd4
      (nd4
        (nd2 (lf 1 6722232 16 41 true) (lf 1 6723154 16 45 false))
        (nd2 (lf 1 6724116 16 41 true) (lf 1 6725120 16 47 false))
        (nd2 (lf 1 6725837 16 47 true) (lf 1 6726615 16 47 false))
        (nd2 (lf 1 6727291 16 47 true) (lf 1 6728438 16 39 false)))
      (nd4
        (nd2 (lf 1 6729667 16 39 true) (lf 1 6730711 16 47 false))
        (nd2 (lf 1 6731489 16 43 true) (lf 1 6732493 16 43 false))
        (nd2 (lf 1 6733373 16 47 true) (lf 1 6733947 16 51 false))
        (nd2 (lf 1 6735012 16 41 true) (lf 1 6736097 16 43 false)))
      (nd4
        (nd2 (lf 1 6736876 16 45 true) (lf 1 6737715 16 43 false))
        (nd2 (lf 1 6738657 16 43 true) (lf 1 6739722 16 39 false))
        (nd2 (lf 1 6740869 16 41 true) (lf 1 6741832 16 49 false))
        (nd2 (lf 1 6742610 16 43 true) (lf 1 6743491 16 47 false)))
      (nd4
        (nd2 (lf 1 6744166 16 47 true) (lf 1 6745129 16 41 false))
        (nd2 (lf 1 6746030 16 47 true) (lf 1 6746890 16 42 false))
        (nd2 (lf 1 6748119 16 38 true) (lf 1 6749327 16 46 false))
        (nd2 (lf 1 6750024 16 46 true) (lf 1 6750740 16 46 false))))
    (nd4
      (nd4
        (nd2 (lf 1 6751724 16 42 true) (lf 1 6752809 16 42 false))
        (nd2 (lf 1 6753710 16 48 true) (lf 1 6754427 16 46 false))
        (nd2 (lf 1 6755246 16 44 true) (lf 1 6756188 16 42 false))
        (nd2 (lf 1 6757151 16 42 true) (lf 1 6758318 16 38 false)))
      (nd4
        (nd2 (lf 1 6759444 16 44 true) (lf 1 6760264 16 44 false))
        (nd2 (lf 1 6761144 16 48 true) (lf 1 6761923 16 46 false))
        (nd2 (lf 1 6762680 16 48 true) (lf 1 6763520 16 42 false))
        (nd2 (lf 1 6764605 16 40 true) (lf 1 6765711 16 42 false)))
      (nd4
        (nd2 (lf 1 6766449 16 54 true) (lf 1 6767493 16 40 false))
        (nd2 (lf 1 6768558 16 48 true) (lf 1 6769398 16 42 false))
        (nd2 (lf 1 6770360 16 46 true) (lf 1 6771180 16 44 false))
        (nd2 (lf 1 6772163 16 42 true) (lf 1 6773043 16 50 false)))
      (nd4
        (nd2 (lf 1 6773678 16 46 true) (lf 1 6774477 16 44 false))
        (nd2 (lf 1 6775747 16 38 true) (lf 1 6776996 16 42 false))
        (nd2 (lf 1 6777897 16 42 true) (lf 1 6778778 16 46 false))
        (nd2 (lf 1 6779433 16 48 true) (lf 1 6780314 16 42 false))))
    (nd4
      (nd4
        (nd2 (lf 1 6781317 16 42 true) (lf 1 6782198 16 44 false))
        (nd2 (lf 1 6783099 16 42 true) (lf 1 6783980 16 44 false))
        (nd2 (lf 1 6785004 16 40 true) (lf 1 6786068 16 42 false))
        (nd2 (lf 1 6786847 16 44 true) (lf 1 6787953 16 40 false)))
      (nd4
        (nd2 (lf 1 6789120 16 58 true) (lf 1 6789734 16 46 false))
        (nd2 (lf 1 6790451 16 48 true) (lf 1 6791291 16 44 false))
        (nd2 (lf 1 6792233 16 42 true) (lf 1 6793175 16 42 false))
        (nd2 (lf 1 6794281 16 40 true) (lf 1 6795387 16 42 false)))
      (nd4
        (nd2 (lf 1 6796349 16 44 true) (lf 1 6797169 16 48 false))
        (nd2 (lf 1 6797947 16 44 true) (lf 1 6798828 16 44 false))
        (nd2 (lf 1 6799831 16 42 true) (lf 1 6800794 16 44 false))
        (nd2 (lf 1 6801633 16 44 true) (lf 1 6802412 16 46 false)))
      (nd4
        (nd2 (lf 1 6803231 16 42 true) (lf 1 6804480 16 38 false))
        (nd2 (lf 1 6805729 16 44 true) (lf 1 6806487 16 46 false))
        (nd2 (lf 1 6807265 16 46 true) (lf 1 6808228 16 44 false))
        (nd2 (lf 1 6809108 16 56 true) (lf 1 6809682 16 46 false))))
    (nd4
      (nd4
        (nd2 (lf 1 6810685 16 42 true) (lf 1 6811730 16 40 false))
        (nd2 (lf 1 6812856 16 40 true) (lf 1 6813839 16 48 false))
        (nd2 (lf 1 6814618 16 42 true) (lf 1 6815601 16 42 false))
        (nd2 (lf 1 6816502 16 46 true) (lf 1 6817464 16 42 false)))
      (nd4
        (nd2 (lf 1 6818447 16 46 true) (lf 1 6819123 16 50 false))
        (nd2 (lf 1 6819922 16 44 true) (lf 1 6820884 16 42 false))
        (nd2 (lf 1 6821827 16 42 true) (lf 1 6822953 16 40 false))
        (nd2 (lf 1 6824120 16 42 true) (lf 1 6825083 16 48 false)))
      (nd4
        (nd2 (lf 1 6825800 16 46 true) (lf 1 6826537 16 48 false))
        (nd2 (lf 1 6827295 16 44 true) (lf 1 6828401 16 40 false))
        (nd2 (lf 1 6829466 16 46 true) (lf 1 6830080 16 50 false))
        (nd2 (lf 1 6831145 16 40 true) (lf 1 6832230 16 42 false)))
      (nd2 (lf 1 6833172 16 42 true) (lf 1 6834074 16 44 false)))

private theorem certTree9d_ok :
    checkCertTree certTree9d = some (6722232, true, 6834074, false, 121) := by
  decide

/-- Block 9 yields 486 distinct critical-line zeros of `hardyZ` strictly inside
`(6382756 / 1024, 6834074 / 1024)`. -/
theorem zetaCert9_zeros :
    6382756 ≤ 6834074 ∧
      (if false then 0 < hardyZ (((6382756 : ℕ) : ℝ) / 1024)
        else hardyZ (((6382756 : ℕ) : ℝ) / 1024) < 0) ∧
      (if false then 0 < hardyZ (((6834074 : ℕ) : ℝ) / 1024)
        else hardyZ (((6834074 : ℕ) : ℝ) / 1024) < 0) ∧
      ∃ Z : Finset ℝ, Z.card = 486 ∧
        ∀ t ∈ Z, ((6382756 : ℕ) : ℝ) / 1024 < t ∧
          t < ((6834074 : ℕ) : ℝ) / 1024 ∧ hardyZ t = 0 := by
  have ha := certTree_zeros certTree9a certTree9a_ok
  have hb := certTree_zeros certTree9b certTree9b_ok
  have hc := certTree_zeros certTree9c certTree9c_ok
  have hd := certTree_zeros certTree9d certTree9d_ok
  have hab := stitch_cert_zeros (by omega) (by decide) ha hb
  have hcd := stitch_cert_zeros (by omega) (by decide) hc hd
  simpa only [Nat.reduceAdd] using stitch_cert_zeros (by omega) (by decide) hab hcd

end ExplicitPrimeAbundancy
