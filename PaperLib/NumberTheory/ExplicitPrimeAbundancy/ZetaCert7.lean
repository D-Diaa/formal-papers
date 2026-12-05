module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignEngine

/-!
# Certified Critical-Line Zero Block 7

Pure-`Nat` kernel-verified sign-change certificate block 7 for `hardyZ` on
`[5415916/1024, 5910446/1024]`, yielding 521 distinct critical-line zeros.
-/

@[expose] public section

namespace ExplicitPrimeAbundancy

private def lf (m t a n : ℕ) (b : Bool) : CertTree := .leaf m t a n b

private def nd2 (x y : CertTree) : CertTree := .node x y

private def nd3 (x y z : CertTree) : CertTree := .node (.node x y) z

private def nd4 (w x y z : CertTree) : CertTree := .node (.node w x) (.node y z)

private def certTree7a : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 5415916 16 40 true) (lf 1 5416980 16 36 false))
          (nd2 (lf 1 5418004 16 40 true) (lf 1 5418844 16 40 false))
          (nd2 (lf 1 5419704 16 40 true) (lf 1 5420810 16 36 false))
          (nd2 (lf 1 5421875 16 38 true) (lf 1 5422899 16 36 false)))
        (nd4
          (nd2 (lf 1 5423964 16 42 true) (lf 1 5424722 16 40 false))
          (nd2 (lf 1 5425705 16 38 true) (lf 1 5426627 16 48 false))
          (nd2 (lf 1 5427139 16 44 true) (lf 1 5428183 16 36 false))
          (nd2 (lf 1 5429453 16 34 true) (lf 1 5430641 16 38 false)))
        (nd4
          (nd2 (lf 1 5431480 16 40 true) (lf 1 5432361 16 38 false))
          (nd2 (lf 1 5433344 16 38 true) (lf 1 5434245 16 40 false))
          (nd2 (lf 1 5435085 16 40 true) (lf 1 5436109 16 38 false))
          (nd2 (lf 1 5437112 16 42 true) (lf 1 5437788 16 42 false)))
        (nd4
          (nd2 (lf 1 5438792 16 36 true) (lf 1 5439939 16 36 false))
          (nd2 (lf 1 5441106 16 36 true) (lf 1 5442212 16 42 false))
          (nd2 (lf 1 5442908 16 42 true) (lf 1 5443768 16 40 false))
          (nd2 (lf 1 5444506 16 44 true) (lf 1 5445509 16 38 false))))
      (nd4
        (nd4
          (nd2 (lf 1 5446554 16 38 true) (lf 1 5447434 16 38 false))
          (nd2 (lf 1 5448540 16 36 true) (lf 1 5449708 16 38 false))
          (nd2 (lf 1 5450609 16 42 true) (lf 1 5451264 16 42 false))
          (nd2 (lf 1 5452411 16 36 true) (lf 1 5453537 16 42 false)))
        (nd4
          (nd2 (lf 1 5454275 16 42 true) (lf 1 5455053 16 42 false))
          (nd2 (lf 1 5455913 16 38 true) (lf 1 5456876 16 38 false))
          (nd2 (lf 1 5458104 16 34 true) (lf 1 5459333 16 38 false))
          (nd2 (lf 1 5460173 16 40 true) (lf 1 5461094 16 40 false)))
        (nd4
          (nd2 (lf 1 5461914 16 48 true) (lf 1 5462733 16 40 false))
          (nd2 (lf 1 5463654 16 40 true) (lf 1 5464617 16 38 false))
          (nd2 (lf 1 5465702 16 38 true) (lf 1 5466685 16 40 false))
          (nd2 (lf 1 5467484 16 40 true) (lf 1 5468631 16 36 false)))
        (nd4
          (nd2 (lf 1 5469757 16 40 true) (lf 1 5470638 16 38 false))
          (nd2 (lf 1 5471539 16 42 true) (lf 1 5472338 16 40 false))
          (nd2 (lf 1 5473280 16 40 true) (lf 1 5474099 16 42 false))
          (nd2 (lf 1 5474877 16 40 true) (lf 1 5476188 16 34 false))))
      (nd4
        (nd4
          (nd2 (lf 1 5477458 16 40 true) (lf 1 5478318 16 40 false))
          (nd2 (lf 1 5479199 16 40 true) (lf 1 5479956 16 42 false))
          (nd2 (lf 1 5480858 16 38 true) (lf 1 5481964 16 38 false))
          (nd2 (lf 1 5482967 16 42 true) (lf 1 5483602 16 42 false)))
        (nd4
          (nd2 (lf 1 5484585 16 38 true) (lf 1 5485691 16 36 false))
          (nd2 (lf 1 5486776 16 38 true) (lf 1 5487759 16 38 false))
          (nd2 (lf 1 5488824 16 38 true) (lf 1 5489848 16 42 false))
          (nd2 (lf 1 5490463 16 54 true) (lf 1 5491241 16 40 false)))
        (nd4
          (nd2 (lf 1 5492122 16 40 true) (lf 1 5493268 16 36 false))
          (nd2 (lf 1 5494292 16 42 true) (lf 1 5495337 16 36 false))
          (nd2 (lf 1 5496443 16 42 true) (lf 1 5497221 16 40 false))
          (nd2 (lf 1 5498184 16 38 true) (lf 1 5499126 16 40 false)))
        (nd4
          (nd2 (lf 1 5500047 16 40 true) (lf 1 5501010 16 38 false))
          (nd2 (lf 1 5501891 16 42 true) (lf 1 5502689 16 40 false))
          (nd2 (lf 1 5503529 16 38 true) (lf 1 5504819 16 34 false))
          (nd2 (lf 1 5506150 16 38 true) (lf 1 5507011 16 44 false))))
      (nd4
        (nd4
          (nd2 (lf 1 5507604 16 44 true) (lf 1 5508588 16 38 false))
          (nd2 (lf 1 5509591 16 40 true) (lf 1 5510287 16 44 false))
          (nd2 (lf 1 5511332 16 36 true) (lf 1 5512376 16 38 false))
          (nd2 (lf 1 5513400 16 36 true) (lf 1 5514465 16 38 false)))
        (nd4
          (nd2 (lf 1 5515284 16 40 true) (lf 1 5516308 16 36 false))
          (nd2 (lf 1 5517373 16 40 true) (lf 1 5518275 16 40 false))
          (nd2 (lf 1 5519114 16 50 true) (lf 1 5519872 16 40 false))
          (nd2 (lf 1 5520671 16 42 true) (lf 1 5521777 16 36 false)))
        (nd4
          (nd2 (lf 1 5522944 16 36 true) (lf 1 5524029 16 38 false))
          (nd2 (lf 1 5525053 16 38 true) (lf 1 5525996 16 42 false))
          (nd2 (lf 1 5526671 16 56 true) (lf 1 5527429 16 40 false))
          (nd2 (lf 1 5528576 16 36 true) (lf 1 5529641 16 40 false)))
        (nd4
          (nd2 (lf 1 5530440 16 40 true) (lf 1 5531259 16 40 false))
          (nd2 (lf 1 5532365 16 36 true) (lf 1 5533512 16 38 false))
          (nd2 (lf 1 5534495 16 38 true) (lf 1 5535478 16 40 false))
          (nd2 (lf 1 5536358 16 40 true) (lf 1 5537178 16 42 false)))))
    (nd2 (lf 1 5537997 16 40 true) (lf 1 5538918 16 40 false))

private theorem certTree7a_ok :
    checkCertTree certTree7a = some (5415916, true, 5538918, false, 129) := by
  decide

private def certTree7b : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 5539697 16 42 true) (lf 1 5540987 16 34 false))
          (nd2 (lf 1 5542298 16 40 true) (lf 1 5543014 16 42 false))
          (nd2 (lf 1 5543875 16 40 true) (lf 1 5544776 16 40 false))
          (nd2 (lf 1 5545820 16 38 true) (lf 1 5546824 16 42 false)))
        (nd4
          (nd2 (lf 1 5547500 16 44 true) (lf 1 5548503 16 38 false))
          (nd2 (lf 1 5549466 16 42 true) (lf 1 5550285 16 38 false))
          (nd2 (lf 1 5551473 16 36 true) (lf 1 5552722 16 38 false))
          (nd2 (lf 1 5553644 16 52 true) (lf 1 5554442 16 40 false)))
        (nd4
          (nd2 (lf 2 5555302 16 61 true) (lf 1 5555958 16 42 false))
          (nd2 (lf 1 5557002 16 38 true) (lf 1 5558047 16 38 false))
          (nd2 (lf 1 5559050 16 38 true) (lf 1 5560013 16 38 false))
          (nd2 (lf 1 5561078 16 36 true) (lf 1 5562143 16 42 false)))
        (nd4
          (nd2 (lf 1 5562880 16 40 true) (lf 1 5563843 16 38 false))
          (nd2 (lf 1 5564908 16 38 true) (lf 1 5565870 16 46 false))
          (nd2 (lf 1 5566587 16 42 true) (lf 2 5567197 16 61 false))
          (nd2 (lf 1 5568369 16 36 true) (lf 1 5569659 16 36 false))))
      (nd4
        (nd4
          (nd2 (lf 1 5570785 16 40 true) (lf 1 5571645 16 40 false))
          (nd2 (lf 1 5572485 16 42 true) (lf 1 5573366 16 40 false))
          (nd2 (lf 1 5574185 16 44 true) (lf 1 5575107 16 38 false))
          (nd2 (lf 1 5576131 16 38 true) (lf 1 5577073 16 38 false)))
        (nd4
          (nd2 (lf 1 5578056 16 38 true) (lf 1 5579100 16 38 false))
          (nd2 (lf 1 5579960 16 42 true) (lf 1 5581087 16 36 false))
          (nd2 (lf 1 5582295 16 46 true) (lf 1 5582868 16 44 false))
          (nd2 (lf 1 5583708 16 40 true) (lf 1 5584650 16 40 false)))
        (nd4
          (nd2 (lf 1 5585510 16 40 true) (lf 1 5586412 16 38 false))
          (nd2 (lf 1 5587558 16 36 true) (lf 1 5588808 16 36 false))
          (nd2 (lf 1 5589893 16 46 true) (lf 1 5590446 16 42 false))
          (nd2 (lf 1 5591368 16 40 true) (lf 1 5592330 16 40 false)))
        (nd4
          (nd2 (lf 1 5593313 16 38 true) (lf 1 5594317 16 40 false))
          (nd2 (lf 1 5595136 16 44 true) (lf 1 5595894 16 40 false))
          (nd2 (lf 1 5597000 16 36 true) (lf 1 5598208 16 36 false))
          (nd2 (lf 1 5599232 16 42 true) (lf 1 5600113 16 38 false))))
      (nd4
        (nd4
          (nd2 (lf 1 5601096 16 42 true) (lf 1 5601935 16 42 false))
          (nd2 (lf 1 5602734 16 44 true) (lf 1 5603369 16 44 false))
          (nd2 (lf 1 5604557 16 36 true) (lf 1 5605745 16 38 false))
          (nd2 (lf 1 5606707 16 38 true) (lf 1 5607670 16 38 false)))
        (nd4
          (nd2 (lf 1 5608632 16 39 true) (lf 1 5609533 16 41 false))
          (nd2 (lf 1 5610435 16 39 true) (lf 1 5611459 16 39 false))
          (nd2 (lf 1 5612339 16 47 true) (lf 1 5613117 16 39 false))
          (nd2 (lf 1 5614100 16 39 true) (lf 1 5614879 16 43 false)))
        (nd4
          (nd2 (lf 1 5616128 16 35 true) (lf 1 5617398 16 39 false))
          (nd2 (lf 1 5618319 16 41 true) (lf 1 5619159 16 43 false))
          (nd2 (lf 1 5619753 16 47 true) (lf 1 5620716 16 39 false))
          (nd2 (lf 1 5621801 16 39 true) (lf 1 5622682 16 41 false)))
        (nd4
          (nd2 (lf 1 5623542 16 39 true) (lf 1 5624709 16 35 false))
          (nd2 (lf 1 5625774 16 47 true) (lf 1 5626593 16 39 false))
          (nd2 (lf 1 5627576 16 39 true) (lf 1 5628600 16 37 false))
          (nd2 (lf 1 5629665 16 41 true) (lf 1 5630362 16 45 false))))
      (nd4
        (nd4
          (nd2 (lf 1 5631160 16 41 true) (lf 1 5632020 16 41 false))
          (nd2 (lf 1 5632942 16 37 true) (lf 1 5634212 16 35 false))
          (nd2 (lf 1 5635441 16 45 true) (lf 1 5636178 16 39 false))
          (nd2 (lf 1 5637161 16 39 true) (lf 1 5638062 16 41 false)))
        (nd4
          (nd2 (lf 1 5638799 16 43 true) (lf 1 5639721 16 39 false))
          (nd2 (lf 1 5640827 16 37 true) (lf 1 5641830 16 41 false))
          (nd2 (lf 1 5642527 16 41 true) (lf 1 5643510 16 37 false))
          (nd2 (lf 1 5644698 16 37 true) (lf 1 5645824 16 39 false)))
        (nd4
          (nd2 (lf 1 5646725 16 41 true) (lf 1 5647544 16 43 false))
          (nd2 (lf 1 5648425 16 39 true) (lf 1 5649306 16 43 false))
          (nd2 (lf 1 5650043 16 41 true) (lf 1 5651046 16 37 false))
          (nd2 (lf 1 5652152 16 37 true) (lf 1 5653320 16 37 false)))
        (nd4
          (nd2 (lf 1 5654426 16 41 true) (lf 1 5655142 16 43 false))
          (nd2 (lf 1 5655880 16 43 true) (lf 1 5656986 16 37 false))
          (nd2 (lf 1 5658071 16 43 true) (lf 1 5658829 16 41 false))
          (nd2 (lf 1 5659668 16 41 true) (lf 1 5660488 16 39 false)))))
    (nd2
      (nd2 (lf 1 5661614 16 37 true) (lf 1 5662659 16 41 false))
      (lf 1 5663744 16 35 true))

private theorem certTree7b_ok :
    checkCertTree certTree7b = some (5539697, true, 5663744, true, 130) := by
  decide

private def certTree7c : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 5664932 16 43 false) (lf 1 5665649 16 43 true))
          (nd2 (lf 1 5666427 16 43 false) (lf 1 5667246 16 41 true))
          (nd2 (lf 1 5668127 16 41 false) (lf 1 5669171 16 37 true))
          (nd2 (lf 1 5670236 16 39 false) (lf 1 5671199 16 39 true)))
        (nd4
          (nd2 (lf 1 5672202 16 37 false) (lf 1 5673206 16 39 true))
          (nd2 (lf 1 5674127 16 39 false) (lf 1 5675110 16 39 true))
          (nd2 (lf 1 5675971 16 47 false) (lf 1 5676892 16 39 true))
          (nd2 (lf 1 5677896 16 43 false) (lf 1 5678531 16 45 true)))
        (nd4
          (nd2 (lf 1 5679309 16 39 false) (lf 1 5680681 16 35 true))
          (nd2 (lf 1 5682033 16 39 false) (lf 1 5682790 16 45 true))
          (nd2 (lf 1 5683569 16 41 false) (lf 1 5684531 16 39 true))
          (nd2 (lf 1 5685330 16 49 false) (lf 1 5686272 16 39 true)))
        (nd4
          (nd2 (lf 1 5687255 16 41 false) (lf 1 5688177 16 39 true))
          (nd2 (lf 1 5689139 16 39 false) (lf 1 5690143 16 37 true))
          (nd2 (lf 1 5691167 16 39 false) (lf 1 5692129 16 39 true))
          (nd2 (lf 1 5693194 16 39 false) (lf 1 5694218 16 41 true))))
      (nd4
        (nd4
          (nd2 (lf 1 5695017 16 47 false) (lf 1 5695549 16 47 true))
          (nd2 (lf 1 5696573 16 39 false) (lf 1 5697577 16 39 true))
          (nd2 (lf 1 5698601 16 37 false) (lf 1 5699768 16 37 true))
          (nd2 (lf 1 5700854 16 41 false) (lf 1 5701734 16 41 true)))
        (nd4
          (nd2 (lf 2 5702488 16 62 false) (lf 1 5703270 16 41 true))
          (nd2 (lf 1 5704397 16 37 false) (lf 1 5705482 16 41 true))
          (nd2 (lf 1 5706138 16 45 false) (lf 1 5707059 16 39 true))
          (nd2 (lf 1 5707960 16 41 false) (lf 1 5709107 16 35 true)))
        (nd4
          (nd2 (lf 1 5710356 16 37 false) (lf 1 5711278 16 43 true))
          (nd2 (lf 1 5712056 16 41 false) (lf 1 5712957 16 41 true))
          (nd2 (lf 1 5713818 16 41 false) (lf 1 5714637 16 43 true))
          (nd2 (lf 1 5715436 16 41 false) (lf 1 5716623 16 35 true)))
        (nd4
          (nd2 (lf 1 5717811 16 39 false) (lf 1 5718774 16 39 true))
          (nd2 (lf 1 5719532 16 43 false) (lf 1 5720535 16 37 true))
          (nd2 (lf 1 5721600 16 41 false) (lf 1 5722440 16 41 true))
          (nd2 (lf 1 5723341 16 41 false) (lf 1 5724201 16 41 true))))
      (nd4
        (nd4
          (nd2 (lf 1 5725082 16 39 false) (lf 1 5725880 16 41 true))
          (nd2 (lf 1 5727048 16 35 false) (lf 1 5728276 16 37 true))
          (nd2 (lf 1 5729321 16 39 false) (lf 1 5730243 16 45 true))
          (nd2 (lf 1 5730877 16 45 false) (lf 1 5731738 16 41 true)))
        (nd4
          (nd2 (lf 1 5732618 16 41 false) (lf 1 5733724 16 37 true))
          (nd2 (lf 1 5734748 16 45 false) (lf 1 5735404 16 41 true))
          (nd2 (lf 1 5736612 16 35 false) (lf 1 5737779 16 43 true))
          (nd2 (lf 1 5738496 16 41 false) (lf 1 5739520 16 37 true)))
        (nd4
          (nd2 (lf 1 5740585 16 41 false) (lf 1 5741445 16 43 true))
          (nd2 (lf 1 5742223 16 43 false) (lf 1 5742981 16 43 true))
          (nd2 (lf 1 5743821 16 39 false) (lf 1 5745050 16 35 true))
          (nd2 (lf 1 5746278 16 37 false) (lf 1 5747282 16 39 true)))
        (nd4
          (nd2 (lf 1 5748122 16 43 false) (lf 1 5748879 16 41 true))
          (nd2 (lf 1 5749862 16 39 false) (lf 1 5750784 16 43 true))
          (nd2 (lf 1 5751644 16 39 false) (lf 1 5752627 16 39 true))
          (nd2 (lf 1 5753610 16 39 false) (lf 1 5754470 16 41 true))))
      (nd4
        (nd4
          (nd2 (lf 1 5755433 16 37 false) (lf 1 5756621 16 37 true))
          (nd2 (lf 1 5757788 16 41 false) (lf 1 5758566 16 47 true))
          (nd2 (lf 1 5759304 16 41 false) (lf 1 5760184 16 41 true))
          (nd2 (lf 1 5761085 16 41 false) (lf 1 5761925 16 41 true)))
        (nd4
          (nd2 (lf 1 5762929 16 37 false) (lf 1 5764137 16 37 true))
          (nd2 (lf 1 5765243 16 43 false) (lf 1 5766083 16 39 true))
          (nd2 (lf 1 5767004 16 43 false) (lf 1 5767741 16 43 true))
          (nd2 (lf 1 5768806 16 37 false) (lf 1 5769892 16 43 true)))
        (nd4
          (nd2 (lf 1 5770691 16 41 false) (lf 1 5771366 16 49 true))
          (nd2 (lf 1 5772288 16 39 false) (lf 1 5773476 16 37 true))
          (nd2 (lf 1 5774664 16 37 false) (lf 1 5775626 16 47 true))
          (nd2 (lf 1 5776507 16 39 false) (lf 1 5777551 16 45 true)))
        (nd4
          (nd2 (lf 1 5778207 16 45 false) (lf 1 5778862 16 45 true))
          (nd2 (lf 1 5780009 16 37 false) (lf 1 5781033 16 43 true))
          (nd2 (lf 1 5782016 16 37 false) (lf 1 5783040 16 41 true))
          (nd2 (lf 1 5783982 16 39 false) (lf 1 5784965 16 39 true)))))
    (nd2 (lf 1 5785928 16 39 false) (lf 1 5786931 16 41 true))

private theorem certTree7c_ok :
    checkCertTree certTree7c = some (5664932, false, 5786931, true, 129) := by
  decide

private def certTree7d : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 5787771 16 45 false) (lf 1 5788590 16 41 true))
          (nd2 (lf 1 5789491 16 41 false) (lf 1 5790331 16 41 true))
          (nd2 (lf 1 5791191 16 39 false) (lf 1 5792522 16 35 true))
          (nd2 (lf 1 5793874 16 43 false) (lf 1 5794488 16 45 true)))
        (nd4
          (nd2 (lf 1 5795267 16 41 false) (lf 1 5796127 16 41 true))
          (nd2 (lf 1 5797151 16 39 false) (lf 1 5798093 16 43 true))
          (nd2 (lf 1 5798953 16 39 false) (lf 1 5799895 16 41 true))
          (nd2 (lf 1 5800878 16 39 false) (lf 1 5801943 16 39 true)))
        (nd4
          (nd2 (lf 1 5802906 16 39 false) (lf 1 5803930 16 39 true))
          (nd2 (lf 1 5804974 16 41 false) (lf 1 5805793 16 45 true))
          (nd2 (lf 1 5806633 16 41 false) (lf 1 5807432 16 49 true))
          (nd2 (lf 1 5808108 16 41 false) (lf 1 5809336 16 37 true)))
        (nd4
          (nd2 (lf 1 5810524 16 39 false) (lf 1 5811466 16 39 true))
          (nd2 (lf 1 5812490 16 39 false) (lf 1 5813432 16 45 true))
          (nd2 (lf 1 5814170 16 41 false) (lf 1 5815050 16 41 true))
          (nd2 (lf 1 5816054 16 39 false) (lf 1 5817098 16 41 true))))
      (nd4
        (nd4
          (nd2 (lf 1 5817979 16 43 false) (lf 2 5818573 16 63 true))
          (nd2 (lf 1 5819699 16 37 false) (lf 1 5820928 16 37 true))
          (nd2 (lf 1 5822013 16 39 false) (lf 1 5822956 16 41 true))
          (nd2 (lf 1 5823734 16 47 false) (lf 1 5824492 16 41 true)))
        (nd4
          (nd2 (lf 1 5825454 16 41 false) (lf 1 5826294 16 45 true))
          (nd2 (lf 1 5827215 16 39 false) (lf 1 5828301 16 37 true))
          (nd2 (lf 1 5829448 16 37 false) (lf 1 5830533 16 43 true))
          (nd2 (lf 1 5831127 16 49 false) (lf 1 5832110 16 39 true)))
        (nd4
          (nd2 (lf 1 5833257 16 39 false) (lf 1 5834220 16 43 true))
          (nd2 (lf 1 5834895 16 45 false) (lf 1 5835715 16 41 true))
          (nd2 (lf 1 5836718 16 39 false) (lf 1 5837558 16 43 true))
          (nd2 (lf 1 5838746 16 35 false) (lf 1 5839995 16 39 true)))
        (nd4
          (nd2 (lf 1 5840916 16 41 false) (lf 1 5841736 16 43 true))
          (nd2 (lf 1 5842555 16 43 false) (lf 1 5843313 16 45 true))
          (nd2 (lf 1 5844234 16 39 false) (lf 1 5845361 16 39 true))
          (nd2 (lf 1 5846303 16 43 false) (lf 1 5847163 16 39 true))))
      (nd4
        (nd4
          (nd2 (lf 1 5848166 16 39 false) (lf 1 5849252 16 37 true))
          (nd2 (lf 1 5850337 16 41 false) (lf 1 5851075 16 47 true))
          (nd2 (lf 1 5852037 16 39 false) (lf 1 5853123 16 43 true))
          (nd2 (lf 1 5853737 16 47 false) (lf 1 5854556 16 41 true)))
        (nd4
          (nd2 (lf 1 5855396 16 41 false) (lf 1 5856686 16 35 true))
          (nd2 (lf 1 5857956 16 41 false) (lf 1 5858796 16 41 true))
          (nd2 (lf 1 5859615 16 43 false) (lf 1 5860516 16 41 true))
          (nd2 (lf 1 5861356 16 45 false) (lf 1 5862339 16 39 true)))
        (nd4
          (nd2 (lf 1 5863363 16 43 false) (lf 1 5864079 16 41 true))
          (nd2 (lf 1 5865062 16 39 false) (lf 1 5866107 16 39 true))
          (nd2 (lf 1 5867049 16 39 false) (lf 1 5868134 16 37 true))
          (nd2 (lf 1 5869302 16 41 false) (lf 1 5870162 16 45 true)))
        (nd4
          (nd2 (lf 1 5870858 16 45 false) (lf 1 5871596 16 43 true))
          (nd2 (lf 1 5872558 16 39 false) (lf 1 5873562 16 39 true))
          (nd2 (lf 1 5874504 16 39 false) (lf 1 5875630 16 37 true))
          (nd2 (lf 1 5876756 16 39 false) (lf 1 5877658 16 43 true))))
      (nd4
        (nd4
          (nd2 (lf 1 5878374 16 43 false) (lf 1 5879337 16 39 true))
          (nd2 (lf 1 5880381 16 41 false) (lf 1 5881283 16 41 true))
          (nd2 (lf 1 5882204 16 41 false) (lf 1 5882982 16 45 true))
          (nd2 (lf 1 5883699 16 41 false) (lf 1 5884989 16 35 true)))
        (nd4
          (nd2 (lf 1 5886259 16 39 false) (lf 1 5887160 16 41 true))
          (nd2 (lf 1 5887959 16 53 false) (lf 1 5888840 16 39 true))
          (nd2 (lf 1 5889802 16 45 false) (lf 1 5890478 16 43 true))
          (nd2 (lf 1 5891359 16 39 false) (lf 1 5892547 16 37 true)))
        (nd4
          (nd2 (lf 1 5893591 16 43 false) (lf 1 5894431 16 39 true))
          (nd2 (lf 1 5895475 16 39 false) (lf 1 5896397 16 43 true))
          (nd2 (lf 1 5897380 16 39 false) (lf 1 5898465 16 43 true))
          (nd2 (lf 1 5899162 16 45 false) (lf 1 5900063 16 41 true)))
        (nd4
          (nd2 (lf 1 5900902 16 49 false) (lf 1 5901722 16 39 true))
          (nd2 (lf 1 5902787 16 37 false) (lf 1 5903974 16 37 true))
          (nd2 (lf 1 5905142 16 39 false) (lf 1 5906084 16 43 true))
          (nd2 (lf 1 5906780 16 45 false) (lf 1 5907436 16 45 true)))))
    (nd2
      (nd2 (lf 1 5908500 16 39 false) (lf 1 5909627 16 41 true))
      (lf 1 5910446 16 45 false))

private theorem certTree7d_ok :
    checkCertTree certTree7d = some (5787771, false, 5910446, false, 130) := by
  decide

/-- Block 7 yields 521 distinct critical-line zeros of `hardyZ` strictly inside
`(5415916 / 1024, 5910446 / 1024)`. -/
theorem zetaCert7_zeros :
    5415916 ≤ 5910446 ∧
      (if true then 0 < hardyZ (((5415916 : ℕ) : ℝ) / 1024)
        else hardyZ (((5415916 : ℕ) : ℝ) / 1024) < 0) ∧
      (if false then 0 < hardyZ (((5910446 : ℕ) : ℝ) / 1024)
        else hardyZ (((5910446 : ℕ) : ℝ) / 1024) < 0) ∧
      ∃ Z : Finset ℝ, Z.card = 521 ∧
        ∀ t ∈ Z, ((5415916 : ℕ) : ℝ) / 1024 < t ∧
          t < ((5910446 : ℕ) : ℝ) / 1024 ∧ hardyZ t = 0 := by
  have ha := certTree_zeros certTree7a certTree7a_ok
  have hb := certTree_zeros certTree7b certTree7b_ok
  have hc := certTree_zeros certTree7c certTree7c_ok
  have hd := certTree_zeros certTree7d certTree7d_ok
  have hab := stitch_cert_zeros (by omega) (by decide) ha hb
  have hcd := stitch_cert_zeros (by omega) (by decide) hc hd
  simpa only [Nat.reduceAdd] using stitch_cert_zeros (by omega) (by decide) hab hcd

end ExplicitPrimeAbundancy
