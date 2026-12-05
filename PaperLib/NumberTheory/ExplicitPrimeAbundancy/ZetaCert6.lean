module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignEngine

/-!
# Certified Critical-Line Zero Block 6

Pure-`Nat` kernel-verified sign-change certificate block 6 for `hardyZ` on
`[4893655/1024, 5415055/1024]`, yielding 542 distinct critical-line zeros.
-/

@[expose] public section

namespace ExplicitPrimeAbundancy

private def lf (m t a n : ℕ) (b : Bool) : CertTree := .leaf m t a n b

private def nd2 (x y : CertTree) : CertTree := .node x y

private def nd3 (x y z : CertTree) : CertTree := .node (.node x y) z

private def nd4 (w x y z : CertTree) : CertTree := .node (.node w x) (.node y z)

private def certTree6a : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 4893655 16 36 false) (lf 1 4894679 16 38 true))
          (nd2 (lf 2 4895334 16 44 false) (lf 1 4896399 16 34 true))
          (nd2 (lf 1 4897546 16 38 false) (lf 1 4898324 16 44 true))
          (nd2 (lf 1 4899082 16 38 false) (lf 1 4899983 16 36 true)))
        (nd4
          (nd2 (lf 1 4901274 16 32 false) (lf 1 4902543 16 36 true))
          (nd2 (lf 1 4903465 16 38 false) (lf 1 4904284 16 40 true))
          (nd2 (lf 1 4905165 16 38 false) (lf 1 4906004 16 40 true))
          (nd2 (lf 1 4906906 16 36 false) (lf 1 4907930 16 37 true)))
        (nd4
          (nd2 (lf 1 4908892 16 35 false) (lf 1 4910060 16 33 true))
          (nd2 (lf 1 4911145 16 39 false) (lf 1 4911882 16 37 true))
          (nd2 (lf 1 4912927 16 35 false) (lf 1 4914094 16 35 true))
          (nd2 (lf 1 4915057 16 43 false) (lf 1 4915630 16 41 true)))
        (nd4
          (nd2 (lf 1 4916654 16 35 false) (lf 2 4917535 16 58 true))
          (nd2 (lf 1 4918477 16 35 false) (lf 1 4919706 16 33 true))
          (nd2 (lf 1 4920934 16 35 false) (lf 1 4921979 16 41 true))
          (nd2 (lf 1 4922614 16 41 false) (lf 1 4923494 16 37 true))))
      (nd4
        (nd4
          (nd2 (lf 1 4924416 16 39 false) (lf 1 4925420 16 35 true))
          (nd2 (lf 1 4926505 16 37 false) (lf 1 4927386 16 39 true))
          (nd2 (lf 1 4928184 16 37 false) (lf 1 4929393 16 33 true))
          (nd2 (lf 1 4930540 16 37 false) (lf 1 4931461 16 37 true)))
        (nd4
          (nd2 (lf 1 4932424 16 39 false) (lf 1 4933345 16 37 true))
          (nd2 (lf 1 4934267 16 39 false) (lf 1 4935045 16 41 true))
          (nd2 (lf 1 4935700 16 41 false) (lf 1 4937032 16 33 true))
          (nd2 (lf 1 4938281 16 37 false) (lf 1 4939223 16 35 true)))
        (nd4
          (nd2 (lf 1 4940186 16 39 false) (lf 1 4941025 16 37 true))
          (nd2 (lf 1 4941947 16 39 false) (lf 1 4942950 16 35 true))
          (nd2 (lf 1 4943913 16 39 false) (lf 1 4944773 16 37 true))
          (nd2 (lf 1 4945695 16 37 false) (lf 1 4946637 16 35 true)))
        (nd4
          (nd2 (lf 1 4947702 16 35 false) (lf 1 4948890 16 33 true))
          (nd2 (lf 1 4950077 16 37 false) (lf 1 4950917 16 43 true))
          (nd2 (lf 1 4951613 16 41 false) (lf 1 4952392 16 39 true))
          (nd2 (lf 1 4953457 16 35 false) (lf 1 4954460 16 39 true))))
      (nd4
        (nd4
          (nd2 (lf 1 4955361 16 35 false) (lf 1 4956508 16 33 true))
          (nd2 (lf 1 4957676 16 37 false) (lf 1 4958536 16 39 true))
          (nd2 (lf 1 4959375 16 37 false) (lf 1 4960420 16 37 true))
          (nd2 (lf 1 4961444 16 37 false) (lf 1 4962406 16 39 true)))
        (nd4
          (nd2 (lf 1 4963103 16 51 false) (lf 1 4963963 16 37 true))
          (nd2 (lf 1 4964905 16 37 false) (lf 1 4966216 16 33 true))
          (nd2 (lf 1 4967547 16 39 false) (lf 1 4968182 16 41 true))
          (nd2 (lf 1 4969165 16 37 false) (lf 1 4970189 16 41 true)))
        (nd4
          (nd2 (lf 1 4970824 16 41 false) (lf 1 4971766 16 37 true))
          (nd2 (lf 1 4972872 16 35 false) (lf 1 4973916 16 37 true))
          (nd2 (lf 1 4974817 16 37 false) (lf 1 4975800 16 35 true))
          (nd2 (lf 1 4976886 16 35 false) (lf 1 4977992 16 35 true)))
        (nd4
          (nd2 (lf 1 4978913 16 45 false) (lf 1 4979773 16 37 true))
          (nd2 (lf 1 4980716 16 43 false) (lf 1 4981432 16 39 true))
          (nd2 (lf 1 4982395 16 37 false) (lf 1 4983357 16 37 true))
          (nd2 (lf 1 4984586 16 33 false) (lf 1 4985815 16 37 true))))
      (nd4
        (nd4
          (nd2 (lf 1 4986757 16 37 false) (lf 2 4987469 16 58 true))
          (nd2 (lf 1 4988232 16 39 false) (lf 1 4989379 16 35 true))
          (nd2 (lf 1 4990444 16 39 false) (lf 1 4991283 16 39 true))
          (nd2 (lf 1 4992020 16 41 false) (lf 1 4993106 16 35 true)))
        (nd4
          (nd2 (lf 1 4994273 16 35 false) (lf 1 4995256 16 37 true))
          (nd2 (lf 1 4996342 16 35 false) (lf 1 4997427 16 41 true))
          (nd2 (lf 1 4998124 16 41 false) (lf 1 4998984 16 39 true))
          (nd2 (lf 1 4999803 16 41 false) (lf 1 5000704 16 37 true)))
        (nd4
          (nd2 (lf 1 5001892 16 33 false) (lf 1 5003039 16 37 true))
          (nd2 (lf 1 5004001 16 37 false) (lf 1 5004964 16 37 true))
          (nd2 (lf 1 5005865 16 39 false) (lf 1 5006868 16 37 true))
          (nd2 (lf 1 5007790 16 43 false) (lf 1 5008650 16 37 true)))
        (nd4
          (nd2 (lf 1 5009715 16 37 false) (lf 1 5010596 16 43 true))
          (nd2 (lf 1 5011169 16 41 false) (lf 1 5012541 16 33 true))
          (nd2 (lf 1 5013873 16 35 false) (lf 1 5014815 16 39 true))
          (nd2 (lf 1 5015593 16 39 false) (lf 1 5016392 16 39 true)))))
    (nd4
      (nd2 (lf 1 5017375 16 37 false) (lf 1 5018214 16 45 true))
      (nd2 (lf 1 5019238 16 35 false) (lf 1 5020221 16 39 true))
      (nd2 (lf 1 5021245 16 35 false) (lf 1 5022372 16 37 true))
      (lf 1 5023314 16 37 false))

private theorem certTree6a_ok :
    checkCertTree certTree6a = some (4893655, false, 5023314, false, 134) := by
  decide

private def certTree6b : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 5024174 16 39 true) (lf 1 5025239 16 35 false))
          (nd2 (lf 1 5026386 16 41 true) (lf 1 5027082 16 41 false))
          (nd2 (lf 1 5027799 16 41 true) (lf 1 5028721 16 37 false))
          (nd2 (lf 1 5029806 16 35 true) (lf 1 5030953 16 35 false)))
        (nd4
          (nd2 (lf 1 5032100 16 35 true) (lf 1 5033144 16 37 false))
          (nd2 (lf 1 5033984 16 41 true) (lf 1 5034783 16 39 false))
          (nd2 (lf 1 5035561 16 41 true) (lf 1 5036687 16 35 false))
          (nd2 (lf 1 5037752 16 41 true) (lf 1 5038510 16 37 false)))
        (nd4
          (nd2 (lf 1 5039534 16 35 true) (lf 1 5040497 16 37 false))
          (nd2 (lf 1 5041644 16 33 true) (lf 1 5042831 16 39 false))
          (nd2 (lf 1 5043630 16 39 true) (lf 1 5044490 16 39 false))
          (nd2 (lf 1 5045412 16 39 true) (lf 1 5046313 16 39 false)))
        (nd4
          (nd2 (lf 1 5047050 16 41 true) (lf 1 5048054 16 35 false))
          (nd2 (lf 1 5049364 16 33 true) (lf 1 5050655 16 41 false))
          (nd2 (lf 1 5051228 16 43 true) (lf 1 5052170 16 37 false))
          (nd2 (lf 1 5053194 16 37 true) (lf 1 5054136 16 37 false))))
      (nd4
        (nd4
          (nd2 (lf 1 5055119 16 37 true) (lf 1 5055980 16 41 false))
          (nd2 (lf 1 5056840 16 37 true) (lf 1 5057782 16 37 false))
          (nd2 (lf 1 5058847 16 35 true) (lf 1 5060035 16 35 false))
          (nd2 (lf 1 5061140 16 37 true) (lf 1 5062062 16 37 false)))
        (nd4
          (nd2 (lf 1 5062943 16 41 true) (lf 1 5063619 16 43 false))
          (nd2 (lf 1 5064438 16 39 true) (lf 1 5065564 16 35 false))
          (nd2 (lf 1 5066670 16 37 true) (lf 1 5067530 16 37 false))
          (nd2 (lf 1 5068636 16 35 true) (lf 1 5069804 16 37 false)))
        (nd4
          (nd2 (lf 1 5070541 16 43 true) (lf 1 5071462 16 37 false))
          (nd2 (lf 1 5072568 16 37 true) (lf 1 5073510 16 39 false))
          (nd2 (lf 1 5074330 16 39 true) (lf 1 5075108 16 41 false))
          (nd2 (lf 1 5075948 16 37 true) (lf 1 5077217 16 33 false)))
        (nd4
          (nd2 (lf 1 5078508 16 35 true) (lf 1 5079491 16 41 false))
          (nd2 (lf 1 5080269 16 39 true) (lf 1 5081068 16 41 false))
          (nd2 (lf 1 5082030 16 37 true) (lf 1 5083034 16 39 false))
          (nd2 (lf 1 5083791 16 39 true) (lf 1 5084918 16 35 false))))
      (nd4
        (nd4
          (nd2 (lf 1 5085962 16 45 true) (lf 1 5086904 16 35 false))
          (nd2 (lf 1 5087867 16 41 true) (lf 1 5088932 16 35 false))
          (nd2 (lf 1 5090120 16 39 true) (lf 1 5090898 16 43 false))
          (nd2 (lf 1 5091656 16 39 true) (lf 1 5092577 16 39 false)))
        (nd4
          (nd2 (lf 1 5093458 16 39 true) (lf 1 5094339 16 37 false))
          (nd2 (lf 1 5095567 16 33 true) (lf 1 5096776 16 37 false))
          (nd2 (lf 1 5097718 16 37 true) (lf 1 5098680 16 39 false))
          (nd2 (lf 1 5099377 16 41 true) (lf 1 5100278 16 37 false)))
        (nd4
          (nd2 (lf 1 5101384 16 35 true) (lf 1 5102428 16 39 false))
          (nd2 (lf 1 5103206 16 39 true) (lf 1 5103944 16 39 false))
          (nd2 (lf 1 5105152 16 33 true) (lf 1 5106360 16 37 false))
          (nd2 (lf 1 5107343 16 37 true) (lf 1 5108265 16 39 false)))
        (nd4
          (nd2 (lf 1 5109228 16 37 true) (lf 2 5110145 16 59 false))
          (nd2 (lf 1 5110702 16 41 true) (lf 1 5111706 16 37 false))
          (nd2 (lf 1 5112791 16 35 true) (lf 1 5113917 16 35 false))
          (nd2 (lf 1 5115044 16 35 true) (lf 1 5115945 16 43 false))))
      (nd4
        (nd4
          (nd2 (lf 1 5116785 16 37 true) (lf 1 5117829 16 37 false))
          (nd2 (lf 1 5118792 16 37 true) (lf 1 5119754 16 39 false))
          (nd2 (lf 1 5120553 16 41 true) (lf 1 5121454 16 37 false))
          (nd2 (lf 1 5122437 16 37 true) (lf 1 5123277 16 39 false)))
        (nd4
          (nd2 (lf 1 5124567 16 33 true) (lf 1 5125919 16 39 false))
          (nd2 (lf 1 5126636 16 41 true) (lf 1 5127332 16 41 false))
          (nd2 (lf 1 5128274 16 37 true) (lf 1 5129155 16 39 false))
          (nd2 (lf 1 5130199 16 35 true) (lf 2 5131116 16 59 false)))
        (nd4
          (nd2 (lf 1 5132083 16 35 true) (lf 1 5133230 16 35 false))
          (nd2 (lf 1 5134213 16 39 true) (lf 1 5135155 16 37 false))
          (nd2 (lf 1 5136138 16 37 true) (lf 1 5137142 16 37 false))
          (nd2 (lf 1 5138104 16 39 true) (lf 1 5138924 16 41 false)))
        (nd4
          (nd2 (lf 1 5139640 16 43 true) (lf 1 5140460 16 37 false))
          (nd2 (lf 1 5141791 16 33 true) (lf 1 5143040 16 39 false))
          (nd2 (lf 1 5143921 16 37 true) (lf 1 5144883 16 39 false))
          (nd2 (lf 1 5145784 16 39 true) (lf 1 5146583 16 43 false)))))
    (nd4
      (nd2 (lf 1 5147423 16 37 true) (lf 1 5148529 16 35 false))
      (nd2 (lf 1 5149553 16 39 true) (lf 1 5150351 16 39 false))
      (nd2 (lf 1 5151273 16 37 true) (lf 1 5152440 16 35 false))
      (nd2 (lf 1 5153546 16 37 true) (lf 1 5154570 16 37 false)))

private theorem certTree6b_ok :
    checkCertTree certTree6b = some (5024174, true, 5154570, false, 135) := by
  decide

private def certTree6c : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 5155594 16 43 true) (lf 1 5156147 16 43 false))
          (nd2 (lf 1 5157110 16 37 true) (lf 1 5158072 16 39 false))
          (nd2 (lf 1 5158871 16 39 true) (lf 1 5159977 16 35 false))
          (nd2 (lf 1 5161206 16 35 true) (lf 1 5162353 16 39 false)))
        (nd4
          (nd2 (lf 1 5163131 16 41 true) (lf 1 5163807 16 41 false))
          (nd2 (lf 1 5164933 16 35 true) (lf 1 5166080 16 39 false))
          (nd2 (lf 1 5166797 16 43 true) (lf 1 5167636 16 39 false))
          (nd2 (lf 1 5168599 16 37 true) (lf 1 5169541 16 37 false)))
        (nd4
          (nd2 (lf 1 5170729 16 35 true) (lf 1 5171896 16 37 false))
          (nd2 (lf 1 5172859 16 37 true) (lf 1 5173780 16 43 false))
          (nd2 (lf 1 5174538 16 39 true) (lf 1 5175378 16 41 false))
          (nd2 (lf 1 5176177 16 39 true) (lf 1 5177303 16 35 false)))
        (nd4
          (nd2 (lf 1 5178429 16 37 true) (lf 1 5179351 16 37 false))
          (nd2 (lf 1 5180334 16 37 true) (lf 1 5181399 16 37 false))
          (nd2 (lf 1 5182382 16 39 true) (lf 1 5183242 16 39 false))
          (nd2 (lf 1 5184184 16 37 true) (lf 1 5185208 16 39 false))))
      (nd4
        (nd4
          (nd2 (lf 1 5186028 16 47 true) (lf 1 5186703 16 39 false))
          (nd2 (lf 1 5187707 16 35 true) (lf 1 5189038 16 33 false))
          (nd2 (lf 1 5190328 16 39 true) (lf 1 5191045 16 41 false))
          (nd2 (lf 1 5191926 16 39 true) (lf 1 5192765 16 45 false)))
        (nd4
          (nd2 (lf 1 5193646 16 37 true) (lf 1 5194691 16 37 false))
          (nd2 (lf 1 5195674 16 39 true) (lf 1 5196452 16 41 false))
          (nd2 (lf 1 5197578 16 35 true) (lf 1 5198705 16 39 false))
          (nd2 (lf 1 5199483 16 37 true) (lf 1 5200630 16 35 false)))
        (nd4
          (nd2 (lf 1 5201756 16 41 true) (lf 1 5202534 16 39 false))
          (nd2 (lf 1 5203354 16 43 true) (lf 1 5204029 16 41 false))
          (nd2 (lf 1 5205115 16 35 true) (lf 1 5206118 16 39 false))
          (nd2 (lf 1 5207224 16 35 true) (lf 1 5208453 16 37 false)))
        (nd4
          (nd2 (lf 1 5209354 16 41 true) (lf 1 5210173 16 39 false))
          (nd2 (lf 1 5211034 16 41 true) (lf 1 5211955 16 37 false))
          (nd2 (lf 1 5212979 16 37 true) (lf 1 5213983 16 37 false))
          (nd2 (lf 1 5214843 16 43 true) (lf 1 5215560 16 39 false))))
      (nd4
        (nd4
          (nd2 (lf 1 5216727 16 35 true) (lf 1 5217997 16 35 false))
          (nd2 (lf 1 5219103 16 45 true) (lf 1 5219758 16 39 false))
          (nd2 (lf 1 5220721 16 39 true) (lf 1 5221663 16 41 false))
          (nd2 (lf 1 5222461 16 39 true) (lf 1 5223219 16 41 false)))
        (nd4
          (nd2 (lf 1 5224387 16 35 true) (lf 1 5225595 16 37 false))
          (nd2 (lf 1 5226557 16 39 true) (lf 1 5227500 16 37 false))
          (nd2 (lf 1 5228380 16 43 true) (lf 1 5229322 16 37 false))
          (nd2 (lf 1 5230428 16 37 true) (lf 1 5231309 16 43 false)))
        (nd4
          (nd2 (lf 1 5232067 16 39 true) (lf 1 5232988 16 39 false))
          (nd2 (lf 1 5233848 16 39 true) (lf 1 5234995 16 35 false))
          (nd2 (lf 1 5236183 16 37 true) (lf 1 5237268 16 37 false))
          (nd2 (lf 1 5238313 16 47 true) (lf 1 5238948 16 41 false)))
        (nd4
          (nd2 (lf 1 5239624 16 43 true) (lf 1 5240709 16 37 false))
          (nd2 (lf 1 5241795 16 39 true) (lf 1 5242696 16 39 false))
          (nd2 (lf 1 5243597 16 37 true) (lf 1 5244682 16 35 false))
          (nd2 (lf 1 5245788 16 37 true) (lf 1 5246648 16 39 false))))
      (nd4
        (nd4
          (nd2 (lf 1 5247652 16 37 true) (lf 1 5248717 16 39 false))
          (nd2 (lf 1 5249536 16 43 true) (lf 1 5250335 16 39 false))
          (nd2 (lf 1 5251256 16 39 true) (lf 1 5251932 16 45 false))
          (nd2 (lf 1 5253243 16 34 true) (lf 1 5254595 16 36 false)))
        (nd4
          (nd2 (lf 1 5255496 16 40 true) (lf 1 5256212 16 40 false))
          (nd2 (lf 1 5257196 16 38 true) (lf 1 5258158 16 42 false))
          (nd2 (lf 1 5258957 16 38 true) (lf 1 5259960 16 38 false))
          (nd2 (lf 1 5260923 16 38 true) (lf 1 5261906 16 38 false)))
        (nd4
          (nd2 (lf 1 5262766 16 40 true) (lf 1 5263831 16 34 false))
          (nd2 (lf 1 5265060 16 36 true) (lf 1 5266084 16 42 false))
          (nd2 (lf 1 5266862 16 40 true) (lf 1 5267722 16 42 false))
          (nd2 (lf 1 5268541 16 40 true) (lf 1 5269340 16 40 false)))
        (nd4
          (nd2 (lf 1 5270426 16 36 true) (lf 1 5271470 16 38 false))
          (nd2 (lf 1 5272576 16 34 true) (lf 1 5273743 16 38 false))
          (nd2 (lf 1 5274542 16 44 true) (lf 1 5275341 16 38 false))
          (nd2 (lf 1 5276262 16 38 true) (lf 1 5277368 16 36 false)))))
    (nd4
      (nd2 (lf 2 5278474 16 60 true) (lf 1 5278966 16 44 false))
      (nd2 (lf 1 5279846 16 38 true) (lf 1 5280993 16 36 false))
      (nd2 (lf 1 5282161 16 36 true) (lf 1 5283267 16 36 false))
      (nd2 (lf 1 5284270 16 40 true) (lf 1 5285089 16 40 false)))

private theorem certTree6c_ok :
    checkCertTree certTree6c = some (5155594, true, 5285089, false, 135) := by
  decide

private def certTree6d : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 5285970 16 40 true) (lf 1 5286748 16 44 false))
          (nd2 (lf 1 5287588 16 38 true) (lf 1 5288673 16 36 false))
          (nd2 (lf 1 5289738 16 38 true) (lf 1 5290783 16 36 false))
          (nd2 (lf 1 5291766 16 40 true) (lf 1 5292626 16 38 false)))
        (nd4
          (nd2 (lf 1 5293711 16 36 true) (lf 1 5294776 16 40 false))
          (nd2 (lf 1 5295534 16 46 true) (lf 1 5296394 16 38 false))
          (nd2 (lf 1 5297377 16 40 true) (lf 1 5298196 16 40 false))
          (nd2 (lf 1 5298975 16 38 true) (lf 1 5300326 16 34 false)))
        (nd4
          (nd2 (lf 1 5301658 16 42 true) (lf 1 5302415 16 38 false))
          (nd2 (lf 1 5303276 16 44 true) (lf 1 5304033 16 40 false))
          (nd2 (lf 1 5305016 16 38 true) (lf 1 5306020 16 38 false))
          (nd2 (lf 1 5306941 16 38 true) (lf 1 5307884 16 38 false)))
        (nd4
          (nd2 (lf 1 5308764 16 38 true) (lf 1 5309911 16 34 false))
          (nd2 (lf 1 5310996 16 42 true) (lf 1 5311857 16 38 false))
          (nd2 (lf 1 5312942 16 38 true) (lf 1 5313946 16 40 false))
          (nd2 (lf 1 5314662 16 44 true) (lf 1 5315379 16 42 false))))
      (nd4
        (nd4
          (nd2 (lf 1 5316260 16 38 true) (lf 1 5317407 16 36 false))
          (nd2 (lf 1 5318615 16 36 true) (lf 1 5319598 16 42 false))
          (nd2 (lf 1 5320561 16 36 true) (lf 1 5321626 16 44 false))
          (nd2 (lf 1 5322199 16 42 true) (lf 1 5323264 16 36 false)))
        (nd4
          (nd2 (lf 1 5324288 16 42 true) (lf 1 5325169 16 38 false))
          (nd2 (lf 1 5326090 16 40 true) (lf 1 5326909 16 38 false))
          (nd2 (lf 1 5327913 16 36 true) (lf 1 5329142 16 34 false))
          (nd2 (lf 1 5330371 16 38 true) (lf 1 5331190 16 42 false)))
        (nd4
          (nd2 (lf 1 5331907 16 42 true) (lf 1 5332787 16 38 false))
          (nd2 (lf 1 5333729 16 40 true) (lf 1 5334630 16 38 false))
          (nd2 (lf 1 5335511 16 38 true) (lf 1 5336699 16 34 false))
          (nd2 (lf 1 5337907 16 38 true) (lf 1 5338726 16 42 false)))
        (nd4
          (nd2 (lf 1 5339525 16 38 true) (lf 1 5340590 16 36 false))
          (nd2 (lf 1 5341655 16 38 true) (lf 1 5342495 16 40 false))
          (nd2 (lf 1 5343375 16 40 true) (lf 1 5344133 16 44 false))
          (nd2 (lf 1 5345034 16 38 true) (lf 1 5346161 16 36 false))))
      (nd4
        (nd4
          (nd2 (lf 1 5347369 16 36 true) (lf 1 5348475 16 40 false))
          (nd2 (lf 1 5349315 16 38 true) (lf 1 5350236 16 40 false))
          (nd2 (lf 1 5351076 16 40 true) (lf 2 5351690 16 60 false))
          (nd2 (lf 1 5352858 16 36 true) (lf 1 5354045 16 38 false)))
        (nd4
          (nd2 (lf 2 5354713 12 109 true) (lf 1 5355745 16 36 false))
          (nd2 (lf 1 5356892 16 38 true) (lf 1 5357896 16 38 false))
          (nd2 (lf 1 5358858 16 40 true) (lf 1 5359759 16 38 false))
          (nd2 (lf 1 5360722 16 40 true) (lf 1 5361582 16 42 false)))
        (nd4
          (nd2 (lf 1 5362319 16 42 true) (lf 1 5363159 16 38 false))
          (nd2 (lf 1 5364306 16 34 true) (lf 1 5365576 16 34 false))
          (nd2 (lf 1 5366743 16 40 true) (lf 1 5367460 16 48 false))
          (nd2 (lf 1 5368197 16 40 true) (lf 1 5369201 16 38 false)))
        (nd4
          (nd2 (lf 1 5370204 16 38 true) (lf 1 5371167 16 40 false))
          (nd2 (lf 1 5371945 16 42 true) (lf 1 5372928 16 36 false))
          (nd2 (lf 1 5373972 16 38 true) (lf 1 5374915 16 38 false))
          (nd2 (lf 1 5376020 16 36 true) (lf 1 5377167 16 38 false))))
      (nd4
        (nd4
          (nd2 (lf 1 5378150 16 42 true) (lf 1 5378785 16 48 false))
          (nd2 (lf 1 5379584 16 40 true) (lf 1 5380547 16 38 false))
          (nd2 (lf 1 5381427 16 40 true) (lf 1 5382533 16 36 false))
          (nd2 (lf 1 5383660 16 38 true) (lf 1 5384684 16 36 false)))
        (nd4
          (nd2 (lf 1 5385646 16 40 true) (lf 1 5386547 16 38 false))
          (nd2 (lf 1 5387346 16 52 true) (lf 1 5388349 16 36 false))
          (nd2 (lf 1 5389414 16 42 true) (lf 1 5390234 16 40 false))
          (nd2 (lf 1 5391094 16 42 true) (lf 1 5391749 16 42 false)))
        (nd4
          (nd2 (lf 1 5393121 16 34 true) (lf 1 5394473 16 44 false))
          (nd2 (lf 1 5395169 16 38 true) (lf 1 5396152 16 38 false))
          (nd2 (lf 1 5397053 16 42 true) (lf 1 5397832 16 40 false))
          (nd2 (lf 1 5398671 16 40 true) (lf 1 5399654 16 38 false)))
        (nd4
          (nd2 (lf 1 5400719 16 36 true) (lf 1 5401764 16 38 false))
          (nd2 (lf 1 5402767 16 38 true) (lf 1 5403730 16 38 false))
          (nd2 (lf 1 5404611 16 38 true) (lf 1 5405696 16 36 false))
          (nd2 (lf 1 5406740 16 42 true) (lf 1 5407498 16 40 false)))))
    (nd4
      (nd2 (lf 1 5408195 16 46 true) (lf 1 5409219 16 38 false))
      (nd2 (lf 1 5410120 16 44 true) (lf 1 5411164 16 36 false))
      (nd2 (lf 1 5412434 16 36 true) (lf 1 5413601 16 40 false))
      (nd2 (lf 1 5414318 16 42 true) (lf 1 5415055 16 42 false)))

private theorem certTree6d_ok :
    checkCertTree certTree6d = some (5285970, true, 5415055, false, 135) := by
  decide

/-- Block 6 yields 542 distinct critical-line zeros of `hardyZ` strictly inside
`(4893655 / 1024, 5415055 / 1024)`. -/
theorem zetaCert6_zeros :
    4893655 ≤ 5415055 ∧
      (if false then 0 < hardyZ (((4893655 : ℕ) : ℝ) / 1024)
        else hardyZ (((4893655 : ℕ) : ℝ) / 1024) < 0) ∧
      (if false then 0 < hardyZ (((5415055 : ℕ) : ℝ) / 1024)
        else hardyZ (((5415055 : ℕ) : ℝ) / 1024) < 0) ∧
      ∃ Z : Finset ℝ, Z.card = 542 ∧
        ∀ t ∈ Z, ((4893655 : ℕ) : ℝ) / 1024 < t ∧
          t < ((5415055 : ℕ) : ℝ) / 1024 ∧ hardyZ t = 0 := by
  have ha := certTree_zeros certTree6a certTree6a_ok
  have hb := certTree_zeros certTree6b certTree6b_ok
  have hc := certTree_zeros certTree6c certTree6c_ok
  have hd := certTree_zeros certTree6d certTree6d_ok
  have hab := stitch_cert_zeros (by omega) (by decide) ha hb
  have hcd := stitch_cert_zeros (by omega) (by decide) hc hd
  simpa only [Nat.reduceAdd] using stitch_cert_zeros (by omega) (by decide) hab hcd

end ExplicitPrimeAbundancy
