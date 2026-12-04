/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaNumericCert

/-!
# Certified Hardy `Z`-Function Sign and Backlund Top-Line Checkers

This module provides the `1 ≤ n ≤ 168` precomputed table (`zetaTree`) and fixed-point order-10
Euler–Maclaurin evaluator (`zetaEM5Core`), together with kernel-reducible boolean checkers for
Stirling phase accuracy, Hardy `Z`-function signs on the critical line, and lower bounds for
`Re(riemannZeta (σ + 671 i))` on the Backlund top line, all proved unconditionally under
standard Lean axioms.

## Main definitions

* `PaperLib.NumberTheory.ExplicitPrimeAbundancy.zetaTree` — precomputed balanced tree of
  `1 / √n` and `log n` approximations for `1 ≤ n ≤ 168`.
* `PaperLib.NumberTheory.ExplicitPrimeAbundancy.zetaEM5Core` — fixed-point order-10
  Euler–Maclaurin evaluator paired with the table reciprocal square root for `N`.
* `PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkStirlingTheta` — fixed-point checker for
  Stirling phase accuracy `|fpVal θS - stirlingTheta t| < π / 2 - 5 / t`.
* `PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkHardyZSign`,
  `PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkHardyZList` — boolean sign checkers for
  `hardyZ` at critical-line points and sample lists.
* `PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkTopLinePt`,
  `PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkTopLineRange` — boolean lower-bound checkers
  for `Re(riemannZeta (σ + 671 i))` at rational points and midpoint ranges.

## Main results

* `PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkZTree_zetaTree`,
  `PaperLib.NumberTheory.ExplicitPrimeAbundancy.zetaEM5Core_sound` — table verification and
  order-10 Euler–Maclaurin error bound for `zetaEM5Core`.
* `PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkHardyZSign_sound`,
  `PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkHardyZList_sound` — sign soundness for
  `hardyZ` at certified points and point lists.
* `PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkTopLinePt_sound`,
  `PaperLib.NumberTheory.ExplicitPrimeAbundancy.checkTopLineRange_sound` — certified lower bounds
  for `Re(riemannZeta (σ + 671 i))` at single points and midpoint ranges.

## References

* A. M. Turing, "Some Calculations of the Riemann Zeta-Function", *Proc. London Math. Soc.* (3)
  **3** (1953), 99–117, DOI `10.1112/plms/s3-3.1.99`.
* R. J. Backlund, "Über die Nullstellen der Riemannschen Zetafunktion", *Acta Math.* (1916),
  DOI `10.1007/bf02422950`.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer-Verlag, Berlin, 1993,
  DOI `10.1007/978-3-662-02945-9`.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*,
  Cambridge Univ. Press, 2006, DOI `10.1017/cbo9780511618314`.
-/

namespace PaperLib.NumberTheory.ExplicitPrimeAbundancy

open Complex

public section

/-- Precomputed balanced tree of `1 / √n` and `log n` for `1 ≤ n ≤ 168`. -/
@[expose] def zetaTree : ZTree :=
  .node 1 169 (.node 1 85 (.node 1 43 (.node 1 22 (.node 1 11 (.node 1 6 (.node 1 3 (.leaf 1
  1000000000 0) (.leaf 2 707106781 693147181)) (.node 3 6 (.leaf 3 577350269 1098612289) (.node
  4 6 (.leaf 4 500000000 1386294361) (.leaf 5 447213595 1609437912)))) (.node 6 11 (.node 6 8
  (.leaf 6 408248290 1791759469) (.leaf 7 377964473 1945910149)) (.node 8 11 (.leaf 8 353553390
  2079441542) (.node 9 11 (.leaf 9 333333333 2197224577) (.leaf 10 316227766 2302585093)))))
  (.node 11 22 (.node 11 16 (.node 11 13 (.leaf 11 301511344 2397895273) (.leaf 12 288675134
  2484906650)) (.node 13 16 (.leaf 13 277350098 2564949357) (.node 14 16 (.leaf 14 267261241
  2639057330) (.leaf 15 258198889 2708050201)))) (.node 16 22 (.node 16 19 (.leaf 16 250000000
  2772588722) (.node 17 19 (.leaf 17 242535625 2833213344) (.leaf 18 235702260 2890371758)))
  (.node 19 22 (.leaf 19 229415733 2944438979) (.node 20 22 (.leaf 20 223606797 2995732274)
  (.leaf 21 218217890 3044522438)))))) (.node 22 43 (.node 22 32 (.node 22 27 (.node 22 24
  (.leaf 22 213200716 3091042453) (.leaf 23 208514414 3135494216)) (.node 24 27 (.leaf 24
  204124145 3178053830) (.node 25 27 (.leaf 25 200000000 3218875825) (.leaf 26 196116135
  3258096538)))) (.node 27 32 (.node 27 29 (.leaf 27 192450089 3295836866) (.leaf 28 188982236
  3332204510)) (.node 29 32 (.leaf 29 185695338 3367295830) (.node 30 32 (.leaf 30 182574185
  3401197382) (.leaf 31 179605302 3433987204))))) (.node 32 43 (.node 32 37 (.node 32 34 (.leaf
  32 176776695 3465735903) (.leaf 33 174077655 3496507561)) (.node 34 37 (.leaf 34 171498585
  3526360525) (.node 35 37 (.leaf 35 169030850 3555348061) (.leaf 36 166666666 3583518938))))
  (.node 37 43 (.node 37 40 (.leaf 37 164398987 3610917913) (.node 38 40 (.leaf 38 162221421
  3637586160) (.leaf 39 160128153 3663561646))) (.node 40 43 (.leaf 40 158113883 3688879454)
  (.node 41 43 (.leaf 41 156173761 3713572067) (.leaf 42 154303349 3737669618))))))) (.node 43
  85 (.node 43 64 (.node 43 53 (.node 43 48 (.node 43 45 (.leaf 43 152498570 3761200116) (.leaf
  44 150755672 3784189634)) (.node 45 48 (.leaf 45 149071198 3806662490) (.node 46 48 (.leaf 46
  147441956 3828641396) (.leaf 47 145864991 3850147602)))) (.node 48 53 (.node 48 50 (.leaf 48
  144337567 3871201011) (.leaf 49 142857142 3891820298)) (.node 50 53 (.leaf 50 141421356
  3912023005) (.node 51 53 (.leaf 51 140028008 3931825633) (.leaf 52 138675049 3951243719)))))
  (.node 53 64 (.node 53 58 (.node 53 55 (.leaf 53 137360563 3970291914) (.leaf 54 136082763
  3988984047)) (.node 55 58 (.leaf 55 134839972 4007333185) (.node 56 58 (.leaf 56 133630620
  4025351691) (.leaf 57 132453235 4043051268)))) (.node 58 64 (.node 58 61 (.leaf 58 131306432
  4060443011) (.node 59 61 (.leaf 59 130188910 4077537444) (.leaf 60 129099444 4094344562)))
  (.node 61 64 (.leaf 61 128036879 4110873864) (.node 62 64 (.leaf 62 127000127 4127134385)
  (.leaf 63 125988157 4143134726)))))) (.node 64 85 (.node 64 74 (.node 64 69 (.node 64 66
  (.leaf 64 125000000 4158883083) (.leaf 65 124034734 4174387270)) (.node 66 69 (.leaf 66
  123091490 4189654742) (.node 67 69 (.leaf 67 122169444 4204692619) (.leaf 68 121267812
  4219507705)))) (.node 69 74 (.node 69 71 (.leaf 69 120385853 4234106505) (.leaf 70 119522860
  4248495242)) (.node 71 74 (.leaf 71 118678165 4262679877) (.node 72 74 (.leaf 72 117851130
  4276666119) (.leaf 73 117041147 4290459441))))) (.node 74 85 (.node 74 79 (.node 74 76 (.leaf
  74 116247638 4304065093) (.leaf 75 115470053 4317488114)) (.node 76 79 (.leaf 76 114707866
  4330733340) (.node 77 79 (.leaf 77 113960576 4343805422) (.leaf 78 113227703 4356708827))))
  (.node 79 85 (.node 79 82 (.leaf 79 112508790 4369447852) (.node 80 82 (.leaf 80 111803398
  4382026635) (.leaf 81 111111111 4394449155))) (.node 82 85 (.leaf 82 110431526 4406719247)
  (.node 83 85 (.leaf 83 109764259 4418840608) (.leaf 84 109108945 4430816799)))))))) (.node 85
  169 (.node 85 127 (.node 85 106 (.node 85 95 (.node 85 90 (.node 85 87 (.leaf 85 108465228
  4442651256) (.leaf 86 107832773 4454347296)) (.node 87 90 (.leaf 87 107211253 4465908119)
  (.node 88 90 (.leaf 88 106600358 4477336814) (.leaf 89 105999788 4488636370)))) (.node 90 95
  (.node 90 92 (.leaf 90 105409255 4499809670) (.leaf 91 104828483 4510859507)) (.node 92 95
  (.leaf 92 104257207 4521788577) (.node 93 95 (.leaf 93 103695169 4532599493) (.leaf 94
  103142124 4543294782))))) (.node 95 106 (.node 95 100 (.node 95 97 (.leaf 95 102597835
  4553876892) (.leaf 96 102062072 4564348191)) (.node 97 100 (.leaf 97 101534616 4574710979)
  (.node 98 100 (.leaf 98 101015254 4584967479) (.leaf 99 100503781 4595119850)))) (.node 100
  106 (.node 100 103 (.leaf 100 100000000 4605170186) (.node 101 103 (.leaf 101 99503719
  4615120517) (.leaf 102 99014754 4624972813))) (.node 103 106 (.leaf 103 98532927 4634728988)
  (.node 104 106 (.leaf 104 98058067 4644390899) (.leaf 105 97590007 4653960350)))))) (.node 106
  127 (.node 106 116 (.node 106 111 (.node 106 108 (.leaf 106 97128586 4663439094) (.leaf 107
  96673648 4672828834)) (.node 108 111 (.leaf 108 96225044 4682131227) (.node 109 111 (.leaf 109
  95782628 4691347882) (.leaf 110 95346258 4700480366)))) (.node 111 116 (.node 111 113 (.leaf
  111 94915799 4709530201) (.leaf 112 94491118 4718498871)) (.node 113 116 (.leaf 113 94072086
  4727387819) (.node 114 116 (.leaf 114 93658581 4736198448) (.leaf 115 93250480 4744932128)))))
  (.node 116 127 (.node 116 121 (.node 116 118 (.leaf 116 92847669 4753590191) (.leaf 117
  92450032 4762173935)) (.node 118 121 (.leaf 118 92057461 4770684624) (.node 119 121 (.leaf 119
  91669849 4779123493) (.leaf 120 91287092 4787491743)))) (.node 121 127 (.node 121 124 (.leaf
  121 90909090 4795790546) (.node 122 124 (.leaf 122 90535746 4804021045) (.leaf 123 90166963
  4812184355))) (.node 124 127 (.leaf 124 89802651 4820281566) (.node 125 127 (.leaf 125
  89442719 4828313737) (.leaf 126 89087080 4836281907))))))) (.node 127 169 (.node 127 148
  (.node 127 137 (.node 127 132 (.node 127 129 (.leaf 127 88735650 4844187086) (.leaf 128
  88388347 4852030264)) (.node 129 132 (.leaf 129 88045090 4859812404) (.node 130 132 (.leaf 130
  87705801 4867534450) (.leaf 131 87370405 4875197323)))) (.node 132 137 (.node 132 134 (.leaf
  132 87038827 4882801923) (.leaf 133 86710996 4890349128)) (.node 134 137 (.leaf 134 86386842
  4897839800) (.node 135 137 (.leaf 135 86066296 4905274778) (.leaf 136 85749292 4912654886)))))
  (.node 137 148 (.node 137 142 (.node 137 139 (.leaf 137 85435765 4919980926) (.leaf 138
  85125653 4927253685)) (.node 139 142 (.leaf 139 84818892 4934473933) (.node 140 142 (.leaf 140
  84515425 4941642423) (.leaf 141 84215192 4948759890)))) (.node 142 148 (.node 142 145 (.leaf
  142 83918135 4955827058) (.node 143 145 (.leaf 143 83624201 4962844630) (.leaf 144 83333333
  4969813300))) (.node 145 148 (.leaf 145 83045479 4976733742) (.node 146 148 (.leaf 146
  82760588 4983606622) (.leaf 147 82478609 4990432587)))))) (.node 148 169 (.node 148 158 (.node
  148 153 (.node 148 150 (.leaf 148 82199493 4997212274) (.leaf 149 81923192 5003946306)) (.node
  150 153 (.leaf 150 81649658 5010635294) (.node 151 153 (.leaf 151 81378845 5017279837) (.leaf
  152 81110710 5023880521)))) (.node 153 158 (.node 153 155 (.leaf 153 80845208 5030437921)
  (.leaf 154 80582296 5036952602)) (.node 155 158 (.leaf 155 80321932 5043425117) (.node 156 158
  (.leaf 156 80064076 5049856007) (.leaf 157 79808688 5056245805))))) (.node 158 169 (.node 158
  163 (.node 158 160 (.leaf 158 79555728 5062595033) (.leaf 159 79305158 5068904202)) (.node 160
  163 (.leaf 160 79056941 5075173815) (.node 161 163 (.leaf 161 78811040 5081404365) (.leaf 162
  78567420 5087596335)))) (.node 163 169 (.node 163 166 (.leaf 163 78326044 5093750201) (.node
  164 166 (.leaf 164 78086880 5099866428) (.leaf 165 77849894 5105945474))) (.node 166 169
  (.leaf 166 77615052 5111987788) (.node 167 169 (.leaf 167 77382323 5117993812) (.leaf 168
  77151674 5123963979))))))))

/-- Fixed-point order-10 Euler–Maclaurin approximation `zetaEMMain 5 N s` with `invSqN`. -/
def zetaEM5Core (sigNum sigDen tNum tDen N : ℕ) (useInvSqrt : Bool) : (ℤ × ℤ) × ℕ :=
  zetaEM5CoreAux zetaTree sigNum sigDen tNum tDen N useInvSqrt

/-- The precomputed balanced tree `zetaTree` passes all structural and numerical table checks. -/
@[simp] theorem checkZTree_zetaTree : checkZTree 1 169 zetaTree = true := by decide

/-- Unfolding lemma for `zetaEM5Core`. -/
theorem zetaEM5Core_def (sigNum sigDen tNum tDen N : ℕ) (useInvSqrt : Bool) :
    zetaEM5Core sigNum sigDen tNum tDen N useInvSqrt =
      zetaEM5CoreAux zetaTree sigNum sigDen tNum tDen N useInvSqrt := by
  simp only [zetaEM5Core]

/-- Soundness of `zetaEM5Core`: approximates `zetaEMMain 5 N s` within
`(N * 80000 + 1000000) / fpS` and returns the verified `invSqN` entry for `N`. -/
theorem zetaEM5Core_sound {sigNum sigDen tNum tDen N : ℕ} {useInvSqrt : Bool}
    (hσd : 0 < sigDen) (hσ_lo : sigDen ≤ 2 * sigNum) (hσ_hi : sigNum ≤ 2 * sigDen)
    (htd : 0 < tDen) (ht_lo : 12 * tDen ≤ tNum) (ht_hi : tNum ≤ 671 * tDen)
    (hN_lo : 8 ≤ N) (hN_hi : N ≤ 168) (htN : 2 * tNum ≤ 9 * N * tDen)
    (hsqrt : useInvSqrt = true → 2 * sigNum = sigDen) :
    let s : ℂ := ((sigNum : ℝ) / (sigDen : ℝ) : ℂ) + ((tNum : ℝ) / (tDen : ℝ) : ℂ) * I
    ‖fpCVal (zetaEM5Core sigNum sigDen tNum tDen N useInvSqrt).1 - zetaEMMain 5 N s‖ ≤
      ((N * 80000 + 1000000 : ℕ) : ℝ) / (fpS : ℝ) ∧
    checkTableEntry N (zetaEM5Core sigNum sigDen tNum tDen N useInvSqrt).2
      (lookupZTree N zetaTree).2 = true := by
  have htdR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htd
  have ht_hiR : (tNum : ℝ) / (tDen : ℝ) ≤ (671 : ℝ) := by
    rw [div_le_iff₀ htdR]
    exact_mod_cast ht_hi
  have hT : (671 : ℝ) * (6 * (fpS : ℝ)) ≤ (10 ^ 13 : ℝ) := by norm_num [fpS_def]
  obtain ⟨herr, htab⟩ := zetaEM5CoreAux_sound (t := zetaTree) (hi := 169) checkZTree_zetaTree
    hσd hσ_lo hσ_hi htd (by omega) ht_hiR hT hN_lo (by omega) htN hsqrt
  refine ⟨?_, ?_⟩
  · simp only [zetaEM5Core_def]
    refine herr.trans ?_
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    exact div_le_div_of_nonneg_right (by push_cast; linarith) fpS_pos_real.le
  · simpa only [zetaEM5Core_def] using htab

/-! ### Certified Stirling, Hardy `Z`, and Backlund Top-Line Checkers -/

/-- Verify that `θS / fpS` lies within `1 / 2` of `stirlingTheta (tNum / tDen)`. -/
def checkStirlingTheta (tNum tDen : ℕ) (θS : ℤ) : Bool :=
  strictInt ((2 * (θS + ((fpPi / 8 : ℕ) : ℤ)) * (tDen : ℤ)) / (tNum : ℤ)) fun l0 =>
  strictInt (((fpS : ℤ) * (tDen : ℤ)) / (2 * (tNum : ℤ))) fun delta =>
  decide (-(fpS : ℤ) ≤ l0 - delta) &&
  decide (l0 + delta ≤ 6 * (fpS : ℤ)) &&
  decide (expSplit (l0 - delta) * 17079500 * (tDen : ℤ) < (tNum : ℤ) * (fpS : ℤ) * 1000000) &&
  decide ((tNum : ℤ) * (fpS : ℤ) * 1000000 < expSplit (l0 + delta) * 17079400 * (tDen : ℤ))

/-- Certify the sign of `hardyZ (tNum / tDen)` (`> 0` if `pos = true`, `< 0` if `pos = false`). -/
def checkHardyZSign (tNum tDen N : ℕ) (θS : ℤ) (pos : Bool) : Bool :=
  decide (0 < tDen) &&
  decide (12 * tDen ≤ tNum) &&
  decide (tNum ≤ 671 * tDen) &&
  decide (8 ≤ N) &&
  decide (N ≤ 168) &&
  decide (tNum ≤ 4 * N * tDen) &&
  decide (-(10 ^ 13 : ℤ) ≤ θS) &&
  decide (θS ≤ (10 ^ 13 : ℤ)) &&
  checkStirlingTheta tNum tDen θS &&
  match zetaEM5Core 1 2 tNum tDen N true, cosSinS θS with
  | ((z1, z2), invSqN), (cTh, sTh) =>
    let proj : ℤ := fpMul cTh z1 - fpMul sTh z2
    let remS : ℕ :=
      (5 * (tNum + 10 * tDen) ^ 10 * (invSqN + 1)) /
        (66 * 3628800 * 9 * tDen ^ 10 * N ^ 9) + 1
    let totErrS : ℤ := ((remS + N * 80000 + 2000000 : ℕ) : ℤ)
    decide (z1.natAbs + z2.natAbs ≤ 200 * fpS) &&
    if pos then decide (totErrS < proj) else decide (totErrS < -proj)

/-- Certify a list of Hardy `Z`-function sign tuples `(tNum, tDen, N, θS, pos)`. -/
def checkHardyZList (pts : List (ℕ × ℕ × ℕ × ℤ × Bool)) : Bool :=
  pts.all fun (tNum, tDen, N, θS, pos) => checkHardyZSign tNum tDen N θS pos

/-- Certify `marginS / fpS < Re(riemannZeta (sigNum/sigDen + 671 i))`. -/
def checkTopLinePt (sigNum sigDen N marginS : ℕ) : Bool :=
  decide (0 < sigDen) &&
  decide (sigDen ≤ 2 * sigNum) &&
  decide (sigNum ≤ 2 * sigDen) &&
  decide (160 ≤ N) &&
  decide (N ≤ 168) &&
  match zetaEM5Core sigNum sigDen 671 1 N false with
  | ((z1, _), invSqN) =>
    let remS : ℕ :=
      (5 * 682 ^ 10 * (invSqN + 1)) / (66 * 3628800 * 9 * N ^ 9) + 1
    let totErrS : ℤ := ((remS + N * 80000 + 2000000 : ℕ) : ℤ)
    decide ((marginS : ℤ) + totErrS < z1)

/-- Certify `checkTopLinePt` on the `count` midpoints `(base + 2 * k + 1) / den`, `k < count`. -/
def checkTopLineRange (base den count N marginS : ℕ) : Bool :=
  match count with
  | 0 => true
  | k + 1 =>
    checkTopLinePt (base + 2 * k + 1) den N marginS &&
      checkTopLineRange base den k N marginS

/-- `checkHardyZList` succeeds vacuously on the empty list. -/
@[simp] theorem checkHardyZList_nil : checkHardyZList [] = true := by
  simp only [checkHardyZList, List.all_nil]

/-- `checkHardyZList` distributes over list concatenation. -/
@[simp] theorem checkHardyZList_append (l₁ l₂ : List (ℕ × ℕ × ℕ × ℤ × Bool)) :
    checkHardyZList (l₁ ++ l₂) = (checkHardyZList l₁ && checkHardyZList l₂) := by
  simp only [checkHardyZList, List.all_append]

/-- `checkTopLineRange` succeeds vacuously for zero points. -/
@[simp] theorem checkTopLineRange_zero (base den N marginS : ℕ) :
    checkTopLineRange base den 0 N marginS = true := by
  simp only [checkTopLineRange]

/-- Step equation for `checkTopLineRange`. -/
theorem checkTopLineRange_succ (base den k N marginS : ℕ) :
    checkTopLineRange base den (k + 1) N marginS =
      (checkTopLinePt (base + 2 * k + 1) den N marginS &&
        checkTopLineRange base den k N marginS) := by
  simp only [checkTopLineRange]

/-- Unfolding lemma for `checkStirlingTheta`. -/
theorem checkStirlingTheta_def (tNum tDen : ℕ) (θS : ℤ) :
    checkStirlingTheta tNum tDen θS =
      let l0 : ℤ := (2 * (θS + ((fpPi / 8 : ℕ) : ℤ)) * (tDen : ℤ)) / (tNum : ℤ)
      let delta : ℤ := ((fpS : ℤ) * (tDen : ℤ)) / (2 * (tNum : ℤ))
      decide (-(fpS : ℤ) ≤ l0 - delta) &&
      decide (l0 + delta ≤ 6 * (fpS : ℤ)) &&
      decide (expSplit (l0 - delta) * 17079500 * (tDen : ℤ) < (tNum : ℤ) * (fpS : ℤ) * 1000000) &&
      decide ((tNum : ℤ) * (fpS : ℤ) * 1000000 <
        expSplit (l0 + delta) * 17079400 * (tDen : ℤ)) := by
  simp only [checkStirlingTheta, strictInt_eq]

/-- Unfolding lemma for `checkHardyZSign`. -/
theorem checkHardyZSign_def (tNum tDen N : ℕ) (θS : ℤ) (pos : Bool) :
    checkHardyZSign tNum tDen N θS pos =
      (decide (0 < tDen) &&
      decide (12 * tDen ≤ tNum) &&
      decide (tNum ≤ 671 * tDen) &&
      decide (8 ≤ N) &&
      decide (N ≤ 168) &&
      decide (tNum ≤ 4 * N * tDen) &&
      decide (-(10 ^ 13 : ℤ) ≤ θS) &&
      decide (θS ≤ (10 ^ 13 : ℤ)) &&
      checkStirlingTheta tNum tDen θS &&
      match zetaEM5Core 1 2 tNum tDen N true, cosSinS θS with
      | ((z1, z2), invSqN), (cTh, sTh) =>
        let proj : ℤ := fpMul cTh z1 - fpMul sTh z2
        let remS : ℕ :=
          (5 * (tNum + 10 * tDen) ^ 10 * (invSqN + 1)) /
            (66 * 3628800 * 9 * tDen ^ 10 * N ^ 9) + 1
        let totErrS : ℤ := ((remS + N * 80000 + 2000000 : ℕ) : ℤ)
        decide (z1.natAbs + z2.natAbs ≤ 200 * fpS) &&
        if pos then decide (totErrS < proj) else decide (totErrS < -proj)) := by
  simp only [checkHardyZSign]

/-- Cons equation for `checkHardyZList`. -/
theorem checkHardyZList_cons (p : ℕ × ℕ × ℕ × ℤ × Bool)
    (rest : List (ℕ × ℕ × ℕ × ℤ × Bool)) :
    checkHardyZList (p :: rest) =
      (checkHardyZSign p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 &&
        checkHardyZList rest) := by
  simp only [checkHardyZList, List.all_cons]

/-- Unfolding lemma for `checkTopLinePt`. -/
theorem checkTopLinePt_def (sigNum sigDen N marginS : ℕ) :
    checkTopLinePt sigNum sigDen N marginS =
      (decide (0 < sigDen) &&
      decide (sigDen ≤ 2 * sigNum) &&
      decide (sigNum ≤ 2 * sigDen) &&
      decide (160 ≤ N) &&
      decide (N ≤ 168) &&
      match zetaEM5Core sigNum sigDen 671 1 N false with
      | ((z1, _), invSqN) =>
        let remS : ℕ :=
          (5 * 682 ^ 10 * (invSqN + 1)) / (66 * 3628800 * 9 * N ^ 9) + 1
        let totErrS : ℤ := ((remS + N * 80000 + 2000000 : ℕ) : ℤ)
        decide ((marginS : ℤ) + totErrS < z1)) := by
  simp only [checkTopLinePt]

private lemma checkStirlingTheta_sound {tNum tDen : ℕ} {θS : ℤ}
    (htd : 0 < tDen) (ht_lo : 12 * tDen ≤ tNum) (ht_hi : tNum ≤ 671 * tDen)
    (hchk : checkStirlingTheta tNum tDen θS = true) :
    |fpVal θS - stirlingTheta ((tNum : ℝ) / (tDen : ℝ))| <
      Real.pi / 2 - 5 / ((tNum : ℝ) / (tDen : ℝ)) := by
  simp only [checkStirlingTheta, strictInt_eq, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hlo_ge, hhi_le⟩, h1⟩, h2⟩ := hchk
  set t : ℝ := (tNum : ℝ) / (tDen : ℝ)
  set l0 : ℤ := (2 * (θS + ((fpPi / 8 : ℕ) : ℤ)) * (tDen : ℤ)) / (tNum : ℤ)
  set delta : ℤ := ((fpS : ℤ) * (tDen : ℤ)) / (2 * (tNum : ℤ))
  have htdR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htd
  have htN_pos : 0 < tNum := by omega
  have htNR : (0 : ℝ) < (tNum : ℝ) := by exact_mod_cast htN_pos
  have ht_ge : (12 : ℝ) ≤ t := by rw [le_div_iff₀ htdR]; exact_mod_cast ht_lo
  have ht_le : t ≤ 671 := by rw [div_le_iff₀ htdR]; exact_mod_cast ht_hi
  have hdelta_nn : 0 ≤ delta := Int.ediv_nonneg (by positivity) (by positivity)
  have h2pie_lo : (1707946 / 100000 : ℝ) < 2 * Real.pi * Real.exp 1 := by
    have hp := Real.pi_gt_d20; have he := Real.exp_one_gt_d9; nlinarith
  have h2pie_hi : 2 * Real.pi * Real.exp 1 < (1707948 / 100000 : ℝ) := by
    have hp := Real.pi_lt_d20; have he := Real.exp_one_lt_d9
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  have hS : (fpS : ℝ) = 1000000000 := by norm_num [fpS_def]
  have hlo_err := abs_fpVal_expSplit_sub_le hlo_ge (by omega : l0 - delta ≤ 6 * (fpS : ℤ))
  have hhi_err := abs_fpVal_expSplit_sub_le (by omega : -(fpS : ℤ) ≤ l0 + delta) hhi_le
  have hlog_gt : fpVal (l0 - delta) < Real.log (t / (2 * Real.pi * Real.exp 1)) := by
    rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ (by positivity)]
    have h1R : (expSplit (l0 - delta) : ℝ) * 17079500 * (tDen : ℝ) <
        (tNum : ℝ) * (fpS : ℝ) * 1000000 := by exact_mod_cast h1
    have hfp_lt : fpVal (expSplit (l0 - delta)) * (170795 / 10000 : ℝ) < t := by
      simp only [fpVal_def, t]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) htdR]
      linarith
    have hlb : (1 - 100 / (fpS : ℝ)) * Real.exp (fpVal (l0 - delta)) ≤
        fpVal (expSplit (l0 - delta)) := by linarith [(abs_le.mp hlo_err).1]
    have hcoef : 2 * Real.pi * Real.exp 1 < (1 - 100 / (fpS : ℝ)) * (170795 / 10000 : ℝ) := by
      rw [hS]; linarith
    have hexp_pos : 0 < Real.exp (fpVal (l0 - delta)) := Real.exp_pos _
    nlinarith
  have hlog_lt : Real.log (t / (2 * Real.pi * Real.exp 1)) < fpVal (l0 + delta) := by
    rw [Real.log_lt_iff_lt_exp (by positivity), div_lt_iff₀ (by positivity)]
    have h2R : (tNum : ℝ) * (fpS : ℝ) * 1000000 <
        (expSplit (l0 + delta) : ℝ) * 17079400 * (tDen : ℝ) := by exact_mod_cast h2
    have hfp_gt : t < fpVal (expSplit (l0 + delta)) * (170794 / 10000 : ℝ) := by
      simp only [fpVal_def, t]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ htdR (by positivity)]
      linarith
    have hub : fpVal (expSplit (l0 + delta)) ≤
        (1 + 100 / (fpS : ℝ)) * Real.exp (fpVal (l0 + delta)) := by linarith [(abs_le.mp hhi_err).2]
    have hcoef : (1 + 100 / (fpS : ℝ)) * (170794 / 10000 : ℝ) < 2 * Real.pi * Real.exp 1 := by
      rw [hS]; linarith
    have hexp_pos : 0 < Real.exp (fpVal (l0 + delta)) := Real.exp_pos _
    nlinarith
  have hl0_log : |fpVal l0 - Real.log (t / (2 * Real.pi * Real.exp 1))| < fpVal delta := by
    rw [fpVal_sub] at hlog_gt; rw [fpVal_add] at hlog_lt
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hdelta_le : fpVal delta ≤ 1 / (2 * t) := by
    have hmul : delta * (2 * (tNum : ℤ)) ≤ (fpS : ℤ) * (tDen : ℤ) :=
      Int.ediv_mul_le _ (by positivity)
    have hmulR : (delta : ℝ) * (2 * (tNum : ℝ)) ≤ (fpS : ℝ) * (tDen : ℝ) := by exact_mod_cast hmul
    simp only [fpVal_def, t]
    rw [div_le_div_iff₀ fpS_pos_real (by positivity)]
    have : 2 * ((tNum : ℝ) / (tDen : ℝ)) = 2 * (tNum : ℝ) / (tDen : ℝ) := by ring
    rw [this, mul_div_assoc', div_le_iff₀ htdR]
    linarith
  have hl0_div : |fpVal l0 - 2 * (fpVal θS + fpVal ((fpPi / 8 : ℕ) : ℤ)) / t| ≤ 1 / (fpS : ℝ) := by
    have hd := abs_intDiv_sub_le (2 * (θS + ((fpPi / 8 : ℕ) : ℤ)) * (tDen : ℤ))
      (d := (tNum : ℤ)) (by exact_mod_cast htN_pos)
    have hdiv := div_le_div_of_nonneg_right hd fpS_pos_real.le
    have heq : ((l0 : ℝ) - ((2 * (θS + ((fpPi / 8 : ℕ) : ℤ)) * (tDen : ℤ) : ℤ) : ℝ) /
          ((tNum : ℤ) : ℝ)) / (fpS : ℝ) =
        fpVal l0 - 2 * (fpVal θS + fpVal ((fpPi / 8 : ℕ) : ℤ)) / t := by
      simp only [fpVal_def, t, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_natCast]
      field_simp [fpS_pos_real.ne', htNR.ne', htdR.ne']
    calc |fpVal l0 - 2 * (fpVal θS + fpVal ((fpPi / 8 : ℕ) : ℤ)) / t|
        = |(l0 : ℝ) - ((2 * (θS + ((fpPi / 8 : ℕ) : ℤ)) * (tDen : ℤ) : ℤ) : ℝ) /
            ((tNum : ℤ) : ℝ)| / (fpS : ℝ) := by
          rw [← abs_of_pos fpS_pos_real, ← abs_div, heq]
      _ ≤ 1 / (fpS : ℝ) := hdiv
  have hpi8 := pi_fp_bounds.2.2.2
  have hdiff_lt : |fpVal θS - stirlingTheta t| < 1 / 2 := by
    have hsplit : fpVal θS - stirlingTheta t =
        (t / 2) * (2 * (fpVal θS + fpVal ((fpPi / 8 : ℕ) : ℤ)) / t - fpVal l0) +
          (t / 2) * (fpVal l0 - Real.log (t / (2 * Real.pi * Real.exp 1))) +
          (Real.pi / 8 - fpVal ((fpPi / 8 : ℕ) : ℤ)) := by
      rw [stirlingTheta_eq]; field_simp [show t ≠ 0 by linarith]; ring
    rw [hsplit]
    have t1 := abs_add_le
      ((t / 2) * (2 * (fpVal θS + fpVal ((fpPi / 8 : ℕ) : ℤ)) / t - fpVal l0) +
        (t / 2) * (fpVal l0 - Real.log (t / (2 * Real.pi * Real.exp 1))))
      (Real.pi / 8 - fpVal ((fpPi / 8 : ℕ) : ℤ))
    have t2 := abs_add_le
      ((t / 2) * (2 * (fpVal θS + fpVal ((fpPi / 8 : ℕ) : ℤ)) / t - fpVal l0))
      ((t / 2) * (fpVal l0 - Real.log (t / (2 * Real.pi * Real.exp 1))))
    rw [abs_sub_comm (Real.pi / 8)] at t1
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < t / 2),
      abs_sub_comm (2 * _ / t)] at t2
    have hm1 : (t / 2) * |fpVal l0 - 2 * (fpVal θS + fpVal ((fpPi / 8 : ℕ) : ℤ)) / t| ≤
        (671 / 2) * (1 / (fpS : ℝ)) :=
      mul_le_mul (by linarith) hl0_div (abs_nonneg _) (by norm_num)
    have hm2 : (t / 2) * |fpVal l0 - Real.log (t / (2 * Real.pi * Real.exp 1))| < 1 / 4 := by
      have h1 : (t / 2) * |fpVal l0 - Real.log (t / (2 * Real.pi * Real.exp 1))| <
          (t / 2) * fpVal delta := mul_lt_mul_of_pos_left hl0_log (by linarith)
      have h2 : (t / 2) * fpVal delta ≤ (t / 2) * (1 / (2 * t)) :=
        mul_le_mul_of_nonneg_left hdelta_le (by linarith)
      have h3 : (t / 2) * (1 / (2 * t)) = 1 / 4 := by
        field_simp [show t ≠ 0 by linarith]; ring
      linarith
    rw [hS] at hm1 hpi8
    linarith
  have hpi_rhs : (1 / 2 : ℝ) ≤ Real.pi / 2 - 5 / t := by
    have hpi := Real.pi_gt_d20
    have h5t : 5 / t ≤ 5 / 12 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht_ge
    linarith
  linarith

private lemma emRem_bound {s : ℂ} {N invSqN lgN : ℕ} {B : ℝ}
    (hN : 1 ≤ N) (htab : checkTableEntry N invSqN lgN = true)
    (hre : (1 / 2 : ℝ) ≤ s.re) (hs1 : s ≠ 1)
    (hnorm : ∀ j : ℕ, j < 10 → ‖s + (j : ℂ)‖ ≤ B) :
    ‖riemannZeta s - zetaEMMain 5 N s‖ ≤
      5 * B ^ 10 * ((invSqN + 1 : ℕ) : ℝ) /
        ((66 * 3628800 * 9 : ℝ) * (N : ℝ) ^ 9 * (fpS : ℝ)) := by
  have hbase := norm_riemannZeta_sub_zetaEMMain_le (r := 5) (by omega) hN (by linarith) hs1
  have hpoch : ‖ascPochhammer s 10‖ ≤ B ^ 10 := by
    rw [norm_ascPochhammer]
    calc ∏ j ∈ Finset.range 10, ‖s + (j : ℂ)‖
        ≤ ∏ _j ∈ Finset.range 10, B := by
          gcongr with j hj
          exact hnorm j (Finset.mem_range.mp hj)
      _ = B ^ 10 := by simp
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hinv := (checkTableEntry_sound hN htab).2.1
  have hpow_ge : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ 9 ≤ (N : ℝ) ^ (s.re + (2 * 5 : ℝ) - 1) := by
    have h1 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ 9 = (N : ℝ) ^ ((1 / 2 : ℝ) + (9 : ℝ)) := by
      rw [Real.rpow_add hN_pos, show (N : ℝ) ^ (9 : ℝ) = (N : ℝ) ^ (9 : ℕ) by
        exact Real.rpow_natCast (N : ℝ) 9]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have hden_ge : 9 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ 9) ≤
      (s.re + (2 * 5 : ℝ) - 1) * (N : ℝ) ^ (s.re + (2 * 5 : ℝ) - 1) :=
    mul_le_mul (by linarith) hpow_ge (by positivity) (by linarith)
  have hb10 : |(bernoulli (2 * 5) : ℝ)| = 5 / 66 := by
    rw [show 2 * 5 = 10 by rfl, bernoulli_ten_eq]; norm_num
  have hf10 : ((2 * 5).factorial : ℝ) = 3628800 := by norm_num [Nat.factorial]
  have hinv_rpow : ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ ((invSqN + 1 : ℕ) : ℝ) / (fpS : ℝ) := by
    rw [← Real.rpow_neg hN_pos.le]
    exact hinv.le
  calc ‖riemannZeta s - zetaEMMain 5 N s‖
      ≤ |(bernoulli (2 * 5) : ℝ)| / ((2 * 5).factorial : ℝ) * ‖ascPochhammer s (2 * 5)‖ /
          ((s.re + (2 * 5 : ℝ) - 1) * (N : ℝ) ^ (s.re + (2 * 5 : ℝ) - 1)) := by
        simpa only [Nat.cast_ofNat] using hbase
    _ ≤ (5 / 66 : ℝ) / 3628800 * B ^ 10 / (9 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ 9)) := by
        rw [hb10, hf10]
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hpoch (by positivity)) (by positivity) hden_ge
    _ = 5 * B ^ 10 * ((N : ℝ) ^ (1 / 2 : ℝ))⁻¹ / ((66 * 3628800 * 9 : ℝ) * (N : ℝ) ^ 9) := by
        field_simp [hN_pos.ne']
    _ ≤ 5 * B ^ 10 * (((invSqN + 1 : ℕ) : ℝ) / (fpS : ℝ)) /
          ((66 * 3628800 * 9 : ℝ) * (N : ℝ) ^ 9) := by
        gcongr
    _ = 5 * B ^ 10 * ((invSqN + 1 : ℕ) : ℝ) /
          ((66 * 3628800 * 9 : ℝ) * (N : ℝ) ^ 9 * (fpS : ℝ)) := by ring

/-- Soundness of `checkHardyZSign`: certifies `0 < hardyZ (tNum / tDen)` if `pos = true` and
`hardyZ (tNum / tDen) < 0` if `pos = false`. -/
theorem checkHardyZSign_sound {tNum tDen N : ℕ} {θS : ℤ} {pos : Bool}
    (hchk : checkHardyZSign tNum tDen N θS pos = true) :
    if pos then 0 < hardyZ ((tNum : ℝ) / (tDen : ℝ))
    else hardyZ ((tNum : ℝ) / (tDen : ℝ)) < 0 := by
  simp only [checkHardyZSign] at hchk
  rcases hcore : zetaEM5Core 1 2 tNum tDen N true with ⟨⟨z1, z2⟩, invSqN⟩
  rcases hcs : cosSinS θS with ⟨cTh, sTh⟩
  rw [hcore, hcs] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨htd, ht_lo⟩, ht_hi⟩, hN_lo⟩, hN_hi⟩, htN4⟩,
      hθ_lo⟩, hθ_hi⟩, hst⟩, ⟨hz_bd, hsign⟩⟩ := hchk
  set t : ℝ := (tNum : ℝ) / (tDen : ℝ)
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have htdR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htd
  have ht_ge : (12 : ℝ) ≤ t := by rw [le_div_iff₀ htdR]; exact_mod_cast ht_lo
  have hcore_snd := zetaEM5Core_sound (sigNum := 1) (sigDen := 2) (tNum := tNum) (tDen := tDen)
    (N := N) (useInvSqrt := true) (by omega) (by omega) (by omega) htd ht_lo ht_hi hN_lo hN_hi
    (by nlinarith [htN4]) (fun _ => rfl)
  rw [hcore] at hcore_snd
  have hs_eq : (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) : ℂ) + ((tNum : ℝ) / (tDen : ℝ) : ℂ) * I = s := by
    simp [s, t]
  rw [hs_eq] at hcore_snd
  obtain ⟨hcore_err, htabN⟩ := hcore_snd
  have hrem_le : ‖riemannZeta s - zetaEMMain 5 N s‖ ≤
      (((5 * (tNum + 10 * tDen) ^ 10 * (invSqN + 1)) /
          (66 * 3628800 * 9 * tDen ^ 10 * N ^ 9) + 1 : ℕ) : ℝ) / (fpS : ℝ) := by
    have hnorm : ∀ j : ℕ, j < 10 → ‖s + (j : ℂ)‖ ≤ ((tNum + 10 * tDen : ℕ) : ℝ) / (tDen : ℝ) := by
      intro j hj
      have hjR : (j : ℝ) ≤ 9 := by exact_mod_cast (show j ≤ 9 by omega)
      have hre : (s + (j : ℂ)).re = 1 / 2 + (j : ℝ) := by simp [s]
      have him : (s + (j : ℂ)).im = t := by simp [s]
      calc ‖s + (j : ℂ)‖ ≤ |(s + (j : ℂ)).re| + |(s + (j : ℂ)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = 1 / 2 + (j : ℝ) + t := by
            rw [hre, him, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith only [ht_ge])]
        _ ≤ 10 + t := by linarith only [hjR]
        _ = ((tNum + 10 * tDen : ℕ) : ℝ) / (tDen : ℝ) := by
            simp only [t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; field_simp [htdR.ne']; ring
    have h1 := emRem_bound (by omega) htabN (by simp [s]) (by
      intro h; have := congrArg Complex.im h; simp [s] at this; linarith only [this, ht_ge]) hnorm
    set aN : ℕ := 5 * (tNum + 10 * tDen) ^ 10 * (invSqN + 1)
    set dN : ℕ := 66 * 3628800 * 9 * tDen ^ 10 * N ^ 9
    have hdN_pos : 0 < dN := by positivity
    have hdiv_lt : (aN : ℝ) / (dN : ℝ) ≤ ((aN / dN + 1 : ℕ) : ℝ) := by
      have hlt := Nat.lt_div_mul_add (a := aN) hdN_pos
      have hltR : (aN : ℝ) < ((aN / dN : ℕ) : ℝ) * (dN : ℝ) + (dN : ℝ) := by exact_mod_cast hlt
      rw [div_le_iff₀ (by exact_mod_cast hdN_pos : (0 : ℝ) < (dN : ℝ))]
      push_cast; linarith only [hltR]
    refine h1.trans ?_
    have heq : 5 * (((tNum + 10 * tDen : ℕ) : ℝ) / (tDen : ℝ)) ^ 10 * ((invSqN + 1 : ℕ) : ℝ) /
        ((66 * 3628800 * 9 : ℝ) * (N : ℝ) ^ 9 * (fpS : ℝ)) =
        ((aN : ℝ) / (dN : ℝ)) / (fpS : ℝ) := by
      simp only [aN, dN, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow]
      field_simp [htdR.ne', (show (N : ℝ) ≠ 0 by positivity), fpS_pos_real.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right hdiv_lt fpS_pos_real.le
  set remS : ℕ := (5 * (tNum + 10 * tDen) ^ 10 * (invSqN + 1)) /
      (66 * 3628800 * 9 * tDen ^ 10 * N ^ 9) + 1
  have hz_err : ‖riemannZeta s - fpCVal (z1, z2)‖ ≤
      ((remS + N * 80000 + 1000000 : ℕ) : ℝ) / (fpS : ℝ) := by
    have htri := norm_add_le (riemannZeta s - zetaEMMain 5 N s)
      (zetaEMMain 5 N s - fpCVal (z1, z2))
    rw [sub_add_sub_cancel, norm_sub_rev (zetaEMMain 5 N s)] at htri
    push_cast
    rw [show ((remS : ℝ) + (N : ℝ) * 80000 + 1000000) / (fpS : ℝ) =
        (remS : ℝ) / (fpS : ℝ) + (((N * 80000 + 1000000 : ℕ) : ℝ) / (fpS : ℝ)) by
      push_cast; ring]
    exact htri.trans (add_le_add hrem_le hcore_err)
  have hcs_err := cosSinS_sound hθ_lo hθ_hi
  rw [hcs] at hcs_err
  have hproj_err : |(Complex.exp (I * (fpVal θS : ℂ)) * fpCVal (z1, z2)).re -
      fpVal (fpMul cTh z1 - fpMul sTh z2)| ≤ 1000000 / (fpS : ℝ) := by
    have hz_norm : ‖fpCVal (z1, z2)‖ ≤ 200 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (fpCVal (z1, z2))
      have hre : (fpCVal (z1, z2)).re = fpVal z1 := by simp [fpCVal_def]
      have him : (fpCVal (z1, z2)).im = fpVal z2 := by simp [fpCVal_def]
      rw [hre, him] at h1
      have ha1 : |fpVal z1| = (z1.natAbs : ℝ) / (fpS : ℝ) := by
        simp [fpVal_def, abs_div, abs_of_pos fpS_pos_real]
      have ha2 : |fpVal z2| = (z2.natAbs : ℝ) / (fpS : ℝ) := by
        simp [fpVal_def, abs_div, abs_of_pos fpS_pos_real]
      have hbdR : (z1.natAbs : ℝ) + (z2.natAbs : ℝ) ≤ 200 * (fpS : ℝ) := by exact_mod_cast hz_bd
      rw [ha1, ha2, ← add_div] at h1
      exact h1.trans ((div_le_iff₀ fpS_pos_real).mpr hbdR)
    have hre1 : |(Complex.exp (I * (fpVal θS : ℂ)) * fpCVal (z1, z2)).re -
        (fpCVal (cTh, sTh) * fpCVal (z1, z2)).re| ≤ 500000 / (fpS : ℝ) := by
      rw [← sub_re, ← sub_mul, mul_comm I]
      calc |((Complex.exp ((fpVal θS : ℂ) * I) - fpCVal (cTh, sTh)) * fpCVal (z1, z2)).re|
          ≤ ‖(Complex.exp ((fpVal θS : ℂ) * I) - fpCVal (cTh, sTh)) * fpCVal (z1, z2)‖ :=
            Complex.abs_re_le_norm _
        _ = ‖fpCVal (cTh, sTh) - Complex.exp ((fpVal θS : ℂ) * I)‖ * ‖fpCVal (z1, z2)‖ := by
            rw [norm_mul, norm_sub_rev]
        _ ≤ (2500 / (fpS : ℝ)) * 200 := mul_le_mul hcs_err hz_norm (norm_nonneg _) (by positivity)
        _ = 500000 / (fpS : ℝ) := by ring
    have hre2 : |(fpCVal (cTh, sTh) * fpCVal (z1, z2)).re -
        fpVal (fpMul cTh z1 - fpMul sTh z2)| ≤ 2 / (fpS : ℝ) := by
      have hmre : (fpCVal (cTh, sTh) * fpCVal (z1, z2)).re =
          fpVal cTh * fpVal z1 - fpVal sTh * fpVal z2 := by simp [fpCVal_def]
      rw [hmre, fpVal_sub]
      have hsplit : (fpVal cTh * fpVal z1 - fpVal sTh * fpVal z2) -
          (fpVal (fpMul cTh z1) - fpVal (fpMul sTh z2)) =
          (fpVal cTh * fpVal z1 - fpVal (fpMul cTh z1)) +
          (fpVal (fpMul sTh z2) - fpVal sTh * fpVal z2) := by ring
      rw [hsplit]
      have ht := abs_add_le (fpVal cTh * fpVal z1 - fpVal (fpMul cTh z1))
        (fpVal (fpMul sTh z2) - fpVal sTh * fpVal z2)
      rw [abs_sub_comm (fpVal cTh * fpVal z1)] at ht
      have hm1 := abs_fpVal_fpMul_sub_le cTh z1
      have hm2 := abs_fpVal_fpMul_sub_le sTh z2
      have h2S : 1 / (fpS : ℝ) + 1 / (fpS : ℝ) = 2 / (fpS : ℝ) := by ring
      exact ht.trans (h2S ▸ add_le_add hm1 hm2)
    have htri := abs_sub_le (Complex.exp (I * (fpVal θS : ℂ)) * fpCVal (z1, z2)).re
      (fpCVal (cTh, sTh) * fpCVal (z1, z2)).re (fpVal (fpMul cTh z1 - fpMul sTh z2))
    have hnum : 500000 / (fpS : ℝ) + 2 / (fpS : ℝ) ≤ 1000000 / (fpS : ℝ) := by
      rw [show 500000 / (fpS : ℝ) + 2 / (fpS : ℝ) = 500002 / (fpS : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) fpS_pos_real.le
    exact htri.trans ((add_le_add hre1 hre2).trans hnum)
  have hθ_ok := checkStirlingTheta_sound htd ht_lo ht_hi hst
  have htot_eq : fpVal ((remS + N * 80000 + 2000000 : ℕ) : ℤ) =
      ((remS + N * 80000 + 1000000 : ℕ) : ℝ) / (fpS : ℝ) + 1000000 / (fpS : ℝ) := by
    simp only [fpVal_def]; push_cast; ring
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsign ⊢
    have hlt : fpVal ((remS + N * 80000 + 2000000 : ℕ) : ℤ) <
        -fpVal (fpMul cTh z1 - fpMul sTh z2) := by
      rw [← fpVal_neg]; exact div_lt_div_of_pos_right (by exact_mod_cast hsign) fpS_pos_real
    refine hardyZ_neg_of_approx (z := fpCVal (z1, z2)) (by linarith only [ht_ge]) hθ_ok ?_
    have hproj : -fpVal (fpMul cTh z1 - fpMul sTh z2) ≤
        -(Complex.exp (I * (fpVal θS : ℂ)) * fpCVal (z1, z2)).re + 1000000 / (fpS : ℝ) := by
      rw [le_neg_add_iff_add_le, ← sub_eq_add_neg]
      exact (abs_le.mp hproj_err).2
    exact hz_err.trans_lt (lt_of_add_lt_add_right ((htot_eq ▸ hlt).trans_le hproj))
  · simp only [↓reduceIte, decide_eq_true_eq] at hsign ⊢
    have hlt : fpVal ((remS + N * 80000 + 2000000 : ℕ) : ℤ) <
        fpVal (fpMul cTh z1 - fpMul sTh z2) :=
      div_lt_div_of_pos_right (by exact_mod_cast hsign) fpS_pos_real
    refine hardyZ_pos_of_approx (z := fpCVal (z1, z2)) (by linarith only [ht_ge]) hθ_ok ?_
    have hproj : fpVal (fpMul cTh z1 - fpMul sTh z2) ≤
        (Complex.exp (I * (fpVal θS : ℂ)) * fpCVal (z1, z2)).re + 1000000 / (fpS : ℝ) := by
      have hp := neg_le.mp (abs_le.mp hproj_err).1
      rw [neg_sub] at hp
      exact sub_le_iff_le_add'.mp hp
    exact hz_err.trans_lt (lt_of_add_lt_add_right ((htot_eq ▸ hlt).trans_le hproj))

/-- Soundness of `checkHardyZList`: every entry in a certified list has the stated `hardyZ` sign. -/
theorem checkHardyZList_sound {pts : List (ℕ × ℕ × ℕ × ℤ × Bool)}
    (hchk : checkHardyZList pts = true) :
    ∀ p ∈ pts,
      if p.2.2.2.2 then 0 < hardyZ ((p.1 : ℝ) / (p.2.1 : ℝ))
      else hardyZ ((p.1 : ℝ) / (p.2.1 : ℝ)) < 0 := by
  intro ⟨tNum, tDen, N, θS, pos⟩ hp
  exact checkHardyZSign_sound (List.all_eq_true.mp hchk _ hp)

/-- Soundness of `checkTopLinePt`: certifies `(marginS : ℝ) / fpS < Re(riemannZeta (σ + 671 i))`. -/
theorem checkTopLinePt_sound {sigNum sigDen N marginS : ℕ}
    (hchk : checkTopLinePt sigNum sigDen N marginS = true) :
    (marginS : ℝ) / (fpS : ℝ) <
      (riemannZeta (((sigNum : ℝ) / (sigDen : ℝ) : ℂ) + (671 : ℂ) * I)).re := by
  simp only [checkTopLinePt] at hchk
  rcases hcore : zetaEM5Core sigNum sigDen 671 1 N false with ⟨⟨z1, z2⟩, invSqN⟩
  rw [hcore] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hσd, hσ_lo⟩, hσ_hi⟩, hN_lo⟩, hN_hi⟩, hmarg⟩ := hchk
  set s : ℂ := ((sigNum : ℝ) / (sigDen : ℝ) : ℂ) + (671 : ℂ) * I
  have hσdR : (0 : ℝ) < (sigDen : ℝ) := by exact_mod_cast hσd
  have hσ_ge : (1 / 2 : ℝ) ≤ (sigNum : ℝ) / (sigDen : ℝ) := by
    rw [le_div_iff₀ hσdR]; have : (sigDen : ℝ) ≤ 2 * (sigNum : ℝ) := by exact_mod_cast hσ_lo
    linarith
  have hσ_le : (sigNum : ℝ) / (sigDen : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hσdR]; exact_mod_cast hσ_hi
  have hcore_snd := zetaEM5Core_sound (sigNum := sigNum) (sigDen := sigDen) (tNum := 671)
    (tDen := 1) (N := N) (useInvSqrt := false) hσd hσ_lo hσ_hi (by omega) (by omega) (by omega)
    (by omega) hN_hi (by omega) (by simp)
  rw [hcore] at hcore_snd
  have hs_eq : ((sigNum : ℝ) / (sigDen : ℝ) : ℂ) + (((671 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) : ℂ) * I =
      s := by simp [s]
  rw [hs_eq] at hcore_snd
  obtain ⟨hcore_err, htabN⟩ := hcore_snd
  have hs_re : s.re = (sigNum : ℝ) / (sigDen : ℝ) := by simp [s]
  have hs_im : s.im = 671 := by simp [s]
  have hrem_le : ‖riemannZeta s - zetaEMMain 5 N s‖ ≤
      (((5 * 682 ^ 10 * (invSqN + 1)) / (66 * 3628800 * 9 * N ^ 9) + 1 : ℕ) : ℝ) / (fpS : ℝ) := by
    have hnorm : ∀ j : ℕ, j < 10 → ‖s + (j : ℂ)‖ ≤ 682 := by
      intro j hj
      have hjR : (j : ℝ) ≤ 9 := by exact_mod_cast (show j ≤ 9 by omega)
      calc ‖s + (j : ℂ)‖ ≤ |(s + (j : ℂ)).re| + |(s + (j : ℂ)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ = (sigNum : ℝ) / (sigDen : ℝ) + (j : ℝ) + 671 := by
            rw [add_re, add_im, hs_re, hs_im, Complex.natCast_re, Complex.natCast_im, add_zero,
              abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num)]
        _ ≤ 682 := by linarith
    have h1 := emRem_bound (by omega) htabN (by linarith) (by
      intro h; have := congrArg Complex.im h; rw [hs_im, one_im] at this; norm_num at this)
      hnorm
    set aN : ℕ := 5 * 682 ^ 10 * (invSqN + 1)
    set dN : ℕ := 66 * 3628800 * 9 * N ^ 9
    have hdN_pos : 0 < dN := by positivity
    have hdiv_lt : (aN : ℝ) / (dN : ℝ) ≤ ((aN / dN + 1 : ℕ) : ℝ) := by
      have hlt := Nat.lt_div_mul_add (a := aN) hdN_pos
      have hltR : (aN : ℝ) < ((aN / dN : ℕ) : ℝ) * (dN : ℝ) + (dN : ℝ) := by exact_mod_cast hlt
      rw [div_le_iff₀ (by exact_mod_cast hdN_pos : (0 : ℝ) < (dN : ℝ))]
      push_cast; linarith
    refine h1.trans ?_
    have heq : 5 * (682 : ℝ) ^ 10 * ((invSqN + 1 : ℕ) : ℝ) /
        ((66 * 3628800 * 9 : ℝ) * (N : ℝ) ^ 9 * (fpS : ℝ)) =
        ((aN : ℝ) / (dN : ℝ)) / (fpS : ℝ) := by
      simp only [aN, dN, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [(show (N : ℝ) ≠ 0 by positivity), fpS_pos_real.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right hdiv_lt fpS_pos_real.le
  set remS : ℕ := (5 * 682 ^ 10 * (invSqN + 1)) / (66 * 3628800 * 9 * N ^ 9) + 1
  have hre_diff : |(riemannZeta s).re - fpVal z1| ≤
      ((remS + N * 80000 + 1000000 : ℕ) : ℝ) / (fpS : ℝ) := by
    have h1 : |(riemannZeta s).re - fpVal z1| ≤ ‖riemannZeta s - fpCVal (z1, z2)‖ := by
      have : (riemannZeta s - fpCVal (z1, z2)).re = (riemannZeta s).re - fpVal z1 := by
        simp [fpCVal_def]
      rw [← this]; exact Complex.abs_re_le_norm _
    have htri := norm_add_le (riemannZeta s - zetaEMMain 5 N s)
      (zetaEMMain 5 N s - fpCVal (z1, z2))
    rw [sub_add_sub_cancel, norm_sub_rev (zetaEMMain 5 N s)] at htri
    push_cast
    rw [show ((remS : ℝ) + (N : ℝ) * 80000 + 1000000) / (fpS : ℝ) =
        (remS : ℝ) / (fpS : ℝ) + (((N * 80000 + 1000000 : ℕ) : ℝ) / (fpS : ℝ)) by
      push_cast; ring]
    linarith
  have hmargR : (marginS : ℝ) / (fpS : ℝ) +
      ((remS + N * 80000 + 2000000 : ℕ) : ℝ) / (fpS : ℝ) < fpVal z1 := by
    have h1 : ((marginS : ℝ) + ((remS + N * 80000 + 2000000 : ℕ) : ℝ)) < (z1 : ℝ) := by
      exact_mod_cast hmarg
    simp only [fpVal_def]; rw [← add_div]
    exact div_lt_div_of_pos_right h1 fpS_pos_real
  have hinc : ((remS + N * 80000 + 1000000 : ℕ) : ℝ) / (fpS : ℝ) ≤
      ((remS + N * 80000 + 2000000 : ℕ) : ℝ) / (fpS : ℝ) :=
    div_le_div_of_nonneg_right (by push_cast; linarith) fpS_pos_real.le
  linarith [(abs_le.mp hre_diff).1]

/-- Soundness of `checkTopLineRange`: certifies every midpoint `(base + 2 * k + 1) / den`,
`k < count`, on `Im s = 671`. -/
theorem checkTopLineRange_sound {base den count N marginS : ℕ}
    (hchk : checkTopLineRange base den count N marginS = true) :
    ∀ k < count,
      (marginS : ℝ) / (fpS : ℝ) <
        (riemannZeta ((((base + 2 * k + 1 : ℕ) : ℝ) / (den : ℝ) : ℂ) + (671 : ℂ) * I)).re := by
  induction count with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [checkTopLineRange, Bool.and_eq_true] at hchk
    intro k hk
    by_cases hkm : k = m
    · subst hkm; exact checkTopLinePt_sound hchk.1
    · exact ih hchk.2 k (by omega)

end

end PaperLib.NumberTheory.ExplicitPrimeAbundancy
