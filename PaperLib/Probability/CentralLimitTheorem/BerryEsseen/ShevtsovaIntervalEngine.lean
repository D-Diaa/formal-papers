module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.ShevtsovaIntervalQuadrature

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.PrawitzGaussianSmoothing
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.SharpCharFun

/-!
# Certified Branch-and-Bound Interval Engine for Shevtsova's Berry–Esseen Constant

This module implements the branch-and-bound box evaluator (`evalBox`) and 1D/2D tree checkers
(`checkTree1D`, `checkTree2D`) on top of `ShevtsovaIntervalArithmetic`, `ShevtsovaIntervalBounds`,
and `ShevtsovaIntervalQuadrature`, and proves their complete soundness under standard Lean axioms.

## Main definitions

* `PaperLib.Probability.CentralLimitTheorem.BerryEsseen.shevtsovaCosTriples`: Shevtsova's
  four certified cosine majorant triples.
* `PaperLib.Probability.CentralLimitTheorem.BerryEsseen.evalBox`: computable fixed-point upper
  bound on `(I₁ + I₂ + I₃ + I₄) / ε` scaled by `fpScale`.
* `PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Tree1D`, `Tree2D`: branch-and-bound
  partition trees for fixed `n` and `n ≥ nMin`.
* `PaperLib.Probability.CentralLimitTheorem.BerryEsseen.checkTree1D`, `checkTree2D`: Boolean tree
  verifiers certifying `0.4748` across all leaves.

## Main results

In `PaperLib.Probability.CentralLimitTheorem.BerryEsseen`:
* `abs_cdf_sub_cdf_gaussianReal_le_of_evalBox`
* `abs_cdf_sub_cdf_gaussianReal_le_of_checkTree1D`
* `abs_cdf_sub_cdf_gaussianReal_le_of_checkTree2D`

## References

* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975,
  DOI `10.1007/978-3-642-65809-9`.
* H. Prawitz, *Limits for a distribution, if the characteristic function is given in a finite
  domain*, Scand. Actuar. J. 1972(2), 138–154, zbMATH `0243.60017`.
* V. Yu. Korolev and I. G. Shevtsova, *On the upper bound for the absolute constant in the
  Berry–Esseen inequality*, Theory Probab. Appl. 54(4) (2010), 638–658,
  DOI `10.1137/s0040585x97984449`.
* V. Yu. Korolev and I. G. Shevtsova, *A new moment-type estimate of the closeness of
  characteristic functions and its application to the Berry–Esseen inequality*,
  Theory Probab. Appl. 56(4) (2012), 682–711, DOI `10.1137/s0040585x97985716`.
* I. G. Shevtsova, *On the absolute constants in the Berry–Esseen-type inequalities*,
  Dokl. Math. 89(3) (2014), 378–381, DOI `10.1134/s1064562414030338`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment

namespace PaperLib.Probability.CentralLimitTheorem.BerryEsseen

/-! ### Part I: Computable Box Evaluator and Tree Verifiers -/

/-- Computable fixed-point accumulator for the `(I₁ / ε, I₃ / (1/T))` quadrature pair. -/
@[expose] def evalBoxI13 (nMin : ℕ) (isFixedN : Bool)
    (tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi epsHi invB3SnHi radFacHi agLo tEnd : ℕ) : ℕ × ℕ :=
  let tCap := min tEnd 5500000
  let base := evalI1I3Loop nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi
    epsHi invB3SnHi radFacHi agLo tCap 16
  if 5500000 < tEnd then
    let tail := evalI1I3Step nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi
      epsHi invB3SnHi radFacHi agLo 5500000 tEnd
    (base.1 + tail.1, base.2 + tail.2)
  else base

/-- Shevtsova's four fixed-point cosine majorant triples used in `evalBoxI2`. -/
@[expose] def shevtsovaCosTriples : List CosMajorantTriple :=
  [⟨1000000, 500000, 99170⟩, ⟨1008270, 550000, 112000⟩,
   ⟨1018500, 600000, 126000⟩, ⟨1059200, 650000, 141000⟩]

/-- Computable fixed-point upper bound on `I₂ / ε` scaled by `fpScale`. -/
@[expose] def evalBoxI2 (nMin : ℕ) (isFixedN hasB1Hi : Bool)
    (b1Lo b1Hi b3m1Hi tau2Hi u0S epsLo : ℕ) : ℕ :=
  let mode : SampleSizeMode := if isFixedN then .fixed nMin else .atLeast nMin
  let beta3? : Option ThirdMomentBounds :=
    if hasB1Hi then some ⟨b1Lo, b1Hi, b3m1Hi⟩ else none
  let sumI2Main :=
    if u0S < 850000 then
      evalI2Loop mode beta3? tau2Hi shevtsovaCosTriples u0S (850000 - u0S) 28 28
    else 0
  let tailI2 := evalI2Tail 850000 1020000 18230000 tau2Hi
  divHi (sumI2Main + tailI2) epsLo

/-- Computable fixed-point upper bound on `I₄ / ε` scaled by `fpScale`. -/
@[expose] def evalBoxI4 (lamHi u0S tu0Lo : ℕ) : ℕ :=
  divHi (mulHi (mulHi (fpScale + lamHi) invTwoPiSqHi)
    (expNegHi (mulLo tu0Lo tu0Lo / 2))) (mulLo u0S tu0Lo)

/-- Complete computable box evaluator returning an upper bound on `(I₁ + I₂ + I₃ + I₄) / ε`
scaled by `fpScale`. -/
@[expose] def evalBox (nMin : ℕ) (isFixedN : Bool)
    (tauLo tauHi lamLo lamHi u0S : ℕ) : ℕ :=
  let snLo := fastSqrtLo (nMin * fpScale)
  let snHi := fastSqrtHi (nMin * fpScale)
  let b1Lo := max (divLo (fpScale + lamHi) lamHi) (mulLo tauLo snLo)
  let b1HiLam := divHi (fpScale + lamLo) lamLo
  let b1Hi := if isFixedN then min (mulHi tauHi snHi) b1HiLam else b1HiLam
  let hasB1Hi : Bool := isFixedN || decide (0 < lamLo)
  if hasB1Hi = true ∧ b1Hi < b1Lo then 0
  else
    let b3m1Hi := if 0 < lamLo then divHi (fpScale - lamLo) lamLo else b1Hi - fpScale
    let tau2Hi := mulHi tauHi tauHi
    let epsLo := divLo tauLo (fpScale + lamHi)
    let epsHi := divHi tauHi (fpScale + lamLo)
    let tLo := divLo twoPiLo tauHi
    let tHi := divHi twoPiHi tauLo
    let tEnd := mulHi tHi u0S
    let tu0Lo := divLo (mulLo twoPiLo u0S) tauHi
    let invB3SnHi :=
      if isFixedN then divHi lamHi snLo
      else min (divHi lamHi snLo) (divHi (mulHi (mulHi lamHi lamHi) tauHi) (fpScale + lamLo))
    let radFacHi := fastSqrtHi (mulHi (fpScale - lamLo) (2 * fpScale + lamHi))
    let agLo := ((nMin - 1) * fpScale) / (2 * nMin)
    let p13 := evalBoxI13 nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi
      epsHi invB3SnHi radFacHi agLo tEnd
    let i1 := p13.1
    let i3 := mulHi (mulHi (fpScale + lamHi) invTwoPiHi) p13.2
    let i2 := evalBoxI2 nMin isFixedN hasB1Hi b1Lo b1Hi b3m1Hi tau2Hi u0S epsLo
    let i4 := evalBoxI4 lamHi u0S tu0Lo
    i1 + i2 + i3 + i4

/-- 1D branch-and-bound tree partitioning `λ = 1 / β₃` for a fixed sample size `n`. -/
inductive Tree1D where
  | leaf (u0 : ℕ)
  | split (mid : ℕ) (left right : Tree1D)

/-- 2D branch-and-bound tree partitioning `(τ, λ)` for all `n ≥ nMin`. -/
inductive Tree2D where
  | cantelli
  | leaf (u0 : ℕ)
  | splitTau (mid : ℕ) (left right : Tree2D)
  | splitLam (mid : ℕ) (left right : Tree2D)

/-- Recursive verifier for a 1D branch-and-bound tree at fixed `n` over `[lLo, lHi]`. -/
@[expose] def checkTree1D (n lLo lHi : ℕ) : Tree1D → Bool
  | .leaf u0 =>
    0 < lLo && lLo ≤ lHi && lHi ≤ fpScale && 0 < u0 && u0 ≤ 850000 &&
      let snLo := fastSqrtLo (n * fpScale)
      let snHi := fastSqrtHi (n * fpScale)
      let tLo := divLo (fpScale + lHi) (mulHi lHi snHi)
      let tHi := divHi (fpScale + lLo) (mulLo lLo snLo)
      0 < mulLo lLo snLo && 0 < tLo && evalBox n true tLo tHi lLo lHi u0 ≤ 474800
  | .split mid l r =>
    lLo ≤ mid && mid ≤ lHi && checkTree1D n lLo mid l && checkTree1D n mid lHi r

/-- Recursive verifier for a 2D branch-and-bound tree for all `n ≥ nMin` over
`τ ∈ [tLo, tHi]` and `λ ∈ [lLo, lHi]`. -/
@[expose] def checkTree2D (nMin tLo tHi lLo lHi : ℕ) : Tree2D → Bool
  | .cantelli => 1140000 ≤ divLo tLo (fpScale + lHi)
  | .leaf u0 =>
    0 < tLo && tLo ≤ tHi && lLo ≤ lHi && lHi ≤ fpScale && 0 < u0 && u0 ≤ 850000 &&
      evalBox nMin false tLo tHi lLo lHi u0 ≤ 474800
  | .splitTau mid l r =>
    tLo ≤ mid && mid ≤ tHi &&
      checkTree2D nMin tLo mid lLo lHi l && checkTree2D nMin mid tHi lLo lHi r
  | .splitLam mid l r =>
    lLo ≤ mid && mid ≤ lHi &&
      checkTree2D nMin tLo tHi lLo mid l && checkTree2D nMin tLo tHi mid lHi r

@[simp] lemma checkTree1D_split (n lLo mid lHi : ℕ) (l r : Tree1D) :
    checkTree1D n lLo lHi (.split mid l r) =
      (lLo ≤ mid && mid ≤ lHi && checkTree1D n lLo mid l && checkTree1D n mid lHi r) := rfl

@[simp] lemma checkTree2D_splitTau (nMin tLo mid tHi lLo lHi : ℕ) (l r : Tree2D) :
    checkTree2D nMin tLo tHi lLo lHi (.splitTau mid l r) =
      (tLo ≤ mid && mid ≤ tHi &&
        checkTree2D nMin tLo mid lLo lHi l && checkTree2D nMin mid tHi lLo lHi r) := rfl

@[simp] lemma checkTree2D_splitLam (nMin tLo tHi lLo mid lHi : ℕ) (l r : Tree2D) :
    checkTree2D nMin tLo tHi lLo lHi (.splitLam mid l r) =
      (lLo ≤ mid && mid ≤ lHi &&
        checkTree2D nMin tLo tHi lLo mid l && checkTree2D nMin tLo tHi mid lHi r) := rfl

/-! ### Part II: Modular Soundness of `evalBoxI13`, `evalBoxI2`, and `evalBoxI4` -/

private lemma sc_eq_div_fpScale (m : ℕ) : sc m = (m : ℝ) / fpScale := by
  rw [sc_eq_div, fpScale_eq]; norm_num

private lemma setIntegral_comp_mul_left_Ioo (g : ℝ → ℝ) {T u₀ : ℝ} (hT : 0 < T) (hu₀ : 0 ≤ u₀) :
    ∫ u in Set.Ioo (0 : ℝ) u₀, T * g (T * u) = ∫ t in Set.Ioo 0 (T * u₀), g t := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hu₀,
    ← intervalIntegral.integral_of_le (mul_nonneg hT.le hu₀),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left g (a := 0) (b := u₀) hT.ne',
    mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]

private lemma shevtsovaCosTriples_sound :
    ∀ tr ∈ shevtsovaCosTriples, fpScale ≤ tr.a ∧
      ∀ t : ℝ, Real.cos t ≤ sc tr.a - sc tr.bNeg * t ^ 2 + sc tr.c * |t| ^ 3 := by
  intro tr htr
  simp only [shevtsovaCosTriples, List.mem_cons, List.not_mem_nil, or_false] at htr
  rcases htr with rfl | rfl | rfl | rfl
  · refine ⟨by decide, fun t ↦ ?_⟩
    simpa [sc_eq_div_fpScale, fpScale_eq, show (1000000 : ℝ) / 1000000 = 1 by norm_num,
      show (500000 : ℝ) / 1000000 = 1 / 2 by norm_num,
      show (99170 : ℝ) / 1000000 = 9917 / 100000 by norm_num, div_eq_mul_inv] using
      (cos_le_one_sub_sq_div_two_add_cstar t).trans_eq (by ring)
  · refine ⟨by decide, fun t ↦ ?_⟩
    simpa [sc_eq_div_fpScale, fpScale_eq,
      show (1008270 : ℝ) / 1000000 = 100827 / 100000 by norm_num,
      show (550000 : ℝ) / 1000000 = 55 / 100 by norm_num,
      show (112000 : ℝ) / 1000000 = 112 / 1000 by norm_num] using cos_le_triple_one t
  · refine ⟨by decide, fun t ↦ ?_⟩
    simpa [sc_eq_div_fpScale, fpScale_eq,
      show (1018500 : ℝ) / 1000000 = 10185 / 10000 by norm_num,
      show (600000 : ℝ) / 1000000 = 60 / 100 by norm_num,
      show (126000 : ℝ) / 1000000 = 126 / 1000 by norm_num] using cos_le_triple_two t
  · refine ⟨by decide, fun t ↦ ?_⟩
    simpa [sc_eq_div_fpScale, fpScale_eq,
      show (1059200 : ℝ) / 1000000 = 10592 / 10000 by norm_num,
      show (650000 : ℝ) / 1000000 = 65 / 100 by norm_num,
      show (141000 : ℝ) / 1000000 = 141 / 1000 by norm_num] using cos_le_triple_three t

private lemma evalBoxI2_eq_of_epsLo_zero (nMin : ℕ) (isFixedN hasB1Hi : Bool)
    (b1Lo b1Hi b3m1Hi tau2Hi u0S : ℕ) :
    evalBoxI2 nMin isFixedN hasB1Hi b1Lo b1Hi b3m1Hi tau2Hi u0S 0 = fpScale * 10000 := by
  simp [evalBoxI2]

private lemma evalBoxI4_eq_of_den_zero {lamHi u0S tu0Lo : ℕ} (h0 : mulLo u0S tu0Lo = 0) :
    evalBoxI4 lamHi u0S tu0Lo = fpScale * 10000 := by
  simp [evalBoxI4, h0]

private lemma evalBoxI13_sound_aux {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    {nMin n tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi epsHi invB3SnHi radFacHi agLo tEnd k13 : ℕ}
    {isFixedN : Bool} {τ T ε : ℝ}
    (hk13 : k13 = 16)
    (hnMin : 1 ≤ nMin) (hn : if isFixedN then n = nMin else nMin ≤ n)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (hν_int : Integrable (fun y : ℝ ↦ |y|) ν)
    (hcf : ∀ t : ℝ, charFun ν t = (charFun μ (t / Real.sqrt (n : ℝ))) ^ n)
    (hτ_rel : ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ) = τ)
    (hT_rel : 2 * Real.pi / τ = T)
    (hε_rel : (∫ x : ℝ, |x| ^ 3 ∂μ) / Real.sqrt (n : ℝ) = ε)
    (hT_pos : 0 < T) (hu0Pos : 0 < u0S) (hu0S_lt : u0S < fpScale)
    (htauHi_ge : τ ≤ sc tauHi) (htLo_le : sc tLo ≤ T) (htHi_ge : T ≤ sc tHi)
    (hsnLo : sc snLo ≤ Real.sqrt (n : ℝ))
    (hsnHi : isFixedN = true → Real.sqrt (n : ℝ) ≤ sc snHi)
    (hb1Hi_fix : isFixedN = true → (∫ x : ℝ, |x| ^ 3 ∂μ) + 1 ≤ sc b1Hi)
    (hb3m1_fix : isFixedN = true → (∫ x : ℝ, |x| ^ 3 ∂μ) - 1 ≤ sc b3m1Hi)
    (hepsHi : ε ≤ sc epsHi)
    (hinvB3Sn : 1 / ((∫ x : ℝ, |x| ^ 3 ∂μ) * Real.sqrt (n : ℝ)) ≤ sc invB3SnHi)
    (hradFac : Real.sqrt ((∫ x : ℝ, |x| ^ 3 ∂μ) - 1) *
      Real.sqrt (2 * (∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / (∫ x : ℝ, |x| ^ 3 ∂μ) ≤ sc radFacHi)
    (hagLo : sc agLo ≤ ((n : ℝ) - 1) / (2 * (n : ℝ)))
    (htEnd_ge : T * sc u0S ≤ sc tEnd) :
    let tCap := min tEnd 5500000
    let base := evalI1I3Loop nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi
      epsHi invB3SnHi radFacHi agLo tCap k13
    let p13 := if 5500000 < tEnd then
      let tail := evalI1I3Step nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi
        epsHi invB3SnHi radFacHi agLo 5500000 tEnd
      (base.1 + tail.1, base.2 + tail.2)
    else base
    (∫ u in Set.Ioo 0 (sc u0S), ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
        ‖charFun ν (T * u) - Complex.exp (-(((T * u : ℝ) : ℂ) ^ 2 / 2))‖ ≤ sc p13.1 * ε) ∧
      (∫ u in Set.Ioo 0 (sc u0S),
        ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ *
          Real.exp (-((T * u) ^ 2 / 2)) ≤ (1 / T) * sc p13.2) := by
  have hu₀_pos : 0 < sc u0S := sc_pos hu0Pos
  have hu₀_Ioc : sc u0S ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨hu₀_pos, (by rw [← sc_fpScale]; exact (sc_lt hu0S_lt).le)⟩
  have hI1_u := integrableOn_norm_prawitzComplexWeight_mul_charFun_sub_exp hν_int T hu₀_Ioc
  have hI3_u := integrableOn_norm_prawitzComplexWeight_sub_I_div_mul_exp T hu₀_Ioc
  have hI1_t : IntegrableOn (fun t : ℝ ↦ (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
      ‖charFun ν t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖) (Set.Ioo 0 (T * sc u0S)) := by
    have hcomp : IntervalIntegrable (fun u : ℝ ↦ ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
        ‖charFun ν (T * u) - Complex.exp (-(((T * u : ℝ) : ℂ) ^ 2 / 2))‖) volume 0 (sc u0S) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hu₀_pos.le).mpr hI1_u
    have hcomp2 := (IntervalIntegrable.comp_mul_left hcomp (c := T⁻¹)).const_mul (1 / T)
    rw [zero_div, div_inv_eq_mul, mul_comm (sc u0S) T,
      intervalIntegrable_iff_integrableOn_Ioo_of_le (mul_nonneg hT_pos.le hu₀_pos.le)] at hcomp2
    exact hcomp2.congr_fun (fun t _ ↦ by
      dsimp; rw [show T⁻¹ * t = t / T by ring, show T * (t / T) = t by field_simp [hT_pos.ne']];
        ring) measurableSet_Ioo
  have hI3_t : IntegrableOn (fun t : ℝ ↦
      ‖PrawitzSmoothing.prawitzComplexWeight (t / T) - Complex.I / ((Real.pi * (t / T) : ℝ) : ℂ)‖ *
        Real.exp (-(t ^ 2 / 2))) (Set.Ioo 0 (T * sc u0S)) := by
    have hcomp : IntervalIntegrable (fun u : ℝ ↦
        ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ *
          Real.exp (-((T * u) ^ 2 / 2))) volume 0 (sc u0S) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hu₀_pos.le).mpr hI3_u
    have hcomp2 := IntervalIntegrable.comp_mul_left hcomp (c := T⁻¹)
    rw [zero_div, div_inv_eq_mul, mul_comm (sc u0S) T,
      intervalIntegrable_iff_integrableOn_Ioo_of_le (mul_nonneg hT_pos.le hu₀_pos.le)] at hcomp2
    exact hcomp2.congr_fun (fun t _ ↦ by
      dsimp; rw [show T⁻¹ * t = t / T by ring, show T * (t / T) = t by field_simp [hT_pos.ne']])
      measurableSet_Ioo
  have hI1_cov : ∫ u in Set.Ioo 0 (sc u0S), ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
      ‖charFun ν (T * u) - Complex.exp (-(((T * u : ℝ) : ℂ) ^ 2 / 2))‖ =
      ∫ t in Set.Ioo 0 (T * sc u0S), (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
        ‖charFun ν t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ := by
    rw [← setIntegral_comp_mul_left_Ioo (fun t : ℝ ↦
      (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
        ‖charFun ν t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖) hT_pos hu₀_pos.le]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [show T * u / T = u by field_simp [hT_pos.ne']]; field_simp [hT_pos.ne']
  have hI3_cov : ∫ u in Set.Ioo 0 (sc u0S),
      ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ *
        Real.exp (-((T * u) ^ 2 / 2)) =
      (1 / T) * ∫ t in Set.Ioo 0 (T * sc u0S),
        ‖PrawitzSmoothing.prawitzComplexWeight (t / T) -
          Complex.I / ((Real.pi * (t / T) : ℝ) : ℂ)‖ *
          Real.exp (-(t ^ 2 / 2)) := by
    rw [← setIntegral_comp_mul_left_Ioo (fun t : ℝ ↦
      ‖PrawitzSmoothing.prawitzComplexWeight (t / T) - Complex.I / ((Real.pi * (t / T) : ℝ) : ℂ)‖ *
        Real.exp (-(t ^ 2 / 2))) hT_pos hu₀_pos.le, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [show T * u / T = u by field_simp [hT_pos.ne']]; field_simp [hT_pos.ne']
  dsimp only
  have hloop := evalI1I3Loop_sound (tCap := min tEnd 5500000) hnMin hn hint hmean hvar hcf
    hτ_rel hT_rel hε_rel htauHi_ge le_rfl hu0S_lt htLo_le htHi_ge hsnLo hsnHi hb1Hi_fix hb3m1_fix
    hepsHi hinvB3Sn hradFac hagLo hu₀_pos hI1_t hI3_t k13 hk13.le
  have htCap_k13 : (min tEnd 5500000 * k13) / 16 = min tEnd 5500000 := by
    rw [hk13]; exact Nat.mul_div_cancel _ (by decide)
  rw [htCap_k13] at hloop
  rw [hI1_cov, hI3_cov]
  suffices h : (∫ t in Set.Ioo 0 (T * sc u0S),
      (1 / T) * ‖PrawitzSmoothing.prawitzComplexWeight (t / T)‖ *
        ‖charFun ν t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤
      sc (if 5500000 < tEnd then
        (evalI1I3Loop nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi epsHi invB3SnHi
          radFacHi agLo (min tEnd 5500000) k13).1 +
          (evalI1I3Step nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi epsHi invB3SnHi
            radFacHi agLo 5500000 tEnd).1
      else (evalI1I3Loop nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi epsHi invB3SnHi
          radFacHi agLo (min tEnd 5500000) k13).1) * ε) ∧
      (∫ t in Set.Ioo 0 (T * sc u0S),
        ‖PrawitzSmoothing.prawitzComplexWeight (t / T) -
          Complex.I / ((Real.pi * (t / T) : ℝ) : ℂ)‖ *
          Real.exp (-(t ^ 2 / 2)) ≤
      sc (if 5500000 < tEnd then
        (evalI1I3Loop nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi epsHi invB3SnHi
          radFacHi agLo (min tEnd 5500000) k13).2 +
          (evalI1I3Step nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi epsHi invB3SnHi
            radFacHi agLo 5500000 tEnd).2
      else (evalI1I3Loop nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi epsHi invB3SnHi
          radFacHi agLo (min tEnd 5500000) k13).2)) by
    refine ⟨?_, ?_⟩
    · split_ifs at h ⊢ <;> exact h.1
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      split_ifs at h ⊢ <;> exact h.2
  split_ifs with htEnd_gt
  · have hsc_tCap : sc (min tEnd 5500000) = sc 5500000 := congrArg sc (min_eq_right htEnd_gt.le)
    rw [hsc_tCap] at hloop
    have h0_le : 0 ≤ min (sc 5500000) (T * sc u0S) :=
      le_min (sc_nonneg _) (mul_pos hT_pos hu₀_pos).le
    have hle_Tu0 : min (sc 5500000) (T * sc u0S) ≤ T * sc u0S := min_le_right _ _
    have htail_sub : Set.Ioo (min (sc 5500000) (T * sc u0S)) (min (sc tEnd) (T * sc u0S)) ⊆
        Set.Ioo 0 (T * sc u0S) := Set.Ioo_subset_Ioo h0_le (min_le_right _ _)
    have htail := evalI1I3Step_sound hnMin hn hint hmean hvar hcf hτ_rel hT_rel hε_rel
      htauHi_ge le_rfl hu0S_lt htLo_le htHi_ge hsnLo hsnHi hb1Hi_fix hb3m1_fix hepsHi hinvB3Sn
      hradFac hagLo htEnd_gt.le (hI1_t.mono_set htail_sub) (hI3_t.mono_set htail_sub)
    rw [min_eq_right htEnd_ge] at htail
    have hsplit : ∀ {g : ℝ → ℝ}, IntegrableOn g (Set.Ioo 0 (T * sc u0S)) →
        ∫ t in Set.Ioo 0 (T * sc u0S), g t =
          (∫ t in Set.Ioo 0 (min (sc 5500000) (T * sc u0S)), g t) +
            ∫ t in Set.Ioo (min (sc 5500000) (T * sc u0S)) (T * sc u0S), g t := by
      intro g hg
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (h0_le.trans hle_Tu0),
        ← intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le h0_le).mpr
            (hg.mono_set (Set.Ioo_subset_Ioo_right hle_Tu0)))
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle_Tu0).mpr
            (hg.mono_set (Set.Ioo_subset_Ioo_left h0_le))),
        intervalIntegral.integral_of_le h0_le, intervalIntegral.integral_of_le hle_Tu0,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    rw [hsplit hI1_t, hsplit hI3_t, sc_add, sc_add]
    exact ⟨(add_le_add hloop.1 htail.1).trans_eq (by ring), add_le_add hloop.2 htail.2⟩
  · push Not at htEnd_gt
    have hsc_tCap : sc (min tEnd 5500000) = sc tEnd := congrArg sc (min_eq_left htEnd_gt)
    rw [hsc_tCap, min_eq_right htEnd_ge] at hloop
    exact hloop

private lemma evalBoxI13_sound {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    {nMin n tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi epsHi invB3SnHi radFacHi agLo tEnd : ℕ}
    {isFixedN : Bool} {τ T ε : ℝ}
    (hnMin : 1 ≤ nMin) (hn : if isFixedN then n = nMin else nMin ≤ n)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (hν_int : Integrable (fun y : ℝ ↦ |y|) ν)
    (hcf : ∀ t : ℝ, charFun ν t = (charFun μ (t / Real.sqrt (n : ℝ))) ^ n)
    (hτ_rel : ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ) = τ)
    (hT_rel : 2 * Real.pi / τ = T)
    (hε_rel : (∫ x : ℝ, |x| ^ 3 ∂μ) / Real.sqrt (n : ℝ) = ε)
    (hT_pos : 0 < T) (hu0Pos : 0 < u0S) (hu0S_lt : u0S < fpScale)
    (htauHi_ge : τ ≤ sc tauHi) (htLo_le : sc tLo ≤ T) (htHi_ge : T ≤ sc tHi)
    (hsnLo : sc snLo ≤ Real.sqrt (n : ℝ))
    (hsnHi : isFixedN = true → Real.sqrt (n : ℝ) ≤ sc snHi)
    (hb1Hi_fix : isFixedN = true → (∫ x : ℝ, |x| ^ 3 ∂μ) + 1 ≤ sc b1Hi)
    (hb3m1_fix : isFixedN = true → (∫ x : ℝ, |x| ^ 3 ∂μ) - 1 ≤ sc b3m1Hi)
    (hepsHi : ε ≤ sc epsHi)
    (hinvB3Sn : 1 / ((∫ x : ℝ, |x| ^ 3 ∂μ) * Real.sqrt (n : ℝ)) ≤ sc invB3SnHi)
    (hradFac : Real.sqrt ((∫ x : ℝ, |x| ^ 3 ∂μ) - 1) *
      Real.sqrt (2 * (∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / (∫ x : ℝ, |x| ^ 3 ∂μ) ≤ sc radFacHi)
    (hagLo : sc agLo ≤ ((n : ℝ) - 1) / (2 * (n : ℝ)))
    (htEnd_ge : T * sc u0S ≤ sc tEnd) :
    let p13 := evalBoxI13 nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi
      epsHi invB3SnHi radFacHi agLo tEnd
    (∫ u in Set.Ioo 0 (sc u0S), ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
        ‖charFun ν (T * u) - Complex.exp (-(((T * u : ℝ) : ℂ) ^ 2 / 2))‖ ≤ sc p13.1 * ε) ∧
      (∫ u in Set.Ioo 0 (sc u0S),
        ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ *
          Real.exp (-((T * u) ^ 2 / 2)) ≤ (1 / T) * sc p13.2) :=
  evalBoxI13_sound_aux rfl hnMin hn hint hmean hvar hν_int hcf hτ_rel hT_rel hε_rel hT_pos
    hu0Pos hu0S_lt htauHi_ge htLo_le htHi_ge hsnLo hsnHi hb1Hi_fix hb3m1_fix hepsHi hinvB3Sn
    hradFac hagLo htEnd_ge

private lemma evalBoxI2_sound_aux {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    {nMin n b1Lo b1Hi b3m1Hi tau2Hi u0S epsLo k2 : ℕ} {isFixedN hasB1Hi : Bool}
    {τ T ε : ℝ}
    (hk2 : k2 = 28)
    (hnMin : 1 ≤ nMin) (hn : if isFixedN then n = nMin else nMin ≤ n)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (hcf : ∀ t : ℝ, charFun ν t = (charFun μ (t / Real.sqrt (n : ℝ))) ^ n)
    (hτ_rel : ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ) = τ)
    (hT_rel : 2 * Real.pi / τ = T)
    (hτ_pos : 0 < τ) (hε_pos : 0 < ε) (htau2 : τ ^ 2 ≤ sc tau2Hi)
    (hb1Lo : hasB1Hi = true → sc b1Lo ≤ (∫ x : ℝ, |x| ^ 3 ∂μ) + 1)
    (hb1Lo_pos : hasB1Hi = true → 0 < b1Lo)
    (hb1Hi : hasB1Hi = true → (∫ x : ℝ, |x| ^ 3 ∂μ) + 1 ≤ sc b1Hi)
    (hb3m1 : hasB1Hi = true → (∫ x : ℝ, |x| ^ 3 ∂μ) - 1 ≤ sc b3m1Hi)
    (hu0Pos : 0 < u0S) (hu0Le : u0S ≤ 850000)
    (hepsLo_pos : 0 < epsLo) (hepsLo : sc epsLo ≤ ε) :
    let mode : SampleSizeMode := if isFixedN then .fixed nMin else .atLeast nMin
    let beta3? : Option ThirdMomentBounds :=
      if hasB1Hi then some ⟨b1Lo, b1Hi, b3m1Hi⟩ else none
    let sumI2Main := if u0S < 850000 then
      evalI2Loop mode beta3? tau2Hi shevtsovaCosTriples u0S (850000 - u0S) 28 k2 else 0
    let tailI2 := evalI2Tail 850000 1020000 18230000 tau2Hi
    ∫ u in Set.Ioo (sc u0S) 1, ‖PrawitzSmoothing.prawitzComplexWeight u‖ * ‖charFun ν (T * u)‖ ≤
      sc (divHi (sumI2Main + tailI2) epsLo) * ε := by
  have hn_pos : 0 < n := by split_ifs at hn <;> omega
  have hu0S_lt : u0S < fpScale := lt_of_le_of_lt hu0Le (by decide)
  have hu₀_Ioc : sc u0S ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨sc_pos hu0Pos, (by rw [← sc_fpScale]; exact (sc_lt hu0S_lt).le)⟩
  have hI2_u := integrableOn_norm_prawitzComplexWeight_mul_norm_charFun (ν := ν) T hu₀_Ioc
  have hrew : ∫ u in Set.Ioo (sc u0S) 1,
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ * ‖charFun ν (T * u)‖ =
      ∫ u in Set.Ioo (sc u0S) 1, ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
        ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ n :=
    setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by rw [hcf, norm_pow]
  have hI2_int' : IntegrableOn (fun u : ℝ ↦ ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
      ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ n) (Set.Ioo (sc u0S) 1) :=
    hI2_u.congr_fun (fun u _ ↦ by dsimp; rw [hcf, norm_pow]) measurableSet_Ioo
  have hsc85 : sc 850000 = 85 / 100 := by rw [sc_eq_div]; norm_num
  have hu0_le_85 : sc u0S ≤ sc 850000 := sc_mono hu0Le
  have h85_le_1 : sc 850000 ≤ 1 := by rw [hsc85]; norm_num
  have hsplit : ∫ u in Set.Ioo (sc u0S) 1, ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
        ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ n =
      (∫ u in Set.Ioo (sc u0S) (sc 850000), ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
          ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ n) +
        ∫ u in Set.Ioo (sc 850000) 1, ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
          ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ n := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (hu0_le_85.trans h85_le_1),
      ← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hu0_le_85).mpr
          (hI2_int'.mono_set (Set.Ioo_subset_Ioo_right h85_le_1)))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le h85_le_1).mpr
          (hI2_int'.mono_set (Set.Ioo_subset_Ioo_left hu0_le_85))),
      intervalIntegral.integral_of_le hu0_le_85, intervalIntegral.integral_of_le h85_le_1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hkSlope : ∀ u ∈ Set.Ioo (sc 850000) 1,
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ ≤ sc 1020000 * (1 - u) := by
    intro u hu
    rw [hsc85] at hu
    have hsc102 : sc 1020000 = 102 / 100 := by rw [sc_eq_div]; norm_num
    rw [hsc102]
    exact norm_prawitzComplexWeight_le_of_ge_85 ⟨hu.1.le, hu.2⟩
  have hcosLo : 0 < divLo 18230000 tau2Hi → ∀ u ∈ Set.Ioo (sc 850000) 1,
      2 * Real.pi * u ∈ Set.Icc (4 : ℝ) (2 * Real.pi) ∧
        sc 18230000 * (1 - u) ^ 2 ≤ 1 - Real.cos (2 * Real.pi * u) := by
    intro _ u hu
    rw [hsc85] at hu
    have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
    have h1u_lt : 1 - u < 15 / 100 := by linarith [hu.1]
    have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by simpa [sc_piLo] using piLo_lt_pi
    have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by simpa [sc_piHi] using pi_lt_piHi
    refine ⟨⟨by nlinarith [hu.1], by nlinarith [Real.pi_pos, hu.2]⟩, ?_⟩
    set x : ℝ := 2 * Real.pi * (1 - u)
    have hx_cos : Real.cos (2 * Real.pi * u) = Real.cos x := by
      have h : 2 * Real.pi * u = 2 * Real.pi - x := by dsimp [x]; ring
      rw [h, Real.cos_two_pi_sub]
    have hcos_tay := cos_le_one_sub_sq_div_two_add_pow_four_div_24 x
    have hx_fac : x ^ 2 / 2 - x ^ 4 / 24 =
        (1 - u) ^ 2 * (2 * Real.pi ^ 2 - (2 / 3 : ℝ) * Real.pi ^ 4 * (1 - u) ^ 2) := by
      dsimp [x]; ring
    have hpi2_lo : (3141592 / 1000000 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    have hpi2_hi : Real.pi ^ 2 < (3141593 / 1000000 : ℝ) ^ 2 := by nlinarith
    have hpi4_hi : Real.pi ^ 4 < (3141593 / 1000000 : ℝ) ^ 4 := by
      have h1 : Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
      rw [h1]
      nlinarith [sq_nonneg Real.pi]
    have h1u2_lt : (1 - u) ^ 2 < (15 / 100 : ℝ) ^ 2 := by nlinarith
    have hterm : (2 / 3 : ℝ) * Real.pi ^ 4 * (1 - u) ^ 2 ≤
        (2 / 3 : ℝ) * (3141593 / 1000000 : ℝ) ^ 4 * (15 / 100 : ℝ) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpi4_hi.le (by norm_num)) h1u2_lt.le
        (by positivity) (by positivity)
    have hnum : (1823 / 100 : ℝ) ≤
        2 * (3141592 / 1000000 : ℝ) ^ 2 -
          (2 / 3 : ℝ) * (3141593 / 1000000 : ℝ) ^ 4 * (15 / 100 : ℝ) ^ 2 := by
      norm_num
    have hsub_ge : (1823 / 100 : ℝ) ≤
        2 * Real.pi ^ 2 - (2 / 3 : ℝ) * Real.pi ^ 4 * (1 - u) ^ 2 := by
      linarith
    have hsc_1823 : sc 18230000 = 1823 / 100 := by rw [sc_eq_div]; norm_num
    rw [hx_cos, hsc_1823]
    have hmul : (1823 / 100 : ℝ) * (1 - u) ^ 2 ≤
        (1 - u) ^ 2 * (2 * Real.pi ^ 2 - (2 / 3 : ℝ) * Real.pi ^ 4 * (1 - u) ^ 2) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hsub_ge (sq_nonneg _)
    linarith
  have htail_bd := evalI2_tail_sound hn_pos hint hmean hvar hτ_rel hT_rel hτ_pos htau2
    (by decide : 850000 ≤ fpScale) hkSlope hcosLo
    (hI2_int'.mono_set (Set.Ioo_subset_Ioo_left hu0_le_85))
  dsimp only
  set mode : SampleSizeMode := if isFixedN then .fixed nMin else .atLeast nMin
  set beta3? : Option ThirdMomentBounds :=
    if hasB1Hi then some ⟨b1Lo, b1Hi, b3m1Hi⟩ else none
  have hnMin' : 1 ≤ mode.minN := by
    dsimp only [mode]; split_ifs <;> exact hnMin
  have hn' : match mode with | .fixed n₀ => n = n₀ | .atLeast n₀ => n₀ ≤ n := by
    dsimp only [mode]; cases isFixedN <;> simpa using hn
  have hbeta3 : ∀ b, beta3? = some b →
      sc b.b1Lo ≤ (∫ x : ℝ, |x| ^ 3 ∂μ) + 1 ∧ 0 < b.b1Lo ∧
        (∫ x : ℝ, |x| ^ 3 ∂μ) + 1 ≤ sc b.b1Hi ∧
        (∫ x : ℝ, |x| ^ 3 ∂μ) - 1 ≤ sc b.b3m1Hi := by
    intro b hb
    dsimp only [beta3?] at hb
    split_ifs at hb with hhas
    cases hb
    exact ⟨hb1Lo hhas, hb1Lo_pos hhas, hb1Hi hhas, hb3m1 hhas⟩
  have hmain_bd : ∫ u in Set.Ioo (sc u0S) (sc 850000),
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
        ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ n ≤
      sc (if u0S < 850000 then
        evalI2Loop mode beta3? tau2Hi shevtsovaCosTriples u0S (850000 - u0S) 28 k2
      else 0) := by
    split_ifs with hu085
    · have hsum85 : u0S + (850000 - u0S) = 850000 := Nat.add_sub_of_le hu085.le
      have h28 := evalI2Loop_sound hint hmean hvar mode beta3? shevtsovaCosTriples hnMin' hn'
        hτ_rel hT_rel hτ_pos htau2 hbeta3 shevtsovaCosTriples_sound hu0Pos
        (hsum85 ▸ (by decide : 850000 < fpScale))
        (hI2_int'.mono_set (Set.Ioo_subset_Ioo_right (by rw [hsum85]; exact h85_le_1)))
        k2 hk2.le
      have h85 : sc (u0S + ((850000 - u0S) * k2) / 28) = sc 850000 := by
        rw [hk2, Nat.mul_div_cancel _ (by decide), hsum85]
      rw [h85] at h28
      exact h28
    · have hu0_eq : sc u0S = sc 850000 := by rw [le_antisymm hu0Le (not_lt.mp hu085)]
      rw [hu0_eq, Set.Ioo_self, setIntegral_empty, sc_zero]
  set numI2 := (if u0S < 850000 then
      evalI2Loop mode beta3? tau2Hi shevtsovaCosTriples u0S (850000 - u0S) 28 k2
    else 0) + evalI2Tail 850000 1020000 18230000 tau2Hi
  have hsum_le : ∫ u in Set.Ioo (sc u0S) 1, ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
      ‖charFun ν (T * u)‖ ≤ sc numI2 := by
    rw [hrew, hsplit, sc_add]; exact add_le_add hmain_bd htail_bd
  have heps_div : sc numI2 / ε ≤ sc (divHi numI2 epsLo) :=
    (div_le_div_of_nonneg_left (sc_nonneg numI2) (sc_pos hepsLo_pos) hepsLo).trans
      (le_divHi numI2 hepsLo_pos)
  exact hsum_le.trans ((div_le_iff₀ hε_pos).mp heps_div)

private lemma evalBoxI2_sound {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    {nMin n b1Lo b1Hi b3m1Hi tau2Hi u0S epsLo : ℕ} {isFixedN hasB1Hi : Bool}
    {τ T ε : ℝ}
    (hnMin : 1 ≤ nMin) (hn : if isFixedN then n = nMin else nMin ≤ n)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (hcf : ∀ t : ℝ, charFun ν t = (charFun μ (t / Real.sqrt (n : ℝ))) ^ n)
    (hτ_rel : ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ) = τ)
    (hT_rel : 2 * Real.pi / τ = T)
    (hτ_pos : 0 < τ) (hε_pos : 0 < ε) (htau2 : τ ^ 2 ≤ sc tau2Hi)
    (hb1Lo : hasB1Hi = true → sc b1Lo ≤ (∫ x : ℝ, |x| ^ 3 ∂μ) + 1)
    (hb1Lo_pos : hasB1Hi = true → 0 < b1Lo)
    (hb1Hi : hasB1Hi = true → (∫ x : ℝ, |x| ^ 3 ∂μ) + 1 ≤ sc b1Hi)
    (hb3m1 : hasB1Hi = true → (∫ x : ℝ, |x| ^ 3 ∂μ) - 1 ≤ sc b3m1Hi)
    (hu0Pos : 0 < u0S) (hu0Le : u0S ≤ 850000)
    (hepsLo_pos : 0 < epsLo) (hepsLo : sc epsLo ≤ ε) :
    ∫ u in Set.Ioo (sc u0S) 1, ‖PrawitzSmoothing.prawitzComplexWeight u‖ * ‖charFun ν (T * u)‖ ≤
      sc (evalBoxI2 nMin isFixedN hasB1Hi b1Lo b1Hi b3m1Hi tau2Hi u0S epsLo) * ε :=
  evalBoxI2_sound_aux rfl hnMin hn hint hmean hvar hcf hτ_rel hT_rel hτ_pos hε_pos htau2
    hb1Lo hb1Lo_pos hb1Hi hb3m1 hu0Pos hu0Le hepsLo_pos hepsLo

private lemma evalBoxI4_sound {tauHi lamHi u0S : ℕ} {τ T ε lam : ℝ}
    (hτ_pos : 0 < τ) (hT_pos : 0 < T) (hε_pos : 0 < ε) (hlam_pos : 0 < lam)
    (hT_rel : 2 * Real.pi / τ = T) (hε_eq : τ / (1 + lam) = ε)
    (htauHi_pos : 0 < tauHi) (htauHi_ge : τ ≤ sc tauHi)
    (hlamHi_ge : lam ≤ sc lamHi) (hu0Pos : 0 < u0S)
    (htu0_pos : 0 < mulLo u0S (divLo (mulLo twoPiLo u0S) tauHi)) :
    ∫ u in Set.Ioi (sc u0S), (1 / (Real.pi * u)) * Real.exp (-((T * u) ^ 2 / 2)) ≤
      sc (evalBoxI4 lamHi u0S (divLo (mulLo twoPiLo u0S) tauHi)) * ε := by
  set u₀ : ℝ := sc u0S
  set tu0Lo : ℕ := divLo (mulLo twoPiLo u0S) tauHi
  have hu₀_pos : 0 < u₀ := sc_pos hu0Pos
  have hrew : ∫ u in Set.Ioi u₀, (1 / (Real.pi * u)) * Real.exp (-((T * u) ^ 2 / 2)) =
      (1 / Real.pi) * ∫ u in Set.Ioi u₀, (1 / u) * Real.exp (-((T ^ 2 / 2) * u ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [show (T * u) ^ 2 / 2 = (T ^ 2 / 2) * u ^ 2 by ring]; ring
  have htail := setIntegral_inv_mul_exp_neg_Ioi_le (A := T ^ 2 / 2) (x := u₀)
    (by positivity) hu₀_pos
  have htu0Lo_le : sc tu0Lo ≤ T * u₀ := by
    have h1 : 2 * Real.pi * u₀ / τ = T * u₀ := by rw [← hT_rel]; ring
    rw [← h1]
    exact (divLo_le (mulLo twoPiLo u0S) htauHi_pos).trans (div_le_div₀
      (mul_nonneg (by positivity) hu₀_pos.le)
      ((mulLo_le twoPiLo u0S).trans (mul_le_mul_of_nonneg_right twoPiLo_lt_twoPi.le
        hu₀_pos.le)) hτ_pos htauHi_ge)
  have hexp_le : Real.exp (-((T ^ 2 / 2) * u₀ ^ 2)) ≤ sc (expNegHi (mulLo tu0Lo tu0Lo / 2)) := by
    rw [show (T ^ 2 / 2) * u₀ ^ 2 = (T * u₀) ^ 2 / 2 by ring]
    refine exp_neg_le_expNegHi ((nat_div_sc_le (mulLo tu0Lo tu0Lo) 2 (by norm_num)).trans ?_)
    have h1 : sc (mulLo tu0Lo tu0Lo) ≤ (T * u₀) ^ 2 := by
      refine (mulLo_le tu0Lo tu0Lo).trans ?_
      rw [sq]
      exact mul_le_mul htu0Lo_le htu0Lo_le (sc_nonneg _) (mul_pos hT_pos hu₀_pos).le
    exact div_le_div_of_nonneg_right h1 (by norm_num)
  have hden_le : sc (mulLo u0S tu0Lo) ≤ u₀ * (T * u₀) :=
    (mulLo_le u0S tu0Lo).trans (mul_le_mul_of_nonneg_left htu0Lo_le hu₀_pos.le)
  have hconst_eq : (1 / Real.pi) / (2 * (T ^ 2 / 2) * u₀ ^ 2) =
      ((1 + lam) * (1 / (2 * Real.pi ^ 2)) / (u₀ * (T * u₀))) * ε := by
    rw [← hT_rel, ← hε_eq]; field_simp [Real.pi_pos.ne', hτ_pos.ne', hu₀_pos.ne',
      (by positivity : (1 + lam) ≠ 0)]
  have hnum_le : (1 + lam) * (1 / (2 * Real.pi ^ 2)) * Real.exp (-((T ^ 2 / 2) * u₀ ^ 2)) ≤
      sc (mulHi (mulHi (fpScale + lamHi) invTwoPiSqHi) (expNegHi (mulLo tu0Lo tu0Lo / 2))) := by
    have h1 : (1 + lam) * (1 / (2 * Real.pi ^ 2)) ≤ sc (mulHi (fpScale + lamHi) invTwoPiSqHi) :=
      (mul_le_mul (by rw [sc_add, sc_fpScale]; exact add_le_add le_rfl hlamHi_ge)
        inv_twoPiSq_lt_invTwoPiSqHi.le (by positivity) (sc_nonneg _)).trans (le_mulHi _ _)
    exact (mul_le_mul h1 hexp_le (Real.exp_pos _).le (sc_nonneg _)).trans (le_mulHi _ _)
  rw [hrew]
  refine (mul_le_mul_of_nonneg_left htail (by positivity)).trans ?_
  rw [show (1 / Real.pi) * (Real.exp (-((T ^ 2 / 2) * u₀ ^ 2)) / (2 * (T ^ 2 / 2) * u₀ ^ 2)) =
      ((1 / Real.pi) / (2 * (T ^ 2 / 2) * u₀ ^ 2)) * Real.exp (-((T ^ 2 / 2) * u₀ ^ 2)) by ring,
    hconst_eq]
  rw [show ((1 + lam) * (1 / (2 * Real.pi ^ 2)) / (u₀ * (T * u₀))) * ε *
      Real.exp (-((T ^ 2 / 2) * u₀ ^ 2)) =
      ((1 + lam) * (1 / (2 * Real.pi ^ 2)) * Real.exp (-((T ^ 2 / 2) * u₀ ^ 2)) /
        (u₀ * (T * u₀))) * ε by ring]
  exact mul_le_mul_of_nonneg_right
    ((div_le_div₀ (sc_nonneg _) hnum_le (sc_pos htu0_pos) hden_le).trans (le_divHi _ htu0_pos))
    hε_pos.le

/-! ### Part III: Box and Tree Soundness Theorems -/

/-- **Box soundness theorem**: if `evalBox nMin isFixedN tauLo tauHi lamLo lamHi u0S < 10000 * S`
and `(τ, λ)` lies in `[tauLo / S, tauHi / S] × [lamLo / S, lamHi / S]` with `n = nMin`
(for `isFixedN = true`) or `nMin ≤ n` (for `isFixedN = false`), then the normalized CDF error is
bounded by `(evalBox ... / fpScale) * (β₃ / √n)`. -/
theorem abs_cdf_sub_cdf_gaussianReal_le_of_evalBox
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {nMin n : ℕ} {isFixedN : Bool} {tauLo tauHi lamLo lamHi u0S : ℕ}
    (hnMin : 1 ≤ nMin)
    (hn : if isFixedN then n = nMin else nMin ≤ n)
    (htLo : 0 < tauLo) (htauLe : tauLo ≤ tauHi)
    (hlamLe : lamLo ≤ lamHi) (hlamHi : lamHi ≤ fpScale)
    (hu0Pos : 0 < u0S) (hu0Le : u0S ≤ 850000)
    (hfixLam : isFixedN = true → 0 < lamLo)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (hν_int : Integrable (fun y : ℝ ↦ |y|) ν)
    (hcf : ∀ t : ℝ, charFun ν t = (charFun μ (t / Real.sqrt (n : ℝ))) ^ n)
    (htau : ((tauLo : ℝ) / fpScale ≤ ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ)) ∧
      (((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ) ≤ (tauHi : ℝ) / fpScale))
    (hlam : ((lamLo : ℝ) / fpScale ≤ 1 / (∫ x : ℝ, |x| ^ 3 ∂μ)) ∧
      (1 / (∫ x : ℝ, |x| ^ 3 ∂μ) ≤ (lamHi : ℝ) / fpScale))
    (heval : evalBox nMin isFixedN tauLo tauHi lamLo lamHi u0S < fpScale * 10000)
    (x : ℝ) :
    |cdf ν x - cdf (gaussianReal 0 1) x| ≤
      ((evalBox nMin isFixedN tauLo tauHi lamLo lamHi u0S : ℝ) / fpScale) *
        ((∫ y : ℝ, |y| ^ 3 ∂μ) / Real.sqrt (n : ℝ)) := by
  set β3 := ∫ y : ℝ, |y| ^ 3 ∂μ
  have hβ3 : 1 ≤ β3 := one_le_integral_abs_cube hint hvar
  have hβ3_pos : 0 < β3 := by linarith
  have hβ1_pos : 0 < β3 + 1 := by linarith
  have hn_pos : 0 < n := by split_ifs at hn <;> omega
  have hn_ge : nMin ≤ n := by split_ifs at hn <;> omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
  set τ : ℝ := (β3 + 1) / Real.sqrt (n : ℝ)
  set lam : ℝ := 1 / β3
  set ε : ℝ := β3 / Real.sqrt (n : ℝ)
  set T : ℝ := 2 * Real.pi / τ
  have hτ_pos : 0 < τ := div_pos hβ1_pos hsqn_pos
  have hT_pos : 0 < T := div_pos (by positivity) hτ_pos
  have hε_pos : 0 < ε := div_pos hβ3_pos hsqn_pos
  have hlam_pos : 0 < lam := one_div_pos.mpr hβ3_pos
  have htauLo_le : sc tauLo ≤ τ := (sc_eq_div_fpScale tauLo).symm ▸ htau.1
  have htauHi_ge : τ ≤ sc tauHi := (sc_eq_div_fpScale tauHi).symm ▸ htau.2
  have hlamLo_le : sc lamLo ≤ lam := (sc_eq_div_fpScale lamLo).symm ▸ hlam.1
  have hlamHi_ge : lam ≤ sc lamHi := (sc_eq_div_fpScale lamHi).symm ▸ hlam.2
  have hlamHi_pos : 0 < lamHi := by
    have hpos : 0 < sc lamHi := hlam_pos.trans_le hlamHi_ge
    by_contra h0; simp [Nat.eq_zero_of_not_pos h0, sc_zero] at hpos
  have hu0S_lt : u0S < fpScale := lt_of_le_of_lt hu0Le (by decide)
  have hu₀_Ioc : sc u0S ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨sc_pos hu0Pos, (by rw [← sc_fpScale]; exact (sc_lt hu0S_lt).le)⟩
  set snLo := fastSqrtLo (nMin * fpScale); set snHi := fastSqrtHi (nMin * fpScale)
  have hsnLo : sc snLo ≤ Real.sqrt (n : ℝ) := by
    refine fastSqrtLo_le_sqrt ?_
    have h1 : sc (nMin * fpScale) = (nMin : ℝ) := by
      rw [sc_eq_div_fpScale]; push_cast; field_simp [fpScale_pos.ne']
    rw [h1]; exact_mod_cast hn_ge
  have hsnHi : isFixedN = true → Real.sqrt (n : ℝ) ≤ sc snHi := by
    intro hfix
    have hfix_n : n = nMin := by simpa [hfix] using hn
    subst hfix_n
    refine sqrt_le_fastSqrtHi ?_
    rw [sc_eq_div_fpScale]; push_cast; field_simp [fpScale_pos.ne']; rfl
  set b1Lo := max (divLo (fpScale + lamHi) lamHi) (mulLo tauLo snLo)
  set b1HiLam := divHi (fpScale + lamLo) lamLo
  set b1Hi := if isFixedN then min (mulHi tauHi snHi) b1HiLam else b1HiLam
  set hasB1Hi : Bool := isFixedN || decide (0 < lamLo)
  have hb1Lo : hasB1Hi = true → sc b1Lo ≤ β3 + 1 := by
    intro _
    rw [sc_max]
    refine max_le ?_ ?_
    · have h1 : (1 + sc lamHi) / sc lamHi ≤ β3 + 1 := by
        rw [add_div, div_self (sc_pos hlamHi_pos).ne']
        have : 1 / sc lamHi ≤ 1 / lam := div_le_div_of_nonneg_left zero_le_one hlam_pos hlamHi_ge
        rw [show (1 : ℝ) / lam = β3 by dsimp [lam]; rw [one_div_one_div]] at this
        linarith
      refine (divLo_le (fpScale + lamHi) hlamHi_pos).trans ?_
      rwa [sc_add, sc_fpScale]
    · refine (mulLo_le tauLo snLo).trans ?_
      have hτ_eq : τ * Real.sqrt (n : ℝ) = β3 + 1 := div_mul_cancel₀ _ hsqn_pos.ne'
      rw [← hτ_eq]
      exact mul_le_mul htauLo_le hsnLo (sc_nonneg snLo) hτ_pos.le
  have hb1Lo_pos : hasB1Hi = true → 0 < b1Lo := by
    intro _
    have hdiv_pos : 0 < divLo (fpScale + lamHi) lamHi :=
      divLo_pos_of_le hlamHi_pos (by nlinarith [show 1 ≤ fpScale by rw [fpScale_eq]; norm_num,
        show lamHi ≤ fpScale from hlamHi])
    exact lt_of_lt_of_le hdiv_pos (le_max_left _ _)
  have hb1Hi : hasB1Hi = true → β3 + 1 ≤ sc b1Hi := by
    intro hhas
    have hb1HiLam_ge : 0 < lamLo → β3 + 1 ≤ sc b1HiLam := fun hlam_pos' ↦ by
      have h1 : β3 + 1 ≤ (1 + sc lamLo) / sc lamLo := by
        rw [add_div, div_self (sc_pos hlam_pos').ne']
        have : 1 / lam ≤ 1 / sc lamLo :=
          div_le_div_of_nonneg_left zero_le_one (sc_pos hlam_pos') hlamLo_le
        rw [show (1 : ℝ) / lam = β3 by dsimp [lam]; rw [one_div_one_div]] at this
        linarith
      refine h1.trans ?_
      rw [← sc_fpScale, ← sc_add]
      exact le_divHi (fpScale + lamLo) hlam_pos'
    dsimp only [b1Hi]
    split_ifs with hfix
    · rw [sc_min]
      refine le_min ?_ (hb1HiLam_ge (hfixLam hfix))
      have hτ_eq : β3 + 1 = τ * Real.sqrt (n : ℝ) := (div_mul_cancel₀ _ hsqn_pos.ne').symm
      rw [hτ_eq]
      exact (mul_le_mul htauHi_ge (hsnHi hfix) hsqn_pos.le (sc_nonneg tauHi)).trans (le_mulHi _ _)
    · have hlam_pos' : 0 < lamLo := by
        simp only [hasB1Hi, hfix, Bool.false_or, decide_eq_true_eq] at hhas
        exact hhas
      exact hb1HiLam_ge hlam_pos'
  have hnot_empty : ¬ (hasB1Hi = true ∧ b1Hi < b1Lo) := by
    rintro ⟨hhas, hlt⟩
    linarith [hb1Hi hhas, hb1Lo hhas, sc_lt hlt]
  set b3m1Hi := if 0 < lamLo then divHi (fpScale - lamLo) lamLo else b1Hi - fpScale
  set tau2Hi := mulHi tauHi tauHi
  set epsLo := divLo tauLo (fpScale + lamHi)
  set epsHi := divHi tauHi (fpScale + lamLo)
  set tLo := divLo twoPiLo tauHi
  set tHi := divHi twoPiHi tauLo
  set tEnd := mulHi tHi u0S
  set tu0Lo := divLo (mulLo twoPiLo u0S) tauHi
  set invB3SnHi :=
    if isFixedN then divHi lamHi snLo
    else min (divHi lamHi snLo) (divHi (mulHi (mulHi lamHi lamHi) tauHi) (fpScale + lamLo))
  set radFacHi := fastSqrtHi (mulHi (fpScale - lamLo) (2 * fpScale + lamHi))
  set agLo := ((nMin - 1) * fpScale) / (2 * nMin)
  have heval_eq : evalBox nMin isFixedN tauLo tauHi lamLo lamHi u0S =
      (evalBoxI13 nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi epsHi invB3SnHi radFacHi
        agLo tEnd).1 +
      evalBoxI2 nMin isFixedN hasB1Hi b1Lo b1Hi b3m1Hi tau2Hi u0S epsLo +
      mulHi (mulHi (fpScale + lamHi) invTwoPiHi)
        (evalBoxI13 nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi epsHi invB3SnHi radFacHi
          agLo tEnd).2 +
      evalBoxI4 lamHi u0S tu0Lo := by
    unfold evalBox
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot_empty
  rw [heval_eq] at heval ⊢
  have hb3m1 : hasB1Hi = true → β3 - 1 ≤ sc b3m1Hi := by
    intro hhas
    dsimp only [b3m1Hi]
    split_ifs with hlam_pos'
    · have h1 : β3 - 1 ≤ (1 - sc lamLo) / sc lamLo := by
        have : 1 / lam ≤ 1 / sc lamLo :=
          div_le_div_of_nonneg_left zero_le_one (sc_pos hlam_pos') hlamLo_le
        rw [show (1 : ℝ) / lam = β3 by dsimp [lam]; rw [one_div_one_div]] at this
        rw [sub_div, div_self (sc_pos hlam_pos').ne']; linarith only [this]
      refine h1.trans ?_
      rw [← sc_fpScale, ← sc_sub (hlamLe.trans hlamHi)]
      exact le_divHi (fpScale - lamLo) hlam_pos'
    · have h1 : β3 + 1 ≤ sc b1Hi := hb1Hi hhas
      have hfp_le : fpScale ≤ b1Hi := by
        have h2 : sc fpScale ≤ sc b1Hi := by rw [sc_fpScale]; linarith only [h1, hβ3]
        exact Nat.le_of_not_lt fun hlt ↦ absurd (sc_lt hlt) (not_lt.mpr h2)
      rw [sc_sub hfp_le, sc_fpScale]; linarith only [h1]
  have htau2 : τ ^ 2 ≤ sc tau2Hi :=
    (pow_le_pow_left₀ hτ_pos.le htauHi_ge 2).trans (by simpa [sq] using le_mulHi tauHi tauHi)
  have htauHi_pos : 0 < tauHi := lt_of_lt_of_le htLo htauLe
  have htLo_le : sc tLo ≤ T :=
    (divLo_le twoPiLo htauHi_pos).trans
      (div_le_div₀ (by positivity) twoPiLo_lt_twoPi.le hτ_pos htauHi_ge)
  have htHi_ge : T ≤ sc tHi :=
    (div_le_div₀ (sc_nonneg twoPiHi) twoPi_lt_twoPiHi.le (sc_pos htLo) htauLo_le).trans
      (le_divHi twoPiHi htLo)
  have hε_eq : τ / (1 + lam) = ε := by
    dsimp [τ, lam, ε]; field_simp [hβ3_pos.ne', hsqn_pos.ne']
  have hepsHi : ε ≤ sc epsHi := by
    rw [← hε_eq]
    have h1 : τ / (1 + lam) ≤ sc tauHi / (1 + sc lamLo) :=
      div_le_div₀ (sc_nonneg tauHi) htauHi_ge (by linarith only [sc_nonneg lamLo])
        (by linarith only [hlamLo_le])
    have hpos : 0 < fpScale + lamLo := Nat.add_pos_left (by decide) _
    refine h1.trans ?_
    rw [← sc_fpScale, ← sc_add]
    exact le_divHi tauHi hpos
  have hepsLo_pos : 0 < epsLo := by
    by_contra h0
    have he0 : epsLo = 0 := Nat.eq_zero_of_not_pos h0
    have hi2_lt : evalBoxI2 nMin isFixedN hasB1Hi b1Lo b1Hi b3m1Hi tau2Hi u0S epsLo <
        fpScale * 10000 :=
      lt_of_le_of_lt (le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
        (Nat.le_add_right _ _)) heval
    rw [he0, evalBoxI2_eq_of_epsLo_zero] at hi2_lt
    exact lt_irrefl _ hi2_lt
  have hepsLo : sc epsLo ≤ ε := by
    rw [← hε_eq]
    have h1 : sc tauLo / (1 + sc lamHi) ≤ τ / (1 + lam) :=
      div_le_div₀ hτ_pos.le htauLo_le (by linarith only [hlam_pos]) (by linarith only [hlamHi_ge])
    have hpos : 0 < fpScale + lamHi := Nat.add_pos_left (by decide) _
    refine (divLo_le tauLo hpos).trans ?_
    rw [sc_add, sc_fpScale]; exact h1
  have htu0_pos : 0 < mulLo u0S tu0Lo := by
    by_contra h0
    have he0 : mulLo u0S tu0Lo = 0 := Nat.eq_zero_of_not_pos h0
    have hi4_lt : evalBoxI4 lamHi u0S tu0Lo < fpScale * 10000 :=
      lt_of_le_of_lt (Nat.le_add_left _ _) heval
    rw [evalBoxI4_eq_of_den_zero he0] at hi4_lt
    exact lt_irrefl _ hi4_lt
  have hinvB3Sn : 1 / (β3 * Real.sqrt (n : ℝ)) ≤ sc invB3SnHi := by
    have hdiv_sn : 1 / (β3 * Real.sqrt (n : ℝ)) ≤ sc (divHi lamHi snLo) := by
      by_cases hsn0 : snLo = 0
      · rw [hsn0, divHi_zero]
        have h1 : 1 / (β3 * Real.sqrt (n : ℝ)) ≤ 1 := by
          rw [div_le_one (mul_pos hβ3_pos hsqn_pos)]
          have hsqn_ge1 : 1 ≤ Real.sqrt (n : ℝ) :=
            Real.le_sqrt_of_sq_le (by rw [one_pow]; exact_mod_cast Nat.succ_le_of_lt hn_pos)
          exact one_le_mul_of_one_le_of_one_le hβ3 hsqn_ge1
        exact h1.trans (by rw [sc_eq_div, fpScale_eq]; norm_num)
      · have hsn_pos := Nat.pos_of_ne_zero hsn0
        rw [show 1 / (β3 * Real.sqrt (n : ℝ)) = lam / Real.sqrt (n : ℝ) by dsimp [lam]; ring]
        exact (div_le_div₀ (sc_nonneg lamHi) hlamHi_ge (sc_pos hsn_pos) hsnLo).trans
          (le_divHi lamHi hsn_pos)
    dsimp only [invB3SnHi]
    split_ifs with hfix
    · exact hdiv_sn
    · rw [sc_min]
      refine le_min hdiv_sn ?_
      have h1 : 1 / (β3 * Real.sqrt (n : ℝ)) = lam ^ 2 * τ / (1 + lam) := by
        dsimp [lam, τ]; field_simp [hβ3_pos.ne', hsqn_pos.ne']
      have hlam2 : lam ^ 2 ≤ sc (mulHi lamHi lamHi) :=
        (pow_le_pow_left₀ hlam_pos.le hlamHi_ge 2).trans (by simpa [sq] using le_mulHi lamHi lamHi)
      have hnum : lam ^ 2 * τ ≤ sc (mulHi (mulHi lamHi lamHi) tauHi) :=
        (mul_le_mul hlam2 htauHi_ge hτ_pos.le (sc_nonneg _)).trans (le_mulHi _ _)
      have hpos : 0 < fpScale + lamLo := Nat.add_pos_left (by decide) _
      have hden : sc (fpScale + lamLo) ≤ 1 + lam := by
        rw [sc_add, sc_fpScale]; linarith only [hlamLo_le]
      rw [h1]
      exact (div_le_div₀ (sc_nonneg _) hnum (sc_pos hpos) hden).trans (le_divHi _ hpos)
  have hradFac : Real.sqrt (β3 - 1) * Real.sqrt (2 * β3 + 1) / β3 ≤ sc radFacHi := by
    have hsq : (Real.sqrt (β3 - 1) * Real.sqrt (2 * β3 + 1) / β3) ^ 2 = (1 - lam) * (2 + lam) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by linarith only [hβ3]),
        Real.sq_sqrt (by linarith only [hβ3])]
      dsimp [lam]; field_simp [hβ3_pos.ne']
    have hle : (1 - lam) * (2 + lam) ≤ sc (mulHi (fpScale - lamLo) (2 * fpScale + lamHi)) := by
      have h1 : 1 - lam ≤ sc (fpScale - lamLo) := by
        rw [sc_sub (hlamLe.trans hlamHi), sc_fpScale]; linarith only [hlamLo_le]
      have h2 : 2 + lam ≤ sc (2 * fpScale + lamHi) := by
        rw [show 2 * fpScale + lamHi = fpScale + fpScale + lamHi by rw [two_mul],
          sc_add, sc_add, sc_fpScale]
        linarith only [hlamHi_ge]
      exact (mul_le_mul h1 h2 (by positivity) (sc_nonneg _)).trans (le_mulHi _ _)
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (β3 - 1) * Real.sqrt (2 * β3 + 1) / β3),
      hsq]
    exact sqrt_le_fastSqrtHi hle
  have hagLo : sc agLo ≤ ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
    rw [sc_eq_div_fpScale]
    have h1 : (((nMin - 1) * fpScale) / (2 * nMin) : ℕ) * (2 * nMin) ≤ (nMin - 1) * fpScale :=
      Nat.div_mul_le_self _ _
    have h1R : ((((nMin - 1) * fpScale) / (2 * nMin) : ℕ) : ℝ) * (2 * (nMin : ℝ)) ≤
        ((nMin : ℝ) - 1) * (fpScale : ℝ) := by
      have hm : ((nMin - 1 : ℕ) : ℝ) = (nMin : ℝ) - 1 := by
        rw [Nat.cast_sub hnMin, Nat.cast_one]
      exact (by exact_mod_cast h1 : ((((nMin - 1) * fpScale) / (2 * nMin) : ℕ) : ℝ) *
        (2 * (nMin : ℝ)) ≤ ((nMin - 1 : ℕ) : ℝ) * (fpScale : ℝ)).trans_eq (by rw [hm])
    have hnMin_pos : (0 : ℝ) < (nMin : ℝ) := by exact_mod_cast hnMin
    have h2 : ((nMin : ℝ) - 1) / (2 * (nMin : ℝ)) ≤ ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmn : (nMin : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      nlinarith only [hmn, hnMin_pos, hnR_pos]
    have h3 : ((((nMin - 1) * fpScale) / (2 * nMin) : ℕ) : ℝ) / (fpScale : ℝ) ≤
        ((nMin : ℝ) - 1) / (2 * (nMin : ℝ)) := by
      rw [div_le_div_iff₀ fpScale_pos (by positivity)]; exact h1R
    exact h3.trans h2
  have htEnd_ge : T * sc u0S ≤ sc tEnd :=
    (mul_le_mul htHi_ge le_rfl (sc_pos hu0Pos).le (sc_nonneg tHi)).trans (le_mulHi tHi u0S)
  have hI13 := evalBoxI13_sound hnMin hn hint hmean hvar hν_int hcf rfl rfl rfl hT_pos hu0Pos
    hu0S_lt htauHi_ge htLo_le htHi_ge hsnLo hsnHi (fun h ↦ hb1Hi (by simp [hasB1Hi, h]))
    (fun h ↦ hb3m1 (by simp [hasB1Hi, h])) hepsHi hinvB3Sn hradFac hagLo htEnd_ge
  have hI3_bd : ∫ u in Set.Ioo 0 (sc u0S),
      ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ *
        Real.exp (-((T * u) ^ 2 / 2)) ≤
      sc (mulHi (mulHi (fpScale + lamHi) invTwoPiHi)
        (evalBoxI13 nMin isFixedN tauHi u0S tLo tHi snLo snHi b1Hi b3m1Hi epsHi invB3SnHi radFacHi
          agLo tEnd).2) * ε := by
    have h1T : 1 / T = (1 + lam) / (2 * Real.pi) * ε := by
      dsimp [T]; rw [← hε_eq]; field_simp [hτ_pos.ne', (by positivity : (1 + lam) ≠ 0)]
    have hcoeff : (1 + lam) / (2 * Real.pi) ≤ sc (mulHi (fpScale + lamHi) invTwoPiHi) := by
      have h1 : 1 + lam ≤ sc (fpScale + lamHi) := by
        rw [sc_add, sc_fpScale]; exact add_le_add le_rfl hlamHi_ge
      rw [div_eq_mul_one_div]
      exact (mul_le_mul h1 inv_twoPi_lt_invTwoPiHi.le (by positivity) (sc_nonneg _)).trans
        (le_mulHi _ _)
    refine hI13.2.trans ?_
    rw [h1T, mul_assoc, mul_comm ε, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul hcoeff le_rfl (sc_nonneg _) (sc_nonneg _)).trans (le_mulHi _ _)) hε_pos.le
  have hI2_bd := evalBoxI2_sound hnMin hn hint hmean hvar hcf rfl rfl hτ_pos hε_pos htau2
    hb1Lo hb1Lo_pos hb1Hi hb3m1 hu0Pos hu0Le hepsLo_pos hepsLo
  have hI4_bd := evalBoxI4_sound hτ_pos hT_pos hε_pos hlam_pos rfl hε_eq htauHi_pos htauHi_ge
    hlamHi_ge hu0Pos htu0_pos
  have hpraw := abs_cdf_sub_cdf_gaussianReal_le_prawitz_split hν_int hT_pos hu₀_Ioc x
  have hsum4 := add_le_add (add_le_add (add_le_add hI13.1 hI2_bd) hI3_bd) hI4_bd
  refine hpraw.trans (hsum4.trans_eq ?_)
  rw [sc_eq_div_fpScale, sc_eq_div_fpScale, sc_eq_div_fpScale, sc_eq_div_fpScale]
  push_cast; ring

/-- **1D tree soundness theorem**: if `checkTree1D n lLo lHi tree = true` for a fixed sample
size `1 ≤ n`, and `λ = 1 / β₃` lies in `[lLo / fpScale, lHi / fpScale]`, then for all `x : ℝ`,
`|cdf ν x - cdf (gaussianReal 0 1) x| ≤ (4748 / 10000) * (β₃ / √n)`. -/
theorem abs_cdf_sub_cdf_gaussianReal_le_of_checkTree1D
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n lLo lHi : ℕ} {tree : Tree1D}
    (hn : 1 ≤ n)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (hν_int : Integrable (fun y : ℝ ↦ |y|) ν)
    (hcf : ∀ t : ℝ, charFun ν t = (charFun μ (t / Real.sqrt (n : ℝ))) ^ n)
    (hlam : (lLo : ℝ) / fpScale ≤ 1 / (∫ x : ℝ, |x| ^ 3 ∂μ) ∧
      1 / (∫ x : ℝ, |x| ^ 3 ∂μ) ≤ (lHi : ℝ) / fpScale)
    (hcheck : checkTree1D n lLo lHi tree = true)
    (x : ℝ) :
    |cdf ν x - cdf (gaussianReal 0 1) x| ≤
      (4748 / 10000 : ℝ) * ((∫ y : ℝ, |y| ^ 3 ∂μ) / Real.sqrt (n : ℝ)) := by
  induction tree generalizing lLo lHi with
  | leaf u0 =>
    simp only [checkTree1D, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨⟨⟨hlPos, hlLe⟩, hlHi⟩, hu0Pos⟩, hu0Le⟩, ⟨hmulLoPos, htLoPos⟩, heval⟩
    set β3 := ∫ y : ℝ, |y| ^ 3 ∂μ
    have hlam_sc : sc lLo ≤ 1 / β3 ∧ 1 / β3 ≤ sc lHi :=
      ⟨(sc_eq_div_fpScale lLo).symm ▸ hlam.1, (sc_eq_div_fpScale lHi).symm ▸ hlam.2⟩
    have hβ3_pos : 0 < β3 := by linarith [one_le_integral_abs_cube hint hvar]
    have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
    set snLo := fastSqrtLo (n * fpScale); set snHi := fastSqrtHi (n * fpScale)
    set tLo := divLo (fpScale + lHi) (mulHi lHi snHi)
    set tHi := divHi (fpScale + lLo) (mulLo lLo snLo)
    have hsnLo : sc snLo ≤ Real.sqrt (n : ℝ) := by
      refine fastSqrtLo_le_sqrt ?_
      rw [sc_eq_div_fpScale]; push_cast; field_simp [fpScale_pos.ne']; rfl
    have hsnHi : Real.sqrt (n : ℝ) ≤ sc snHi := by
      refine sqrt_le_fastSqrtHi ?_
      rw [sc_eq_div_fpScale]; push_cast; field_simp [fpScale_pos.ne']; rfl
    have hlHi_pos : 0 < lHi := lt_of_lt_of_le hlPos hlLe
    have hmul_hi_pos : 0 < mulHi lHi snHi := by
      have hpos : 0 < sc lHi * sc snHi := mul_pos (sc_pos hlHi_pos) (hsqn_pos.trans_le hsnHi)
      have hle : sc lHi * sc snHi ≤ sc (mulHi lHi snHi) := le_mulHi lHi snHi
      by_contra h0; simp only [Nat.eq_zero_of_not_pos h0, sc_zero] at hpos hle; linarith
    have hτ_eq : (β3 + 1) / Real.sqrt (n : ℝ) =
        (1 + (1 / β3)) / ((1 / β3) * Real.sqrt (n : ℝ)) := by
      field_simp [hβ3_pos.ne', hsqn_pos.ne']
    have htauLo : sc tLo ≤ (β3 + 1) / Real.sqrt (n : ℝ) := by
      rw [hτ_eq]
      have hmono : (1 + sc lHi) / (sc lHi * sc snHi) ≤
          (1 + 1 / β3) / (1 / β3 * Real.sqrt (n : ℝ)) := by
        rw [div_le_div_iff₀ (mul_pos (sc_pos hlHi_pos) (hsqn_pos.trans_le hsnHi)) (by positivity)]
        have h1 : (1 + sc lHi) * (1 / β3 * Real.sqrt (n : ℝ)) =
            (1 / β3 + sc lHi * (1 / β3)) * Real.sqrt (n : ℝ) := by ring
        have h2 : (1 + 1 / β3) * (sc lHi * sc snHi) =
            (sc lHi + sc lHi * (1 / β3)) * sc snHi := by ring
        rw [h1, h2]
        exact mul_le_mul (by linarith [hlam_sc.2]) hsnHi hsqn_pos.le
          (add_nonneg (sc_nonneg lHi) (mul_nonneg (sc_nonneg lHi) (by positivity)))
      refine (divLo_le (fpScale + lHi) hmul_hi_pos).trans ?_
      rw [sc_add, sc_fpScale]
      exact (div_le_div_of_nonneg_left (by linarith [sc_nonneg lHi])
        (mul_pos (sc_pos hlHi_pos) (hsqn_pos.trans_le hsnHi)) (le_mulHi lHi snHi)).trans hmono
    have hsnLo_pos : 0 < sc snLo := by
      have hpos : 0 < sc (mulLo lLo snLo) := sc_pos hmulLoPos
      have hle : sc (mulLo lLo snLo) ≤ sc lLo * sc snLo := mulLo_le lLo snLo
      by_contra h0; push Not at h0
      have : sc snLo = 0 := le_antisymm h0 (sc_nonneg _)
      rw [this, mul_zero] at hle; linarith
    have htauHi : (β3 + 1) / Real.sqrt (n : ℝ) ≤ sc tHi := by
      rw [hτ_eq]
      have hmono : (1 + 1 / β3) / (1 / β3 * Real.sqrt (n : ℝ)) ≤
          (1 + sc lLo) / (sc lLo * sc snLo) := by
        rw [div_le_div_iff₀ (by positivity) (mul_pos (sc_pos hlPos) hsnLo_pos)]
        have h1 : (1 + 1 / β3) * (sc lLo * sc snLo) =
            (sc lLo + sc lLo * (1 / β3)) * sc snLo := by ring
        have h2 : (1 + sc lLo) * (1 / β3 * Real.sqrt (n : ℝ)) =
            (1 / β3 + sc lLo * (1 / β3)) * Real.sqrt (n : ℝ) := by ring
        rw [h1, h2]
        exact mul_le_mul (by linarith [hlam_sc.1]) hsnLo hsnLo_pos.le
          (add_nonneg (by positivity) (mul_nonneg (sc_nonneg lLo) (by positivity)))
      refine hmono.trans ?_
      have hden : sc (mulLo lLo snLo) ≤ sc lLo * sc snLo := mulLo_le lLo snLo
      have hdiv : (1 + sc lLo) / (sc lLo * sc snLo) ≤
          sc (fpScale + lLo) / sc (mulLo lLo snLo) := by
        rw [sc_add, sc_fpScale]
        exact div_le_div_of_nonneg_left (by linarith [sc_nonneg lLo]) (sc_pos hmulLoPos) hden
      exact hdiv.trans (le_divHi (fpScale + lLo) hmulLoPos)
    have htLe : tLo ≤ tHi := by
      have hsc : sc tLo ≤ sc tHi := htauLo.trans htauHi
      exact Nat.le_of_not_lt fun hlt ↦ absurd (sc_lt hlt) (not_lt.mpr hsc)
    have hev_lt : evalBox n true tLo tHi lLo lHi u0 < fpScale * 10000 := by
      have : (474800 : ℕ) < fpScale * 10000 := by rw [fpScale_eq]; norm_num
      omega
    have hbd := abs_cdf_sub_cdf_gaussianReal_le_of_evalBox (isFixedN := true) hn (by simp) htLoPos
      htLe hlLe hlHi hu0Pos hu0Le (fun _ ↦ hlPos) hint hmean hvar hν_int hcf
      ⟨(sc_eq_div_fpScale tLo) ▸ htauLo, (sc_eq_div_fpScale tHi) ▸ htauHi⟩ hlam hev_lt x
    have h4748 : ((evalBox n true tLo tHi lLo lHi u0 : ℝ) / fpScale) ≤ 4748 / 10000 := by
      have : (evalBox n true tLo tHi lLo lHi u0 : ℝ) ≤ 474800 := by exact_mod_cast heval
      rw [div_le_iff₀ fpScale_pos, fpScale_eq]; norm_num; linarith
    have hβ3_nn : 0 ≤ (∫ y : ℝ, |y| ^ 3 ∂μ) / Real.sqrt (n : ℝ) :=
      div_nonneg (integral_nonneg fun _ ↦ by positivity) (Real.sqrt_nonneg _)
    exact hbd.trans (mul_le_mul_of_nonneg_right h4748 hβ3_nn)
  | split mid l r ihl ihr =>
    simp only [checkTree1D, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨_, _⟩, hcl⟩, hcr⟩
    rcases le_total (1 / ∫ x : ℝ, |x| ^ 3 ∂μ) ((mid : ℝ) / fpScale) with hmid | hmid
    · exact ihl ⟨hlam.1, hmid⟩ hcl
    · exact ihr ⟨hmid, hlam.2⟩ hcr

/-- **2D tree soundness theorem**: if `checkTree2D nMin tLo tHi lLo lHi tree = true` for
`1 ≤ nMin`, `nMin ≤ n`, `τ ∈ [tLo/S, tHi/S]`, `λ ∈ [lLo/S, lHi/S]`, and `β₃ / √n < 114 / 100`,
then for all `x : ℝ`, `|cdf ν x - cdf (gaussianReal 0 1) x| ≤ (4748 / 10000) * (β₃ / √n)`. -/
theorem abs_cdf_sub_cdf_gaussianReal_le_of_checkTree2D
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {nMin n tLo tHi lLo lHi : ℕ} {tree : Tree2D}
    (hnMin : 1 ≤ nMin) (hn : nMin ≤ n)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (hν_int : Integrable (fun y : ℝ ↦ |y|) ν)
    (hcf : ∀ t : ℝ, charFun ν t = (charFun μ (t / Real.sqrt (n : ℝ))) ^ n)
    (hε : (∫ x : ℝ, |x| ^ 3 ∂μ) / Real.sqrt (n : ℝ) < 114 / 100)
    (htau : (tLo : ℝ) / fpScale ≤ ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ) ∧
      ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ) ≤ (tHi : ℝ) / fpScale)
    (hlam : (lLo : ℝ) / fpScale ≤ 1 / (∫ x : ℝ, |x| ^ 3 ∂μ) ∧
      1 / (∫ x : ℝ, |x| ^ 3 ∂μ) ≤ (lHi : ℝ) / fpScale)
    (hcheck : checkTree2D nMin tLo tHi lLo lHi tree = true)
    (x : ℝ) :
    |cdf ν x - cdf (gaussianReal 0 1) x| ≤
      (4748 / 10000 : ℝ) * ((∫ y : ℝ, |y| ^ 3 ∂μ) / Real.sqrt (n : ℝ)) := by
  induction tree generalizing tLo tHi lLo lHi with
  | cantelli =>
    simp only [checkTree2D, decide_eq_true_eq] at hcheck
    set β3 := ∫ y : ℝ, |y| ^ 3 ∂μ
    have htau_sc : sc tLo ≤ (β3 + 1) / Real.sqrt (n : ℝ) := (sc_eq_div_fpScale tLo).symm ▸ htau.1
    have hlam_sc : 1 / β3 ≤ sc lHi := (sc_eq_div_fpScale lHi).symm ▸ hlam.2
    have hβ3_pos : 0 < β3 := by linarith [one_le_integral_abs_cube hint hvar]
    have hn_pos : 0 < n := hnMin.trans hn
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn_pos)
    have hl_pos : 0 < fpScale + lHi := Nat.add_pos_left (by decide) _
    have h114 : (114 / 100 : ℝ) ≤ β3 / Real.sqrt (n : ℝ) := by
      have h1 : sc 1140000 ≤ sc (divLo tLo (fpScale + lHi)) := sc_mono hcheck
      have h2 : sc (divLo tLo (fpScale + lHi)) ≤ sc tLo / sc (fpScale + lHi) :=
        divLo_le tLo hl_pos
      have h3 : sc tLo / sc (fpScale + lHi) ≤ ((β3 + 1) / Real.sqrt (n : ℝ)) / (1 + 1 / β3) :=
        div_le_div₀ (by positivity) htau_sc (by positivity)
          (by rw [sc_add, sc_fpScale]; linarith)
      have h4 : ((β3 + 1) / Real.sqrt (n : ℝ)) / (1 + 1 / β3) = β3 / Real.sqrt (n : ℝ) := by
        field_simp [hβ3_pos.ne', hsqn_pos.ne']
      have h114_eq : sc 1140000 = 114 / 100 := by rw [sc_eq_div]; norm_num
      linarith
    exact absurd h114 (not_le.mpr hε)
  | leaf u0 =>
    simp only [checkTree2D, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨⟨⟨⟨htLoPos, htLe⟩, hlLe⟩, hlHi⟩, hu0Pos⟩, hu0Le⟩, heval⟩
    have hev_lt : evalBox nMin false tLo tHi lLo lHi u0 < fpScale * 10000 := by
      have : (474800 : ℕ) < fpScale * 10000 := by rw [fpScale_eq]; norm_num
      omega
    have hbd := abs_cdf_sub_cdf_gaussianReal_le_of_evalBox (isFixedN := false) hnMin hn htLoPos
      htLe hlLe hlHi hu0Pos hu0Le (by simp) hint hmean hvar hν_int hcf htau hlam hev_lt x
    have h4748 : ((evalBox nMin false tLo tHi lLo lHi u0 : ℝ) / fpScale) ≤ 4748 / 10000 := by
      have : (evalBox nMin false tLo tHi lLo lHi u0 : ℝ) ≤ 474800 := by exact_mod_cast heval
      rw [div_le_iff₀ fpScale_pos, fpScale_eq]; norm_num; linarith
    have hβ3_nn : 0 ≤ (∫ y : ℝ, |y| ^ 3 ∂μ) / Real.sqrt (n : ℝ) :=
      div_nonneg (integral_nonneg fun _ ↦ by positivity) (Real.sqrt_nonneg _)
    exact hbd.trans (mul_le_mul_of_nonneg_right h4748 hβ3_nn)
  | splitTau mid l r ihl ihr =>
    simp only [checkTree2D, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨_, _⟩, hcl⟩, hcr⟩
    rcases le_total (((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ)) ((mid : ℝ) / fpScale) with
      hmid | hmid
    · exact ihl ⟨htau.1, hmid⟩ hlam hcl
    · exact ihr ⟨hmid, htau.2⟩ hlam hcr
  | splitLam mid l r ihl ihr =>
    simp only [checkTree2D, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with ⟨⟨⟨_, _⟩, hcl⟩, hcr⟩
    rcases le_total (1 / ∫ x : ℝ, |x| ^ 3 ∂μ) ((mid : ℝ) / fpScale) with hmid | hmid
    · exact ihl htau ⟨hlam.1, hmid⟩ hcl
    · exact ihr htau ⟨hmid, hlam.2⟩ hcr

end PaperLib.Probability.CentralLimitTheorem.BerryEsseen
