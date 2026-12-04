module

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Leshno–Lin–Pinkus–Schocken Non-Polynomial Universal Approximation

Establishes the Leshno–Lin–Pinkus–Schocken (1993) compact universal approximation theorem under
standard Lean axioms for shallow ridge networks (`ShallowNetwork.Params`,
`ShallowNetwork.eval`) with continuous non-polynomial activations satisfying a global linear growth
bound, together with specializations to slope-restricted activations on `[α, β]` (`0 ≤ α ≤ β`),
`Real.relu`, multi-output and shared-hidden-layer stacked networks, and an affine sharpness
obstruction.

## Main declarations

* `Real.IsNonpolynomial`, `Real.isNonpolynomial_def`, `Real.isNonpolynomial_iff`: non-polynomial
  predicate on scalar activations `σ : ℝ → ℝ`.
* `Real.IsSlopeRestricted`, `Real.isSlopeRestricted_def`, `Real.isSlopeRestricted_iff`,
  `Real.IsSlopeRestricted.monotone`, `Real.IsSlopeRestricted.lipschitzWith`,
  `Real.IsSlopeRestricted.continuous`, `Real.IsSlopeRestricted.abs_le_linearGrowth`: sector/slope
  restriction on `[α, β]`, Lipschitz regularity, and linear growth.
* `Real.isNonpolynomial_relu`, `Real.isSlopeRestricted_relu`: non-polynomiality and `[0, 1]`
  slope restriction of `Real.relu`.
* `Real.exists_smooth_mollification_nonpoly_of_linearGrowth`: smooth compactly supported bump
  mollification producing a `C^∞` activation with everywhere-nonvanishing derivative orders and
  uniform Riemann-sum translate approximation on compact intervals.
* `ShallowNetwork.exists_eval_sub_lt_of_linearGrowth`,
  `ShallowNetwork.exists_eval_sub_lt_of_isSlopeRestricted`,
  `ShallowNetwork.exists_eval_relu_sub_lt`: single-output compact uniform density for linear-growth,
  slope-restricted, and `Real.relu` shallow networks.
* `ShallowNetwork.exists_multi_eval_sub_lt_of_linearGrowth`,
  `ShallowNetwork.exists_multi_eval_sub_lt_of_isSlopeRestricted`,
  `ShallowNetwork.exists_stacked_eval_sub_lt_of_linearGrowth`,
  `ShallowNetwork.exists_stacked_eval_sub_lt_of_isSlopeRestricted`: multi-output Euclidean-norm
  density for parallel width-equalized shallow networks and shared-hidden-layer stacked networks.
* `ShallowNetwork.witness_affine_not_dense`: sharpness obstruction showing affine activations are
  not uniformly dense on the unit closed ball in `EuclideanSpace ℝ (Fin 1)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution InnerProductSpace Interval NNReal Real

/-! ### Section 1: Non-polynomial and slope-restricted activations -/

namespace Real

/-- A scalar activation `σ : ℝ → ℝ` is **non-polynomial** if it does not agree everywhere on `ℝ`
with the evaluation of any univariate real polynomial. -/
@[expose]
def IsNonpolynomial (σ : ℝ → ℝ) : Prop :=
  ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ, σ t = P.eval t

/-- Definitional equation for `Real.IsNonpolynomial`. -/
theorem isNonpolynomial_def (σ : ℝ → ℝ) :
    IsNonpolynomial σ ↔ ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ, σ t = P.eval t := Iff.rfl

/-- Unfolding characterization of `Real.IsNonpolynomial`. -/
theorem isNonpolynomial_iff {σ : ℝ → ℝ} :
    IsNonpolynomial σ ↔ ¬ ∃ P : Polynomial ℝ, ∀ t : ℝ, σ t = P.eval t := Iff.rfl

/-- A scalar activation `σ : ℝ → ℝ` is **slope-restricted** on `[α, β]` if every secant slope
`(σ y - σ x) / (y - x)` for `x < y` lies in `[α, β]`. -/
@[expose]
def IsSlopeRestricted (σ : ℝ → ℝ) (α β : ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, x < y → α * (y - x) ≤ σ y - σ x ∧ σ y - σ x ≤ β * (y - x)

/-- Definitional equation for `Real.IsSlopeRestricted`. -/
theorem isSlopeRestricted_def (σ : ℝ → ℝ) (α β : ℝ) :
    IsSlopeRestricted σ α β ↔
      ∀ ⦃x y : ℝ⦄, x < y → α * (y - x) ≤ σ y - σ x ∧ σ y - σ x ≤ β * (y - x) := Iff.rfl

/-- Unfolding characterization of `Real.IsSlopeRestricted`. -/
theorem isSlopeRestricted_iff {σ : ℝ → ℝ} {α β : ℝ} :
    IsSlopeRestricted σ α β ↔
      ∀ ⦃x y : ℝ⦄, x < y → α * (y - x) ≤ σ y - σ x ∧ σ y - σ x ≤ β * (y - x) := Iff.rfl

namespace IsSlopeRestricted

private lemma le_of_le {σ : ℝ → ℝ} {α β : ℝ} (hσ : IsSlopeRestricted σ α β)
    {x y : ℝ} (hxy : x ≤ y) : α * (y - x) ≤ σ y - σ x ∧ σ y - σ x ≤ β * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · exact hσ hlt

/-- A slope-restricted activation with nonnegative lower slope `0 ≤ α` is monotone. -/
theorem monotone {σ : ℝ → ℝ} {α β : ℝ} (hσ : IsSlopeRestricted σ α β) (hα : 0 ≤ α) :
    Monotone σ := by
  intro x y hxy
  have h1 := (hσ.le_of_le hxy).1
  have h2 : 0 ≤ α * (y - x) := mul_nonneg hα (sub_nonneg.mpr hxy)
  linarith

/-- A slope-restricted activation with `0 ≤ α ≤ β` is `β`-Lipschitz. -/
theorem lipschitzWith {σ : ℝ → ℝ} {α β : ℝ} (hσ : IsSlopeRestricted σ α β)
    (hα : 0 ≤ α) (hβ : α ≤ β) : LipschitzWith ⟨β, hα.trans hβ⟩ σ := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  change |σ x - σ y| ≤ β * |x - y|
  rcases le_total x y with hxy | hyx
  · obtain ⟨hlo, hhi⟩ := hσ.le_of_le hxy
    have hnn : 0 ≤ σ y - σ x := le_trans (mul_nonneg hα (sub_nonneg.mpr hxy)) hlo
    rw [abs_sub_comm (σ x) (σ y), abs_of_nonneg hnn, abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hhi
  · obtain ⟨hlo, hhi⟩ := hσ.le_of_le hyx
    have hnn : 0 ≤ σ x - σ y := le_trans (mul_nonneg hα (sub_nonneg.mpr hyx)) hlo
    rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hhi

private lemma abs_sub_le_max_abs {σ : ℝ → ℝ} {α β : ℝ} (hσ : IsSlopeRestricted σ α β)
    (x y : ℝ) : |σ x - σ y| ≤ max |α| |β| * |x - y| := by
  have hB : 0 ≤ max |α| |β| := le_max_of_le_left (abs_nonneg α)
  have hαB : -max |α| |β| ≤ α :=
    neg_le.mp ((neg_le_abs α).trans (le_max_left |α| |β|))
  have hβB : β ≤ max |α| |β| := (le_abs_self β).trans (le_max_right |α| |β|)
  rcases le_total x y with hxy | hyx
  · obtain ⟨hlo, hhi⟩ := hσ.le_of_le hxy
    have hd : 0 ≤ y - x := sub_nonneg.mpr hxy
    rw [abs_sub_comm (σ x) (σ y), abs_sub_comm x y, abs_of_nonneg hd]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · obtain ⟨hlo, hhi⟩ := hσ.le_of_le hyx
    have hd : 0 ≤ x - y := sub_nonneg.mpr hyx
    rw [abs_of_nonneg hd]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Every slope-restricted activation is continuous on `ℝ`. -/
theorem continuous {σ : ℝ → ℝ} {α β : ℝ} (hσ : IsSlopeRestricted σ α β) : Continuous σ := by
  let L : ℝ≥0 := ⟨max |α| |β|, le_max_of_le_left (abs_nonneg α)⟩
  have hlip : LipschitzWith L σ :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      exact hσ.abs_sub_le_max_abs x y
  exact hlip.continuous

/-- Every slope-restricted activation satisfies a global linear growth bound
`|σ t| ≤ A + B * |t|` with `0 ≤ A` and `0 ≤ B`. -/
theorem abs_le_linearGrowth {σ : ℝ → ℝ} {α β : ℝ} (hσ : IsSlopeRestricted σ α β) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t : ℝ, |σ t| ≤ A + B * |t| := by
  refine ⟨|σ 0|, max |α| |β|, abs_nonneg (σ 0), le_max_of_le_left (abs_nonneg α), fun t ↦ ?_⟩
  have h1 : |σ t - σ 0| ≤ max |α| |β| * |t| := by
    simpa [sub_zero] using hσ.abs_sub_le_max_abs t 0
  calc |σ t| = |(σ t - σ 0) + σ 0| := by ring_nf
    _ ≤ |σ t - σ 0| + |σ 0| := abs_add_le _ _
    _ ≤ |σ 0| + max |α| |β| * |t| := by linarith

end IsSlopeRestricted

/-- `Real.relu` is slope-restricted on `[0, 1]`. -/
theorem isSlopeRestricted_relu : IsSlopeRestricted relu 0 1 := by
  intro x y hxy
  rw [relu_def, relu_def]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]; constructor <;> linarith
  · linarith
  · rw [max_eq_left hx, max_eq_right hy]; constructor <;> linarith
  · rw [max_eq_left hx, max_eq_left hy]; constructor <;> linarith

/-- `Real.relu` is non-polynomial on `ℝ`. -/
theorem isNonpolynomial_relu : IsNonpolynomial relu := by
  rintro ⟨P, hP⟩
  have hzero : P = 0 := by
    by_contra hne
    let S : Finset ℝ :=
      (Finset.range (P.natDegree + 1)).image (fun n : ℕ ↦ -(n : ℝ))
    have hinj : Function.Injective (fun n : ℕ ↦ -(n : ℝ)) :=
      fun a b hab ↦ Nat.cast_injective (neg_inj.mp hab)
    have hcard : S.card = P.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hsub : S ⊆ P.roots.toFinset := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨n, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, ← hP]
      exact relu_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg n))
    have hle : S.card ≤ P.natDegree :=
      (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))
    omega
  have h1 := hP 1
  rw [hzero, Polynomial.eval_zero, relu_of_nonneg zero_le_one] at h1
  exact one_ne_zero h1

/-! ### Section 2: Smooth mollification of continuous non-polynomial activations -/

private lemma abs_bump_convolution_le_linearGrowth (b : ContDiffBump (0 : ℝ))
    {σ : ℝ → ℝ} (hσ : Continuous σ) {A B : ℝ} (hB : 0 ≤ B)
    (hlin : ∀ t : ℝ, |σ t| ≤ A + B * |t|) (t : ℝ) :
    |(b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] σ) t| ≤
      (A + B * b.rOut) + B * |t| := by
  let φ : ℝ → ℝ := b.normed volume
  have hconv : ConvolutionExistsAt φ σ t (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    (b.hasCompactSupport_normed (μ := volume)).convolutionExists_left_of_continuous_right
      (ContinuousLinearMap.lsmul ℝ ℝ) b.integrable_normed.locallyIntegrable hσ t
  let C : ℝ := (A + B * b.rOut) + B * |t|
  have hint2 : Integrable (fun x ↦ φ x * C) volume := b.integrable_normed.mul_const C
  have hpt : ∀ x : ℝ, ‖φ x * σ (t - x)‖ ≤ φ x * C := fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (b.nonneg_normed x)]
    by_cases hx : x ∈ ball (0 : ℝ) b.rOut
    · rw [mem_ball_zero_iff, Real.norm_eq_abs] at hx
      have hσt : |σ (t - x)| ≤ C := by
        calc |σ (t - x)| ≤ A + B * |t - x| := hlin (t - x)
          _ ≤ A + B * (|t| + |x|) := by gcongr; exact abs_sub t x
          _ ≤ A + B * (|t| + b.rOut) := by gcongr
          _ = C := by ring
      exact mul_le_mul_of_nonneg_left hσt (b.nonneg_normed x)
    · have hφ0 : φ x = 0 := Function.notMem_support.mp (by rw [b.support_normed_eq]; exact hx)
      change φ x * |σ (t - x)| ≤ φ x * C
      simp [hφ0]
  calc |(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] σ) t|
      = ‖∫ x, φ x * σ (t - x) ∂volume‖ := by
        simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∫ x, φ x * C ∂volume := norm_integral_le_of_norm_le hint2 (Eventually.of_forall hpt)
    _ = (∫ x, φ x ∂volume) * C := integral_mul_const C φ
    _ = C := by rw [b.integral_normed, one_mul]

private lemma eq_poly_of_iteratedDeriv_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {m : ℕ} (hm : ∀ t : ℝ, iteratedDeriv m f t = 0) :
    ∃ P : Polynomial ℝ, ∀ t : ℝ, f t = P.eval t := by
  cases m with
  | zero =>
    refine ⟨0, fun t ↦ ?_⟩
    simpa [iteratedDeriv_zero] using hm t
  | succ n =>
    let P : Polynomial ℝ := ∑ i ∈ Finset.range (n + 1),
      Polynomial.C ((i.factorial : ℝ)⁻¹ * iteratedDeriv i f 0) * Polynomial.X ^ i
    refine ⟨P, fun t ↦ ?_⟩
    have hev : P.eval t = ∑ i ∈ Finset.range (n + 1),
        (i.factorial : ℝ)⁻¹ * iteratedDeriv i f 0 * t ^ i := by
      change Polynomial.evalRingHom t P = _
      simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X]
    rw [hev]
    rcases eq_or_ne (0 : ℝ) t with rfl | ht
    · rw [Finset.sum_eq_single 0 (fun _ _ hi ↦ by simp [zero_pow hi])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0)]
      simp [iteratedDeriv_zero]
    · have hf_on : ContDiffOn ℝ (n + 1 : ℕ) f (uIcc 0 t) :=
        (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
      obtain ⟨x', _, hx'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv ht hf_on
      rw [hm x', zero_mul, zero_div, sub_eq_zero, taylor_within_apply] at hx'
      rw [hx']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfi : ContDiffAt ℝ i f 0 :=
        (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht) hfi left_mem_uIcc]
      simp [smul_eq_mul]
      ring

private lemma midpoint_eq_of_poly_abs_le_linearGrowth {P : Polynomial ℝ} {C B : ℝ}
    (hbd : ∀ t : ℝ, |P.eval t| ≤ C + B * |t|) (x y : ℝ) :
    P.eval ((x + y) / 2) = (P.eval x + P.eval y) / 2 := by
  have hC : 0 ≤ C := by
    have h0 := hbd 0
    simp only [abs_zero, mul_zero, add_zero] at h0
    exact (abs_nonneg (P.eval 0)).trans h0
  let Q : Polynomial ℝ := P.divX
  have hQ_bd : ∀ t : ℝ, 1 ≤ t → |Q.eval t| ≤ (C + |P.coeff 0|) + B := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith
    have hdecomp := congrArg (Polynomial.eval t) (Polynomial.divX_mul_X_add P)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C] at hdecomp
    have heq : Q.eval t = (P.eval t - P.coeff 0) / t := by
      change (P.divX.eval t) = (P.eval t - P.coeff 0) / t
      field_simp [ht_pos.ne']
      linarith
    rw [heq, abs_div, abs_of_pos ht_pos]
    have hnum : |P.eval t - P.coeff 0| ≤ (C + |P.coeff 0|) + B * t := by
      have ht_abs : |t| = t := abs_of_pos ht_pos
      calc |P.eval t - P.coeff 0| ≤ |P.eval t| + |P.coeff 0| := abs_sub _ _
        _ ≤ (C + B * |t|) + |P.coeff 0| := by linarith [hbd t]
        _ = (C + |P.coeff 0|) + B * t := by rw [ht_abs]; ring
    have hdiv1 : (C + |P.coeff 0|) / t ≤ C + |P.coeff 0| :=
      div_le_self (add_nonneg hC (abs_nonneg (P.coeff 0))) ht
    calc |P.eval t - P.coeff 0| / t
        ≤ ((C + |P.coeff 0|) + B * t) / t := div_le_div_of_nonneg_right hnum ht_pos.le
      _ = (C + |P.coeff 0|) / t + B := by rw [add_div, mul_div_cancel_right₀ B ht_pos.ne']
      _ ≤ (C + |P.coeff 0|) + B := by linarith
  have hbdd_atTop : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ |Q.eval t|) :=
    ⟨(C + |P.coeff 0|) + B, eventually_atTop.2 ⟨1, hQ_bd⟩⟩
  have hQC : Q = Polynomial.C (Q.coeff 0) :=
    Polynomial.eq_C_of_degree_le_zero (Polynomial.isBoundedUnder_abs_atTop_iff.mp hbdd_atTop)
  have hP_aff : ∀ t : ℝ, P.eval t = Q.coeff 0 * t + P.coeff 0 := fun t ↦ by
    have hdecomp := congrArg (Polynomial.eval t) (Polynomial.divX_mul_X_add P)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C] at hdecomp
    have hdecomp' : Q.eval t * t + P.coeff 0 = P.eval t := by simpa [Q] using hdecomp
    rw [hQC, Polynomial.eval_C] at hdecomp'
    exact hdecomp'.symm
  rw [hP_aff ((x + y) / 2), hP_aff x, hP_aff y]
  ring

private lemma affine_of_continuous_midpoint {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hmid : ∀ x y : ℝ, σ ((x + y) / 2) = (σ x + σ y) / 2) :
    ∀ t : ℝ, σ t = (σ 1 - σ 0) * t + σ 0 := by
  let g : ℝ → ℝ := fun t ↦ σ t - (σ 1 - σ 0) * t - σ 0
  have hg_cont : Continuous g := by fun_prop
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 0 := by simp [g]
  have hg_mid : ∀ x y : ℝ, g ((x + y) / 2) = (g x + g y) / 2 := fun x y ↦ by
    simp only [g, hmid x y]
    ring
  have hg_two : ∀ x : ℝ, g (2 * x) = 2 * g x := fun x ↦ by
    have h := hg_mid (2 * x) 0
    rw [show (2 * x + 0) / 2 = x by ring, hg0, add_zero] at h
    linarith
  have hg_add : ∀ x y : ℝ, g (x + y) = g x + g y := fun x y ↦ by
    have h := hg_mid (2 * x) (2 * y)
    rw [show (2 * x + 2 * y) / 2 = x + y by ring, hg_two x, hg_two y] at h
    linarith
  have hg_neg : ∀ x : ℝ, g (-x) = -g x := fun x ↦ by
    have h := hg_add x (-x)
    rw [add_neg_cancel, hg0] at h
    linarith
  have hg_nat : ∀ n : ℕ, g (n : ℝ) = 0 := fun n ↦ by
    induction n with
    | zero => simpa using hg0
    | succ n ih => rw [Nat.cast_succ, hg_add, ih, hg1, zero_add]
  have hg_int : ∀ z : ℤ, g (z : ℝ) = 0 := fun z ↦ by
    cases z with
    | ofNat n => simpa using hg_nat n
    | negSucc n =>
      rw [Int.cast_negSucc, hg_neg, show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring,
        hg_add, hg_nat n, hg1, add_zero, neg_zero]
  have hg_nat_mul : ∀ (n : ℕ) (x : ℝ), g ((n : ℝ) * x) = (n : ℝ) * g x := fun n x ↦ by
    induction n with
    | zero => simp [hg0]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hg_add, ih]
      ring
  have hg_rat : ∀ q : ℚ, g (q : ℝ) = 0 := fun q ↦ by
    have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      rw [mul_comm]
      exact_mod_cast Rat.mul_den_eq_num q
    have hmul : (q.den : ℝ) * g (q : ℝ) = 0 := by
      rw [← hg_nat_mul q.den (q : ℝ), hq, hg_int q.num]
    exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr q.den_ne_zero)
  have hg_zero : ∀ t : ℝ, g t = 0 := fun t ↦
    Rat.denseRange_cast.induction_on t (isClosed_eq hg_cont continuous_const) hg_rat
  intro t
  linarith [hg_zero t]

private lemma abs_intervalIntegral_lt_mul_of_continuous {a b C : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hbound : ∀ x ∈ Icc a b, |f x| < C) :
    |∫ x in a..b, f x| < C * (b - a) := by
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcont.abs
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := |f xm|)
    (f := f) fun x hx ↦ by
      simpa [Real.norm_eq_abs] using
        hmax ⟨(uIoc_of_le hab.le ▸ hx).1.le, (uIoc_of_le hab.le ▸ hx).2⟩
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)] at hint
  exact hint.trans_lt (mul_lt_mul_of_pos_right (hbound xm hxm) (sub_pos.mpr hab))

private lemma exists_riemann_sum_conv_sub_lt (b : ContDiffBump (0 : ℝ)) {σ : ℝ → ℝ}
    (hσ : Continuous σ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c s : Fin N → ℝ), ∀ t ∈ Icc (-R) R,
      |(∑ i : Fin N, c i * σ (t - s i)) -
        (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] σ) t| < ε := by
  let r : ℝ := b.rOut
  have hr : 0 < r := b.rOut_pos
  let φ : ℝ → ℝ := b.normed volume
  have hφ : Continuous φ := (b.contDiff_normed (n := (0 : ℕ∞))).continuous
  let ρ : ℝ → ℝ := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] σ
  have hρ_fun (u : ℝ) : ρ u = ∫ y in (-r)..r, φ y * σ (u - y) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    have hsupp : Function.support (fun y ↦ φ y * σ (u - y)) ⊆ Ioc (-r) r := fun y hy ↦ by
      have hb : y ∈ ball (0 : ℝ) r := b.support_normed_eq.subset (left_ne_zero_of_mul hy)
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hb
      exact ⟨hb.1, hb.2.le⟩
    simpa [ρ, φ, convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy ↦ by_contra fun h ↦ hy (hsupp h)
  let G : ℝ × ℝ → ℝ := fun p ↦ φ p.1 * σ (p.2 - p.1)
  have hG_cont : Continuous G :=
    (hφ.comp continuous_fst).mul (hσ.comp (continuous_snd.sub continuous_fst))
  let K : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-max R 0) (max R 0)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG_cont.continuousOn)
    (ε / (2 * r)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * r / δ)
  let N := N₀ + 1
  let h := 2 * r / (N : ℝ)
  have hNpos : 0 < N := Nat.succ_pos N₀
  have hhpos : 0 < h := by positivity
  have hhlt : h < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hNpos)).mpr
    (by linarith [(div_lt_iff₀ hδpos).mp (hN₀.trans (Nat.cast_lt.mpr (Nat.lt_succ_self N₀)))])
  let pt : ℕ → ℝ := fun i ↦ -r + (i : ℝ) * h
  have hpt_sub (i : ℕ) : pt (i + 1) - pt i = h := by simp [pt, Nat.cast_add]; ring
  have hptN : pt N = r := by simp only [pt, h]; field_simp [Nat.cast_ne_zero.mpr hNpos.ne']; ring
  refine ⟨N, fun i ↦ h * φ (pt i.1), fun i ↦ pt i.1, fun t ht ↦ ?_⟩
  have ht' : t ∈ Icc (-max R 0) (max R 0) :=
    ⟨by linarith [ht.1, le_max_left R 0], ht.2.trans (le_max_left R 0)⟩
  have hint_g (a c' : ℝ) : IntervalIntegrable (fun y ↦ φ y * σ (t - y)) volume a c' :=
    (hφ.mul (hσ.comp (continuous_const.sub continuous_id))).intervalIntegrable a c'
  have hsp : ∫ y in (-r)..r, φ y * σ (t - y) =
      ∑ i : Fin N, ∫ y in pt i.1..pt (i.1 + 1), φ y * σ (t - y) := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∫ y in pt i..pt (i + 1), φ y * σ (t - y)),
      intervalIntegral.sum_integral_adjacent_intervals fun i _ ↦ hint_g _ _]
    simp [pt, hptN]
  have hsub : (∑ i : Fin N, h * φ (pt i.1) * σ (t - pt i.1)) - ρ t =
      ∑ i : Fin N, ∫ y in pt i.1..pt (i.1 + 1), (G (pt i.1, t) - G (y, t)) := by
    rw [hρ_fun t, hsp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconst : h * φ (pt i.1) * σ (t - pt i.1) =
        ∫ y in pt i.1..pt (i.1 + 1), G (pt i.1, t) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hpt_sub i.1]
      simp only [G]
      ring
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint_g _ _)]
  change |(∑ i : Fin N, h * φ (pt i.1) * σ (t - pt i.1)) - ρ t| < ε
  rw [hsub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  calc ∑ i : Fin N, |∫ y in pt i.1..pt (i.1 + 1), (G (pt i.1, t) - G (y, t))|
      < ∑ _i : Fin N, (ε / (2 * r)) * h := Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hNpos⟩⟩) fun i _ ↦ by
        have hlt_pt : pt i.1 < pt (i.1 + 1) := by linarith [hpt_sub i.1]
        have hmem {u : ℝ} (h1 : pt i.1 ≤ u) (h2 : u ≤ pt (i.1 + 1)) : (u, t) ∈ K := by
          have hiN : (i.1 + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast i.2
          have hlo : -r ≤ pt i.1 := by simp only [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) i.1]
          have hhi1 : -r + (N : ℝ) * h = r := by simpa [pt] using hptN
          have hhi2 : pt (i.1 + 1) = -r + (i.1 + 1 : ℝ) * h := by simp [pt]
          exact ⟨⟨by linarith, by nlinarith⟩, ht'⟩
        have hcont_i : ContinuousOn (fun y ↦ G (pt i.1, t) - G (y, t))
            (Icc (pt i.1) (pt (i.1 + 1))) :=
          (continuous_const.sub (hG_cont.comp (continuous_id.prodMk continuous_const))).continuousOn
        have hlt_i := abs_intervalIntegral_lt_mul_of_continuous hlt_pt hcont_i fun y hy ↦ by
          have hd : dist (pt i.1, t) (y, t) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
            exact (abs_le.mpr ⟨by linarith [hy.2, hpt_sub i.1], by linarith [hy.1]⟩).trans_lt hhlt
          simpa [Real.dist_eq] using
            hδ (pt i.1, t) (hmem le_rfl hlt_pt.le) (y, t) (hmem hy.1 hy.2) hd
        rwa [hpt_sub i.1] at hlt_i
    _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h]
        field_simp [Nat.cast_ne_zero.mpr hNpos.ne', (show (2 * r : ℝ) ≠ 0 by linarith)]

/-- **Smooth mollification of a continuous non-polynomial activation with linear growth.**
Every continuous non-polynomial `σ : ℝ → ℝ` with `|σ t| ≤ A + B * |t|` admits a `C^∞` compactly
supported bump mollification `ρ` whose `m`-th derivative is not identically zero for any `m : ℕ`
and which is uniformly approximated on any compact interval `[-R, R]` by finite linear combinations
of translates of `σ`. -/
theorem exists_smooth_mollification_nonpoly_of_linearGrowth {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hnp : IsNonpolynomial σ)
    (hlin : ∃ A B : ℝ, ∀ t : ℝ, |σ t| ≤ A + B * |t|) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ m : ℕ, ∃ b : ℝ, iteratedDeriv m ρ b ≠ 0) ∧
      ∀ (R : ℝ) {ε : ℝ}, 0 < ε → ∃ (N : ℕ) (c s : Fin N → ℝ),
        ∀ t ∈ Icc (-R) R, |(∑ i : Fin N, c i * σ (t - s i)) - ρ t| < ε := by
  obtain ⟨A, B, hlin_raw⟩ := hlin
  let B₀ : ℝ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hlin₀ (t : ℝ) : |σ t| ≤ A + B₀ * |t| :=
    (hlin_raw t).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_left B 0) (abs_nonneg t)))
  let b : ℕ → ContDiffBump (0 : ℝ) := fun n ↦ ContDiffBump.shrinking (c := (0 : ℝ)) one_pos n
  let ρ : ℕ → ℝ → ℝ := fun n ↦ (b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] σ
  have hρ_cd (n : ℕ) : ContDiff ℝ ∞ (ρ n) :=
    ((b n).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (b n).contDiff_normed hσ.locallyIntegrable
  have hex_n : ∃ n₀ : ℕ, ∀ m : ℕ, ∃ x : ℝ, iteratedDeriv m (ρ n₀) x ≠ 0 := by
    by_contra h
    push Not at h
    have hmid_ρ (n : ℕ) (x y : ℝ) : ρ n ((x + y) / 2) = (ρ n x + ρ n y) / 2 := by
      obtain ⟨m, hm⟩ := h n
      obtain ⟨P, hP⟩ := eq_poly_of_iteratedDeriv_eq_zero (hρ_cd n) hm
      have hP_bd (t : ℝ) : |P.eval t| ≤ (A + B₀ * (b n).rOut) + B₀ * |t| := by
        rw [← hP t]
        exact abs_bump_convolution_le_linearGrowth (b n) hσ hB₀ hlin₀ t
      simpa [hP] using midpoint_eq_of_poly_abs_le_linearGrowth hP_bd x y
    have hmid_σ (x y : ℝ) : σ ((x + y) / 2) = (σ x + σ y) / 2 := by
      have htend (z : ℝ) : Tendsto (fun n ↦ ρ n z) atTop (𝓝 (σ z)) :=
        ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
          (ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℝ)) one_pos) hσ z
      have hlim1 : Tendsto (fun n ↦ ρ n ((x + y) / 2)) atTop (𝓝 (σ ((x + y) / 2))) :=
        htend ((x + y) / 2)
      have hlim2 : Tendsto (fun n ↦ (ρ n x + ρ n y) / 2) atTop (𝓝 ((σ x + σ y) / 2)) :=
        ((htend x).add (htend y)).div_const 2
      exact tendsto_nhds_unique (hlim1.congr fun n ↦ hmid_ρ n x y) hlim2
    have haff := affine_of_continuous_midpoint hσ hmid_σ
    exact hnp ⟨Polynomial.C (σ 1 - σ 0) * Polynomial.X + Polynomial.C (σ 0), fun t ↦ by
      simpa [mul_comm] using haff t⟩
  obtain ⟨n₀, hn₀⟩ := hex_n
  exact ⟨ρ n₀, hρ_cd n₀, hn₀, fun R {ε} hε ↦ exists_riemann_sum_conv_sub_lt (b n₀) hσ R hε⟩

end Real

/-! ### Section 3: Leshno–Lin–Pinkus–Schocken universal approximation -/

namespace ShallowNetwork

section UniversalApproximation

private lemma compact_inner_add_bound_nonneg {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, ⟪w, x⟫_ℝ + b ∈ Icc (-R) R := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    ((continuous_const.inner continuous_id).add continuous_const : Continuous
      fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪w, y⟫_ℝ + b).continuousOn
  exact ⟨max R 0, le_max_right _ _, fun x hx ↦
    abs_le.mp (by simpa [Real.norm_eq_abs] using (hR x hx).trans (le_max_left R 0))⟩

/-- **Leshno–Lin–Pinkus–Schocken universal approximation theorem (linear-growth form).**
For any continuous non-polynomial activation `σ : ℝ → ℝ` satisfying `|σ t| ≤ A + B * |t|`,
any compact subset `K ⊆ EuclideanSpace ℝ (Fin d)`, any continuous target
`ψ : EuclideanSpace ℝ (Fin d) → ℝ`, and any `ε > 0`, there exists a shallow network
`P : Params d N` such that `|eval σ P x - ψ x| < ε` for all `x ∈ K`. -/
theorem exists_eval_sub_lt_of_linearGrowth {d : ℕ} {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hnp : Real.IsNonpolynomial σ)
    (hlin : ∃ A B : ℝ, ∀ t : ℝ, |σ t| ≤ A + B * |t|)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Continuous ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N), ∀ x ∈ K, |eval σ P x - ψ x| < ε := by
  obtain ⟨ρ, hρ_cd, hρ_deriv, hρ_approx⟩ :=
    Real.exists_smooth_mollification_nonpoly_of_linearGrowth hσ hnp hlin
  obtain ⟨N₁, P₁, hP₁⟩ := exists_eval_iteratedFDeriv_sub_lt_of_iteratedDeriv_ne_zero
    (k := 0) hρ_cd hρ_deriv isOpen_univ hK (subset_univ K)
    (contDiff_zero.mpr hψ).contDiffOn (half_pos hε)
  have hP₁_abs (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ K) :
      |eval ρ P₁ x - ψ x| < ε / 2 := by
    have h0 := hP₁ 0 le_rfl x hx
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
  let W : ℝ := (∑ i : Fin N₁, |P₁.weights i|) + 1
  have hW : 0 < W := by positivity
  let η : ℝ := (ε / 2) / W
  have hη : 0 < η := div_pos (half_pos hε) hW
  have hatom (i : Fin N₁) : ∃ (M : ℕ) (Q : Params d M),
      ∀ x ∈ K, |eval σ Q x - ridgeAtom ρ (P₁.dirs i) (P₁.biases i) x| < η := by
    obtain ⟨R, _, hR⟩ := compact_inner_add_bound_nonneg hK (P₁.dirs i) (P₁.biases i)
    obtain ⟨M, c, s, hM⟩ := hρ_approx R hη
    refine ⟨M, ⟨c, fun _ ↦ P₁.dirs i, fun j ↦ P₁.biases i - s j⟩, fun x hx ↦ ?_⟩
    have heq : eval σ ⟨c, fun _ ↦ P₁.dirs i, fun j ↦ P₁.biases i - s j⟩ x =
        ∑ j : Fin M, c j * σ ((⟪P₁.dirs i, x⟫_ℝ + P₁.biases i) - s j) := by
      simp only [eval_def, ridgeAtom_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring_nf
    rw [heq, ridgeAtom_def]
    exact hM (⟪P₁.dirs i, x⟫_ℝ + P₁.biases i) (hR x hx)
  choose M Q hQ using hatom
  have hmem : (fun x ↦ ∑ i : Fin N₁, P₁.weights i * eval σ (Q i) x) ∈
      hypothesisSpace d σ := by
    have heq : (fun x ↦ ∑ i : Fin N₁, P₁.weights i * eval σ (Q i) x) =
        ∑ i : Fin N₁, P₁.weights i • eval σ (Q i) := by
      funext x
      simp [Finset.sum_apply, smul_eq_mul]
    rw [heq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (eval_mem_hypothesisSpace σ (Q i))
  obtain ⟨N, P, hP⟩ := mem_hypothesisSpace_iff_exists_params.mp hmem
  refine ⟨N, P, fun x hx ↦ ?_⟩
  have hdiff : |eval σ P x - eval ρ P₁ x| < ε / 2 := by
    have heq1 : eval σ P x = ∑ i : Fin N₁, P₁.weights i * eval σ (Q i) x := congrFun hP x
    rw [heq1, eval_def, ← Finset.sum_sub_distrib]
    calc |∑ i : Fin N₁, (P₁.weights i * eval σ (Q i) x -
            P₁.weights i * ridgeAtom ρ (P₁.dirs i) (P₁.biases i) x)|
        ≤ ∑ i : Fin N₁, |P₁.weights i * eval σ (Q i) x -
            P₁.weights i * ridgeAtom ρ (P₁.dirs i) (P₁.biases i) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin N₁, |P₁.weights i| *
            |eval σ (Q i) x - ridgeAtom ρ (P₁.dirs i) (P₁.biases i) x| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_sub, abs_mul]
      _ ≤ ∑ i : Fin N₁, |P₁.weights i| * η :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hQ i x hx).le (abs_nonneg _)
      _ = (∑ i : Fin N₁, |P₁.weights i|) * ((ε / 2) / W) := by rw [← Finset.sum_mul]
      _ < W * ((ε / 2) / W) :=
          mul_lt_mul_of_pos_right (lt_add_one (∑ i : Fin N₁, |P₁.weights i|))
            (div_pos (half_pos hε) hW)
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) hW.ne'
  have htri : |eval σ P x - ψ x| ≤ |eval σ P x - eval ρ P₁ x| + |eval ρ P₁ x - ψ x| := by
    rw [show eval σ P x - ψ x = (eval σ P x - eval ρ P₁ x) + (eval ρ P₁ x - ψ x) by ring]
    exact abs_add_le _ _
  linarith [hP₁_abs x hx]

/-- **Leshno–Lin–Pinkus–Schocken universal approximation for slope-restricted activations.**
Every non-polynomial activation `σ : ℝ → ℝ` with slope restricted to `[α, β]` (`0 ≤ α ≤ β`)
is uniformly dense on compact subsets of `EuclideanSpace ℝ (Fin d)` via shallow networks. -/
theorem exists_eval_sub_lt_of_isSlopeRestricted {d : ℕ} {σ : ℝ → ℝ}
    (hnp : Real.IsNonpolynomial σ) {α β : ℝ} (hσ : Real.IsSlopeRestricted σ α β)
    (hα : 0 ≤ α) (hβ : α ≤ β)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Continuous ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N), ∀ x ∈ K, |eval σ P x - ψ x| < ε := by
  obtain ⟨A, B, _, _, hlin⟩ := hσ.abs_le_linearGrowth
  exact exists_eval_sub_lt_of_linearGrowth (hσ.lipschitzWith hα hβ).continuous hnp
    ⟨A, B, hlin⟩ hK hψ hε

/-- **Leshno–Lin–Pinkus–Schocken universal approximation specialized to `Real.relu`.** -/
theorem exists_eval_relu_sub_lt {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Continuous ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N), ∀ x ∈ K, |eval Real.relu P x - ψ x| < ε :=
  exists_eval_sub_lt_of_isSlopeRestricted Real.isNonpolynomial_relu Real.isSlopeRestricted_relu
    le_rfl zero_le_one hK hψ hε

private lemma euclid_norm_lt_of_coord_lt {m : ℕ} {v : EuclideanSpace ℝ (Fin m)} {ε : ℝ}
    (hε : 0 < ε) (hv : ∀ j : Fin m, |v.ofLp j| < ε / ((m : ℝ) + 1)) : ‖v‖ < ε := by
  let η : ℝ := ε / ((m : ℝ) + 1)
  have hη : 0 < η := div_pos hε (Nat.cast_add_one_pos m)
  have hsq : ‖v‖ ^ 2 < ε ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [sq_pos_of_pos hε]
    · have hlt : ∑ j : Fin m, |v.ofLp j| ^ 2 < ∑ _j : Fin m, η ^ 2 :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun j _ ↦
          sq_lt_sq' (by linarith [abs_nonneg (v.ofLp j), hv j]) (hv j)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm_lt : (m : ℝ) < ((m : ℝ) + 1) ^ 2 := by nlinarith
      calc ∑ j : Fin m, |v.ofLp j| ^ 2
          < ∑ _j : Fin m, η ^ 2 := hlt
        _ = (m : ℝ) * η ^ 2 := by simp
        _ < ((m : ℝ) + 1) ^ 2 * η ^ 2 := mul_lt_mul_of_pos_right hm_lt (sq_pos_of_pos hη)
        _ = ε ^ 2 := by
            simp only [η]
            field_simp [(Nat.cast_add_one_pos m).ne']
  exact (abs_lt_of_sq_lt_sq' hsq hε.le).2

/-- **Multi-output universal approximation (linear-growth form).**
Approximates any continuous map `ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)` on a
compact set `K` uniformly in the Euclidean norm by an `m`-tuple of width-equalized shallow
networks `P : Fin m → Params d N`. -/
theorem exists_multi_eval_sub_lt_of_linearGrowth {d m : ℕ} {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hnp : Real.IsNonpolynomial σ)
    (hlin : ∃ A B : ℝ, ∀ t : ℝ, |σ t| ≤ A + B * |t|)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hψ : Continuous ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Fin m → Params d N),
      ∀ x ∈ K, ‖WithLp.toLp 2 (fun j ↦ eval σ (P j) x) - ψ x‖ < ε := by
  let η : ℝ := ε / ((m : ℝ) + 1)
  have hη : 0 < η := div_pos hε (Nat.cast_add_one_pos m)
  have hcoord (j : Fin m) : ∃ (Nj : ℕ) (Pj : Params d Nj),
      ∀ x ∈ K, |eval σ Pj x - (ψ x).ofLp j| < η :=
    exists_eval_sub_lt_of_linearGrowth hσ hnp hlin hK
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hψ) hη
  choose N₀ P₀ hP₀ using hcoord
  let N : ℕ := Finset.univ.sup N₀
  refine ⟨N, fun j ↦ (P₀ j).pad N, fun x hx ↦ euclid_norm_lt_of_coord_lt hε fun j ↦ ?_⟩
  have hle : N₀ j ≤ N := Finset.le_sup (Finset.mem_univ j)
  simpa [eval_pad σ (P₀ j) hle x] using hP₀ j x hx

/-- **Multi-output universal approximation for slope-restricted activations.** -/
theorem exists_multi_eval_sub_lt_of_isSlopeRestricted {d m : ℕ} {σ : ℝ → ℝ}
    (hnp : Real.IsNonpolynomial σ) {α β : ℝ} (hσ : Real.IsSlopeRestricted σ α β)
    (hα : 0 ≤ α) (hβ : α ≤ β)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hψ : Continuous ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Fin m → Params d N),
      ∀ x ∈ K, ‖WithLp.toLp 2 (fun j ↦ eval σ (P j) x) - ψ x‖ < ε := by
  obtain ⟨A, B, _, _, hlin⟩ := hσ.abs_le_linearGrowth
  exact exists_multi_eval_sub_lt_of_linearGrowth (hσ.lipschitzWith hα hβ).continuous hnp
    ⟨A, B, hlin⟩ hK hψ hε

/-- **Shared-hidden-layer multi-output universal approximation (linear-growth form).**
Stacks `m` shallow networks into a single shared hidden layer of `N` neurons `(dirs, biases)`
with block-diagonal output weight matrix `Wout : Matrix (Fin m) (Fin N) ℝ`. -/
theorem exists_stacked_eval_sub_lt_of_linearGrowth {d m : ℕ} {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hnp : Real.IsNonpolynomial σ)
    (hlin : ∃ A B : ℝ, ∀ t : ℝ, |σ t| ≤ A + B * |t|)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hψ : Continuous ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (Wout : Matrix (Fin m) (Fin N) ℝ)
      (dirs : Fin N → EuclideanSpace ℝ (Fin d)) (biases : Fin N → ℝ),
      ∀ x ∈ K, ‖WithLp.toLp 2
        (fun j ↦ ∑ i : Fin N, Wout j i * σ (⟪dirs i, x⟫_ℝ + biases i)) - ψ x‖ < ε := by
  obtain ⟨N₀, P, hP⟩ := exists_multi_eval_sub_lt_of_linearGrowth hσ hnp hlin hK hψ hε
  refine ⟨m * N₀,
    fun j k ↦
      if (finProdFinEquiv.symm k).1 = j then (P j).weights (finProdFinEquiv.symm k).2 else 0,
    fun k ↦ (P (finProdFinEquiv.symm k).1).dirs (finProdFinEquiv.symm k).2,
    fun k ↦ (P (finProdFinEquiv.symm k).1).biases (finProdFinEquiv.symm k).2,
    fun x hx ↦ ?_⟩
  have heq : (fun j : Fin m ↦ ∑ k : Fin (m * N₀),
      (if (finProdFinEquiv.symm k).1 = j then (P j).weights (finProdFinEquiv.symm k).2 else 0) *
        σ (⟪(P (finProdFinEquiv.symm k).1).dirs (finProdFinEquiv.symm k).2, x⟫_ℝ +
          (P (finProdFinEquiv.symm k).1).biases (finProdFinEquiv.symm k).2)) =
      fun j ↦ eval σ (P j) x := by
    funext j
    rw [Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin m × Fin N₀ ↦
      (if p.1 = j then (P j).weights p.2 else 0) *
        σ (⟪(P p.1).dirs p.2, x⟫_ℝ + (P p.1).biases p.2))]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ a : Fin m, (∑ b : Fin N₀, (if a = j then (P j).weights b else 0) *
        σ (⟪(P a).dirs b, x⟫_ℝ + (P a).biases b)) =
        if a = j then eval σ (P j) x else 0 := fun a ↦ by
      by_cases haj : a = j
      · subst haj
        simp [eval_def, ridgeAtom_def]
      · simp [haj]
    simp_rw [hsplit]
    simp
  rw [heq]
  exact hP x hx

/-- **Shared-hidden-layer multi-output universal approximation for slope-restricted
activations.** -/
theorem exists_stacked_eval_sub_lt_of_isSlopeRestricted {d m : ℕ} {σ : ℝ → ℝ}
    (hnp : Real.IsNonpolynomial σ) {α β : ℝ} (hσ : Real.IsSlopeRestricted σ α β)
    (hα : 0 ≤ α) (hβ : α ≤ β)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hψ : Continuous ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (Wout : Matrix (Fin m) (Fin N) ℝ)
      (dirs : Fin N → EuclideanSpace ℝ (Fin d)) (biases : Fin N → ℝ),
      ∀ x ∈ K, ‖WithLp.toLp 2
        (fun j ↦ ∑ i : Fin N, Wout j i * σ (⟪dirs i, x⟫_ℝ + biases i)) - ψ x‖ < ε := by
  obtain ⟨A, B, _, _, hlin⟩ := hσ.abs_le_linearGrowth
  exact exists_stacked_eval_sub_lt_of_linearGrowth (hσ.lipschitzWith hα hβ).continuous hnp
    ⟨A, B, hlin⟩ hK hψ hε

end UniversalApproximation

/-! ### Section 4: Affine sharpness obstruction -/

/-- Sharpness obstruction for non-polynomiality: no affine activation `t ↦ a * t + b` can
uniformly approximate `x ↦ |x.ofLp 0|` within `1 / 2` on the unit closed ball in `ℝ^1`. -/
theorem witness_affine_not_dense (a b : ℝ) :
    ¬ ∃ (N : ℕ) (P : Params 1 N), ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      |eval (fun t ↦ a * t + b) P x - (|x.ofLp 0|)| < 1 / 2 := by
  rintro ⟨N, P, hP⟩
  let c : ℝ := ∑ i : Fin N, P.weights i * a * (P.dirs i).ofLp 0
  let d : ℝ := ∑ i : Fin N, P.weights i * (a * P.biases i + b)
  refine Real.not_exists_affine_abs_lt_half ⟨c, d, fun t ht ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
  have hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs,
      sq_abs, Finset.sum_singleton, Real.sqrt_sq_eq_abs]
    exact abs_le.mpr ht
  have heval : eval (fun s ↦ a * s + b) P x = c * t + d := by
    simp only [eval_def, ridgeAtom_def, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, x, Matrix.cons_val_zero, c, d]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hlt := hP x hx
  rw [heval] at hlt
  have hxt : x.ofLp 0 = t := rfl
  rw [hxt, abs_sub_comm] at hlt
  exact hlt

end ShallowNetwork
