module

public import PaperLib.Analysis.Sobolev.WeightedSpace.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Physical-Vacuum Weighted Sobolev Spaces and Operators

This module develops radial physical-vacuum enthalpy weights on `[0, 1]`, the alternating
radial divergence-gradient derivative tower `radialGoodDeriv` and `radialBarGoodDeriv`,
the degenerate second-order radial elliptic operators `radialEllipticOp` and
`radialEllipticDualOp`, the admissible radial vector-field families `IsRadialVF` and
`IsBarRadialVF`, and the weighted radial `L²` inner product, norms, and higher-order
energy-space norms on `(0, 1)`.

## Main declarations

* `WeightedSobolev.IsAdmissibleVacuumWeight`, `WeightedSobolev.rescaledWeight`,
  `WeightedSobolev.isAdmissibleVacuumWeight_one_sub_sq`,
  `WeightedSobolev.IsAdmissibleVacuumWeight.two_sided_linear_near_one`: admissible radial
  physical-vacuum enthalpy weights and their two-sided linear vanishing at the vacuum boundary.
* `WeightedSobolev.radialDiv3D`, `WeightedSobolev.radialGoodDeriv`,
  `WeightedSobolev.radialBarGoodDeriv`, `WeightedSobolev.radialEllipticOp`,
  `WeightedSobolev.radialEllipticDualOp`, `WeightedSobolev.radialHighOrderEllipticOp`:
  three-dimensional radial divergence, alternating derivative tower, and degenerate elliptic
  operators.
* `WeightedSobolev.radialInvMul`, `WeightedSobolev.IsRadialVF`,
  `WeightedSobolev.IsBarRadialVF`, `WeightedSobolev.radialGoodDeriv_isRadialVF`,
  `WeightedSobolev.radialBarGoodDeriv_isBarRadialVF`: admissible radial vector-field families.
* `WeightedSobolev.radialWeightFunc`, `WeightedSobolev.radialWeightedMeasure`,
  `WeightedSobolev.radialInner`, `WeightedSobolev.radialNormSq`, `WeightedSobolev.radialNorm`,
  `WeightedSobolev.radialBNormSq`, `WeightedSobolev.radialPhaseSpaceNormSq`,
  `WeightedSobolev.radialInner_cauchy_schwarz_sq`: weighted radial inner product, norms, and
  Cauchy-Schwarz inequality.
-/

public section

noncomputable section

namespace WeightedSobolev

open MeasureTheory Filter Topology

/-! ### 1. Admissible Physical-Vacuum Enthalpy Weights -/

/-- An admissible radial physical-vacuum enthalpy weight `w : ℝ → ℝ` on `[0, 1]` is smooth
(`C^∞`), strictly positive on `[0, 1)`, vanishes at the vacuum boundary `ζ = 1` with strictly
negative outward derivative `w'(1) < 0` (the physical-vacuum condition), and has vanishing
odd-order derivatives at the origin `ζ = 0`. -/
def IsAdmissibleVacuumWeight (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) w ∧
    (∀ ζ ∈ Set.Ico (0 : ℝ) 1, 0 < w ζ) ∧
    w 1 = 0 ∧
    deriv w 1 < 0 ∧
    ∀ k : ℕ, iteratedDeriv (2 * k + 1) w 0 = 0

/-- Unfolding characterization of `IsAdmissibleVacuumWeight`. -/
theorem isAdmissibleVacuumWeight_def (w : ℝ → ℝ) :
    IsAdmissibleVacuumWeight w ↔
      ContDiff ℝ (⊤ : ℕ∞) w ∧
        (∀ ζ ∈ Set.Ico (0 : ℝ) 1, 0 < w ζ) ∧
        w 1 = 0 ∧
        deriv w 1 < 0 ∧
        ∀ k : ℕ, iteratedDeriv (2 * k + 1) w 0 = 0 := by
  rfl

/-- An admissible physical-vacuum weight is smooth (`C^∞`). -/
theorem IsAdmissibleVacuumWeight.contDiff {w : ℝ → ℝ} (hw : IsAdmissibleVacuumWeight w) :
    ContDiff ℝ (⊤ : ℕ∞) w :=
  hw.1

/-- An admissible physical-vacuum weight is strictly positive on `[0, 1)`. -/
theorem IsAdmissibleVacuumWeight.pos_on_Ico {w : ℝ → ℝ} (hw : IsAdmissibleVacuumWeight w) :
    ∀ ζ ∈ Set.Ico (0 : ℝ) 1, 0 < w ζ :=
  hw.2.1

/-- An admissible physical-vacuum weight vanishes at `ζ = 1`. -/
theorem IsAdmissibleVacuumWeight.at_one {w : ℝ → ℝ} (hw : IsAdmissibleVacuumWeight w) :
    w 1 = 0 :=
  hw.2.2.1

/-- An admissible physical-vacuum weight has strictly negative derivative at `ζ = 1`. -/
theorem IsAdmissibleVacuumWeight.deriv_one_neg {w : ℝ → ℝ} (hw : IsAdmissibleVacuumWeight w) :
    deriv w 1 < 0 :=
  hw.2.2.2.1

/-- All odd-order derivatives of an admissible physical-vacuum weight vanish at `ζ = 0`. -/
theorem IsAdmissibleVacuumWeight.iteratedDeriv_odd_zero {w : ℝ → ℝ}
    (hw : IsAdmissibleVacuumWeight w) (k : ℕ) :
    iteratedDeriv (2 * k + 1) w 0 = 0 :=
  hw.2.2.2.2 k

/-- Scalar rescaling `ζ ↦ δ * w ζ` of a radial weight function. -/
def rescaledWeight (δ : ℝ) (w : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  δ * w ζ

/-- Function-level unfolding of `rescaledWeight`. -/
theorem rescaledWeight_def (δ : ℝ) (w : ℝ → ℝ) :
    rescaledWeight δ w = fun ζ ↦ δ * w ζ := by
  rfl

@[simp]
theorem rescaledWeight_apply (δ : ℝ) (w : ℝ → ℝ) (ζ : ℝ) :
    rescaledWeight δ w ζ = δ * w ζ := by
  rfl

private lemma deriv_one_sub_sq :
    deriv (fun ζ : ℝ ↦ (1 : ℝ) - ζ ^ 2) = fun ζ ↦ -2 * ζ := by
  ext ζ
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x ^ 2) (0 - (2 : ℕ) * ζ ^ (2 - 1)) ζ :=
    (hasDerivAt_const ζ (1 : ℝ)).sub (hasDerivAt_pow 2 ζ)
  rw [h1.deriv]
  ring

private lemma iteratedDeriv_one_sub_sq_ge_three :
    ∀ n : ℕ, iteratedDeriv (n + 3) (fun ζ : ℝ ↦ (1 : ℝ) - ζ ^ 2) = fun _ ↦ 0 := by
  intro n
  induction n with
  | zero =>
    rw [show (0 + 3 : ℕ) = 3 by rfl]
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, deriv_one_sub_sq]
    have hd1 : deriv (fun ζ : ℝ ↦ -2 * ζ) = fun _ ↦ -2 := by
      ext ζ
      have h : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2 * 1) ζ :=
        (hasDerivAt_id ζ).const_mul (-2)
      rw [h.deriv]
      ring
    rw [hd1]
    ext ζ
    exact deriv_const ζ (-2 : ℝ)
  | succ m ih =>
    rw [show m + 1 + 3 = (m + 3) + 1 by omega, iteratedDeriv_succ, ih]
    ext ζ
    exact deriv_const ζ (0 : ℝ)

/-- The canonical parabolic weight `ζ ↦ 1 - ζ²` is an admissible physical-vacuum weight. -/
theorem isAdmissibleVacuumWeight_one_sub_sq :
    IsAdmissibleVacuumWeight (fun ζ : ℝ ↦ 1 - ζ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.sub (contDiff_id.pow 2)
  · intro ζ hζ
    have hlt : ζ ^ 2 < 1 := by
      have h0 : 0 ≤ ζ := hζ.1
      have h1 : ζ < 1 := hζ.2
      nlinarith
    linarith
  · norm_num
  · rw [deriv_one_sub_sq]
    norm_num
  · intro k
    cases k with
    | zero =>
      rw [show 2 * 0 + 1 = 1 by rfl, iteratedDeriv_one, deriv_one_sub_sq]
      norm_num
    | succ m =>
      have hk : 2 * (m + 1) + 1 = (2 * m) + 3 := by omega
      rw [hk, iteratedDeriv_one_sub_sq_ge_three (2 * m)]

/-- An admissible physical-vacuum weight is nonnegative on the closed unit interval `[0, 1]`. -/
theorem IsAdmissibleVacuumWeight.nonneg_on_Icc {w : ℝ → ℝ} (hw : IsAdmissibleVacuumWeight w) :
    ∀ ζ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w ζ := by
  intro ζ hζ
  rcases eq_or_lt_of_le hζ.2 with rfl | hlt
  · rw [hw.at_one]
  · exact (hw.pos_on_Ico ζ ⟨hζ.1, hlt⟩).le

/-- Near the vacuum boundary `ζ = 1`, an admissible physical-vacuum weight is comparable on both
sides to the boundary distance `|r - 1|`. -/
theorem IsAdmissibleVacuumWeight.two_sided_linear_near_one {w : ℝ → ℝ}
    (hw : IsAdmissibleVacuumWeight w) :
    ∃ C > 0, ∃ ε > 0, ∀ r ∈ Set.Icc (1 - ε) 1, C⁻¹ * |r - 1| ≤ w r ∧ w r ≤ C * |r - 1| := by
  set m : ℝ := -deriv w 1 with hm_def
  have hm_pos : 0 < m := by
    have := hw.deriv_one_neg
    linarith
  have hdiff : DifferentiableAt ℝ w 1 :=
    (hw.contDiff.differentiable (by simp)).differentiableAt
  have hderiv : HasDerivAt w (-m) 1 := by
    rw [hm_def, neg_neg]
    exact hdiff.hasDerivAt
  have hslope : Tendsto (fun r ↦ (r - 1)⁻¹ * (w r - w 1)) (𝓝[≠] 1) (𝓝 (-m)) := by
    have hfun : slope w 1 = fun r ↦ (r - 1)⁻¹ * (w r - w 1) := by
      ext r
      rw [slope_def_field, div_eq_inv_mul]
    rw [← hfun]
    exact hasDerivAt_iff_tendsto_slope.mp hderiv
  have hball : ∀ᶠ r in 𝓝[≠] (1 : ℝ), |(r - 1)⁻¹ * (w r - w 1) - (-m)| < m / 2 := by
    have hmem : Metric.ball (-m) (m / 2) ∈ 𝓝 (-m) :=
      Metric.ball_mem_nhds (-m) (by linarith)
    filter_upwards [hslope.eventually hmem] with r hr
    simpa [Real.dist_eq] using hr
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
  rcases hball with ⟨δ, hδ_pos, hδ⟩
  set C : ℝ := max (2 / m) (3 * m / 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, δ / 2, by linarith, ?_⟩
  intro r hr
  rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
  · simp [hw.at_one]
  · have hne : r ≠ 1 := ne_of_lt hr_lt
    have hdist : dist r 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [hr.1]
    have hclose := hδ hdist hne
    rw [hw.at_one, sub_zero] at hclose
    have hpos : 0 < 1 - r := by linarith
    have habs : |r - 1| = 1 - r := by
      rw [abs_of_neg (by linarith)]
      ring
    have hrewrite : (r - 1)⁻¹ * w r - (-m) = m - w r / (1 - r) := by
      have h1 : (r - 1)⁻¹ = -(1 - r)⁻¹ := by
        rw [show r - 1 = -(1 - r) by ring, inv_neg]
      rw [h1]
      ring
    rw [hrewrite, abs_lt] at hclose
    have hlow : m / 2 ≤ w r / (1 - r) := by linarith
    have hhigh : w r / (1 - r) ≤ 3 * m / 2 := by linarith
    have hw_low : (m / 2) * (1 - r) ≤ w r := (le_div_iff₀ hpos).mp hlow
    have hw_high : w r ≤ (3 * m / 2) * (1 - r) := (div_le_iff₀ hpos).mp hhigh
    have hCinv : C⁻¹ ≤ m / 2 := by
      have h1 : 2 / m ≤ C := le_max_left _ _
      have h2 : (2 / m)⁻¹ = m / 2 := by field_simp
      rw [← h2]
      exact inv_anti₀ (by positivity) h1
    have hCupper : 3 * m / 2 ≤ C := le_max_right _ _
    rw [habs]
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_right hCinv hpos.le) hw_low
    · exact le_trans hw_high (mul_le_mul_of_nonneg_right hCupper hpos.le)

/-- Positive scalar rescaling preserves admissibility of a physical-vacuum weight. -/
theorem IsAdmissibleVacuumWeight.rescaled {w : ℝ → ℝ} (hw : IsAdmissibleVacuumWeight w)
    {δ : ℝ} (hδ : 0 < δ) :
    IsAdmissibleVacuumWeight (rescaledWeight δ w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul hw.contDiff
  · intro ζ hζ
    exact mul_pos hδ (hw.pos_on_Ico ζ hζ)
  · simp [hw.at_one]
  · have hdiff : DifferentiableAt ℝ w 1 :=
      (hw.contDiff.differentiable (by simp)).differentiableAt
    have hd : deriv (rescaledWeight δ w) 1 = δ * deriv w 1 := by
      rw [rescaledWeight_def]
      exact deriv_const_mul δ hdiff
    rw [hd]
    exact mul_neg_of_pos_of_neg hδ hw.deriv_one_neg
  · intro k
    have hi : iteratedDeriv (2 * k + 1) (rescaledWeight δ w) 0 =
        δ * iteratedDeriv (2 * k + 1) w 0 := by
      rw [rescaledWeight_def]
      exact iteratedDeriv_const_mul_field (n := 2 * k + 1) δ w (x := (0 : ℝ))
    rw [hi, hw.iteratedDeriv_odd_zero k, mul_zero]

/-! ### 2. Radial Divergence-Gradient Operator Tower -/

/-- Three-dimensional radial divergence operator `(D_ζ f)(ζ) = f'(ζ) + (2 / ζ) f(ζ)`. -/
def radialDiv3D (f : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  deriv f ζ + (2 / ζ) * f ζ

/-- Function-level unfolding of `radialDiv3D`. -/
theorem radialDiv3D_def (f : ℝ → ℝ) :
    radialDiv3D f = fun ζ ↦ deriv f ζ + (2 / ζ) * f ζ := by
  rfl

@[simp]
theorem radialDiv3D_apply (f : ℝ → ℝ) (ζ : ℝ) :
    radialDiv3D f ζ = deriv f ζ + (2 / ζ) * f ζ := by
  rfl

/-- Alternating radial divergence-gradient tower `𝒟_j`: `𝒟_0 = id`, `𝒟_{n+1} = D_ζ ∘ 𝒟_n`
for even `n`, and `𝒟_{n+1} = ∂_ζ ∘ 𝒟_n` for odd `n`. -/
def radialGoodDeriv : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0 => id
  | n + 1 => fun f ↦
    if Even n then radialDiv3D (radialGoodDeriv n f)
    else deriv (radialGoodDeriv n f)

@[simp]
theorem radialGoodDeriv_zero (f : ℝ → ℝ) : radialGoodDeriv 0 f = f := by
  rfl

/-- Recursive unfolding of `radialGoodDeriv` at a successor index. -/
theorem radialGoodDeriv_succ (n : ℕ) (f : ℝ → ℝ) :
    radialGoodDeriv (n + 1) f =
      if Even n then radialDiv3D (radialGoodDeriv n f)
      else deriv (radialGoodDeriv n f) := by
  rfl

@[simp]
theorem radialGoodDeriv_one (f : ℝ → ℝ) : radialGoodDeriv 1 f = radialDiv3D f := by
  simp [radialGoodDeriv_succ]

@[simp]
theorem radialGoodDeriv_two (f : ℝ → ℝ) : radialGoodDeriv 2 f = deriv (radialDiv3D f) := by
  simp [radialGoodDeriv_succ]

/-- At an even step `n`, `radialGoodDeriv (n + 1)` applies `radialDiv3D`. -/
theorem radialGoodDeriv_succ_even {n : ℕ} (hn : Even n) (f : ℝ → ℝ) :
    radialGoodDeriv (n + 1) f = radialDiv3D (radialGoodDeriv n f) := by
  rw [radialGoodDeriv_succ, ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]

/-- At an odd step `n`, `radialGoodDeriv (n + 1)` applies `deriv`. -/
theorem radialGoodDeriv_succ_odd {n : ℕ} (hn : Odd n) (f : ℝ → ℝ) :
    radialGoodDeriv (n + 1) f = deriv (radialGoodDeriv n f) := by
  rw [radialGoodDeriv_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hn))]

/-- Shifted alternating radial derivative tower `𝒟̄_j`: `𝒟̄_0 = id` and `𝒟̄_{n+1} f = 𝒟_n (f')`. -/
def radialBarGoodDeriv : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0 => id
  | n + 1 => fun f ↦ radialGoodDeriv n (deriv f)

@[simp]
theorem radialBarGoodDeriv_zero (f : ℝ → ℝ) : radialBarGoodDeriv 0 f = f := by
  rfl

@[simp]
theorem radialBarGoodDeriv_succ (n : ℕ) (f : ℝ → ℝ) :
    radialBarGoodDeriv (n + 1) f = radialGoodDeriv n (deriv f) := by
  rfl

/-- Degenerate radial elliptic operator
`L_k f (ζ) = -w(ζ)^{-(1/κ + k)} ∂_ζ (w(ζ)^{1 + 1/κ + k} D_ζ f(ζ))`. -/
def radialEllipticOp (w : ℝ → ℝ) (κ : ℝ) (k : ℕ) (f : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  -(w ζ) ^ (-(1 / κ + (k : ℝ))) *
    deriv (fun r ↦ (w r) ^ (1 + 1 / κ + (k : ℝ)) * radialDiv3D f r) ζ

/-- Function-level unfolding of `radialEllipticOp`. -/
theorem radialEllipticOp_def (w : ℝ → ℝ) (κ : ℝ) (k : ℕ) (f : ℝ → ℝ) :
    radialEllipticOp w κ k f =
      fun ζ ↦ -(w ζ) ^ (-(1 / κ + (k : ℝ))) *
        deriv (fun r ↦ (w r) ^ (1 + 1 / κ + (k : ℝ)) * radialDiv3D f r) ζ := by
  rfl

@[simp]
theorem radialEllipticOp_apply (w : ℝ → ℝ) (κ : ℝ) (k : ℕ) (f : ℝ → ℝ) (ζ : ℝ) :
    radialEllipticOp w κ k f ζ =
      -(w ζ) ^ (-(1 / κ + (k : ℝ))) *
        deriv (fun r ↦ (w r) ^ (1 + 1 / κ + (k : ℝ)) * radialDiv3D f r) ζ := by
  rfl

/-- Dual degenerate radial elliptic operator
`L_k^* f (ζ) = -w(ζ)^{-(1/κ + k)} D_ζ (w(ζ)^{1 + 1/κ + k} f'(ζ))`. -/
def radialEllipticDualOp (w : ℝ → ℝ) (κ : ℝ) (k : ℕ) (f : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  -(w ζ) ^ (-(1 / κ + (k : ℝ))) *
    radialDiv3D (fun r ↦ (w r) ^ (1 + 1 / κ + (k : ℝ)) * deriv f r) ζ

/-- Function-level unfolding of `radialEllipticDualOp`. -/
theorem radialEllipticDualOp_def (w : ℝ → ℝ) (κ : ℝ) (k : ℕ) (f : ℝ → ℝ) :
    radialEllipticDualOp w κ k f =
      fun ζ ↦ -(w ζ) ^ (-(1 / κ + (k : ℝ))) *
        radialDiv3D (fun r ↦ (w r) ^ (1 + 1 / κ + (k : ℝ)) * deriv f r) ζ := by
  rfl

@[simp]
theorem radialEllipticDualOp_apply (w : ℝ → ℝ) (κ : ℝ) (k : ℕ) (f : ℝ → ℝ) (ζ : ℝ) :
    radialEllipticDualOp w κ k f ζ =
      -(w ζ) ^ (-(1 / κ + (k : ℝ))) *
        radialDiv3D (fun r ↦ (w r) ^ (1 + 1 / κ + (k : ℝ)) * deriv f r) ζ := by
  rfl

/-- Parity-alternating higher-order degenerate radial elliptic operator `ℒ_j`: equals
`radialEllipticOp` for even `j` and `radialEllipticDualOp` for odd `j`. -/
def radialHighOrderEllipticOp (w : ℝ → ℝ) (κ : ℝ) (j : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  if Even j then radialEllipticOp w κ j f else radialEllipticDualOp w κ j f

/-- Function-level unfolding of `radialHighOrderEllipticOp`. -/
theorem radialHighOrderEllipticOp_def (w : ℝ → ℝ) (κ : ℝ) (j : ℕ) (f : ℝ → ℝ) :
    radialHighOrderEllipticOp w κ j f =
      if Even j then radialEllipticOp w κ j f else radialEllipticDualOp w κ j f := by
  rfl

/-- At even order `j`, `radialHighOrderEllipticOp` reduces to `radialEllipticOp`. -/
theorem radialHighOrderEllipticOp_even {w : ℝ → ℝ} {κ : ℝ} {j : ℕ} (hj : Even j) (f : ℝ → ℝ) :
    radialHighOrderEllipticOp w κ j f = radialEllipticOp w κ j f := by
  rw [radialHighOrderEllipticOp_def, ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]

/-- At odd order `j`, `radialHighOrderEllipticOp` reduces to `radialEllipticDualOp`. -/
theorem radialHighOrderEllipticOp_odd {w : ℝ → ℝ} {κ : ℝ} {j : ℕ} (hj : Odd j) (f : ℝ → ℝ) :
    radialHighOrderEllipticOp w κ j f = radialEllipticDualOp w κ j f := by
  rw [radialHighOrderEllipticOp_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hj))]

/-- Away from the origin (`ζ ≠ 0`), the 3D radial divergence equals `ζ⁻² ∂_ζ (ζ² f(ζ))`. -/
theorem radialDiv3D_eq_inv_sq_deriv {f : ℝ → ℝ} {ζ : ℝ} (hζ : ζ ≠ 0)
    (hf : DifferentiableAt ℝ f ζ) :
    radialDiv3D f ζ = ζ⁻¹ ^ 2 * deriv (fun r ↦ r ^ 2 * f r) ζ := by
  have hpow : HasDerivAt (fun r : ℝ ↦ r ^ 2) ((2 : ℕ) * ζ ^ (2 - 1)) ζ := hasDerivAt_pow 2 ζ
  have hmul : HasDerivAt (fun r : ℝ ↦ r ^ 2 * f r)
      ((2 : ℕ) * ζ ^ (2 - 1) * f ζ + ζ ^ 2 * deriv f ζ) ζ :=
    hpow.mul hf.hasDerivAt
  rw [radialDiv3D_apply, hmul.deriv]
  field_simp
  ring

/-- Product rule for the 3D radial divergence operator. -/
theorem radialDiv3D_mul {f g : ℝ → ℝ} {ζ : ℝ}
    (hf : DifferentiableAt ℝ f ζ) (hg : DifferentiableAt ℝ g ζ) :
    radialDiv3D (fun r ↦ f r * g r) ζ = f ζ * radialDiv3D g ζ + deriv f ζ * g ζ := by
  have hmul : deriv (fun r ↦ f r * g r) ζ = deriv f ζ * g ζ + f ζ * deriv g ζ :=
    (hf.hasDerivAt.mul hg.hasDerivAt).deriv
  rw [radialDiv3D_apply, radialDiv3D_apply, hmul]
  ring

/-- Additivity of the 3D radial divergence operator at a point of differentiability. -/
theorem radialDiv3D_add {f g : ℝ → ℝ} {ζ : ℝ}
    (hf : DifferentiableAt ℝ f ζ) (hg : DifferentiableAt ℝ g ζ) :
    radialDiv3D (fun r ↦ f r + g r) ζ = radialDiv3D f ζ + radialDiv3D g ζ := by
  have hadd : deriv (fun r ↦ f r + g r) ζ = deriv f ζ + deriv g ζ :=
    (hf.hasDerivAt.add hg.hasDerivAt).deriv
  rw [radialDiv3D_apply, radialDiv3D_apply, radialDiv3D_apply, hadd]
  ring

/-- Scalar linearity of the 3D radial divergence operator at a point of differentiability. -/
theorem radialDiv3D_smul (c : ℝ) {f : ℝ → ℝ} {ζ : ℝ} (hf : DifferentiableAt ℝ f ζ) :
    radialDiv3D (fun r ↦ c * f r) ζ = c * radialDiv3D f ζ := by
  have hmul : deriv (fun r ↦ c * f r) ζ = c * deriv f ζ := deriv_const_mul c hf
  rw [radialDiv3D_apply, radialDiv3D_apply, hmul]
  ring

/-! ### 3. Admissible Radial Vector-Field Families -/

/-- Multiplication by the inverse radius `ζ ↦ ζ⁻¹ * f ζ`. -/
def radialInvMul (f : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  ζ⁻¹ * f ζ

/-- Function-level unfolding of `radialInvMul`. -/
theorem radialInvMul_def (f : ℝ → ℝ) :
    radialInvMul f = fun ζ ↦ ζ⁻¹ * f ζ := by
  rfl

@[simp]
theorem radialInvMul_apply (f : ℝ → ℝ) (ζ : ℝ) :
    radialInvMul f ζ = ζ⁻¹ * f ζ := by
  rfl

/-- The inductive family `𝒫_j` of admissible order-`j` radial differential operators:
even-to-odd steps apply either `radialDiv3D` or `radialInvMul`, and odd-to-even steps apply
`deriv`. -/
inductive IsRadialVF : ℕ → ((ℝ → ℝ) → (ℝ → ℝ)) → Prop
  | zero : IsRadialVF 0 id
  | oddDiv {j : ℕ} {P : (ℝ → ℝ) → (ℝ → ℝ)} :
      IsRadialVF (2 * j) P → IsRadialVF (2 * j + 1) (fun f ↦ radialDiv3D (P f))
  | oddInv {j : ℕ} {P : (ℝ → ℝ) → (ℝ → ℝ)} :
      IsRadialVF (2 * j) P → IsRadialVF (2 * j + 1) (fun f ↦ radialInvMul (P f))
  | evenDeriv {j : ℕ} {P : (ℝ → ℝ) → (ℝ → ℝ)} :
      IsRadialVF (2 * j + 1) P → IsRadialVF (2 * j + 2) (fun f ↦ deriv (P f))

/-- The shifted admissible radial vector-field family `𝒫̄_j`: `𝒫̄_0 = {id}` and
`𝒫̄_{n+1} = {W ∘ ∂_ζ | W ∈ 𝒫_n}`. -/
def IsBarRadialVF : ℕ → ((ℝ → ℝ) → (ℝ → ℝ)) → Prop
  | 0 => fun P ↦ P = id
  | n + 1 => fun P ↦ ∃ W, IsRadialVF n W ∧ P = fun f ↦ W (deriv f)

@[simp]
theorem isBarRadialVF_zero (P : (ℝ → ℝ) → (ℝ → ℝ)) :
    IsBarRadialVF 0 P ↔ P = id := by
  rfl

@[simp]
theorem isBarRadialVF_succ (n : ℕ) (P : (ℝ → ℝ) → (ℝ → ℝ)) :
    IsBarRadialVF (n + 1) P ↔ ∃ W, IsRadialVF n W ∧ P = fun f ↦ W (deriv f) := by
  rfl

/-- Every operator `radialGoodDeriv j` in the alternating radial tower belongs to `IsRadialVF j`. -/
theorem radialGoodDeriv_isRadialVF (j : ℕ) : IsRadialVF j (radialGoodDeriv j) := by
  induction j with
  | zero => exact IsRadialVF.zero
  | succ n ih =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h2 : k + k = 2 * k := by omega
      rw [h2] at ih ⊢
      have heq : radialGoodDeriv (2 * k + 1) = fun f ↦ radialDiv3D (radialGoodDeriv (2 * k) f) := by
        ext f ζ
        rw [radialGoodDeriv_succ_even ⟨k, by omega⟩]
      rw [heq]
      exact IsRadialVF.oddDiv ih
    · have heq : radialGoodDeriv (2 * k + 1 + 1) =
          fun f ↦ deriv (radialGoodDeriv (2 * k + 1) f) := by
        ext f ζ
        rw [radialGoodDeriv_succ_odd ⟨k, rfl⟩]
      rw [heq]
      exact IsRadialVF.evenDeriv ih

/-- Every shifted operator `radialBarGoodDeriv j` belongs to `IsBarRadialVF j`. -/
theorem radialBarGoodDeriv_isBarRadialVF (j : ℕ) : IsBarRadialVF j (radialBarGoodDeriv j) := by
  cases j with
  | zero => rfl
  | succ n => exact ⟨radialGoodDeriv n, radialGoodDeriv_isRadialVF n, rfl⟩

/-! ### 4. Weighted Radial `L²_{κ,i}` Inner Product, Norm and Sobolev Norms -/

/-- The radial weight density `ζ ↦ w(ζ)^{1/κ + i} ζ²` at derivative order `i`. -/
def radialWeightFunc (w : ℝ → ℝ) (κ : ℝ) (i : ℕ) (ζ : ℝ) : ℝ :=
  (w ζ) ^ (1 / κ + (i : ℝ)) * ζ ^ 2

/-- Function-level unfolding of `radialWeightFunc`. -/
theorem radialWeightFunc_def (w : ℝ → ℝ) (κ : ℝ) (i : ℕ) :
    radialWeightFunc w κ i = fun ζ ↦ (w ζ) ^ (1 / κ + (i : ℝ)) * ζ ^ 2 := by
  rfl

@[simp]
theorem radialWeightFunc_apply (w : ℝ → ℝ) (κ : ℝ) (i : ℕ) (ζ : ℝ) :
    radialWeightFunc w κ i ζ = (w ζ) ^ (1 / κ + (i : ℝ)) * ζ ^ 2 := by
  rfl

/-- The weighted Lebesgue measure on `(0, 1]` with radial physical-vacuum density
`radialWeightFunc w κ i`. -/
def radialWeightedMeasure (w : ℝ → ℝ) (κ : ℝ) (i : ℕ) : Measure ℝ :=
  (MeasureTheory.weightedLebesgue (radialWeightFunc w κ i)).restrict (Set.Ioc 0 1)

/-- Unfolding of `radialWeightedMeasure`. -/
theorem radialWeightedMeasure_def (w : ℝ → ℝ) (κ : ℝ) (i : ℕ) :
    radialWeightedMeasure w κ i =
      (MeasureTheory.weightedLebesgue (radialWeightFunc w κ i)).restrict (Set.Ioc 0 1) := by
  rfl

/-- Weighted radial `L²_{κ,i}` inner product on `(0, 1)`. -/
def radialInner (w : ℝ → ℝ) (κ : ℝ) (i : ℕ) (f g : ℝ → ℝ) : ℝ :=
  ∫ ζ in (0 : ℝ)..1, radialWeightFunc w κ i ζ * f ζ * g ζ

/-- Unfolding of `radialInner`. -/
theorem radialInner_def (w : ℝ → ℝ) (κ : ℝ) (i : ℕ) (f g : ℝ → ℝ) :
    radialInner w κ i f g = ∫ ζ in (0 : ℝ)..1, radialWeightFunc w κ i ζ * f ζ * g ζ := by
  rfl

/-- Squared weighted radial `L²_{κ,i}` norm on `(0, 1)`. -/
def radialNormSq (w : ℝ → ℝ) (κ : ℝ) (i : ℕ) (f : ℝ → ℝ) : ℝ :=
  radialInner w κ i f f

/-- Unfolding of `radialNormSq`. -/
theorem radialNormSq_def (w : ℝ → ℝ) (κ : ℝ) (i : ℕ) (f : ℝ → ℝ) :
    radialNormSq w κ i f = radialInner w κ i f f := by
  rfl

/-- Weighted radial `L²_{κ,i}` norm on `(0, 1)`. -/
def radialNorm (w : ℝ → ℝ) (κ : ℝ) (i : ℕ) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (radialNormSq w κ i f)

/-- Unfolding of `radialNorm`. -/
theorem radialNorm_def (w : ℝ → ℝ) (κ : ℝ) (i : ℕ) (f : ℝ → ℝ) :
    radialNorm w κ i f = Real.sqrt (radialNormSq w κ i f) := by
  rfl

/-- Squared order-`N` weighted radial Sobolev norm
`∑_{i=0}^N ‖𝒟_i f‖_{L²_{κ,i}}²`. -/
def radialBNormSq (w : ℝ → ℝ) (κ : ℝ) (N : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), radialNormSq w κ i (radialGoodDeriv i f)

/-- Unfolding of `radialBNormSq`. -/
theorem radialBNormSq_def (w : ℝ → ℝ) (κ : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    radialBNormSq w κ N f =
      ∑ i ∈ Finset.range (N + 1), radialNormSq w κ i (radialGoodDeriv i f) := by
  rfl

/-- Squared order-`m` weighted radial phase-space energy norm for a pair `(ψ₀, ψ₁)`. -/
def radialPhaseSpaceNormSq (w : ℝ → ℝ) (κ : ℝ) (m : ℕ) (ψ₀ ψ₁ : ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1),
    (radialNormSq w κ i (radialGoodDeriv i ψ₁) +
      radialNormSq w κ i (radialGoodDeriv i ψ₀) +
      radialNormSq w κ (i + 1) (radialGoodDeriv (i + 1) ψ₀))

/-- Unfolding of `radialPhaseSpaceNormSq`. -/
theorem radialPhaseSpaceNormSq_def (w : ℝ → ℝ) (κ : ℝ) (m : ℕ) (ψ₀ ψ₁ : ℝ → ℝ) :
    radialPhaseSpaceNormSq w κ m ψ₀ ψ₁ =
      ∑ i ∈ Finset.range (m + 1),
        (radialNormSq w κ i (radialGoodDeriv i ψ₁) +
          radialNormSq w κ i (radialGoodDeriv i ψ₀) +
          radialNormSq w κ (i + 1) (radialGoodDeriv (i + 1) ψ₀)) := by
  rfl

/-- Wherever `w ζ ≥ 0`, the radial weight density `radialWeightFunc w κ i ζ` is nonnegative. -/
theorem radialWeightFunc_nonneg {w : ℝ → ℝ} {ζ : ℝ} (hw : 0 ≤ w ζ) (κ : ℝ) (i : ℕ) :
    0 ≤ radialWeightFunc w κ i ζ :=
  mul_nonneg (Real.rpow_nonneg hw _) (sq_nonneg ζ)

/-- Symmetry of the weighted radial inner product. -/
theorem radialInner_symm (w : ℝ → ℝ) (κ : ℝ) (i : ℕ) (f g : ℝ → ℝ) :
    radialInner w κ i f g = radialInner w κ i g f := by
  simp only [radialInner_def]
  congr 1
  ext ζ
  ring

@[simp]
theorem radialInner_zero_left (w : ℝ → ℝ) (κ : ℝ) (i : ℕ) (g : ℝ → ℝ) :
    radialInner w κ i 0 g = 0 := by
  simp [radialInner_def]

@[simp]
theorem radialInner_zero_right (w : ℝ → ℝ) (κ : ℝ) (i : ℕ) (f : ℝ → ℝ) :
    radialInner w κ i f 0 = 0 := by
  simp [radialInner_def]

/-- Nonnegativity of `radialNormSq` when `w` is nonnegative on `(0, 1]`. -/
theorem radialNormSq_nonneg {w : ℝ → ℝ} (hw : ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ w ζ)
    (κ : ℝ) (i : ℕ) (f : ℝ → ℝ) :
    0 ≤ radialNormSq w κ i f := by
  rw [radialNormSq_def, radialInner_def]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro ζ hζ
  rcases eq_or_lt_of_le hζ.1 with rfl | hpos
  · simp [radialWeightFunc_apply]
  · have hwn : 0 ≤ radialWeightFunc w κ i ζ :=
      radialWeightFunc_nonneg (hw ζ ⟨hpos, hζ.2⟩) κ i
    have hsq : radialWeightFunc w κ i ζ * f ζ * f ζ = radialWeightFunc w κ i ζ * (f ζ) ^ 2 := by
      ring
    rw [hsq]
    exact mul_nonneg hwn (sq_nonneg _)

/-- Nonnegativity of the weighted radial norm `radialNorm`. -/
theorem radialNorm_nonneg (w : ℝ → ℝ) (κ : ℝ) (i : ℕ) (f : ℝ → ℝ) :
    0 ≤ radialNorm w κ i f :=
  Real.sqrt_nonneg _

/-- Squaring `radialNorm` recovers `radialNormSq` when `w ≥ 0` on `(0, 1]`. -/
theorem radialNorm_sq {w : ℝ → ℝ} (hw : ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ w ζ)
    (κ : ℝ) (i : ℕ) (f : ℝ → ℝ) :
    (radialNorm w κ i f) ^ 2 = radialNormSq w κ i f :=
  Real.sq_sqrt (radialNormSq_nonneg hw κ i f)

/-- Additivity of `radialInner` in its first argument under interval integrability. -/
theorem radialInner_add_left {w : ℝ → ℝ} {κ : ℝ} {i : ℕ} {f₁ f₂ g : ℝ → ℝ}
    (hf₁ : IntervalIntegrable (fun ζ ↦ radialWeightFunc w κ i ζ * f₁ ζ * g ζ) volume 0 1)
    (hf₂ : IntervalIntegrable (fun ζ ↦ radialWeightFunc w κ i ζ * f₂ ζ * g ζ) volume 0 1) :
    radialInner w κ i (f₁ + f₂) g = radialInner w κ i f₁ g + radialInner w κ i f₂ g := by
  rw [radialInner_def, radialInner_def, radialInner_def,
    ← intervalIntegral.integral_add hf₁ hf₂]
  congr 1
  ext ζ
  simp only [Pi.add_apply]
  ring

/-- Scalar linearity of `radialInner` in its first argument. -/
theorem radialInner_smul_left (w : ℝ → ℝ) (κ : ℝ) (i : ℕ) (c : ℝ) (f g : ℝ → ℝ) :
    radialInner w κ i (c • f) g = c * radialInner w κ i f g := by
  rw [radialInner_def, radialInner_def, ← intervalIntegral.integral_const_mul]
  congr 1
  ext ζ
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Nonnegativity of the higher-order weighted radial Sobolev norm `radialBNormSq`. -/
theorem radialBNormSq_nonneg {w : ℝ → ℝ} (hw : ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ w ζ)
    (κ : ℝ) (N : ℕ) (f : ℝ → ℝ) :
    0 ≤ radialBNormSq w κ N f := by
  rw [radialBNormSq_def]
  exact Finset.sum_nonneg fun i _ ↦ radialNormSq_nonneg hw κ i _

/-- Nonnegativity of the weighted radial phase-space energy norm `radialPhaseSpaceNormSq`. -/
theorem radialPhaseSpaceNormSq_nonneg {w : ℝ → ℝ} (hw : ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ w ζ)
    (κ : ℝ) (m : ℕ) (ψ₀ ψ₁ : ℝ → ℝ) :
    0 ≤ radialPhaseSpaceNormSq w κ m ψ₀ ψ₁ := by
  rw [radialPhaseSpaceNormSq_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h1 := radialNormSq_nonneg hw κ i (radialGoodDeriv i ψ₁)
  have h2 := radialNormSq_nonneg hw κ i (radialGoodDeriv i ψ₀)
  have h3 := radialNormSq_nonneg hw κ (i + 1) (radialGoodDeriv (i + 1) ψ₀)
  linarith

/-- Cauchy-Schwarz inequality for the weighted radial inner product `radialInner`. -/
theorem radialInner_cauchy_schwarz_sq {w : ℝ → ℝ} (hw : ∀ ζ ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ w ζ)
    {κ : ℝ} {i : ℕ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun ζ ↦ radialWeightFunc w κ i ζ * f ζ * f ζ) volume 0 1)
    (hfg : IntervalIntegrable (fun ζ ↦ radialWeightFunc w κ i ζ * f ζ * g ζ) volume 0 1)
    (hg : IntervalIntegrable (fun ζ ↦ radialWeightFunc w κ i ζ * g ζ * g ζ) volume 0 1) :
    (radialInner w κ i f g) ^ 2 ≤ radialNormSq w κ i f * radialNormSq w κ i g := by
  set A : ℝ := radialNormSq w κ i f
  set B : ℝ := radialInner w κ i f g
  set C : ℝ := radialNormSq w κ i g
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * B * t + C * t ^ 2 := by
    intro t
    have hnn : 0 ≤ radialNormSq w κ i (f + t • g) := radialNormSq_nonneg hw κ i (f + t • g)
    have hfg' : IntervalIntegrable (fun ζ ↦ radialWeightFunc w κ i ζ * (t • g) ζ * f ζ)
        volume 0 1 := by
      have : (fun ζ ↦ radialWeightFunc w κ i ζ * (t • g) ζ * f ζ) =
          fun ζ ↦ t * (radialWeightFunc w κ i ζ * f ζ * g ζ) := by
        ext ζ
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [this]
      exact hfg.const_mul t
    have hgg' : IntervalIntegrable (fun ζ ↦ radialWeightFunc w κ i ζ * (t • g) ζ * (t • g) ζ)
        volume 0 1 := by
      have : (fun ζ ↦ radialWeightFunc w κ i ζ * (t • g) ζ * (t • g) ζ) =
          fun ζ ↦ (t * t) * (radialWeightFunc w κ i ζ * g ζ * g ζ) := by
        ext ζ
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [this]
      exact hg.const_mul (t * t)
    have hftg : IntervalIntegrable (fun ζ ↦ radialWeightFunc w κ i ζ * f ζ * (t • g) ζ)
        volume 0 1 := by
      have : (fun ζ ↦ radialWeightFunc w κ i ζ * f ζ * (t • g) ζ) =
          fun ζ ↦ t * (radialWeightFunc w κ i ζ * f ζ * g ζ) := by
        ext ζ
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [this]
      exact hfg.const_mul t
    have hsum1 : IntervalIntegrable (fun ζ ↦ radialWeightFunc w κ i ζ * f ζ * (f + t • g) ζ)
        volume 0 1 := by
      have : (fun ζ ↦ radialWeightFunc w κ i ζ * f ζ * (f + t • g) ζ) =
          (fun ζ ↦ radialWeightFunc w κ i ζ * f ζ * f ζ) +
            (fun ζ ↦ radialWeightFunc w κ i ζ * f ζ * (t • g) ζ) := by
        ext ζ
        simp only [Pi.add_apply]
        ring
      rw [this]
      exact hf.add hftg
    have hsum2 : IntervalIntegrable (fun ζ ↦ radialWeightFunc w κ i ζ * (t • g) ζ * (f + t • g) ζ)
        volume 0 1 := by
      have : (fun ζ ↦ radialWeightFunc w κ i ζ * (t • g) ζ * (f + t • g) ζ) =
          (fun ζ ↦ radialWeightFunc w κ i ζ * (t • g) ζ * f ζ) +
            (fun ζ ↦ radialWeightFunc w κ i ζ * (t • g) ζ * (t • g) ζ) := by
        ext ζ
        simp only [Pi.add_apply]
        ring
      rw [this]
      exact hfg'.add hgg'
    have hexp : radialNormSq w κ i (f + t • g) = A + 2 * B * t + C * t ^ 2 := by
      rw [radialNormSq_def, radialInner_add_left hsum1 hsum2,
        radialInner_symm w κ i f (f + t • g), radialInner_add_left hf hfg',
        radialInner_symm w κ i (t • g) (f + t • g), radialInner_add_left hftg hgg',
        radialInner_smul_left, radialInner_symm w κ i f (t • g), radialInner_smul_left,
        radialInner_smul_left, radialInner_symm w κ i g (t • g), radialInner_smul_left,
        radialInner_symm w κ i g f]
      simp only [A, B, C, radialNormSq_def]
      ring
    linarith
  have hC_nn : 0 ≤ C := radialNormSq_nonneg hw κ i g
  rcases eq_or_lt_of_le hC_nn with hC0 | hCpos
  · have hB0 : B = 0 := by
      by_contra hBne
      have hval := hquad (-(A + 1) / (2 * B))
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hBne
      have hsimp : A + 2 * B * (-(A + 1) / (2 * B)) + C * (-(A + 1) / (2 * B)) ^ 2 = -1 := by
        rw [← hC0]
        field_simp
        ring
      linarith
    rw [hB0, ← hC0]
    norm_num
  · have hval := hquad (-B / C)
    have hCne : C ≠ 0 := ne_of_gt hCpos
    have hmul := mul_nonneg hval hCpos.le
    have hsimp : (A + 2 * B * (-B / C) + C * (-B / C) ^ 2) * C = A * C - B ^ 2 := by
      field_simp
      ring
    linarith

end WeightedSobolev

end
