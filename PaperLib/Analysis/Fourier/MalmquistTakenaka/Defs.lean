module

public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Malmquist–Takenaka Orthogonal Rational Functions and Differentiation Matrix

Two-sided Malmquist–Takenaka (Christov) rational system `{φ_n}_{n ∈ ℤ}` on `ℝ`, conjugation
symmetry, pointwise modulus identities, decay at infinity, smoothness, `L²(ℝ)` classes, positive
scale dilations `{φ_n^ν}_{n ∈ ℤ}`, three-term differential and weighted recurrences, and the
tridiagonal skew-Hermitian `(1, 1)`-banded differentiation matrix.

## Main declarations

* `MeasureTheory.malmquistTakenaka`, `MeasureTheory.malmquistTakenaka_def`,
  `MeasureTheory.malmquistTakenaka_eval_zero`, `MeasureTheory.malmquistTakenaka_zero`,
  `MeasureTheory.malmquistTakenaka_one`, `MeasureTheory.malmquistTakenaka_neg_one`:
  the rational modes `φ_n(x) = i^n √(2/π) (1 + 2ix)^n / (1 - 2ix)^(n+1)` and low-index forms.
* `MeasureTheory.conj_malmquistTakenaka`, `MeasureTheory.norm_malmquistTakenaka_eq`,
  `MeasureTheory.norm_malmquistTakenaka_le`, `MeasureTheory.tendsto_malmquistTakenaka_cocompact`,
  `MeasureTheory.contDiff_malmquistTakenaka`, `MeasureTheory.continuous_malmquistTakenaka`,
  `MeasureTheory.memLp_malmquistTakenaka`, `MeasureTheory.malmquistTakenakaLp`,
  `MeasureTheory.coeFn_malmquistTakenakaLp`: conjugation symmetry, modulus, regularity, decay,
  and `L²(ℝ)` embedding under standard Lean axioms.
* `MeasureTheory.scaledMalmquistTakenaka`, `MeasureTheory.scaledMalmquistTakenaka_def`,
  `MeasureTheory.scaledMalmquistTakenaka_one`, `MeasureTheory.scaledMalmquistTakenaka_of_nonpos`,
  `MeasureTheory.norm_scaledMalmquistTakenaka_eq`, `MeasureTheory.norm_scaledMalmquistTakenaka_le`,
  `MeasureTheory.contDiff_scaledMalmquistTakenaka`,
  `MeasureTheory.continuous_scaledMalmquistTakenaka`,
  `MeasureTheory.tendsto_scaledMalmquistTakenaka_cocompact`,
  `MeasureTheory.memLp_scaledMalmquistTakenaka`, `MeasureTheory.scaledMalmquistTakenakaLp`,
  `MeasureTheory.coeFn_scaledMalmquistTakenakaLp`: scale-dilated Malmquist–Takenaka modes.
* `MeasureTheory.hasDerivAt_malmquistTakenaka`, `MeasureTheory.deriv_malmquistTakenaka`,
  `MeasureTheory.hasDerivAt_scaledMalmquistTakenaka`,
  `MeasureTheory.deriv_scaledMalmquistTakenaka`, `MeasureTheory.mul_deriv_malmquistTakenaka`:
  three-term differential and weighted recurrences.
* `MeasureTheory.malmquistTakenakaDiffEntry`, `MeasureTheory.malmquistTakenakaDiffMatrix`,
  `MeasureTheory.conjTranspose_malmquistTakenakaDiffMatrix`,
  `MeasureTheory.malmquistTakenakaDiffMatrix_tridiagonal`,
  `MeasureTheory.isBanded_malmquistTakenakaDiffMatrix`: two-sided and `2N × 2N` truncated
  differentiation matrix, skew-Hermitian symmetry, and `(1, 1)`-bandedness.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Matrix Real Topology

namespace MeasureTheory

/-! ### 1. Definition, Symmetry, Modulus Bounds, Regularity, and `L²` Membership -/

section BasicDefs

private lemma one_add_two_mul_I_ne_zero (x : ℝ) : (1 : ℂ) + 2 * Complex.I * (x : ℂ) ≠ 0 :=
  fun h ↦ by have := congrArg Complex.re h; simp at this

private lemma one_sub_two_mul_I_ne_zero (x : ℝ) : (1 : ℂ) - 2 * Complex.I * (x : ℂ) ≠ 0 :=
  fun h ↦ by have := congrArg Complex.re h; simp at this

private lemma norm_one_sub_two_mul_I (x : ℝ) :
    ‖(1 : ℂ) - 2 * Complex.I * (x : ℂ)‖ = Real.sqrt (1 + 4 * x ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]; simp; ring_nf

/-- The `n`-th Malmquist–Takenaka function `φ_n(x) = i^n √(2/π) (1 + 2ix)^n / (1 - 2ix)^(n+1)`. -/
def malmquistTakenaka (n : ℤ) (x : ℝ) : ℂ :=
  Complex.I ^ n * Real.sqrt (2 / Real.pi) *
    (1 + 2 * Complex.I * (x : ℂ)) ^ n / (1 - 2 * Complex.I * (x : ℂ)) ^ (n + 1)

/-- Definitional unfolding of `MeasureTheory.malmquistTakenaka`. -/
theorem malmquistTakenaka_def (n : ℤ) (x : ℝ) :
    malmquistTakenaka n x = Complex.I ^ n * Real.sqrt (2 / Real.pi) *
      (1 + 2 * Complex.I * (x : ℂ)) ^ n / (1 - 2 * Complex.I * (x : ℂ)) ^ (n + 1) := by rfl

/-- Evaluation of `malmquistTakenaka n` at the origin `x = 0`. -/
@[simp] theorem malmquistTakenaka_eval_zero (n : ℤ) :
    malmquistTakenaka n 0 = Complex.I ^ n * Real.sqrt (2 / Real.pi) := by
  simp [malmquistTakenaka_def]

/-- Explicit closed form for `malmquistTakenaka 0`. -/
theorem malmquistTakenaka_zero (x : ℝ) :
    malmquistTakenaka 0 x = (Real.sqrt (2 / Real.pi) : ℂ) / (1 - 2 * Complex.I * (x : ℂ)) := by
  simp [malmquistTakenaka_def]

/-- Explicit closed form for `malmquistTakenaka 1`. -/
theorem malmquistTakenaka_one (x : ℝ) :
    malmquistTakenaka 1 x = Complex.I * (Real.sqrt (2 / Real.pi) : ℂ) *
      (1 + 2 * Complex.I * (x : ℂ)) / (1 - 2 * Complex.I * (x : ℂ)) ^ 2 := by
  simp [malmquistTakenaka_def, one_add_one_eq_two]

/-- Explicit closed form for `malmquistTakenaka (-1)`. -/
theorem malmquistTakenaka_neg_one (x : ℝ) :
    malmquistTakenaka (-1) x =
      -Complex.I * (Real.sqrt (2 / Real.pi) : ℂ) / (1 + 2 * Complex.I * (x : ℂ)) := by
  simp [malmquistTakenaka_def, div_eq_mul_inv, mul_comm]

/-- Conjugation symmetry: `conj (φ_n(x)) = i φ_{-n-1}(x)` for all `n : ℤ` and `x : ℝ`. -/
theorem conj_malmquistTakenaka (n : ℤ) (x : ℝ) :
    starRingEnd ℂ (malmquistTakenaka n x) = Complex.I * malmquistTakenaka (-n - 1) x := by
  have hu0 := one_add_two_mul_I_ne_zero x
  have hv0 := one_sub_two_mul_I_ne_zero x
  have hconj_u : starRingEnd ℂ ((1 : ℂ) + 2 * Complex.I * (x : ℂ)) =
      (1 : ℂ) - 2 * Complex.I * (x : ℂ) := by
    simp only [map_add, map_mul, map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring
  have hconj_v : starRingEnd ℂ ((1 : ℂ) - 2 * Complex.I * (x : ℂ)) =
      (1 : ℂ) + 2 * Complex.I * (x : ℂ) := by
    simp only [map_sub, map_mul, map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring
  have hi : (-Complex.I) ^ n = Complex.I * Complex.I ^ (-n - 1) := by
    have hinv : -Complex.I = Complex.I⁻¹ := by simp [Complex.inv_I]
    calc (-Complex.I) ^ n = Complex.I ^ (-n) := by rw [hinv, inv_zpow, zpow_neg]
      _ = Complex.I ^ ((-n - 1) + 1) := by congr 1; ring
      _ = Complex.I * Complex.I ^ (-n - 1) := by rw [zpow_add_one₀ Complex.I_ne_zero, mul_comm]
  rw [malmquistTakenaka_def, malmquistTakenaka_def, map_div₀, map_mul, map_mul, map_zpow₀,
    Complex.conj_I, Complex.conj_ofReal, map_zpow₀, map_zpow₀, hconj_u, hconj_v, hi,
    show -n - 1 + 1 = -n by ring]
  have hu_pow : ((1 : ℂ) + 2 * Complex.I * (x : ℂ)) ^ (-n - 1) =
      (((1 : ℂ) + 2 * Complex.I * (x : ℂ)) ^ (n + 1))⁻¹ := by
    rw [show -n - 1 = -(n + 1) by ring, zpow_neg]
  rw [hu_pow, zpow_neg]; field_simp [hu0, hv0]

/-- Exact pointwise modulus: `‖φ_n(x)‖ = √(2 / π) / √(1 + 4x²)`. -/
theorem norm_malmquistTakenaka_eq (n : ℤ) (x : ℝ) :
    ‖malmquistTakenaka n x‖ = Real.sqrt (2 / Real.pi) / Real.sqrt (1 + 4 * x ^ 2) := by
  have h1 : ‖(1 : ℂ) + 2 * Complex.I * (x : ℂ)‖ = Real.sqrt (1 + 4 * x ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp; ring_nf
  have hpos : Real.sqrt (1 + 4 * x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [malmquistTakenaka_def, norm_div, norm_mul, norm_mul, norm_zpow, Complex.norm_I, one_zpow,
    one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_zpow, norm_zpow, h1,
    norm_one_sub_two_mul_I, zpow_add_one₀ hpos, mul_comm (Real.sqrt (1 + 4 * x ^ 2) ^ n),
    mul_div_mul_right _ _ (zpow_ne_zero n hpos)]

/-- Uniform `L∞` bound: `‖φ_n(x)‖ ≤ √(2 / π)`. -/
theorem norm_malmquistTakenaka_le (n : ℤ) (x : ℝ) :
    ‖malmquistTakenaka n x‖ ≤ Real.sqrt (2 / Real.pi) := by
  rw [norm_malmquistTakenaka_eq]
  exact div_le_self (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr (by linarith [sq_nonneg x]))

/-- Every Malmquist–Takenaka function vanishes at infinity on `ℝ`. -/
theorem tendsto_malmquistTakenaka_cocompact (n : ℤ) :
    Tendsto (malmquistTakenaka n) (cocompact ℝ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_malmquistTakenaka_eq]
  rw [cocompact_eq_atBot_atTop]
  have hpow : Tendsto (fun x : ℝ ↦ |x| ^ 2) (atBot ⊔ atTop) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp
      (tendsto_sup.mpr ⟨tendsto_abs_atBot_atTop, tendsto_abs_atTop_atTop⟩)
  have hsq : Tendsto (fun x : ℝ ↦ 1 + 4 * x ^ 2) (atBot ⊔ atTop) atTop :=
    tendsto_atTop_add_const_left _ 1
      ((hpow.const_mul_atTop (r := (4 : ℝ)) (by norm_num)).congr fun x ↦ by simp [sq_abs])
  simpa using tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hsq)

private lemma contDiff_zpow_of_ne_zero {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f)
    (hf0 : ∀ x, f x ≠ 0) (m : ℤ) : ContDiff ℝ ⊤ (fun x ↦ f x ^ m) := by
  have hp : ∀ k : ℕ, ContDiff ℝ ⊤ (fun x ↦ f x ^ k) := fun k ↦ by
    induction k with
    | zero => simpa only [pow_zero] using contDiff_const
    | succ k ih => simpa only [pow_succ] using ih.mul hf
  cases m with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hp k
  | negSucc k => simpa only [zpow_negSucc] using (hp (k + 1)).fun_inv fun x ↦ pow_ne_zero _ (hf0 x)

/-- Every Malmquist–Takenaka function is smooth (and real-analytic) on `ℝ`. -/
@[fun_prop] theorem contDiff_malmquistTakenaka (n : ℤ) : ContDiff ℝ ⊤ (malmquistTakenaka n) := by
  have hu : ContDiff ℝ ⊤ (fun x : ℝ ↦ (1 : ℂ) + 2 * Complex.I * (x : ℂ)) :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hv : ContDiff ℝ ⊤ (fun x : ℝ ↦ (1 : ℂ) - 2 * Complex.I * (x : ℂ)) :=
    contDiff_const.sub (contDiff_const.mul Complex.ofRealCLM.contDiff)
  rw [show malmquistTakenaka n = fun x : ℝ ↦ (Complex.I ^ n * (Real.sqrt (2 / Real.pi) : ℂ) *
      (1 + 2 * Complex.I * (x : ℂ)) ^ n) * ((1 : ℂ) - 2 * Complex.I * (x : ℂ)) ^ (-(n + 1)) from
    funext fun x ↦ by rw [malmquistTakenaka_def, div_eq_mul_inv, ← zpow_neg]]
  exact (contDiff_const.mul (contDiff_zpow_of_ne_zero hu one_add_two_mul_I_ne_zero n)).mul
    (contDiff_zpow_of_ne_zero hv one_sub_two_mul_I_ne_zero (-(n + 1)))

/-- Every Malmquist–Takenaka function is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_malmquistTakenaka (n : ℤ) : Continuous (malmquistTakenaka n) :=
  (contDiff_malmquistTakenaka n).continuous

/-- Every Malmquist–Takenaka function belongs to `L²(ℝ)`. -/
theorem memLp_malmquistTakenaka (n : ℤ) : MemLp (malmquistTakenaka n) 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_malmquistTakenaka n).aestronglyMeasurable,
    show (fun x : ℝ ↦ ‖malmquistTakenaka n x‖ ^ 2) = fun x ↦ (2 / Real.pi) * (1 + (2 * x) ^ 2)⁻¹
      from funext fun x ↦ by rw [norm_malmquistTakenaka_eq, div_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]; ring]
  exact (integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)).const_mul _

/-- The `n`-th Malmquist–Takenaka function as an element of `L²(ℝ)`. -/
def malmquistTakenakaLp (n : ℤ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_malmquistTakenaka n).toLp (malmquistTakenaka n)

/-- Definitional unfolding of `MeasureTheory.malmquistTakenakaLp`. -/
theorem malmquistTakenakaLp_def (n : ℤ) :
    malmquistTakenakaLp n = (memLp_malmquistTakenaka n).toLp (malmquistTakenaka n) := by rfl

/-- Almost-everywhere equality between `malmquistTakenakaLp n` and `malmquistTakenaka n`. -/
theorem coeFn_malmquistTakenakaLp (n : ℤ) :
    ⇑(malmquistTakenakaLp n) =ᵐ[volume] malmquistTakenaka n :=
  (memLp_malmquistTakenaka n).coeFn_toLp

/-- Scaled Malmquist–Takenaka function `φ_n^ν(x) = (√ν)⁻¹ φ_n(x / ν)`. -/
def scaledMalmquistTakenaka (ν : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  (Real.sqrt ν : ℂ)⁻¹ * malmquistTakenaka n (x / ν)

/-- Definitional unfolding of `MeasureTheory.scaledMalmquistTakenaka`. -/
theorem scaledMalmquistTakenaka_def (ν : ℝ) (n : ℤ) (x : ℝ) :
    scaledMalmquistTakenaka ν n x = (Real.sqrt ν : ℂ)⁻¹ * malmquistTakenaka n (x / ν) := by rfl

/-- At unit scale `ν = 1`, `scaledMalmquistTakenaka 1 n x = malmquistTakenaka n x`. -/
@[simp, grind =] theorem scaledMalmquistTakenaka_one (n : ℤ) (x : ℝ) :
    scaledMalmquistTakenaka 1 n x = malmquistTakenaka n x := by simp [scaledMalmquistTakenaka_def]

/-- For nonpositive scale `ν ≤ 0`, `scaledMalmquistTakenaka ν n x = 0` under `√ν = 0`. -/
theorem scaledMalmquistTakenaka_of_nonpos {ν : ℝ} (hν : ν ≤ 0) (n : ℤ) (x : ℝ) :
    scaledMalmquistTakenaka ν n x = 0 := by
  simp [scaledMalmquistTakenaka_def, Real.sqrt_eq_zero_of_nonpos hν]

/-- Pointwise modulus of `scaledMalmquistTakenaka ν n x`. -/
theorem norm_scaledMalmquistTakenaka_eq (ν : ℝ) (n : ℤ) (x : ℝ) :
    ‖scaledMalmquistTakenaka ν n x‖ =
      (Real.sqrt ν)⁻¹ * Real.sqrt (2 / Real.pi) / Real.sqrt (1 + 4 * (x / ν) ^ 2) := by
  rw [scaledMalmquistTakenaka_def, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_malmquistTakenaka_eq, mul_div_assoc']

/-- Uniform bound `‖scaledMalmquistTakenaka ν n x‖ ≤ (√ν)⁻¹ * √(2 / π)`. -/
theorem norm_scaledMalmquistTakenaka_le (ν : ℝ) (n : ℤ) (x : ℝ) :
    ‖scaledMalmquistTakenaka ν n x‖ ≤ (Real.sqrt ν)⁻¹ * Real.sqrt (2 / Real.pi) := by
  rw [scaledMalmquistTakenaka_def, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (norm_malmquistTakenaka_le n (x / ν))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Smoothness of `scaledMalmquistTakenaka ν n` on `ℝ`. -/
@[fun_prop] theorem contDiff_scaledMalmquistTakenaka (ν : ℝ) (n : ℤ) :
    ContDiff ℝ ⊤ (scaledMalmquistTakenaka ν n) := by
  rw [show scaledMalmquistTakenaka ν n = fun x : ℝ ↦
      (Real.sqrt ν : ℂ)⁻¹ * malmquistTakenaka n (x / ν) from
    funext (scaledMalmquistTakenaka_def ν n)]
  exact contDiff_const.mul ((contDiff_malmquistTakenaka n).comp (contDiff_id.div_const ν))

/-- Continuity of `scaledMalmquistTakenaka ν n` on `ℝ`. -/
@[fun_prop] theorem continuous_scaledMalmquistTakenaka (ν : ℝ) (n : ℤ) :
    Continuous (scaledMalmquistTakenaka ν n) :=
  (contDiff_scaledMalmquistTakenaka ν n).continuous

/-- For `ν > 0`, `scaledMalmquistTakenaka ν n` vanishes at infinity on `ℝ`. -/
theorem tendsto_scaledMalmquistTakenaka_cocompact {ν : ℝ} (hν : 0 < ν) (n : ℤ) :
    Tendsto (scaledMalmquistTakenaka ν n) (cocompact ℝ) (𝓝 0) := by
  have hdiv : Tendsto (fun x : ℝ ↦ x / ν) (cocompact ℝ) (cocompact ℝ) := by
    rw [cocompact_eq_atBot_atTop]
    exact tendsto_sup.mpr
      ⟨(tendsto_id.atBot_mul_const (inv_pos.mpr hν)).mono_right le_sup_left,
        (tendsto_id.atTop_mul_const (inv_pos.mpr hν)).mono_right le_sup_right⟩
  have hmul := ((tendsto_malmquistTakenaka_cocompact n).comp hdiv).const_mul ((Real.sqrt ν : ℂ)⁻¹)
  rw [show scaledMalmquistTakenaka ν n = fun x : ℝ ↦
      (Real.sqrt ν : ℂ)⁻¹ * malmquistTakenaka n (x / ν) from
    funext (scaledMalmquistTakenaka_def ν n)]
  simpa [Function.comp_def] using hmul

/-- For `ν > 0`, `scaledMalmquistTakenaka ν n` belongs to `L²(ℝ)`. -/
theorem memLp_scaledMalmquistTakenaka {ν : ℝ} (hν : 0 < ν) (n : ℤ) :
    MemLp (scaledMalmquistTakenaka ν n) 2 (volume : Measure ℝ) := by
  have hasm : AEStronglyMeasurable (scaledMalmquistTakenaka ν n) volume :=
    (continuous_scaledMalmquistTakenaka ν n).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hasm,
    show (fun x : ℝ ↦ ‖scaledMalmquistTakenaka ν n x‖ ^ 2) =
      fun x : ℝ ↦ (ν⁻¹ * (2 / Real.pi)) * (1 + (2 / ν * x) ^ 2)⁻¹ from funext fun x ↦ by
    rw [norm_scaledMalmquistTakenaka_eq ν, div_pow, mul_pow, inv_pow,
      Real.sq_sqrt hν.le, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring]
  exact (integrable_inv_one_add_sq.comp_mul_left' (div_ne_zero two_ne_zero hν.ne')).const_mul _

/-- For `ν > 0`, the `n`-th scaled Malmquist–Takenaka function in `L²(ℝ)`. -/
def scaledMalmquistTakenakaLp {ν : ℝ} (hν : 0 < ν) (n : ℤ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_scaledMalmquistTakenaka hν n).toLp (scaledMalmquistTakenaka ν n)

/-- Definitional unfolding of `MeasureTheory.scaledMalmquistTakenakaLp`. -/
theorem scaledMalmquistTakenakaLp_def {ν : ℝ} (hν : 0 < ν) (n : ℤ) :
    scaledMalmquistTakenakaLp hν n =
      (memLp_scaledMalmquistTakenaka hν n).toLp (scaledMalmquistTakenaka ν n) := by rfl

/-- Almost-everywhere equality between `scaledMalmquistTakenakaLp hν n` and
`scaledMalmquistTakenaka ν n`. -/
theorem coeFn_scaledMalmquistTakenakaLp {ν : ℝ} (hν : 0 < ν) (n : ℤ) :
    ⇑(scaledMalmquistTakenakaLp hν n) =ᵐ[volume] scaledMalmquistTakenaka ν n :=
  (memLp_scaledMalmquistTakenaka hν n).coeFn_toLp

end BasicDefs

/-! ### 2. Differential Recurrences and Tridiagonal Differentiation Matrix -/

section Calculus

private lemma malmquistTakenaka_eq_factor (m : ℤ) (x : ℝ) : malmquistTakenaka m x =
    Complex.I ^ m * (Real.sqrt (2 / Real.pi) : ℂ) * (1 + 2 * Complex.I * (x : ℂ)) ^ m *
      (1 - 2 * Complex.I * (x : ℂ)) ^ (-(m + 1)) := by
  rw [malmquistTakenaka_def, div_eq_mul_inv, ← zpow_neg]

private lemma malmquistTakenaka_triplet (n : ℤ) (x : ℝ) :
    let u : ℂ := 1 + 2 * Complex.I * (x : ℂ); let v : ℂ := 1 - 2 * Complex.I * (x : ℂ)
    let a : ℂ := Complex.I ^ (n - 1) * (Real.sqrt (2 / Real.pi) : ℂ) * u ^ (n - 1) * v ^ (-(n + 2))
    malmquistTakenaka (n - 1) x = a * v ^ 2 ∧ malmquistTakenaka n x = a * (Complex.I * u * v) ∧
      malmquistTakenaka (n + 1) x = a * (-u ^ 2) := by
  intro u v a; have hu0 := one_add_two_mul_I_ne_zero x; have hv0 := one_sub_two_mul_I_ne_zero x
  refine ⟨?_, ?_, ?_⟩ <;> rw [malmquistTakenaka_eq_factor] <;> dsimp only [a]
  · rw [show -((n - 1) + 1) = -(n + 2) + 2 by ring, zpow_add₀ hv0]; norm_cast; ring
  · rw [show Complex.I ^ n = Complex.I ^ (n - 1) * Complex.I by
      rw [← zpow_add_one₀ Complex.I_ne_zero]; congr 1; ring,
      show u ^ n = u ^ (n - 1) * u by rw [← zpow_add_one₀ hu0]; congr 1; ring,
      show v ^ (-(n + 1)) = v ^ (-(n + 2)) * v by rw [← zpow_add_one₀ hv0]; congr 1; ring]; ring
  · rw [show -(n + 1 + 1) = -(n + 2) by ring, show (n + 1 : ℤ) = (n - 1) + 2 by ring,
      zpow_add₀ Complex.I_ne_zero, zpow_add₀ hu0]; norm_cast; simp [Complex.I_sq]; ring

/-- Exact derivative: `φ_n'(x) = -n φ_{n-1}(x) + i (2n + 1) φ_n(x) + (n + 1) φ_{n+1}(x)`. -/
theorem hasDerivAt_malmquistTakenaka (n : ℤ) (x : ℝ) :
    HasDerivAt (malmquistTakenaka n) (-(n : ℂ) * malmquistTakenaka (n - 1) x +
      Complex.I * (2 * (n : ℂ) + 1) * malmquistTakenaka n x +
      ((n : ℂ) + 1) * malmquistTakenaka (n + 1) x) x := by
  let uc : ℂ → ℂ := fun z ↦ 1 + 2 * Complex.I * z; let vc : ℂ → ℂ := fun z ↦ 1 - 2 * Complex.I * z
  have huc : HasDerivAt uc (2 * Complex.I) (x : ℂ) := by
    simpa only [id_eq, mul_one, zero_add] using!
      ((hasDerivAt_id (x : ℂ)).const_mul (2 * Complex.I)).const_add 1
  have hvc : HasDerivAt vc (-(2 * Complex.I)) (x : ℂ) := by
    simpa only [id_eq, mul_one, zero_sub] using!
      ((hasDerivAt_id (x : ℂ)).const_mul (2 * Complex.I)).const_sub 1
  have hu_pow : HasDerivAt (fun z : ℂ ↦ uc z ^ n)
      ((n : ℂ) * uc (x : ℂ) ^ (n - 1) * (2 * Complex.I)) (x : ℂ) := by
    simpa only [Function.comp_def] using!
      (hasDerivAt_zpow n (uc (x : ℂ)) (Or.inl (one_add_two_mul_I_ne_zero x))).comp _ huc
  have hv_pow : HasDerivAt (fun z : ℂ ↦ vc z ^ (-(n + 1)))
      ((-(n + 1 : ℂ)) * vc (x : ℂ) ^ (-(n + 1) - 1) * (-(2 * Complex.I))) (x : ℂ) := by
    simpa only [Function.comp_def, Int.cast_neg, Int.cast_add, Int.cast_one] using!
      (hasDerivAt_zpow (-(n + 1)) (vc (x : ℂ)) (Or.inl (one_sub_two_mul_I_ne_zero x))).comp _ hvc
  have hprod := ((hu_pow.mul hv_pow).const_mul
    (Complex.I ^ n * (Real.sqrt (2 / Real.pi) : ℂ))).comp_ofReal
  nth_rw 1 [show malmquistTakenaka n = fun y : ℝ ↦ Complex.I ^ n * (Real.sqrt (2 / Real.pi) : ℂ) *
      (uc (y : ℂ) ^ n * vc (y : ℂ) ^ (-(n + 1))) from
    funext fun y ↦ by rw [malmquistTakenaka_eq_factor n y]; simp [uc, vc, mul_assoc]]
  refine hprod.congr_deriv ?_; dsimp only [uc, vc]
  obtain ⟨hm1, h0, hp1⟩ := malmquistTakenaka_triplet n x; rw [hm1, h0, hp1]
  set u : ℂ := 1 + 2 * Complex.I * (x : ℂ); set v : ℂ := 1 - 2 * Complex.I * (x : ℂ)
  rw [show Complex.I ^ n = Complex.I ^ (n - 1) * Complex.I by
      rw [← zpow_add_one₀ Complex.I_ne_zero]; congr 1; ring,
    show u ^ n = u ^ (n - 1) * u by
      rw [← zpow_add_one₀ (one_add_two_mul_I_ne_zero x)]; congr 1; ring,
    show v ^ (-(n + 1)) = v ^ (-(n + 2)) * v by
      rw [← zpow_add_one₀ (one_sub_two_mul_I_ne_zero x)]; congr 1; ring,
    show v ^ (-(n + 1) - 1) = v ^ (-(n + 2)) by rw [show -(n + 1) - 1 = -(n + 2) by ring],
    show 2 * Complex.I = (u + v) * Complex.I by rw [show u + v = 2 by simp only [u, v]; ring]]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Pointwise derivative formula for `malmquistTakenaka n` on `ℝ`. -/
theorem deriv_malmquistTakenaka (n : ℤ) (x : ℝ) :
    deriv (malmquistTakenaka n) x = -(n : ℂ) * malmquistTakenaka (n - 1) x +
      Complex.I * (2 * (n : ℂ) + 1) * malmquistTakenaka n x +
      ((n : ℂ) + 1) * malmquistTakenaka (n + 1) x := (hasDerivAt_malmquistTakenaka n x).deriv

/-- Derivative recurrence for the scaled Malmquist–Takenaka mode `φ_n^ν` when `ν ≠ 0`. -/
theorem hasDerivAt_scaledMalmquistTakenaka (ν : ℝ) (n : ℤ) (x : ℝ) :
    HasDerivAt (scaledMalmquistTakenaka ν n)
      ((ν : ℂ)⁻¹ * (-(n : ℂ) * scaledMalmquistTakenaka ν (n - 1) x +
        Complex.I * (2 * (n : ℂ) + 1) * scaledMalmquistTakenaka ν n x +
        ((n : ℂ) + 1) * scaledMalmquistTakenaka ν (n + 1) x)) x := by
  have hcomp := ((hasDerivAt_malmquistTakenaka n (x / ν)).scomp x
    ((hasDerivAt_id x).div_const ν)).const_mul ((Real.sqrt ν : ℂ)⁻¹)
  rw [show scaledMalmquistTakenaka ν n = fun y : ℝ ↦
      (Real.sqrt ν : ℂ)⁻¹ * malmquistTakenaka n (y / ν) from
    funext (scaledMalmquistTakenaka_def ν n)]
  refine hcomp.congr_deriv ?_
  simp only [scaledMalmquistTakenaka_def, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
  ring

/-- Pointwise derivative formula for `scaledMalmquistTakenaka ν n` on `ℝ`. -/
theorem deriv_scaledMalmquistTakenaka (ν : ℝ) (n : ℤ) (x : ℝ) :
    deriv (scaledMalmquistTakenaka ν n) x =
      (ν : ℂ)⁻¹ * (-(n : ℂ) * scaledMalmquistTakenaka ν (n - 1) x +
        Complex.I * (2 * (n : ℂ) + 1) * scaledMalmquistTakenaka ν n x +
        ((n : ℂ) + 1) * scaledMalmquistTakenaka ν (n + 1) x) :=
  (hasDerivAt_scaledMalmquistTakenaka ν n x).deriv

/-- Weighted differential recurrence:
`x φ_n'(x) = -(n / 2) i φ_{n-1}(x) - (1 / 2) φ_n(x) - ((n + 1) / 2) i φ_{n+1}(x)`. -/
theorem mul_deriv_malmquistTakenaka (n : ℤ) (x : ℝ) :
    (x : ℂ) * deriv (malmquistTakenaka n) x = -((n : ℂ) / 2) * Complex.I *
      malmquistTakenaka (n - 1) x - (1 / 2 : ℂ) * malmquistTakenaka n x -
      (((n : ℂ) + 1) / 2) * Complex.I * malmquistTakenaka (n + 1) x := by
  rw [deriv_malmquistTakenaka]; obtain ⟨hm1, h0, hp1⟩ := malmquistTakenaka_triplet n x
  rw [hm1, h0, hp1]
  set u : ℂ := 1 + 2 * Complex.I * (x : ℂ); set v : ℂ := 1 - 2 * Complex.I * (x : ℂ)
  nth_rw 1 [show (x : ℂ) = (-Complex.I / 4) * (u - v) by
    simp only [u, v]; linear_combination (x : ℂ) * (by simp [Complex.I_sq] : Complex.I ^ 2 + 1 = 0)]
  ring_nf; simp only [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]; ring

/-- Entry `D_{j, k}` of the two-sided Malmquist–Takenaka differentiation matrix. -/
def malmquistTakenakaDiffEntry (j k : ℤ) : ℂ :=
  (if j = k - 1 then -(k : ℂ) else 0) + (if j = k then Complex.I * (2 * (k : ℂ) + 1) else 0) +
    (if j = k + 1 then (k : ℂ) + 1 else 0)

/-- Definitional unfolding of `MeasureTheory.malmquistTakenakaDiffEntry`. -/
theorem malmquistTakenakaDiffEntry_def (j k : ℤ) :
    malmquistTakenakaDiffEntry j k = (if j = k - 1 then -(k : ℂ) else 0) +
      (if j = k then Complex.I * (2 * (k : ℂ) + 1) else 0) +
      (if j = k + 1 then (k : ℂ) + 1 else 0) := by rfl

/-- Diagonal entry `D_{k, k} = i (2k + 1)`. -/
@[simp, grind =] theorem malmquistTakenakaDiffEntry_self (k : ℤ) :
    malmquistTakenakaDiffEntry k k = Complex.I * (2 * (k : ℂ) + 1) := by
  rw [malmquistTakenakaDiffEntry_def]; split_ifs <;> first | omega | simp

/-- Superdiagonal entry `D_{k-1, k} = -k`. -/
@[simp] theorem malmquistTakenakaDiffEntry_sub_one (k : ℤ) :
    malmquistTakenakaDiffEntry (k - 1) k = -(k : ℂ) := by
  rw [malmquistTakenakaDiffEntry_def]; split_ifs <;> first | omega | ring

/-- Subdiagonal entry `D_{k+1, k} = k + 1`. -/
@[simp] theorem malmquistTakenakaDiffEntry_add_one (k : ℤ) :
    malmquistTakenakaDiffEntry (k + 1) k = (k : ℂ) + 1 := by
  rw [malmquistTakenakaDiffEntry_def]; split_ifs <;> first | omega | ring

/-- Tridiagonality: entries with `|j - k| > 1` vanish. -/
@[simp] theorem malmquistTakenakaDiffEntry_of_one_lt_natAbs {j k : ℤ}
    (h : 1 < Int.natAbs (j - k)) : malmquistTakenakaDiffEntry j k = 0 := by
  rw [malmquistTakenakaDiffEntry_def]; split_ifs <;> first | omega | ring

/-- Skew-Hermitian symmetry: `D_{j, k} = -conj (D_{k, j})`. -/
theorem malmquistTakenakaDiffEntry_skew (j k : ℤ) :
    malmquistTakenakaDiffEntry j k = -starRingEnd ℂ (malmquistTakenakaDiffEntry k j) := by
  rcases lt_trichotomy (j - k) (-1) with hlt | heq | hgt
  · simp [show 1 < Int.natAbs (j - k) by omega, show 1 < Int.natAbs (k - j) by omega]
  · have hkj : malmquistTakenakaDiffEntry k (k - 1) = (k : ℂ) := by
      nth_rw 1 [show k = (k - 1) + 1 by ring]
      rw [malmquistTakenakaDiffEntry_add_one]; push_cast; ring
    rw [show j = k - 1 by omega, malmquistTakenakaDiffEntry_sub_one, hkj]; simp
  · rcases lt_trichotomy (j - k) 0 with hlt0 | heq0 | hgt0
    · omega
    · have hj : j = k := by omega
      subst hj; rw [malmquistTakenakaDiffEntry_self, map_mul, Complex.conj_I, map_add, map_mul,
        map_one, map_ofNat, map_intCast]; ring
    · rcases eq_or_lt_of_le (by omega : 1 ≤ j - k) with heq1 | hgt1
      · have hkj : malmquistTakenakaDiffEntry k (k + 1) = -((k : ℂ) + 1) := by
          nth_rw 1 [show k = (k + 1) - 1 by ring]
          rw [malmquistTakenakaDiffEntry_sub_one, Int.cast_add, Int.cast_one]
        rw [show j = k + 1 by omega, malmquistTakenakaDiffEntry_add_one, hkj, map_neg, map_add,
          map_intCast, map_one]; ring
      · simp [show 1 < Int.natAbs (j - k) by omega, show 1 < Int.natAbs (k - j) by omega]

/-- Expansion of `deriv (malmquistTakenaka n) x` via `malmquistTakenakaDiffEntry`. -/
theorem deriv_malmquistTakenaka_eq_sum_diffEntry (n : ℤ) (x : ℝ) :
    deriv (malmquistTakenaka n) x =
      ∑ j ∈ Finset.Icc (n - 1) (n + 1),
        malmquistTakenakaDiffEntry j n * malmquistTakenaka j x := by
  have hIcc : Finset.Icc (n - 1) (n + 1) = {n - 1, n, n + 1} := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hIcc, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
    Finset.sum_singleton, malmquistTakenakaDiffEntry_sub_one, malmquistTakenakaDiffEntry_self,
    malmquistTakenakaDiffEntry_add_one, deriv_malmquistTakenaka]
  ring

/-- The `2N × 2N` truncated differentiation matrix `D` indexed by `i ↦ (i : ℤ) - N`. -/
def malmquistTakenakaDiffMatrix (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.of fun i j : Fin (2 * N) ↦ malmquistTakenakaDiffEntry ((i : ℤ) - N) ((j : ℤ) - N)

/-- Definitional unfolding of `MeasureTheory.malmquistTakenakaDiffMatrix`. -/
theorem malmquistTakenakaDiffMatrix_def (N : ℕ) :
    malmquistTakenakaDiffMatrix N = Matrix.of fun i j : Fin (2 * N) ↦
      malmquistTakenakaDiffEntry ((i : ℤ) - N) ((j : ℤ) - N) := by rfl

/-- Entry evaluation of `MeasureTheory.malmquistTakenakaDiffMatrix`. -/
@[simp, grind =] theorem malmquistTakenakaDiffMatrix_apply (N : ℕ) (i j : Fin (2 * N)) :
    malmquistTakenakaDiffMatrix N i j =
      malmquistTakenakaDiffEntry ((i : ℤ) - N) ((j : ℤ) - N) := by rfl

/-- The truncated differentiation matrix is skew-Hermitian: `Dᴴ = -D`. -/
@[simp] theorem conjTranspose_malmquistTakenakaDiffMatrix (N : ℕ) :
    (malmquistTakenakaDiffMatrix N)ᴴ = -malmquistTakenakaDiffMatrix N := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.neg_apply,
    malmquistTakenakaDiffMatrix_apply, star_def]
  rw [malmquistTakenakaDiffEntry_skew ((j : ℤ) - N) ((i : ℤ) - N)]; simp

/-- Off-tridiagonal entries of `malmquistTakenakaDiffMatrix N` vanish when `1 < |i - j|`. -/
theorem malmquistTakenakaDiffMatrix_tridiagonal (N : ℕ) {i j : Fin (2 * N)}
    (h : 1 < Int.natAbs ((i : ℤ) - j)) : malmquistTakenakaDiffMatrix N i j = 0 := by
  rw [malmquistTakenakaDiffMatrix_apply]; apply malmquistTakenakaDiffEntry_of_one_lt_natAbs
  convert h using 2; ring

/-- The truncated Malmquist–Takenaka differentiation matrix is `(1, 1)`-banded. -/
theorem isBanded_malmquistTakenakaDiffMatrix (N : ℕ) :
    (malmquistTakenakaDiffMatrix N).IsBanded 1 1 := by
  rw [Matrix.isBanded_def]
  intro i j hij
  exact malmquistTakenakaDiffMatrix_tridiagonal N (by omega)

end Calculus

end MeasureTheory
