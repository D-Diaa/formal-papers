module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Dual

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Range Majorization and Adjoint-Range Duality

Given continuous real-linear operators `A : T →L[ℝ] W` and `ψ : T →L[ℝ] E` between real normed
spaces, a fundamental question in operator theory, PDE observability, and optimal control is when
`ψ` is quantitatively majorized by `A` in norm (`∃ C : ℝ≥0, ∀ x, ‖ψ x‖ ≤ C * ‖A x‖`), and how
that majorization relates to the range of the Banach transpose (precomposition on continuous duals)
`ContinuousLinearMap.precomp ℝ A : StrongDual ℝ W →L[ℝ] StrongDual ℝ T`.

This module introduces the squared Rayleigh-type range-ratio infimum `rangeRatioInf A ψ : ℝ≥0∞`
over `{x : T | ψ x ≠ 0}`, develops its algebra and order API, and establishes the equivalence
between strict positivity `0 < rangeRatioInf A ψ`, uniform norm majorization
`∃ C : ℝ≥0, ∀ x, ‖ψ x‖ ≤ C * ‖A x‖`, continuity of the induced functional along the algebraic
partial inverse `rangeInvLinearMap` on `A.range` when `A` is injective, membership in the scalar
transpose range (`ψ ∈ (precomp ℝ A).range` for `ψ : StrongDual ℝ T` via Hahn–Banach), and inclusion
of transpose ranges (`(precomp ℝ ψ).range ≤ (precomp ℝ A).range` for vector-valued `ψ : T →L[ℝ] E`
via Banach–Steinhaus). Concrete positive majorization (private witness) and kernel-leakage sharpness
examples on `EuclideanSpace ℝ (Fin 2)` illustrate both regimes.

All results are proved under standard Lean axioms.

## Main declarations

All public declarations live in `namespace PaperLib.ContinuousLinearMap`:

* `PaperLib.ContinuousLinearMap.rangeRatioInf`: squared norm-ratio infimum
  `⨅ (x : T) (_ : ψ x ≠ 0), ((‖A x‖₊ : ℝ≥0∞) ^ 2) / ((‖ψ x‖₊ : ℝ≥0∞) ^ 2)` valued in `ℝ≥0∞`.
* `PaperLib.ContinuousLinearMap.rangeRatioInf_def`,
  `PaperLib.ContinuousLinearMap.rangeRatioInf_zero_right`,
  `PaperLib.ContinuousLinearMap.rangeRatioInf_eq_top_of_eq_zero`,
  `PaperLib.ContinuousLinearMap.rangeRatioInf_eq_zero_of_not_ker_le`,
  `PaperLib.ContinuousLinearMap.le_rangeRatioInf_of_forall_norm_le`,
  `PaperLib.ContinuousLinearMap.norm_le_of_le_rangeRatioInf`,
  `PaperLib.ContinuousLinearMap.rangeRatioInf_pos_iff_exists_norm_le`: complete algebraic and
  quantitative API for `rangeRatioInf`.
* `PaperLib.ContinuousLinearMap.mem_range_precomp_iff_exists_norm_le`,
  `PaperLib.ContinuousLinearMap.rangeRatioInf_pos_iff_mem_range_precomp`: scalar adjoint-range
  majorization characterizing membership in `(precomp ℝ A).range` via Hahn–Banach extension from
  `A.range`.
* `PaperLib.ContinuousLinearMap.rangeInvLinearMap`,
  `PaperLib.ContinuousLinearMap.rangeInvLinearMap_def`,
  `PaperLib.ContinuousLinearMap.rangeInvLinearMap_apply_self`,
  `PaperLib.ContinuousLinearMap.apply_rangeInvLinearMap`,
  `PaperLib.ContinuousLinearMap.mem_range_precomp_iff_continuous_comp_rangeInvLinearMap`,
  `PaperLib.ContinuousLinearMap.rangeRatioInf_pos_iff_continuous_comp_rangeInvLinearMap`: algebraic
  partial inverse on `A.range` for injective `A`, and characterization of scalar adjoint-range
  membership by continuity of `ψ.toLinearMap.comp (rangeInvLinearMap A hA)`.
* `PaperLib.ContinuousLinearMap.range_precomp_le_range_precomp_iff_exists_norm_le`,
  `PaperLib.ContinuousLinearMap.rangeRatioInf_pos_iff_range_precomp_le`: Douglas-type vector-valued
  transpose-range inclusion `(precomp ℝ ψ).range ≤ (precomp ℝ A).range` via Banach–Steinhaus on
  `StrongDual ℝ E`.
* `PaperLib.ContinuousLinearMap.euclideanFinTwo_rangeRatioInf_eq_zero_counterexample`: concrete
  kernel-leakage sharpness counterexample on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open Function Set Topology
open scoped NNReal ENNReal

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### Squared Range-Ratio Infimum and Norm Majorization -/

section RangeRatioInf

variable {T W E : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The squared norm-ratio infimum
`⨅ (x : T) (_ : ψ x ≠ 0), ((‖A x‖₊ : ℝ≥0∞) ^ 2) / ((‖ψ x‖₊ : ℝ≥0∞) ^ 2)` measuring the sharpest
relative lower bound of `A : T →L[ℝ] W` against `ψ : T →L[ℝ] E`. Valued in `ℝ≥0∞`, this quantity
equals `∞` when `ψ = 0`, equals `0` whenever `ker A` is not contained in `ker ψ` or `A` fails to
uniformly majorize `ψ`, and is strictly positive if and only if `∃ C : ℝ≥0, ∀ x, ‖ψ x‖ ≤ C * ‖A x‖`.
-/
noncomputable def rangeRatioInf (A : T →L[ℝ] W) (ψ : T →L[ℝ] E) : ℝ≥0∞ :=
  ⨅ (x : T) (_ : ψ x ≠ 0), ((‖A x‖₊ : ℝ≥0∞) ^ 2) / ((‖ψ x‖₊ : ℝ≥0∞) ^ 2)

/-- Definitional unfolding of `rangeRatioInf`. -/
theorem rangeRatioInf_def (A : T →L[ℝ] W) (ψ : T →L[ℝ] E) :
    rangeRatioInf A ψ =
      ⨅ (x : T) (_ : ψ x ≠ 0), ((‖A x‖₊ : ℝ≥0∞) ^ 2) / ((‖ψ x‖₊ : ℝ≥0∞) ^ 2) := by
  rfl

/-- When `ψ = 0`, the indexing set `{x : T | ψ x ≠ 0}` is empty, so `rangeRatioInf A 0 = ∞`. -/
@[simp, grind =]
theorem rangeRatioInf_zero_right (A : T →L[ℝ] W) :
    rangeRatioInf A (0 : T →L[ℝ] E) = ∞ := by
  simp [rangeRatioInf]

/-- If `ψ = 0`, then `rangeRatioInf A ψ = ∞`. -/
theorem rangeRatioInf_eq_top_of_eq_zero (A : T →L[ℝ] W) {ψ : T →L[ℝ] E} (hψ : ψ = 0) :
    rangeRatioInf A ψ = ∞ := by
  subst hψ
  exact rangeRatioInf_zero_right A

/-- Kernel-leakage obstruction: if `A.ker` is not contained in `ψ.ker`, there exists `x : T` with
`A x = 0` and `ψ x ≠ 0`, forcing `rangeRatioInf A ψ = 0`. -/
theorem rangeRatioInf_eq_zero_of_not_ker_le {A : T →L[ℝ] W} {ψ : T →L[ℝ] E}
    (hker : ¬ A.ker ≤ ψ.ker) : rangeRatioInf A ψ = 0 := by
  have ⟨x, hxA_mem, hxψ_mem⟩ : ∃ x : T, x ∈ A.ker ∧ x ∉ ψ.ker := by
    by_contra! h
    exact hker h
  have hxA : A x = 0 := LinearMap.mem_ker.mp hxA_mem
  have hxψ : ψ x ≠ 0 := fun h ↦ hxψ_mem (LinearMap.mem_ker.mpr h)
  refine le_antisymm ?_ bot_le
  calc
    rangeRatioInf A ψ
      ≤ ((‖A x‖₊ : ℝ≥0∞) ^ 2) / ((‖ψ x‖₊ : ℝ≥0∞) ^ 2) :=
        iInf₂_le x hxψ
    _ = 0 := by simp [hxA]

/-- Quantitative lower bound on `rangeRatioInf`: if `‖ψ x‖ ≤ C * ‖A x‖` holds for all `x : T` with
`C : ℝ≥0`, then `((C : ℝ≥0∞) ^ 2)⁻¹ ≤ rangeRatioInf A ψ` (including `(0 ^ 2)⁻¹ = ∞` when `C = 0`).
-/
theorem le_rangeRatioInf_of_forall_norm_le {A : T →L[ℝ] W} {ψ : T →L[ℝ] E} {C : ℝ≥0}
    (hC : ∀ x : T, ‖ψ x‖ ≤ C * ‖A x‖) :
    ((C : ℝ≥0∞) ^ 2)⁻¹ ≤ rangeRatioInf A ψ := by
  refine le_iInf₂ fun x hxψ ↦ ?_
  have hx_nn : ‖ψ x‖₊ ≤ C * ‖A x‖₊ := by exact_mod_cast hC x
  have hψ_pos : (0 : ℝ≥0) < ‖ψ x‖₊ := nnNorm_pos.mpr hxψ
  have hψ_ne_zero : ((‖ψ x‖₊ : ℝ≥0∞) ^ 2) ≠ 0 := by
    positivity
  have hψ_ne_top : ((‖ψ x‖₊ : ℝ≥0∞) ^ 2) ≠ ∞ :=
    ENNReal.pow_ne_top ENNReal.coe_ne_top
  rw [ENNReal.le_div_iff_mul_le (Or.inl hψ_ne_zero) (Or.inl hψ_ne_top)]
  rcases eq_or_ne C 0 with rfl | hC0
  · simp only [zero_mul, nonpos_iff_eq_zero, nnNorm_eq_zero] at hx_nn
    exact absurd hx_nn hxψ
  · have hC_sq_ne_zero : ((C : ℝ≥0∞) ^ 2) ≠ 0 := by positivity
    have hC_sq_ne_top : ((C : ℝ≥0∞) ^ 2) ≠ ∞ :=
      ENNReal.pow_ne_top ENNReal.coe_ne_top
    rw [← ENNReal.mul_le_mul_iff_right hC_sq_ne_zero hC_sq_ne_top, ← mul_assoc,
      ENNReal.mul_inv_cancel hC_sq_ne_zero hC_sq_ne_top, one_mul, ← mul_pow]
    have hpow : (‖ψ x‖₊ : ℝ≥0∞) ≤ (C : ℝ≥0∞) * (‖A x‖₊ : ℝ≥0∞) := by
      exact_mod_cast hx_nn
    exact pow_le_pow_left' hpow 2

/-- Pointwise norm majorization extracted from a positive finite lower bound `(c : ℝ≥0∞) ≤
rangeRatioInf A ψ` with `0 < c`: for every `x : T`, `‖ψ x‖ ≤ (NNReal.sqrt c)⁻¹ * ‖A x‖`. -/
theorem norm_le_of_le_rangeRatioInf {A : T →L[ℝ] W} {ψ : T →L[ℝ] E} {c : ℝ≥0}
    (hc : 0 < c) (hle : (c : ℝ≥0∞) ≤ rangeRatioInf A ψ) (x : T) :
    ‖ψ x‖ ≤ ((NNReal.sqrt c)⁻¹ : ℝ≥0) * ‖A x‖ := by
  by_cases hxψ : ψ x = 0
  · rw [hxψ, norm_zero]
    positivity
  · have hratio : (c : ℝ≥0∞) ≤ ((‖A x‖₊ : ℝ≥0∞) ^ 2) / ((‖ψ x‖₊ : ℝ≥0∞) ^ 2) :=
      hle.trans (iInf₂_le x hxψ)
    have hψ_ne_zero : ((‖ψ x‖₊ : ℝ≥0∞) ^ 2) ≠ 0 := by
      have : (0 : ℝ≥0) < ‖ψ x‖₊ := nnNorm_pos.mpr hxψ
      positivity
    have hψ_ne_top : ((‖ψ x‖₊ : ℝ≥0∞) ^ 2) ≠ ∞ :=
      ENNReal.pow_ne_top ENNReal.coe_ne_top
    rw [ENNReal.le_div_iff_mul_le (Or.inl hψ_ne_zero) (Or.inl hψ_ne_top)] at hratio
    have hmul_nn : c * ‖ψ x‖₊ ^ 2 ≤ ‖A x‖₊ ^ 2 := by
      exact_mod_cast hratio
    have hsqrt_le : NNReal.sqrt c * ‖ψ x‖₊ ≤ ‖A x‖₊ := by
      rw [← NNReal.sqrt_sq ‖ψ x‖₊, ← NNReal.sqrt_sq ‖A x‖₊, ← NNReal.sqrt_mul]
      exact NNReal.sqrt_le_sqrt.mpr hmul_nn
    have hsqrt_pos : 0 < NNReal.sqrt c := NNReal.sqrt_pos.mpr hc
    have hnn : ‖ψ x‖₊ ≤ (NNReal.sqrt c)⁻¹ * ‖A x‖₊ := by
      calc
        ‖ψ x‖₊ = (NNReal.sqrt c)⁻¹ * (NNReal.sqrt c * ‖ψ x‖₊) := by
          rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
        _ ≤ (NNReal.sqrt c)⁻¹ * ‖A x‖₊ :=
          mul_le_mul_of_nonneg_left hsqrt_le bot_le
    exact_mod_cast hnn

/-- Strict positivity of `rangeRatioInf A ψ` is equivalent to uniform norm majorization of `ψ` by
`A`. -/
theorem rangeRatioInf_pos_iff_exists_norm_le (A : T →L[ℝ] W) (ψ : T →L[ℝ] E) :
    0 < rangeRatioInf A ψ ↔ ∃ C : ℝ≥0, ∀ x : T, ‖ψ x‖ ≤ C * ‖A x‖ := by
  constructor
  · intro hpos
    rcases eq_or_ne (rangeRatioInf A ψ) ∞ with htop | hne_top
    · refine ⟨1, fun x ↦ ?_⟩
      by_cases hx : ψ x = 0
      · simp [hx]
      · have hle : (∞ : ℝ≥0∞) ≤ ((‖A x‖₊ : ℝ≥0∞) ^ 2) / ((‖ψ x‖₊ : ℝ≥0∞) ^ 2) :=
          htop ▸ iInf₂_le x hx
        have hlt : ((‖A x‖₊ : ℝ≥0∞) ^ 2) / ((‖ψ x‖₊ : ℝ≥0∞) ^ 2) < ∞ := by
          refine ENNReal.div_lt_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ?_
          have : (0 : ℝ≥0) < ‖ψ x‖₊ := nnNorm_pos.mpr hx
          positivity
        exact absurd (hle.trans_lt hlt) (lt_irrefl _)
    · let c : ℝ≥0 := (rangeRatioInf A ψ).toNNReal
      have hc_coe : (c : ℝ≥0∞) = rangeRatioInf A ψ := ENNReal.coe_toNNReal hne_top
      have hc_pos : 0 < c := by
        rw [← ENNReal.coe_pos, hc_coe]
        exact hpos
      exact ⟨(NNReal.sqrt c)⁻¹, norm_le_of_le_rangeRatioInf hc_pos hc_coe.le⟩
  · rintro ⟨C, hC⟩
    have hle := le_rangeRatioInf_of_forall_norm_le hC
    have hpos : (0 : ℝ≥0∞) < ((C : ℝ≥0∞) ^ 2)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    exact hpos.trans_le hle

end RangeRatioInf

/-! ### Scalar Adjoint-Range Majorization and Partial Inverse on the Range -/

section ScalarMajorization

variable {T W : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Scalar Adjoint-Range Majorization.** A continuous real linear functional `ψ : StrongDual ℝ T`
belongs to the range of the Banach transpose `precomp ℝ A : StrongDual ℝ W →L[ℝ] StrongDual ℝ T` if
and only if `ψ` is norm-majorized by `A`, i.e., `∃ C : ℝ≥0, ∀ x : T, ‖ψ x‖ ≤ C * ‖A x‖`. -/
theorem mem_range_precomp_iff_exists_norm_le (A : T →L[ℝ] W) (ψ : StrongDual ℝ T) :
    ψ ∈ (precomp ℝ A : StrongDual ℝ W →L[ℝ] StrongDual ℝ T).range ↔
      ∃ C : ℝ≥0, ∀ x : T, ‖ψ x‖ ≤ C * ‖A x‖ := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨‖g‖₊, fun x ↦ ?_⟩
    simpa [precomp_apply] using g.le_opNorm (A x)
  · rintro ⟨C, hC⟩
    have hsurj : Surjective A.rangeRestrict := A.toLinearMap.surjective_rangeRestrict
    have hker : LinearMap.ker A.rangeRestrict.toLinearMap ≤ LinearMap.ker ψ.toLinearMap := by
      intro x hx
      have hAx : A x = 0 := by
        simpa [LinearMap.mem_ker, Subtype.ext_iff] using hx
      have hψx : ‖ψ x‖ ≤ 0 := by
        simpa [hAx] using hC x
      exact LinearMap.mem_ker.mpr (norm_le_zero_iff.mp hψx)
    let f₀ : A.range →ₗ[ℝ] ℝ :=
      A.rangeRestrict.toLinearMap.liftOfSurjective hsurj ⟨ψ.toLinearMap, hker⟩
    have hf₀_apply (x : T) : f₀ (A.rangeRestrict x) = ψ x :=
      LinearMap.equivOfSurjective_apply _ _
    let f : StrongDual ℝ A.range :=
      f₀.mkContinuous C fun y ↦ by
        obtain ⟨x, rfl⟩ := hsurj y
        rw [hf₀_apply x]
        exact hC x
    obtain ⟨g, hg, -⟩ := exists_extension_norm_eq A.range f
    refine ⟨g, ext fun x ↦ ?_⟩
    calc
      (precomp ℝ A g) x = g (A.rangeRestrict x) := rfl
      _ = f (A.rangeRestrict x) := hg (A.rangeRestrict x)
      _ = ψ x := hf₀_apply x

/-- For a scalar functional `ψ : StrongDual ℝ T`, strict positivity of `rangeRatioInf A ψ` is
equivalent to membership of `ψ` in the range of the Banach transpose `precomp ℝ A`. -/
theorem rangeRatioInf_pos_iff_mem_range_precomp (A : T →L[ℝ] W) (ψ : StrongDual ℝ T) :
    0 < rangeRatioInf A ψ ↔
      ψ ∈ (precomp ℝ A : StrongDual ℝ W →L[ℝ] StrongDual ℝ T).range :=
  (rangeRatioInf_pos_iff_exists_norm_le A ψ).trans
    (mem_range_precomp_iff_exists_norm_le A ψ).symm

/-- The algebraic linear inverse `A.range →ₗ[ℝ] T` of an injective continuous linear map
`A : T →L[ℝ] W` onto its range `A.range`, defined via
`(LinearEquiv.ofInjective A.toLinearMap hA).symm`. This map is continuous if and only if `A` is
bounded below on `T`. -/
noncomputable def rangeInvLinearMap (A : T →L[ℝ] W) (hA : Injective A) :
    A.range →ₗ[ℝ] T :=
  (LinearEquiv.ofInjective A.toLinearMap hA).symm.toLinearMap

/-- Definitional unfolding of `rangeInvLinearMap`. -/
theorem rangeInvLinearMap_def (A : T →L[ℝ] W) (hA : Injective A) :
    rangeInvLinearMap A hA = (LinearEquiv.ofInjective A.toLinearMap hA).symm.toLinearMap := by
  rfl

/-- Evaluating `rangeInvLinearMap A hA` on `⟨A x, hx⟩` recovers `x`. -/
@[simp, grind =]
theorem rangeInvLinearMap_apply_self (A : T →L[ℝ] W) (hA : Injective A) (x : T)
    (hx : A x ∈ A.range) :
    rangeInvLinearMap A hA ⟨A x, hx⟩ = x := by
  have heq : (⟨A x, hx⟩ : A.range) = LinearEquiv.ofInjective A.toLinearMap hA x := by
    ext
    rfl
  rw [rangeInvLinearMap, heq]
  exact (LinearEquiv.ofInjective A.toLinearMap hA).symm_apply_apply x

/-- Applying `A` after `rangeInvLinearMap A hA` recovers the ambient vector `(y : W)`. -/
@[simp, grind =]
theorem apply_rangeInvLinearMap (A : T →L[ℝ] W) (hA : Injective A) (y : A.range) :
    A (rangeInvLinearMap A hA y) = y :=
  LinearEquiv.ofInjective_symm_apply (f := A.toLinearMap) (h := hA) y

/-- When `A : T →L[ℝ] W` is injective, a functional `ψ : StrongDual ℝ T` belongs to the range of
the transpose `precomp ℝ A` if and only if the composite linear functional
`ψ.toLinearMap.comp (rangeInvLinearMap A hA) : A.range →ₗ[ℝ] ℝ` is continuous for the subspace norm
topology on `A.range`. -/
theorem mem_range_precomp_iff_continuous_comp_rangeInvLinearMap
    (A : T →L[ℝ] W) (hA : Injective A) (ψ : StrongDual ℝ T) :
    ψ ∈ (precomp ℝ A : StrongDual ℝ W →L[ℝ] StrongDual ℝ T).range ↔
      Continuous (ψ.toLinearMap.comp (rangeInvLinearMap A hA)) := by
  rw [mem_range_precomp_iff_exists_norm_le]
  constructor
  · rintro ⟨C, hC⟩
    refine (ψ.toLinearMap.comp (rangeInvLinearMap A hA)).mkContinuous C (fun y ↦ ?_) |>.continuous
    obtain ⟨x, rfl⟩ : ∃ x : T, A.rangeRestrict x = y :=
      A.toLinearMap.surjective_rangeRestrict y
    have hinv : rangeInvLinearMap A hA (A.rangeRestrict x) = x :=
      rangeInvLinearMap_apply_self A hA x (LinearMap.mem_range_self A.toLinearMap x)
    rw [LinearMap.comp_apply, hinv]
    exact hC x
  · intro hcont
    let f : StrongDual ℝ A.range :=
      { toLinearMap := ψ.toLinearMap.comp (rangeInvLinearMap A hA)
        cont := hcont }
    refine ⟨‖f‖₊, fun x ↦ ?_⟩
    have hfx : f (A.rangeRestrict x) = ψ x := by
      change ψ (rangeInvLinearMap A hA ⟨A x, LinearMap.mem_range_self A.toLinearMap x⟩) = ψ x
      rw [rangeInvLinearMap_apply_self]
    have hbound : ‖f (A.rangeRestrict x)‖ ≤ ‖f‖ * ‖A.rangeRestrict x‖ :=
      f.le_opNorm (A.rangeRestrict x)
    rwa [hfx] at hbound

/-- When `A : T →L[ℝ] W` is injective, strict positivity of `rangeRatioInf A ψ` for
`ψ : StrongDual ℝ T` is equivalent to continuity of `ψ.toLinearMap.comp (rangeInvLinearMap A hA)` on
`A.range`. -/
theorem rangeRatioInf_pos_iff_continuous_comp_rangeInvLinearMap
    (A : T →L[ℝ] W) (hA : Injective A) (ψ : StrongDual ℝ T) :
    0 < rangeRatioInf A ψ ↔
      Continuous (ψ.toLinearMap.comp (rangeInvLinearMap A hA)) :=
  (rangeRatioInf_pos_iff_mem_range_precomp A ψ).trans
    (mem_range_precomp_iff_continuous_comp_rangeInvLinearMap A hA ψ)

end ScalarMajorization

/-! ### Vector-Valued Adjoint-Range Inclusion via Banach–Steinhaus -/

section VectorMajorization

variable {T W E : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Vector-Valued Adjoint-Range Majorization (Dual Douglas Criterion).** For continuous linear
operators `A : T →L[ℝ] W` and `ψ : T →L[ℝ] E` between real normed spaces, the transpose range of
`ψ` is contained in the transpose range of `A` if and only if `ψ` is uniformly norm-majorized by
`A`. Completeness of `T`, `W`, or `E` is not required because `StrongDual ℝ E` is automatically a
Banach space. -/
theorem range_precomp_le_range_precomp_iff_exists_norm_le (A : T →L[ℝ] W) (ψ : T →L[ℝ] E) :
    (precomp ℝ ψ : StrongDual ℝ E →L[ℝ] StrongDual ℝ T).range ≤
        (precomp ℝ A : StrongDual ℝ W →L[ℝ] StrongDual ℝ T).range ↔
      ∃ C : ℝ≥0, ∀ x : T, ‖ψ x‖ ≤ C * ‖A x‖ := by
  constructor
  · intro hle
    have hker : ∀ x : T, A x = 0 → ψ x = 0 := by
      intro x hxA
      refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) (ψ x)).mpr fun φ ↦ ?_
      have hmem : precomp ℝ ψ φ ∈ (precomp ℝ A : StrongDual ℝ W →L[ℝ] StrongDual ℝ T).range :=
        hle (LinearMap.mem_range_self _ φ)
      obtain ⟨g, hg⟩ := hmem
      have hgx : g (A x) = φ (ψ x) := DFunLike.congr_fun hg x
      simpa [hxA] using hgx.symm
    let evalMap : {x : T // A x ≠ 0} → StrongDual ℝ E →L[ℝ] ℝ :=
      fun x ↦ _root_.ContinuousLinearMap.apply ℝ ℝ (‖A x.1‖⁻¹ • ψ x.1)
    have hptwise : ∀ φ : StrongDual ℝ E, ∃ M : ℝ, ∀ x : {x : T // A x ≠ 0}, ‖evalMap x φ‖ ≤ M := by
      intro φ
      have hmem : precomp ℝ ψ φ ∈ (precomp ℝ A : StrongDual ℝ W →L[ℝ] StrongDual ℝ T).range :=
        hle (LinearMap.mem_range_self _ φ)
      obtain ⟨Cφ, hCφ⟩ := (mem_range_precomp_iff_exists_norm_le A (precomp ℝ ψ φ)).mp hmem
      refine ⟨Cφ, fun x ↦ ?_⟩
      have hAx_pos : 0 < ‖A x.1‖ := norm_pos_iff.mpr x.2
      have hφx : ‖φ (ψ x.1)‖ ≤ Cφ * ‖A x.1‖ := hCφ x.1
      have heval : evalMap x φ = ‖A x.1‖⁻¹ • φ (ψ x.1) := φ.map_smul _ _
      calc
        ‖evalMap x φ‖ = ‖‖A x.1‖⁻¹ • φ (ψ x.1)‖ := by rw [heval]
        _ = ‖A x.1‖⁻¹ * ‖φ (ψ x.1)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hAx_pos.le)]
        _ ≤ ‖A x.1‖⁻¹ * (Cφ * ‖A x.1‖) :=
          mul_le_mul_of_nonneg_left hφx (inv_nonneg.mpr hAx_pos.le)
        _ = Cφ := by
          rw [mul_comm (Cφ : ℝ), ← mul_assoc, inv_mul_cancel₀ hAx_pos.ne', one_mul]
    obtain ⟨M, hM⟩ := banach_steinhaus hptwise
    let C : ℝ≥0 := Real.toNNReal M
    have hMC : ∀ x : {x : T // A x ≠ 0}, ‖evalMap x‖ ≤ (C : ℝ) := fun x ↦
      (hM x).trans (Real.le_coe_toNNReal M)
    refine ⟨C, fun x ↦ ?_⟩
    by_cases hxA : A x = 0
    · simp [hker x hxA, hxA]
    · have hAx_pos : 0 < ‖A x‖ := norm_pos_iff.mpr hxA
      obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector'' ℝ (‖A x‖⁻¹ • ψ x)
      have hbound : ‖‖A x‖⁻¹ • ψ x‖ ≤ (C : ℝ) := by
        calc
          ‖‖A x‖⁻¹ • ψ x‖ = ‖φ (‖A x‖⁻¹ • ψ x)‖ := by
            simp [hφ_val]
          _ = ‖evalMap ⟨x, hxA⟩ φ‖ := rfl
          _ ≤ ‖evalMap ⟨x, hxA⟩‖ * ‖φ‖ := (evalMap ⟨x, hxA⟩).le_opNorm φ
          _ ≤ ‖evalMap ⟨x, hxA⟩‖ * 1 :=
            mul_le_mul_of_nonneg_left hφ_norm (norm_nonneg (evalMap ⟨x, hxA⟩))
          _ = ‖evalMap ⟨x, hxA⟩‖ := mul_one _
          _ ≤ (C : ℝ) := hMC ⟨x, hxA⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hAx_pos.le)] at hbound
      calc
        ‖ψ x‖ = ‖A x‖ * (‖A x‖⁻¹ * ‖ψ x‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hAx_pos.ne', one_mul]
        _ ≤ ‖A x‖ * (C : ℝ) := mul_le_mul_of_nonneg_left hbound hAx_pos.le
        _ = C * ‖A x‖ := mul_comm _ _
  · rintro ⟨C, hC⟩ _ ⟨φ, rfl⟩
    refine (mem_range_precomp_iff_exists_norm_le A (precomp ℝ ψ φ)).mpr ⟨‖φ‖₊ * C, fun x ↦ ?_⟩
    calc
      ‖(precomp ℝ ψ φ) x‖ = ‖φ (ψ x)‖ := rfl
      _ ≤ ‖φ‖ * ‖ψ x‖ := φ.le_opNorm (ψ x)
      _ ≤ ‖φ‖ * (C * ‖A x‖) := mul_le_mul_of_nonneg_left (hC x) (norm_nonneg φ)
      _ = ((‖φ‖₊ * C : ℝ≥0) : ℝ) * ‖A x‖ := by
        push_cast
        ring

/-- For vector-valued operators `A : T →L[ℝ] W` and `ψ : T →L[ℝ] E`, strict positivity of
`rangeRatioInf A ψ` is equivalent to the transpose-range inclusion
`(precomp ℝ ψ).range ≤ (precomp ℝ A).range`. -/
theorem rangeRatioInf_pos_iff_range_precomp_le (A : T →L[ℝ] W) (ψ : T →L[ℝ] E) :
    0 < rangeRatioInf A ψ ↔
      (precomp ℝ ψ : StrongDual ℝ E →L[ℝ] StrongDual ℝ T).range ≤
        (precomp ℝ A : StrongDual ℝ W →L[ℝ] StrongDual ℝ T).range :=
  (rangeRatioInf_pos_iff_exists_norm_le A ψ).trans
    (range_precomp_le_range_precomp_iff_exists_norm_le A ψ).symm

end VectorMajorization

/-! ### Concrete Witnesses and Sharpness Counterexamples on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Concrete positive majorization witness on `EuclideanSpace ℝ (Fin 2)`: when `A = (2 : ℝ) • id`
and `ψ = EuclideanSpace.proj 0`, the range-ratio infimum satisfies `(4 : ℝ≥0∞) ≤ rangeRatioInf A ψ`
(in fact `rangeRatioInf A ψ = 4`), `0 < rangeRatioInf A ψ`, `ψ` belongs to the range of
`precomp ℝ A`, and `ψ.toLinearMap.comp (rangeInvLinearMap A hA)` is continuous on `A.range`. -/
private theorem euclideanFinTwo_rangeRatioInf_pos_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let A : E →L[ℝ] E := (2 : ℝ) • _root_.ContinuousLinearMap.id ℝ E
    let ψ : StrongDual ℝ E := EuclideanSpace.proj (0 : Fin 2)
    ∃ hA : Injective A,
      rangeRatioInf A ψ = 4 ∧
      0 < rangeRatioInf A ψ ∧
      ψ ∈ (precomp ℝ A : StrongDual ℝ E →L[ℝ] StrongDual ℝ E).range ∧
      Continuous (ψ.toLinearMap.comp (rangeInvLinearMap A hA)) := by
  intro E A ψ
  have hA : Injective A := by
    intro x y hxy
    have h2 : (2 : ℝ) • x = (2 : ℝ) • y := by simpa [A] using hxy
    exact smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) h2
  have hbound : ∀ x : E, ‖ψ x‖ ≤ ((2⁻¹ : ℝ≥0) : ℝ) * ‖A x‖ := by
    intro x
    have hproj : ‖ψ x‖ ≤ ‖x‖ := PiLp.norm_apply_le x (0 : Fin 2)
    have hAx : ‖A x‖ = 2 * ‖x‖ := by
      rw [show A x = (2 : ℝ) • x from rfl, norm_smul, Real.norm_of_nonneg (by norm_num)]
    push_cast
    linarith
  have hle : (4 : ℝ≥0∞) ≤ rangeRatioInf A ψ := by
    have h := le_rangeRatioInf_of_forall_norm_le (C := (2⁻¹ : ℝ≥0)) hbound
    have hfour : (((2⁻¹ : ℝ≥0) : ℝ≥0∞) ^ 2)⁻¹ = 4 := by
      have hsq : (2⁻¹ : ℝ≥0) ^ 2 = (4 : ℝ≥0)⁻¹ := by norm_num
      rw [← ENNReal.coe_pow, hsq, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0), inv_inv]
      rfl
    rwa [hfour] at h
  have hge : rangeRatioInf A ψ ≤ 4 := by
    let e₀ : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have he₀_ψ : ψ e₀ = 1 := by
      change e₀.ofLp 0 = 1
      simp [e₀]
    have he₀_ne : ψ e₀ ≠ 0 := by rw [he₀_ψ]; norm_num
    have he₀_norm : ‖e₀‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0
    have hAe₀_nn : ‖A e₀‖₊ = 2 := by
      rw [← NNReal.coe_inj]
      change ‖(2 : ℝ) • e₀‖ = (2 : ℝ)
      rw [norm_smul, he₀_norm, Real.norm_of_nonneg (by norm_num), mul_one]
    have hψe₀_nn : ‖ψ e₀‖₊ = 1 := by
      rw [← NNReal.coe_inj]
      change ‖ψ e₀‖ = (1 : ℝ)
      rw [he₀_ψ, norm_one]
    calc
      rangeRatioInf A ψ ≤ ((‖A e₀‖₊ : ℝ≥0∞) ^ 2) / ((‖ψ e₀‖₊ : ℝ≥0∞) ^ 2) :=
        iInf₂_le e₀ he₀_ne
      _ = 4 := by
        rw [hAe₀_nn, hψe₀_nn]
        norm_num
  have heq : rangeRatioInf A ψ = 4 := le_antisymm hge hle
  have hpos : 0 < rangeRatioInf A ψ := by rw [heq]; norm_num
  exact ⟨hA, heq, hpos,
    (rangeRatioInf_pos_iff_mem_range_precomp A ψ).mp hpos,
    (rangeRatioInf_pos_iff_continuous_comp_rangeInvLinearMap A hA ψ).mp hpos⟩

/-- Kernel-leakage sharpness counterexample on `EuclideanSpace ℝ (Fin 2)`: let `A` project onto the
first coordinate (`x ↦ (x 0) • e₀`) and `ψ = EuclideanSpace.proj 1` read the second coordinate.
Although both `A` and `ψ` are nonzero bounded operators on a finite-dimensional Hilbert space with
closed range, `e₁ ∈ ker A \ ker ψ`, so `rangeRatioInf A ψ = 0`, no uniform norm bound
`‖ψ x‖ ≤ C * ‖A x‖` exists, and `ψ ∉ (precomp ℝ A).range`. -/
theorem euclideanFinTwo_rangeRatioInf_eq_zero_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let A : E →L[ℝ] E :=
      (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    let ψ : StrongDual ℝ E := EuclideanSpace.proj (1 : Fin 2)
    ¬ A.ker ≤ ψ.ker ∧
      rangeRatioInf A ψ = 0 ∧
      (¬ ∃ C : ℝ≥0, ∀ x : E, ‖ψ x‖ ≤ C * ‖A x‖) ∧
      ψ ∉ (precomp ℝ A : StrongDual ℝ E →L[ℝ] StrongDual ℝ E).range := by
  intro E A ψ
  let e₁ : E := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he₁_0 : (EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ E) e₁ = 0 := by
    change e₁.ofLp 0 = 0
    simp [e₁]
  have he₁_A : A e₁ = 0 := by
    rw [show A e₁ = ((EuclideanSpace.proj (0 : Fin 2) : StrongDual ℝ E) e₁) •
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) from rfl, he₁_0, zero_smul]
  have he₁_ψ : ψ e₁ = 1 := by
    change e₁.ofLp 1 = 1
    simp [e₁]
  have hnot_ker : ¬ A.ker ≤ ψ.ker := by
    intro hle
    have hmem : ψ e₁ = 0 := LinearMap.mem_ker.mp (hle (LinearMap.mem_ker.mpr he₁_A))
    linarith
  have hzero : rangeRatioInf A ψ = 0 := rangeRatioInf_eq_zero_of_not_ker_le hnot_ker
  have hnot_pos : ¬ 0 < rangeRatioInf A ψ := by simp [hzero]
  exact ⟨hnot_ker, hzero,
    mt (rangeRatioInf_pos_iff_exists_norm_le A ψ).mpr hnot_pos,
    mt (rangeRatioInf_pos_iff_mem_range_precomp A ψ).mpr hnot_pos⟩

end Witnesses

end PaperLib.ContinuousLinearMap
