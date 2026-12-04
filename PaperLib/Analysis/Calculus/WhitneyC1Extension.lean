module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual

import PaperLib.MeasureTheory.Covering.ApproximateDiff.WhitneyLusin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Whitney $C^1$ Extension Theorem on Finite-Dimensional Inner Product Spaces

This module provides the inner-product formulation of Whitney's $C^1$ extension theorem for scalar
jets `(f, g)` on compact subsets `K` of a finite-dimensional real inner product space `E`, together
with its specialization to regular zero-level hypersurfaces (`f = 0`, `g ≠ 0` on `K`).

## Main declarations

- `Calculus.IsWhitneyC1JetOn`: the uniform $C^1$ Whitney jet compatibility condition for a scalar
  function `f : E → ℝ` and gradient field `g : E → E` on `K ⊆ E`.
- `Calculus.exists_contDiff_one_extension_of_compact`: every Whitney $C^1$ jet `(f, g)` on a
  compact set `K ⊆ E` extends to a globally `ContDiff ℝ 1` function `F : E → ℝ` with `F = f` and
  `HasFDerivAt F (innerSL ℝ (g x)) x` for all `x ∈ K`.
- `Calculus.exists_contDiff_one_zero_level_of_compact`: specialization to `f = 0` with nonvanishing
  normal field `g` on `K`, yielding an open neighborhood `U ⊇ K` on which `fderiv ℝ F ≠ 0`.
- `Calculus.isWhitneyC1JetOn_sphere_fin_two` and `Calculus.not_isWhitneyC1JetOn_abs_Icc`: positive
  and negative witnesses under standard Lean axioms.
-/

public section

open Set Metric Module
open scoped InnerProductSpace Topology

namespace Calculus

section JetDefinition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A pair `(f, g)` of a scalar function `f : E → ℝ` and vector field `g : E → E` forms a
Whitney $C^1$ jet on `K ⊆ E` if both are continuous on `K` and the first-order Taylor remainder
`|f y - f x - ⟪g x, y - x⟫_ℝ|` is uniformly `o(‖y - x‖)` for `x, y ∈ K`. -/
def IsWhitneyC1JetOn (K : Set E) (f : E → ℝ) (g : E → E) : Prop :=
  ContinuousOn f K ∧ ContinuousOn g K ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ < δ →
      |f y - f x - ⟪g x, y - x⟫_ℝ| ≤ ε * ‖y - x‖

/-- Definitional unfolding of `IsWhitneyC1JetOn`. -/
theorem isWhitneyC1JetOn_def (K : Set E) (f : E → ℝ) (g : E → E) :
    IsWhitneyC1JetOn K f g = (ContinuousOn f K ∧ ContinuousOn g K ∧
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ < δ →
        |f y - f x - ⟪g x, y - x⟫_ℝ| ≤ ε * ‖y - x‖) := by
  rfl

/-- Characterization of `IsWhitneyC1JetOn`. -/
@[simp]
theorem isWhitneyC1JetOn_iff {K : Set E} {f : E → ℝ} {g : E → E} :
    IsWhitneyC1JetOn K f g ↔ ContinuousOn f K ∧ ContinuousOn g K ∧
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ < δ →
        |f y - f x - ⟪g x, y - x⟫_ℝ| ≤ ε * ‖y - x‖ := by
  rfl

/-- The scalar component of a Whitney $C^1$ jet on `K` is continuous on `K`. -/
theorem IsWhitneyC1JetOn.continuousOn_val {K : Set E} {f : E → ℝ} {g : E → E}
    (h : IsWhitneyC1JetOn K f g) : ContinuousOn f K :=
  h.1

/-- The gradient component of a Whitney $C^1$ jet on `K` is continuous on `K`. -/
theorem IsWhitneyC1JetOn.continuousOn_grad {K : Set E} {f : E → ℝ} {g : E → E}
    (h : IsWhitneyC1JetOn K f g) : ContinuousOn g K :=
  h.2.1

/-- Restriction of a Whitney $C^1$ jet to a subset. -/
theorem IsWhitneyC1JetOn.mono {K₁ K₂ : Set E} {f : E → ℝ} {g : E → E}
    (h : IsWhitneyC1JetOn K₂ f g) (hsub : K₁ ⊆ K₂) : IsWhitneyC1JetOn K₁ f g := by
  refine ⟨h.1.mono hsub, h.2.1.mono hsub, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hδ_bound⟩ := h.2.2 ε hε
  exact ⟨δ, hδ, fun x hx y hy hxy ↦ hδ_bound x (hsub hx) y (hsub hy) hxy⟩

/-- Characterization of a Whitney $C^1$ jet with zero scalar part `f = 0`. -/
theorem isWhitneyC1JetOn_zero_iff {K : Set E} {g : E → E} :
    IsWhitneyC1JetOn K 0 g ↔ ContinuousOn g K ∧
      ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ < δ →
        |⟪g x, y - x⟫_ℝ| ≤ ε * ‖y - x‖ := by
  simp only [isWhitneyC1JetOn_iff, Pi.zero_apply, sub_zero, zero_sub, abs_neg]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨continuousOn_const, h⟩⟩

end JetDefinition

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Whitney $C^1$ Extension Theorem** on finite-dimensional real inner product spaces:
any Whitney $C^1$ jet `(f, g)` on a compact set `K ⊆ E` extends to a globally `ContDiff ℝ 1`
scalar function `F : E → ℝ` agreeing with `f` on `K` and having Fréchet derivative
`innerSL ℝ (g x)` at every `x ∈ K`. -/
theorem exists_contDiff_one_extension_of_compact
    {K : Set E} (hK : IsCompact K) {f : E → ℝ} {g : E → E}
    (hjet : IsWhitneyC1JetOn K f g) :
    ∃ F : E → ℝ, ContDiff ℝ 1 F ∧
      (∀ x ∈ K, F x = f x) ∧
      (∀ x ∈ K, HasFDerivAt F (innerSL ℝ (g x)) x) := by
  let n : ℕ := finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
  let K' : Set (EuclideanSpace ℝ (Fin n)) := e '' K
  let f' : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ f (e.symm u)
  let L' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun u ↦ innerSL ℝ (e (g (e.symm u)))
  have hK' : IsCompact K' := hK.image e.continuous
  have hL'_cont : ContinuousOn L' K' := by
    have he_maps : MapsTo e.symm K' K := by
      rintro _ ⟨x, hx, rfl⟩
      simpa using hx
    have h1 : ContinuousOn (fun u ↦ g (e.symm u)) K' :=
      hjet.2.1.comp e.symm.continuous.continuousOn he_maps
    have h2 : ContinuousOn (fun u ↦ e (g (e.symm u))) K' :=
      e.continuous.comp_continuousOn h1
    exact (innerSL ℝ).continuous.comp_continuousOn h2
  have hjet' : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ K', ∀ v ∈ K',
      ‖u - v‖ < δ → ‖f' v - f' u - L' u (v - u)‖ ≤ ε * ‖v - u‖ := by
    intro ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := hjet.2.2 ε hε
    refine ⟨δ, hδ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hdist
    have hnorm : ‖y - x‖ = ‖e y - e x‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    have hxy_lt : ‖y - x‖ < δ := by
      rw [hnorm, norm_sub_rev]
      exact hdist
    have hL_eq : L' (e x) (e y - e x) = ⟪g x, y - x⟫_ℝ := by
      simp only [L', innerSL_apply_apply, LinearIsometryEquiv.symm_apply_apply, ← map_sub,
        LinearIsometryEquiv.inner_map_map]
    have hf_eq : f' (e y) - f' (e x) - L' (e x) (e y - e x) =
        f y - f x - ⟪g x, y - x⟫_ℝ := by
      simp only [f', LinearIsometryEquiv.symm_apply_apply, hL_eq]
    rw [Real.norm_eq_abs, hf_eq, ← hnorm]
    exact hδ_bound x hx y hy hxy_lt
  obtain ⟨G, hG_c1, hG_eq, hG_fd⟩ :=
    MeasureTheory.exists_contDiff_eqOn_of_whitneyJet hK' hL'_cont hjet'
  refine ⟨fun x ↦ G (e x), hG_c1.comp e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simpa [f'] using hG_eq ⟨x, hx, rfl⟩
  · have hG_diff : DifferentiableAt ℝ G (e x) :=
      (hG_c1.differentiable one_ne_zero).differentiableAt
    have hG_has : HasFDerivAt G (L' (e x)) (e x) := by
      rw [← hG_fd (e x) ⟨x, hx, rfl⟩]
      exact hG_diff.hasFDerivAt
    have hcomp := hG_has.comp x e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have hclm : (L' (e x)).comp e.toContinuousLinearEquiv.toContinuousLinearMap =
        innerSL ℝ (g x) := by
      ext v
      simp [L', LinearIsometryEquiv.inner_map_map]
    simpa only [Function.comp_def, hclm] using hcomp

/-- Specialization of Whitney's $C^1$ extension theorem to a zero-level hypersurface:
given a compact set `K ⊆ E` and a continuous nonvanishing vector field `g : E → E` on `K`
satisfying `|⟪g x, y - x⟫_ℝ| = o(‖y - x‖)` uniformly on `K`, there exist an open neighborhood
`U ⊇ K` and a globally `ContDiff ℝ 1` function `F : E → ℝ` vanishing on `K`, with
`HasFDerivAt F (innerSL ℝ (g x)) x` on `K` and `fderiv ℝ F y ≠ 0` everywhere on `U`. -/
theorem exists_contDiff_one_zero_level_of_compact
    {K : Set E} (hK : IsCompact K) {g : E → E}
    (hg_cont : ContinuousOn g K) (hg_ne : ∀ x ∈ K, g x ≠ 0)
    (horth : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ < δ →
      |⟪g x, y - x⟫_ℝ| ≤ ε * ‖y - x‖) :
    ∃ (U : Set E) (F : E → ℝ), IsOpen U ∧ K ⊆ U ∧ ContDiff ℝ 1 F ∧
      (∀ x ∈ K, F x = 0) ∧
      (∀ x ∈ K, HasFDerivAt F (innerSL ℝ (g x)) x) ∧
      (∀ x ∈ K, fderiv ℝ F x = innerSL ℝ (g x)) ∧
      (∀ y ∈ U, fderiv ℝ F y ≠ 0) := by
  have hjet : IsWhitneyC1JetOn K 0 g := isWhitneyC1JetOn_zero_iff.mpr ⟨hg_cont, horth⟩
  obtain ⟨F, hF_c1, hF_eq, hF_fd⟩ := exists_contDiff_one_extension_of_compact hK hjet
  let U : Set E := {y : E | fderiv ℝ F y ≠ 0}
  have hU_open : IsOpen U :=
    isClosed_singleton.isOpen_compl.preimage (hF_c1.continuous_fderiv one_ne_zero)
  have hK_sub : K ⊆ U := by
    intro x hx hzero
    have hinner : innerSL ℝ (g x) = 0 := by
      rw [← (hF_fd x hx).fderiv]
      exact hzero
    have hsq : ⟪g x, g x⟫_ℝ = 0 := by
      have := congr_arg (fun L : E →L[ℝ] ℝ ↦ L (g x)) hinner
      simpa using this
    exact hg_ne x hx (inner_self_eq_zero.mp hsq)
  exact ⟨U, F, hU_open, hK_sub, hF_c1, fun x hx ↦ hF_eq x hx, hF_fd,
    fun x hx ↦ (hF_fd x hx).fderiv, fun y hy ↦ hy⟩

end MainTheorems

section Witnesses

/-- Positive witness: the zero function and outward unit normal `id` form a Whitney $C^1$ jet
on the unit circle `Metric.sphere 0 1 ⊆ EuclideanSpace ℝ (Fin 2)`. -/
theorem isWhitneyC1JetOn_sphere_fin_two :
    IsWhitneyC1JetOn (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 id := by
  rw [isWhitneyC1JetOn_zero_iff]
  refine ⟨continuous_id.continuousOn, fun ε hε ↦ ⟨2 * ε, by positivity, ?_⟩⟩
  intro x hx y hy hxy
  have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
  have hy1 : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
  have hnorm_sq : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hinner : ⟪x, y - x⟫_ℝ = -(‖y - x‖ ^ 2 / 2) := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hx1, hy1] at *
    linarith
  have habs : |⟪x, y - x⟫_ℝ| = ‖y - x‖ ^ 2 / 2 := by
    rw [hinner, abs_neg, abs_of_nonneg (by positivity)]
  rw [id_eq, habs]
  have hnn : 0 ≤ ‖y - x‖ := norm_nonneg _
  nlinarith [sq_nonneg ‖y - x‖]

/-- Positive witness applying `exists_contDiff_one_zero_level_of_compact` to the unit circle in
`ℝ²`. -/
theorem exists_contDiff_one_zero_level_sphere_fin_two :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 2))) (F : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsOpen U ∧ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ U ∧ ContDiff ℝ 1 F ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, F x = 0) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        HasFDerivAt F (innerSL ℝ x) x) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        fderiv ℝ F x = innerSL ℝ x) ∧
      (∀ y ∈ U, fderiv ℝ F y ≠ 0) := by
  have hjet := isWhitneyC1JetOn_zero_iff.mp isWhitneyC1JetOn_sphere_fin_two
  exact exists_contDiff_one_zero_level_of_compact (isCompact_sphere 0 1) hjet.1
    (fun x hx h0 ↦ by
      have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
      simp [h0] at hx1) hjet.2

/-- Negative witness: `f x = |x|` with zero prescribed derivative fails the Whitney $C^1$ jet
condition on `[-1, 1]`. -/
theorem not_isWhitneyC1JetOn_abs_Icc :
    ¬ IsWhitneyC1JetOn (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ |x|) 0 := by
  intro hjet
  obtain ⟨δ, hδ, hbound⟩ := hjet.2.2 (1 / 2) (by norm_num)
  let y : ℝ := min (1 / 2) (δ / 2)
  have hy_pos : 0 < y := lt_min (by norm_num) (by linarith)
  have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith, (min_le_left _ _).trans (by norm_num)⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdist : ‖y - 0‖ < δ := by
    rw [sub_zero, Real.norm_eq_abs, abs_of_pos hy_pos]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hle := hbound 0 h0_mem y hy_mem hdist
  dsimp only at hle
  rw [Pi.zero_apply, inner_zero_left, abs_zero, sub_zero, sub_zero, sub_zero, Real.norm_eq_abs,
    abs_of_pos hy_pos, abs_of_pos hy_pos] at hle
  linarith

end Witnesses

end Calculus
