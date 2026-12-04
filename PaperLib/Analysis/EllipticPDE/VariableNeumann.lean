/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.NeumannEvolution.Spectral
public import PaperLib.Analysis.Spectral.CompactCoercive
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Sobolev.W1p.InfiniteDimensional

/-!
# Variable-Coefficient Divergence Elliptic Neumann Problem and Spectral Basis

For a smooth bounded nonempty domain $\Omega \subset \mathbb{R}^n$ ($n \ge 1$) and continuous
coefficients $k, a \in C(\overline{\Omega})$ satisfying $k(y) \ge k_0 > 0$ and $a(y) > 0$ for all
$y \in \Omega$, this module develops the weak variational theory of the divergence-form Neumann
operator

`L u = div(k ∇u) - a u`

in `W^{1,2}(Ω)`:

1. **Coercive bilinear form and bounded weak solution operator**: the energy form
   `variableNeumannForm Ω k a u v = ∫_Ω (k(y) ⟪∇u(y), ∇v(y)⟫ + a(y) u(y) v(y)) dy` is continuous,
   symmetric, and coercive on `W^{1,2}(Ω)` (`isCoercive_variableNeumannForm`), established by a
   Rellich–Kondrachov compactness-contradiction argument without requiring a uniform positive lower
   bound on `a` up to `∂Ω`. Lax–Milgram yields the bounded linear solution operator
   `variableNeumannSolutionOp : L²(Ω) →L[ℝ] W^{1,2}(Ω)` solving
   `B(u, v) = -⟪f, W1p.value v⟫_{L²}` (equivalently weak `div(k ∇u) - a u = f` with
   `∂_n u = 0`).
2. **Countable orthonormal spectral basis and uniformly bounded `W^{1,2}` projections**: via
   `IsCoercive.exists_hilbertBasis_nat_forall_apply_eq_smul_inner`, there exist a Hilbert basis
   `{ψ_i}_{i=0}^∞` of `L²(Ω)`, `W^{1,2}(Ω)` eigenfunctions `{e_i}`, and positive monotone
   divergent eigenvalues `0 < μ_0 ≤ μ_1 ≤ ⋯ → ∞` satisfying `B(e_i, v) = μ_i ⟪ψ_i, v⟫_{L²}`.
   The truncated spectral projectors `variableNeumannProj ψ e m : W^{1,2}(Ω) →L[ℝ] W^{1,2}(Ω)`
   (`u ↦ ∑_{i < m} ⟪ψ_i, u⟫_{L²} • e_i`) are orthogonal projections in the energy inner product
   `B(·, ·)` and hence uniformly bounded in operator norm (`‖P_m‖ ≤ √(c₀ / γ₀)`).
3. **Non-vacuity and sharpness witnesses**: concrete unit-ball instantiation with non-constant
   `(k, a)`, verification that `variableNeumannSolutionOp` is negative-semidefinite rather than
   positive-semidefinite on `L²(Ω)` (`inner_value_variableNeumannSolutionOp_nonpos`), and a 1D
   counterexample showing `variableNeumannSolutionOp` is not symmetric wrt the standard `H¹` inner
   product when `a` is non-constant (`exists_variableNeumannSolutionOp_not_symmetric_w1p_inner`).

## Main declarations

* `EllipticPDE.variableNeumannForm`, `EllipticPDE.variableNeumannForm_apply`,
  `EllipticPDE.variableNeumannForm_symm`, `EllipticPDE.isCoercive_variableNeumannForm`.
* `EllipticPDE.variableNeumannSolutionOp`,
  `EllipticPDE.variableNeumannForm_variableNeumannSolutionOp`,
  `EllipticPDE.eq_variableNeumannSolutionOp`,
  `EllipticPDE.injective_variableNeumannSolutionOp`,
  `EllipticPDE.inner_value_variableNeumannSolutionOp_nonpos`.
* `EllipticPDE.variableNeumannProj`, `EllipticPDE.variableNeumannProj_apply`,
  `EllipticPDE.exists_variableNeumann_spectral_basis_and_uniform_proj_bound`.
* `EllipticPDE.exists_variableNeumann_unitBall_witness`,
  `EllipticPDE.exists_variableNeumannSolutionOp_not_symmetric_w1p_inner`.
-/

public section

noncomputable section

namespace EllipticPDE

open Filter _root_.MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Variable-coefficient energy form and Lax–Milgram solution operator -/

section VariableForm

variable {N : ℕ}

private lemma exists_bound_on_closure {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_comp : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : ContinuousOn f (closure (Ω : Set _))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ (Ω : Set _), |f x| ≤ M := by
  by_cases hne : (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))).Nonempty
  · obtain ⟨M, hM⟩ := hΩ_comp.exists_bound_of_continuousOn hf
    refine ⟨max M 0, le_max_right _ _, fun x hx ↦ ?_⟩
    have hxM : ‖f x‖ ≤ M := hM x (subset_closure hx)
    rw [Real.norm_eq_abs] at hxM
    exact hxM.trans (le_max_left _ _)
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨0, le_rfl, fun x hx ↦ False.elim ?_⟩
    have hxcl : x ∈ (∅ : Set _) := hne ▸ subset_closure hx
    exact hxcl

/-- Integrability of `k ⟪∇u, ∇v⟫ + a u v` on `Ω` for bounded continuous coefficients. -/
private lemma integrable_variableNeumann_integrand {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_comp : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {k a : EuclideanSpace ℝ (Fin N) → ℝ}
    (hk : ContinuousOn k (closure (Ω : Set _))) (ha : ContinuousOn a (closure (Ω : Set _)))
    (u v : W1p volume Ω 2) :
    Integrable (fun x ↦ k x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
      a x * (W1p.value u x * W1p.value v x)) (volume.restrict (Ω : Set _)) := by
  obtain ⟨Mk, _, hMk⟩ := exists_bound_on_closure hΩ_comp hk
  obtain ⟨Ma, _, hMa⟩ := exists_bound_on_closure hΩ_comp ha
  have h1_int := L2.integrable_inner (𝕜 := ℝ) (W1p.gradient u) (W1p.gradient v)
  have h2_int := (Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.value v))
  have hm_k : AEStronglyMeasurable k (volume.restrict (Ω : Set _)) :=
    (hk.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet
  have hm_a : AEStronglyMeasurable a (volume.restrict (Ω : Set _)) :=
    (ha.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet
  have hk_term : Integrable (fun x ↦ k x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ)
      (volume.restrict (Ω : Set _)) := by
    refine Integrable.mono' (h1_int.norm.const_mul Mk)
      (hm_k.mul h1_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul (hMk x hx) le_rfl (abs_nonneg _) (by positivity)
  have ha_term : Integrable (fun x ↦ a x * (W1p.value u x * W1p.value v x))
      (volume.restrict (Ω : Set _)) := by
    refine Integrable.mono' (h2_int.norm.const_mul Ma)
      (hm_a.mul h2_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul (hMa x hx) le_rfl (abs_nonneg _) (by positivity)
  exact hk_term.add ha_term

private def variableNeumannFormAux (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ_comp : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (k a : EuclideanSpace ℝ (Fin N) → ℝ)
    (hk : ContinuousOn k (closure (Ω : Set _))) (ha : ContinuousOn a (closure (Ω : Set _))) :
    W1p volume Ω 2 →ₗ[ℝ] W1p volume Ω 2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∫ x in (Ω : Set _), (k x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
      a x * (W1p.value u x * W1p.value v x)))
    (fun u₁ u₂ v ↦ by
      have hint : (fun x ↦ k x * ⟪W1p.gradient (u₁ + u₂) x, W1p.gradient v x⟫_ℝ +
          a x * (W1p.value (u₁ + u₂) x * W1p.value v x)) =ᵐ[volume.restrict (Ω : Set _)]
          (fun x ↦ (k x * ⟪W1p.gradient u₁ x, W1p.gradient v x⟫_ℝ +
            a x * (W1p.value u₁ x * W1p.value v x)) +
            (k x * ⟪W1p.gradient u₂ x, W1p.gradient v x⟫_ℝ +
            a x * (W1p.value u₂ x * W1p.value v x))) := by
        filter_upwards [W1p.value_add_ae u₁ u₂,
          show (W1p.gradient (u₁ + u₂) : _ → _) =ᵐ[volume.restrict (Ω : Set _)]
              ⇑(W1p.gradient u₁) + ⇑(W1p.gradient u₂) by
            rw [W1p.gradient_add]; exact Lp.coeFn_add _ _] with x hv hg
        simp only [hv, hg, Pi.add_apply, inner_add_left]
        ring
      rw [integral_congr_ae hint, integral_add
        (integrable_variableNeumann_integrand hΩ_comp hk ha u₁ v)
        (integrable_variableNeumann_integrand hΩ_comp hk ha u₂ v)])
    (fun c u v ↦ by
      have hint : (fun x ↦ k x * ⟪W1p.gradient (c • u) x, W1p.gradient v x⟫_ℝ +
          a x * (W1p.value (c • u) x * W1p.value v x)) =ᵐ[volume.restrict (Ω : Set _)]
          (fun x ↦ c * (k x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
            a x * (W1p.value u x * W1p.value v x))) := by
        filter_upwards [W1p.value_smul_ae c u,
          show (W1p.gradient (c • u) : _ → _) =ᵐ[volume.restrict (Ω : Set _)]
              c • ⇑(W1p.gradient u) by
            rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
            exact Lp.coeFn_smul c (W1p.gradient u)] with x hv hg
        simp only [hv, hg, Pi.smul_apply, smul_eq_mul, real_inner_smul_left]
        ring
      rw [integral_congr_ae hint, integral_const_mul]
      rfl)
    (fun u v₁ v₂ ↦ by
      have hint : (fun x ↦ k x * ⟪W1p.gradient u x, W1p.gradient (v₁ + v₂) x⟫_ℝ +
          a x * (W1p.value u x * W1p.value (v₁ + v₂) x)) =ᵐ[volume.restrict (Ω : Set _)]
          (fun x ↦ (k x * ⟪W1p.gradient u x, W1p.gradient v₁ x⟫_ℝ +
            a x * (W1p.value u x * W1p.value v₁ x)) +
            (k x * ⟪W1p.gradient u x, W1p.gradient v₂ x⟫_ℝ +
            a x * (W1p.value u x * W1p.value v₂ x))) := by
        filter_upwards [W1p.value_add_ae v₁ v₂,
          show (W1p.gradient (v₁ + v₂) : _ → _) =ᵐ[volume.restrict (Ω : Set _)]
              ⇑(W1p.gradient v₁) + ⇑(W1p.gradient v₂) by
            rw [W1p.gradient_add]; exact Lp.coeFn_add _ _] with x hv hg
        simp only [hv, hg, Pi.add_apply, inner_add_right]
        ring
      rw [integral_congr_ae hint, integral_add
        (integrable_variableNeumann_integrand hΩ_comp hk ha u v₁)
        (integrable_variableNeumann_integrand hΩ_comp hk ha u v₂)])
    (fun c u v ↦ by
      have hint : (fun x ↦ k x * ⟪W1p.gradient u x, W1p.gradient (c • v) x⟫_ℝ +
          a x * (W1p.value u x * W1p.value (c • v) x)) =ᵐ[volume.restrict (Ω : Set _)]
          (fun x ↦ c * (k x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
            a x * (W1p.value u x * W1p.value v x))) := by
        filter_upwards [W1p.value_smul_ae c v,
          show (W1p.gradient (c • v) : _ → _) =ᵐ[volume.restrict (Ω : Set _)]
              c • ⇑(W1p.gradient v) by
            rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
            exact Lp.coeFn_smul c (W1p.gradient v)] with x hv hg
        simp only [hv, hg, Pi.smul_apply, smul_eq_mul, real_inner_smul_right]
        ring
      rw [integral_congr_ae hint, integral_const_mul]
      rfl)

private lemma variableNeumannFormAux_bound (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ_comp : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (k a : EuclideanSpace ℝ (Fin N) → ℝ)
    (hk : ContinuousOn k (closure (Ω : Set _))) (ha : ContinuousOn a (closure (Ω : Set _)))
    (u v : W1p volume Ω 2) :
    ‖variableNeumannFormAux Ω hΩ_comp k a hk ha u v‖ ≤
      ((exists_bound_on_closure hΩ_comp hk).choose +
        (exists_bound_on_closure hΩ_comp ha).choose) * ‖u‖ * ‖v‖ := by
  let Mk := (exists_bound_on_closure hΩ_comp hk).choose
  have hMk := (exists_bound_on_closure hΩ_comp hk).choose_spec
  let Ma := (exists_bound_on_closure hΩ_comp ha).choose
  have hMa := (exists_bound_on_closure hΩ_comp ha).choose_spec
  rw [Real.norm_eq_abs]
  change |∫ x in (Ω : Set _), (k x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
      a x * (W1p.value u x * W1p.value v x))| ≤ (Mk + Ma) * ‖u‖ * ‖v‖
  have hbound : ∫ x in (Ω : Set _), |k x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
      a x * (W1p.value u x * W1p.value v x)| ≤
      Mk * (‖W1p.gradient u‖ * ‖W1p.gradient v‖) + Ma * (‖W1p.value u‖ * ‖W1p.value v‖) := by
    have h1_int := L2.integrable_inner (𝕜 := ℝ) (W1p.gradient u) (W1p.gradient v)
    have h2_int : Integrable (fun x ↦ W1p.value u x * W1p.value v x)
        (volume.restrict (Ω : Set _)) :=
      (Lp.memLp (W1p.value u)).integrable_mul (Lp.memLp (W1p.value v))
    have hint_rhs : Integrable (fun x ↦ Mk * ‖⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ‖ +
        Ma * ‖W1p.value u x * W1p.value v x‖) (volume.restrict (Ω : Set _)) :=
      (h1_int.norm.const_mul Mk).add (h2_int.norm.const_mul Ma)
    have hmono : ∫ x in (Ω : Set _), |k x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
        a x * (W1p.value u x * W1p.value v x)| ≤
        ∫ x in (Ω : Set _), (Mk * ‖⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ‖ +
        Ma * ‖W1p.value u x * W1p.value v x‖) := by
      refine integral_mono_ae (integrable_variableNeumann_integrand hΩ_comp hk ha u v).abs
        hint_rhs ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      calc |k x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
            a x * (W1p.value u x * W1p.value v x)|
          ≤ |k x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ| +
              |a x * (W1p.value u x * W1p.value v x)| := abs_add_le _ _
        _ = |k x| * ‖⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ‖ +
              |a x| * ‖W1p.value u x * W1p.value v x‖ := by
            simp only [abs_mul, Real.norm_eq_abs]
        _ ≤ Mk * ‖⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ‖ +
              Ma * ‖W1p.value u x * W1p.value v x‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (hMk.2 x hx) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hMa.2 x hx) (norm_nonneg _))
    refine hmono.trans ?_
    rw [integral_add (h1_int.norm.const_mul Mk) (h2_int.norm.const_mul Ma),
      integral_const_mul, integral_const_mul]
    have hcs1 : ∫ x in (Ω : Set _), ‖⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ‖ ≤
        ‖W1p.gradient u‖ * ‖W1p.gradient v‖ := by
      have hmu : MemLp (fun x ↦ ‖W1p.gradient u x‖) 2 (volume.restrict (Ω : Set _)) :=
        (Lp.memLp (W1p.gradient u)).norm
      have hmv : MemLp (fun x ↦ ‖W1p.gradient v x‖) 2 (volume.restrict (Ω : Set _)) :=
        (Lp.memLp (W1p.gradient v)).norm
      have hu_norm : ‖hmu.toLp (fun x ↦ ‖W1p.gradient u x‖)‖ = ‖W1p.gradient u‖ := by
        rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable (W1p.gradient u)), ← Lp.norm_def]
      have hv_norm : ‖hmv.toLp (fun x ↦ ‖W1p.gradient v x‖)‖ = ‖W1p.gradient v‖ := by
        rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable (W1p.gradient v)), ← Lp.norm_def]
      have hinner_eq : ∫ x in (Ω : Set _), ‖W1p.gradient u x‖ * ‖W1p.gradient v x‖ =
          ⟪hmu.toLp (fun x ↦ ‖W1p.gradient u x‖), hmv.toLp (fun x ↦ ‖W1p.gradient v x‖)⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hmu.coeFn_toLp, hmv.coeFn_toLp] with x hux hvx
        rw [RCLike.inner_apply, conj_trivial, hux, hvx, mul_comm]
      calc ∫ x in (Ω : Set _), ‖⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ‖
          ≤ ∫ x in (Ω : Set _), ‖W1p.gradient u x‖ * ‖W1p.gradient v x‖ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (hmu.integrable_mul hmv)
              (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
        _ = ⟪hmu.toLp _, hmv.toLp _⟫_ℝ := hinner_eq
        _ ≤ ‖hmu.toLp _‖ * ‖hmv.toLp _‖ := real_inner_le_norm _ _
        _ = ‖W1p.gradient u‖ * ‖W1p.gradient v‖ := by rw [hu_norm, hv_norm]
    have hcs2 : ∫ x in (Ω : Set _), ‖W1p.value u x * W1p.value v x‖ ≤
        ‖W1p.value u‖ * ‖W1p.value v‖ := by
      have hmu : MemLp (fun x ↦ ‖W1p.value u x‖) 2 (volume.restrict (Ω : Set _)) :=
        (Lp.memLp (W1p.value u)).norm
      have hmv : MemLp (fun x ↦ ‖W1p.value v x‖) 2 (volume.restrict (Ω : Set _)) :=
        (Lp.memLp (W1p.value v)).norm
      have hu_norm : ‖hmu.toLp (fun x ↦ ‖W1p.value u x‖)‖ = ‖W1p.value u‖ := by
        rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable (W1p.value u)), ← Lp.norm_def]
      have hv_norm : ‖hmv.toLp (fun x ↦ ‖W1p.value v x‖)‖ = ‖W1p.value v‖ := by
        rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable (W1p.value v)), ← Lp.norm_def]
      have hinner_eq : ∫ x in (Ω : Set _), ‖W1p.value u x * W1p.value v x‖ =
          ⟪hmu.toLp (fun x ↦ ‖W1p.value u x‖), hmv.toLp (fun x ↦ ‖W1p.value v x‖)⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hmu.coeFn_toLp, hmv.coeFn_toLp] with x hux hvx
        rw [RCLike.inner_apply, conj_trivial, hux, hvx, norm_mul, mul_comm]
      calc ∫ x in (Ω : Set _), ‖W1p.value u x * W1p.value v x‖
          = ⟪hmu.toLp _, hmv.toLp _⟫_ℝ := hinner_eq
        _ ≤ ‖hmu.toLp _‖ * ‖hmv.toLp _‖ := real_inner_le_norm _ _
        _ = ‖W1p.value u‖ * ‖W1p.value v‖ := by rw [hu_norm, hv_norm]
    exact add_le_add (mul_le_mul_of_nonneg_left hcs1 hMk.1)
      (mul_le_mul_of_nonneg_left hcs2 hMa.1)
  have habs_int : |∫ x in (Ω : Set _), (k x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
      a x * (W1p.value u x * W1p.value v x))| ≤
      ∫ x in (Ω : Set _), |k x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
        a x * (W1p.value u x * W1p.value v x)| :=
    by simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x ↦ k x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
        a x * (W1p.value u x * W1p.value v x))
  have hgrad : ‖W1p.gradient u‖ * ‖W1p.gradient v‖ ≤ ‖u‖ * ‖v‖ :=
    mul_le_mul (W1p.norm_gradient_le u) (W1p.norm_gradient_le v) (norm_nonneg _) (norm_nonneg _)
  have hval : ‖W1p.value u‖ * ‖W1p.value v‖ ≤ ‖u‖ * ‖v‖ :=
    mul_le_mul (W1p.norm_value_le u) (W1p.norm_value_le v) (norm_nonneg _) (norm_nonneg _)
  calc |∫ x in (Ω : Set _), (k x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
          a x * (W1p.value u x * W1p.value v x))|
      ≤ Mk * (‖W1p.gradient u‖ * ‖W1p.gradient v‖) +
          Ma * (‖W1p.value u‖ * ‖W1p.value v‖) := habs_int.trans hbound
    _ ≤ Mk * (‖u‖ * ‖v‖) + Ma * (‖u‖ * ‖v‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hgrad hMk.1) (mul_le_mul_of_nonneg_left hval hMa.1)
    _ = (Mk + Ma) * ‖u‖ * ‖v‖ := by ring

/-- Continuous symmetric bilinear energy form
`B(u, v) = ∫_Ω (k(y) ⟪∇u(y), ∇v(y)⟫ + a(y) u(y) v(y)) dy` on `W^{1,2}(Ω)` for coefficients
`k, a ∈ C(closure Ω)` on a domain with compact closure. -/
def variableNeumannForm (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ_comp : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (k a : EuclideanSpace ℝ (Fin N) → ℝ)
    (hk : ContinuousOn k (closure (Ω : Set _))) (ha : ContinuousOn a (closure (Ω : Set _))) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (variableNeumannFormAux Ω hΩ_comp k a hk ha).mkContinuous₂
    ((exists_bound_on_closure hΩ_comp hk).choose + (exists_bound_on_closure hΩ_comp ha).choose)
    (variableNeumannFormAux_bound Ω hΩ_comp k a hk ha)

/-- Integral formula evaluating `variableNeumannForm`. -/
@[simp]
theorem variableNeumannForm_apply (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ_comp : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (k a : EuclideanSpace ℝ (Fin N) → ℝ)
    (hk : ContinuousOn k (closure (Ω : Set _))) (ha : ContinuousOn a (closure (Ω : Set _)))
    (u v : W1p volume Ω 2) :
    variableNeumannForm Ω hΩ_comp k a hk ha u v =
      ∫ x in (Ω : Set _), (k x * ⟪W1p.gradient u x, W1p.gradient v x⟫_ℝ +
        a x * (W1p.value u x * W1p.value v x)) := by
  rw [variableNeumannForm, LinearMap.mkContinuous₂_apply]
  rfl

/-- Symmetry of `variableNeumannForm`. -/
theorem variableNeumannForm_symm (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (hΩ_comp : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    (k a : EuclideanSpace ℝ (Fin N) → ℝ)
    (hk : ContinuousOn k (closure (Ω : Set _))) (ha : ContinuousOn a (closure (Ω : Set _)))
    (u v : W1p volume Ω 2) :
    variableNeumannForm Ω hΩ_comp k a hk ha u v =
      variableNeumannForm Ω hΩ_comp k a hk ha v u := by
  simp only [variableNeumannForm_apply, real_inner_comm, mul_comm (W1p.value u _) (W1p.value v _)]

end VariableForm

section AbstractHilbertHelpers

private lemma clm_bilinear_smul_left {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (c : ℝ) (x y : V) :
    B (c • x) y = c * B x y := by
  rw [map_smul]
  rfl

private lemma exists_norm_one_tendsto_zero_of_not_isCoercive {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hB_nn : ∀ v : V, 0 ≤ B v v) (hnot : ¬ IsCoercive B) :
    ∃ u : ℕ → V, (∀ n, ‖u n‖ = 1) ∧ Tendsto (fun n ↦ B (u n) (u n)) atTop (𝓝 0) := by
  have hseq : ∀ n : ℕ, ∃ u : V, B u u < ((n : ℝ) + 1)⁻¹ * ‖u‖ ^ 2 := by
    intro n
    by_contra! hall
    exact hnot ⟨((n : ℝ) + 1)⁻¹, by positivity, fun u ↦ by
      simpa only [mul_assoc, sq] using hall u⟩
  choose u_raw hu_raw using hseq
  have hnorm_pos : ∀ n : ℕ, 0 < ‖u_raw n‖ := fun n ↦ by
    by_contra! hle
    have h0 : u_raw n = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hlt := hu_raw n
    simp [h0] at hlt
  let u : ℕ → V := fun n ↦ (‖u_raw n‖)⁻¹ • u_raw n
  have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 := fun n ↦ by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hnorm_pos n)),
      inv_mul_cancel₀ (hnorm_pos n).ne']
  have hu_B_lt : ∀ n : ℕ, B (u n) (u n) < ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    dsimp only [u]
    rw [clm_bilinear_smul_left, map_smul, smul_eq_mul, ← mul_assoc]
    have hr : 0 < ‖u_raw n‖ := hnorm_pos n
    have hlt := mul_lt_mul_of_pos_left (hu_raw n)
      (mul_pos (inv_pos.mpr hr) (inv_pos.mpr hr))
    have hsq : ((‖u_raw n‖)⁻¹ * (‖u_raw n‖)⁻¹) * (((n : ℝ) + 1)⁻¹ * ‖u_raw n‖ ^ 2) =
        ((n : ℝ) + 1)⁻¹ := by
      field_simp [hr.ne']
    linarith
  refine ⟨u, hu_norm, squeeze_zero (fun n ↦ hB_nn (u n)) (fun n ↦ (hu_B_lt n).le) ?_⟩
  simpa [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

private lemma clm_bilinear_add_left {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (x y z : V) :
    B (x + y) z = B x z + B y z := by
  rw [map_add]
  rfl

private lemma clm_bilinear_continuous_diag {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) :
    Continuous (fun v : V ↦ B v v) :=
  B.isBoundedBilinearMap.continuous.comp (continuous_id.prodMk continuous_id)

private lemma isCoercive_of_rellich_abstract {V H G : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : V →L[ℝ] V →L[ℝ] ℝ)
    (valL : V →L[ℝ] H) (gradL : V →L[ℝ] G)
    (k₀ : ℝ) (hk₀ : 0 < k₀)
    (hlower : ∀ v : V, k₀ * ‖gradL v‖ ^ 2 ≤ B v v)
    (hnorm_le : ∀ v : V, ‖v‖ ≤ ‖valL v‖ + ‖gradL v‖)
    (hcomp : IsCompactOperator valL)
    (hzero : ∀ w : V, B w w = 0 → w = 0) :
    IsCoercive B := by
  have hB_nn : ∀ v : V, 0 ≤ B v v := fun v ↦
    (mul_nonneg hk₀.le (sq_nonneg _)).trans (hlower v)
  by_contra hnot
  obtain ⟨u, hu_norm, hu_B_tendsto⟩ :=
    exists_norm_one_tendsto_zero_of_not_isCoercive B hB_nn hnot
  have hu_grad_tendsto : Tendsto (fun n ↦ gradL (u n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_tendsto : Tendsto (fun n ↦ ‖gradL (u n)‖ ^ 2) atTop (𝓝 0) := by
      have hmul0 : Tendsto (fun n ↦ k₀⁻¹ * B (u n) (u n)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hu_B_tendsto.const_mul k₀⁻¹
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hmul0
      calc ‖gradL (u n)‖ ^ 2
          = (k₀⁻¹ * k₀) * ‖gradL (u n)‖ ^ 2 := by rw [inv_mul_cancel₀ hk₀.ne', one_mul]
        _ = k₀⁻¹ * (k₀ * ‖gradL (u n)‖ ^ 2) := mul_assoc _ _ _
        _ ≤ k₀⁻¹ * B (u n) (u n) :=
            mul_le_mul_of_nonneg_left (hlower (u n)) (inv_pos.mpr hk₀).le
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  have hS_bdd : Bornology.IsBounded (Set.range u) :=
    Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, by rintro _ ⟨n, rfl⟩; simp [hu_norm n]⟩
  have hK_comp : IsCompact (closure (valL '' Set.range u)) :=
    hcomp.isCompact_closure_image_of_bounded hS_bdd
  obtain ⟨v_lim, -, φ, hφ_mono, hφ_lim⟩ :=
    hK_comp.isSeqCompact (fun n ↦ subset_closure ⟨u n, ⟨n, rfl⟩, rfl⟩)
  have hgrad_cauchy : CauchySeq (fun k ↦ gradL (u (φ k))) :=
    (hu_grad_tendsto.comp hφ_mono.tendsto_atTop).cauchySeq
  have hval_cauchy : CauchySeq (fun k ↦ valL (u (φ k))) := hφ_lim.cauchySeq
  have hu_cauchy : CauchySeq (fun k ↦ u (φ k)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := Metric.cauchySeq_iff.mp hval_cauchy (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := Metric.cauchySeq_iff.mp hgrad_cauchy (ε / 2) (half_pos hε)
    refine ⟨max K₁ K₂, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hle := hnorm_le (u (φ m) - u (φ n))
    rw [map_sub, map_sub] at hle
    have h1 : ‖valL (u (φ m)) - valL (u (φ n))‖ < ε / 2 := by
      simpa [dist_eq_norm] using
        hK₁ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
    have h2 : ‖gradL (u (φ m)) - gradL (u (φ n))‖ < ε / 2 := by
      simpa [dist_eq_norm] using
        hK₂ m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
    exact hle.trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))
  obtain ⟨w_lim, hw_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hw_norm : ‖w_lim‖ = 1 := by
    have hcont : Tendsto (fun k ↦ ‖u (φ k)‖) atTop (𝓝 ‖w_lim‖) :=
      (continuous_norm.tendsto w_lim).comp hw_lim
    simp only [hu_norm] at hcont
    exact tendsto_nhds_unique hcont tendsto_const_nhds
  have hB_w : B w_lim w_lim = 0 := by
    have h1 := ((clm_bilinear_continuous_diag B).tendsto w_lim).comp hw_lim
    have h2 := hu_B_tendsto.comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hw_zero : w_lim = 0 := hzero w_lim hB_w
  rw [hw_zero, norm_zero] at hw_norm
  norm_num at hw_norm

private lemma clm_bilinear_sum_left {V ι : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (s : Finset ι) (f : ι → V) (y : V) :
    B (∑ i ∈ s, f i) y = ∑ i ∈ s, B (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih =>
      rw [Finset.sum_insert ha, clm_bilinear_add_left, ih, Finset.sum_insert ha]

private lemma exists_uniform_spectral_proj_bound_abstract {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : IsCoercive B) (hsymm : ∀ u v : V, B u v = B v u)
    (J : V →L[ℝ] H) (ψ : HilbertBasis ℕ ℝ H) (eigval : ℕ → ℝ) (e : ℕ → V)
    (hval : ∀ n, J (e n) = ψ n)
    (heig : ∀ n (v : V), B (e n) v = eigval n * ⟪ψ n, J v⟫_ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ m : ℕ,
      ‖∑ i ∈ Finset.range m, ((innerSL ℝ (ψ i)).comp J).smulRight (e i)‖ ≤ M := by
  obtain ⟨γ₀, hγ₀_pos, hγ₀⟩ := hB
  have hB_nn : ∀ w : V, 0 ≤ B w w := fun w ↦
    (mul_nonneg (mul_nonneg hγ₀_pos.le (norm_nonneg w)) (norm_nonneg w)).trans (hγ₀ w)
  let c₀ : ℝ := ‖B‖ + 1
  have hc₀_pos : 0 < c₀ := by positivity
  let M : ℝ := Real.sqrt (c₀ / γ₀)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (div_pos hc₀_pos hγ₀_pos)
  refine ⟨M, hM_pos, fun m ↦ ?_⟩
  let Pm : V →L[ℝ] V := ∑ i ∈ Finset.range m, ((innerSL ℝ (ψ i)).comp J).smulRight (e i)
  refine ContinuousLinearMap.opNorm_le_bound Pm hM_pos.le fun u ↦ ?_
  let P : V := Pm u
  have hPm_apply : P = ∑ i ∈ Finset.range m, ⟪ψ i, J u⟫_ℝ • e i := by
    simp [P, Pm]
  have hBP_orth : B P (u - P) = 0 := by
    have hB_ei_P : ∀ i ∈ Finset.range m, B (e i) P = B (e i) u := by
      intro i hi
      rw [hPm_apply, map_sum]
      have hsum : (∑ j ∈ Finset.range m, B (e i) (⟪ψ j, J u⟫_ℝ • e j)) =
          ∑ j ∈ Finset.range m, ⟪ψ j, J u⟫_ℝ * (eigval i * ⟪ψ i, ψ j⟫_ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul, heig i (e j), hval j]
      rw [hsum, Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, ψ.orthonormal.1 i, one_pow, mul_one, heig i u, mul_comm]
      · intro j _ hji
        rw [ψ.orthonormal.2 (Ne.symm hji), mul_zero, mul_zero]
      · intro hni
        exact absurd hi hni
    have hPlin : B P (u - P) = ∑ i ∈ Finset.range m, B (⟪ψ i, J u⟫_ℝ • e i) (u - P) := by
      have hP1 : B P = B (∑ i ∈ Finset.range m, ⟪ψ i, J u⟫_ℝ • e i) := congrArg B hPm_apply
      rw [DFunLike.congr_fun hP1 (u - P), clm_bilinear_sum_left]
    rw [hPlin]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [clm_bilinear_smul_left, map_sub, hB_ei_P i hi, sub_self, mul_zero]
  have hP_energy_le : B P P ≤ B u u := by
    have hsplit : B u u = B P P + 2 * B P (u - P) + B (u - P) (u - P) := by
      have hu_eq : u = P + (u - P) := by abel
      conv_lhs => rw [hu_eq]
      rw [clm_bilinear_add_left, map_add, map_add, hsymm (u - P) P]
      ring
    rw [hsplit, hBP_orth, mul_zero, add_zero]
    linarith [hB_nn (u - P)]
  have hB_diag : B u u ≤ c₀ * ‖u‖ ^ 2 := by
    have h1 : (B u) u ≤ ‖B‖ * ‖u‖ * ‖u‖ :=
      (le_abs_self _).trans (ContinuousLinearMap.le_opNorm₂ B u u)
    have h2 : ‖B‖ ≤ c₀ := by linarith
    have h3 : ‖B‖ * ‖u‖ * ‖u‖ ≤ c₀ * ‖u‖ ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2 (norm_nonneg u)) (norm_nonneg u)
    exact h1.trans h3
  have hlower := hγ₀ P
  have hsq : ‖P‖ ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
    calc ‖P‖ ^ 2
        = γ₀⁻¹ * (γ₀ * ‖P‖ * ‖P‖) := by
          have : γ₀⁻¹ * (γ₀ * ‖P‖ * ‖P‖) = (γ₀⁻¹ * γ₀) * (‖P‖ * ‖P‖) := by ring
          rw [this, inv_mul_cancel₀ hγ₀_pos.ne', one_mul, sq]
      _ ≤ γ₀⁻¹ * B P P := mul_le_mul_of_nonneg_left hlower (inv_pos.mpr hγ₀_pos).le
      _ ≤ γ₀⁻¹ * B u u := mul_le_mul_of_nonneg_left hP_energy_le (inv_pos.mpr hγ₀_pos).le
      _ ≤ γ₀⁻¹ * (c₀ * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hB_diag (inv_pos.mpr hγ₀_pos).le
      _ = (c₀ / γ₀) * ‖u‖ ^ 2 := by ring
      _ = M ^ 2 * ‖u‖ ^ 2 := by rw [Real.sq_sqrt (div_pos hc₀_pos hγ₀_pos).le]
  nlinarith [norm_nonneg P, mul_nonneg hM_pos.le (norm_nonneg u)]

end AbstractHilbertHelpers

section VariableFormMain

variable {N : ℕ}

/-- **Coercivity of the variable-coefficient Neumann form on smooth bounded domains.** Whenever
`Ω ⊂ ℝ^N` (`N ≥ 1`) is a smooth bounded domain, `k, a ∈ C(closure Ω)` satisfy `k ≥ k₀ > 0` and
`a > 0` pointwise on `Ω`, the bilinear form `variableNeumannForm Ω hΩ.isCompact_closure k a hk ha`
is coercive on `W^{1,2}(Ω)`, proved by Rellich–Kondrachov compactness without requiring
`inf_Ω a > 0`. -/
theorem isCoercive_variableNeumannForm (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {k a : EuclideanSpace ℝ (Fin N) → ℝ}
    (hk : ContinuousOn k (closure (Ω : Set _))) (ha : ContinuousOn a (closure (Ω : Set _)))
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk_ge : ∀ x ∈ (Ω : Set _), k₀ ≤ k x)
    (ha_pos : ∀ x ∈ (Ω : Set _), 0 < a x) :
    IsCoercive (variableNeumannForm Ω hΩ.isCompact_closure k a hk ha) := by
  have hB_diag_eq : ∀ v : W1p volume Ω 2,
      variableNeumannForm Ω hΩ.isCompact_closure k a hk ha v v =
        ∫ x in (Ω : Set _), (k x * ‖W1p.gradient v x‖ ^ 2 + a x * (W1p.value v x) ^ 2) := by
    intro v
    rw [variableNeumannForm_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq, sq (W1p.value v x)]
  refine isCoercive_of_rellich_abstract
    (variableNeumannForm Ω hΩ.isCompact_closure k a hk ha)
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2))
    k₀ hk₀
    (fun v ↦ ?_)
    (fun v ↦ by
      rw [W1p.valueL_apply, W1p.gradientL_apply]
      exact W1p.norm_le_norm_value_add_norm_gradient v)
    (isCompactOperator_valueL_of_isSmoothBoundedDomain hN hΩ)
    (fun w_lim hB_w ↦ ?_)
  · rw [W1p.gradientL_apply, hB_diag_eq v,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq v, ← integral_const_mul]
    refine integral_mono_ae
      (((Lp.memLp (W1p.gradient v)).integrable_norm_pow (by norm_num)).const_mul k₀)
      ((integrable_variableNeumann_integrand hΩ.isCompact_closure hk ha v v).congr
        (ae_of_all _ fun x ↦ by
          dsimp only
          rw [real_inner_self_eq_norm_sq, sq (W1p.value v x)])) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (hk_ge x hx) (sq_nonneg _))
      (mul_nonneg (ha_pos x hx).le (sq_nonneg _))
  · have ha_int : Integrable (fun x ↦ a x * (W1p.value w_lim x) ^ 2)
        (volume.restrict (Ω : Set _)) := by
      obtain ⟨Ma, _, hMa⟩ := exists_bound_on_closure hΩ.isCompact_closure ha
      refine Integrable.mono' ((Lp.memLp (W1p.value w_lim)).integrable_sq.const_mul Ma)
        (((ha.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet).mul
          (Lp.memLp (W1p.value w_lim)).integrable_sq.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_pos x hx).le, abs_of_nonneg (sq_nonneg _)]
      have hax : a x ≤ Ma := (abs_of_nonneg (ha_pos x hx).le) ▸ hMa x hx
      exact mul_le_mul_of_nonneg_right hax (sq_nonneg _)
    have ha_zero_int : ∫ x in (Ω : Set _), a x * (W1p.value w_lim x) ^ 2 = 0 := by
      have hle1 : ∫ x in (Ω : Set _), a x * (W1p.value w_lim x) ^ 2 ≤
          variableNeumannForm Ω hΩ.isCompact_closure k a hk ha w_lim w_lim := by
        rw [hB_diag_eq w_lim]
        refine integral_mono_ae ha_int
          ((integrable_variableNeumann_integrand hΩ.isCompact_closure hk ha w_lim w_lim).congr
            (ae_of_all _ fun x ↦ by
              dsimp only
              rw [real_inner_self_eq_norm_sq, sq (W1p.value w_lim x)])) ?_
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact le_add_of_nonneg_left (mul_nonneg (hk₀.le.trans (hk_ge x hx)) (sq_nonneg _))
      have hge0 : 0 ≤ ∫ x in (Ω : Set _), a x * (W1p.value w_lim x) ^ 2 := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact mul_nonneg (ha_pos x hx).le (sq_nonneg _)
      exact le_antisymm (hle1.trans (le_of_eq hB_w)) hge0
    have ha_ae_zero : ∀ᵐ x ∂volume.restrict (Ω : Set _), a x * (W1p.value w_lim x) ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact mul_nonneg (ha_pos x hx).le (sq_nonneg _)) ha_int).mp ha_zero_int
    have hw_val_ae_zero : (W1p.value w_lim : _ → _) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
      filter_upwards [ha_ae_zero, ae_restrict_mem Ω.isOpen.measurableSet] with x hx_eq hxΩ
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hx_eq).resolve_left (ha_pos x hxΩ).ne')
    have hw_val_zero : W1p.value w_lim = 0 :=
      Lp.ext (hw_val_ae_zero.trans (Lp.coeFn_zero _ _ _).symm)
    exact W1p.ext_value (by rw [hw_val_zero]; simp [← W1p.valueL_apply])

/-- Negative-sign Lax–Milgram weak solution operator `K : L²(Ω) →L[ℝ] W^{1,2}(Ω)` solving the
homogeneous Neumann boundary value problem `div(k ∇u) - a u = f`, `∂_n u = 0` on `Ω`, i.e.,
`variableNeumannForm Ω hΩ_comp k a hk ha (K f) v = -⟪f, W1p.value v⟫_{L²}` for all
`v ∈ W^{1,2}(Ω)`. -/
def variableNeumannSolutionOp (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {k a : EuclideanSpace ℝ (Fin N) → ℝ}
    (hk : ContinuousOn k (closure (Ω : Set _))) (ha : ContinuousOn a (closure (Ω : Set _)))
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk_ge : ∀ x ∈ (Ω : Set _), k₀ ≤ k x)
    (ha_pos : ∀ x ∈ (Ω : Set _), 0 < a x) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ] W1p volume Ω 2 :=
  -((isCoercive_variableNeumannForm hN hΩ hk ha hk₀ hk_ge ha_pos).formSolutionMap
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))

/-- Weak variational identity satisfied by `variableNeumannSolutionOp`:
`B(K f, v) = -⟪f, W1p.value v⟫_{L²}` for all `f ∈ L²(Ω)` and `v ∈ W^{1,2}(Ω)`. -/
theorem variableNeumannForm_variableNeumannSolutionOp (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {k a : EuclideanSpace ℝ (Fin N) → ℝ}
    (hk : ContinuousOn k (closure (Ω : Set _))) (ha : ContinuousOn a (closure (Ω : Set _)))
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk_ge : ∀ x ∈ (Ω : Set _), k₀ ≤ k x)
    (ha_pos : ∀ x ∈ (Ω : Set _), 0 < a x)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) (v : W1p volume Ω 2) :
    variableNeumannForm Ω hΩ.isCompact_closure k a hk ha
      (variableNeumannSolutionOp hN hΩ hk ha hk₀ hk_ge ha_pos f) v = -⟪f, W1p.value v⟫_ℝ := by
  simp [variableNeumannSolutionOp, map_neg, IsCoercive.apply_formSolutionMap, W1p.valueL_apply]

/-- Uniqueness of the weak solution of `div(k ∇u) - a u = f`, `∂_n u = 0` in `W^{1,2}(Ω)`. -/
theorem eq_variableNeumannSolutionOp (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {k a : EuclideanSpace ℝ (Fin N) → ℝ}
    (hk : ContinuousOn k (closure (Ω : Set _))) (ha : ContinuousOn a (closure (Ω : Set _)))
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk_ge : ∀ x ∈ (Ω : Set _), k₀ ≤ k x)
    (ha_pos : ∀ x ∈ (Ω : Set _), 0 < a x)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))} {u : W1p volume Ω 2}
    (hu : ∀ v : W1p volume Ω 2,
      variableNeumannForm Ω hΩ.isCompact_closure k a hk ha u v = -⟪f, W1p.value v⟫_ℝ) :
    u = variableNeumannSolutionOp hN hΩ hk ha hk₀ hk_ge ha_pos f := by
  have hneg := (isCoercive_variableNeumannForm hN hΩ hk ha hk₀ hk_ge ha_pos).eq_formSolutionMap
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) (h := f) (u := -u) fun v ↦ by
      rw [map_neg, neg_apply, hu v, neg_neg, W1p.valueL_apply]
  simpa [variableNeumannSolutionOp] using congrArg Neg.neg hneg

/-- Injectivity of `variableNeumannSolutionOp : L²(Ω) →L[ℝ] W^{1,2}(Ω)`. -/
theorem injective_variableNeumannSolutionOp (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {k a : EuclideanSpace ℝ (Fin N) → ℝ}
    (hk : ContinuousOn k (closure (Ω : Set _))) (ha : ContinuousOn a (closure (Ω : Set _)))
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk_ge : ∀ x ∈ (Ω : Set _), k₀ ≤ k x)
    (ha_pos : ∀ x ∈ (Ω : Set _), 0 < a x) :
    Function.Injective (variableNeumannSolutionOp hN hΩ hk ha hk₀ hk_ge ha_pos) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have horth : ∀ v : W1p volume Ω 2, ⟪f, W1p.value v⟫_ℝ = 0 := fun v ↦ by
    have h := variableNeumannForm_variableNeumannSolutionOp hN hΩ hk ha hk₀ hk_ge ha_pos f v
    rw [hf, map_zero, zero_apply] at h
    exact neg_eq_zero.mp h.symm
  have hzero : ∀ g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))),
      ⟪f, g⟫_ℝ = 0 := fun g ↦
    (denseRange_valueL_two Ω).induction_on g
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun v ↦ by
        simpa [W1p.valueL_apply] using horth v
  exact inner_self_eq_zero (𝕜 := ℝ).mp (hzero f)

/-- `variableNeumannSolutionOp` is negative semidefinite on `L²(Ω)`:
`⟪W1p.value (K f), f⟫_{L²} = -B(K f, K f) ≤ 0` for every `f ∈ L²(Ω)`. -/
theorem inner_value_variableNeumannSolutionOp_nonpos (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {k a : EuclideanSpace ℝ (Fin N) → ℝ}
    (hk : ContinuousOn k (closure (Ω : Set _))) (ha : ContinuousOn a (closure (Ω : Set _)))
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk_ge : ∀ x ∈ (Ω : Set _), k₀ ≤ k x)
    (ha_pos : ∀ x ∈ (Ω : Set _), 0 < a x)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) :
    ⟪W1p.value (variableNeumannSolutionOp hN hΩ hk ha hk₀ hk_ge ha_pos f), f⟫_ℝ ≤ 0 := by
  let K := variableNeumannSolutionOp hN hΩ hk ha hk₀ hk_ge ha_pos
  have h1 : ⟪W1p.value (K f), f⟫_ℝ =
      -(variableNeumannForm Ω hΩ.isCompact_closure k a hk ha (K f) (K f)) := by
    rw [real_inner_comm, variableNeumannForm_variableNeumannSolutionOp, neg_neg]
  rw [h1]
  exact neg_nonpos.mpr
    ((isCoercive_variableNeumannForm hN hΩ hk ha hk₀ hk_ge ha_pos).apply_self_nonneg (K f))

end VariableFormMain

/-! ### Countable orthonormal eigenbasis and uniformly bounded `W^{1,2}` spectral projectors -/

section SpectralProjectors

variable {N : ℕ}

/-- Finite-rank spectral truncation operator `P_m : W^{1,2}(Ω) →L[ℝ] W^{1,2}(Ω)` defined by
`P_m u = ∑ i ∈ Finset.range m, ⟪W1p.value u, ψ i⟫_{L²} • e i`. -/
def variableNeumannProj {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (ψ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
    (e : ℕ → W1p volume Ω 2) (m : ℕ) : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 :=
  ∑ i ∈ Finset.range m,
    ((innerSL ℝ (ψ i)).comp (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))).smulRight (e i)

/-- Evaluation formula for `variableNeumannProj`. -/
@[simp]
theorem variableNeumannProj_apply {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (ψ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
    (e : ℕ → W1p volume Ω 2) (m : ℕ) (u : W1p volume Ω 2) :
    variableNeumannProj ψ e m u = ∑ i ∈ Finset.range m, ⟪ψ i, W1p.value u⟫_ℝ • e i := by
  simp [variableNeumannProj, W1p.valueL_apply]

/-- **Spectral basis and uniformly bounded `W^{1,2}(Ω)` projections for `div(k ∇u) - a u`.**
Let `Ω ⊂ ℝ^N` (`N ≥ 1`) be a nonempty smooth bounded domain with `k ≥ k₀ > 0` and `a > 0`
continuous on `closure Ω`. Then there exist a Hilbert basis `ψ` of `L²(Ω)`, `W^{1,2}(Ω)`
eigenfunctions `e : ℕ → W^{1,2}(Ω)`, positive monotone divergent eigenvalues `μ : ℕ → ℝ`, and a
uniform constant `M > 0` independent of `m` such that:
1. `W1p.value (e n) = ψ n` for all `n`;
2. `B (e n) v = μ n * ⟪ψ n, W1p.value v⟫_{L²}` for all `v ∈ W^{1,2}(Ω)`;
3. `K (ψ n) = -(μ n)⁻¹ • e n`;
4. `‖variableNeumannProj ψ e m‖ ≤ M` for all `m : ℕ`. -/
theorem exists_variableNeumann_spectral_basis_and_uniform_proj_bound (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    {k a : EuclideanSpace ℝ (Fin N) → ℝ}
    (hk : ContinuousOn k (closure (Ω : Set _))) (ha : ContinuousOn a (closure (Ω : Set _)))
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk_ge : ∀ x ∈ (Ω : Set _), k₀ ≤ k x)
    (ha_pos : ∀ x ∈ (Ω : Set _), 0 < a x) :
    ∃ (ψ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
      (eigval : ℕ → ℝ) (e : ℕ → W1p volume Ω 2) (M : ℝ),
      0 < M ∧
      (∀ n, 0 < eigval n) ∧
      Monotone eigval ∧
      Tendsto eigval atTop atTop ∧
      (∀ n, W1p.value (e n) = ψ n) ∧
      (∀ n (v : W1p volume Ω 2),
        variableNeumannForm Ω hΩ.isCompact_closure k a hk ha (e n) v =
          eigval n * ⟪ψ n, W1p.value v⟫_ℝ) ∧
      (∀ n, variableNeumannSolutionOp hN hΩ hk ha hk₀ hk_ge ha_pos (ψ n) =
        -(eigval n)⁻¹ • e n) ∧
      (∀ m : ℕ, ‖variableNeumannProj ψ e m‖ ≤ M) := by
  have hB : IsCoercive (variableNeumannForm Ω hΩ.isCompact_closure k a hk ha) :=
    isCoercive_variableNeumannForm hN hΩ hk ha hk₀ hk_ge ha_pos
  have hcomp : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
    isCompactOperator_valueL_of_isSmoothBoundedDomain hN hΩ
  have hdense : DenseRange (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
    denseRange_valueL_two Ω
  have hsymm := variableNeumannForm_symm Ω hΩ.isCompact_closure k a hk ha
  have hinf_L2 :
      ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))) := by
    intro hfin
    have : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
      have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega : 0 < N)
      exact ⟨⟨EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ), 0, fun h ↦ by
        have h0 := congrArg (fun z ↦ z ⟨0, hN⟩) h
        simp at h0⟩⟩
    have hinj : Function.Injective (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) :=
      fun u v huv ↦ W1p.ext_value (by simpa [W1p.valueL_apply] using huv)
    exact W1p.not_finiteDimensional (mu := volume) (Omega := Ω) (p := 2) hΩ_ne
      (Module.Finite.of_injective (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap
        hinj)
  obtain ⟨ψ, eigval, e, hpos, hmono, htend, hval, heig, -⟩ :=
    hB.exists_hilbertBasis_nat_forall_apply_eq_smul_inner hcomp hdense hsymm hinf_L2
  have heig' : ∀ n (v : W1p volume Ω 2),
      variableNeumannForm Ω hΩ.isCompact_closure k a hk ha (e n) v =
        eigval n * ⟪ψ n, W1p.valueL (mu := volume) (Omega := Ω) (p := 2) v⟫_ℝ :=
    fun n v ↦ by rw [← hval n]; exact heig n v
  obtain ⟨M, hM_pos, hPm⟩ := exists_uniform_spectral_proj_bound_abstract
    (variableNeumannForm Ω hΩ.isCompact_closure k a hk ha) hB hsymm
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) ψ eigval e hval heig'
  refine ⟨ψ, eigval, e, M, hM_pos, hpos, hmono, htend,
    fun n ↦ by simpa [W1p.valueL_apply] using hval n,
    fun n v ↦ by simpa [W1p.valueL_apply] using heig' n v,
    fun n ↦ ?_,
    hPm⟩
  symm
  apply eq_variableNeumannSolutionOp hN hΩ hk ha hk₀ hk_ge ha_pos
  intro v
  rw [clm_bilinear_smul_left,
    show variableNeumannForm Ω hΩ.isCompact_closure k a hk ha (e n) v =
      eigval n * ⟪ψ n, W1p.value v⟫_ℝ by simpa [W1p.valueL_apply] using heig' n v,
    neg_mul, ← mul_assoc, inv_mul_cancel₀ (hpos n).ne', one_mul]

end SpectralProjectors

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma abs_coord_lt_one_of_mem_unitBall {y : EuclideanSpace ℝ (Fin 1)}
    (hy : y ∈ (⟨ball 0 1, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin 1)))) :
    |y 0| < 1 := by
  have hb : ‖y‖ < 1 := by
    change y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1 at hy
    simpa [Metric.mem_ball, dist_zero_right] using hy
  exact (PiLp.norm_apply_le y 0).trans_lt hb

/-- Unit-ball non-vacuity witness for `variableNeumannSolutionOp` and spectral projectors in 1D
with strictly variable non-constant coefficients `k(y) = 1 + y²` and `a(y) = 2 + y`. -/
theorem exists_variableNeumann_unitBall_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ball 0 1, isOpen_ball⟩
    let k : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ 1 + (y 0) ^ 2
    let a : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ 2 + y 0
    ∃ (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin 1))))
      (hk : ContinuousOn k (closure (Ω : Set _)))
      (ha : ContinuousOn a (closure (Ω : Set _)))
      (ψ : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))))
      (eigval : ℕ → ℝ) (e : ℕ → W1p volume Ω 2) (M : ℝ),
      0 < M ∧
      (∀ n, variableNeumannSolutionOp le_rfl hΩ hk ha one_pos
        (fun y _ ↦ by dsimp [k]; nlinarith [sq_nonneg (y 0)])
        (fun y hy ↦ by dsimp [a]; linarith [(abs_lt.mp (abs_coord_lt_one_of_mem_unitBall hy)).1])
        (ψ n) = -(eigval n)⁻¹ • e n) ∧
      (∀ m : ℕ, ‖variableNeumannProj ψ e m‖ ≤ M) := by
  intro Ω k a
  have hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    isSmoothBoundedDomain_ball (n := 1) 0 one_pos
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 1))).Nonempty := ⟨0, Metric.mem_ball_self one_pos⟩
  have hk : ContinuousOn k (closure (Ω : Set _)) :=
    (continuous_const.add ((EuclideanSpace.proj 0).continuous.pow 2)).continuousOn
  have ha : ContinuousOn a (closure (Ω : Set _)) :=
    (continuous_const.add (EuclideanSpace.proj 0).continuous).continuousOn
  have hk_ge : ∀ y ∈ (Ω : Set _), (1 : ℝ) ≤ k y := fun y _ ↦ by
    dsimp [k]; nlinarith [sq_nonneg (y 0)]
  have ha_pos : ∀ y ∈ (Ω : Set _), 0 < a y := fun y hy ↦ by
    dsimp [a]; linarith [(abs_lt.mp (abs_coord_lt_one_of_mem_unitBall hy)).1]
  obtain ⟨ψ, eigval, e, M, hM_pos, _, _, _, _, _, hKψ, hPm⟩ :=
    exists_variableNeumann_spectral_basis_and_uniform_proj_bound le_rfl hΩ hΩ_ne hk ha one_pos
      hk_ge ha_pos
  exact ⟨hΩ, hk, ha, ψ, eigval, e, M, hM_pos, hKψ, hPm⟩

private lemma not_zero_weakFDeriv_neg_inv_ball1 :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ball 0 1, isOpen_ball⟩
    let a : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ 2 + y 0 / 2
    ¬ HasWeakFDerivOn volume Ω (fun y ↦ -(a y)⁻¹) 0 := by
  intro Ω a hweak_φinv
  let φinv : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ -(a y)⁻¹
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have ha_pos : ∀ y ∈ (Ω : Set _), 0 < a y := fun y hy ↦ by
    dsimp [a]
    linarith [(abs_lt.mp (abs_coord_lt_one_of_mem_unitBall hy)).1]
  have hcd_global : ContDiff ℝ 1 a :=
    contDiff_const.add (p0.contDiff.div_const (2 : ℝ))
  have ha_diff : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), DifferentiableAt ℝ a x :=
    fun x _ ↦ (hcd_global.differentiable one_ne_zero).differentiableAt
  have hφinv_diff : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), DifferentiableAt ℝ φinv x :=
    fun x hx ↦ ((ha_diff x hx).inv (ha_pos x hx).ne').neg
  have hcont_on : ContinuousOn (fderiv ℝ φinv) (Ω : Set _) := by
    have hcd : ContDiffOn ℝ 1 a (Ω : Set _) := hcd_global.contDiffOn
    have hcd_inv : ContDiffOn ℝ 1 φinv (Ω : Set _) :=
      (hcd.inv (fun x hx ↦ (ha_pos x hx).ne')).neg
    exact hcd_inv.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  have hfderiv_loc : LocallyIntegrableOn (fderiv ℝ φinv) (Ω : Set _) volume :=
    hcont_on.locallyIntegrableOn Ω.isOpen.measurableSet
  have hae_deriv : (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
      =ᵐ[volume.restrict (Ω : Set _)] fderiv ℝ φinv :=
    hweak_φinv.ae_eq_fderiv hfderiv_loc hφinv_diff
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ (Ω : Set _) := Metric.mem_ball_self one_pos
  have hzero_on : EqOn (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
      (fderiv ℝ φinv) (Ω : Set _) :=
    Measure.eqOn_open_of_ae_eq hae_deriv Ω.isOpen continuousOn_const hcont_on
  have hfderiv_zero : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))), fderiv ℝ φinv x = 0 :=
    fun x hx ↦ (hzero_on hx).symm
  have hdiff_on : DifferentiableOn ℝ φinv (Ω : Set _) :=
    fun x hx ↦ (hφinv_diff x hx).differentiableWithinAt
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hx₁_mem : x₁ ∈ (Ω : Set _) := by
    change x₁ ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1
    rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single]
    norm_num
  have heq : φinv x₁ = φinv 0 :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 1).is_const_of_fderivWithin_eq_zero
      hdiff_on
      (fun x hx ↦ by
        rw [fderivWithin_of_isOpen isOpen_ball hx]
        exact hfderiv_zero x hx)
      hx₁_mem h0_mem
  dsimp [φinv, a, x₁] at heq
  simp at heq

private lemma w1p_inner_eq_value_add_gradient {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (u v : W1p volume Ω 2) :
    ⟪u, v⟫_ℝ = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ + ⟪W1p.value u, W1p.value v⟫_ℝ := by
  have h := inner_w1p_eq_neumannForm_one Ω u v
  rw [neumannForm_apply, one_mul] at h
  exact h

private lemma w1p_inner_const_one {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))]
    (u : W1p volume Ω 2) :
    ⟪u, (W1p.const 1 : W1p volume Ω 2)⟫_ℝ =
      ⟪W1p.value u, W1p.value (W1p.const 1 : W1p volume Ω 2)⟫_ℝ := by
  rw [w1p_inner_eq_value_add_gradient, W1p.gradient_const, inner_zero_right, zero_add]

/-- Sharpness witness: the restriction of `variableNeumannSolutionOp` to `W^{1,2}(Ω)` (via
`W1p.valueL`) fails to be symmetric with respect to the standard `W^{1,2}(Ω)` inner product when
the coefficient `a` is non-constant (`Ω = B_1(0) ⊂ ℝ¹`, `k ≡ 1`, `a(y) = 2 + y/2`). -/
theorem exists_variableNeumannSolutionOp_not_symmetric_w1p_inner :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ball 0 1, isOpen_ball⟩
    let k : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let a : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ 2 + y 0 / 2
    ∃ (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin 1))))
      (hk : ContinuousOn k (closure (Ω : Set _)))
      (ha : ContinuousOn a (closure (Ω : Set _)))
      (hk_ge : ∀ y ∈ (Ω : Set _), (1 : ℝ) ≤ k y)
      (ha_pos : ∀ y ∈ (Ω : Set _), 0 < a y)
      (u v : W1p volume Ω 2),
      let K := variableNeumannSolutionOp le_rfl hΩ hk ha one_pos hk_ge ha_pos
      ⟪K (W1p.value u), v⟫_ℝ ≠ ⟪u, K (W1p.value v)⟫_ℝ := by
  intro Ω k a
  have hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    isSmoothBoundedDomain_ball (n := 1) 0 one_pos
  have hk : ContinuousOn k (closure (Ω : Set _)) := continuous_const.continuousOn
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have ha : ContinuousOn a (closure (Ω : Set _)) :=
    (continuous_const.add (p0.continuous.div_const (2 : ℝ))).continuousOn
  have hk_ge : ∀ y ∈ (Ω : Set _), (1 : ℝ) ≤ k y := fun _ _ ↦ le_rfl
  have ha_pos : ∀ y ∈ (Ω : Set _), 0 < a y := fun y hy ↦ by
    dsimp [a]
    linarith [(abs_lt.mp (abs_coord_lt_one_of_mem_unitBall hy)).1]
  refine ⟨hΩ, hk, ha, hk_ge, ha_pos, ?_⟩
  by_contra hsymm_ex
  have hsymm_w1p : ∀ u v : W1p volume Ω 2,
      ⟪variableNeumannSolutionOp le_rfl hΩ hk ha one_pos hk_ge ha_pos (W1p.value u), v⟫_ℝ =
        ⟪u, variableNeumannSolutionOp le_rfl hΩ hk ha one_pos hk_ge ha_pos (W1p.value v)⟫_ℝ :=
    fun u v ↦ by
      by_contra hne
      exact hsymm_ex ⟨u, v, hne⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨by simpa [Ω] using
      (isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).measure_lt_top⟩
  let K := variableNeumannSolutionOp le_rfl hΩ hk ha one_pos hk_ge ha_pos
  let oneW : W1p volume Ω 2 := W1p.const 1
  let u₁ : W1p volume Ω 2 := K (W1p.value oneW)
  have hsymm_L2 : ∀ h₁ h₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))),
      ⟪W1p.value (K h₁), h₂⟫_ℝ = ⟪h₁, W1p.value (K h₂)⟫_ℝ := fun h₁ h₂ ↦ by
    calc ⟪W1p.value (K h₁), h₂⟫_ℝ = ⟪h₂, W1p.value (K h₁)⟫_ℝ := real_inner_comm _ _
      _ = -(variableNeumannForm Ω hΩ.isCompact_closure k a hk ha (K h₂) (K h₁)) := by
          rw [variableNeumannForm_variableNeumannSolutionOp, neg_neg]
      _ = -(variableNeumannForm Ω hΩ.isCompact_closure k a hk ha (K h₁) (K h₂)) := by
          rw [variableNeumannForm_symm]
      _ = ⟪h₁, W1p.value (K h₂)⟫_ℝ := by
          rw [variableNeumannForm_variableNeumannSolutionOp, neg_neg]
  have hinner_u₁ : ⟪u₁, u₁⟫_ℝ = ⟪W1p.value u₁, W1p.value u₁⟫_ℝ := by
    calc ⟪u₁, u₁⟫_ℝ = ⟪K (W1p.value oneW), u₁⟫_ℝ := rfl
      _ = ⟪oneW, K (W1p.value u₁)⟫_ℝ := hsymm_w1p oneW u₁
      _ = ⟪K (W1p.value u₁), oneW⟫_ℝ := real_inner_comm _ _
      _ = ⟪W1p.value (K (W1p.value u₁)), W1p.value oneW⟫_ℝ := w1p_inner_const_one Ω _
      _ = ⟪W1p.value u₁, W1p.value u₁⟫_ℝ := hsymm_L2 (W1p.value u₁) (W1p.value oneW)
  have hgrad_zero : W1p.gradient u₁ = 0 := by
    have hdiag := (w1p_inner_eq_value_add_gradient Ω u₁ u₁).symm.trans hinner_u₁
    have hsq0 : ‖W1p.gradient u₁‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      exact add_eq_right.mp hdiag
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hB_u₁_eq : ∀ φ : W1p volume Ω 2,
      variableNeumannForm Ω hΩ.isCompact_closure k a hk ha u₁ φ =
        ∫ x in (Ω : Set _), a x * (W1p.value u₁ x * W1p.value φ x) := fun φ ↦ by
    rw [variableNeumannForm_apply]
    refine integral_congr_ae ?_
    filter_upwards [show (W1p.gradient u₁ : _ → _) =ᵐ[volume.restrict (Ω : Set _)] 0 by
      rw [hgrad_zero]; exact Lp.coeFn_zero _ _ _] with x hx
    rw [hx, Pi.zero_apply, inner_zero_left, mul_zero, zero_add]
  let φinv : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ -(a y)⁻¹
  have hu₁_ae_inv :
      (W1p.value u₁ : _ → _) =ᵐ[volume.restrict (Ω : Set _)] φinv := by
    have ha_val : ∀ φ : W1p volume Ω 2,
        ∫ x in (Ω : Set _), (a x * W1p.value u₁ x + 1) * W1p.value φ x = 0 := fun φ ↦ by
      have hBφ := variableNeumannForm_variableNeumannSolutionOp le_rfl hΩ hk ha one_pos
        hk_ge ha_pos (W1p.value oneW) φ
      have h0 := hB_u₁_eq φ
      have hint1 : Integrable (fun x ↦ a x * (W1p.value u₁ x * W1p.value φ x))
          (volume.restrict (Ω : Set _)) := by
        obtain ⟨Ma, _, hMa⟩ := exists_bound_on_closure hΩ.isCompact_closure ha
        have h2 := (Lp.memLp (W1p.value u₁)).integrable_mul (Lp.memLp (W1p.value φ))
        refine Integrable.mono' (h2.norm.const_mul Ma)
          (((ha.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet).mul
            h2.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul (hMa x hx) le_rfl (abs_nonneg _) (le_trans (abs_nonneg _) (hMa x hx))
      have hint2 : Integrable (fun x ↦ W1p.value φ x) (volume.restrict (Ω : Set _)) :=
        (Lp.memLp (W1p.value φ)).integrable one_le_two
      have hL2_one : ⟪W1p.value oneW, W1p.value φ⟫_ℝ =
          ∫ x in (Ω : Set _), W1p.value φ x := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [show (W1p.value oneW : _ → _) =ᵐ[volume.restrict (Ω : Set _)]
            (fun _ ↦ (1 : ℝ)) by
          rw [W1p.value_const]; exact Lp.coeFn_const _ _ _] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, mul_one]
      have hadd := integral_add hint1 hint2
      have hcongr : (fun x ↦ (a x * W1p.value u₁ x + 1) * W1p.value φ x) =
          (fun x ↦ a x * (W1p.value u₁ x * W1p.value φ x) + W1p.value φ x) := by
        ext x
        rw [add_mul, one_mul, mul_assoc]
      rw [hcongr, hadd, ← h0, hBφ, hL2_one, neg_add_cancel]
    have ha_sq : MemLp (fun x ↦ a x * W1p.value u₁ x + 1) 2 (volume.restrict (Ω : Set _)) := by
      obtain ⟨Ma, _, hMa⟩ := exists_bound_on_closure hΩ.isCompact_closure ha
      have hm : MemLp (fun x ↦ a x * W1p.value u₁ x) 2 (volume.restrict (Ω : Set _)) := by
        refine MemLp.mono' ((Lp.memLp (W1p.value u₁)).norm.const_mul Ma)
          (((ha.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet).mul
            (Lp.memLp (W1p.value u₁)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul (hMa x hx) le_rfl (abs_nonneg _) (le_trans (abs_nonneg _) (hMa x hx))
      exact hm.add (memLp_const 1)
    let g_Lp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ha_sq.toLp (fun x ↦ a x * W1p.value u₁ x + 1)
    have hg_orth : ∀ v : W1p volume Ω 2, ⟪g_Lp, W1p.value v⟫_ℝ = 0 := fun v ↦ by
      rw [L2.inner_def]
      have hcongr : (fun x ↦ inner ℝ (g_Lp x) (W1p.value v x)) =ᵐ[volume.restrict (Ω : Set _)]
          (fun x ↦ (a x * W1p.value u₁ x + 1) * W1p.value v x) := by
        filter_upwards [ha_sq.coeFn_toLp] with x hx
        rw [RCLike.inner_apply, conj_trivial, hx, mul_comm]
      rw [integral_congr_ae hcongr, ha_val v]
    have hzero_all : ∀ h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))),
        ⟪g_Lp, h⟫_ℝ = 0 := fun h ↦
      (denseRange_valueL_two Ω).induction_on h
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun v ↦ by
          simpa [W1p.valueL_apply] using hg_orth v
    have hg_zero : g_Lp = 0 := inner_self_eq_zero (𝕜 := ℝ).mp (hzero_all g_Lp)
    have ha_ae0 : (fun x ↦ a x * W1p.value u₁ x + 1) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
      refine ha_sq.coeFn_toLp.symm.trans ?_
      change (g_Lp : _ → _) =ᵐ[volume.restrict (Ω : Set _)] 0
      rw [hg_zero]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [ha_ae0, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    dsimp [φinv]
    have hax : a x ≠ 0 := (ha_pos x hxΩ).ne'
    have hmul : a x * W1p.value u₁ x = -1 := eq_neg_of_add_eq_zero_left hx
    rw [← one_mul (W1p.value u₁ x), ← inv_mul_cancel₀ hax, mul_assoc, hmul, mul_neg_one]
  have hweak_u₁ : HasWeakFDerivOn volume Ω (W1p.value u₁) 0 := by
    refine (W1p.hasWeakFDerivOn u₁).congr_ae_deriv ?_
    filter_upwards [show (W1p.gradient u₁ : _ → _) =ᵐ[volume.restrict (Ω : Set _)] 0 by
      rw [hgrad_zero]; exact Lp.coeFn_zero _ _ _] with x hx
    rw [hx, Pi.zero_apply, map_zero, Pi.zero_apply]
  exact not_zero_weakFDeriv_neg_inv_ball1 (hweak_u₁.congr_ae hu₁_ae_inv)

end Witnesses

end EllipticPDE
