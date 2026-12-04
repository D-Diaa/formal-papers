/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Hamiltonian.LaxOleinik.CoerciveEnergy

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Regularity, Euler–Lagrange Equations, and Continuity for Coercive Tonelli Minimizers

This module establishes the Tonelli–Weierstrass regularity theory for coercive `C²` Tonelli
Lagrangians (`Dynamics.IsCoerciveTonelliLagrangian`) on finite-dimensional real inner product
spaces `E` without spatial periodicity, under standard Lean axioms:

- Du Bois-Reymond bootstrap, `C²` regularity, classical Euler–Lagrange equations, exact energy
  conservation, and `C^k` regularity bootstrap (`k ≥ 2`) for every coercive action minimizer
  (`contDiffOn_two_of_isMinimizer`, `eulerLagrange_of_isMinimizer`, `contDiffOn_of_isMinimizer`).
- Full existence of `C^k` Euler–Lagrange action minimizers (`exists_contDiff_minimizer`).
- Continuity and lower semicontinuity of `coerciveMinimalAction` in the endpoints
  (`continuous_coerciveMinimalAction`, `lowerSemicontinuous_coerciveMinimalAction`).

## Main results

- `Dynamics.IsCoerciveTonelliLagrangian.contDiffOn_two_of_isMinimizer`: every coercive action
  minimizer on `[0, τ]` (`τ > 0`) is `C²` on `[0, τ]`.
- `Dynamics.IsCoerciveTonelliLagrangian.eulerLagrange_of_isMinimizer`: every coercive action
  minimizer satisfies the within-`[0, τ]` and interior Euler–Lagrange equations, obeys
  `γ''(t) = elAcceleration hL (γ t) (γ' t)`, and has constant energy on `[0, τ]`.
- `Dynamics.IsCoerciveTonelliLagrangian.contDiffOn_of_isMinimizer`: `C^k` regularity bootstrap
  (`k ≥ 2`) whenever `L` is `C^k`.
- `Dynamics.IsCoerciveTonelliLagrangian.exists_contDiff_minimizer`: existence of `C^k`
  Euler–Lagrange action minimizers between any two endpoints.
- `Dynamics.IsCoerciveTonelliLagrangian.continuous_coerciveMinimalAction`,
  `Dynamics.IsCoerciveTonelliLagrangian.lowerSemicontinuous_coerciveMinimalAction`: continuity and
  lower semicontinuity of `coerciveMinimalAction` on `E × E`.

## References

- A. Fathi, *Weak KAM Theorem in Lagrangian Dynamics*, Cambridge Studies in Advanced Mathematics,
  Cambridge University Press, 2008.
- G. Buttazzo, M. Giaquinta, and S. Hildebrandt, *One-dimensional Variational Problems: An
  Introduction*, Oxford Lecture Series in Mathematics and its Applications 15, Oxford University
  Press, 1998.

## Tags

Tonelli regularity, Euler-Lagrange equation, Du Bois-Reymond, minimal action
-/

public section

namespace Dynamics

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Scalar and normed-space helpers -/

section RegularityHelpers

private lemma eq_zero_of_tendsto_inv_mul_nonneg {f : ℝ → ℝ} {δ L₀ : ℝ} (hδ : 0 < δ)
    (hnonneg : ∀ ε, |ε| ≤ δ → 0 ≤ f ε)
    (htend : ∀ seq : ℕ → ℝ, (∀ n, |seq n| ≤ δ) → (∀ n, seq n ≠ 0) →
      Tendsto seq atTop (𝓝 0) → Tendsto (fun n ↦ (seq n)⁻¹ * f (seq n)) atTop (𝓝 L₀)) :
    L₀ = 0 := by
  let a : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 1)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by dsimp only [a]; positivity
  have ha_le : ∀ n, |a n| ≤ δ := fun n ↦ by
    rw [abs_of_pos (ha_pos n)]; exact div_le_self hδ.le (by linarith)
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    simpa only [a, mul_zero, div_eq_mul_inv, one_div, one_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  have hge : 0 ≤ L₀ := ge_of_tendsto (htend a ha_le (fun n ↦ (ha_pos n).ne') ha_lim)
    (Eventually.of_forall fun n ↦ mul_nonneg (inv_nonneg.mpr (ha_pos n).le) (hnonneg _ (ha_le n)))
  have hle : L₀ ≤ 0 := le_of_tendsto (htend (fun n ↦ -a n) (fun n ↦ by rw [abs_neg]; exact ha_le n)
      (fun n ↦ neg_ne_zero.mpr (ha_pos n).ne') (by simpa only [neg_zero] using ha_lim.neg))
    (Eventually.of_forall fun n ↦ mul_nonpos_of_nonpos_of_nonneg
      (inv_nonpos.mpr (neg_nonpos.mpr (ha_pos n).le)) (hnonneg _ (by rw [abs_neg]; exact ha_le n)))
  exact le_antisymm hle hge

private lemma forall_Icc_le_of_continuousOn_of_ae_Ioo_le {f : ℝ → ℝ} {τ C : ℝ} (hτ : 0 < τ)
    (hf : ContinuousOn f (Icc 0 τ)) (hae : ∀ᵐ s ∂volume.restrict (Ioo 0 τ), f s ≤ C) :
    ∀ s ∈ Icc 0 τ, f s ≤ C := by
  intro s hs; by_contra hlt; push Not at hlt
  obtain ⟨U, hU_open, hsU, hU_sub⟩ := mem_nhdsWithin.mp ((hf s hs).eventually (Ioi_mem_nhds hlt))
  have hV_open : IsOpen (U ∩ Ioo 0 τ) := hU_open.inter isOpen_Ioo
  have hV_ne : (U ∩ Ioo 0 τ).Nonempty :=
    mem_closure_iff.mp (by rw [closure_Ioo hτ.ne]; exact hs) U hU_open hsU
  have hfalse : ∀ᵐ _ ∂volume.restrict (U ∩ Ioo 0 τ), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hae,
      (ae_restrict_iff' hV_open.measurableSet).mpr (Eventually.of_forall fun _ hr ↦
        hU_sub ⟨hr.1, Ioo_subset_Icc_self hr.2⟩)] with _ h1 h2; linarith
  exact (hV_open.measure_pos volume hV_ne).ne' (by
    rw [← Measure.restrict_apply_univ]; simpa [ae_iff] using hfalse)

private lemma hasDerivWithinAt_of_eq_add_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f g : ℝ → E} {c : E} {τ : ℝ} (hτ : 0 < τ)
    (hg : ContinuousOn g (Icc 0 τ)) (heq : ∀ t ∈ Icc 0 τ, f t = c + ∫ s in (0 : ℝ)..t, g s) :
    ∀ t ∈ Icc 0 τ, HasDerivWithinAt f (g t) (Icc 0 τ) t := by
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min τ s)
  let g' : ℝ → E := g ∘ clamp
  have hclamp_id : ∀ s ∈ Icc 0 τ, clamp s = s := fun s hs ↦ by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  have hg'_cont : Continuous g' :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun s ↦ ⟨le_max_left _ _, max_le hτ.le (min_le_left _ _)⟩
  intro t ht
  have hhd : HasDerivWithinAt (fun r ↦ c + ∫ s in (0 : ℝ)..r, g' s) (g' t) (Icc 0 τ) t :=
    ((intervalIntegral.integral_hasDerivAt_right (hg'_cont.intervalIntegrable 0 t)
      (hg'_cont.stronglyMeasurableAtFilter _ _) hg'_cont.continuousAt).const_add c).hasDerivWithinAt
  have hcongr : ∀ r ∈ Icc 0 τ, c + ∫ s in (0 : ℝ)..r, g' s = f r := fun r hr ↦ by
    rw [heq r hr]; congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hr.1] at hs; simp [g', hclamp_id s ⟨hs.1, hs.2.trans hr.2⟩]
  rw [show g' t = g t by simp [g', hclamp_id t ht]] at hhd
  exact hhd.congr (fun r hr ↦ (hcongr r hr).symm) (hcongr t ht).symm

/-- Extending a map `γ₀` differentiable on `[0, τ]` linearly outside `[0, τ]` preserves the
value on `[0, τ]` and promotes within-`[0, τ]` derivatives to two-sided derivatives across
`[0, τ]`. -/
private lemma hasDerivAt_linearExtend_of_differentiableOn_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {γ₀ : ℝ → E} {τ : ℝ} (hτ : 0 < τ)
    (hdiff₀ : DifferentiableOn ℝ γ₀ (Icc 0 τ)) :
    let γ : ℝ → E := fun t ↦
      if t < 0 then γ₀ 0 + t • derivWithin γ₀ (Icc 0 τ) 0
      else if τ < t then γ₀ τ + (t - τ) • derivWithin γ₀ (Icc 0 τ) τ else γ₀ t
    (∀ t ∈ Icc 0 τ, γ t = γ₀ t) ∧
      ∀ t ∈ Icc 0 τ, HasDerivAt γ (derivWithin γ₀ (Icc 0 τ) t) t := by
  intro γ
  let v₀ : E := derivWithin γ₀ (Icc 0 τ) 0
  let vτ : E := derivWithin γ₀ (Icc 0 τ) τ
  have hγ_eq : ∀ t ∈ Icc 0 τ, γ t = γ₀ t := fun t ht ↦ by
    simp [γ, not_lt.mpr ht.1, not_lt.mpr ht.2]
  refine ⟨hγ_eq, fun t ht ↦ ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    have hleft : HasDerivWithinAt γ v₀ (Iic 0) 0 := by
      refine (by simpa only [one_smul] using
          (((hasDerivAt_id' (0 : ℝ)).smul_const v₀).const_add (γ₀ 0)).hasDerivWithinAt :
          HasDerivWithinAt (fun s : ℝ ↦ γ₀ 0 + s • v₀) v₀ (Iic 0) 0).congr (fun s hs ↦ by
        rcases lt_or_eq_of_le hs with hlt | rfl
        · simp [γ, v₀, hlt]
        · simp [γ, not_lt.mpr hτ.le]) (by simp [γ, not_lt.mpr hτ.le])
    have hmem : Icc 0 τ ∈ 𝓝[≥] (0 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Iio τ, isOpen_Iio, hτ, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
    have hright : HasDerivWithinAt γ v₀ (Ici 0) 0 :=
      (((hdiff₀ 0 (left_mem_Icc.mpr hτ.le)).hasDerivWithinAt).mono_of_mem_nhdsWithin
        hmem).congr_of_eventuallyEq (by filter_upwards [hmem] with s hs using hγ_eq s hs)
        (hγ_eq 0 (left_mem_Icc.mpr hτ.le))
    have hunion := hleft.union hright; rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · by_cases htτ : t = τ
    · subst t
      have hmem : Icc 0 τ ∈ 𝓝[≤] τ :=
        mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hτ, fun s hs ↦ ⟨hs.1.le, hs.2⟩⟩
      have hleft : HasDerivWithinAt γ vτ (Iic τ) τ :=
        (((hdiff₀ τ (right_mem_Icc.mpr hτ.le)).hasDerivWithinAt).mono_of_mem_nhdsWithin
          hmem).congr_of_eventuallyEq (by filter_upwards [hmem] with s hs using hγ_eq s hs)
          (hγ_eq τ (right_mem_Icc.mpr hτ.le))
      have hright : HasDerivWithinAt γ vτ (Ici τ) τ := by
        refine (by simpa only [one_smul] using
            ((((hasDerivAt_id' τ).sub_const τ).smul_const vτ).const_add (γ₀ τ)).hasDerivWithinAt :
            HasDerivWithinAt (fun s : ℝ ↦ γ₀ τ + (s - τ) • vτ) vτ (Ici τ) τ).congr (fun s hs ↦ by
          rcases lt_or_eq_of_le hs with hlt | rfl
          · simp [γ, vτ, hlt, not_lt.mpr (hτ.trans hlt).le]
          · simp [γ, not_lt.mpr hτ.le]) (by simp [γ, not_lt.mpr hτ.le])
      have hunion := hleft.union hright; rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · have hnhds : Icc 0 τ ∈ 𝓝 t :=
        Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (lt_of_le_of_ne ht.2 htτ)
      exact ((hdiff₀ t ht).hasDerivWithinAt.hasDerivAt hnhds).congr_of_eventuallyEq
        (by filter_upwards [hnhds] with s hs using hγ_eq s hs)

end RegularityHelpers

/-! ### Du Bois-Reymond bootstrap, `C²` regularity, and Euler–Lagrange equations -/

section CoerciveRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : E × E → ℝ}

omit [FiniteDimensional ℝ E] in
private lemma abs_lagrangianEnergy_le (hL : IsCoerciveTonelliLagrangian L) {Rx M B : ℝ}
    (hB_nn : 0 ≤ B)
    (hB : ∀ x v : E, ‖x‖ ≤ Rx → ‖v‖ ≤ M →
      |L (x, v)| ≤ B ∧ ‖fderiv ℝ L (x, v)‖ ≤ B ∧ ‖iteratedFDeriv ℝ 2 L (x, v)‖ ≤ B)
    {q v : E} (hq : ‖q‖ ≤ Rx) (hv : ‖v‖ ≤ M) :
    |lagrangianEnergy L (q, v)| ≤ B * M + B := by
  rw [lagrangianEnergy_apply]
  have hfd : ‖fderiv ℝ (fun u ↦ L (q, u)) v‖ ≤ B := by
    rw [TauCeti.fderiv_slice_right (hL.contDiff.differentiable (by norm_num) (q, v))]
    exact (opNorm_comp_le _ _).trans ((mul_le_mul (hB q v hq hv).2.1
      (ContinuousLinearMap.norm_inr_le_one (𝕜 := ℝ) (E := E) (F := E))
      (opNorm_nonneg _) hB_nn).trans_eq (mul_one B))
  have h1 : |fderiv ℝ (fun u ↦ L (q, u)) v v| ≤ B * M := by
    rw [← Real.norm_eq_abs]; exact (le_opNorm _ v).trans (mul_le_mul hfd hv (norm_nonneg _) hB_nn)
  exact (abs_sub _ _).trans (add_le_add h1 (hB q v hq hv).1)

private noncomputable def lagrangianGradX (L : E × E → ℝ) (qv : E × E) : E :=
  gradient (fun q ↦ L (q, qv.2)) qv.1

private noncomputable def lagrangianGradV (L : E × E → ℝ) (qv : E × E) : E :=
  gradient (fun v ↦ L (qv.1, v)) qv.2

private lemma continuous_lagrangianGradX (hL : IsCoerciveTonelliLagrangian L) :
    Continuous (lagrangianGradX L) := by
  have heq : lagrangianGradX L = fun qv ↦
      (toDual ℝ E).symm (((compL ℝ E (E × E) ℝ).flip (inl ℝ E E)) (fderiv ℝ L qv)) := funext
    fun ⟨x, v⟩ ↦ by
      change (toDual ℝ E).symm (fderiv ℝ (fun q ↦ L (q, v)) x) = _
      rw [TauCeti.fderiv_slice_left (hL.contDiff.differentiable (by norm_num) (x, v))]; rfl
  rw [heq]
  exact ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).continuous.comp
    (((compL ℝ E (E × E) ℝ).flip (inl ℝ E E)).continuous.comp
      (hL.contDiff.continuous_fderiv (by norm_num)))

private lemma norm_lagrangianGradX_le (hL : IsCoerciveTonelliLagrangian L) (qv : E × E) :
    ‖lagrangianGradX L qv‖ ≤ ‖fderiv ℝ L qv‖ := by
  change ‖(toDual ℝ E).symm (fderiv ℝ (fun q ↦ L (q, qv.2)) qv.1)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map,
    TauCeti.fderiv_slice_left (hL.contDiff.differentiable (by norm_num) qv)]
  exact (opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E E))

private lemma norm_lagrangianGradV_le (hL : IsCoerciveTonelliLagrangian L) (qv : E × E) :
    ‖lagrangianGradV L qv‖ ≤ ‖fderiv ℝ L qv‖ := by
  change ‖(toDual ℝ E).symm (fderiv ℝ (fun v ↦ L (qv.1, v)) qv.2)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map,
    TauCeti.fderiv_slice_right (hL.contDiff.differentiable (by norm_num) qv)]
  exact (opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ E E))

private lemma fenchelLagrangian_gradV_eq_energy (hL : IsCoerciveTonelliLagrangian L) (q v : E) :
    fenchelLagrangian L (q, lagrangianGradV L (q, v)) = lagrangianEnergy L (q, v) := by
  rw [fenchelLagrangian_apply, lagrangianGradV,
    fenchelDual_eq_of_gradient_eq (hL.isLocallyUniformlyConvex_fiber q) rfl,
    lagrangianEnergy_apply, real_inner_comm, inner_gradient_left]

private lemma fenchelLagrangian_linear_lower_bound (hL : IsCoerciveTonelliLagrangian L) (Rx : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q p : E, ‖q‖ ≤ Rx → ‖p‖ - C ≤ fenchelLagrangian L (q, p) := by
  obtain ⟨B, hB_nn, hB⟩ := hL.exists_c2_bounds_on_closedBall Rx 1
  refine ⟨B, hB_nn, fun q p hq ↦ ?_⟩
  by_cases hp : p = 0
  · subst hp; have h1 := hL.inner_le_add_fenchelLagrangian q 0 0
    rw [inner_zero_left] at h1; rw [norm_zero]
    linarith [(le_abs_self _).trans (hB q 0 hq (by simp)).1]
  · set v : E := (‖p‖⁻¹) • p
    have hv : ‖v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg p)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
    have h1 := hL.inner_le_add_fenchelLagrangian q v p
    rw [show ⟪v, p⟫_ℝ = ‖p‖ by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp), one_mul]] at h1
    linarith [(le_abs_self _).trans (hB q v hq hv).1]

private lemma first_variation_eq_zero (hL : IsCoerciveTonelliLagrangian L) {τ : ℝ} (hτ : 0 < τ)
    {x y : E} {γ : ℝ → E} (hγ : IsCoerciveActionCurve L τ x y γ)
    (hmin : (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = coerciveMinimalAction L τ x y)
    {Rx V : ℝ} (hRx : ∀ t ∈ Icc 0 τ, ‖γ t‖ ≤ Rx)
    (hv_ae_Ioc : ∀ᵐ s ∂volume.restrict (Ioc 0 τ), ‖deriv γ s‖ ≤ V)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_supp : tsupport ψ ⊆ Ioo 0 τ) (e : E) :
    (∫ s in Ioc 0 τ, (ψ s * ⟪lagrangianGradX L (γ s, deriv γ s), e⟫_ℝ +
      deriv ψ s * ⟪lagrangianGradV L (γ s, deriv γ s), e⟫_ℝ)) = 0 := by
  -- Step 1: Uniform bounds and nonnegativity of admissible spatial variations `γ + ε ψ e`.
  have hv_asm := (hγ.1.intervalIntegrable_deriv_of_finiteDimensional).1.aestronglyMeasurable
  have hγ_m : AEStronglyMeasurable γ (volume.restrict (Ioc 0 τ)) :=
    (hγ.1.continuousOn.mono
      (by rw [uIcc_of_le hτ.le]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
  have hψ_c : Continuous ψ := hψ.continuous
  have hψ'_c : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hψ_out : ∀ s, s ∉ Ioo 0 τ → ψ s = 0 := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hs (hψ_supp h)
  obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hψ_c.continuousOn (s := Icc 0 τ))
  obtain ⟨Mψ', hMψ'⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hψ'_c.continuousOn (s := Icc 0 τ))
  set M_tot : ℝ := max Mψ 0 + max Mψ' 0
  set Rx_var : ℝ := Rx + max Mψ 0 * ‖e‖; set Rv_var : ℝ := V + max Mψ' 0 * ‖e‖
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := hL.exists_c2_bounds_on_closedBall Rx_var Rv_var
  have hψ_ac : AbsolutelyContinuousOnInterval (fun t ↦ ψ t • e) 0 τ :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (hψ_c.continuousOn.smul continuousOn_const) countable_empty
      (fun t _ ↦ (hψ.differentiable (by norm_num) t).hasDerivAt.smul_const e)
      ((hψ'_c.smul continuous_const).intervalIntegrable 0 τ)
  have hq_bound : ∀ {r s : ℝ}, |r| ≤ 1 → s ∈ Icc 0 τ → ‖γ s + r • (ψ s • e)‖ ≤ Rx_var :=
    fun {r s} hr hs ↦ (norm_add_le _ _).trans <| by
      rw [norm_smul, norm_smul, Real.norm_eq_abs]
      exact (add_le_add (hRx s hs) (mul_le_mul hr (mul_le_mul_of_nonneg_right
        ((hMψ s hs).trans (le_max_left Mψ 0)) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one)).trans_eq (by simp [Rx_var])
  have hv_bound : ∀ {r s : ℝ}, |r| ≤ 1 → s ∈ Icc 0 τ → ‖deriv γ s‖ ≤ V →
      ‖deriv γ s + r • (deriv ψ s • e)‖ ≤ Rv_var := fun {r s} hr hs hvs ↦
    (norm_add_le _ _).trans <| by
      rw [norm_smul, norm_smul, Real.norm_eq_abs]
      exact (add_le_add hvs (mul_le_mul hr (mul_le_mul_of_nonneg_right
        ((hMψ' s hs).trans (le_max_left Mψ' 0)) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one)).trans_eq (by simp [Rv_var])
  have hLε_asm : ∀ ε : ℝ, AEStronglyMeasurable
      (fun s ↦ L (γ s + ε • (ψ s • e), deriv γ s + ε • (deriv ψ s • e)))
      (volume.restrict (Ioc 0 τ)) := fun ε ↦ by
    have h1 : Continuous fun s : ℝ ↦ ε • (ψ s • e) := by fun_prop
    have h2 : Continuous fun s : ℝ ↦ ε • (deriv ψ s • e) := by fun_prop
    exact hL.contDiff.continuous.comp_aestronglyMeasurable
      ((hγ_m.add h1.aestronglyMeasurable).prodMk (hv_asm.add h2.aestronglyMeasurable))
  have hvar_nonneg : ∀ ε : ℝ, |ε| ≤ 1 → 0 ≤ ∫ s in Ioc 0 τ,
      (L (γ s + ε • (ψ s • e), deriv γ s + ε • (deriv ψ s • e)) - L (γ s, deriv γ s)) := by
    intro ε hε; let γ_ε : ℝ → E := γ + fun t ↦ ε • (ψ t • e)
    have hderiv_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 τ),
        deriv γ_ε s = deriv γ s + ε • (deriv ψ s • e) := by
      have hae := hγ.1.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
      rw [uIcc_of_le hτ.le] at hae
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioc] with s hs hsIoc
      exact ((hs (Ioc_subset_Icc_self hsIoc)).hasDerivAt.add
        (((hψ.differentiable (by norm_num) s).hasDerivAt.smul_const e).const_smul ε)).deriv
    have hLε_int : IntegrableOn
        (fun s ↦ L (γ s + ε • (ψ s • e), deriv γ s + ε • (deriv ψ s • e))) (Ioc 0 τ) volume :=
      IntegrableOn.of_bound measure_Ioc_lt_top (hLε_asm ε) B₁ (by
        filter_upwards [hv_ae_Ioc, ae_restrict_mem measurableSet_Ioc] with s hvs hs
        rw [Real.norm_eq_abs]
        exact (hB₁ _ _ (hq_bound hε (Ioc_subset_Icc_self hs))
          (hv_bound hε (Ioc_subset_Icc_self hs) hvs)).1)
    have hLγ_ae : (fun s ↦ L (γ_ε s, deriv γ_ε s)) =ᵐ[volume.restrict (Ioc 0 τ)]
        fun s ↦ L (γ s + ε • (ψ s • e), deriv γ s + ε • (deriv ψ s • e)) := by
      filter_upwards [hderiv_ae] with s hs; simp [γ_ε, hs]
    have hact := hmin.symm ▸ hL.coerciveMinimalAction_le_integral_of_isCoerciveActionCurve hτ
      ⟨hγ.1.add (hψ_ac.const_smul ε), by simp [hψ_out 0 (by simp), hγ.2.1],
        by simp [hψ_out τ (by simp), hγ.2.2.1],
        ⟨hLε_int.congr hLγ_ae.symm, by simp [Ioc_eq_empty_of_le hτ.le]⟩⟩
    rw [intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_of_le hτ.le] at hact
    rw [integral_sub hLε_int hγ.2.2.2.1, ← integral_congr_ae hLγ_ae]; exact sub_nonneg.mpr hact
  -- Step 2: Differentiate under the integral sign via MVT bound and dominated convergence.
  refine eq_zero_of_tendsto_inv_mul_nonneg (δ := 1) zero_lt_one hvar_nonneg
    fun seq hseq_le hseq_ne hseq_lim ↦ ?_
  simp_rw [← integral_const_mul]; set K := B₁ * (M_tot * ‖e‖)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ K) (fun n ↦
    aestronglyMeasurable_const.mul ((hLε_asm (seq n)).sub
      (hL.contDiff.continuous.comp_aestronglyMeasurable (hγ_m.prodMk hv_asm))))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun n ↦ ?_) ?_
  · filter_upwards [hv_ae_Ioc, ae_restrict_mem measurableSet_Ioc] with s hvs hs
    have hsIcc := Ioc_subset_Icc_self hs
    let h : ℝ → ℝ := fun r ↦ L (γ s + r • (ψ s • e), deriv γ s + r • (deriv ψ s • e))
    have hhd : ∀ r : ℝ, HasDerivAt h (fderiv ℝ L
        (γ s + r • (ψ s • e), deriv γ s + r • (deriv ψ s • e)) (ψ s • e, deriv ψ s • e)) r :=
      fun r ↦ (hL.contDiff.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt r (by
        simpa only [one_smul] using
          ((((hasDerivAt_id' r).smul_const (ψ s • e)).const_add (γ s)).prodMk
            (((hasDerivAt_id' r).smul_const (deriv ψ s • e)).const_add (deriv γ s))))
    have hmvt : ‖h (seq n) - h 0‖ ≤ K * ‖seq n - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (-1 : ℝ) 1)
        (fun r _ ↦ (hhd r).hasDerivWithinAt) (fun r hr ↦ by
          refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
            (hB₁ _ _ (hq_bound (abs_le.mpr hr) hsIcc)
              (hv_bound (abs_le.mpr hr) hsIcc hvs)).2.1 ?_ (norm_nonneg _) hB₁_nn)
          rw [Prod.norm_def, norm_smul, norm_smul]
          exact max_le
            (mul_le_mul_of_nonneg_right (((hMψ s hsIcc).trans (le_max_left _ _)).trans
              (le_add_of_nonneg_right (le_max_right _ _))) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (((hMψ' s hsIcc).trans (le_max_left _ _)).trans
              (le_add_of_nonneg_left (le_max_right _ _))) (norm_nonneg _)))
        (convex_Icc _ _) ⟨by norm_num, by norm_num⟩ (abs_le.mp (hseq_le n))
    rw [show (seq n)⁻¹ * (h (seq n) - L (γ s, deriv γ s)) = (seq n)⁻¹ * (h (seq n) - h 0) by
        simp [h], norm_mul, norm_inv, Real.norm_eq_abs, ← div_eq_inv_mul,
      div_le_iff₀ (abs_pos.mpr (hseq_ne n))]
    simpa only [sub_zero, Real.norm_eq_abs] using hmvt
  · filter_upwards with s
    let h : ℝ → ℝ := fun r ↦ L (γ s + r • (ψ s • e), deriv γ s + r • (deriv ψ s • e))
    have hd0 : HasDerivAt h (ψ s * ⟪lagrangianGradX L (γ s, deriv γ s), e⟫_ℝ +
        deriv ψ s * ⟪lagrangianGradV L (γ s, deriv γ s), e⟫_ℝ) 0 := by
      have h0 := (hL.contDiff.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 (by
        simpa only [one_smul] using
          ((((hasDerivAt_id' (0 : ℝ)).smul_const (ψ s • e)).const_add (γ s)).prodMk
            (((hasDerivAt_id' (0 : ℝ)).smul_const (deriv ψ s • e)).const_add (deriv γ s))))
      simp only [zero_smul, add_zero] at h0; refine h0.congr_deriv ?_
      rw [TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right
        (hL.contDiff.differentiable (by norm_num) _)]
      simp only [lagrangianGradX, lagrangianGradV, inner_gradient_left, map_smul, smul_eq_mul]
    exact ((hasDerivAt_iff_tendsto_slope.mp hd0).comp (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim,
      Eventually.of_forall fun n ↦ mem_compl_singleton_iff.mpr (hseq_ne n)⟩)).congr fun n ↦ by
        simp [h, Function.comp_apply, slope_def_field, div_eq_inv_mul]

private lemma exists_const_gradV_eq_add_integral (hL : IsCoerciveTonelliLagrangian L) {τ : ℝ}
    (hτ : 0 < τ) {x y : E} {γ : ℝ → E} (hγ : IsCoerciveActionCurve L τ x y γ)
    (hmin : (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = coerciveMinimalAction L τ x y)
    {Rx V : ℝ} (hRx : ∀ t ∈ Icc 0 τ, ‖γ t‖ ≤ Rx)
    (hv_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 τ), ‖deriv γ s‖ ≤ V) :
    IntervalIntegrable (fun s ↦ lagrangianGradX L (γ s, deriv γ s)) volume 0 τ ∧
      ∃ p₀ : E, ∀ᵐ t ∂volume.restrict (Ioo 0 τ),
        lagrangianGradV L (γ t, deriv γ t) = p₀ + ∫ s in (0 : ℝ)..t,
          lagrangianGradX L (γ s, deriv γ s) := by
  -- Step 1: Integrability of `∇_x L(γ, γ')`, `∇_v L(γ, γ')`, and the primitive `F`.
  have hv_asm := (hγ.1.intervalIntegrable_deriv_of_finiteDimensional).1.aestronglyMeasurable
  have hγ_m : AEStronglyMeasurable γ (volume.restrict (Ioc 0 τ)) :=
    (hγ.1.continuousOn.mono
      (by rw [uIcc_of_le hτ.le]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
  have hv_ae_Ioc : ∀ᵐ s ∂volume.restrict (Ioc 0 τ), ‖deriv γ s‖ ≤ V := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  obtain ⟨B₀, _, hB₀⟩ := hL.exists_c2_bounds_on_closedBall Rx V
  have hGx_int : IntegrableOn (fun s ↦ lagrangianGradX L (γ s, deriv γ s)) (Ioc 0 τ) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top
      ((continuous_lagrangianGradX hL).comp_aestronglyMeasurable (hγ_m.prodMk hv_asm)) B₀ (by
        filter_upwards [hv_ae_Ioc, ae_restrict_mem measurableSet_Ioc] with s hs hsIoc
        exact (norm_lagrangianGradX_le hL _).trans
          (hB₀ _ _ (hRx s (Ioc_subset_Icc_self hsIoc)) hs).2.1)
  have hGv_int : IntegrableOn (fun s ↦ lagrangianGradV L (γ s, deriv γ s)) (Ioc 0 τ) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top
      ((continuous_snd.comp
        (contDiff_fiberGradientMap hL.contDiff).continuous).comp_aestronglyMeasurable
        (hγ_m.prodMk hv_asm)) B₀ (by
        filter_upwards [hv_ae_Ioc, ae_restrict_mem measurableSet_Ioc] with s hs hsIoc
        exact (norm_lagrangianGradV_le hL _).trans
          (hB₀ _ _ (hRx s (Ioc_subset_Icc_self hsIoc)) hs).2.1)
  have hGx_ii : IntervalIntegrable (fun s ↦ lagrangianGradX L (γ s, deriv γ s)) volume 0 τ :=
    ⟨hGx_int, by simp [Ioc_eq_empty_of_le hτ.le]⟩
  set F : ℝ → E := fun t ↦ ∫ s in (0 : ℝ)..t, lagrangianGradX L (γ s, deriv γ s)
  have hF_ac : AbsolutelyContinuousOnInterval F 0 τ :=
    hGx_ii.absolutelyContinuousOnInterval_intervalIntegral'
      (by rw [uIcc_of_le hτ.le]; exact ⟨le_rfl, hτ.le⟩)
  have hF_cont : ContinuousOn F (Icc 0 τ) := by
    simpa only [uIcc_of_le hτ.le] using hF_ac.continuousOn
  have hF_int : IntegrableOn F (Ioc 0 τ) volume :=
    hF_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF_loc : LocallyIntegrableOn (fun s ↦ lagrangianGradV L (γ s, deriv γ s) - F s) (Ioo 0 τ) :=
    ((hGv_int.sub hF_int).mono_set Ioo_subset_Ioc_self).locallyIntegrableOn
  -- Step 2: Integrate by parts against test functions `ψ` and apply Du Bois-Reymond.
  obtain ⟨p₀, hp₀⟩ :=
    hF_loc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero fun ψ hψ hψ_supp ↦ by
    have hψ_out : ∀ s, s ∉ Ioo 0 τ → ψ s = 0 := fun s hs ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hs (hψ_supp h)
    have hψ'_out : ∀ s, s ∉ Ioo 0 τ → deriv ψ s = 0 := fun s hs ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hs (hψ_supp (tsupport_deriv_subset h))
    have hψ_c : Continuous ψ := hψ.continuous
    have hψ'_c : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
    have hpair_int : Integrable
        (fun t ↦ deriv ψ t • (lagrangianGradV L (γ t, deriv γ t) - F t)) volume := by
      have h1 := (((hGv_int.sub hF_int).congr_set_ae Ioc_ae_eq_Icc.symm).continuousOn_smul
        hψ'_c.continuousOn isCompact_Icc).mono_set Ioc_subset_Icc_self
      refine ((integrable_indicator_iff measurableSet_Ioc).mpr h1).congr
        (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Ioc 0 τ
      · simp [ht]
      · simp [ht, hψ'_out t fun h ↦ ht (Ioo_subset_Ioc_self h)]
    refine ext_inner_right ℝ fun e ↦ ?_; rw [inner_zero_left]
    have hweak_zero := first_variation_eq_zero hL hτ hγ hmin hRx hv_ae_Ioc hψ hψ_supp e
    have hFe_ac : AbsolutelyContinuousOnInterval (fun t ↦ ⟪F t, e⟫_ℝ) 0 τ :=
      ((InnerProductSpace.toDual ℝ E e).lipschitzWith.comp_absolutelyContinuousOnInterval
        hF_ac).congr (fun t _ ↦ by simp [real_inner_comm])
    have hGxe_int : IntegrableOn (fun s ↦ ⟪lagrangianGradX L (γ s, deriv γ s), e⟫_ℝ)
        (Ioc 0 τ) volume := ((InnerProductSpace.toDual ℝ E e).integrable_comp hGx_int).congr
        (Eventually.of_forall fun s ↦ by simp [real_inner_comm])
    have hFe_deriv : ∀ᵐ t, t ∈ uIoc 0 τ →
        HasDerivAt (fun s ↦ ⟪F s, e⟫_ℝ) ⟪lagrangianGradX L (γ t, deriv γ t), e⟫_ℝ t := by
      have hloc : LocallyIntegrable (Set.indicator (Ioc 0 τ)
          fun s ↦ ⟪lagrangianGradX L (γ s, deriv γ s), e⟫_ℝ) volume :=
        ((integrable_indicator_iff measurableSet_Ioc).mpr hGxe_int).locallyIntegrable
      filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc,
        show ∀ᵐ t ∂volume, t ≠ τ by simp [ae_iff]] with t ht hne hmem
      rw [uIoc_of_le hτ.le] at hmem; have ht_Ioo : t ∈ Ioo 0 τ := ⟨hmem.1, hmem.2.lt_of_ne hne⟩
      have hhd := ht 0; rw [Set.indicator_of_mem hmem] at hhd
      refine hhd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
      have hcomm := (InnerProductSpace.toDual ℝ E e).intervalIntegral_comp_comm
        (hGx_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le hτ.le]; exact Ioo_subset_Icc_self hs)))
      rw [intervalIntegral.integral_of_le hs.1.le, setIntegral_congr_fun measurableSet_Ioc
          (fun r hr ↦ Set.indicator_of_mem (Ioc_subset_Ioc_right hs.2.le hr) _),
        ← intervalIntegral.integral_of_le hs.1.le]
      simpa only [Function.comp_apply, InnerProductSpace.toDual_apply_apply,
        real_inner_comm e] using hcomm.symm
    have hψ_real_ac : AbsolutelyContinuousOnInterval ψ 0 τ :=
      hψ_c.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
        countable_empty (fun t _ ↦ (hψ.differentiable (by norm_num) t).hasDerivAt)
        (hψ'_c.intervalIntegrable 0 τ)
    have hibp := hψ_real_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hFe_ac
      (Eventually.of_forall fun t _ ↦ (hψ.differentiable (by norm_num) t).hasDerivAt) hFe_deriv
    rw [hψ_out τ (by simp), hψ_out 0 (by simp), zero_mul, zero_mul, sub_zero, zero_sub,
      intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_of_le hτ.le] at hibp
    have hterm1 : IntegrableOn (fun s ↦ ψ s * ⟪lagrangianGradX L (γ s, deriv γ s), e⟫_ℝ)
        (Ioc 0 τ) volume := ((hGxe_int.congr_set_ae Ioc_ae_eq_Icc.symm).continuousOn_mul
        hψ_c.continuousOn isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hGve_int : IntegrableOn (fun s ↦ ⟪lagrangianGradV L (γ s, deriv γ s), e⟫_ℝ)
        (Ioc 0 τ) volume := ((InnerProductSpace.toDual ℝ E e).integrable_comp hGv_int).congr
        (Eventually.of_forall fun s ↦ by simp [real_inner_comm])
    have hterm2 : IntegrableOn (fun s ↦ deriv ψ s * ⟪lagrangianGradV L (γ s, deriv γ s), e⟫_ℝ)
        (Ioc 0 τ) volume := ((hGve_int.congr_set_ae Ioc_ae_eq_Icc.symm).continuousOn_mul
        hψ'_c.continuousOn isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hFe_int : IntegrableOn (fun s ↦ deriv ψ s * ⟪F s, e⟫_ℝ) (Ioc 0 τ) volume :=
      (hψ'_c.continuousOn.mul (hF_cont.inner continuousOn_const)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hIoc_zero : (∫ s in Ioc 0 τ,
        deriv ψ s * ⟪lagrangianGradV L (γ s, deriv γ s) - F s, e⟫_ℝ) = 0 := by
      rw [integral_add hterm1 hterm2] at hweak_zero
      rw [show (fun s ↦ deriv ψ s * ⟪lagrangianGradV L (γ s, deriv γ s) - F s, e⟫_ℝ) =
          fun s ↦ deriv ψ s * ⟪lagrangianGradV L (γ s, deriv γ s), e⟫_ℝ - deriv ψ s * ⟪F s, e⟫_ℝ
        from funext fun s ↦ by rw [inner_sub_left, mul_sub], integral_sub hterm2 hFe_int]
      linarith
    have hcomm := (InnerProductSpace.toDual ℝ E e).integral_comp_comm hpair_int
    rw [real_inner_comm]
    change (InnerProductSpace.toDual ℝ E e)
      (∫ t, deriv ψ t • (lagrangianGradV L (γ t, deriv γ t) - F t)) = 0
    rw [← hcomm, show (fun t ↦ (InnerProductSpace.toDual ℝ E e)
        (deriv ψ t • (lagrangianGradV L (γ t, deriv γ t) - F t))) =
        fun t ↦ deriv ψ t * ⟪lagrangianGradV L (γ t, deriv γ t) - F t, e⟫_ℝ from
      funext fun t ↦ by simp [real_inner_comm],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        simp [hψ'_out t fun h ↦ ht (Ioo_subset_Ioc_self h)], hIoc_zero]
  refine ⟨hGx_ii, p₀, ?_⟩; filter_upwards [hp₀] with t ht; exact eq_add_of_sub_eq ht

private lemma hasDerivWithinAt_eulerLagrange_eq_elAcceleration
    (hL : IsCoerciveTonelliLagrangian L) {τ : ℝ} (hτ : 0 < τ) {q v : ℝ → E} {t : ℝ} {a : E}
    (ht : t ∈ Icc 0 τ) (hq : HasDerivWithinAt q (v t) (Icc 0 τ) t)
    (hv : HasDerivWithinAt v a (Icc 0 τ) t)
    (hEL : HasDerivWithinAt (fun s ↦ gradient (fun u ↦ L (q s, u)) (v s))
      (gradient (fun q' ↦ L (q', v t)) (q t)) (Icc 0 τ) t) :
    a = elAcceleration hL (q t) (v t) := by
  let G : E × E → E := fun z ↦ gradient (fun u ↦ L (z.1, u)) z.2
  have hG_diff : DifferentiableAt ℝ G (q t, v t) :=
    (contDiff_snd.comp (contDiff_fiberGradientMap hL.contDiff)).differentiable one_ne_zero
      (q t, v t)
  have hchain : HasDerivWithinAt (fun s ↦ G (q s, v s))
      (fderiv ℝ (fun y ↦ G (y, v t)) (q t) (v t) +
        fderiv ℝ (fun u ↦ G (q t, u)) (v t) a) (Icc 0 τ) t := by
    refine (hG_diff.hasFDerivAt.comp_hasDerivWithinAt t (hq.prodMk hv)).congr_deriv ?_
    exact TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hG_diff (v t, a)
  have heq := (hchain.derivWithin (uniqueDiffOn_Icc hτ t ht)).symm.trans
    (hEL.derivWithin (uniqueDiffOn_Icc hτ t ht))
  rw [elAcceleration_apply]
  refine (fderivGradientEquiv (hL.isLocallyUniformlyConvex_fiber (q t)) (v t)).injective ?_
  rw [ContinuousLinearEquiv.apply_symm_apply, fderivGradientEquiv_apply]
  exact eq_sub_of_add_eq' heq

/-- Uniform a priori position, energy, momentum, and velocity bounds for every AC minimizer on
`[0, τ]` with `‖x‖ ≤ R₀` and `‖y - x‖ ≤ τ * R`, obtained via Erdmann energy conservation. -/
private lemma apriori_bounds_of_isMinimizer (hL : IsCoerciveTonelliLagrangian L) {τ R₀ R : ℝ}
    (hτ : 0 < τ) (hR₀ : 0 ≤ R₀) (hR : 0 < R) :
    ∃ R_pos ≥ 0, ∃ P_max ≥ 0, ∃ B_H ≥ 0,
      (∀ q p : E, ‖q‖ ≤ R_pos → ‖p‖ ≤ P_max → ‖legendreMomentum L (q, p)‖ ≤ B_H) ∧
      ∀ {x y : E}, ‖x‖ ≤ R₀ → ‖y - x‖ ≤ τ * R →
        ∀ {γ : ℝ → E}, IsCoerciveActionCurve L τ x y γ →
          (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = coerciveMinimalAction L τ x y →
          (∀ t ∈ Icc 0 τ, ‖γ t‖ ≤ R_pos) ∧
          ∃ c : ℝ,
            (∀ᵐ s ∂volume.restrict (Ioo 0 τ), lagrangianEnergy L (γ s, deriv γ s) = c) ∧
            (∀ᵐ s ∂volume.restrict (Ioo 0 τ), ‖lagrangianGradV L (γ s, deriv γ s)‖ ≤ P_max) ∧
            (∀ᵐ s ∂volume.restrict (Ioo 0 τ), ‖deriv γ s‖ ≤ B_H) := by
  obtain ⟨B_R, _, hB_R⟩ := hL.exists_c2_bounds_on_closedBall (R₀ + τ * R) R
  obtain ⟨C_lin, hC_lin⟩ := hL.exists_linear_lower_bound 1
  set R_pos : ℝ := R₀ + τ * max (B_R + C_lin) 0
  set V₁ : ℝ := max (B_R + C_lin + 1) 1
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := hL.exists_c2_bounds_on_closedBall R_pos V₁
  set E_max : ℝ := B₁ * V₁ + B₁
  obtain ⟨C_H, _, hC_H⟩ := fenchelLagrangian_linear_lower_bound hL R_pos
  set P_max : ℝ := max (E_max + C_H) 0
  have h11 : ((1 : ℕ∞) : ℕ∞ω) + 1 = 2 := by norm_num
  have hlm_cd : ContDiff ℝ 1 (legendreMomentum L) :=
    hL.contDiff_legendreMomentum (k := 1) (by simpa only [h11] using hL.contDiff)
  obtain ⟨B_H0, hB_H0⟩ := ((isCompact_closedBall (0 : E) R_pos).prod
    (isCompact_closedBall (0 : E) P_max)).exists_bound_of_continuousOn
      hlm_cd.continuous.continuousOn
  set B_H : ℝ := max B_H0 0
  have hB_H : ∀ q p : E, ‖q‖ ≤ R_pos → ‖p‖ ≤ P_max → ‖legendreMomentum L (q, p)‖ ≤ B_H :=
    fun q p hq hp ↦ (hB_H0 (q, p) ⟨by simpa [Metric.mem_closedBall],
      by simpa [Metric.mem_closedBall]⟩).trans (le_max_left _ _)
  refine ⟨R_pos, by positivity, P_max, le_max_right _ _, B_H, le_max_right _ _, hB_H, ?_⟩
  intro x y hx hxy γ hγ hmin
  have hact_ub : (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) ≤ τ * B_R := by
    have hseg := hmin.symm ▸ hL.coerciveMinimalAction_le_integral_of_isCoerciveActionCurve hτ
      (hL.isCoerciveActionCurve_segment hτ x y)
    have hvel_le : ‖τ⁻¹ • (y - x)‖ ≤ R := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
      exact (mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr hτ.le)).trans_eq (by field_simp [hτ.ne'])
    have hderiv_seg : ∀ t : ℝ, deriv (fun s : ℝ ↦ x + (s / τ) • (y - x)) t = τ⁻¹ • (y - x) :=
      fun t ↦ by simpa only [one_div] using
        ((((hasDerivAt_id' t).div_const τ).smul_const (y - x)).const_add x).deriv
    refine hseg.trans ((show (∫ _ in (0 : ℝ)..τ, B_R) = τ * B_R by simp) ▸
      intervalIntegral.integral_mono_on hτ.le (hL.isCoerciveActionCurve_segment hτ x y).2.2.2
        intervalIntegrable_const fun t ht ↦ ?_)
    have hpos_le : ‖x + (t / τ) • (y - x)‖ ≤ R₀ + τ * R := by
      refine (norm_add_le _ _).trans (add_le_add hx ?_)
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht.1 hτ.le)]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hτ).mpr ht.2)).trans hxy
    rw [hderiv_seg t]; exact (le_abs_self _).trans (hB_R _ _ hpos_le hvel_le).1
  have hnorm_deriv_ii := (hγ.1.intervalIntegrable_deriv_of_finiteDimensional).norm
  have havg_vel : (∫ t in (0 : ℝ)..τ, ‖deriv γ t‖) ≤ τ * (B_R + C_lin) := by
    have hlb := intervalIntegral.integral_mono_on hτ.le
      (hnorm_deriv_ii.sub intervalIntegrable_const) hγ.2.2.2
      fun t _ ↦ by simpa only [one_mul] using hC_lin (γ t) (deriv γ t)
    rw [intervalIntegral.integral_sub hnorm_deriv_ii intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlb; linarith
  have hγ_pos : ∀ t ∈ Icc 0 τ, ‖γ t‖ ≤ R_pos := fun t ht ↦ by
    have h1 : ‖γ t - x‖ ≤ ∫ s in (0 : ℝ)..t, ‖deriv γ s‖ := by
      rw [← hγ.2.1, ← (hγ.1.mono (by
        rw [uIcc_of_le ht.1, uIcc_of_le hτ.le]; exact Icc_subset_Icc_right ht.2)
        ).integral_deriv_eq_sub_of_finiteDimensional]
      exact intervalIntegral.norm_integral_le_integral_norm ht.1
    have h2 : (∫ s in (0 : ℝ)..t, ‖deriv γ s‖) ≤ ∫ s in (0 : ℝ)..τ, ‖deriv γ s‖ := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le hτ.le]
      exact setIntegral_mono_set hnorm_deriv_ii.1 (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Ioc_subset_Ioc_right ht.2).eventuallySubset
    have h3 : ‖γ t‖ ≤ ‖x‖ + ‖γ t - x‖ := by
      simpa only [add_sub_cancel] using norm_add_le x (γ t - x)
    linarith [mul_le_mul_of_nonneg_left (le_max_left (B_R + C_lin) 0) hτ.le]
  obtain ⟨c, hc_ae_inner⟩ := hL.exists_ae_lagrangianEnergy_eq_const hτ hγ hmin
  have hc_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 τ), lagrangianEnergy L (γ s, deriv γ s) = c := by
    filter_upwards [hc_ae_inner] with s hs; rwa [lagrangianEnergy_apply, ← inner_gradient_left]
  have hex_s0 : ∃ s₀ ∈ Ioo 0 τ, ‖deriv γ s₀‖ ≤ V₁ ∧ lagrangianEnergy L (γ s₀, deriv γ s₀) = c := by
    by_contra hall; push Not at hall
    have hgt_ae : ∀ᵐ s ∂volume.restrict (Ioc 0 τ), V₁ ≤ ‖deriv γ s‖ := by
      have hc_Ioc : ∀ᵐ s ∂volume.restrict (Ioc 0 τ), lagrangianEnergy L (γ s, deriv γ s) = c := by
        rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [hc_Ioc, ae_restrict_of_ae (show ∀ᵐ s ∂volume, s ≠ τ by simp [ae_iff]),
        ae_restrict_mem measurableSet_Ioc] with s hcs hne hsIoc
      by_contra hle; push Not at hle; exact hall s ⟨hsIoc.1, hsIoc.2.lt_of_ne hne⟩ hle.le hcs
    have hV1_le : τ * V₁ ≤ ∫ t in (0 : ℝ)..τ, ‖deriv γ t‖ := by
      rw [← show (∫ _ in (0 : ℝ)..τ, V₁) = τ * V₁ by simp,
        intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_of_le hτ.le]
      exact integral_mono_ae (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hnorm_deriv_ii.1 hgt_ae
    nlinarith [le_max_left (B_R + C_lin + 1) 1]
  obtain ⟨s₀, hs₀_mem, hs₀_v, hs₀_E⟩ := hex_s0
  have hc_le : c ≤ E_max := hs₀_E ▸ (le_abs_self _).trans
    (abs_lagrangianEnergy_le hL hB₁_nn hB₁ (hγ_pos s₀ (Ioo_subset_Icc_self hs₀_mem)) hs₀_v)
  have hp_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 τ), ‖lagrangianGradV L (γ s, deriv γ s)‖ ≤ P_max := by
    filter_upwards [hc_ae, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
    have hlin := hC_H (γ s) (lagrangianGradV L (γ s, deriv γ s))
      (hγ_pos s (Ioo_subset_Icc_self hsIoo))
    rw [fenchelLagrangian_gradV_eq_energy hL, hs] at hlin
    exact (show ‖lagrangianGradV L (γ s, deriv γ s)‖ ≤ E_max + C_H by linarith).trans
      (le_max_left _ _)
  have hv_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 τ), ‖deriv γ s‖ ≤ B_H := by
    filter_upwards [hp_ae, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
    have hinv : legendreMomentum L (γ s, lagrangianGradV L (γ s, deriv γ s)) = deriv γ s := by
      rw [legendreMomentum_apply, lagrangianGradV]
      exact legendreInv_gradient (hL.isLocallyUniformlyConvex_fiber (γ s)) (deriv γ s)
    rw [← hinv]; exact hB_H _ _ (hγ_pos s (Ioo_subset_Icc_self hsIoo)) hs
  exact ⟨hγ_pos, c, hc_ae, hp_ae, hv_ae⟩

/-- Core Tonelli–Weierstrass `C²` regularity, Euler–Lagrange equation, exact energy conservation,
and uniform a priori `C¹` bounds for every AC minimizer on `[0, τ]` with `‖x‖ ≤ R₀` and
`‖y - x‖ ≤ τ * R`. -/
private lemma apriori_c2_and_eulerLagrange (hL : IsCoerciveTonelliLagrangian L) {τ R₀ R : ℝ}
    (hτ : 0 < τ) (hR₀ : 0 ≤ R₀) (hR : 0 < R) :
    ∃ R_pos ≥ 0, ∃ C ≥ 0, ∀ {x y : E}, ‖x‖ ≤ R₀ → ‖y - x‖ ≤ τ * R →
      ∀ {γ : ℝ → E}, IsCoerciveActionCurve L τ x y γ →
        (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = coerciveMinimalAction L τ x y →
        (∀ t ∈ Icc 0 τ, ‖γ t‖ ≤ R_pos) ∧
        ContDiffOn ℝ 2 γ (Icc 0 τ) ∧
        (∀ t ∈ Icc 0 τ,
          HasDerivWithinAt (fun s ↦ lagrangianGradV L (γ s, derivWithin γ (Icc 0 τ) s))
            (lagrangianGradX L (γ t, derivWithin γ (Icc 0 τ) t)) (Icc 0 τ) t) ∧
        (∀ t ∈ Icc 0 τ,
          derivWithin (derivWithin γ (Icc 0 τ)) (Icc 0 τ) t =
            elAcceleration hL (γ t) (derivWithin γ (Icc 0 τ) t)) ∧
        (∃ E_val : ℝ, ∀ t ∈ Icc 0 τ,
          lagrangianEnergy L (γ t, derivWithin γ (Icc 0 τ) t) = E_val) ∧
        (∀ t ∈ Icc 0 τ, ‖derivWithin γ (Icc 0 τ) t‖ ≤ C) := by
  -- Step 1: Extract uniform position, momentum, and velocity bounds via Erdmann's theorem.
  obtain ⟨R_pos, hR_pos_nn, P_max, _, B_H, hB_H_nn, hB_H, hbounds⟩ :=
    apriori_bounds_of_isMinimizer hL hτ hR₀ hR
  have h11 : ((1 : ℕ∞) : ℕ∞ω) + 1 = 2 := by norm_num
  have hlm_cd : ContDiff ℝ 1 (legendreMomentum L) :=
    hL.contDiff_legendreMomentum (k := 1) (by simpa only [h11] using hL.contDiff)
  have hH_cd : ContDiff ℝ 2 (fenchelLagrangian L) := by
    simpa only [h11] using hL.contDiff_fenchelLagrangian (k := 1)
      (by simpa only [h11] using hL.contDiff)
  refine ⟨R_pos, hR_pos_nn, B_H, hB_H_nn, fun {x y} hx hxy {γ} hγ hmin ↦ ?_⟩
  obtain ⟨hγ_pos, c, hc_ae, hp_ae, hv_ae⟩ := hbounds hx hxy hγ hmin
  -- Step 2: Du Bois-Reymond integral representation and continuous velocity representative `v`.
  obtain ⟨hGx_ii, p₀, hp₀_ae⟩ := exists_const_gradV_eq_add_integral hL hτ hγ hmin hγ_pos hv_ae
  let p : ℝ → E := fun t ↦ p₀ + ∫ s in (0 : ℝ)..t, lagrangianGradX L (γ s, deriv γ s)
  let v : ℝ → E := fun t ↦ legendreMomentum L (γ t, p t)
  have hγ_cont : ContinuousOn γ (Icc 0 τ) := by
    simpa only [uIcc_of_le hτ.le] using hγ.1.continuousOn
  have hp_cont : ContinuousOn p (Icc 0 τ) :=
    continuousOn_const.add (by simpa only [uIcc_of_le hτ.le] using
      (hGx_ii.absolutelyContinuousOnInterval_intervalIntegral'
        (by rw [uIcc_of_le hτ.le]; exact ⟨le_rfl, hτ.le⟩)).continuousOn)
  have hv_cont : ContinuousOn v (Icc 0 τ) :=
    hlm_cd.continuous.comp_continuousOn (hγ_cont.prodMk hp_cont)
  have hp_norm_Icc : ∀ t ∈ Icc 0 τ, ‖p t‖ ≤ P_max :=
    forall_Icc_le_of_continuousOn_of_ae_Ioo_le hτ hp_cont.norm (by
      filter_upwards [hp_ae, hp₀_ae] with s h1 h2; dsimp only [p]; rwa [← h2])
  have hv_eq_Ioc : ∀ᵐ s ∂volume.restrict (Ioc 0 τ), deriv γ s = v s := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [hp₀_ae] with s hs
    dsimp only [v, p]; rw [← hs, legendreMomentum_apply, lagrangianGradV,
      legendreInv_gradient (hL.isLocallyUniformlyConvex_fiber (γ s))]
  have hγ_deriv : ∀ t ∈ Icc 0 τ, HasDerivWithinAt γ (v t) (Icc 0 τ) t :=
    hasDerivWithinAt_of_eq_add_integral hτ hv_cont fun t ht ↦ by
      have hsub := (hγ.1.mono (by
        rw [uIcc_of_le ht.1, uIcc_of_le hτ.le]; exact Icc_subset_Icc_right ht.2)
        ).integral_deriv_eq_sub_of_finiteDimensional
      rw [intervalIntegral.integral_of_le ht.1, integral_congr_ae
        (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hv_eq_Ioc),
        ← intervalIntegral.integral_of_le ht.1] at hsub
      exact eq_add_of_sub_eq' hsub.symm
  have hγ_dw : ∀ t ∈ Icc 0 τ, derivWithin γ (Icc 0 τ) t = v t := fun t ht ↦
    (hγ_deriv t ht).derivWithin (uniqueDiffOn_Icc hτ t ht)
  -- Step 3: `C²` bootstrap, Euler–Lagrange equation, acceleration, and energy conservation.
  have hGx_v_cont : ContinuousOn (fun s ↦ lagrangianGradX L (γ s, v s)) (Icc 0 τ) :=
    (continuous_lagrangianGradX hL).comp_continuousOn (hγ_cont.prodMk hv_cont)
  have hp_deriv : ∀ t ∈ Icc 0 τ, HasDerivWithinAt p (lagrangianGradX L (γ t, v t)) (Icc 0 τ) t :=
    hasDerivWithinAt_of_eq_add_integral hτ hGx_v_cont fun t ht ↦ by
      dsimp only [p]; congr 1
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact integral_congr_ae (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hv_eq_Ioc]
          with s hs; rw [hs])
  let a : ℝ → E := fun t ↦
    fderiv ℝ (legendreMomentum L) (γ t, p t) (v t, lagrangianGradX L (γ t, v t))
  have hv_deriv : ∀ t ∈ Icc 0 τ, HasDerivWithinAt v (a t) (Icc 0 τ) t := fun t ht ↦ by
    simpa only [Function.comp_def] using
      (hlm_cd.differentiable (by norm_num) (γ t, p t)).hasFDerivAt.comp_hasDerivWithinAt t
        ((hγ_deriv t ht).prodMk (hp_deriv t ht))
  have hv_dw : ∀ t ∈ Icc 0 τ, derivWithin v (Icc 0 τ) t = a t := fun t ht ↦
    (hv_deriv t ht).derivWithin (uniqueDiffOn_Icc hτ t ht)
  have hv_cd1 : ContDiffOn ℝ 1 v (Icc 0 τ) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hτ)]
    refine ⟨fun t ht ↦ (hv_deriv t ht).differentiableWithinAt,
      (((hlm_cd.continuous_fderiv (by norm_num)).comp_continuousOn
        (hγ_cont.prodMk hp_cont)).clm_apply (hv_cont.prodMk hGx_v_cont)).congr hv_dw⟩
  have hγ_cd2 : ContDiffOn ℝ 2 γ (Icc 0 τ) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hτ)]
    exact ⟨fun t ht ↦ (hγ_deriv t ht).differentiableWithinAt, by simp, hv_cd1.congr hγ_dw⟩
  have hpeq : ∀ s ∈ Icc 0 τ, lagrangianGradV L (γ s, derivWithin γ (Icc 0 τ) s) = p s :=
    fun s hs ↦ by
      rw [hγ_dw s hs, lagrangianGradV]
      exact gradient_legendreInv (hL.isLocallyUniformlyConvex_fiber (γ s))
        (hL.isSuperlinear_fiber (γ s)) (p s)
  have hEL : ∀ t ∈ Icc 0 τ,
      HasDerivWithinAt (fun s ↦ lagrangianGradV L (γ s, derivWithin γ (Icc 0 τ) s))
        (lagrangianGradX L (γ t, derivWithin γ (Icc 0 τ) t)) (Icc 0 τ) t := fun t ht ↦ by
    rw [hγ_dw t ht]; exact (hp_deriv t ht).congr hpeq (hpeq t ht)
  have hacc : ∀ t ∈ Icc 0 τ,
      derivWithin (derivWithin γ (Icc 0 τ)) (Icc 0 τ) t =
        elAcceleration hL (γ t) (derivWithin γ (Icc 0 τ) t) := fun t ht ↦ by
    rw [(derivWithin_congr hγ_dw (hγ_dw t ht)).trans (hv_dw t ht), hγ_dw t ht]
    have hEL' := hEL t ht; rw [hγ_dw t ht] at hEL'
    exact hasDerivWithinAt_eulerLagrange_eq_elAcceleration hL hτ ht (hγ_deriv t ht) (hv_deriv t ht)
      (hEL'.congr (fun s hs ↦ by rw [hγ_dw s hs]; rfl) (by rw [hγ_dw t ht]; rfl))
  have hE_cons : ∃ E_val : ℝ, ∀ t ∈ Icc 0 τ,
      lagrangianEnergy L (γ t, derivWithin γ (Icc 0 τ) t) = E_val := by
    refine ⟨c, fun t ht ↦ ?_⟩
    have hH_cont := hH_cd.continuous.comp_continuousOn (hγ_cont.prodMk hp_cont)
    have hH_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 τ), fenchelLagrangian L (γ s, p s) = c := by
      filter_upwards [hc_ae, hp₀_ae] with s h1 h2
      dsimp only [p]; rw [← h2, fenchelLagrangian_gradV_eq_energy hL, h1]
    have hle := forall_Icc_le_of_continuousOn_of_ae_Ioo_le (C := c) hτ hH_cont
      (by filter_upwards [hH_ae] with s hs; exact hs.le) t ht
    have hge := forall_Icc_le_of_continuousOn_of_ae_Ioo_le (C := -c) hτ hH_cont.neg
      (by filter_upwards [hH_ae] with s hs; change -fenchelLagrangian L (γ s, p s) ≤ -c; linarith)
      t ht
    dsimp only [Pi.neg_apply, Function.comp_apply] at hle hge
    rw [← fenchelLagrangian_gradV_eq_energy hL, hpeq t ht]; linarith
  exact ⟨hγ_pos, hγ_cd2, hEL, hacc, hE_cons, fun t ht ↦ by
    rw [hγ_dw t ht]; exact hB_H _ _ (hγ_pos t ht) (hp_norm_Icc t ht)⟩

private lemma c2_and_eulerLagrange_of_isMinimizer (hL : IsCoerciveTonelliLagrangian L) {τ : ℝ}
    (hτ : 0 < τ) {x y : E} {γ : ℝ → E} (hγ : IsCoerciveActionCurve L τ x y γ)
    (hmin : (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = coerciveMinimalAction L τ x y) :
    ContDiffOn ℝ 2 γ (Icc 0 τ) ∧
      (∀ t ∈ Icc 0 τ,
        HasDerivWithinAt (fun s ↦ lagrangianGradV L (γ s, derivWithin γ (Icc 0 τ) s))
          (lagrangianGradX L (γ t, derivWithin γ (Icc 0 τ) t)) (Icc 0 τ) t) ∧
      (∀ t ∈ Icc 0 τ,
        derivWithin (derivWithin γ (Icc 0 τ)) (Icc 0 τ) t =
          elAcceleration hL (γ t) (derivWithin γ (Icc 0 τ) t)) ∧
      (∃ E_val : ℝ, ∀ t ∈ Icc 0 τ,
        lagrangianEnergy L (γ t, derivWithin γ (Icc 0 τ) t) = E_val) := by
  obtain ⟨_, _, _, _, hcore⟩ :=
    apriori_c2_and_eulerLagrange hL hτ (norm_nonneg x) (by positivity : 0 < τ⁻¹ * ‖y - x‖ + 1)
  have hxy : ‖y - x‖ ≤ τ * (τ⁻¹ * ‖y - x‖ + 1) := by
    have : τ * (τ⁻¹ * ‖y - x‖ + 1) = ‖y - x‖ + τ := by field_simp [hτ.ne']
    linarith
  obtain ⟨_, hcd2, hEL, hacc, hE, _⟩ := hcore le_rfl hxy hγ hmin
  exact ⟨hcd2, hEL, hacc, hE⟩

/-- **Tonelli–Weierstrass `C²` regularity**: every absolutely continuous action minimizer of a
coercive `C²` Tonelli Lagrangian on `[0, τ]` (`τ > 0`) is `C²` on `[0, τ]`. -/
theorem IsCoerciveTonelliLagrangian.contDiffOn_two_of_isMinimizer
    (hL : IsCoerciveTonelliLagrangian L) {τ : ℝ} (hτ : 0 < τ) {x y : E} {γ : ℝ → E}
    (hγ : IsCoerciveActionCurve L τ x y γ)
    (hmin : (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = coerciveMinimalAction L τ x y) :
    ContDiffOn ℝ 2 γ (Icc 0 τ) :=
  (c2_and_eulerLagrange_of_isMinimizer hL hτ hγ hmin).1

/-- **Euler–Lagrange equation and exact energy conservation**: every absolutely continuous action
minimizer `γ` of a coercive `C²` Tonelli Lagrangian on `[0, τ]` (`τ > 0`) satisfies the
Euler–Lagrange equation on `[0, τ]` (using `derivWithin γ (Icc 0 τ)` at the boundary and two-sided
`deriv γ` on `(0, τ)`), obeys `γ''(t) = elAcceleration hL (γ t) (γ' t)` on `(0, τ)`, and has
constant Lagrangian energy on `[0, τ]`. -/
theorem IsCoerciveTonelliLagrangian.eulerLagrange_of_isMinimizer
    (hL : IsCoerciveTonelliLagrangian L) {τ : ℝ} (hτ : 0 < τ) {x y : E} {γ : ℝ → E}
    (hγ : IsCoerciveActionCurve L τ x y γ)
    (hmin : (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = coerciveMinimalAction L τ x y) :
    (∀ t ∈ Icc 0 τ,
      HasDerivWithinAt (fun s ↦ gradient (fun v ↦ L (γ s, v)) (derivWithin γ (Icc 0 τ) s))
        (gradient (fun q ↦ L (q, derivWithin γ (Icc 0 τ) t)) (γ t)) (Icc 0 τ) t) ∧
    (∀ t ∈ Ioo 0 τ,
      HasDerivAt (fun s ↦ gradient (fun v ↦ L (γ s, v)) (deriv γ s))
        (gradient (fun q ↦ L (q, deriv γ t)) (γ t)) t) ∧
    (∀ t ∈ Ioo 0 τ, deriv (deriv γ) t = elAcceleration hL (γ t) (deriv γ t)) ∧
    (∃ E_val : ℝ, ∀ t ∈ Icc 0 τ,
      ⟪gradient (fun v ↦ L (γ t, v)) (derivWithin γ (Icc 0 τ) t),
          derivWithin γ (Icc 0 τ) t⟫_ℝ -
        L (γ t, derivWithin γ (Icc 0 τ) t) = E_val) := by
  obtain ⟨_, hEL, hacc, ⟨E_val, hE⟩⟩ := c2_and_eulerLagrange_of_isMinimizer hL hτ hγ hmin
  refine ⟨hEL, fun t ht ↦ ?_, fun t ht ↦ ?_, ⟨E_val, fun t ht ↦ by
    rw [inner_gradient_left]
    simpa only [lagrangianEnergy_apply] using hE t ht⟩⟩
  · have hnhds : Icc 0 τ ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hhd := (hEL t (Ioo_subset_Icc_self ht)).hasDerivAt hnhds
    rw [derivWithin_of_mem_nhds hnhds] at hhd
    refine hhd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]; rfl
  · have hnhds : Icc 0 τ ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have h1 : deriv γ t = derivWithin γ (Icc 0 τ) t := (derivWithin_of_mem_nhds hnhds).symm
    have h2 : deriv (deriv γ) t = derivWithin (derivWithin γ (Icc 0 τ)) (Icc 0 τ) t := by
      rw [← derivWithin_of_mem_nhds hnhds]
      exact Filter.EventuallyEq.derivWithin_eq (by
        filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ht.1 ht.2)] with s hs
        exact (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)).symm) h1
    rw [h2, h1]; exact hacc t (Ioo_subset_Icc_self ht)

/-! ### `C^k` regularity bootstrap and existence of `C^k` Euler–Lagrange minimizers -/

/-- **Higher-order `C^k` regularity bootstrap**: if `L` is a coercive `C²` Tonelli Lagrangian of
class `C^k` (`k ≥ 2`), then every absolutely continuous action minimizer `γ` on `[0, τ]`
(`τ > 0`) is `C^k` on `[0, τ]`. -/
theorem IsCoerciveTonelliLagrangian.contDiffOn_of_isMinimizer
    (hL : IsCoerciveTonelliLagrangian L) {k : ℕ} (hk : 2 ≤ k) (hL_cd : ContDiff ℝ (k : ℕ∞) L)
    {τ : ℝ} (hτ : 0 < τ) {x y : E} {γ : ℝ → E}
    (hγ : IsCoerciveActionCurve L τ x y γ)
    (hmin : (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = coerciveMinimalAction L τ x y) :
    ContDiffOn ℝ (k : ℕ∞) γ (Icc 0 τ) := by
  obtain ⟨hcd2, _, hacc, _⟩ := c2_and_eulerLagrange_of_isMinimizer hL hτ hγ hmin
  have hd1 : DifferentiableOn ℝ γ (Icc 0 τ) := hcd2.differentiableOn (by norm_num)
  have hd2 : DifferentiableOn ℝ (derivWithin γ (Icc 0 τ)) (Icc 0 τ) :=
    ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hτ) (n := 1)).mp (by
      simpa only [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num] using hcd2)).2.2.differentiableOn
      one_ne_zero
  have hboot : ∀ n : ℕ, n + 2 ≤ k → ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞) γ (Icc 0 τ) := by
    intro n; induction n with
    | zero => intro _; simpa using hcd2
    | succ n ih =>
      intro hn; have hprev := ih (by omega)
      have hel : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞) (fun xv : E × E ↦ elAcceleration hL xv.1 xv.2) :=
        hL.contDiff_elAcceleration (n := ((n + 1 : ℕ) : ℕ∞)) <| hL_cd.of_le (by
          rw [show ((((n + 1 : ℕ) : ℕ∞) : ℕ∞ω) + 2) = (((n + 3 : ℕ) : ℕ∞) : ℕ∞ω) by norm_cast]
          exact_mod_cast hn)
      have hv_n1 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (derivWithin γ (Icc 0 τ)) (Icc 0 τ) :=
        ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hτ) (n := ((n + 1 : ℕ) : ℕ∞))).mp (by
          rwa [show ((((n + 1 : ℕ) : ℕ∞) : ℕ∞ω) + 1) = (((n + 2 : ℕ) : ℕ∞) : ℕ∞ω) by norm_cast]
          )).2.2
      have hdv_n1 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞)
          (derivWithin (derivWithin γ (Icc 0 τ)) (Icc 0 τ)) (Icc 0 τ) :=
        (hel.comp_contDiffOn ((hprev.of_le (by exact_mod_cast (show n + 1 ≤ n + 2 by omega))).prodMk
          hv_n1)).congr hacc
      have hv_n2 : ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞) (derivWithin γ (Icc 0 τ)) (Icc 0 τ) := by
        rw [show (((n + 2 : ℕ) : ℕ∞) : ℕ∞ω) = ((((n + 1 : ℕ) : ℕ∞) : ℕ∞ω) + 1) by norm_cast,
          contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hτ)]
        exact ⟨hd2, by simp, hdv_n1⟩
      rw [show (((n + 1 + 2 : ℕ) : ℕ∞) : ℕ∞ω) = ((((n + 2 : ℕ) : ℕ∞) : ℕ∞ω) + 1) by norm_cast,
        contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hτ)]
      exact ⟨hd1, by simp, hv_n2⟩
  simpa only [Nat.sub_add_cancel hk] using hboot (k - 2) (by omega)

/-- **Tonelli–Weierstrass `C^k` minimizer existence**: for any coercive `C²` Tonelli Lagrangian
`L` of class `C^k` (`k ≥ 2`), time `τ > 0`, and endpoints `x, y : E`, there exists an admissible
`C^k` action minimizer `γ` on `[0, τ]` solving the Euler–Lagrange equation across `[0, τ]`. -/
theorem IsCoerciveTonelliLagrangian.exists_contDiff_minimizer
    (hL : IsCoerciveTonelliLagrangian L) {k : ℕ} (hk : 2 ≤ k) (hL_cd : ContDiff ℝ (k : ℕ∞) L)
    {τ : ℝ} (hτ : 0 < τ) (x y : E) :
    ∃ γ : ℝ → E,
      IsCoerciveActionCurve L τ x y γ ∧
      (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = coerciveMinimalAction L τ x y ∧
      ContDiffOn ℝ (k : ℕ∞) γ (Icc 0 τ) ∧
      ∀ t ∈ Icc 0 τ,
        HasDerivWithinAt (fun s ↦ gradient (fun v ↦ L (γ s, v)) (deriv γ s))
          (gradient (fun q ↦ L (q, deriv γ t)) (γ t)) (Icc 0 τ) t := by
  obtain ⟨γ₀, hγ₀, hmin₀⟩ := hL.exists_isCoerciveActionCurve_eq_coerciveMinimalAction hτ x y
  have hcd₀ := hL.contDiffOn_of_isMinimizer hk hL_cd hτ hγ₀ hmin₀
  have hEL₀ := (hL.eulerLagrange_of_isMinimizer hτ hγ₀ hmin₀).1
  have hdiff₀ : DifferentiableOn ℝ γ₀ (Icc 0 τ) :=
    (hL.contDiffOn_two_of_isMinimizer hτ hγ₀ hmin₀).differentiableOn (by norm_num)
  let γ : ℝ → E := fun t ↦
    if t < 0 then γ₀ 0 + t • derivWithin γ₀ (Icc 0 τ) 0
    else if τ < t then γ₀ τ + (t - τ) • derivWithin γ₀ (Icc 0 τ) τ else γ₀ t
  obtain ⟨hγ_eq_raw, hγ_hasDeriv⟩ := hasDerivAt_linearExtend_of_differentiableOn_Icc hτ hdiff₀
  have hγ_eq : ∀ t ∈ Icc 0 τ, γ t = γ₀ t := hγ_eq_raw
  have hderiv_eq : ∀ t ∈ Icc 0 τ, deriv γ t = derivWithin γ₀ (Icc 0 τ) t := fun t ht ↦
    (hγ_hasDeriv t ht).deriv
  have hL_ae : (fun t ↦ L (γ t, deriv γ t)) =ᵐ[volume.restrict (Ioc 0 τ)]
      fun t ↦ L (γ₀ t, deriv γ₀ t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (show ∀ᵐ t : ℝ ∂volume, t ≠ τ by simp [ae_iff])] with t ht hne
    have hIoo : t ∈ Ioo 0 τ := ⟨ht.1, ht.2.lt_of_ne hne⟩
    rw [hγ_eq t (Ioc_subset_Icc_self ht), hderiv_eq t (Ioc_subset_Icc_self ht),
      derivWithin_of_mem_nhds (Icc_mem_nhds hIoo.1 hIoo.2)]
  have hγ_adm : IsCoerciveActionCurve L τ x y γ :=
    ⟨hγ₀.1.congr fun t ht ↦ (hγ_eq t (uIcc_of_le hτ.le ▸ ht)).symm,
      (hγ_eq 0 (left_mem_Icc.mpr hτ.le)).trans hγ₀.2.1,
      (hγ_eq τ (right_mem_Icc.mpr hτ.le)).trans hγ₀.2.2.1,
      ⟨hγ₀.2.2.2.1.congr hL_ae.symm, by simp [Ioc_eq_empty_of_le hτ.le]⟩⟩
  have hγ_min : (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) = coerciveMinimalAction L τ x y := by
    rw [intervalIntegral.integral_of_le hτ.le, integral_congr_ae hL_ae,
      ← intervalIntegral.integral_of_le hτ.le, hmin₀]
  refine ⟨γ, hγ_adm, hγ_min, hcd₀.congr hγ_eq, fun t ht ↦ ?_⟩
  rw [hγ_eq t ht, hderiv_eq t ht]
  exact (hEL₀ t ht).congr (fun s hs ↦ by rw [hγ_eq s hs, hderiv_eq s hs])
    (by rw [hγ_eq t ht, hderiv_eq t ht])

/-! ### Continuity and lower semicontinuity of `coerciveMinimalAction` -/

/-- Local one-sided Lipschitz estimate for `coerciveMinimalAction` near `(x₀, y₀)` via affine
endpoint shift of a `C²` minimizer. -/
private lemma coerciveMinimalAction_le_add_dist (hL : IsCoerciveTonelliLagrangian L) {τ : ℝ}
    (hτ : 0 < τ) (x₀ y₀ : E) :
    ∃ K ≥ 0, ∀ p p' : E × E, dist p (x₀, y₀) ≤ 1 → dist p' p ≤ 1 →
      coerciveMinimalAction L τ p'.1 p'.2 ≤ coerciveMinimalAction L τ p.1 p.2 + K * dist p' p := by
  set R₀ : ℝ := ‖x₀‖ + 1; set R : ℝ := τ⁻¹ * (‖y₀ - x₀‖ + 2) + 1
  obtain ⟨R_pos, _, C, _, hcore⟩ :=
    apriori_c2_and_eulerLagrange hL hτ (by positivity : 0 ≤ R₀) (by positivity : 0 < R)
  obtain ⟨B_p, hB_p_nn, hB_p⟩ := hL.exists_c2_bounds_on_closedBall (R_pos + 2) (C + 2 * τ⁻¹)
  set K : ℝ := τ * (B_p * max 1 (2 * τ⁻¹))
  refine ⟨K, by positivity, ?_⟩
  intro ⟨x, y⟩ ⟨x', y'⟩ hp hpp'
  -- Step 1: Verify uniform `C¹` bounds on a minimizer `γ` from `x` to `y`.
  have hx_dist : ‖x - x₀‖ ≤ 1 := by
    rw [← dist_eq_norm]; exact (le_max_left _ _).trans (Prod.dist_eq (x := (x, y)) ▸ hp)
  have hy_dist : ‖y - y₀‖ ≤ 1 := by
    rw [← dist_eq_norm]; exact (le_max_right _ _).trans (Prod.dist_eq (x := (x, y)) ▸ hp)
  have hx_le : ‖x‖ ≤ R₀ := by
    have htri : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le x₀ (x - x₀)
    linarith
  have hxy_le : ‖y - x‖ ≤ τ * R := by
    have h1 : ‖y - x‖ ≤ ‖y₀ - x₀‖ + 2 := by
      rw [show y - x = (y₀ - x₀) + (y - y₀) - (x - x₀) by abel]
      linarith [norm_sub_le ((y₀ - x₀) + (y - y₀)) (x - x₀), norm_add_le (y₀ - x₀) (y - y₀)]
    have h2 : τ * R = ‖y₀ - x₀‖ + 2 + τ := by dsimp only [R]; field_simp [hτ.ne']
    linarith
  obtain ⟨γ, hγ, hmin⟩ := hL.exists_isCoerciveActionCurve_eq_coerciveMinimalAction hτ x y
  obtain ⟨hγ_pos, hγ_cd, _, _, _, hγ_bd⟩ := hcore hx_le hxy_le hγ hmin
  -- Step 2: Shift `γ` affinely to connect `x'` to `y'` and bound the action difference via MVT.
  let Δx : E := x' - x; let Δy : E := y' - y
  let w : ℝ → E := fun t ↦ Δx + (t / τ) • (Δy - Δx); let w' : E := τ⁻¹ • (Δy - Δx)
  have hΔx : ‖Δx‖ ≤ dist (x', y') (x, y) := by
    rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_left _ _
  have hΔy : ‖Δy‖ ≤ dist (x', y') (x, y) := by
    rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_right _ _
  have hw_norm : ∀ t ∈ Icc 0 τ, ‖w t‖ ≤ dist (x', y') (x, y) := fun t ht ↦ by
    rw [show w t = (1 - t / τ) • Δx + (t / τ) • Δy by
      dsimp only [w]; rw [sub_smul, one_smul, smul_sub]; abel]
    have ht1 : 0 ≤ t / τ := div_nonneg ht.1 hτ.le
    have ht2 : 0 ≤ 1 - t / τ := sub_nonneg.mpr ((div_le_one hτ).mpr ht.2)
    have hadd : ‖(1 - t / τ) • Δx + (t / τ) • Δy‖ ≤ (1 - t / τ) * ‖Δx‖ + (t / τ) * ‖Δy‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg ht2, Real.norm_of_nonneg ht1] using
        norm_add_le ((1 - t / τ) • Δx) ((t / τ) • Δy)
    nlinarith
  have hw'_norm : ‖w'‖ ≤ (2 * τ⁻¹) * dist (x', y') (x, y) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
    have := mul_le_mul_of_nonneg_left (show ‖Δy - Δx‖ ≤ 2 * dist (x', y') (x, y) by
      linarith [norm_sub_le Δy Δx]) (inv_nonneg.mpr hτ.le); linarith
  have hw_deriv : ∀ t : ℝ, HasDerivAt w w' t := fun t ↦ by
    simpa only [w, w', one_div] using
      (((hasDerivAt_id' t).div_const τ).smul_const (Δy - Δx)).const_add Δx
  have hw_ac : AbsolutelyContinuousOnInterval w 0 τ :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (by fun_prop) countable_empty (fun t _ ↦ hw_deriv t) intervalIntegrable_const
  let η : ℝ → E := γ + w
  have hη_deriv : ∀ t ∈ Ioo 0 τ, deriv η t = deriv γ t + w' := fun t ht ↦
    (((hγ_cd.differentiableOn (by norm_num) t (Ioo_subset_Icc_self ht)).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivAt.add (hw_deriv t)).deriv
  have hγv_Ioo : ∀ t ∈ Ioo 0 τ, ‖deriv γ t‖ ≤ C := fun t ht ↦ by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hγ_bd t (Ioo_subset_Icc_self ht)
  have hpt_bound : ∀ t ∈ Ioo 0 τ,
      |L (η t, deriv η t) - L (γ t, deriv γ t)| ≤
        B_p * max 1 (2 * τ⁻¹) * dist (x', y') (x, y) := fun t ht ↦ by
    have htIcc := Ioo_subset_Icc_self ht
    let S_box : Set (E × E) :=
      Metric.closedBall 0 (R_pos + 2) ×ˢ Metric.closedBall 0 (C + 2 * τ⁻¹)
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (s := S_box) (f := L) (C := B_p)
      (x := (γ t, deriv γ t)) (y := (η t, deriv η t))
      (fun z _ ↦ hL.contDiff.differentiable (by norm_num) z)
      (fun z hz ↦ (hB_p z.1 z.2 (by simpa using hz.1) (by simpa using hz.2)).2.1)
      ((convex_closedBall _ _).prod (convex_closedBall _ _))
      ⟨by simp only [Metric.mem_closedBall, dist_zero_right]; linarith [hγ_pos t htIcc],
        by simp only [Metric.mem_closedBall, dist_zero_right]
           linarith [hγv_Ioo t ht, show (0 : ℝ) ≤ 2 * τ⁻¹ by positivity]⟩
      ⟨by simp only [Metric.mem_closedBall, dist_zero_right, η, Pi.add_apply]
          linarith [norm_add_le (γ t) (w t), hγ_pos t htIcc, hw_norm t htIcc],
        by simp only [Metric.mem_closedBall, dist_zero_right, hη_deriv t ht]
           have : ‖w'‖ ≤ 2 * τ⁻¹ := hw'_norm.trans (mul_le_of_le_one_right (by positivity) hpp')
           linarith [norm_add_le (deriv γ t) w', hγv_Ioo t ht]⟩
    rw [Real.norm_eq_abs] at hmvt
    refine hmvt.trans ?_; rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hB_p_nn
    rw [show (η t, deriv η t) - (γ t, deriv γ t) = (w t, w') by
        ext <;> simp [η, hη_deriv t ht], Prod.norm_def]
    exact max_le ((hw_norm t htIcc).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (2 * τ⁻¹))
          dist_nonneg))
      (hw'_norm.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (2 * τ⁻¹)) dist_nonneg))
  have hη_int : IntervalIntegrable (fun t ↦ L (η t, deriv η t)) volume 0 τ := by
    have hvc : ContinuousOn (derivWithin γ (Icc 0 τ)) (Icc 0 τ) :=
      ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hτ) (n := 1)).mp (by
        simpa only [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num] using hγ_cd)).2.2.continuousOn
    have hcont : IntervalIntegrable
        (fun t ↦ L (η t, derivWithin γ (Icc 0 τ) t + w')) volume 0 τ :=
      (hL.contDiff.continuous.comp_continuousOn
        ((hγ_cd.continuousOn.add (by fun_prop)).prodMk (hvc.add continuousOn_const))
        ).intervalIntegrable_of_Icc hτ.le
    refine hcont.congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ τ by simp [ae_iff]] with t hne ht
    rw [uIoc_of_le hτ.le] at ht; have hIoo : t ∈ Ioo 0 τ := ⟨ht.1, ht.2.lt_of_ne hne⟩
    rw [hη_deriv t hIoo, derivWithin_of_mem_nhds (Icc_mem_nhds hIoo.1 hIoo.2)]
  have hle := hL.coerciveMinimalAction_le_integral_of_isCoerciveActionCurve hτ (x := x') (y := y')
    ⟨hγ.1.add hw_ac, by simp [w, Δx, hγ.2.1],
      by simp [w, Δx, Δy, div_self hτ.ne', hγ.2.2.1], hη_int⟩
  have hdiff_le : (∫ t in (0 : ℝ)..τ, L (η t, deriv η t)) -
      (∫ t in (0 : ℝ)..τ, L (γ t, deriv γ t)) ≤ K * dist (x', y') (x, y) := by
    rw [← intervalIntegral.integral_sub hη_int hγ.2.2.2, intervalIntegral.integral_of_le hτ.le,
      ← show (∫ _ in Ioc 0 τ, (B_p * max 1 (2 * τ⁻¹) * dist (x', y') (x, y))) =
          K * dist (x', y') (x, y) by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hτ.le), sub_zero, smul_eq_mul]
        dsimp only [K]; ring]
    refine integral_mono_ae (hη_int.sub hγ.2.2.2).1
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (show ∀ᵐ t : ℝ ∂volume, t ≠ τ by simp [ae_iff])] with t ht hne
    exact (le_abs_self _).trans (hpt_bound t ⟨ht.1, ht.2.lt_of_ne hne⟩)
  linarith

/-- **Continuity of the coercive minimal action**: for fixed `τ > 0`, the map
`(x, y) ↦ coerciveMinimalAction L τ x y` is continuous on `E × E`. -/
theorem IsCoerciveTonelliLagrangian.continuous_coerciveMinimalAction
    (hL : IsCoerciveTonelliLagrangian L) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (fun p : E × E ↦ coerciveMinimalAction L τ p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨x₀, y₀⟩
  obtain ⟨K, hK_nn, hstep⟩ := coerciveMinimalAction_le_add_dist hL hτ x₀ y₀
  rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨min 1 (ε / (K + 1)), lt_min one_pos (div_pos hε (by linarith)), fun p hp ↦ ?_⟩
  have hp1 : dist p (x₀, y₀) ≤ 1 := (lt_of_lt_of_le hp (min_le_left _ _)).le
  have h1 := hstep (x₀, y₀) p (by simp) hp1
  have h2 := hstep p (x₀, y₀) hp1 (by rw [dist_comm]; exact hp1); rw [dist_comm] at h2
  have hKmul : K * dist p (x₀, y₀) < ε :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg).trans_lt <|
      (mul_lt_mul_of_pos_left (lt_of_lt_of_le hp (min_le_right _ _)) (by linarith)).trans_eq
        (mul_div_cancel₀ ε (by linarith))
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Lower semicontinuity of the coercive minimal action**: for fixed `τ > 0`, the map
`(x, y) ↦ coerciveMinimalAction L τ x y` is lower semicontinuous on `E × E`. -/
theorem IsCoerciveTonelliLagrangian.lowerSemicontinuous_coerciveMinimalAction
    (hL : IsCoerciveTonelliLagrangian L) {τ : ℝ} (hτ : 0 < τ) :
    LowerSemicontinuous (fun p : E × E ↦ coerciveMinimalAction L τ p.1 p.2) :=
  (hL.continuous_coerciveMinimalAction hτ).lowerSemicontinuous

end CoerciveRegularity

end Dynamics
