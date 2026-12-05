/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.HilbertComplex.DiscreteHodge

/-!
# Coexact Consistency, Harmonic Gap, and Mixed Hodge–Laplacian Harmonic Error

Higher-level approximation theory for conforming discrete subcomplexes of a real Hilbert complex
`W₀ →ₗ.[ℝ] W₁ →ₗ.[ℝ] W₂` (re-exporting `DiscreteHodge`):
primal/dual lift errors and coexact consistency, exact projection error bounds, harmonic gap
`μ_h = ‖(I - π₁) P_ℌ‖`, harmonic projection isomorphisms (`μ_h < 1`), discrete mixed
Hodge–Laplacian harmonic error estimates, and `[Nontrivial]` `EuclideanSpace ℝ (Fin 2)` sharpness
witnesses. All theorems compile `sorry`-free under standard Lean axioms.

## Main declarations
* Re-exports `PaperLib.NumericalAnalysis.FiniteElement.HilbertComplex.DiscreteHodge`.
* `PaperLib.FiniteElement.HilbertComplex.primalLiftError`, `dualLiftError`,
  `coexactConsistencyConst`, `coexact_consistency`, `norm_sub_projDiscreteExactL_le`.
* `PaperLib.FiniteElement.HilbertComplex.harmonicGap`, `harmonicGap_eq_sSup`,
  `norm_projExactL_le_harmonicGap_of_mem_discreteHarmonic`,
  `norm_projDiscreteHarmonicL_nonconformity_le`, `harmonicProjRestrictEquiv`,
  `discreteHarmonicProjRestrictEquiv`, `finrank_discreteHarmonicSubmodule_eq`.
* `PaperLib.FiniteElement.HilbertComplex.discrete_hodgeLaplacianSol_harmonic_eq`,
  `mixed_hodgeLaplacian_harmonic_error`, `mixed_hodgeLaplacian_harmonic_error_of_mem_orthogonal`.
* `PaperLib.FiniteElement.HilbertComplex.harmonicSubcomplexZeroGapWitness`,
  `harmonicSubcomplexUnitGapWitness`, `nonSubcomplexStepWitness`, `nonCochainProjStepWitness`,
  `coexactConsistencyWitness`.
-/

public section
noncomputable section
open scoped InnerProductSpace LinearPMap

namespace PaperLib.FiniteElement.HilbertComplex

/-! ### 6. Coexact Consistency, Harmonic Gap, and Mixed Hodge–Laplacian Harmonic Error -/
section CoexactConsistency
variable {W₀ W₁ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]

/-- Primal lift approximation error `η_{h,primal} = ‖(I - π₀) ∘ R_k‖`. -/
@[expose] def primalLiftError (d : W₀ →ₗ.[ℝ] W₁) (hcl : d.IsClosed) {c_P : ℝ}
    (hp : HasPoincareBound d c_P) (π₀ : W₀ →L[ℝ] W₀) : ℝ :=
  ‖(ContinuousLinearMap.id ℝ W₀ - π₀).comp ((graphFstL d).comp (poincareLiftL hcl hp))‖

theorem primalLiftError_def (d : W₀ →ₗ.[ℝ] W₁) (hcl : d.IsClosed) {c_P : ℝ}
    (hp : HasPoincareBound d c_P) (π₀ : W₀ →L[ℝ] W₀) :
    primalLiftError d hcl hp π₀ =
      ‖(ContinuousLinearMap.id ℝ W₀ - π₀).comp
        ((graphFstL d).comp (poincareLiftL hcl hp))‖ := rfl

/-- Dual lift approximation error `η_{h,dual} = ‖(I - π₁) ∘ R_k*‖`. -/
@[expose] def dualLiftError (d : W₀ →ₗ.[ℝ] W₁) (hcl : d.IsClosed)
    (hdense : Dense (d.domain : Set W₀))
    {c_P : ℝ} (hp : HasPoincareBound d c_P) (π₁ : W₁ →L[ℝ] W₁) : ℝ :=
  ‖(ContinuousLinearMap.id ℝ W₁ - π₁).comp ((graphFstL d.adjoint).comp
    (poincareLiftL (LinearPMap.adjoint_isClosed hdense) (hp.adjoint hcl hdense)))‖

theorem dualLiftError_def (d : W₀ →ₗ.[ℝ] W₁) (hcl : d.IsClosed)
    (hdense : Dense (d.domain : Set W₀)) {c_P : ℝ} (hp : HasPoincareBound d c_P)
    (π₁ : W₁ →L[ℝ] W₁) :
    dualLiftError d hcl hdense hp π₁ =
      ‖(ContinuousLinearMap.id ℝ W₁ - π₁).comp ((graphFstL d.adjoint).comp
        (poincareLiftL (LinearPMap.adjoint_isClosed hdense)
          (hp.adjoint hcl hdense)))‖ := rfl

/-- Coexact consistency constant `η_h = max(η_{h,primal}, η_{h,dual})`. -/
@[expose] def coexactConsistencyConst (d : W₀ →ₗ.[ℝ] W₁) (hcl : d.IsClosed)
    (hdense : Dense (d.domain : Set W₀)) {c_P : ℝ} (hp : HasPoincareBound d c_P)
    (π₀ : W₀ →L[ℝ] W₀) (π₁ : W₁ →L[ℝ] W₁) : ℝ :=
  max (primalLiftError d hcl hp π₀) (dualLiftError d hcl hdense hp π₁)

theorem coexactConsistencyConst_def (d : W₀ →ₗ.[ℝ] W₁) (hcl : d.IsClosed)
    (hdense : Dense (d.domain : Set W₀)) {c_P : ℝ} (hp : HasPoincareBound d c_P)
    (π₀ : W₀ →L[ℝ] W₀) (π₁ : W₁ →L[ℝ] W₁) :
    coexactConsistencyConst d hcl hdense hp π₀ π₁ =
      max (primalLiftError d hcl hp π₀) (dualLiftError d hcl hdense hp π₁) := rfl

/-- Nonnegativity of `coexactConsistencyConst`. -/
theorem coexactConsistencyConst_nonneg {d : W₀ →ₗ.[ℝ] W₁} {π₀ : W₀ →L[ℝ] W₀}
    {π₁ : W₁ →L[ℝ] W₁} {c_P : ℝ} (hcl : d.IsClosed) (hdense : Dense (d.domain : Set W₀))
    (hp : HasPoincareBound d c_P) : 0 ≤ coexactConsistencyConst d hcl hdense hp π₀ π₁ :=
  le_trans (norm_nonneg _) (le_max_left _ _)

/-- Pointwise bound for the primal Poincaré lift approximation error. -/
theorem norm_sub_apply_poincareLiftL_le {d : W₀ →ₗ.[ℝ] W₁} {π₀ : W₀ →L[ℝ] W₀} {c_P : ℝ}
    (hcl : d.IsClosed) (hp : HasPoincareBound d c_P) (y : PaperLib.LinearPMap.range d) :
    ‖graphFstL d (poincareLiftL hcl hp y) -
        π₀ (graphFstL d (poincareLiftL hcl hp y))‖ ≤
      primalLiftError d hcl hp π₀ * ‖y.1‖ :=
  ((ContinuousLinearMap.id ℝ W₀ - π₀).comp
    ((graphFstL d).comp (poincareLiftL hcl hp))).le_opNorm y

/-- Pointwise bound for the dual Poincaré lift approximation error. -/
theorem norm_sub_apply_adjoint_poincareLiftL_le {d : W₀ →ₗ.[ℝ] W₁} {π₁ : W₁ →L[ℝ] W₁} {c_P : ℝ}
    (hcl : d.IsClosed) (hdense : Dense (d.domain : Set W₀)) (hp : HasPoincareBound d c_P)
    (z : PaperLib.LinearPMap.range d.adjoint) :
    ‖graphFstL d.adjoint (poincareLiftL (LinearPMap.adjoint_isClosed hdense)
          (hp.adjoint hcl hdense) z) -
        π₁ (graphFstL d.adjoint (poincareLiftL (LinearPMap.adjoint_isClosed hdense)
          (hp.adjoint hcl hdense) z))‖ ≤
      dualLiftError d hcl hdense hp π₁ * ‖z.1‖ :=
  ((ContinuousLinearMap.id ℝ W₁ - π₁).comp ((graphFstL d.adjoint).comp
    (poincareLiftL (LinearPMap.adjoint_isClosed hdense)
      (hp.adjoint hcl hdense)))).le_opNorm z

/-- **Coexact consistency**: every discrete coexact element `v_h ∈ 𝔅_h*` is approximated by its
continuous coexact projection `v = P_{𝔅*} v_h = R_k (d v_h)` within `η_h ‖d v_h‖`. -/
theorem coexact_consistency {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁}
    {π₀ : W₀ →L[ℝ] W₀} {π₁ : W₁ →L[ℝ] W₁} {c_P : ℝ} (hcl : d.IsClosed)
    (hdense : Dense (d.domain : Set W₀)) (hp : HasPoincareBound d c_P)
    (hstep : IsDiscreteSubcomplexStep d V₀ V₁) (hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁)
    {v_h : W₀} (hv_h : v_h ∈ discreteCoexactSubmodule d V₀) :
    let v := projCoexactL d hcl hdense (hp.isClosed_range hcl) v_h
    ∃ hv_dom : v ∈ d.domain,
      d ⟨v, hv_dom⟩ = d ⟨v_h, hstep.le_domain hv_h.2⟩ ∧
      mkGraphL2 d ⟨v, hv_dom⟩ = poincareLiftL hcl hp
        ⟨d ⟨v_h, hstep.le_domain hv_h.2⟩, PaperLib.LinearPMap.apply_mem_range d _⟩ ∧
      ‖v - v_h‖ ≤ ‖v - π₀ v‖ ∧
      ‖v - π₀ v‖ ≤ primalLiftError d hcl hp π₀ * ‖d ⟨v_h, hstep.le_domain hv_h.2⟩‖ ∧
      primalLiftError d hcl hp π₀ * ‖d ⟨v_h, hstep.le_domain hv_h.2⟩‖ ≤
        coexactConsistencyConst d hcl hdense hp π₀ π₁ * ‖d ⟨v_h, hstep.le_domain hv_h.2⟩‖ := by
  intro v; have hR := hp.isClosed_range hcl
  obtain ⟨hv_dom, hv_eq⟩ :=
    projCoexactL_mem_domain hcl hdense hR (hstep.le_domain hv_h.2)
  have hv_orth : v ∈ d.kerᗮ := by
    rw [LinearPMap.ker_eq_orthogonal_range_adjoint hcl hdense]
    exact Submodule.le_orthogonal_orthogonal _ (projCoexactL_mem d hcl hdense hR v_h)
  have hlift : mkGraphL2 d ⟨v, hv_dom⟩ = poincareLiftL hcl hp
      ⟨d ⟨v_h, hstep.le_domain hv_h.2⟩, PaperLib.LinearPMap.apply_mem_range d _⟩ :=
    eq_poincareLiftL_of_mem_orthogonal_ker hcl hp
      (by rw [graphFstL_mkGraphL2]; exact hv_orth)
      (by rw [graphApplyL_mkGraphL2]; exact hv_eq)
  have hv_sub_ker : v - v_h ∈ d.ker := by
    rw [show v - v_h = -(projCocycleL d hcl v_h) by
      dsimp only [v]; rw [projCoexactL_eq_sub_projCocycleL]; abel]
    exact d.ker.neg_mem (projCocycleL_mem d hcl v_h)
  have hπv_mem : π₀ v - v_h ∈ discreteCocycleSubmodule d V₀ := by
    rw [show π₀ v - v_h = π₀ (v - v_h) by rw [map_sub, hπ.fix_dom hv_h.2]]
    exact hπ.map_ker_mem hstep hv_sub_ker
  have hinner0 : ⟪v - v_h, π₀ v - v_h⟫_ℝ = 0 := Submodule.inner_left_of_mem_orthogonal hπv_mem
    ((discreteCocycleSubmodule d V₀)ᗮ.sub_mem (Submodule.orthogonal_le inf_le_left hv_orth) hv_h.1)
  have hle1 : ‖v - v_h‖ ≤ ‖v - π₀ v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    conv_rhs => rw [show v - π₀ v = (v - v_h) - (π₀ v - v_h) by abel, norm_sub_sq_real, hinner0]
    linarith [sq_nonneg ‖π₀ v - v_h‖]
  have hle2 : ‖v - π₀ v‖ ≤ primalLiftError d hcl hp π₀ * ‖d ⟨v_h, hstep.le_domain hv_h.2⟩‖ := by
    have hv_fst : graphFstL d (poincareLiftL hcl hp
        ⟨d ⟨v_h, hstep.le_domain hv_h.2⟩, PaperLib.LinearPMap.apply_mem_range d _⟩) = v := by
      rw [← hlift, graphFstL_mkGraphL2]
    simpa only [hv_fst] using norm_sub_apply_poincareLiftL_le (π₀ := π₀) hcl hp
      ⟨d ⟨v_h, hstep.le_domain hv_h.2⟩, PaperLib.LinearPMap.apply_mem_range d _⟩
  exact ⟨hv_dom, hv_eq, hlift, hle1, hle2,
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)⟩
end CoexactConsistency

section ExactProjectionError
variable {W₀ W₁ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  {d : W₀ →ₗ.[ℝ] W₁} {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁}
  {π₀ : W₀ →L[ℝ] W₀} {π₁ : W₁ →L[ℝ] W₁}
/-- Best approximation of `d u` by `projDiscreteExactL` is controlled by `π₁ (d u)` and `V₁`. -/
theorem norm_sub_projDiscreteExactL_le [CompleteSpace W₁]
    (hstep : IsDiscreteSubcomplexStep d V₀ V₁) (hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁)
    (hB_cl : IsClosed (discreteExactSubmodule d V₀ : Set W₁)) (u : d.domain) :
    ‖d u - projDiscreteExactL d V₀ hB_cl (d u)‖ ≤ ‖d u - π₁ (d u)‖ ∧
      ‖d u - π₁ (d u)‖ ≤ (1 + ‖π₁‖) * bestApproxError V₁ (d u) :=
  ⟨norm_sub_projSubspaceL_le _ hB_cl (d u)
      (hπ.map_range_mem hstep (PaperLib.LinearPMap.apply_mem_range d u)),
    cea_quasi_optimality hπ.fix_cod (d u)⟩
end ExactProjectionError

section HarmonicGap
variable {W₀ W₁ W₂ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]

/-- The harmonic gap `μ_h = ‖(I - π₁) ∘ P_ℌ‖`. -/
@[expose] def harmonicGap (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) (hd₁ : d₁.IsClosed)
    (π₁ : W₁ →L[ℝ] W₁) : ℝ :=
  ‖(ContinuousLinearMap.id ℝ W₁ - π₁).comp (projHarmonicL d₀ d₁ hd₁)‖

theorem harmonicGap_def (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) (hd₁ : d₁.IsClosed)
    (π₁ : W₁ →L[ℝ] W₁) :
    harmonicGap d₀ d₁ hd₁ π₁ =
      ‖(ContinuousLinearMap.id ℝ W₁ - π₁).comp (projHarmonicL d₀ d₁ hd₁)‖ := rfl

/-- Nonnegativity of `harmonicGap`. -/
theorem harmonicGap_nonneg (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) (hd₁ : d₁.IsClosed)
    (π₁ : W₁ →L[ℝ] W₁) : 0 ≤ harmonicGap d₀ d₁ hd₁ π₁ := norm_nonneg _

/-- Pointwise bound `‖r - π₁ r‖ ≤ μ_h ‖r‖` for every harmonic form `r ∈ ℌ`. -/
theorem norm_sub_apply_le_harmonicGap {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂} {π₁ : W₁ →L[ℝ] W₁}
    (hd₁ : d₁.IsClosed) {r : W₁} (hr : r ∈ harmonicSubmodule d₀ d₁) :
    ‖r - π₁ r‖ ≤ harmonicGap d₀ d₁ hd₁ π₁ * ‖r‖ := by
  have hr_fix : projHarmonicL d₀ d₁ hd₁ r = r :=
    projSubspaceL_of_mem (harmonicSubmodule d₀ d₁) (isClosed_harmonicSubmodule hd₁) hr
  rw [harmonicGap_def]
  have hle := ((ContinuousLinearMap.id ℝ W₁ - π₁).comp (projHarmonicL d₀ d₁ hd₁)).le_opNorm r
  simpa only [ContinuousLinearMap.comp_apply, hr_fix, sub_apply, ContinuousLinearMap.id_apply]
    using hle

/-- Unit-ball supremum characterization of `harmonicGap`. -/
theorem harmonicGap_eq_sSup {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂} {π₁ : W₁ →L[ℝ] W₁}
    (hd₁ : d₁.IsClosed) :
    harmonicGap d₀ d₁ hd₁ π₁ =
      sSup ((fun r : harmonicSubmodule d₀ d₁ ↦ ‖(r : W₁) - π₁ r‖) '' Metric.closedBall 0 1) := by
  let S : Set ℝ :=
    (fun r : harmonicSubmodule d₀ d₁ ↦ ‖(r : W₁) - π₁ r‖) '' Metric.closedBall 0 1
  have hS_le : ∀ s ∈ S, s ≤ harmonicGap d₀ d₁ hd₁ π₁ := by
    rintro _ ⟨r, hr, rfl⟩
    exact (norm_sub_apply_le_harmonicGap hd₁ r.2).trans
      (mul_le_of_le_one_right (harmonicGap_nonneg _ _ _ _) (mem_closedBall_zero_iff.mp hr))
  have hS_bdd : BddAbove S := ⟨harmonicGap d₀ d₁ hd₁ π₁, hS_le⟩
  have hS_nonneg : 0 ≤ sSup S :=
    le_csSup_of_le hS_bdd ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩ (norm_nonneg _)
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hS_nonneg fun x ↦ ?_)
    (csSup_le ⟨‖(0 : W₁) - π₁ 0‖, ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩ hS_le)
  let r : harmonicSubmodule d₀ d₁ :=
    ⟨projHarmonicL d₀ d₁ hd₁ x, projHarmonicL_mem d₀ d₁ hd₁ x⟩
  change ‖(r : W₁) - π₁ r‖ ≤ sSup S * ‖x‖
  by_cases hr0 : ‖(r : W₁)‖ = 0
  · rw [norm_eq_zero.mp hr0, map_zero, sub_self, norm_zero]
    exact mul_nonneg hS_nonneg (norm_nonneg x)
  · have hpos : 0 < ‖(r : W₁)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
    let r' : harmonicSubmodule d₀ d₁ := ‖(r : W₁)‖⁻¹ • r
    have hr'_ball : r' ∈ Metric.closedBall (0 : harmonicSubmodule d₀ d₁) 1 := by
      rw [mem_closedBall_zero_iff]; change ‖‖(r : W₁)‖⁻¹ • (r : W₁)‖ ≤ 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have hmem : ‖(r' : W₁) - π₁ r'‖ ≤ sSup S := le_csSup hS_bdd ⟨r', hr'_ball, rfl⟩
    have hscale : ‖(r' : W₁) - π₁ r'‖ = ‖(r : W₁)‖⁻¹ * ‖(r : W₁) - π₁ r‖ := by
      change ‖‖(r : W₁)‖⁻¹ • (r : W₁) - π₁ (‖(r : W₁)‖⁻¹ • (r : W₁))‖ = _
      rw [map_smul, ← smul_sub, norm_smul, norm_inv, norm_norm]
    rw [hscale, inv_mul_le_iff₀ hpos] at hmem
    exact hmem.trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left
      (norm_projSubspaceL_le (harmonicSubmodule d₀ d₁)
        (isClosed_harmonicSubmodule hd₁) x) hS_nonneg))

/-- Restriction `P_{ℌ_h}|_ℌ : ℌ →L[ℝ] ℌ_h` of the discrete harmonic projection. -/
@[expose] def harmonicProjRestrictL (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) (V₀ : Submodule ℝ W₀)
    (V₁ : Submodule ℝ W₁) (hd₁ : d₁.IsClosed) (hV₁ : IsClosed (V₁ : Set W₁)) :
    harmonicSubmodule d₀ d₁ →L[ℝ] discreteHarmonicSubmodule d₀ d₁ V₀ V₁ :=
  ((projDiscreteHarmonicL d₀ d₁ V₀ V₁ hd₁ hV₁).comp (harmonicSubmodule d₀ d₁).subtypeL).codRestrict
    (discreteHarmonicSubmodule d₀ d₁ V₀ V₁) fun r ↦
      projDiscreteHarmonicL_mem d₀ d₁ V₀ V₁ hd₁ hV₁ r.1

/-- Underlying vector of `harmonicProjRestrictL ... r`. -/
@[simp] theorem coe_harmonicProjRestrictL (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂)
    (V₀ : Submodule ℝ W₀) (V₁ : Submodule ℝ W₁) (hd₁ : d₁.IsClosed) (hV₁ : IsClosed (V₁ : Set W₁))
    (r : harmonicSubmodule d₀ d₁) :
    (harmonicProjRestrictL d₀ d₁ V₀ V₁ hd₁ hV₁ r : W₁) =
      projDiscreteHarmonicL d₀ d₁ V₀ V₁ hd₁ hV₁ r.1 := rfl

/-- Restriction `P_ℌ|_{ℌ_h} : ℌ_h →L[ℝ] ℌ` of the continuous harmonic projection. -/
@[expose] def discreteHarmonicProjRestrictL (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂)
    (V₀ : Submodule ℝ W₀)
    (V₁ : Submodule ℝ W₁) (hd₁ : d₁.IsClosed) :
    discreteHarmonicSubmodule d₀ d₁ V₀ V₁ →L[ℝ] harmonicSubmodule d₀ d₁ :=
  ((projHarmonicL d₀ d₁ hd₁).comp (discreteHarmonicSubmodule d₀ d₁ V₀ V₁).subtypeL).codRestrict
    (harmonicSubmodule d₀ d₁) fun q ↦ projHarmonicL_mem d₀ d₁ hd₁ q.1

/-- Underlying vector of `discreteHarmonicProjRestrictL ... q`. -/
@[simp] theorem coe_discreteHarmonicProjRestrictL (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂)
    (V₀ : Submodule ℝ W₀) (V₁ : Submodule ℝ W₁) (hd₁ : d₁.IsClosed)
    (q : discreteHarmonicSubmodule d₀ d₁ V₀ V₁) :
    (discreteHarmonicProjRestrictL d₀ d₁ V₀ V₁ hd₁ q : W₁) = projHarmonicL d₀ d₁ hd₁ q.1 := rfl

section HarmonicGapTheorems
variable {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
  {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁} {V₂ : Submodule ℝ W₂}
  {π₀ : W₀ →L[ℝ] W₀} {π₁ : W₁ →L[ℝ] W₁} {π₂ : W₂ →L[ℝ] W₂}

/-- On continuous harmonic forms `r ∈ ℌ`, `projDiscreteHarmonicL` agrees with
`projDiscreteCocycleL`. -/
theorem projDiscreteHarmonicL_eq_projDiscreteCocycleL_of_mem_harmonic
    (hpair : IsCochainPair d₀ d₁) (hsub : IsDiscreteSubcomplex d₀ d₁ V₀ V₁ V₂)
    {r : W₁} (hr : r ∈ harmonicSubmodule d₀ d₁) :
    projDiscreteHarmonicL d₀ d₁ V₀ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom r =
      projDiscreteCocycleL d₁ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom r := by
  have : CompleteSpace (discreteHarmonicSubmodule d₀ d₁ V₀ V₁) :=
    (isClosed_discreteHarmonicSubmodule hpair.isClosed_snd hsub.snd.isClosed_dom).completeSpace_coe
  let z := projDiscreteCocycleL d₁ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom r
  have hz_mem : z ∈ discreteHarmonicSubmodule d₀ d₁ V₀ V₁ := by
    refine ⟨projDiscreteCocycleL_mem d₁ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom r,
      (Submodule.mem_orthogonal' _ _).mpr fun b hb ↦ ?_⟩
    have hb_z : b ∈ discreteCocycleSubmodule d₁ V₁ :=
      ⟨hpair.range_le_ker (discreteExactSubmodule_le_range d₀ V₀ hb),
        discreteExactSubmodule_le_cod hsub.fst hb⟩
    have h1 : ⟪r - z, b⟫_ℝ = 0 := Submodule.inner_left_of_mem_orthogonal hb_z
      (sub_projSubspaceL_mem_orthogonal (discreteCocycleSubmodule d₁ V₁)
        (isClosed_discreteCocycleSubmodule hpair.isClosed_snd hsub.snd.isClosed_dom) r)
    have h2 : ⟪r, b⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (discreteExactSubmodule_le_range d₀ V₀ hb) hr.2
    rw [inner_sub_left, h2, zero_sub, neg_eq_zero] at h1; exact h1
  exact Submodule.eq_starProjection_of_mem_orthogonal hz_mem
    (Submodule.orthogonal_le inf_le_left (sub_projSubspaceL_mem_orthogonal
      (discreteCocycleSubmodule d₁ V₁)
      (isClosed_discreteCocycleSubmodule hpair.isClosed_snd hsub.snd.isClosed_dom) r))

/-- For every continuous harmonic form `r ∈ ℌ`, `‖r - P_{ℌ_h} r‖ ≤ ‖r - π₁ r‖ ≤ μ_h ‖r‖`. -/
theorem norm_sub_projDiscreteHarmonicL_le (hpair : IsCochainPair d₀ d₁)
    (hsub : IsDiscreteSubcomplex d₀ d₁ V₀ V₁ V₂)
    (hπ : IsBoundedCochainProj d₀ d₁ V₀ V₁ V₂ π₀ π₁ π₂) {r : W₁}
    (hr : r ∈ harmonicSubmodule d₀ d₁) :
    ‖r - projDiscreteHarmonicL d₀ d₁ V₀ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom r‖ ≤
        ‖r - π₁ r‖ ∧ ‖r - π₁ r‖ ≤ harmonicGap d₀ d₁ hpair.isClosed_snd π₁ * ‖r‖ := by
  rw [projDiscreteHarmonicL_eq_projDiscreteCocycleL_of_mem_harmonic hpair hsub hr]
  exact ⟨norm_sub_projSubspaceL_le _ _ r (hπ.snd.map_ker_mem hsub.snd hr.1),
    norm_sub_apply_le_harmonicGap hpair.isClosed_snd hr⟩

/-- For any discrete harmonic form `q_h ∈ ℌ_h`, `q_h - P_ℌ q_h = P_𝔅 q_h`. -/
theorem sub_projHarmonicL_eq_projExactL_of_mem_discreteHarmonic (hpair : IsCochainPair d₀ d₁)
    (h₀_cl : IsClosed (PaperLib.LinearPMap.range d₀ : Set W₁)) {q_h : W₁}
    (hq : q_h ∈ discreteHarmonicSubmodule d₀ d₁ V₀ V₁) :
    q_h - projHarmonicL d₀ d₁ hpair.isClosed_snd q_h = projExactL d₀ h₀_cl q_h := by
  have hcoc : projCocycleL d₁ hpair.isClosed_snd q_h = q_h :=
    projSubspaceL_of_mem (cocycleSubmodule d₁)
      (isClosed_cocycleSubmodule hpair.isClosed_snd) hq.1.1
  have hsplit := projCocycleL_eq_projExactL_add_projHarmonicL hpair h₀_cl q_h
  rw [hcoc] at hsplit; rw [sub_eq_iff_eq_add]; exact hsplit

/-- For every discrete harmonic form `q_h ∈ ℌ_h`, `‖q_h - P_ℌ q_h‖ = ‖P_𝔅 q_h‖ ≤ μ_h ‖q_h‖`. -/
theorem norm_projExactL_le_harmonicGap_of_mem_discreteHarmonic (hpair : IsCochainPair d₀ d₁)
    (h₀_cl : IsClosed (PaperLib.LinearPMap.range d₀ : Set W₁))
    (hsub : IsDiscreteSubcomplex d₀ d₁ V₀ V₁ V₂)
    (hπ : IsBoundedCochainProj d₀ d₁ V₀ V₁ V₂ π₀ π₁ π₂) {q_h : W₁}
    (hq : q_h ∈ discreteHarmonicSubmodule d₀ d₁ V₀ V₁) :
    ‖q_h - projHarmonicL d₀ d₁ hpair.isClosed_snd q_h‖ = ‖projExactL d₀ h₀_cl q_h‖ ∧
      ‖projExactL d₀ h₀_cl q_h‖ ≤ harmonicGap d₀ d₁ hpair.isClosed_snd π₁ * ‖q_h‖ := by
  have hsub_eq := sub_projHarmonicL_eq_projExactL_of_mem_discreteHarmonic hpair h₀_cl hq
  refine ⟨congrArg norm hsub_eq, ?_⟩
  let b := projExactL d₀ h₀_cl q_h; let r := projHarmonicL d₀ d₁ hpair.isClosed_snd q_h
  have hb_eq : b = q_h - r := hsub_eq.symm
  have hπb_mem : π₁ b ∈ discreteExactSubmodule d₀ V₀ :=
    hπ.fst.map_range_mem hsub.fst (projExactL_mem d₀ h₀_cl q_h)
  have horth : ⟪b, π₁ b⟫_ℝ = 0 := by
    calc ⟪b, π₁ b⟫_ℝ = ⟪q_h - r, π₁ b⟫_ℝ := by rw [hb_eq]
      _ = ⟪q_h, π₁ b⟫_ℝ - ⟪r, π₁ b⟫_ℝ := inner_sub_left _ _ _
      _ = 0 := by
        rw [Submodule.inner_left_of_mem_orthogonal hπb_mem hq.2,
          Submodule.inner_left_of_mem_orthogonal (discreteExactSubmodule_le_range d₀ V₀ hπb_mem)
            (projHarmonicL_mem d₀ d₁ hpair.isClosed_snd q_h).2, sub_self]
  have hid : b - π₁ b = π₁ r - r := by rw [hb_eq, map_sub, hπ.fst.fix_cod hq.1.2]; abel
  have hle_diff : ‖b‖ ≤ ‖r - π₁ r‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← norm_neg (r - π₁ r), neg_sub, ← hid, norm_sub_sq_real, horth]
    linarith [sq_nonneg ‖π₁ b‖]
  exact hle_diff.trans <| (norm_sub_apply_le_harmonicGap hpair.isClosed_snd
    (projHarmonicL_mem d₀ d₁ hpair.isClosed_snd q_h)).trans
    (mul_le_mul_of_nonneg_left (norm_projSubspaceL_le (harmonicSubmodule d₀ d₁)
      (isClosed_harmonicSubmodule hpair.isClosed_snd) q_h) (harmonicGap_nonneg _ _ _ _))

private lemma norm_projDiscreteHarmonicL_le_of_mem_range (hpair : IsCochainPair d₀ d₁)
    (h₀_cl : IsClosed (PaperLib.LinearPMap.range d₀ : Set W₁))
    (hsub : IsDiscreteSubcomplex d₀ d₁ V₀ V₁ V₂)
    (hπ : IsBoundedCochainProj d₀ d₁ V₀ V₁ V₂ π₀ π₁ π₂) {u pB b : W₁}
    (hpB : pB ∈ PaperLib.LinearPMap.range d₀) (hb : b ∈ discreteExactSubmodule d₀ V₀)
    (hu_sub : u - pB ∈ d₁.kerᗮ) :
    let q_h := projDiscreteHarmonicL d₀ d₁ V₀ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom u
    ‖q_h‖ ≤ ‖pB - b‖ ∧ ‖q_h‖ ≤ harmonicGap d₀ d₁ hpair.isClosed_snd π₁ * ‖pB - b‖ := by
  intro q_h
  have hq_mem := projDiscreteHarmonicL_mem d₀ d₁ V₀ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom u
  have hq_sq : ‖q_h‖ ^ 2 = ⟪pB - b, q_h⟫_ℝ := by
    have h1 : ⟪u - q_h, q_h⟫_ℝ = 0 :=
      Submodule.inner_left_of_mem_orthogonal hq_mem (sub_projSubspaceL_mem_orthogonal _ _ u)
    have h2 : ⟪u - pB, q_h⟫_ℝ = 0 := Submodule.inner_left_of_mem_orthogonal hq_mem.1.1 hu_sub
    have h3 : ⟪b, q_h⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hb hq_mem.2
    rw [inner_sub_left] at h1 h2
    rw [inner_sub_left, h3, sub_zero, ← real_inner_self_eq_norm_sq]; linarith
  by_cases hq0 : ‖q_h‖ = 0
  · rw [hq0]; exact ⟨norm_nonneg _, mul_nonneg (harmonicGap_nonneg _ _ _ _) (norm_nonneg _)⟩
  have hqpos : 0 < ‖q_h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq0)
  refine ⟨le_of_mul_le_mul_right (by rw [← sq, hq_sq]; exact real_inner_le_norm _ _) hqpos,
    le_of_mul_le_mul_right ?_ hqpos⟩
  have horth_H : ⟪pB - b, projHarmonicL d₀ d₁ hpair.isClosed_snd q_h⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      ((PaperLib.LinearPMap.range d₀).sub_mem hpB (discreteExactSubmodule_le_range d₀ V₀ hb))
      (projHarmonicL_mem d₀ d₁ hpair.isClosed_snd q_h).2
  have hgap := norm_projExactL_le_harmonicGap_of_mem_discreteHarmonic hpair h₀_cl hsub hπ hq_mem
  calc ‖q_h‖ * ‖q_h‖ = ⟪pB - b, q_h - projHarmonicL d₀ d₁ hpair.isClosed_snd q_h⟫_ℝ := by
        rw [inner_sub_right, horth_H, sub_zero, ← sq, hq_sq]
    _ ≤ ‖pB - b‖ * ‖q_h - projHarmonicL d₀ d₁ hpair.isClosed_snd q_h‖ := real_inner_le_norm _ _
    _ ≤ ‖pB - b‖ * (harmonicGap d₀ d₁ hpair.isClosed_snd π₁ * ‖q_h‖) := by
        gcongr; rw [hgap.1]; exact hgap.2
    _ = harmonicGap d₀ d₁ hpair.isClosed_snd π₁ * ‖pB - b‖ * ‖q_h‖ := by ring

/-- Nonconformity control of `projDiscreteHarmonicL` on `u ∈ ℌᗮ` in terms of `P_𝔅 u` and `μ_h`. -/
theorem norm_projDiscreteHarmonicL_nonconformity_le (hpair : IsCochainPair d₀ d₁)
    (h₀_cl : IsClosed (PaperLib.LinearPMap.range d₀ : Set W₁))
    (hsub : IsDiscreteSubcomplex d₀ d₁ V₀ V₁ V₂)
    (hπ : IsBoundedCochainProj d₀ d₁ V₀ V₁ V₂ π₀ π₁ π₂)
    (hB_cl : IsClosed (discreteExactSubmodule d₀ V₀ : Set W₁)) {u : W₁}
    (hu : u ∈ (harmonicSubmodule d₀ d₁)ᗮ) :
    let q_h := projDiscreteHarmonicL d₀ d₁ V₀ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom u
    let pB := projExactL d₀ h₀_cl u
    let μ := harmonicGap d₀ d₁ hpair.isClosed_snd π₁
    (‖q_h‖ ≤ ‖pB - projDiscreteExactL d₀ V₀ hB_cl pB‖ ∧
      ‖pB - projDiscreteExactL d₀ V₀ hB_cl pB‖ ≤ ‖pB - π₁ pB‖ ∧
      ‖pB - π₁ pB‖ ≤ (1 + ‖π₁‖) * bestApproxError V₁ pB) ∧
    (‖q_h‖ ≤ μ * ‖pB - projDiscreteExactL d₀ V₀ hB_cl pB‖ ∧
      μ * ‖pB - projDiscreteExactL d₀ V₀ hB_cl pB‖ ≤ μ * ‖pB - π₁ pB‖ ∧
      μ * ‖pB - π₁ pB‖ ≤ μ * ((1 + ‖π₁‖) * bestApproxError V₁ pB)) := by
  intro q_h pB μ
  have hpH0 : projHarmonicL d₀ d₁ hpair.isClosed_snd u = 0 :=
    projSubspaceL_eq_zero_of_mem_orthogonal
      (isClosed_harmonicSubmodule hpair.isClosed_snd) hu
  have hu_sub : u - pB ∈ d₁.kerᗮ := by
    have hcoc : projCocycleL d₁ hpair.isClosed_snd u = pB := by
      rw [projCocycleL_eq_projExactL_add_projHarmonicL hpair h₀_cl u, hpH0, add_zero]
    rw [← hcoc]; exact sub_projSubspaceL_mem_orthogonal (cocycleSubmodule d₁)
      (isClosed_cocycleSubmodule hpair.isClosed_snd) u
  have hmain := norm_projDiscreteHarmonicL_le_of_mem_range hpair h₀_cl hsub hπ
    (projExactL_mem d₀ h₀_cl u) (projDiscreteExactL_mem d₀ V₀ hB_cl pB) hu_sub
  have h12 : ‖pB - projDiscreteExactL d₀ V₀ hB_cl pB‖ ≤ ‖pB - π₁ pB‖ :=
    norm_sub_projSubspaceL_le _ hB_cl pB
      (hπ.fst.map_range_mem hsub.fst (projExactL_mem d₀ h₀_cl u))
  have h23 : ‖pB - π₁ pB‖ ≤ (1 + ‖π₁‖) * bestApproxError V₁ pB :=
    cea_quasi_optimality hπ.fst.fix_cod pB
  have hμ0 : 0 ≤ μ := harmonicGap_nonneg _ _ _ _
  exact ⟨⟨hmain.1, h12, h23⟩,
    ⟨hmain.2, mul_le_mul_of_nonneg_left h12 hμ0, mul_le_mul_of_nonneg_left h23 hμ0⟩⟩

/-- The Hilbert-space adjoint of `P_{ℌ_h}|_ℌ` is `P_ℌ|_{ℌ_h}`. -/
theorem harmonicProjRestrictL_adjoint (hd₁ : d₁.IsClosed) (hV₁ : IsClosed (V₁ : Set W₁)) :
    have : CompleteSpace (harmonicSubmodule d₀ d₁) := completeSpace_harmonicSubmodule hd₁
    have : CompleteSpace (discreteHarmonicSubmodule d₀ d₁ V₀ V₁) :=
      (isClosed_discreteHarmonicSubmodule hd₁ hV₁).completeSpace_coe
    ContinuousLinearMap.adjoint (harmonicProjRestrictL d₀ d₁ V₀ V₁ hd₁ hV₁) =
      discreteHarmonicProjRestrictL d₀ d₁ V₀ V₁ hd₁ := by
  have : CompleteSpace (harmonicSubmodule d₀ d₁) := completeSpace_harmonicSubmodule hd₁
  have : CompleteSpace (discreteHarmonicSubmodule d₀ d₁ V₀ V₁) :=
    (isClosed_discreteHarmonicSubmodule hd₁ hV₁).completeSpace_coe
  refine ContinuousLinearMap.ext fun q_h ↦ ext_inner_right ℝ fun r ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪(q_h : W₁), projDiscreteHarmonicL d₀ d₁ V₀ V₁ hd₁ hV₁ r.1⟫_ℝ =
    ⟪projHarmonicL d₀ d₁ hd₁ q_h.1, (r : W₁)⟫_ℝ
  have h1 : ⟪(q_h : W₁), r.1 - projDiscreteHarmonicL d₀ d₁ V₀ V₁ hd₁ hV₁ r.1⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal q_h.2 (sub_projSubspaceL_mem_orthogonal _ _ r.1)
  have h2 : ⟪q_h.1 - projHarmonicL d₀ d₁ hd₁ q_h.1, (r : W₁)⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal r.2
      (sub_projSubspaceL_mem_orthogonal (harmonicSubmodule d₀ d₁)
        (isClosed_harmonicSubmodule hd₁) q_h.1)
  rw [inner_sub_right] at h1; rw [inner_sub_left] at h2; linarith

/-- `P_ℌ|_{ℌ_h} : ℌ_h → ℌ` is injective whenever a bounded cochain projection step exists for
`d₀` and `range(d₀)` is closed. -/
theorem discreteHarmonicProjRestrictL_injective (hpair : IsCochainPair d₀ d₁)
    (h₀_cl : IsClosed (PaperLib.LinearPMap.range d₀ : Set W₁))
    (hstep₀ : IsDiscreteSubcomplexStep d₀ V₀ V₁)
    (hπ₀ : IsBoundedCochainProjStep d₀ V₀ V₁ π₀ π₁) :
    Function.Injective (discreteHarmonicProjRestrictL d₀ d₁ V₀ V₁ hpair.isClosed_snd) := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq0 ↦ Subtype.ext ?_
  have hproj0 : projHarmonicL d₀ d₁ hpair.isClosed_snd q.1 = 0 := congrArg Subtype.val hq0
  have hq_ex : q.1 = projExactL d₀ h₀_cl q.1 := by
    have h := sub_projHarmonicL_eq_projExactL_of_mem_discreteHarmonic hpair h₀_cl q.2
    rwa [hproj0, sub_zero] at h
  have hq_rng : q.1 ∈ PaperLib.LinearPMap.range d₀ := by
    rw [hq_ex]; exact projExactL_mem d₀ h₀_cl q.1
  have hq_B : q.1 ∈ discreteExactSubmodule d₀ V₀ := by
    have h1 := hπ₀.map_range_mem hstep₀ hq_rng; rwa [hπ₀.fix_cod q.2.1.2] at h1
  exact inner_self_eq_zero.mp (Submodule.inner_left_of_mem_orthogonal hq_B q.2.2)

/-- When `μ_h < 1`, `P_{ℌ_h}|_ℌ : ℌ ≃L[ℝ] ℌ_h` is a linear homeomorphism. -/
@[expose] def harmonicProjRestrictEquiv (hpair : IsCochainPair d₀ d₁)
    (h₀_cl : IsClosed (PaperLib.LinearPMap.range d₀ : Set W₁))
    (hsub : IsDiscreteSubcomplex d₀ d₁ V₀ V₁ V₂)
    (hπ : IsBoundedCochainProj d₀ d₁ V₀ V₁ V₂ π₀ π₁ π₂)
    (hμ : harmonicGap d₀ d₁ hpair.isClosed_snd π₁ < 1) :
    harmonicSubmodule d₀ d₁ ≃L[ℝ] discreteHarmonicSubmodule d₀ d₁ V₀ V₁ :=
  have : CompleteSpace (harmonicSubmodule d₀ d₁) :=
    completeSpace_harmonicSubmodule hpair.isClosed_snd
  have : CompleteSpace (discreteHarmonicSubmodule d₀ d₁ V₀ V₁) :=
    (isClosed_discreteHarmonicSubmodule hpair.isClosed_snd hsub.snd.isClosed_dom).completeSpace_coe
  let T := harmonicProjRestrictL d₀ d₁ V₀ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom
  have hc : 0 < 1 - harmonicGap d₀ d₁ hpair.isClosed_snd π₁ ^ 2 := by
    have h0 := harmonicGap_nonneg d₀ d₁ hpair.isClosed_snd π₁; nlinarith
  let s := Real.sqrt (1 - harmonicGap d₀ d₁ hpair.isClosed_snd π₁ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr hc
  have hlow : ∀ r : harmonicSubmodule d₀ d₁, s * ‖r‖ ≤ ‖T r‖ := fun r ↦ by
    refine (sq_le_sq₀ (mul_nonneg hs.le (norm_nonneg r)) (norm_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt hc.le]
    have hpyth : ‖(r : W₁)‖ ^ 2 = ‖(T r : W₁)‖ ^ 2 + ‖(r : W₁) - (T r : W₁)‖ ^ 2 := by
      have horth : ⟪(T r : W₁), (r : W₁) - (T r : W₁)⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (T r).2
          (sub_projSubspaceL_mem_orthogonal (discreteHarmonicSubmodule d₀ d₁ V₀ V₁)
            (isClosed_discreteHarmonicSubmodule hpair.isClosed_snd hsub.snd.isClosed_dom) r.1)
      conv_lhs => rw [show (r : W₁) = (T r : W₁) + ((r : W₁) - (T r : W₁)) by abel,
        norm_add_sq_real, horth]
      ring
    have hdiff := norm_sub_projDiscreteHarmonicL_le hpair hsub hπ r.2
    have hsq := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (harmonicGap_nonneg _ _ _ _) (norm_nonneg _))).mpr (hdiff.1.trans hdiff.2)
    rw [mul_pow] at hsq; change ‖(r : W₁) - (T r : W₁)‖ ^ 2 ≤ _ at hsq
    change (1 - harmonicGap d₀ d₁ hpair.isClosed_snd π₁ ^ 2) * ‖(r : W₁)‖ ^ 2 ≤ ‖(T r : W₁)‖ ^ 2
    nlinarith
  have hinj : LinearMap.ker T.toLinearMap = ⊥ := (Submodule.eq_bot_iff _).mpr fun r hr ↦ by
    have h0 := hlow r; have hTr : T r = 0 := hr; rw [hTr, norm_zero] at h0
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 hs) (norm_nonneg r))
  have hcl : IsClosed (T.range : Set (discreteHarmonicSubmodule d₀ d₁ V₀ V₁)) := by
    rw [← isSeqClosed_iff_isClosed]; intro u y hu hy
    choose r hr using fun n ↦ LinearMap.mem_range.mp (hu n)
    have hr' : ∀ n, T (r n) = u n := hr
    have hcauchy : CauchySeq r := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (s * ε) (mul_pos hs hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      have h1 := hlow (r m - r n); rw [map_sub, hr' m, hr' n] at h1
      exact (mul_lt_mul_iff_right₀ hs).mp
        (h1.trans_lt (by simpa only [dist_eq_norm] using hN m hm n hn))
    obtain ⟨r₀, hr₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hlim : Filter.Tendsto (fun n ↦ T (r n)) Filter.atTop (nhds (T r₀)) :=
      (T.continuous.tendsto r₀).comp hr₀
    simp_rw [hr'] at hlim; exact ⟨r₀, tendsto_nhds_unique hlim hy⟩
  have hsurj : LinearMap.range T.toLinearMap = ⊤ := by
    have : CompleteSpace T.range := hcl.completeSpace_coe
    rw [← T.range.orthogonal_eq_bot_iff]
    refine (Submodule.eq_bot_iff _).mpr fun q hq ↦ ?_
    have hadj0 : ContinuousLinearMap.adjoint T q = 0 := ext_inner_right ℝ fun r ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, real_inner_comm]
      exact (Submodule.mem_orthogonal _ q).mp hq (T r) ⟨r, rfl⟩
    rw [harmonicProjRestrictL_adjoint hpair.isClosed_snd hsub.snd.isClosed_dom] at hadj0
    exact (injective_iff_map_eq_zero _).mp
      (discreteHarmonicProjRestrictL_injective hpair h₀_cl hsub.fst hπ.fst) q hadj0
  ContinuousLinearEquiv.ofBijective T hinj hsurj

/-- When `μ_h < 1`, `P_ℌ|_{ℌ_h} : ℌ_h ≃L[ℝ] ℌ` is a linear homeomorphism. -/
@[expose] def discreteHarmonicProjRestrictEquiv (hpair : IsCochainPair d₀ d₁)
    (h₀_cl : IsClosed (PaperLib.LinearPMap.range d₀ : Set W₁))
    (hsub : IsDiscreteSubcomplex d₀ d₁ V₀ V₁ V₂)
    (hπ : IsBoundedCochainProj d₀ d₁ V₀ V₁ V₂ π₀ π₁ π₂)
    (hμ : harmonicGap d₀ d₁ hpair.isClosed_snd π₁ < 1) :
    discreteHarmonicSubmodule d₀ d₁ V₀ V₁ ≃L[ℝ] harmonicSubmodule d₀ d₁ :=
  have : CompleteSpace (harmonicSubmodule d₀ d₁) :=
    completeSpace_harmonicSubmodule hpair.isClosed_snd
  have : CompleteSpace (discreteHarmonicSubmodule d₀ d₁ V₀ V₁) :=
    (isClosed_discreteHarmonicSubmodule hpair.isClosed_snd hsub.snd.isClosed_dom).completeSpace_coe
  let e := harmonicProjRestrictEquiv hpair h₀_cl hsub hπ hμ
  have he_adj : discreteHarmonicProjRestrictL d₀ d₁ V₀ V₁ hpair.isClosed_snd =
      ContinuousLinearMap.adjoint e.toContinuousLinearMap :=
    (harmonicProjRestrictL_adjoint hpair.isClosed_snd hsub.snd.isClosed_dom).symm
  ContinuousLinearEquiv.equivOfInverse
    (discreteHarmonicProjRestrictL d₀ d₁ V₀ V₁ hpair.isClosed_snd)
    (ContinuousLinearMap.adjoint e.symm.toContinuousLinearMap)
    (fun q ↦ ext_inner_right ℝ fun q' ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, he_adj, ContinuousLinearMap.adjoint_inner_left]
      exact congrArg (fun x ↦ ⟪q, x⟫_ℝ) (e.apply_symm_apply q'))
    (fun r ↦ ext_inner_right ℝ fun r' ↦ by
      rw [he_adj, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      exact congrArg (fun x ↦ ⟪r, x⟫_ℝ) (e.symm_apply_apply r'))

/-- When `μ_h < 1`, discrete and continuous harmonic spaces have equal `finrank`. -/
theorem finrank_discreteHarmonicSubmodule_eq (hpair : IsCochainPair d₀ d₁)
    (h₀_cl : IsClosed (PaperLib.LinearPMap.range d₀ : Set W₁))
    (hsub : IsDiscreteSubcomplex d₀ d₁ V₀ V₁ V₂)
    (hπ : IsBoundedCochainProj d₀ d₁ V₀ V₁ V₂ π₀ π₁ π₂)
    (hμ : harmonicGap d₀ d₁ hpair.isClosed_snd π₁ < 1) :
    Module.finrank ℝ (discreteHarmonicSubmodule d₀ d₁ V₀ V₁) =
      Module.finrank ℝ (harmonicSubmodule d₀ d₁) :=
  (discreteHarmonicProjRestrictEquiv hpair h₀_cl hsub hπ hμ).toLinearEquiv.finrank_eq
end HarmonicGapTheorems
end HarmonicGap

section MixedHodgeError
variable {W₀ W₁ W₂ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
  {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
  {V₀ : Submodule ℝ W₀} {V₁ : Submodule ℝ W₁} {V₂ : Submodule ℝ W₂}
  {π₀ : W₀ →L[ℝ] W₀} {π₁ : W₁ →L[ℝ] W₁} {π₂ : W₂ →L[ℝ] W₂}

/-- The harmonic component of the discrete mixed Hodge–Laplacian solution for right-hand side
`P_{V₁} f` equals `projDiscreteHarmonicL ... f`. -/
theorem discrete_hodgeLaplacianSol_harmonic_eq [CompleteSpace W₀] [CompleteSpace W₂]
    {c₀ c₁ : ℝ} (hpair : IsCochainPair d₀ d₁) (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) (hsub : IsDiscreteSubcomplex d₀ d₁ V₀ V₁ V₂)
    (hπ : IsBoundedCochainProj d₀ d₁ V₀ V₁ V₂ π₀ π₁ π₂) (f : W₁) :
    have : CompleteSpace V₀ := hsub.fst.isClosed_dom.completeSpace_coe
    have : CompleteSpace V₁ := hsub.snd.isClosed_dom.completeSpace_coe
    have : CompleteSpace V₂ := hsub.snd.isClosed_cod.completeSpace_coe
    let x_h := hodgeLaplacianSol (isCochainPair_discreteDiff hpair hsub)
      (discreteDiff_hasPoincareBound hpair.isClosed_fst hp₀ hsub.fst hπ.fst)
      (discreteDiff_hasPoincareBound hpair.isClosed_snd hp₁ hsub.snd hπ.snd)
      ⟨projSubspaceL V₁ hsub.snd.isClosed_dom f, projSubspaceL_mem V₁ hsub.snd.isClosed_dom f⟩
    ((x_h.snd.snd : V₁) : W₁) =
      projDiscreteHarmonicL d₀ d₁ V₀ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom f := by
  intro hC0 hC1 hC2 x_h
  have : CompleteSpace (discreteHarmonicSubmodule d₀ d₁ V₀ V₁) :=
    (isClosed_discreteHarmonicSubmodule hpair.isClosed_snd hsub.snd.isClosed_dom).completeSpace_coe
  let f_V : V₁ :=
    ⟨projSubspaceL V₁ hsub.snd.isClosed_dom f, projSubspaceL_mem V₁ hsub.snd.isClosed_dom f⟩
  have hx_harm : (x_h.snd.snd : V₁) =
      projHarmonicL (discreteDiff hpair.isClosed_fst hsub.fst)
        (discreteDiff hpair.isClosed_snd hsub.snd)
        (isClosed_discreteDiff hpair.isClosed_snd hsub.snd) f_V :=
    hodgeLaplacianSol_harmonic_eq_projHarmonicL _ _ _ f_V
  have hmem : ((x_h.snd.snd : V₁) : W₁) ∈ discreteHarmonicSubmodule d₀ d₁ V₀ V₁ := by
    rw [discreteHarmonicSubmodule_eq_map hpair.isClosed_fst hpair.isClosed_snd hsub]
    exact ⟨x_h.snd.snd.1, x_h.snd.snd.2, rfl⟩
  refine (Submodule.eq_starProjection_of_mem_orthogonal hmem
    ((Submodule.mem_orthogonal' _ _).mpr fun q hq ↦ ?_)).symm
  rw [show f - ((x_h.snd.snd : V₁) : W₁) =
      (f - (f_V : W₁)) + ((f_V : W₁) - ((x_h.snd.snd : V₁) : W₁)) by abel, inner_add_left]
  have h1 : ⟪f - (f_V : W₁), q⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hq.1.2 (sub_projSubspaceL_mem_orthogonal V₁ _ f)
  have h2 : ⟪(f_V : W₁) - ((x_h.snd.snd : V₁) : W₁), q⟫_ℝ = 0 := by
    rw [discreteHarmonicSubmodule_eq_map hpair.isClosed_fst hpair.isClosed_snd hsub,
      Submodule.mem_map] at hq
    obtain ⟨qV, hqV, rfl⟩ := hq
    change ⟪f_V - (x_h.snd.snd : V₁), qV⟫_ℝ = 0; rw [hx_harm]
    exact Submodule.inner_left_of_mem_orthogonal hqV
      (sub_projSubspaceL_mem_orthogonal
        (harmonicSubmodule (discreteDiff hpair.isClosed_fst hsub.fst)
          (discreteDiff hpair.isClosed_snd hsub.snd))
        (isClosed_harmonicSubmodule (isClosed_discreteDiff _ _)) f_V)
  rw [h1, h2, add_zero]

/-- **Mixed Hodge–Laplacian harmonic error estimate**: quantitative bound on `‖p - p_h‖` in terms
of `π₁`, `μ_h`, and best-approximation errors in `V₁`. -/
theorem mixed_hodgeLaplacian_harmonic_error [CompleteSpace W₀] [CompleteSpace W₂]
    {c₀ c₁ : ℝ} (hpair : IsCochainPair d₀ d₁) (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) (hsub : IsDiscreteSubcomplex d₀ d₁ V₀ V₁ V₂)
    (hπ : IsBoundedCochainProj d₀ d₁ V₀ V₁ V₂ π₀ π₁ π₂) (f : W₁) :
    have : CompleteSpace V₀ := hsub.fst.isClosed_dom.completeSpace_coe
    have : CompleteSpace V₁ := hsub.snd.isClosed_dom.completeSpace_coe
    have : CompleteSpace V₂ := hsub.snd.isClosed_cod.completeSpace_coe
    let x := hodgeLaplacianSol hpair hp₀ hp₁ f
    let x_h := hodgeLaplacianSol (isCochainPair_discreteDiff hpair hsub)
      (discreteDiff_hasPoincareBound hpair.isClosed_fst hp₀ hsub.fst hπ.fst)
      (discreteDiff_hasPoincareBound hpair.isClosed_snd hp₁ hsub.snd hπ.snd)
      ⟨projSubspaceL V₁ hsub.snd.isClosed_dom f, projSubspaceL_mem V₁ hsub.snd.isClosed_dom f⟩
    let μ := harmonicGap d₀ d₁ hpair.isClosed_snd π₁
    (x.snd.snd : W₁) = projHarmonicL d₀ d₁ hpair.isClosed_snd f ∧
    ((x_h.snd.snd : V₁) : W₁) =
      projDiscreteHarmonicL d₀ d₁ V₀ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom f ∧
    graphApplyL d₀ x.fst = projExactL d₀ (hp₀.isClosed_range hpair.isClosed_fst) f ∧
    ‖(x.snd.snd : W₁) - ((x_h.snd.snd : V₁) : W₁)‖ ≤
      ‖(x.snd.snd : W₁) - π₁ (x.snd.snd : W₁)‖ +
        μ * ‖graphApplyL d₀ x.fst - π₁ (graphApplyL d₀ x.fst)‖ ∧
    ‖(x.snd.snd : W₁) - π₁ (x.snd.snd : W₁)‖ +
        μ * ‖graphApplyL d₀ x.fst - π₁ (graphApplyL d₀ x.fst)‖ ≤
      (1 + ‖π₁‖) * (bestApproxError V₁ (x.snd.snd : W₁) +
        μ * bestApproxError V₁ (graphApplyL d₀ x.fst)) := by
  intro hC0 hC1 hC2 x x_h μ
  have h₀_cl := hp₀.isClosed_range hpair.isClosed_fst
  have h₁_cl := hp₁.isClosed_range hpair.isClosed_snd
  have hp_eq := hodgeLaplacianSol_harmonic_eq_projHarmonicL hpair hp₀ hp₁ f
  have hph_eq := discrete_hodgeLaplacianSol_harmonic_eq hpair hp₀ hp₁ hsub hπ f
  have hdσ_eq := hodgeLaplacianSol_graphApplyL_eq_projExactL hpair hp₀ hp₁ f
  let P_Hh := projDiscreteHarmonicL d₀ d₁ V₀ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom
  have hce0 : P_Hh (projCoexactL d₁ hpair.isClosed_snd hpair.dense_snd h₁_cl f) = 0 := by
    have hle : discreteHarmonicSubmodule d₀ d₁ V₀ V₁ ≤ d₁.ker := fun _ hq ↦ hq.1.1
    refine projSubspaceL_eq_zero_of_mem_orthogonal
      (isClosed_discreteHarmonicSubmodule hpair.isClosed_snd hsub.snd.isClosed_dom)
      (Submodule.orthogonal_le hle ?_)
    rw [LinearPMap.ker_eq_orthogonal_range_adjoint hpair.isClosed_snd hpair.dense_snd]
    exact Submodule.le_orthogonal_orthogonal _ (projCoexactL_mem _ _ _ _ f)
  have hph_split : P_Hh f = P_Hh (graphApplyL d₀ x.fst) + P_Hh (x.snd.snd : W₁) := by
    conv_lhs => rw [eq_projExactL_add_projHarmonicL_add_projCoexactL hpair h₀_cl h₁_cl f]
    rw [map_add, map_add, hce0, add_zero, ← hdσ_eq, ← hp_eq]
  have hterm2 : ‖P_Hh (graphApplyL d₀ x.fst)‖ ≤
      μ * ‖graphApplyL d₀ x.fst - π₁ (graphApplyL d₀ x.fst)‖ :=
    (norm_projDiscreteHarmonicL_le_of_mem_range hpair h₀_cl hsub hπ
      (hdσ_eq ▸ projExactL_mem d₀ h₀_cl f)
      (hπ.fst.map_range_mem hsub.fst (hdσ_eq ▸ projExactL_mem d₀ h₀_cl f))
      (by rw [sub_self]; exact Submodule.zero_mem _)).2
  have herr1 : ‖(x.snd.snd : W₁) - ((x_h.snd.snd : V₁) : W₁)‖ ≤
      ‖(x.snd.snd : W₁) - π₁ (x.snd.snd : W₁)‖ +
        μ * ‖graphApplyL d₀ x.fst - π₁ (graphApplyL d₀ x.fst)‖ := by
    rw [hph_eq, hph_split,
      show (x.snd.snd : W₁) - (P_Hh (graphApplyL d₀ x.fst) + P_Hh (x.snd.snd : W₁)) =
        ((x.snd.snd : W₁) - P_Hh (x.snd.snd : W₁)) - P_Hh (graphApplyL d₀ x.fst) by abel]
    exact (norm_sub_le _ _).trans (add_le_add
      (norm_sub_projDiscreteHarmonicL_le hpair hsub hπ x.snd.snd.2).1 hterm2)
  have herr2 : ‖(x.snd.snd : W₁) - π₁ (x.snd.snd : W₁)‖ +
        μ * ‖graphApplyL d₀ x.fst - π₁ (graphApplyL d₀ x.fst)‖ ≤
      (1 + ‖π₁‖) * (bestApproxError V₁ (x.snd.snd : W₁) +
        μ * bestApproxError V₁ (graphApplyL d₀ x.fst)) := by
    have hc1 := cea_quasi_optimality hπ.fst.fix_cod (x.snd.snd : W₁)
    have hc2 := cea_quasi_optimality hπ.fst.fix_cod (graphApplyL d₀ x.fst)
    have hμ0 : 0 ≤ μ := harmonicGap_nonneg _ _ _ _; nlinarith
  exact ⟨hp_eq, hph_eq, hdσ_eq, herr1, herr2⟩

/-- Specialization of the mixed Hodge–Laplacian harmonic error bound when `f ∈ ℌᗮ`. -/
theorem mixed_hodgeLaplacian_harmonic_error_of_mem_orthogonal [CompleteSpace W₀] [CompleteSpace W₂]
    {c₀ c₁ : ℝ} (hpair : IsCochainPair d₀ d₁) (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) (hsub : IsDiscreteSubcomplex d₀ d₁ V₀ V₁ V₂)
    (hπ : IsBoundedCochainProj d₀ d₁ V₀ V₁ V₂ π₀ π₁ π₂) {f : W₁}
    (hf : f ∈ (harmonicSubmodule d₀ d₁)ᗮ) :
    ((hodgeLaplacianSol hpair hp₀ hp₁ f).snd.snd : W₁) = 0 ∧
      ‖projDiscreteHarmonicL d₀ d₁ V₀ V₁ hpair.isClosed_snd hsub.snd.isClosed_dom f‖ ≤
        harmonicGap d₀ d₁ hpair.isClosed_snd π₁ *
          ‖projExactL d₀ (hp₀.isClosed_range hpair.isClosed_fst) f‖ ∧
      harmonicGap d₀ d₁ hpair.isClosed_snd π₁ *
          ‖projExactL d₀ (hp₀.isClosed_range hpair.isClosed_fst) f‖ ≤
        harmonicGap d₀ d₁ hpair.isClosed_snd π₁ * ‖f‖ := by
  have h₀_cl := hp₀.isClosed_range hpair.isClosed_fst
  have hpH0 : projHarmonicL d₀ d₁ hpair.isClosed_snd f = 0 :=
    projSubspaceL_eq_zero_of_mem_orthogonal
      (isClosed_harmonicSubmodule hpair.isClosed_snd) hf
  have hp0 : ((hodgeLaplacianSol hpair hp₀ hp₁ f).snd.snd : W₁) = 0 := by
    rw [hodgeLaplacianSol_harmonic_eq_projHarmonicL hpair hp₀ hp₁ f]; exact hpH0
  have hf_sub : f - projExactL d₀ h₀_cl f ∈ d₁.kerᗮ := by
    have hcoc : projCocycleL d₁ hpair.isClosed_snd f = projExactL d₀ h₀_cl f := by
      rw [projCocycleL_eq_projExactL_add_projHarmonicL hpair h₀_cl f, hpH0, add_zero]
    rw [← hcoc]; exact sub_projSubspaceL_mem_orthogonal (cocycleSubmodule d₁)
      (isClosed_cocycleSubmodule hpair.isClosed_snd) f
  have hq_le := (norm_projDiscreteHarmonicL_le_of_mem_range hpair h₀_cl hsub hπ
    (projExactL_mem d₀ h₀_cl f) (Submodule.zero_mem _) hf_sub).2
  rw [sub_zero] at hq_le
  exact ⟨hp0, hq_le, mul_le_mul_of_nonneg_left (norm_projSubspaceL_le (exactSubmodule d₀) h₀_cl f)
    (harmonicGap_nonneg _ _ _ _)⟩
end MixedHodgeError

/-! ### 7. Domain-Authentic `[Nontrivial]` Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/
section Witnesses
private lemma isClosed_coordProjDiffWitness (i : Fin 2) : (coordProjDiffWitness i).IsClosed :=
  isClosed_toClosedLinearPMap _

private lemma coordProjDiffWitness_eval (i : Fin 2) (x : (coordProjDiffWitness i).domain)
    (j : Fin 2) :
    (coordProjDiffWitness i x) j = if j = i then (x : EuclideanSpace ℝ (Fin 2)) i else 0 := by
  change (((x : EuclideanSpace ℝ (Fin 2)) i) • EuclideanSpace.single i (1 : ℝ)) j = _
  simp [PiLp.single_apply, eq_comm]

private def coordProjL (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single i (1 : ℝ))

private lemma coordProjL_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    coordProjL i x j = if j = i then x i else 0 := by
  change ((x i) • EuclideanSpace.single i (1 : ℝ)) j = _; simp [PiLp.single_apply, eq_comm]

private lemma mem_span_single_iff (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ Submodule.span ℝ ({EuclideanSpace.single i (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ∀ j : Fin 2, j ≠ i → x j = 0 := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ j hj ↦ hc ▸ by simp [hj.symm], fun h ↦ ⟨x i, ?_⟩⟩
  ext j; by_cases hji : j = i; · subst hji; simp
  · simp [hji, h j hji]

private lemma coordProjL_range_le (i : Fin 2) :
    (coordProjL i).range ≤
      Submodule.span ℝ ({EuclideanSpace.single i (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rintro _ ⟨x, rfl⟩; change coordProjL i x ∈ _
  exact (mem_span_single_iff i _).mpr fun j hj ↦ by rw [coordProjL_apply]; simp [hj]

private lemma coordProjL_fix (i : Fin 2) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ Submodule.span ℝ ({EuclideanSpace.single i (1 : ℝ)} :
      Set (EuclideanSpace ℝ (Fin 2)))) : coordProjL i v = v := by
  ext j; rw [coordProjL_apply]; by_cases hj : j = i; · subst hj; simp
  · simp [hj, (mem_span_single_iff i v).mp hv j hj]

private lemma nontrivial_span_single (i : Fin 2) :
    Nontrivial (Submodule.span ℝ
      ({EuclideanSpace.single i (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨⟨⟨EuclideanSpace.single i 1, Submodule.subset_span rfl⟩, 0, fun h ↦ by
    have h0 := congrArg (fun z : Submodule.span ℝ
      ({EuclideanSpace.single i (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) ↦
      (z : EuclideanSpace ℝ (Fin 2)) i) h; simp at h0⟩⟩

private lemma zeroHarmonic_mem_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (harmonicSubmodule (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))))
        (coordProjDiffWitness 1) ↔ x 1 = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx1 ↦ ⟨LinearPMap.mem_ker_iff.mpr ⟨⟨x, trivial⟩, rfl, by
      ext j; rw [coordProjDiffWitness_eval]; fin_cases j <;> simp [hx1]⟩, fun _ hy ↦ by
      obtain ⟨z, rfl⟩ := PaperLib.LinearPMap.mem_range.mp hy
      rw [show toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) z =
        0 from rfl, inner_zero_left]⟩⟩
  have h1 := LinearPMap.coe_mem_ker_iff (x := ⟨x, trivial⟩) |>.mp hx.1
  simpa [coordProjDiffWitness_eval] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h1

private lemma finrank_zeroHarmonic :
    Module.finrank ℝ ((harmonicSubmodule (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))))
        (coordProjDiffWitness 1)) = 1 := by
  let H := (harmonicSubmodule (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2)))) (coordProjDiffWitness 1)
  let e : H ≃ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (x : EuclideanSpace ℝ (Fin 2)) 0, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨EuclideanSpace.single 0 c, (zeroHarmonic_mem_iff _).mpr (by simp)⟩
      left_inv := fun x ↦ Subtype.ext <| by
        have hx1 := (zeroHarmonic_mem_iff x.1).mp x.2; ext j; fin_cases j <;> simp [hx1]
      right_inv := fun _ ↦ by simp }
  rw [e.finrank_eq, Module.finrank_self]

/-- Zero harmonic-gap witness (`μ_h = 0`, `finrank ℌ_h = 1`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem harmonicSubcomplexZeroGapWitness :
    ∃ (V₀ V₁ V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (π₀ π₁ π₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsDiscreteSubcomplex (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))) (coordProjDiffWitness 1) V₀ V₁ V₂ ∧
      IsBoundedCochainProj (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))) (coordProjDiffWitness 1)
        V₀ V₁ V₂ π₀ π₁ π₂ ∧
      harmonicGap (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))) (coordProjDiffWitness 1)
        exactCochainWitness.1.isClosed_snd π₁ = 0 ∧
      Module.finrank ℝ (discreteHarmonicSubmodule
        (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
        (coordProjDiffWitness 1) V₀ V₁) = 1 ∧
      Nontrivial V₀ ∧ Nontrivial V₁ ∧ Nontrivial V₂ := by
  let V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {EuclideanSpace.single 0 1}
  let V₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊤
  let V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {EuclideanSpace.single 1 1}
  let π₀ := coordProjL 0; let π₁ := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let π₂ := coordProjL 1
  have hsub : IsDiscreteSubcomplex (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))) (coordProjDiffWitness 1) V₀ V₁ V₂ :=
    ⟨⟨V₀.isClosed_of_finiteDimensional, isClosed_univ, le_top, fun _ _ ↦ trivial⟩,
     ⟨isClosed_univ, V₂.isClosed_of_finiteDimensional, le_top, fun _ _ ↦
        (mem_span_single_iff 1 _).mpr fun j hj ↦ by rw [coordProjDiffWitness_eval]; simp [hj]⟩⟩
  have hπ : IsBoundedCochainProj (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))) (coordProjDiffWitness 1) V₀ V₁ V₂ π₀ π₁ π₂ :=
    ⟨⟨coordProjL_range_le 0, coordProjL_fix 0, le_top, fun _ ↦ rfl, fun _ _ ↦ rfl⟩,
     ⟨le_top, fun _ ↦ rfl, coordProjL_range_le 1, coordProjL_fix 1, fun u _ ↦ by
        ext j; rw [coordProjDiffWitness_eval, coordProjL_apply, coordProjDiffWitness_eval]
        fin_cases j <;> simp [π₁]⟩⟩
  have hgap : harmonicGap (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))) (coordProjDiffWitness 1)
      exactCochainWitness.1.isClosed_snd π₁ = 0 := by
    rw [harmonicGap_def, show ContinuousLinearMap.id ℝ _ - π₁ = 0 from sub_self _,
      ContinuousLinearMap.zero_comp, norm_zero]
  have hHh : discreteHarmonicSubmodule (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))) (coordProjDiffWitness 1) V₀ V₁ =
      (harmonicSubmodule (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))))
          (coordProjDiffWitness 1) := by
    ext x; rw [discreteHarmonicSubmodule_def, Submodule.mem_inf, discreteCocycleSubmodule_def,
      Submodule.mem_inf, zeroHarmonic_mem_iff]
    refine ⟨fun ⟨⟨hxk, _⟩, _⟩ ↦ ?_, fun hx1 ↦ ⟨⟨LinearPMap.mem_ker_iff.mpr ⟨⟨x, trivial⟩, rfl, by
        ext j; rw [coordProjDiffWitness_eval]; fin_cases j <;> simp [hx1]⟩, trivial⟩,
      fun _ hy ↦ by
        obtain ⟨z, _, rfl⟩ := mem_discreteExactSubmodule.mp hy
        rw [show (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin 2))) z = 0 from rfl, inner_zero_left]⟩⟩
    have h1 := LinearPMap.coe_mem_ker_iff (x := ⟨x, trivial⟩) |>.mp hxk
    simpa [coordProjDiffWitness_eval] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h1
  have hnt1 : Nontrivial V₁ := ⟨⟨⟨EuclideanSpace.single 0 1, trivial⟩, 0, fun h ↦ by
    have h0 := congrArg (fun z : V₁ ↦ (z : EuclideanSpace ℝ (Fin 2)) 0) h; simp at h0⟩⟩
  exact ⟨V₀, V₁, V₂, π₀, π₁, π₂, hsub, hπ, hgap, by rw [hHh]; exact finrank_zeroHarmonic,
    nontrivial_span_single 0, hnt1, nontrivial_span_single 1⟩

/-- Sharp unit harmonic-gap witness (`μ_h = 1`, `finrank ℌ = 1`, `finrank ℌ_h = 0`) on
`EuclideanSpace ℝ (Fin 2)`, showing the strict threshold `μ_h < 1` cannot be relaxed. -/
theorem harmonicSubcomplexUnitGapWitness :
    ∃ (V₀ V₁ V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (π₀ π₁ π₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsDiscreteSubcomplex (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))) (coordProjDiffWitness 1) V₀ V₁ V₂ ∧
      IsBoundedCochainProj (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))) (coordProjDiffWitness 1)
        V₀ V₁ V₂ π₀ π₁ π₂ ∧
      harmonicGap (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))) (coordProjDiffWitness 1)
        exactCochainWitness.1.isClosed_snd π₁ = 1 ∧
      Module.finrank ℝ ((harmonicSubmodule (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))))
          (coordProjDiffWitness 1)) = 1 ∧
      Module.finrank ℝ (discreteHarmonicSubmodule
        (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
        (coordProjDiffWitness 1) V₀ V₁) = 0 ∧
      Nontrivial V₁ := by
  let V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊥
  let V₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {EuclideanSpace.single 1 1}
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 0; let π₁ := coordProjL 1
  have hsub : IsDiscreteSubcomplex (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))) (coordProjDiffWitness 1) V₀ V₁ V₁ :=
    ⟨⟨V₀.isClosed_of_finiteDimensional, V₁.isClosed_of_finiteDimensional, le_top,
        fun _ _ ↦ V₁.zero_mem⟩,
     ⟨V₁.isClosed_of_finiteDimensional, V₁.isClosed_of_finiteDimensional, le_top, fun _ _ ↦
        (mem_span_single_iff 1 _).mpr fun j hj ↦ by rw [coordProjDiffWitness_eval]; simp [hj]⟩⟩
  have hπ : IsBoundedCochainProj (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))) (coordProjDiffWitness 1) V₀ V₁ V₁ π₀ π₁ π₁ :=
    ⟨⟨by rintro _ ⟨x, rfl⟩; exact Submodule.zero_mem _,
      fun hv ↦ by rw [(Submodule.mem_bot ℝ).mp hv, map_zero],
      coordProjL_range_le 1, coordProjL_fix 1, fun _ _ ↦ (map_zero π₁).symm⟩,
     ⟨coordProjL_range_le 1, coordProjL_fix 1, coordProjL_range_le 1, coordProjL_fix 1, fun u _ ↦ by
        ext j; rw [coordProjDiffWitness_eval, coordProjL_apply, coordProjL_apply,
          coordProjDiffWitness_eval]⟩⟩
  have hgap : harmonicGap (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))) (coordProjDiffWitness 1)
      exactCochainWitness.1.isClosed_snd π₁ = 1 := by
    rw [harmonicGap_def]; refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_; rw [one_mul]
      let r := projHarmonicL (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))) (coordProjDiffWitness 1)
        exactCochainWitness.1.isClosed_snd x
      have hr1 : r 1 = 0 := (zeroHarmonic_mem_iff r).mp (projHarmonicL_mem _ _ _ x)
      have hπr0 : π₁ r = 0 := by ext j; rw [coordProjL_apply]; fin_cases j <;> simp [hr1]
      change ‖r - π₁ r‖ ≤ ‖x‖; rw [hπr0, sub_zero]
      exact norm_projSubspaceL_le _
        (isClosed_harmonicSubmodule exactCochainWitness.1.isClosed_snd) x
    · have hle := norm_sub_apply_le_harmonicGap (π₁ := π₁)
        exactCochainWitness.1.isClosed_snd
        ((zeroHarmonic_mem_iff (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).mpr (by simp))
      have hπe0 : π₁ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := by
        ext j; rw [coordProjL_apply]; fin_cases j <;> simp
      rw [hπe0, sub_zero, PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one] at hle; exact hle
  have hHh_bot : discreteHarmonicSubmodule (toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))) (coordProjDiffWitness 1) V₀ V₁ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
    have hx0 : x 0 = 0 := (mem_span_single_iff 1 x).mp hx.1.2 0 (by decide)
    have hx1 : x 1 = 0 := by
      have h1 := LinearPMap.coe_mem_ker_iff (x := ⟨x, trivial⟩) |>.mp hx.1.1
      simpa [coordProjDiffWitness_eval] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h1
    ext j; fin_cases j <;> simp [hx0, hx1]
  exact ⟨V₀, V₁, V₁, π₀, π₁, π₁, hsub, hπ, hgap, finrank_zeroHarmonic,
    by rw [hHh_bot, finrank_bot], nontrivial_span_single 1⟩

/-- Negative subcomplex witness: `(ℝ e₀, ℝ e₁)` fails `d(V₀) ⊆ V₁` for `coordProjDiffWitness 0`. -/
theorem nonSubcomplexStepWitness :
    ¬ IsDiscreteSubcomplexStep (coordProjDiffWitness 0)
      (Submodule.span ℝ ({EuclideanSpace.single 0 (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))))
      (Submodule.span ℝ ({EuclideanSpace.single 1 (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2)))) :=
  fun hstep ↦ by
    have h0 := (mem_span_single_iff 1 _).mp
      (hstep.apply_mem (Submodule.subset_span (Set.mem_singleton _)) trivial) 0 (by decide)
    rw [coordProjDiffWitness_eval] at h0; simp at h0

/-- Negative cochain-projection witness: projections onto `ℝ e₀` that fail to commute with `id`. -/
theorem nonCochainProjStepWitness :
    ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (π₀ π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsDiscreteSubcomplexStep (toClosedLinearPMap (ContinuousLinearMap.id ℝ
        (EuclideanSpace ℝ (Fin 2)))) V V ∧
      π₀.range ≤ V ∧ (∀ {v : EuclideanSpace ℝ (Fin 2)}, v ∈ V → π₀ v = v) ∧
      π₁.range ≤ V ∧ (∀ {v : EuclideanSpace ℝ (Fin 2)}, v ∈ V → π₁ v = v) ∧
      ¬ IsBoundedCochainProjStep (toClosedLinearPMap (ContinuousLinearMap.id ℝ
        (EuclideanSpace ℝ (Fin 2)))) V V π₀ π₁ := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {EuclideanSpace.single 0 1}
  let π₀ := coordProjL 0
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.single 0 (1 : ℝ))
  have hstep : IsDiscreteSubcomplexStep (toClosedLinearPMap (ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ (Fin 2)))) V V :=
    ⟨V.isClosed_of_finiteDimensional, V.isClosed_of_finiteDimensional, le_top, fun hv _ ↦ hv⟩
  have hπ1_rng : π₁.range ≤ V := by
    rintro _ ⟨x, rfl⟩
    exact (mem_span_single_iff 0 _).mpr fun j hj ↦ by
      change ((x 0 + x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) j = 0; simp [hj.symm]
  have hπ1_fix : ∀ {v : EuclideanSpace ℝ (Fin 2)}, v ∈ V → π₁ v = v := fun {v} hv ↦ by
    have hv1 : v 1 = 0 := (mem_span_single_iff 0 v).mp hv 1 (by decide)
    ext j; change ((v 0 + v 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) j = v j
    fin_cases j <;> simp [hv1]
  refine ⟨V, π₀, π₁, hstep, coordProjL_range_le 0, coordProjL_fix 0, hπ1_rng, hπ1_fix,
    fun hcomm ↦ ?_⟩
  have heq := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
    (hcomm.commute ⟨EuclideanSpace.single 1 1, trivial⟩ trivial)
  change (coordProjL 0 (EuclideanSpace.single 1 1)) 0 =
    (((EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 +
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 at heq
  rw [coordProjL_apply] at heq; simp at heq

/-- Nontrivial coexact consistency witness on `EuclideanSpace ℝ (Fin 2)` with `v_h ≠ 0`,
`0 < ‖P_{𝔅*} v_h - v_h‖`, and `1 ≤ coexactConsistencyConst`. -/
theorem coexactConsistencyWitness :
    ∃ (V₀ V₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (π₀ π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (v_h : EuclideanSpace ℝ (Fin 2)),
      IsDiscreteSubcomplexStep (coordProjDiffWitness 0) V₀ V₁ ∧
      IsBoundedCochainProjStep (coordProjDiffWitness 0) V₀ V₁ π₀ π₁ ∧
      v_h ∈ discreteCoexactSubmodule (coordProjDiffWitness 0) V₀ ∧ v_h ≠ 0 ∧
      0 < ‖projCoexactL (coordProjDiffWitness 0) exactCochainWitness.1.isClosed_fst
            exactCochainWitness.1.dense_fst
            (exactCochainWitness.2.1.isClosed_range exactCochainWitness.1.isClosed_fst)
            v_h - v_h‖ ∧
      1 ≤ coexactConsistencyConst (coordProjDiffWitness 0)
            exactCochainWitness.1.isClosed_fst exactCochainWitness.1.dense_fst
            exactCochainWitness.2.1 π₀ π₁ ∧
      Nontrivial V₀ ∧ Nontrivial V₁ := by
  let d := coordProjDiffWitness 0
  let v_h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {v_h}
  let V₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {EuclideanSpace.single 0 1}
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight v_h
  let π₁ := coordProjL 0
  have hcl : d.IsClosed := isClosed_coordProjDiffWitness 0
  have hdense : Dense (d.domain : Set (EuclideanSpace ℝ (Fin 2))) :=
    dense_toClosedLinearPMap_domain _
  have hp : HasPoincareBound d 1 := exactCochainWitness.2.1
  have hR : IsClosed (PaperLib.LinearPMap.range d : Set (EuclideanSpace ℝ (Fin 2))) :=
    hp.isClosed_range hcl
  have hstep : IsDiscreteSubcomplexStep d V₀ V₁ :=
    ⟨V₀.isClosed_of_finiteDimensional, V₁.isClosed_of_finiteDimensional, le_top, fun _ _ ↦
      (mem_span_single_iff 0 _).mpr fun j hj ↦ by rw [coordProjDiffWitness_eval]; simp [hj]⟩
  have hπ : IsBoundedCochainProjStep d V₀ V₁ π₀ π₁ :=
    ⟨by rintro _ ⟨x, rfl⟩; exact Submodule.smul_mem V₀ (x 0) (Submodule.subset_span rfl),
     fun {v} hv ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
        change ((c • v_h) 0) • v_h = c • v_h; have hv0 : v_h 0 = 1 := rfl; simp [hv0],
     coordProjL_range_le 0, coordProjL_fix 0, fun u _ ↦ by
        ext j; rw [coordProjDiffWitness_eval, coordProjL_apply, coordProjDiffWitness_eval]
        change (if j = 0 then (u.1 0 • v_h) 0 else 0) = _
        have hv0 : v_h 0 = 1 := rfl; fin_cases j <;> simp [hv0]⟩
  have hZ_bot : discreteCocycleSubmodule d V₀ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x ⟨hxk, hxV⟩ ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxV
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (LinearPMap.coe_mem_ker_iff (x := ⟨c • v_h, trivial⟩) |>.mp hxk)
    rw [coordProjDiffWitness_eval] at h0
    have hc : c = 0 := by have hv0 : v_h 0 = 1 := rfl; simpa [hv0] using h0
    simp [hc]
  have hv_coex : v_h ∈ discreteCoexactSubmodule d V₀ :=
    ⟨by rw [hZ_bot]; exact (Submodule.mem_orthogonal _ _).mpr fun y hy ↦ by
          rw [(Submodule.mem_bot ℝ).mp hy, inner_zero_left], Submodule.subset_span rfl⟩
  have hv_ne : v_h ≠ 0 := fun h ↦
    one_ne_zero (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h)
  have hker_eq : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ d.ker ↔ z 0 = 0 := fun z ↦
    ⟨fun hz ↦ by
        have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
          (LinearPMap.coe_mem_ker_iff (x := ⟨z, trivial⟩) |>.mp hz)
        rw [coordProjDiffWitness_eval] at h0; simpa using h0,
     fun hz0 ↦ LinearPMap.mem_ker_iff.mpr ⟨⟨z, trivial⟩, rfl, by
        ext j; rw [coordProjDiffWitness_eval]; fin_cases j <;> simp [hz0]⟩⟩
  have he0_orth : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ d.kerᗮ :=
    (Submodule.mem_orthogonal _ _).mpr fun z hz ↦ by
      rw [EuclideanSpace.inner_single_right]; simp [(hker_eq z).mp hz]
  have hproj_vh : projCoexactL d hcl hdense hR v_h = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    rw [projCoexactL_eq_sub_projCocycleL]
    have hker_proj : projCocycleL d hcl v_h = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      have : CompleteSpace (cocycleSubmodule d) := (LinearPMap.isClosed_ker hcl).completeSpace_coe
      refine Submodule.eq_starProjection_of_mem_orthogonal
        (K := cocycleSubmodule d) (v := EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        ((hker_eq _).mpr (by simp)) ?_
      rw [show v_h - EuclideanSpace.single (1 : Fin 2) (1 : ℝ) =
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) by ext j; fin_cases j <;> simp [v_h]]
      exact he0_orth
    rw [hker_proj]; ext j; fin_cases j <;> simp [v_h]
  have hdiff_pos : 0 < ‖projCoexactL d hcl hdense hR v_h - v_h‖ := by
    rw [hproj_vh]; refine norm_pos_iff.mpr fun h ↦ ?_
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    have hv1 : v_h 1 = 1 := rfl; simp [hv1] at h1
  have hconst_ge : 1 ≤ coexactConsistencyConst d hcl hdense hp π₀ π₁ := by
    let y : PaperLib.LinearPMap.range d :=
      ⟨EuclideanSpace.single 0 1, PaperLib.LinearPMap.mem_range.mpr
        ⟨⟨EuclideanSpace.single 0 1, trivial⟩, by
          ext j; rw [coordProjDiffWitness_eval]; fin_cases j <;> simp⟩⟩
    have hlift : mkGraphL2 d ⟨EuclideanSpace.single 0 1, trivial⟩ =
        poincareLiftL hcl hp y :=
      eq_poincareLiftL_of_mem_orthogonal_ker hcl hp
        (by rw [graphFstL_mkGraphL2]; exact he0_orth)
        (by rw [graphApplyL_mkGraphL2]; ext j; rw [coordProjDiffWitness_eval]
            fin_cases j <;> simp [y])
    have hle := norm_sub_apply_poincareLiftL_le (π₀ := π₀) hcl hp y
    rw [← hlift, graphFstL_mkGraphL2,
      show π₀ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = v_h by
        change ((EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) • v_h = v_h; simp,
      show EuclideanSpace.single (0 : Fin 2) (1 : ℝ) - v_h =
        -(EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) by ext j; fin_cases j <;> simp [v_h],
      norm_neg, PiLp.norm_single, show ‖y.1‖ = 1 by simp [y, PiLp.norm_single],
      Real.norm_eq_abs, abs_one, mul_one] at hle
    exact hle.trans (le_max_left _ _)
  have hnt0 : Nontrivial V₀ :=
    ⟨⟨⟨v_h, Submodule.subset_span rfl⟩, 0, fun h ↦ hv_ne (congrArg Subtype.val h)⟩⟩
  exact ⟨V₀, V₁, π₀, π₁, v_h, hstep, hπ, hv_coex, hv_ne, hdiff_pos, hconst_ge,
    hnt0, nontrivial_span_single 0⟩
end Witnesses

end PaperLib.FiniteElement.HilbertComplex
end
