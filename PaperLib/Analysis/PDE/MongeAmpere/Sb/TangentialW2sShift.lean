/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.UniformEllipticW2p

import PaperLib.Analysis.PDE.MongeAmpere.Sb.MongeAmpereC1
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Directional Shifts, Closure Extensions, and the Differentiated Jacobi Equation

For vector fields `X, X₁, X₂ : E → E` on a real normed space `E` (or on `ℝ^{m+1}`) and
domain-preserving shift families `S₁, S₂ : DomainShiftFamily m Ω` on an open set
`Ω ⊆ ℝ^{m+1}`, this module provides:

1. **Directional shift operators and closure extensions**: first- and second-order directional
   derivatives `shiftDir1 X v x := Dv(x)(X x)` and
   `shiftDir2 X₁ X₂ v x := D(shiftDir1 X₁ v)(x)(X₂ x)`,
   a continuous extension `shiftDir2Ext` to `closure Ω` for `C^{4,α}(\overline{Ω})` functions,
   double boundary tangential trace agreement on `frontier Ω`, and Leibniz-type iterated Fréchet
   derivative bounds (`norm_iteratedFDeriv_fderiv_apply_open_le`, `shiftDir2Ext_deriv_bound`,
   and `exists_shift_deriv_bound`).
2. **Differentiated Jacobi PDE identity**: for classical `C^4` solutions `u` of the
   Monge–Ampère equation `mongeAmpereDet u = g > 0` on an open set `Ω ⊆ ℝ^{m+1}`, proves the
   second-order linear PDE identity `jacobi_shift_pde_id` for `shiftDir2 X₁ X₂ u` with
   right-hand side `jacobiShiftRHS u g X₁ X₂` (containing no third derivatives of `Du · X₁` and
   depending only linearly on `D²g`), together with `AEStronglyMeasurable` regularity of
   `jacobiShiftRHS`.
-/

noncomputable section

open TauCeti.PDE (DomainShiftFamily continuousOn_u1Fun continuousOn_u2Fun
  eq_on_frontier_fderiv_shift fderiv_fderiv_directional_apply hasDerivAt_matrix_inv_entry
  mongeAmpere_jacobi_identity u1Fun u1Fun_eq_fderiv u2Fun u2Fun_eq_fderiv_fderiv)
open Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal RealInnerProductSpace

namespace PaperLib.PDE

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Section 1: Double directional shifts, boundary traces, and closure extensions -/

section ShiftTraces

/-- First-order directional shift `x ↦ Dv(x)(X x)` along a vector field `X`. -/
@[expose] public def shiftDir1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : E → E) (v : E → F) (x : E) : F :=
  fderiv ℝ v x (X x)

/-- Definition lemma for `shiftDir1`. -/
public theorem shiftDir1_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : E → E) (v : E → F) (x : E) :
    shiftDir1 X v x = fderiv ℝ v x (X x) := rfl

@[simp] public theorem shiftDir1_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (X : E → E) (x : E) :
    shiftDir1 X (fun _ : E ↦ (0 : F)) x = 0 := by simp [shiftDir1]

/-- Iterated second-order directional shift `x ↦ D(shiftDir1 X₁ v)(x)(X₂ x)`. -/
@[expose] public def shiftDir2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X₁ X₂ : E → E) (v : E → F) (x : E) : F :=
  fderiv ℝ (shiftDir1 X₁ v) x (X₂ x)

/-- Definition lemma for `shiftDir2`. -/
public theorem shiftDir2_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X₁ X₂ : E → E) (v : E → F) (x : E) :
    shiftDir2 X₁ X₂ v x = fderiv ℝ (shiftDir1 X₁ v) x (X₂ x) := rfl

private def incl4to2 {m : ℕ} {Ω : Set (Euc m)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1) :
    DomainCkHolderSpace 4 α ⟨Ω, hΩo⟩ ℝ →L[ℝ] DomainCkHolderSpace 2 α ⟨Ω, hΩo⟩ ℝ :=
  (DomainCkHolderSpace.inclusionOrderL (k := 2) hΩb hΩc hα1).comp
    (DomainCkHolderSpace.inclusionOrderL (k := 3) hΩb hΩc hα1)

private lemma incl4to2_apply {m : ℕ} {Ω : Set (Euc m)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1)
    (v : DomainCkHolderSpace 4 α ⟨Ω, hΩo⟩ ℝ) (z : closure Ω) :
    incl4to2 hΩo hΩb hΩc hα1 v z = v z := by
  simp only [incl4to2, ContinuousLinearMap.comp_apply,
    DomainCkHolderSpace.inclusionOrderL_apply]

private lemma incl4to2_eqOn_open {m : ℕ} {Ω : Set (Euc m)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1)
    (v : DomainCkHolderSpace 4 α ⟨Ω, hΩo⟩ ℝ) :
    EqOn (incl4to2 hΩo hΩb hΩc hα1 v).toAmbientFun v.toAmbientFun Ω := fun x hx ↦ by
  rw [(incl4to2 hΩo hΩb hΩc hα1 v).toAmbientFun_of_mem (subset_closure hx),
    v.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
    DomainCkHolderSpace.toFun_eq_coe, incl4to2_apply hΩo hΩb hΩc hα1 v ⟨x, subset_closure hx⟩]

private lemma incl4to2_eventuallyEq {m : ℕ} {Ω : Set (Euc m)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1)
    (v : DomainCkHolderSpace 4 α ⟨Ω, hΩo⟩ ℝ) {x : Euc m} (hx : x ∈ Ω) :
    (incl4to2 hΩo hΩb hΩc hα1 v).toAmbientFun =ᶠ[𝓝 x] v.toAmbientFun :=
  Filter.eventually_of_mem (hΩo.mem_nhds hx) fun _ hy ↦
    incl4to2_eqOn_open hΩo hΩb hΩc hα1 v hy

/-- Uniform bound on `iteratedFDeriv ℝ j X` (`j ≤ n`) over `closure Ω` for any bounded set `Ω`
and globally `C^n` map `X` on a proper real normed space. -/
public theorem exists_shift_deriv_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (hΩ : Bornology.IsBounded Ω) (n : ℕ) {X : E → F}
    (hX : ContDiff ℝ n X) :
    ∃ B_X : ℝ, 0 ≤ B_X ∧
      ∀ j ≤ n, ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ j X x‖ ≤ B_X := by
  have hb : ∀ j : Fin (n + 1), ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ closure Ω, ‖iteratedFDeriv ℝ (j : ℕ) X x‖ ≤ M := fun j ↦ by
    have hcont : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ (j : ℕ) X x‖) (closure Ω) :=
      (hX.continuous_iteratedFDeriv
        (by exact_mod_cast Nat.le_of_lt_succ j.2)).norm.continuousOn
    obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hcont
    refine ⟨max M 0, le_max_right _ _, fun x hx ↦ ?_⟩
    have h1 := hM x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  choose M hM_nn hM_le using hb
  refine ⟨Finset.univ.sup' Finset.univ_nonempty M,
    (hM_nn 0).trans (Finset.le_sup' M (Finset.mem_univ (0 : Fin (n + 1)))), fun j hj x hx ↦ ?_⟩
  exact (hM_le ⟨j, Nat.lt_succ_of_le hj⟩ x hx).trans
    (Finset.le_sup' M (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (n + 1))))

/-- Continuous extension on `closure Ω` of the first directional shift `Dv · X`. -/
private def shiftDir1Ext {m : ℕ} {Ω : Set (Euc m)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1) (X : Euc m → Euc m)
    (v : DomainCkHolderSpace 4 α ⟨Ω, hΩo⟩ ℝ) (x : Euc m) : ℝ :=
  u1Fun (incl4to2 hΩo hΩb hΩc hα1 v) x (X x)

/-- Continuous extension on `closure Ω` of `D(shiftDir1Ext v)` via `D²v` and `D¹v`. -/
private def shiftDir1DerivExt {m : ℕ} {Ω : Set (Euc m)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1) (X : Euc m → Euc m)
    (v : DomainCkHolderSpace 4 α ⟨Ω, hΩo⟩ ℝ) (x : Euc m) : Euc m →L[ℝ] ℝ :=
  (u2Fun (incl4to2 hΩo hΩb hΩc hα1 v) x).flip (X x) +
    (u1Fun (incl4to2 hΩo hΩb hΩc hα1 v) x).comp (fderiv ℝ X x)

/-- Continuous extension on `closure Ω` of `shiftDir2 X₁ X₂ v.toAmbientFun`. -/
public def shiftDir2Ext {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1)
    (X₁ X₂ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (v : DomainCkHolderSpace 4 α ⟨Ω, hΩo⟩ ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  shiftDir1DerivExt hΩo hΩb hΩc hα1 X₁ v x (X₂ x)

private def flipBilinCLM {m : ℕ} :
    (Euc m →L[ℝ] Euc m →L[ℝ] ℝ) →L[ℝ] (Euc m →L[ℝ] Euc m →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A.flip
      map_add' := fun A B ↦ by ext x y; simp
      map_smul' := fun c A ↦ by ext x y; simp }
    1
    (fun A ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.flip_apply]
      exact (A.le_opNorm₂ y x).trans_eq (by ring))

private lemma shiftDir1Ext_continuousOn {m : ℕ} {Ω : Set (Euc m)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1) {X : Euc m → Euc m} (hX : ContinuousOn X (closure Ω))
    (v : DomainCkHolderSpace 4 α ⟨Ω, hΩo⟩ ℝ) :
    ContinuousOn (shiftDir1Ext hΩo hΩb hΩc hα1 X v) (closure Ω) :=
  (continuousOn_u1Fun _).clm_apply hX

private lemma shiftDir1DerivExt_continuousOn {m : ℕ} {Ω : Set (Euc m)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1) {X : Euc m → Euc m}
    (hX : ContinuousOn X (closure Ω)) (hDX : ContinuousOn (fderiv ℝ X) (closure Ω))
    (v : DomainCkHolderSpace 4 α ⟨Ω, hΩo⟩ ℝ) :
    ContinuousOn (shiftDir1DerivExt hΩo hΩb hΩc hα1 X v) (closure Ω) := by
  have h1 : ContinuousOn (fun x ↦ (u2Fun (incl4to2 hΩo hΩb hΩc hα1 v) x).flip (X x))
      (closure Ω) :=
    (flipBilinCLM.continuous.comp_continuousOn (continuousOn_u2Fun _)).clm_apply hX
  have h2 : ContinuousOn
      (fun x ↦ (u1Fun (incl4to2 hΩo hΩb hΩc hα1 v) x).comp (fderiv ℝ X x)) (closure Ω) :=
    (continuousOn_u1Fun _).clm_comp hDX
  exact h1.add h2

/-- Continuity on `closure Ω` of `shiftDir2Ext`. -/
public theorem shiftDir2Ext_continuousOn {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1)
    {X₁ X₂ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hX₁ : ContinuousOn X₁ (closure Ω)) (hDX₁ : ContinuousOn (fderiv ℝ X₁) (closure Ω))
    (hX₂ : ContinuousOn X₂ (closure Ω))
    (v : DomainCkHolderSpace 4 α ⟨Ω, hΩo⟩ ℝ) :
    ContinuousOn (shiftDir2Ext hΩo hΩb hΩc hα1 X₁ X₂ v) (closure Ω) :=
  (shiftDir1DerivExt_continuousOn hΩo hΩb hΩc hα1 hX₁ hDX₁ v).clm_apply hX₂

private lemma shiftDir1Ext_eqOn_open {m : ℕ} {Ω : Set (Euc m)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1) (X : Euc m → Euc m)
    (v : DomainCkHolderSpace 4 α ⟨Ω, hΩo⟩ ℝ) :
    EqOn (shiftDir1Ext hΩo hΩb hΩc hα1 X v) (shiftDir1 X v.toAmbientFun) Ω := by
  intro x hx
  have hev := incl4to2_eventuallyEq hΩo hΩb hΩc hα1 v hx
  simp only [shiftDir1Ext, shiftDir1, u1Fun_eq_fderiv (incl4to2 hΩo hΩb hΩc hα1 v) hx,
    hev.fderiv_eq]

private lemma shiftDir1DerivExt_eqOn_open {m : ℕ} {Ω : Set (Euc m)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1) {X : Euc m → Euc m} (hX : ContDiffOn ℝ 1 X Ω)
    (v : DomainCkHolderSpace 4 α ⟨Ω, hΩo⟩ ℝ) :
    ∀ x ∈ Ω, shiftDir1DerivExt hΩo hΩb hΩc hα1 X v x =
      fderiv ℝ (shiftDir1Ext hΩo hΩb hΩc hα1 X v) x := by
  intro x hx
  have heq : shiftDir1Ext hΩo hΩb hΩc hα1 X v =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ v.toAmbientFun y (X y) :=
    Filter.eventually_of_mem (hΩo.mem_nhds hx) fun y hy ↦
      shiftDir1Ext_eqOn_open hΩo hΩb hΩc hα1 X v hy
  have hv1 : HasFDerivAt (fderiv ℝ v.toAmbientFun) (fderiv ℝ (fderiv ℝ v.toAmbientFun) x) x :=
    (((v.contDiffOn.fderiv_of_isOpen (m := 3) hΩo (by norm_num)).contDiffAt
      (hΩo.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hX1 : HasFDerivAt X (fderiv ℝ X x) x :=
    ((hX.contDiffAt (hΩo.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hprod := hv1.clm_apply hX1
  rw [heq.fderiv_eq, hprod.fderiv]
  have hev := incl4to2_eventuallyEq hΩo hΩb hΩc hα1 v hx
  simp only [shiftDir1DerivExt, u1Fun_eq_fderiv (incl4to2 hΩo hΩb hΩc hα1 v) hx,
    u2Fun_eq_fderiv_fderiv (incl4to2 hΩo hΩb hΩc hα1 v) hx,
    hev.fderiv_eq, hev.fderiv.fderiv_eq, add_comm]

/-- On `Ω`, `shiftDir2Ext` coincides with `shiftDir2 X₁ X₂ v.toAmbientFun`. -/
public theorem shiftDir2Ext_eqOn_open {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1)
    {X₁ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hX₁ : ContDiffOn ℝ 1 X₁ Ω)
    (X₂ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (v : DomainCkHolderSpace 4 α ⟨Ω, hΩo⟩ ℝ) :
    EqOn (shiftDir2Ext hΩo hΩb hΩc hα1 X₁ X₂ v)
      (shiftDir2 X₁ X₂ v.toAmbientFun) Ω := by
  intro x hx
  have heq : shiftDir1Ext hΩo hΩb hΩc hα1 X₁ v =ᶠ[𝓝 x] shiftDir1 X₁ v.toAmbientFun :=
    Filter.eventually_of_mem (hΩo.mem_nhds hx) fun y hy ↦
      shiftDir1Ext_eqOn_open hΩo hΩb hΩc hα1 X₁ v hy
  simp only [shiftDir2Ext, shiftDir2, shiftDir1DerivExt_eqOn_open hΩo hΩb hΩc hα1 hX₁ v x hx,
    heq.fderiv_eq]

/-- Smoothness `C²(Ω)` of `shiftDir2Ext`. -/
public theorem shiftDir2Ext_contDiffOn {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1)
    {X₁ X₂ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hX₁ : ContDiffOn ℝ 3 X₁ Ω) (hX₂ : ContDiffOn ℝ 2 X₂ Ω)
    (v : DomainCkHolderSpace 4 α ⟨Ω, hΩo⟩ ℝ) :
    ContDiffOn ℝ 2 (shiftDir2Ext hΩo hΩb hΩc hα1 X₁ X₂ v) Ω := by
  have hv1 : ContDiffOn ℝ 3 (fderiv ℝ v.toAmbientFun) Ω :=
    v.contDiffOn.fderiv_of_isOpen (m := 3) hΩo (by norm_num)
  have hq : ContDiffOn ℝ 3 (shiftDir1 X₁ v.toAmbientFun) Ω :=
    hv1.clm_apply hX₁
  have hq1 : ContDiffOn ℝ 2 (fderiv ℝ (shiftDir1 X₁ v.toAmbientFun)) Ω :=
    hq.fderiv_of_isOpen (m := 2) hΩo (by norm_num)
  have hw : ContDiffOn ℝ 2 (shiftDir2 X₁ X₂ v.toAmbientFun) Ω :=
    hq1.clm_apply hX₂
  exact hw.congr (shiftDir2Ext_eqOn_open hΩo hΩb hΩc hα1 (hX₁.of_le (by norm_num)) X₂ v)

/-- Double boundary tangential trace identification: if `v` and `φ₄` agree on `frontier Ω`, then
their extended second tangential shifts along global domain-preserving shift families `S₁, S₂`
agree on `frontier Ω`. -/
public theorem shiftDir2Ext_eqOn_frontier {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {α β : ℝ≥0} (hα1 : α ≤ 1) (hβ1 : β ≤ 1) (S₁ S₂ : DomainShiftFamily m Ω)
    (v : DomainCkHolderSpace 4 α ⟨Ω, hΩo⟩ ℝ)
    (φ₄ : DomainCkHolderSpace 4 β ⟨Ω, hΩo⟩ ℝ)
    (hfr : ∀ z (hz : z ∈ frontier Ω),
      v ⟨z, frontier_subset_closure hz⟩ = φ₄ ⟨z, frontier_subset_closure hz⟩) :
    EqOn (shiftDir2Ext hΩo hΩb hΩc hα1 S₁.X S₂.X v)
      (shiftDir2Ext hΩo hΩb hΩc hβ1 S₁.X S₂.X φ₄) (frontier Ω) := by
  have hv_fr : EqOn v.toAmbientFun φ₄.toAmbientFun (frontier Ω) := fun z hz ↦ by
    rw [v.toAmbientFun_of_mem (frontier_subset_closure hz),
      φ₄.toAmbientFun_of_mem (frontier_subset_closure hz),
      DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe, hfr z hz]
  have hD1v_eq : ∀ x ∈ Ω,
      u1Fun (incl4to2 hΩo hΩb hΩc hα1 v) x = fderiv ℝ v.toAmbientFun x := fun x hx ↦ by
    rw [u1Fun_eq_fderiv (incl4to2 hΩo hΩb hΩc hα1 v) hx,
      (incl4to2_eventuallyEq hΩo hΩb hΩc hα1 v hx).fderiv_eq]
  have hD1φ_eq : ∀ x ∈ Ω,
      u1Fun (incl4to2 hΩo hΩb hΩc hβ1 φ₄) x = fderiv ℝ φ₄.toAmbientFun x := fun x hx ↦ by
    rw [u1Fun_eq_fderiv (incl4to2 hΩo hΩb hΩc hβ1 φ₄) hx,
      (incl4to2_eventuallyEq hΩo hΩb hΩc hβ1 φ₄ hx).fderiv_eq]
  have hq_fr : EqOn (shiftDir1Ext hΩo hΩb hΩc hα1 S₁.X v)
      (shiftDir1Ext hΩo hΩb hΩc hβ1 S₁.X φ₄) (frontier Ω) :=
    eq_on_frontier_fderiv_shift hΩo S₁ v.continuousOn_closure φ₄.continuousOn_closure
      (continuousOn_u1Fun _) hD1v_eq (continuousOn_u1Fun _) hD1φ_eq
      ((v.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero)
      ((φ₄.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero) hv_fr
  have hX₁1 : ContDiffOn ℝ 1 S₁.X Ω := (S₁.contDiff_X.of_le (by norm_num)).contDiffOn
  have hX₁0_cl : ContinuousOn S₁.X (closure Ω) := S₁.contDiff_X.continuous.continuousOn
  have hDX₁_cl : ContinuousOn (fderiv ℝ S₁.X) (closure Ω) :=
    (S₁.contDiff_X.continuous_fderiv (by norm_num)).continuousOn
  have hq_cd_v : ContDiffOn ℝ 3 (shiftDir1Ext hΩo hΩb hΩc hα1 S₁.X v) Ω :=
    ((v.contDiffOn.fderiv_of_isOpen (m := 3) hΩo (by norm_num)).clm_apply
      (S₁.contDiff_X.of_le (by norm_num)).contDiffOn).congr
      (shiftDir1Ext_eqOn_open hΩo hΩb hΩc hα1 S₁.X v)
  have hq_cd_φ : ContDiffOn ℝ 3 (shiftDir1Ext hΩo hΩb hΩc hβ1 S₁.X φ₄) Ω :=
    ((φ₄.contDiffOn.fderiv_of_isOpen (m := 3) hΩo (by norm_num)).clm_apply
      (S₁.contDiff_X.of_le (by norm_num)).contDiffOn).congr
      (shiftDir1Ext_eqOn_open hΩo hΩb hΩc hβ1 S₁.X φ₄)
  exact eq_on_frontier_fderiv_shift hΩo S₂
    (shiftDir1Ext_continuousOn hΩo hΩb hΩc hα1 hX₁0_cl v)
    (shiftDir1Ext_continuousOn hΩo hΩb hΩc hβ1 hX₁0_cl φ₄)
    (shiftDir1DerivExt_continuousOn hΩo hΩb hΩc hα1 hX₁0_cl hDX₁_cl v)
    (shiftDir1DerivExt_eqOn_open hΩo hΩb hΩc hα1 hX₁1 v)
    (shiftDir1DerivExt_continuousOn hΩo hΩb hΩc hβ1 hX₁0_cl hDX₁_cl φ₄)
    (shiftDir1DerivExt_eqOn_open hΩo hΩb hΩc hβ1 hX₁1 φ₄)
    (hq_cd_v.differentiableOn (by norm_num))
    (hq_cd_φ.differentiableOn (by norm_num)) hq_fr

/-- Leibniz bound on `iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ v y (X y)) x` over an open set `Ω`. -/
public theorem norm_iteratedFDeriv_fderiv_apply_open_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} (hΩo : IsOpen Ω) {k m : ℕ}
    {v : E → ℝ} {X : E → E} {B_v B_X : ℝ} (hBv : 0 ≤ B_v) (_hBX : 0 ≤ B_X)
    (hv : ContDiffOn ℝ (m + 1) v Ω) (hX : ContDiffOn ℝ m X Ω)
    (hkm : k ≤ m) (hv_b : ∀ j ≤ m + 1, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j v x‖ ≤ B_v)
    (hX_b : ∀ j ≤ m, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j X x‖ ≤ B_X)
    {x : E} (hx : x ∈ Ω) :
    ‖iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ v y (X y)) x‖ ≤
      (2 ^ k : ℝ) * B_v * B_X := by
  have hDv : ContDiffOn ℝ m (fderiv ℝ v) Ω := hv.fderiv_of_isOpen (m := m) hΩo le_rfl
  have hle := norm_iteratedFDerivWithin_clm_apply (𝕜 := ℝ)
    (hDv.of_le (by exact_mod_cast hkm)) (hX.of_le (by exact_mod_cast hkm))
    hΩo.uniqueDiffOn hx le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hΩo hx] at hle
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fderiv ℝ v) Ω x‖ *
        ‖iteratedFDerivWithin ℝ (k - i) X Ω x‖ ≤ (k.choose i : ℝ) * B_v * B_X := fun i hi ↦ by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i hΩo hx,
      iteratedFDerivWithin_of_isOpen (k - i) hΩo hx, norm_iteratedFDeriv_fderiv]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hv_b (i + 1) (by omega) x hx)
      (Nat.cast_nonneg _)) (hX_b (k - i) (by omega) x hx) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) hBv)
  calc ‖iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ v y (X y)) x‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B_v * B_X :=
        hle.trans (Finset.sum_le_sum hterm)
    _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (B_v * B_X) := by
        simp_rw [mul_assoc, ← Finset.sum_mul]
    _ = (2 ^ k : ℝ) * B_v * B_X := by
        have hbin : (∑ i ∈ Finset.range (k + 1), k.choose i : ℕ) = 2 ^ k := Nat.sum_range_choose k
        have hbinR : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 ^ k : ℝ) := by
          exact_mod_cast hbin
        rw [hbinR]; ring

/-- Uniform bound on `iteratedFDeriv ℝ k (shiftDir2Ext ... X₁ X₂ v)` (`k ≤ 2`) on `Ω`. -/
public theorem shiftDir2Ext_deriv_bound {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩc : Convex ℝ Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1)
    {X₁ X₂ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hX₁ : ContDiffOn ℝ 3 X₁ Ω) (hX₂ : ContDiffOn ℝ 2 X₂ Ω)
    {B_X₁ B_X₂ : ℝ} (hBX₁ : 0 ≤ B_X₁) (hBX₂ : 0 ≤ B_X₂)
    (hb₁ : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j X₁ x‖ ≤ B_X₁)
    (hb₂ : ∀ j ≤ 2, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j X₂ x‖ ≤ B_X₂)
    (v : DomainCkHolderSpace 4 α ⟨Ω, hΩo⟩ ℝ) :
    ∀ k ≤ 2, ∀ x ∈ Ω,
      ‖iteratedFDeriv ℝ k (shiftDir2Ext hΩo hΩb hΩc hα1 X₁ X₂ v) x‖ ≤
        (32 * B_X₁ * B_X₂) * ‖v‖ := by
  intro k hk x hx
  have heq : shiftDir2Ext hΩo hΩb hΩc hα1 X₁ X₂ v =ᶠ[𝓝 x] shiftDir2 X₁ X₂ v.toAmbientFun :=
    Filter.eventually_of_mem (hΩo.mem_nhds hx) fun y hy ↦
      shiftDir2Ext_eqOn_open hΩo hΩb hΩc hα1 (hX₁.of_le (by norm_num)) X₂ v hy
  rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds]
  have hq_cd : ContDiffOn ℝ 3 (shiftDir1 X₁ v.toAmbientFun) Ω :=
    (v.contDiffOn.fderiv_of_isOpen (m := 3) hΩo (by norm_num)).clm_apply hX₁
  have hq_b : ∀ j ≤ 3, ∀ y ∈ Ω,
      ‖iteratedFDeriv ℝ j (shiftDir1 X₁ v.toAmbientFun) y‖ ≤ 8 * ‖v‖ * B_X₁ := fun j hj y hy ↦ by
    have hpow : (2 ^ j : ℝ) ≤ 8 := by
      have : (2 : ℕ) ^ j ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hj
      exact_mod_cast this
    calc ‖iteratedFDeriv ℝ j (shiftDir1 X₁ v.toAmbientFun) y‖
        ≤ (2 ^ j : ℝ) * ‖v‖ * B_X₁ :=
          norm_iteratedFDeriv_fderiv_apply_open_le hΩo (norm_nonneg v) hBX₁ v.contDiffOn
            hX₁ hj (fun r hr z hz ↦ v.norm_iteratedFDeriv_apply_le hr hz) hb₁ hy
      _ ≤ 8 * ‖v‖ * B_X₁ := by gcongr
  have hpow2 : (2 ^ k : ℝ) ≤ 4 := by
    have : (2 : ℕ) ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast this
  calc ‖iteratedFDeriv ℝ k (shiftDir2 X₁ X₂ v.toAmbientFun) x‖
      ≤ (2 ^ k : ℝ) * (8 * ‖v‖ * B_X₁) * B_X₂ :=
        norm_iteratedFDeriv_fderiv_apply_open_le hΩo (by positivity) hBX₂ hq_cd
          hX₂ hk hq_b hb₂ hx
    _ ≤ 4 * (8 * ‖v‖ * B_X₁) * B_X₂ := by gcongr
    _ = (32 * B_X₁ * B_X₂) * ‖v‖ := by ring

end ShiftTraces

/-! ## Section 2: Differentiated Jacobi PDE identity and `L^s` RHS control -/

section JacobiShiftPDE

/-- Right-hand side of the differentiated Jacobi equation for `w = D(Du · X₁) · X₂`. -/
@[expose] public def jacobiShiftRHS {m : ℕ} (u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (X₁ X₂ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  let A := (mongeAmpereHessian u x)⁻¹
  let H' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X₂ x)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  let A' := -A * H' * A
  let q : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ fderiv ℝ u y (X₁ y)
  (g x)⁻¹ * (fderiv ℝ (fderiv ℝ g) x (X₂ x) (X₁ x) +
      fderiv ℝ g x (fderiv ℝ X₁ x (X₂ x))) -
    (g x)⁻¹ ^ 2 * fderiv ℝ g x (X₂ x) * fderiv ℝ g x (X₁ x) +
    2 * ∑ j : Fin (m + 1),
      fderiv ℝ (fderiv ℝ X₁) x (X₂ x) (EuclideanSpace.single j 1) j +
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      A' i j * fderiv ℝ u x (fderiv ℝ (fderiv ℝ X₁) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) +
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      A i j * (fderiv ℝ (fderiv ℝ u) x (X₂ x) (fderiv ℝ (fderiv ℝ X₁) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        fderiv ℝ u x (fderiv ℝ (fderiv ℝ (fderiv ℝ X₁)) x (X₂ x)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) -
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      A' i j * fderiv ℝ (fderiv ℝ q) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      A i j * (fderiv ℝ (fderiv ℝ q) x (EuclideanSpace.single i 1)
          (fderiv ℝ X₂ x (EuclideanSpace.single j 1)) +
        fderiv ℝ (fderiv ℝ q) x (EuclideanSpace.single j 1)
          (fderiv ℝ X₂ x (EuclideanSpace.single i 1)) +
        fderiv ℝ q x (fderiv ℝ (fderiv ℝ X₂) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))))

/-- Definition lemma for `jacobiShiftRHS`. -/
public theorem jacobiShiftRHS_def {m : ℕ} (u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (X₁ X₂ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    jacobiShiftRHS u g X₁ X₂ x =
      let A := (mongeAmpereHessian u x)⁻¹
      let H' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j ↦
        fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X₂ x)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      let A' := -A * H' * A
      let q : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ fderiv ℝ u y (X₁ y)
      (g x)⁻¹ * (fderiv ℝ (fderiv ℝ g) x (X₂ x) (X₁ x) +
          fderiv ℝ g x (fderiv ℝ X₁ x (X₂ x))) -
        (g x)⁻¹ ^ 2 * fderiv ℝ g x (X₂ x) * fderiv ℝ g x (X₁ x) +
        2 * ∑ j : Fin (m + 1),
          fderiv ℝ (fderiv ℝ X₁) x (X₂ x) (EuclideanSpace.single j 1) j +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          A' i j * fderiv ℝ u x (fderiv ℝ (fderiv ℝ X₁) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          A i j * (fderiv ℝ (fderiv ℝ u) x (X₂ x) (fderiv ℝ (fderiv ℝ X₁) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
            fderiv ℝ u x (fderiv ℝ (fderiv ℝ (fderiv ℝ X₁)) x (X₂ x)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) -
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          A' i j * fderiv ℝ (fderiv ℝ q) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          A i j * (fderiv ℝ (fderiv ℝ q) x (EuclideanSpace.single i 1)
              (fderiv ℝ X₂ x (EuclideanSpace.single j 1)) +
            fderiv ℝ (fderiv ℝ q) x (EuclideanSpace.single j 1)
              (fderiv ℝ X₂ x (EuclideanSpace.single i 1)) +
            fderiv ℝ q x (fderiv ℝ (fderiv ℝ X₂) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) := rfl

private lemma hasDerivAt_comp_line_pt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {x v : E}
    (hf : HasFDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (f' v) 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h0 : x + (0 : ℝ) • v = x := by simp
  exact (h0.symm ▸ hf).comp_hasDerivAt 0 hγ

private lemma jacobi_shift_lhs_deriv {m : ℕ} {Ω : Set (Euc m)} (hΩ : IsOpen Ω)
    {u q : Euc m → ℝ} (hq2_cd : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ q)) Ω)
    {x v : Euc m} (hx : x ∈ Ω)
    {H' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA_d : ∀ i j : Fin (m + 1),
      HasDerivAt (fun t : ℝ ↦ (mongeAmpereHessian u (x + t • v))⁻¹ i j)
        ((-(mongeAmpereHessian u x)⁻¹ * H' * (mongeAmpereHessian u x)⁻¹) i j) (0 : ℝ)) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (mongeAmpereHessian u (x + t • v))⁻¹ i j *
          fderiv ℝ (fderiv ℝ q) (x + t • v)
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))
      ((∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (-(mongeAmpereHessian u x)⁻¹ * H' * (mongeAmpereHessian u x)⁻¹) i j *
            fderiv ℝ (fderiv ℝ q) x
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (mongeAmpereHessian u x)⁻¹ i j *
            fderiv ℝ (fderiv ℝ (fderiv ℝ q)) x v
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))) (0 : ℝ) := by
  have hDq_d : ∀ i j : Fin (m + 1),
      HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ q) (x + t • v)
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ q)) x v
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) (0 : ℝ) :=
    fun i j ↦ by
      have hd : HasFDerivAt (fderiv ℝ (fderiv ℝ q)) (fderiv ℝ (fderiv ℝ (fderiv ℝ q)) x) x :=
        ((hq2_cd.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
      let ev : (Euc m →L[ℝ] Euc m →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
          (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)))
      exact hasDerivAt_comp_line_pt (x := x) (v := v) (ev.hasFDerivAt.comp x hd)
  have hterm : ∀ i j : Fin (m + 1),
      HasDerivAt (fun t : ℝ ↦ (mongeAmpereHessian u (x + t • v))⁻¹ i j *
          fderiv ℝ (fderiv ℝ q) (x + t • v)
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))
        ((-(mongeAmpereHessian u x)⁻¹ * H' * (mongeAmpereHessian u x)⁻¹) i j *
            fderiv ℝ (fderiv ℝ q) x
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) +
          (mongeAmpereHessian u x)⁻¹ i j *
            fderiv ℝ (fderiv ℝ (fderiv ℝ q)) x v
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) (0 : ℝ) :=
    fun i j ↦ by
      refine ((hA_d i j).fun_mul (hDq_d i j)).congr_deriv ?_
      simp only [zero_smul, add_zero]
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (mongeAmpereHessian u (x + t • v))⁻¹ i j *
          fderiv ℝ (fderiv ℝ q) (x + t • v)
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ((-(mongeAmpereHessian u x)⁻¹ * H' * (mongeAmpereHessian u x)⁻¹) i j *
            fderiv ℝ (fderiv ℝ q) x
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) +
          (mongeAmpereHessian u x)⁻¹ i j *
            fderiv ℝ (fderiv ℝ (fderiv ℝ q)) x v
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))))
      (0 : ℝ) :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm i j
  refine hsum.congr_deriv ?_
  simp only [Finset.sum_add_distrib]

private lemma jacobi_shift_rhs_deriv {m : ℕ} {Ω : Set (Euc m)} (hΩ : IsOpen Ω)
    {u g : Euc m → ℝ} {X₁ : Euc m → Euc m}
    (hu1 : ContDiffOn ℝ 3 (fderiv ℝ u) Ω)
    (hg : ContDiffOn ℝ 2 g Ω) (hg1 : ContDiffOn ℝ 1 (fderiv ℝ g) Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x)
    (hX₁ : ContDiffOn ℝ 3 X₁ Ω) (hX₁1 : ContDiffOn ℝ 2 (fderiv ℝ X₁) Ω)
    (hX₁2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ X₁)) Ω)
    {x v : Euc m} (hx : x ∈ Ω)
    {H' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA_d : ∀ i j : Fin (m + 1),
      HasDerivAt (fun t : ℝ ↦ (mongeAmpereHessian u (x + t • v))⁻¹ i j)
        ((-(mongeAmpereHessian u x)⁻¹ * H' * (mongeAmpereHessian u x)⁻¹) i j) (0 : ℝ)) :
    HasDerivAt
      (fun t : ℝ ↦
        (g (x + t • v))⁻¹ * fderiv ℝ g (x + t • v) (X₁ (x + t • v)) +
        2 * ∑ j : Fin (m + 1),
          fderiv ℝ X₁ (x + t • v) (EuclideanSpace.single j (1 : ℝ)) j +
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (mongeAmpereHessian u (x + t • v))⁻¹ i j *
            fderiv ℝ u (x + t • v) (fderiv ℝ (fderiv ℝ X₁) (x + t • v)
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))))
      ((g x)⁻¹ * (fderiv ℝ (fderiv ℝ g) x v (X₁ x) + fderiv ℝ g x (fderiv ℝ X₁ x v)) -
        (g x)⁻¹ ^ 2 * fderiv ℝ g x v * fderiv ℝ g x (X₁ x) +
        2 * ∑ j : Fin (m + 1),
          fderiv ℝ (fderiv ℝ X₁) x v (EuclideanSpace.single j (1 : ℝ)) j +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (-(mongeAmpereHessian u x)⁻¹ * H' * (mongeAmpereHessian u x)⁻¹) i j *
            fderiv ℝ u x (fderiv ℝ (fderiv ℝ X₁) x
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (mongeAmpereHessian u x)⁻¹ i j *
            (fderiv ℝ (fderiv ℝ u) x v (fderiv ℝ (fderiv ℝ X₁) x
                (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) +
              fderiv ℝ u x (fderiv ℝ (fderiv ℝ (fderiv ℝ X₁)) x v
                (EuclideanSpace.single i (1 : ℝ))
                (EuclideanSpace.single j (1 : ℝ)))))) (0 : ℝ) := by
  have hg_d0 : HasDerivAt (fun t : ℝ ↦ g (x + t • v)) (fderiv ℝ g x v) (0 : ℝ) :=
    hasDerivAt_comp_line_pt
      (((hg.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt)
  have hg_inv_d : HasDerivAt (fun t : ℝ ↦ (g (x + t • v))⁻¹)
      (-((g x)⁻¹ ^ 2) * fderiv ℝ g x v) (0 : ℝ) := by
    have hne : g (x + (0 : ℝ) • v) ≠ 0 := by simpa using (hg_pos x hx).ne'
    have hi := (hasDerivAt_inv hne).comp (0 : ℝ) hg_d0
    refine hi.congr_deriv ?_
    simp only [zero_smul, add_zero, inv_pow]
  have hDg_d0 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
    ((hg1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hX₁_d0 : HasFDerivAt X₁ (fderiv ℝ X₁ x) x :=
    ((hX₁.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hDgX_d : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (x + t • v) (X₁ (x + t • v)))
      (fderiv ℝ (fderiv ℝ g) x v (X₁ x) + fderiv ℝ g x (fderiv ℝ X₁ x v)) (0 : ℝ) := by
    have hl := hasDerivAt_comp_line_pt (x := x) (v := v) (hDg_d0.clm_apply hX₁_d0)
    refine hl.congr_deriv ?_; simp [add_comm]
  have hT1_d : HasDerivAt
      (fun t : ℝ ↦ (g (x + t • v))⁻¹ * fderiv ℝ g (x + t • v) (X₁ (x + t • v)))
      ((g x)⁻¹ * (fderiv ℝ (fderiv ℝ g) x v (X₁ x) + fderiv ℝ g x (fderiv ℝ X₁ x v)) -
        (g x)⁻¹ ^ 2 * fderiv ℝ g x v * fderiv ℝ g x (X₁ x)) (0 : ℝ) := by
    refine (hg_inv_d.mul hDgX_d).congr_deriv ?_
    simp only [zero_smul, add_zero]; ring
  have hDX₁_d0 : HasFDerivAt (fderiv ℝ X₁) (fderiv ℝ (fderiv ℝ X₁) x) x :=
    ((hX₁1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hT2_d : HasDerivAt
      (fun t : ℝ ↦ 2 * ∑ j : Fin (m + 1),
        fderiv ℝ X₁ (x + t • v) (EuclideanSpace.single j (1 : ℝ)) j)
      (2 * ∑ j : Fin (m + 1),
        fderiv ℝ (fderiv ℝ X₁) x v (EuclideanSpace.single j (1 : ℝ)) j) (0 : ℝ) := by
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ j : Fin (m + 1),
          fderiv ℝ X₁ (x + t • v) (EuclideanSpace.single j (1 : ℝ)) j)
        (∑ j : Fin (m + 1),
          fderiv ℝ (fderiv ℝ X₁) x v (EuclideanSpace.single j (1 : ℝ)) j) (0 : ℝ) :=
      HasDerivAt.fun_sum fun j _ ↦ by
        let ev : (Euc m →L[ℝ] Euc m) →L[ℝ] ℝ :=
          (EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ (Euc m)
            (EuclideanSpace.single j (1 : ℝ)))
        exact hasDerivAt_comp_line_pt (x := x) (v := v) (ev.hasFDerivAt.comp x hDX₁_d0)
    exact hsum.const_mul 2
  have hDu_d0 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    ((hu1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hD2X₁_d0 : HasFDerivAt (fderiv ℝ (fderiv ℝ X₁))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ X₁)) x) x :=
    ((hX₁2.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hT3_d : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (mongeAmpereHessian u (x + t • v))⁻¹ i j *
          fderiv ℝ u (x + t • v) (fderiv ℝ (fderiv ℝ X₁) (x + t • v)
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))))
      ((∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (-(mongeAmpereHessian u x)⁻¹ * H' * (mongeAmpereHessian u x)⁻¹) i j *
            fderiv ℝ u x (fderiv ℝ (fderiv ℝ X₁) x
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))) +
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (mongeAmpereHessian u x)⁻¹ i j *
            (fderiv ℝ (fderiv ℝ u) x v (fderiv ℝ (fderiv ℝ X₁) x
                (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) +
              fderiv ℝ u x (fderiv ℝ (fderiv ℝ (fderiv ℝ X₁)) x v
                (EuclideanSpace.single i (1 : ℝ))
                (EuclideanSpace.single j (1 : ℝ)))))) (0 : ℝ) := by
    have hterm : ∀ i j : Fin (m + 1),
        HasDerivAt
          (fun t : ℝ ↦ (mongeAmpereHessian u (x + t • v))⁻¹ i j *
            fderiv ℝ u (x + t • v) (fderiv ℝ (fderiv ℝ X₁) (x + t • v)
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))))
          ((-(mongeAmpereHessian u x)⁻¹ * H' * (mongeAmpereHessian u x)⁻¹) i j *
              fderiv ℝ u x (fderiv ℝ (fderiv ℝ X₁) x
                (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) +
            (mongeAmpereHessian u x)⁻¹ i j *
              (fderiv ℝ (fderiv ℝ u) x v (fderiv ℝ (fderiv ℝ X₁) x
                  (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) +
                fderiv ℝ u x (fderiv ℝ (fderiv ℝ (fderiv ℝ X₁)) x v
                  (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))))
          (0 : ℝ) := fun i j ↦ by
      let ev2 : (Euc m →L[ℝ] Euc m →L[ℝ] Euc m) →L[ℝ] Euc m :=
        (ContinuousLinearMap.apply ℝ (Euc m) (EuclideanSpace.single j (1 : ℝ))).comp
          (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] Euc m) (EuclideanSpace.single i (1 : ℝ)))
      have hline := hasDerivAt_comp_line_pt (x := x) (v := v)
        (hDu_d0.clm_apply (ev2.hasFDerivAt.comp x hD2X₁_d0))
      have hm := (hA_d i j).fun_mul hline
      refine hm.congr_deriv ?_
      simp only [ev2, Function.comp_apply, zero_smul, add_zero, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.flip_apply]
      ring
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (mongeAmpereHessian u (x + t • v))⁻¹ i j *
            fderiv ℝ u (x + t • v) (fderiv ℝ (fderiv ℝ X₁) (x + t • v)
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))))
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          ((-(mongeAmpereHessian u x)⁻¹ * H' * (mongeAmpereHessian u x)⁻¹) i j *
              fderiv ℝ u x (fderiv ℝ (fderiv ℝ X₁) x
                (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) +
            (mongeAmpereHessian u x)⁻¹ i j *
              (fderiv ℝ (fderiv ℝ u) x v (fderiv ℝ (fderiv ℝ X₁) x
                  (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) +
                fderiv ℝ u x (fderiv ℝ (fderiv ℝ (fderiv ℝ X₁)) x v
                  (EuclideanSpace.single i (1 : ℝ))
                  (EuclideanSpace.single j (1 : ℝ))))))
        (0 : ℝ) :=
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm i j
    refine hsum.congr_deriv ?_
    simp only [Finset.sum_add_distrib]
  refine ((hT1_d.add hT2_d).add hT3_d).congr_deriv ?_
  ring

private lemma jacobi_shift_curve_ev {m : ℕ} {Ω : Set (Euc m)} (hΩ : IsOpen Ω)
    {u g : Euc m → ℝ} {X₁ : Euc m → Euc m}
    (hu3 : ContDiffOn ℝ 3 u Ω) (hX₁ : ContDiffOn ℝ 2 X₁ Ω) (hg : ContDiffOn ℝ 2 g Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x) (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    {x v : Euc m} (hx : x ∈ Ω) :
    (fun t : ℝ ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (mongeAmpereHessian u (x + t • v))⁻¹ i j *
        fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y))) (x + t • v)
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) =ᶠ[𝓝 (0 : ℝ)]
    (fun t : ℝ ↦
      (g (x + t • v))⁻¹ * fderiv ℝ g (x + t • v) (X₁ (x + t • v)) +
      2 * ∑ j : Fin (m + 1),
        fderiv ℝ X₁ (x + t • v) (EuclideanSpace.single j (1 : ℝ)) j +
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (mongeAmpereHessian u (x + t • v))⁻¹ i j *
          fderiv ℝ u (x + t • v) (fderiv ℝ (fderiv ℝ X₁) (x + t • v)
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))) := by
  have h_curve_mem : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ Ω := by
    have hc : Continuous (fun t : ℝ ↦ x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hc.continuousAt.eventually (by simpa using hΩ.mem_nhds hx)
  filter_upwards [h_curve_mem] with t ht
  have hjac := mongeAmpere_jacobi_identity hΩ hu3 hX₁
    (hg.of_le (by norm_num)) hg_pos hdet ht
  have hg_d : HasFDerivAt g (fderiv ℝ g (x + t • v)) (x + t • v) :=
    ((hg.contDiffAt (hΩ.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt
  have hlog : fderiv ℝ (fun y ↦ Real.log (g y)) (x + t • v) =
      (g (x + t • v))⁻¹ • fderiv ℝ g (x + t • v) := by
    have hl := (Real.hasDerivAt_log (hg_pos _ ht).ne').comp_hasFDerivAt _ hg_d
    rw [show (fun y ↦ Real.log (g y)) = Real.log ∘ g from rfl]
    simpa [smul_eq_mul, mul_comm] using hl.fderiv
  rw [hlog, smul_apply, smul_eq_mul] at hjac
  exact hjac

private lemma jacobi_shift_pde_deriv_eq {m : ℕ} {Ω : Set (Euc m)} (hΩ : IsOpen Ω)
    {u g : Euc m → ℝ} {X₁ X₂ : Euc m → Euc m}
    (hu : ContDiffOn ℝ 4 u Ω) (hg : ContDiffOn ℝ 2 g Ω)
    (hX₁ : ContDiffOn ℝ 3 X₁ Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x) (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    {x : Euc m} (hx : x ∈ Ω)
    (H' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hH' : H' = Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X₂ x)
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (-(mongeAmpereHessian u x)⁻¹ * H' * (mongeAmpereHessian u x)⁻¹) i j *
        fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y))) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) +
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (mongeAmpereHessian u x)⁻¹ i j *
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y)))) x (X₂ x)
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) =
    (g x)⁻¹ * (fderiv ℝ (fderiv ℝ g) x (X₂ x) (X₁ x) +
        fderiv ℝ g x (fderiv ℝ X₁ x (X₂ x))) -
      (g x)⁻¹ ^ 2 * fderiv ℝ g x (X₂ x) * fderiv ℝ g x (X₁ x) +
      2 * ∑ j : Fin (m + 1),
        fderiv ℝ (fderiv ℝ X₁) x (X₂ x) (EuclideanSpace.single j (1 : ℝ)) j +
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (-(mongeAmpereHessian u x)⁻¹ * H' * (mongeAmpereHessian u x)⁻¹) i j *
          fderiv ℝ u x (fderiv ℝ (fderiv ℝ X₁) x
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))) +
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (mongeAmpereHessian u x)⁻¹ i j *
          (fderiv ℝ (fderiv ℝ u) x (X₂ x) (fderiv ℝ (fderiv ℝ X₁) x
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) +
            fderiv ℝ u x (fderiv ℝ (fderiv ℝ (fderiv ℝ X₁)) x (X₂ x)
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))))) := by
  have hu3 : ContDiffOn ℝ 3 u Ω := hu.of_le (by norm_num)
  have hu1 : ContDiffOn ℝ 3 (fderiv ℝ u) Ω :=
    hu.fderiv_of_isOpen (m := 3) hΩ (by norm_num)
  have hu2 : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ u)) Ω :=
    hu1.fderiv_of_isOpen (m := 2) hΩ (by norm_num)
  have hq_cd : ContDiffOn ℝ 3 (fun y ↦ fderiv ℝ u y (X₁ y)) Ω :=
    hu1.clm_apply hX₁
  have hq1_cd : ContDiffOn ℝ 2 (fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y))) Ω :=
    hq_cd.fderiv_of_isOpen (m := 2) hΩ (by norm_num)
  have hq2_cd : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y)))) Ω :=
    hq1_cd.fderiv_of_isOpen (m := 1) hΩ (by norm_num)
  have hg1 : ContDiffOn ℝ 1 (fderiv ℝ g) Ω :=
    hg.fderiv_of_isOpen (m := 1) hΩ (by norm_num)
  have hX₁1 : ContDiffOn ℝ 2 (fderiv ℝ X₁) Ω :=
    hX₁.fderiv_of_isOpen (m := 2) hΩ (by norm_num)
  have hX₁2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ X₁)) Ω :=
    hX₁1.fderiv_of_isOpen (m := 1) hΩ (by norm_num)
  have hjac_ev := jacobi_shift_curve_ev hΩ hu3 (hX₁.of_le (by norm_num)) hg hg_pos hdet hx
    (v := X₂ x)
  have hH_d : ∀ i j : Fin (m + 1),
      HasDerivAt (fun t : ℝ ↦ mongeAmpereHessian u (x + t • X₂ x) i j) (H' i j) (0 : ℝ) :=
    fun i j ↦ by
      have hd2 : HasFDerivAt (fderiv ℝ (fderiv ℝ u)) (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) x :=
        ((hu2.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
      let ev : (Euc m →L[ℝ] Euc m →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
          (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)))
      have hline := hasDerivAt_comp_line_pt (x := x) (v := X₂ x) (ev.hasFDerivAt.comp x hd2)
      refine (hline.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      · rw [hH']; rfl
      · simp [ev, mongeAmpereHessian_apply]
  have hdet_ne : (mongeAmpereHessian u (x + (0 : ℝ) • X₂ x)).det ≠ 0 := by
    simp only [zero_smul, add_zero]
    rw [det_mongeAmpereHessian, hdet x hx]; exact (hg_pos x hx).ne'
  have hA_d : ∀ i j : Fin (m + 1),
      HasDerivAt (fun t : ℝ ↦ (mongeAmpereHessian u (x + t • X₂ x))⁻¹ i j)
        ((-(mongeAmpereHessian u x)⁻¹ * H' * (mongeAmpereHessian u x)⁻¹) i j) (0 : ℝ) := by
    have hraw := hasDerivAt_matrix_inv_entry hdet_ne hH_d
    intro i j
    refine (hraw i j).congr_deriv ?_
    simp only [zero_smul, add_zero]
  have hLHS_d := jacobi_shift_lhs_deriv hΩ (u := u) (q := fun y ↦ fderiv ℝ u y (X₁ y))
    (v := X₂ x) hq2_cd hx hA_d
  have hRHS_d := jacobi_shift_rhs_deriv hΩ hu1 hg hg1 hg_pos hX₁ hX₁1 hX₁2 hx hA_d
  exact (hLHS_d.congr_of_eventuallyEq hjac_ev.symm).unique hRHS_d

/-- **Differentiated Jacobi PDE identity** for `w = D(Du · X₁) · X₂` at `x ∈ Ω`. -/
public theorem jacobi_shift_pde_id {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsOpen Ω)
    {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {X₁ X₂ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hu : ContDiffOn ℝ 4 u Ω) (hg : ContDiffOn ℝ 2 g Ω)
    (hX₁ : ContDiffOn ℝ 3 X₁ Ω) (hX₂ : ContDiffOn ℝ 2 X₂ Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x) (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) :
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (mongeAmpereHessian u x)⁻¹ i j *
        fderiv ℝ (fderiv ℝ (shiftDir2 X₁ X₂ u)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      jacobiShiftRHS u g X₁ X₂ x := by
  have hu1 : ContDiffOn ℝ 3 (fderiv ℝ u) Ω :=
    hu.fderiv_of_isOpen (m := 3) hΩ (by norm_num)
  have hq_cd : ContDiffOn ℝ 3 (fun y ↦ fderiv ℝ u y (X₁ y)) Ω :=
    hu1.clm_apply hX₁
  have hw_exp : ∀ i j : Fin (m + 1),
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y)))) x (X₂ x)
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
        fderiv ℝ (fderiv ℝ (shiftDir2 X₁ X₂ u)) x
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) -
          (fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y))) x (EuclideanSpace.single i (1 : ℝ))
              (fderiv ℝ X₂ x (EuclideanSpace.single j (1 : ℝ))) +
            fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y))) x (EuclideanSpace.single j (1 : ℝ))
              (fderiv ℝ X₂ x (EuclideanSpace.single i (1 : ℝ))) +
            fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y)) x (fderiv ℝ (fderiv ℝ X₂) x
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))) :=
    fun i j ↦ by
      have hfd := fderiv_fderiv_directional_apply hΩ hq_cd hX₂ hx i j
      change fderiv ℝ (fderiv ℝ (shiftDir2 X₁ X₂ u)) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = _ at hfd
      linarith only [hfd]
  have hsub_sum :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (mongeAmpereHessian u x)⁻¹ i j *
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y)))) x (X₂ x)
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) =
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (mongeAmpereHessian u x)⁻¹ i j *
          fderiv ℝ (fderiv ℝ (shiftDir2 X₁ X₂ u)) x
            (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) -
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (mongeAmpereHessian u x)⁻¹ i j *
          (fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y))) x (EuclideanSpace.single i (1 : ℝ))
              (fderiv ℝ X₂ x (EuclideanSpace.single j (1 : ℝ))) +
            fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y))) x (EuclideanSpace.single j (1 : ℝ))
              (fderiv ℝ X₂ x (EuclideanSpace.single i (1 : ℝ))) +
            fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y)) x (fderiv ℝ (fderiv ℝ X₂) x
              (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))))) := by
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hw_exp i j]
  have hder_eq := jacobi_shift_pde_deriv_eq hΩ (X₂ := X₂) hu hg hX₁ hg_pos hdet hx _ rfl
  rw [hsub_sum] at hder_eq
  dsimp only [jacobiShiftRHS]
  have halg : ∀ a b c t : ℝ, a + (b - c) = t → b = t - a + c := fun a b c t h ↦ by linarith
  exact halg _ _ _ _ hder_eq

/-- Measurability of `jacobiShiftRHS u g X₁ X₂` on `Ω`. -/
public theorem jacobiShiftRHS_measurable {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsOpen Ω) {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {X₁ X₂ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hu : ContDiffOn ℝ 3 u Ω) (hg : ContDiffOn ℝ 2 g Ω)
    (hX₁ : ContDiffOn ℝ 3 X₁ Ω) (hX₂ : ContDiffOn ℝ 2 X₂ Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x) (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x) :
    AEStronglyMeasurable (jacobiShiftRHS u g X₁ X₂) (volume.restrict Ω) := by
  have hu3_cd : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ u)) Ω :=
    (hu.fderiv_of_isOpen (m := 2) hΩ (by norm_num)).fderiv_of_isOpen (m := 1) hΩ (by norm_num)
  have hH : ContinuousOn (mongeAmpereHessian u) Ω :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
      have heq : (fun x ↦ mongeAmpereHessian u x i j) = fun x ↦
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        ext x; simp [mongeAmpereHessian_apply]
      rw [heq]
      exact ((hu3_cd.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hc_inv : ContinuousOn (fun x ↦ (mongeAmpereHessian u x)⁻¹) Ω := by
    have heq : (fun x ↦ (mongeAmpereHessian u x)⁻¹) = fun x ↦
        (mongeAmpereHessian u x).det⁻¹ • (mongeAmpereHessian u x).adjugate := by
      ext x; rw [Matrix.inv_def, Ring.inverse_eq_inv]
    have hdet_inv : ContinuousOn (fun x ↦ (mongeAmpereHessian u x).det⁻¹) Ω :=
      ((Continuous.matrix_det continuous_id).comp_continuousOn hH).inv₀ fun x hx ↦ by
        dsimp only [Function.comp_def, id_eq]
        rw [det_mongeAmpereHessian, hdet x hx]; exact (hg_pos x hx).ne'
    have hadj : ContinuousOn (fun x ↦ (mongeAmpereHessian u x).adjugate) Ω :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
        simp only [Matrix.adjugate_apply]
        refine (Continuous.matrix_det continuous_id).comp_continuousOn ?_
        refine continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦ ?_
        by_cases hri : r = j
        · refine (continuousOn_const (c := if c = i then (1 : ℝ) else 0)).congr fun x _ ↦ ?_
          change Matrix.updateRow (mongeAmpereHessian u x) j (Pi.single i (1 : ℝ)) r c = _
          simp [Matrix.updateRow_apply, hri, Pi.single_apply]
        · refine (((continuous_apply c).comp (continuous_apply r)).comp_continuousOn hH).congr
            fun x _ ↦ ?_
          change Matrix.updateRow (mongeAmpereHessian u x) j (Pi.single i (1 : ℝ)) r c = _
          simp only [Matrix.updateRow_apply, hri, ↓reduceIte, Function.comp_apply]; rfl
    rw [heq]
    exact hdet_inv.smul hadj
  have hc_RHS : ContinuousOn (jacobiShiftRHS u g X₁ X₂) Ω := by
    have hu1 : ContinuousOn (fderiv ℝ u) Ω :=
      (hu.fderiv_of_isOpen (m := 2) hΩ (by norm_num)).continuousOn
    have hu2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω := hu3_cd.continuousOn
    have hu3 : ContinuousOn (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) Ω :=
      (hu3_cd.fderiv_of_isOpen (m := 0) hΩ (by norm_num)).continuousOn
    have hq_cd : ContDiffOn ℝ 2 (fun y ↦ fderiv ℝ u y (X₁ y)) Ω :=
      (hu.fderiv_of_isOpen (m := 2) hΩ (by norm_num)).clm_apply (hX₁.of_le (by norm_num))
    have hq1 : ContinuousOn (fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y))) Ω :=
      (hq_cd.fderiv_of_isOpen (m := 1) hΩ (by norm_num)).continuousOn
    have hq2 : ContinuousOn (fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y)))) Ω :=
      ((hq_cd.fderiv_of_isOpen (m := 1) hΩ (by norm_num)).fderiv_of_isOpen (m := 0) hΩ
        (by norm_num)).continuousOn
    have hg1 : ContinuousOn (fderiv ℝ g) Ω :=
      (hg.fderiv_of_isOpen (m := 1) hΩ (by norm_num)).continuousOn
    have hg2 : ContinuousOn (fderiv ℝ (fderiv ℝ g)) Ω :=
      ((hg.fderiv_of_isOpen (m := 1) hΩ (by norm_num)).fderiv_of_isOpen (m := 0) hΩ
        (by norm_num)).continuousOn
    have hX₁0 : ContinuousOn X₁ Ω := hX₁.continuousOn
    have hX₁1_cd : ContDiffOn ℝ 2 (fderiv ℝ X₁) Ω :=
      hX₁.fderiv_of_isOpen (m := 2) hΩ (by norm_num)
    have hX₁1 : ContinuousOn (fderiv ℝ X₁) Ω := hX₁1_cd.continuousOn
    have hX₁2_cd : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ X₁)) Ω :=
      hX₁1_cd.fderiv_of_isOpen (m := 1) hΩ (by norm_num)
    have hX₁2 : ContinuousOn (fderiv ℝ (fderiv ℝ X₁)) Ω := hX₁2_cd.continuousOn
    have hX₁3 : ContinuousOn (fderiv ℝ (fderiv ℝ (fderiv ℝ X₁))) Ω :=
      (hX₁2_cd.fderiv_of_isOpen (m := 0) hΩ (by norm_num)).continuousOn
    have hX₂0 : ContinuousOn X₂ Ω := hX₂.continuousOn
    have hX₂1_cd : ContDiffOn ℝ 1 (fderiv ℝ X₂) Ω :=
      hX₂.fderiv_of_isOpen (m := 1) hΩ (by norm_num)
    have hX₂1 : ContinuousOn (fderiv ℝ X₂) Ω := hX₂1_cd.continuousOn
    have hX₂2 : ContinuousOn (fderiv ℝ (fderiv ℝ X₂)) Ω :=
      (hX₂1_cd.fderiv_of_isOpen (m := 0) hΩ (by norm_num)).continuousOn
    have hH' : ContinuousOn (fun x ↦ Matrix.of fun i j ↦
        fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X₂ x)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
        ((hu3.clm_apply hX₂0).clm_apply continuousOn_const).clm_apply continuousOn_const
    have hsum_univ : ∀ (F : Fin (m + 1) → Euc m → ℝ),
        (∀ i : Fin (m + 1), ContinuousOn (F i) Ω) → ContinuousOn (fun x ↦ ∑ i, F i x) Ω := by
      intro F hF
      have : ∀ s : Finset (Fin (m + 1)), ContinuousOn (fun x ↦ ∑ i ∈ s, F i x) Ω := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert a s ha ih =>
          simpa only [Finset.sum_insert ha] using (hF a).fun_add ih
      exact this Finset.univ
    have hA_ent : ∀ i j, ContinuousOn (fun x ↦ (mongeAmpereHessian u x)⁻¹ i j) Ω := fun i j ↦
      (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hc_inv)
    have hH'_ent : ∀ i j, ContinuousOn (fun x ↦
        (Matrix.of fun r c ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X₂ x)
          (EuclideanSpace.single r 1) (EuclideanSpace.single c 1)) i j) Ω := fun i j ↦
      (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hH')
    have hA'_ent : ∀ i j, ContinuousOn (fun x ↦
        (-(mongeAmpereHessian u x)⁻¹ * (Matrix.of fun r c ↦
          fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X₂ x)
            (EuclideanSpace.single r 1) (EuclideanSpace.single c 1)) *
          (mongeAmpereHessian u x)⁻¹) i j) Ω := fun i j ↦ by
      have heq' : (fun x ↦ (-(mongeAmpereHessian u x)⁻¹ * (Matrix.of fun r c ↦
            fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X₂ x)
              (EuclideanSpace.single r 1) (EuclideanSpace.single c 1)) *
            (mongeAmpereHessian u x)⁻¹) i j) =
          fun x ↦ ∑ b : Fin (m + 1), (∑ a : Fin (m + 1),
            (-(mongeAmpereHessian u x)⁻¹ i a) *
              (Matrix.of fun r c ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X₂ x)
                (EuclideanSpace.single r 1) (EuclideanSpace.single c 1)) a b) *
            (mongeAmpereHessian u x)⁻¹ b j := by
        ext x; simp only [Matrix.mul_apply, Matrix.neg_apply]
      rw [heq']
      refine hsum_univ _ fun b ↦ ?_
      refine (hsum_univ _ fun a ↦ ((hA_ent i a).fun_neg).fun_mul (hH'_ent a b)).fun_mul
        (hA_ent b j)
    have hg_inv : ContinuousOn (fun x ↦ (g x)⁻¹) Ω :=
      hg.continuousOn.inv₀ fun x hx ↦ (hg_pos x hx).ne'
    have hT1 : ContinuousOn (fun x ↦ (g x)⁻¹ * (fderiv ℝ (fderiv ℝ g) x (X₂ x) (X₁ x) +
        fderiv ℝ g x (fderiv ℝ X₁ x (X₂ x))) -
        (g x)⁻¹ ^ 2 * fderiv ℝ g x (X₂ x) * fderiv ℝ g x (X₁ x)) Ω :=
      (hg_inv.fun_mul (((hg2.clm_apply hX₂0).clm_apply hX₁0).fun_add
        (hg1.clm_apply (hX₁1.clm_apply hX₂0)))).fun_sub
        (((hg_inv.fun_pow 2).fun_mul (hg1.clm_apply hX₂0)).fun_mul (hg1.clm_apply hX₁0))
    have hT2 : ContinuousOn (fun x ↦ 2 * ∑ j : Fin (m + 1),
        fderiv ℝ (fderiv ℝ X₁) x (X₂ x) (EuclideanSpace.single j 1) j) Ω :=
      continuousOn_const.fun_mul (hsum_univ _ fun j ↦
        (EuclideanSpace.proj j).continuous.comp_continuousOn
          (((hX₁2.clm_apply hX₂0).clm_apply continuousOn_const)))
    have hT3 : ContinuousOn (fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (-(mongeAmpereHessian u x)⁻¹ * (Matrix.of fun r c ↦
          fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X₂ x)
            (EuclideanSpace.single r 1) (EuclideanSpace.single c 1)) *
          (mongeAmpereHessian u x)⁻¹) i j *
          fderiv ℝ u x (fderiv ℝ (fderiv ℝ X₁) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) Ω :=
      hsum_univ _ fun i ↦ hsum_univ _ fun j ↦
        (hA'_ent i j).fun_mul (hu1.clm_apply
          ((hX₁2.clm_apply continuousOn_const).clm_apply continuousOn_const))
    have hT4 : ContinuousOn (fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (mongeAmpereHessian u x)⁻¹ i j *
          (fderiv ℝ (fderiv ℝ u) x (X₂ x) (fderiv ℝ (fderiv ℝ X₁) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
            fderiv ℝ u x (fderiv ℝ (fderiv ℝ (fderiv ℝ X₁)) x (X₂ x)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) Ω :=
      hsum_univ _ fun i ↦ hsum_univ _ fun j ↦
        (hA_ent i j).fun_mul
          (((hu2.clm_apply hX₂0).clm_apply
            ((hX₁2.clm_apply continuousOn_const).clm_apply continuousOn_const)).fun_add
            (hu1.clm_apply (((hX₁3.clm_apply hX₂0).clm_apply continuousOn_const).clm_apply
              continuousOn_const)))
    have hT5 : ContinuousOn (fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (-(mongeAmpereHessian u x)⁻¹ * (Matrix.of fun r c ↦
          fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (X₂ x)
            (EuclideanSpace.single r 1) (EuclideanSpace.single c 1)) *
          (mongeAmpereHessian u x)⁻¹) i j *
          fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y))) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω :=
      hsum_univ _ fun i ↦ hsum_univ _ fun j ↦
        (hA'_ent i j).fun_mul ((hq2.clm_apply continuousOn_const).clm_apply continuousOn_const)
    have hT6 : ContinuousOn (fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (mongeAmpereHessian u x)⁻¹ i j *
          (fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y))) x (EuclideanSpace.single i 1)
              (fderiv ℝ X₂ x (EuclideanSpace.single j 1)) +
            fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y))) x (EuclideanSpace.single j 1)
              (fderiv ℝ X₂ x (EuclideanSpace.single i 1)) +
            fderiv ℝ (fun y ↦ fderiv ℝ u y (X₁ y)) x (fderiv ℝ (fderiv ℝ X₂) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) Ω :=
      hsum_univ _ fun i ↦ hsum_univ _ fun j ↦
        (hA_ent i j).fun_mul
          ((((hq2.clm_apply continuousOn_const).clm_apply
              (hX₂1.clm_apply continuousOn_const)).fun_add
            ((hq2.clm_apply continuousOn_const).clm_apply
              (hX₂1.clm_apply continuousOn_const))).fun_add
            (hq1.clm_apply ((hX₂2.clm_apply continuousOn_const).clm_apply continuousOn_const)))
    change ContinuousOn (fun x ↦ _ - _ + _) Ω
    exact ((((hT1.fun_add hT2).fun_add hT3).fun_add hT4).fun_sub hT5).fun_add hT6
  exact hc_RHS.aestronglyMeasurable hΩ.measurableSet

end JacobiShiftPDE

end PaperLib.PDE
end
