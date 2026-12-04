/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.DirichletResolvent

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Approximating Forms, Normal Contractions, and Lattice Submodularity

Constructs Fukushima's approximating forms `Analysis.dirichletApproxForm` and proves the
normal contraction and lattice submodularity theorems for Beurling–Deny Dirichlet forms on
`MeasureTheory.Lp ℝ 2 μ`, under the standard Lean axioms:

1. **Approximating forms** (`Analysis.dirichletApproxForm`): symmetry, nonnegativity, continuity on
   `Lp ℝ 2 μ`, exact energy decomposition `energy_eq_dirichletApproxForm_add`, monotonicity in `β`,
   density of `G₁(L²)` in `DirichletEnergyVec`, strong `E₁`-convergence `β • G_β u → u`, and
   pointwise convergence `ℰ^{(β)}(u, u) → E u u`.
2. **Normal contractions & lattice submodularity**: normal contraction inequality on simple
   functions and all of `L²(μ)` (`dirichletApproxForm_comp_le`), Fukushima's normal contraction
   theorem (`IsBeurlingDenyDirichletForm.normalContraction_lp`,
   `IsBeurlingDenyDirichletForm.normalContraction`), closure under `|·|`, `⊔`, `⊓`, and
   submodularity of `E` and `E₁` (`energy_sup_add_energy_inf_le`, `energyOne_sup_add_inf_le`).

## Main declarations

* `Analysis.dirichletApproxForm`, `Analysis.dirichletApproxForm_def`,
  `Analysis.dirichletApproxForm_apply`, `Analysis.dirichletApproxForm_symm`,
  `Analysis.dirichletApproxForm_self_eq`, `Analysis.dirichletApproxForm_mono`.
* `Analysis.dense_range_dirichletResolvent`, `Analysis.tendsto_resolvent_energyOne`,
  `Analysis.tendsto_dirichletApproxForm`, `Analysis.tendsto_dirichletApproxForm_nat`.
* `Analysis.submarkovian_contraction_le`, `Analysis.dirichletApproxForm_comp_le`,
  `Analysis.IsBeurlingDenyDirichletForm.normalContraction_lp`,
  `Analysis.IsBeurlingDenyDirichletForm.normalContraction`,
  `Analysis.IsBeurlingDenyDirichletForm.abs_mem`,
  `Analysis.IsBeurlingDenyDirichletForm.energy_abs_le`,
  `Analysis.IsBeurlingDenyDirichletForm.sup_mem`,
  `Analysis.IsBeurlingDenyDirichletForm.inf_mem`,
  `Analysis.IsBeurlingDenyDirichletForm.energy_sup_add_energy_inf_le`,
  `Analysis.IsBeurlingDenyDirichletForm.energyOne_sup_add_inf_le`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Analysis

section ApproximatingFormsAndContractions

variable {X : Type*} [MeasurableSpace X]
variable {μ : Measure X} {D : Submodule ℝ (Lp ℝ 2 μ)} {E : D →ₗ[ℝ] D →ₗ[ℝ] ℝ}

/-- Fukushima's approximating form `ℰ^{(β)}(u, v) = β * ⟪u - β • G_β u, v⟫_{L²}` for `β > 0`. -/
noncomputable def dirichletApproxForm (hE : IsBeurlingDenyDirichletForm μ D E)
    {β : ℝ} (hβ : 0 < β) (u v : Lp ℝ 2 μ) : ℝ :=
  β * ⟪u - β • ((dirichletResolvent hE hβ u).toSub : Lp ℝ 2 μ), v⟫_ℝ

/-- Definitional unfolding of `dirichletApproxForm`. -/
theorem dirichletApproxForm_def (hE : IsBeurlingDenyDirichletForm μ D E)
    {β : ℝ} (hβ : 0 < β) (u v : Lp ℝ 2 μ) :
    dirichletApproxForm hE hβ u v =
      β * ⟪u - β • ((dirichletResolvent hE hβ u).toSub : Lp ℝ 2 μ), v⟫_ℝ := by rfl

/-- Evaluation formula for `dirichletApproxForm`. -/
@[simp, grind =]
theorem dirichletApproxForm_apply (hE : IsBeurlingDenyDirichletForm μ D E)
    {β : ℝ} (hβ : 0 < β) (u v : Lp ℝ 2 μ) :
    dirichletApproxForm hE hβ u v =
      β * ⟪u - β • ((dirichletResolvent hE hβ u).toSub : Lp ℝ 2 μ), v⟫_ℝ := by rfl

/-- Symmetry of the approximating form `dirichletApproxForm`. -/
theorem dirichletApproxForm_symm (hE : IsBeurlingDenyDirichletForm μ D E)
    {β : ℝ} (hβ : 0 < β) (u v : Lp ℝ 2 μ) :
    dirichletApproxForm hE hβ u v = dirichletApproxForm hE hβ v u := by
  simp only [dirichletApproxForm_apply, inner_sub_left, inner_smul_left, conj_trivial]
  rw [real_inner_comm u v, dirichletResolvent_symm hE hβ u v,
    real_inner_comm u ((dirichletResolvent hE hβ v).toSub : Lp ℝ 2 μ)]

/-- Pairing `dirichletApproxForm hE hβ u` against `v : D` equals
`β * E (G_β u) v`. -/
theorem dirichletApproxForm_apply_coe (hE : IsBeurlingDenyDirichletForm μ D E)
    {β : ℝ} (hβ : 0 < β) (u : Lp ℝ 2 μ) (v : D) :
    dirichletApproxForm hE hβ u (v : Lp ℝ 2 μ) =
      β * E (dirichletResolvent hE hβ u).toSub v := by
  rw [dirichletApproxForm_apply, inner_sub_left, inner_smul_left, conj_trivial]
  have hres := dirichletResolvent_inner_eq hE hβ u v
  have hsub : ⟪u, (v : Lp ℝ 2 μ)⟫_ℝ -
      β * ⟪((dirichletResolvent hE hβ u).toSub : Lp ℝ 2 μ), (v : Lp ℝ 2 μ)⟫_ℝ =
      E (dirichletResolvent hE hβ u).toSub v := by linarith
  rw [hsub]

/-- Exact diagonal representation of the approximating form:
`ℰ^{(β)}(u, u) = β * ‖u - β • G_β u‖² + E (β • G_β u) (β • G_β u)`. -/
theorem dirichletApproxForm_self_eq (hE : IsBeurlingDenyDirichletForm μ D E)
    {β : ℝ} (hβ : 0 < β) (u : Lp ℝ 2 μ) :
    dirichletApproxForm hE hβ u u =
      β * ‖u - β • ((dirichletResolvent hE hβ u).toSub : Lp ℝ 2 μ)‖ ^ 2 +
        E (β • (dirichletResolvent hE hβ u).toSub) (β • (dirichletResolvent hE hβ u).toSub) := by
  set w : D := β • (dirichletResolvent hE hβ u).toSub
  have hw_lp : (w : Lp ℝ 2 μ) = β • ((dirichletResolvent hE hβ u).toSub : Lp ℝ 2 μ) := by
    simp [w]
  have h1 : dirichletApproxForm hE hβ u u =
      dirichletApproxForm hE hβ u (u - (w : Lp ℝ 2 μ)) + dirichletApproxForm hE hβ u w := by
    simp only [dirichletApproxForm_apply, inner_sub_right]
    ring
  have h2 : dirichletApproxForm hE hβ u (u - (w : Lp ℝ 2 μ)) =
      β * ‖u - (w : Lp ℝ 2 μ)‖ ^ 2 := by
    rw [dirichletApproxForm_apply, hw_lp, real_inner_self_eq_norm_sq]
  have h3 : dirichletApproxForm hE hβ u w = E w w := by
    rw [dirichletApproxForm_apply_coe]
    simp only [w, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [h1, h2, h3, hw_lp]

/-- Nonnegativity of `dirichletApproxForm hE hβ u u`. -/
theorem dirichletApproxForm_nonneg (hE : IsBeurlingDenyDirichletForm μ D E)
    {β : ℝ} (hβ : 0 < β) (u : Lp ℝ 2 μ) :
    0 ≤ dirichletApproxForm hE hβ u u := by
  rw [dirichletApproxForm_self_eq]
  exact add_nonneg (mul_nonneg hβ.le (sq_nonneg _)) (hE.nonneg _)

/-- Continuity of `u ↦ dirichletApproxForm hE hβ u u` on `Lp ℝ 2 μ`. -/
theorem dirichletApproxForm_continuous (hE : IsBeurlingDenyDirichletForm μ D E)
    {β : ℝ} (hβ : 0 < β) :
    Continuous (fun u : Lp ℝ 2 μ ↦ dirichletApproxForm hE hβ u u) := by
  have hres : Continuous (fun u : Lp ℝ 2 μ ↦
      u - β • ((dirichletResolvent hE hβ u).toSub : Lp ℝ 2 μ)) := by
    simp_rw [← DirichletEnergyVec.toLpCLM_apply]
    exact continuous_id.sub
      (((DirichletEnergyVec.toLpCLM hE hβ).comp (dirichletResolvent hE hβ)).continuous.const_smul
        β)
  exact continuous_const.mul (hres.inner continuous_id)

/-- Exact energy decomposition for `u : D`:
`E u u = ℰ^{(β)}(u, u) + E (u - β G_β u) (u - β G_β u) + β * ‖u - β G_β u‖²`. -/
theorem energy_eq_dirichletApproxForm_add (hE : IsBeurlingDenyDirichletForm μ D E)
    {β : ℝ} (hβ : 0 < β) (u : D) :
    E u u = dirichletApproxForm hE hβ (u : Lp ℝ 2 μ) (u : Lp ℝ 2 μ) +
      E (u - β • (dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub)
        (u - β • (dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub) +
      β * ‖(u : Lp ℝ 2 μ) -
        β • ((dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub : Lp ℝ 2 μ)‖ ^ 2 := by
  set w : D := β • (dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub
  set r : D := u - w
  have hu : u = r + w := by change u = (u - w) + w; abel
  have hcross : E w r = β * ‖(u : Lp ℝ 2 μ) - (w : Lp ℝ 2 μ)‖ ^ 2 := by
    have hr := dirichletApproxForm_apply_coe hE hβ (u : Lp ℝ 2 μ) r
    have hEw_eq : E w r = β * E (dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub r := by
      simp [w, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hEw_eq, ← hr, dirichletApproxForm_apply]
    simp only [r, w, Submodule.coe_sub, Submodule.coe_smul, real_inner_self_eq_norm_sq]
  have hself := dirichletApproxForm_self_eq hE hβ (u : Lp ℝ 2 μ)
  have hEexp : E u u = E r r + 2 * E w r + E w w := by
    conv_lhs => rw [hu]
    simp only [map_add, LinearMap.add_apply, hE.symm r w]
    ring
  simp only [w, Submodule.coe_smul] at hself hcross
  linarith

/-- Energy upper bound `ℰ^{(β)}(u, u) ≤ E u u` for every `u : D` and `β > 0`. -/
theorem dirichletApproxForm_le_energy (hE : IsBeurlingDenyDirichletForm μ D E)
    {β : ℝ} (hβ : 0 < β) (u : D) :
    dirichletApproxForm hE hβ (u : Lp ℝ 2 μ) (u : Lp ℝ 2 μ) ≤ E u u := by
  have hdec := energy_eq_dirichletApproxForm_add hE hβ u
  have h1 : 0 ≤ E (u - β • (dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub)
      (u - β • (dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub) := hE.nonneg _
  have h2 : 0 ≤ β * ‖(u : Lp ℝ 2 μ) -
      β • ((dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub : Lp ℝ 2 μ)‖ ^ 2 :=
    mul_nonneg hβ.le (sq_nonneg _)
  linarith

/-- Monotonicity of the approximating forms: if `0 < α ≤ β`, then
`ℰ^{(α)}(u, u) ≤ ℰ^{(β)}(u, u)` for all `u : Lp ℝ 2 μ`. -/
theorem dirichletApproxForm_mono (hE : IsBeurlingDenyDirichletForm μ D E)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≤ β) (u : Lp ℝ 2 μ) :
    dirichletApproxForm hE hα u u ≤ dirichletApproxForm hE hβ u u := by
  set wα : D := α • (dirichletResolvent hE hα u).toSub
  set wβ : D := β • (dirichletResolvent hE hβ u).toSub
  have hgap := resolvent_variational_gap hE hα u wβ
  have hnonneg : 0 ≤ ‖(⟨wβ⟩ : DirichletEnergyVec hE hα) - α • dirichletResolvent hE hα u‖ ^ 2 :=
    sq_nonneg _
  have hJ : E wα wα + α * ‖(wα : Lp ℝ 2 μ) - u‖ ^ 2 ≤
      E wβ wβ + α * ‖(wβ : Lp ℝ 2 μ) - u‖ ^ 2 := by
    have hwa_sub : wα = (α • dirichletResolvent hE hα u).toSub := by
      rw [DirichletEnergyVec.toSub_smul]
    rw [hwa_sub]
    linarith [hgap, hnonneg]
  have hαeq : E wα wα + α * ‖(wα : Lp ℝ 2 μ) - u‖ ^ 2 = dirichletApproxForm hE hα u u := by
    simp only [wα, Submodule.coe_smul]
    rw [dirichletApproxForm_self_eq hE hα u, norm_sub_rev u _]
    ring
  have hβeq : E wβ wβ + β * ‖(wβ : Lp ℝ 2 μ) - u‖ ^ 2 = dirichletApproxForm hE hβ u u := by
    simp only [wβ, Submodule.coe_smul]
    rw [dirichletApproxForm_self_eq hE hβ u, norm_sub_rev u _]
    ring
  have hstep : α * ‖(wβ : Lp ℝ 2 μ) - u‖ ^ 2 ≤ β * ‖(wβ : Lp ℝ 2 μ) - u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hαβ (sq_nonneg _)
  linarith

/-- Density of the range of `G₁` in the Hilbert space `DirichletEnergyVec hE zero_lt_one`. -/
theorem dense_range_dirichletResolvent (hE : IsBeurlingDenyDirichletForm μ D E) :
    Dense (Set.range (dirichletResolvent hE zero_lt_one)) := by
  let H₁ := DirichletEnergyVec hE zero_lt_one
  let M : Submodule ℝ H₁ := LinearMap.range (dirichletResolvent hE zero_lt_one).toLinearMap
  have hK_eq : (M.topologicalClosure : Set H₁) =
      closure (Set.range (dirichletResolvent hE zero_lt_one)) := rfl
  refine dense_iff_closure_eq.mpr (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
  rw [← hK_eq]
  obtain ⟨p, hpK, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨0, M.topologicalClosure.zero_mem⟩ (Submodule.isClosed_topologicalClosure M).isComplete
    M.topologicalClosure.convex x
  have hle := (norm_eq_iInf_iff_real_inner_le_zero M.topologicalClosure.convex hpK).mp hmin
  have horth : ∀ f : Lp ℝ 2 μ, ⟪x - p, dirichletResolvent hE zero_lt_one f⟫_ℝ = 0 := by
    intro f
    have hmem : dirichletResolvent hE zero_lt_one f ∈ M.topologicalClosure :=
      M.le_topologicalClosure ⟨f, rfl⟩
    have h1 := hle (p + dirichletResolvent hE zero_lt_one f)
      (M.topologicalClosure.add_mem hpK hmem)
    have h2 := hle (p - dirichletResolvent hE zero_lt_one f)
      (M.topologicalClosure.sub_mem hpK hmem)
    simp only [add_sub_cancel_left] at h1
    simp only [sub_sub_cancel_left, inner_neg_right] at h2
    linarith
  have hzero : x - p = 0 := by
    have h0 := horth ((x - p).toSub : Lp ℝ 2 μ)
    rw [real_inner_comm, inner_dirichletResolvent_eq, real_inner_self_eq_norm_sq] at h0
    have hnorm : ((x - p).toSub : Lp ℝ 2 μ) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    exact DirichletEnergyVec.ext (Subtype.ext hnorm)
  have hxp : x = p := sub_eq_zero.mp hzero
  rw [hxp]
  exact hpK

private lemma norm_sq_resolvent_energyOne_le (hE : IsBeurlingDenyDirichletForm μ D E)
    {β : ℝ} (hβ : 0 < β) (u : D) :
    ‖(⟨β • (dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub⟩ :
      DirichletEnergyVec hE zero_lt_one)‖ ^ 2 ≤
      ‖(⟨u⟩ : DirichletEnergyVec hE zero_lt_one)‖ ^ 2 := by
  rw [DirichletEnergyVec.norm_sq_eq, DirichletEnergyVec.norm_sq_eq]
  have hE_le : E (β • (dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub)
      (β • (dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub) ≤ E u u := by
    have h1 := dirichletApproxForm_self_eq hE hβ (u : Lp ℝ 2 μ)
    have h2 := dirichletApproxForm_le_energy hE hβ u
    have h3 : 0 ≤ β * ‖(u : Lp ℝ 2 μ) -
        β • ((dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub : Lp ℝ 2 μ)‖ ^ 2 :=
      mul_nonneg hβ.le (sq_nonneg _)
    linarith
  have hL_le : ‖((β • (dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub : D) : Lp ℝ 2 μ)‖ ^ 2 ≤
      ‖(u : Lp ℝ 2 μ)‖ ^ 2 := by
    have hnorm := norm_dirichletResolvent_le hE hβ (u : Lp ℝ 2 μ)
    have h_eq : ‖((β • (dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub : D) : Lp ℝ 2 μ)‖ =
        β * ‖((dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub : Lp ℝ 2 μ)‖ := by
      rw [Submodule.coe_smul, norm_smul, Real.norm_of_nonneg hβ.le]
    have hsq : (β * ‖((dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub : Lp ℝ 2 μ)‖) ^ 2 ≤
        ‖(u : Lp ℝ 2 μ)‖ ^ 2 := pow_le_pow_left₀ (by positivity) hnorm 2
    rw [h_eq]
    rw [mul_pow] at hsq
    nlinarith
  linarith

private lemma norm_resolvent_range_sub_energyOne_le (hE : IsBeurlingDenyDirichletForm μ D E)
    {β : ℝ} (hβ : 1 ≤ β) (g : Lp ℝ 2 μ) :
    let u : D := (dirichletResolvent hE zero_lt_one g).toSub
    ‖(⟨β • (dirichletResolvent hE (lt_of_lt_of_le zero_lt_one hβ) (u : Lp ℝ 2 μ)).toSub⟩ :
        DirichletEnergyVec hE zero_lt_one) - ⟨u⟩‖ ^ 2 ≤
      (1 / β + 1 / β ^ 2) * ‖g - (u : Lp ℝ 2 μ)‖ ^ 2 := by
  intro u
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hid := dirichletResolvent_toSub_sub_toSub hE hβ_pos zero_lt_one g
  have hdiff : β • (dirichletResolvent hE hβ_pos (u : Lp ℝ 2 μ)).toSub - u =
      (dirichletResolvent hE hβ_pos ((u : Lp ℝ 2 μ) - g)).toSub := by
    have hlin : (dirichletResolvent hE hβ_pos (u : Lp ℝ 2 μ) - dirichletResolvent hE hβ_pos g) =
        dirichletResolvent hE hβ_pos ((u : Lp ℝ 2 μ) - g) := (map_sub _ _ _).symm
    have hsub := congrArg DirichletEnergyVec.toSub hlin
    rw [DirichletEnergyVec.toSub_sub] at hsub
    change (dirichletResolvent hE hβ_pos g).toSub - u =
        (1 - β) • (dirichletResolvent hE hβ_pos (u : Lp ℝ 2 μ)).toSub at hid
    have hneg : u - (dirichletResolvent hE hβ_pos g).toSub =
        (β - 1) • (dirichletResolvent hE hβ_pos (u : Lp ℝ 2 μ)).toSub := by
      calc u - (dirichletResolvent hE hβ_pos g).toSub
          = -((dirichletResolvent hE hβ_pos g).toSub - u) := by abel
        _ = -((1 - β) • (dirichletResolvent hE hβ_pos (u : Lp ℝ 2 μ)).toSub) :=
            congrArg Neg.neg hid
        _ = (β - 1) • (dirichletResolvent hE hβ_pos (u : Lp ℝ 2 μ)).toSub := by
            rw [← neg_smul, neg_sub]
    rw [sub_smul, one_smul] at hneg
    rw [← hsub]
    calc β • (dirichletResolvent hE hβ_pos (u : Lp ℝ 2 μ)).toSub - u
        = (β • (dirichletResolvent hE hβ_pos (u : Lp ℝ 2 μ)).toSub -
            (dirichletResolvent hE hβ_pos (u : Lp ℝ 2 μ)).toSub) +
          ((dirichletResolvent hE hβ_pos (u : Lp ℝ 2 μ)).toSub - u) := by abel
      _ = (u - (dirichletResolvent hE hβ_pos g).toSub) +
          ((dirichletResolvent hE hβ_pos (u : Lp ℝ 2 μ)).toSub - u) := by rw [← hneg]
      _ = (dirichletResolvent hE hβ_pos (u : Lp ℝ 2 μ)).toSub -
          (dirichletResolvent hE hβ_pos g).toSub := by abel
  set h : Lp ℝ 2 μ := (u : Lp ℝ 2 μ) - g
  have hvec : (⟨β • (dirichletResolvent hE hβ_pos (u : Lp ℝ 2 μ)).toSub⟩ :
      DirichletEnergyVec hE zero_lt_one) - ⟨u⟩ =
      ⟨(dirichletResolvent hE hβ_pos h).toSub⟩ :=
    DirichletEnergyVec.ext (by simp [hdiff])
  rw [hvec, DirichletEnergyVec.norm_sq_eq, one_mul]
  have hB := mul_norm_sq_dirichletResolvent_le hE hβ_pos h
  rw [DirichletEnergyVec.norm_sq_eq] at hB
  have hE_bound : E (dirichletResolvent hE hβ_pos h).toSub
      (dirichletResolvent hE hβ_pos h).toSub ≤ (1 / β) * ‖h‖ ^ 2 := by
    have hnn :
        0 ≤ β * (β * ‖((dirichletResolvent hE hβ_pos h).toSub : Lp ℝ 2 μ)‖ ^ 2) := by
      positivity
    rw [mul_add] at hB
    have h1 : β * E (dirichletResolvent hE hβ_pos h).toSub
        (dirichletResolvent hE hβ_pos h).toSub ≤ ‖h‖ ^ 2 := by linarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hβ_pos]
    linarith
  have hL_bound : ‖((dirichletResolvent hE hβ_pos h).toSub : Lp ℝ 2 μ)‖ ^ 2 ≤
      (1 / β ^ 2) * ‖h‖ ^ 2 := by
    have h2 := norm_dirichletResolvent_le hE hβ_pos h
    have hsq : (β * ‖((dirichletResolvent hE hβ_pos h).toSub : Lp ℝ 2 μ)‖) ^ 2 ≤ ‖h‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hβ_pos.le (norm_nonneg _)) h2 2
    rw [mul_pow] at hsq
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hβ_pos)]
    linarith
  have hsym : ‖h‖ ^ 2 = ‖g - (u : Lp ℝ 2 μ)‖ ^ 2 := by
    simpa [h] using norm_sub_rev (u : Lp ℝ 2 μ) g
  rw [← hsym]
  linarith

/-- Strong `E₁`-convergence `β • G_β u → u` as `β → ∞` for every `u : D`. -/
theorem tendsto_resolvent_energyOne (hE : IsBeurlingDenyDirichletForm μ D E) (u : D) :
    Tendsto (fun β : ℝ ↦ if hβ : 0 < β then
        (⟨β • (dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub⟩ :
          DirichletEnergyVec hE zero_lt_one)
      else 0) atTop (𝓝 ⟨u⟩) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨wVec, hdist, g, rfl⟩ := Metric.dense_iff.mp (dense_range_dirichletResolvent hE)
    (⟨u⟩ : DirichletEnergyVec hE zero_lt_one) (ε / 3) (by positivity)
  set wVec : DirichletEnergyVec hE zero_lt_one := dirichletResolvent hE zero_lt_one g
  have hwg : ‖⟨u⟩ - wVec‖ < ε / 3 := by
    simpa [Metric.mem_ball, dist_eq_norm, wVec, norm_sub_rev] using hdist
  set C : ℝ := ‖g - (wVec.toSub : Lp ℝ 2 μ)‖ ^ 2
  obtain ⟨B, hB⟩ : ∃ B : ℝ, 1 ≤ B ∧ (1 / B + 1 / B ^ 2) * C < (ε / 3) ^ 2 := by
    refine ⟨max 1 (2 * (C + 1) / (ε / 3) ^ 2), le_max_left _ _, ?_⟩
    set M := max 1 (2 * (C + 1) / (ε / 3) ^ 2)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    have hM2 : 2 * (C + 1) / (ε / 3) ^ 2 ≤ M := le_max_right _ _
    have hdiv : 1 / M + 1 / M ^ 2 ≤ 2 / M := by
      have hsq : M ≤ M ^ 2 := by nlinarith
      have hinv : 1 / M ^ 2 ≤ 1 / M := one_div_le_one_div_of_le hM_pos hsq
      rw [show (2 : ℝ) / M = 1 / M + 1 / M by ring]
      linarith
    have h2M : (2 / M) * C < (ε / 3) ^ 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hM_pos]
      have hmul : 2 * (C + 1) ≤ M * (ε / 3) ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos (by positivity : 0 < ε / 3))).mp hM2
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)) h2M
  refine ⟨B, fun β hβB ↦ ?_⟩
  have hβ1 : 1 ≤ β := hB.1.trans hβB
  have hβ0 : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  rw [dite_eq_left_of_eq_true (eq_true hβ0), dist_eq_norm]
  set T : D → DirichletEnergyVec hE zero_lt_one :=
    fun v ↦ ⟨β • (dirichletResolvent hE hβ0 (v : Lp ℝ 2 μ)).toSub⟩
  have hT_lin : T u - T wVec.toSub = T (u - wVec.toSub) := by
    apply DirichletEnergyVec.ext
    simp [T, map_sub, smul_sub]
  have hT_contr : ‖T u - T wVec.toSub‖ ≤ ‖(⟨u⟩ : DirichletEnergyVec hE zero_lt_one) - wVec‖ := by
    rw [hT_lin]
    have hsq := norm_sq_resolvent_energyOne_le hE hβ0 (u - wVec.toSub)
    have hsub : (⟨u - wVec.toSub⟩ : DirichletEnergyVec hE zero_lt_one) = ⟨u⟩ - wVec :=
      DirichletEnergyVec.ext (by simp)
    rw [hsub] at hsq
    nlinarith [norm_nonneg (T (u - wVec.toSub)),
      norm_nonneg ((⟨u⟩ : DirichletEnergyVec hE zero_lt_one) - wVec)]
  have hT_range : ‖T wVec.toSub - wVec‖ < ε / 3 := by
    have hsq := norm_resolvent_range_sub_energyOne_le hE hβ1 g
    have hdec : (1 / β + 1 / β ^ 2) * C ≤ (1 / B + 1 / B ^ 2) * C := by
      refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (sq_nonneg _)
      · exact one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one hB.1) hβB
      · exact one_div_le_one_div_of_le (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hB.1))
          (pow_le_pow_left₀ (le_trans zero_le_one hB.1) hβB 2)
    have hlt : ‖T wVec.toSub - wVec‖ ^ 2 < (ε / 3) ^ 2 :=
      lt_of_le_of_lt (hsq.trans hdec) hB.2
    nlinarith [norm_nonneg (T wVec.toSub - wVec), hε]
  have hadd : T u - ⟨u⟩ = (T u - T wVec.toSub) + (T wVec.toSub - wVec) + (wVec - ⟨u⟩) := by
    abel
  calc ‖T u - ⟨u⟩‖
      = ‖(T u - T wVec.toSub) + (T wVec.toSub - wVec) + (wVec - ⟨u⟩)‖ := by rw [hadd]
    _ ≤ ‖T u - T wVec.toSub‖ + ‖T wVec.toSub - wVec‖ + ‖wVec - ⟨u⟩‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖(⟨u⟩ : DirichletEnergyVec hE zero_lt_one) - wVec‖ + ‖T wVec.toSub - wVec‖ +
          ‖(⟨u⟩ : DirichletEnergyVec hE zero_lt_one) - wVec‖ := by
        rw [norm_sub_rev wVec ⟨u⟩]
        exact add_le_add (add_le_add hT_contr le_rfl) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Pointwise convergence of the approximating forms `ℰ^{(β)}(u, u) → E u u` as `β → ∞`. -/
theorem tendsto_dirichletApproxForm (hE : IsBeurlingDenyDirichletForm μ D E) (u : D) :
    Tendsto (fun β : ℝ ↦
        if hβ : 0 < β then dirichletApproxForm hE hβ (u : Lp ℝ 2 μ) (u : Lp ℝ 2 μ) else 0)
      atTop (𝓝 (E u u)) := by
  let H₁ := DirichletEnergyVec hE zero_lt_one
  let f : ℝ → H₁ := fun β ↦ if hβ : 0 < β then
      (⟨β • (dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub⟩ : H₁) else 0
  have hf_lim : Tendsto f atTop (𝓝 ⟨u⟩) := tendsto_resolvent_energyOne hE u
  have hcont_lp : Continuous (fun v : H₁ ↦ ‖(v.toSub : Lp ℝ 2 μ)‖ ^ 2) := by
    simp_rw [← DirichletEnergyVec.toLpCLM_apply]
    exact ((DirichletEnergyVec.toLpCLM hE zero_lt_one).continuous.norm).pow 2
  have hcont_h1 : Continuous (fun v : H₁ ↦ ‖v‖ ^ 2) := continuous_norm.pow 2
  have hE_lim : Tendsto (fun β : ℝ ↦ E (f β).toSub (f β).toSub) atTop (𝓝 (E u u)) := by
    have heq (v : H₁) : E v.toSub v.toSub = ‖v‖ ^ 2 - ‖(v.toSub : Lp ℝ 2 μ)‖ ^ 2 := by
      rw [DirichletEnergyVec.norm_sq_eq, one_mul]; ring
    simp_rw [heq]
    have hdiff := (hcont_h1.continuousAt.tendsto.comp hf_lim).sub
      (hcont_lp.continuousAt.tendsto.comp hf_lim)
    have htarget : ‖(⟨u⟩ : H₁)‖ ^ 2 - ‖(u : Lp ℝ 2 μ)‖ ^ 2 = E u u := by
      rw [DirichletEnergyVec.norm_sq_eq, one_mul]; ring
    rwa [htarget] at hdiff
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hE_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    dsimp only [f]
    rw [dite_eq_left_of_eq_true (eq_true hβ), dite_eq_left_of_eq_true (eq_true hβ)]
    rw [dirichletApproxForm_self_eq hE hβ (u : Lp ℝ 2 μ)]
    linarith [mul_nonneg hβ.le
      (sq_nonneg ‖(u : Lp ℝ 2 μ) -
        β • ((dirichletResolvent hE hβ (u : Lp ℝ 2 μ)).toSub : Lp ℝ 2 μ)‖)]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [dite_eq_left_of_eq_true (eq_true hβ)]
    exact dirichletApproxForm_le_energy hE hβ u

/-- Natural-number sequence convergence `ℰ^{(n + 1)}(u, u) → E u u`. -/
theorem tendsto_dirichletApproxForm_nat (hE : IsBeurlingDenyDirichletForm μ D E) (u : D) :
    Tendsto (fun n : ℕ ↦
        dirichletApproxForm hE (Nat.cast_add_one_pos n) (u : Lp ℝ 2 μ) (u : Lp ℝ 2 μ))
      atTop (𝓝 (E u u)) := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hcomp := (tendsto_dirichletApproxForm hE u).comp hcast
  refine hcomp.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_def]
  rw [dite_eq_left_of_eq_true (eq_true (Nat.cast_add_one_pos n))]

private lemma finset_symm_contraction_le {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (p : ι → ι → ℝ) (hp_symm : ∀ i ∈ S, ∀ j ∈ S, p i j = p j i)
    (hp_nonneg : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ p i j)
    (hp_row : ∀ i ∈ S, ∑ j ∈ S, p i j ≤ a i) {r s : ι → ℝ}
    (hrs_diff : ∀ i ∈ S, ∀ j ∈ S, (r i - r j) ^ 2 ≤ (s i - s j) ^ 2)
    (hrs_sq : ∀ i ∈ S, (r i) ^ 2 ≤ (s i) ^ 2) :
    ∑ i ∈ S, a i * (r i) ^ 2 - ∑ i ∈ S, ∑ j ∈ S, p i j * (r i * r j) ≤
      ∑ i ∈ S, a i * (s i) ^ 2 - ∑ i ∈ S, ∑ j ∈ S, p i j * (s i * s j) := by
  have hid (q : ι → ℝ) :
      ∑ i ∈ S, a i * (q i) ^ 2 - ∑ i ∈ S, ∑ j ∈ S, p i j * (q i * q j) =
        (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S, p i j * (q i - q j) ^ 2 +
          ∑ i ∈ S, (a i - ∑ j ∈ S, p i j) * (q i) ^ 2 := by
    have h1 : ∑ i ∈ S, ∑ j ∈ S, p i j * (q i - q j) ^ 2 =
        ∑ i ∈ S, (∑ j ∈ S, p i j) * (q i) ^ 2 +
          ∑ j ∈ S, (∑ i ∈ S, p i j) * (q j) ^ 2 -
          2 * ∑ i ∈ S, ∑ j ∈ S, p i j * (q i * q j) := by
      have hexp (i j : ι) : p i j * (q i - q j) ^ 2 =
          p i j * (q i) ^ 2 + p i j * (q j) ^ 2 - 2 * (p i j * (q i * q j)) := by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      congr 1
      · simp_rw [← Finset.sum_mul]
      · rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul]
    have h2 : ∑ j ∈ S, (∑ i ∈ S, p i j) * (q j) ^ 2 =
        ∑ i ∈ S, (∑ j ∈ S, p i j) * (q i) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ hp_symm j hj i hi
    have h3 : ∑ i ∈ S, (a i - ∑ j ∈ S, p i j) * (q i) ^ 2 =
        ∑ i ∈ S, a i * (q i) ^ 2 - ∑ i ∈ S, (∑ j ∈ S, p i j) * (q i) ^ 2 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  rw [hid r, hid s]
  refine add_le_add ?_ ?_
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦
      Finset.sum_le_sum fun j hj ↦ ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_left (hrs_diff i hi j hj) (hp_nonneg i hi j hj)
  · refine Finset.sum_le_sum fun i hi ↦ ?_
    exact mul_le_mul_of_nonneg_left (hrs_sq i hi) (sub_nonneg.mpr (hp_row i hi))

private lemma submarkovian_contraction_simpleFunc_le (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hSymm : ∀ f g : Lp ℝ 2 μ, ⟪T f, g⟫_ℝ = ⟪f, T g⟫_ℝ)
    (hMarkov : ∀ f : Lp ℝ 2 μ, (0 : X → ℝ) ≤ᵐ[μ] f → (f : X → ℝ) ≤ᵐ[μ] (1 : X → ℝ) →
      (0 : X → ℝ) ≤ᵐ[μ] (T f : X → ℝ) ∧ (T f : X → ℝ) ≤ᵐ[μ] (1 : X → ℝ))
    {φ : ℝ → ℝ} (hφ : ProbabilityTheory.IsNormalContraction φ) (u_s : Lp.simpleFunc ℝ 2 μ) :
    ⟪hφ.2.compLp hφ.1 (u_s : Lp ℝ 2 μ) - T (hφ.2.compLp hφ.1 (u_s : Lp ℝ 2 μ)),
        hφ.2.compLp hφ.1 (u_s : Lp ℝ 2 μ)⟫_ℝ ≤
      ⟪(u_s : Lp ℝ 2 μ) - T (u_s : Lp ℝ 2 μ), (u_s : Lp ℝ 2 μ)⟫_ℝ := by
  classical
  let f : MeasureTheory.SimpleFunc X ℝ := Lp.simpleFunc.toSimpleFunc u_s
  let S : Finset ℝ := f.range.erase 0
  let e : ℝ → Lp ℝ 2 μ := fun c ↦
    if hc : c ∈ S then
      indicatorConstLp 2 (f.measurableSet_preimage {c})
        (f.measure_preimage_lt_top_of_memLp two_ne_zero ENNReal.ofNat_ne_top
          (Lp.simpleFunc.memLp u_s) c (Finset.ne_of_mem_erase hc)).ne (1 : ℝ)
    else 0
  have he_ae (c : ℝ) (hc : c ∈ S) :
      (e c : X → ℝ) =ᵐ[μ] (f ⁻¹' {c}).indicator (fun _ ↦ (1 : ℝ)) := by
    simp only [e]
    split_ifs
    exact indicatorConstLp_coeFn
  have hsum_eq (r : ℝ → ℝ) (hr0 : r 0 = 0) :
      ((∑ c ∈ S, r c • e c : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] fun x ↦ r (f x) := by
    have hsm : ∀ c ∈ S, ((r c • e c : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
        fun x ↦ r c * (f ⁻¹' {c}).indicator (fun _ ↦ (1 : ℝ)) x := by
      intro c hc
      filter_upwards [Lp.coeFn_smul (r c) (e c), he_ae c hc] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [Lp.coeFn_fun_finsetSum S (fun c ↦ r c • e c),
      (ae_ball_iff (Finset.countable_toSet S)).mpr hsm] with x hx1 hx2
    rw [hx1]
    simp_rw [Finset.sum_congr rfl fun c hc ↦ hx2 c hc]
    by_cases hfx : f x = 0
    · rw [hfx, hr0]
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      rw [Set.indicator_of_notMem (by simp [hfx, (Finset.ne_of_mem_erase hc).symm]), mul_zero]
    · have hmem : f x ∈ S := Finset.mem_erase.mpr ⟨hfx, SimpleFunc.mem_range_self f x⟩
      rw [Finset.sum_eq_single (f x) (fun c _ hne ↦ by
        rw [Set.indicator_of_notMem (by simp [hne.symm]), mul_zero])
        (fun habs ↦ absurd hmem habs)]
      simp
  have hu_eq : (u_s : Lp ℝ 2 μ) = ∑ c ∈ S, c • e c := by
    refine Lp.ext ?_
    exact (Lp.simpleFunc.toSimpleFunc_eq_toFun u_s).symm.trans (hsum_eq id rfl).symm
  have hφu_eq : hφ.2.compLp hφ.1 (u_s : Lp ℝ 2 μ) = ∑ c ∈ S, φ c • e c := by
    refine Lp.ext ?_
    have hc1 := hφ.2.coeFn_compLp hφ.1 (u_s : Lp ℝ 2 μ)
    have hc2 : (fun x ↦ φ ((u_s : Lp ℝ 2 μ) x)) =ᵐ[μ] fun x ↦ φ (f x) := by
      filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun u_s] with x hx
      rw [hx]
    exact (hc1.trans hc2).trans (hsum_eq φ hφ.1).symm
  let a : ℝ → ℝ := fun c ↦ ‖e c‖ ^ 2
  let p : ℝ → ℝ → ℝ := fun c d ↦ ⟪T (e d), e c⟫_ℝ
  have h_orth {c d : ℝ} (hc : c ∈ S) (hd : d ∈ S) (hcd : c ≠ d) : ⟪e c, e d⟫_ℝ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [he_ae c hc, he_ae d hd] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial]
    by_cases hxc : x ∈ f ⁻¹' {c}
    · have hxd : x ∉ f ⁻¹' {d} := by
        intro hxd
        exact hcd (by simp_all)
      simp [hxc, hxd]
    · simp [hxc]
  have hform (r : ℝ → ℝ) :
      ⟪(∑ c ∈ S, r c • e c) - T (∑ c ∈ S, r c • e c), ∑ c ∈ S, r c • e c⟫_ℝ =
        ∑ c ∈ S, a c * (r c) ^ 2 - ∑ c ∈ S, ∑ d ∈ S, p c d * (r c * r d) := by
    rw [inner_sub_left]
    congr 1
    · simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Finset.sum_eq_single c (fun d hd hne ↦ by
        rw [h_orth hd hc hne, mul_zero]) (fun habs ↦ absurd hc habs)]
      rw [real_inner_self_eq_norm_sq]
      dsimp [a]
      ring
    · rw [map_sum]
      simp_rw [map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by
        dsimp [p]; ring
  have hp_symm : ∀ c ∈ S, ∀ d ∈ S, p c d = p d c := fun c _ d _ ↦ by
    dsimp [p]; rw [hSymm (e d) (e c), real_inner_comm]
  have hp_nonneg : ∀ c ∈ S, ∀ d ∈ S, 0 ≤ p c d := fun c hc d hd ↦ by
    have hd0 : (0 : X → ℝ) ≤ᵐ[μ] e d := (he_ae d hd).mono fun x hx ↦ by
      change (0 : ℝ) ≤ (e d : X → ℝ) x; rw [hx]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hd1 : (e d : X → ℝ) ≤ᵐ[μ] (1 : X → ℝ) := (he_ae d hd).mono fun x hx ↦ by
      change (e d : X → ℝ) x ≤ 1; rw [hx]
      by_cases hxd : x ∈ f ⁻¹' {d} <;> simp [hxd]
    dsimp [p]; rw [L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [(hMarkov (e d) hd0 hd1).1, he_ae c hc] with x hx1 hx2
    rw [RCLike.inner_apply, conj_trivial, hx2]
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x) hx1
  have hp_row : ∀ c ∈ S, ∑ d ∈ S, p c d ≤ a c := fun c hc ↦ by
    have hsum_ae : ((∑ d ∈ S, e d : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
        fun x ↦ ∑ d ∈ S, (f ⁻¹' {d}).indicator (fun _ ↦ (1 : ℝ)) x := by
      filter_upwards [Lp.coeFn_fun_finsetSum S e,
        (ae_ball_iff (Finset.countable_toSet S)).mpr he_ae] with x hx1 hx2
      rw [hx1]
      exact Finset.sum_congr rfl fun d hd ↦ hx2 d hd
    have hf0 : (0 : X → ℝ) ≤ᵐ[μ] (∑ d ∈ S, e d : Lp ℝ 2 μ) :=
      hsum_ae.mono fun x hx ↦ by
        change (0 : ℝ) ≤ (∑ d ∈ S, e d : Lp ℝ 2 μ) x; rw [hx]
        exact Finset.sum_nonneg fun d _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hf1 : ((∑ d ∈ S, e d : Lp ℝ 2 μ) : X → ℝ) ≤ᵐ[μ] (1 : X → ℝ) := by
      filter_upwards [hsum_ae] with x hx
      change (∑ d ∈ S, e d : Lp ℝ 2 μ) x ≤ 1
      rw [hx]
      by_cases hxS : f x ∈ S
      · rw [Finset.sum_eq_single (f x) (fun d _ hne ↦ by
          rw [Set.indicator_of_notMem (by simp [hne.symm])]) (fun habs ↦ absurd hxS habs)]
        simp
      · rw [Finset.sum_eq_zero fun d hd ↦ by
          rw [Set.indicator_of_notMem (by
            intro hmem
            have : d = f x := (by simpa using hmem : f x = d).symm
            exact hxS (this ▸ hd))]]
        exact zero_le_one
    have hrow_eq : ∑ d ∈ S, p c d = ⟪T (∑ d ∈ S, e d), e c⟫_ℝ := by
      dsimp [p]; rw [map_sum, sum_inner]
    rw [hrow_eq, L2.inner_def]
    dsimp [a]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_mono_ae
      (L2.integrable_inner _ (e c)) (L2.integrable_inner (e c) (e c)) ?_
    filter_upwards [(hMarkov _ hf0 hf1).2, he_ae c hc] with x hmx hex
    simp only [RCLike.inner_apply, conj_trivial, hex]
    by_cases hxc : x ∈ f ⁻¹' {c}
    · simp only [Set.indicator_of_mem hxc, mul_one, one_mul]; exact hmx
    · simp [Set.indicator_of_notMem hxc]
  have hform_id := hform id
  dsimp only [id_eq] at hform_id
  rw [hφu_eq, hu_eq, hform φ, hform_id]
  refine finset_symm_contraction_le S a p hp_symm hp_nonneg hp_row
    (fun c _ d _ ↦ ?_) (fun c _ ↦ ?_)
  · have hlip := ((ProbabilityTheory.isNormalContraction_iff_abs_sub_le _).mp hφ).2 c d
    nlinarith [sq_abs (φ c - φ d), sq_abs (c - d), abs_nonneg (φ c - φ d), abs_nonneg (c - d)]
  · have hlip := ((ProbabilityTheory.isNormalContraction_iff_abs_sub_le _).mp hφ).2 c 0
    rw [hφ.1, sub_zero, sub_zero] at hlip
    nlinarith [sq_abs (φ c), sq_abs c, abs_nonneg (φ c), abs_nonneg c]

/-- Contraction inequality for any symmetric sub-Markovian continuous linear operator `T` on
`Lp ℝ 2 μ` and any normal contraction `φ`: `⟪φ ∘ u - T (φ ∘ u), φ ∘ u⟫ ≤ ⟪u - T u, u⟫`. -/
theorem submarkovian_contraction_le (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hSymm : ∀ f g : Lp ℝ 2 μ, ⟪T f, g⟫_ℝ = ⟪f, T g⟫_ℝ)
    (hMarkov : ∀ f : Lp ℝ 2 μ, (0 : X → ℝ) ≤ᵐ[μ] f → (f : X → ℝ) ≤ᵐ[μ] (1 : X → ℝ) →
      (0 : X → ℝ) ≤ᵐ[μ] (T f : X → ℝ) ∧ (T f : X → ℝ) ≤ᵐ[μ] (1 : X → ℝ))
    {φ : ℝ → ℝ} (hφ : ProbabilityTheory.IsNormalContraction φ) (u : Lp ℝ 2 μ) :
    ⟪hφ.2.compLp hφ.1 u - T (hφ.2.compLp hφ.1 u), hφ.2.compLp hφ.1 u⟫_ℝ ≤
      ⟪u - T u, u⟫_ℝ := by
  have hcont : Continuous (fun w : Lp ℝ 2 μ ↦ ⟪w - T w, w⟫_ℝ) :=
    (continuous_id.sub T.continuous).inner continuous_id
  have hclosed : IsClosed {w : Lp ℝ 2 μ |
      ⟪hφ.2.compLp hφ.1 w - T (hφ.2.compLp hφ.1 w), hφ.2.compLp hφ.1 w⟫_ℝ ≤ ⟪w - T w, w⟫_ℝ} :=
    isClosed_le (hcont.comp (hφ.2.continuous_compLp hφ.1)) hcont
  have hdense : Dense (Lp.simpleFunc ℝ 2 μ : Set (Lp ℝ 2 μ)) :=
    Lp.simpleFunc.dense ENNReal.ofNat_ne_top
  have hsub : (Lp.simpleFunc ℝ 2 μ : Set (Lp ℝ 2 μ)) ⊆ {w : Lp ℝ 2 μ |
      ⟪hφ.2.compLp hφ.1 w - T (hφ.2.compLp hφ.1 w), hφ.2.compLp hφ.1 w⟫_ℝ ≤ ⟪w - T w, w⟫_ℝ} :=
    fun w hw ↦ submarkovian_contraction_simpleFunc_le T hSymm hMarkov hφ ⟨w, hw⟩
  exact (closure_minimal hsub hclosed) (hdense u)

/-- Normal contraction inequality on the approximating forms `ℰ^{(β)}` for all `u ∈ L²(μ)`:
`ℰ^{(β)}(φ ∘ u, φ ∘ u) ≤ ℰ^{(β)}(u, u)`. -/
theorem dirichletApproxForm_comp_le (hE : IsBeurlingDenyDirichletForm μ D E)
    {β : ℝ} (hβ : 0 < β) {φ : ℝ → ℝ} (hφ : ProbabilityTheory.IsNormalContraction φ)
    (u : Lp ℝ 2 μ) :
    dirichletApproxForm hE hβ (hφ.2.compLp hφ.1 u) (hφ.2.compLp hφ.1 u) ≤
      dirichletApproxForm hE hβ u u := by
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    β • ((DirichletEnergyVec.toLpCLM hE hβ).comp (dirichletResolvent hE hβ))
  have hT_apply (f : Lp ℝ 2 μ) :
      T f = β • ((dirichletResolvent hE hβ f).toSub : Lp ℝ 2 μ) := by
    simp only [T, smul_apply, ContinuousLinearMap.comp_apply,
      DirichletEnergyVec.toLpCLM_apply]
  have hSymm : ∀ f g : Lp ℝ 2 μ, ⟪T f, g⟫_ℝ = ⟪f, T g⟫_ℝ := fun f g ↦ by
    simp only [hT_apply, inner_smul_left, inner_smul_right, conj_trivial,
      dirichletResolvent_symm hE hβ f g]
  have hMarkov : ∀ f : Lp ℝ 2 μ, (0 : X → ℝ) ≤ᵐ[μ] f → (f : X → ℝ) ≤ᵐ[μ] (1 : X → ℝ) →
      (0 : X → ℝ) ≤ᵐ[μ] (T f : X → ℝ) ∧ (T f : X → ℝ) ≤ᵐ[μ] (1 : X → ℝ) := fun f hf0 hf1 ↦ by
    simpa only [hT_apply] using dirichletResolvent_ae_nonneg_le_one hE hβ hf0 hf1
  simpa only [dirichletApproxForm_apply, hT_apply] using
    mul_le_mul_of_nonneg_left (submarkovian_contraction_le T hSymm hMarkov hφ u) hβ.le

/-- **Fukushima's Normal Contraction Theorem** (in `Lp` equality form):
for every normal contraction `φ` (`φ 0 = 0`, `1`-Lipschitz) and every `u ∈ D`,
the composition `φ ∘ u` belongs to `D` and satisfies `E (φ ∘ u) (φ ∘ u) ≤ E u u`. -/
theorem IsBeurlingDenyDirichletForm.normalContraction_lp
    (hE : IsBeurlingDenyDirichletForm μ D E) {φ : ℝ → ℝ}
    (hφ : ProbabilityTheory.IsNormalContraction φ) (u : D) :
    ∃ u_φ : D, (u_φ : Lp ℝ 2 μ) = hφ.2.compLp hφ.1 (u : Lp ℝ 2 μ) ∧ E u_φ u_φ ≤ E u u := by
  let H₁ := DirichletEnergyVec hE zero_lt_one
  let f : Lp ℝ 2 μ := hφ.2.compLp hφ.1 (u : Lp ℝ 2 μ)
  let v : ℕ → H₁ := fun n ↦
    ⟨((n : ℝ) + 1) • (dirichletResolvent hE (Nat.cast_add_one_pos n) f).toSub⟩
  have hf_norm : ‖f‖ ≤ ‖(u : Lp ℝ 2 μ)‖ := by
    simpa [f] using hφ.2.norm_compLp_le hφ.1 (u : Lp ℝ 2 μ)
  have hv_approx (n : ℕ) :
      ((n : ℝ) + 1) * ‖f - ((v n).toSub : Lp ℝ 2 μ)‖ ^ 2 + E (v n).toSub (v n).toSub ≤ E u u := by
    have h1 := dirichletApproxForm_self_eq hE (Nat.cast_add_one_pos n) f
    have h2 := dirichletApproxForm_comp_le hE (Nat.cast_add_one_pos n) hφ (u : Lp ℝ 2 μ)
    have h3 := dirichletApproxForm_le_energy hE (Nat.cast_add_one_pos n) u
    change ((n : ℝ) + 1) * ‖f - ((n : ℝ) + 1) •
        ((dirichletResolvent hE (Nat.cast_add_one_pos n) f).toSub : Lp ℝ 2 μ)‖ ^ 2 +
      E (((n : ℝ) + 1) • (dirichletResolvent hE (Nat.cast_add_one_pos n) f).toSub)
        (((n : ℝ) + 1) • (dirichletResolvent hE (Nat.cast_add_one_pos n) f).toSub) ≤ E u u
    rw [← h1]
    exact h2.trans h3
  have hv_lp (n : ℕ) : ‖((v n).toSub : Lp ℝ 2 μ)‖ ≤ ‖f‖ := by
    have h := norm_dirichletResolvent_le hE (Nat.cast_add_one_pos n) f
    change ‖((n : ℝ) + 1) • ((dirichletResolvent hE (Nat.cast_add_one_pos n) f).toSub :
        Lp ℝ 2 μ)‖ ≤ ‖f‖
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_add_one_pos n).le]
    exact h
  have hv_norm_sq (n : ℕ) : ‖v n‖ ^ 2 ≤ E u u + ‖((v n).toSub : Lp ℝ 2 μ)‖ ^ 2 := by
    rw [DirichletEnergyVec.norm_sq_eq, one_mul]
    have h0 : 0 ≤ ((n : ℝ) + 1) * ‖f - ((v n).toSub : Lp ℝ 2 μ)‖ ^ 2 :=
      mul_nonneg (Nat.cast_add_one_pos n).le (sq_nonneg _)
    linarith [hv_approx n]
  let R : ℝ := Real.sqrt (E u u + ‖(u : Lp ℝ 2 μ)‖ ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hv_ball (n : ℕ) : v n ∈ Metric.closedBall (0 : H₁) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖((v n).toSub : Lp ℝ 2 μ)‖ ^ 2 ≤ ‖(u : Lp ℝ 2 μ)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((hv_lp n).trans hf_norm) 2
    have h2 : ‖v n‖ ^ 2 ≤ R ^ 2 := by
      rw [Real.sq_sqrt (add_nonneg (hE.nonneg u) (sq_nonneg _))]
      linarith [hv_norm_sq n]
    nlinarith [norm_nonneg (v n), hR_nonneg]
  have hv_l2_tendsto : Tendsto (fun n ↦ ((v n).toSub : Lp ℝ 2 μ)) atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun n ↦ ‖((v n).toSub : Lp ℝ 2 μ) - f‖ ^ 2) atTop (𝓝 0) := by
      have hupper : Tendsto (fun n : ℕ ↦ E u u * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa using
          (tendsto_const_nhds (x := E u u)).mul
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hupper
      rw [norm_sub_rev, ← div_eq_mul_inv, le_div_iff₀ (Nat.cast_add_one_pos n)]
      have h0 : 0 ≤ E (v n).toSub (v n).toSub := hE.nonneg _
      linarith [hv_approx n]
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have h_refl := TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (H := H₁)
  have h_wcompact : IsCompact (toWeakSpace ℝ H₁ '' Metric.closedBall (0 : H₁) R) :=
    TauCeti.isCompact_toWeakSpace_closedBall h_refl 0 R
  have h_seq : IsSeqCompact (toWeakSpace ℝ H₁ '' Metric.closedBall (0 : H₁) R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact h_wcompact
  obtain ⟨w_weak, ⟨w₀, hw₀_ball, rfl⟩, σ, hσ, hw_lim⟩ :=
    h_seq (fun n ↦ Set.mem_image_of_mem _ (hv_ball n))
  have hw₀_eq : (w₀.toSub : Lp ℝ 2 μ) = f := by
    have hinner : ∀ g : Lp ℝ 2 μ, ⟪g, (w₀.toSub : Lp ℝ 2 μ)⟫_ℝ = ⟪g, f⟫_ℝ := by
      intro g
      let ℓ : StrongDual ℝ H₁ :=
        (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) g).comp (DirichletEnergyVec.toLpCLM hE zero_lt_one)
      have hℓ : ∀ w : H₁, ℓ w = ⟪g, (w.toSub : Lp ℝ 2 μ)⟫_ℝ := fun w ↦ by
        dsimp only [ℓ, ContinuousLinearMap.comp_apply]
        rw [show (DirichletEnergyVec.toLpCLM hE zero_lt_one) w = (w.toSub : Lp ℝ 2 μ) from
          DirichletEnergyVec.toLpCLM_apply w]
        rfl
      have h1 : Tendsto (fun k ↦ ⟪g, ((v (σ k)).toSub : Lp ℝ 2 μ)⟫_ℝ) atTop
          (𝓝 ⟪g, (w₀.toSub : Lp ℝ 2 μ)⟫_ℝ) := by
        simpa only [Function.comp_def, hℓ] using
          (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_lim) ℓ
      have h2 : Tendsto (fun k ↦ ⟪g, ((v (σ k)).toSub : Lp ℝ 2 μ)⟫_ℝ) atTop (𝓝 ⟪g, f⟫_ℝ) :=
        ((continuous_const.inner continuous_id).continuousAt.tendsto.comp
          (hv_l2_tendsto.comp hσ.tendsto_atTop))
      exact tendsto_nhds_unique h1 h2
    have hzero := hinner ((w₀.toSub : Lp ℝ 2 μ) - f)
    rw [← sub_eq_zero, ← inner_sub_right, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
      norm_eq_zero, sub_eq_zero] at hzero
    exact hzero
  refine ⟨w₀.toSub, hw₀_eq, ?_⟩
  have hlim1 : Tendsto (fun k ↦ ⟪w₀, v (σ k)⟫_ℝ ^ 2) atTop (𝓝 ((‖w₀‖ ^ 2) ^ 2)) := by
    have hinner : Tendsto (fun k ↦ ⟪w₀, v (σ k)⟫_ℝ) atTop (𝓝 (‖w₀‖ ^ 2)) := by
      have h0 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_lim)
        (InnerProductSpace.toDual ℝ H₁ w₀)
      simpa [real_inner_self_eq_norm_sq] using h0
    exact hinner.pow 2
  have hlim2 : Tendsto (fun k ↦ ‖w₀‖ ^ 2 * (E u u + ‖((v (σ k)).toSub : Lp ℝ 2 μ)‖ ^ 2))
      atTop (𝓝 (‖w₀‖ ^ 2 * (E u u + ‖f‖ ^ 2))) := by
    refine tendsto_const_nhds.mul (tendsto_const_nhds.add ?_)
    exact (continuous_norm.pow 2).continuousAt.tendsto.comp (hv_l2_tendsto.comp hσ.tendsto_atTop)
  have hbound : ∀ k, ⟪w₀, v (σ k)⟫_ℝ ^ 2 ≤
      ‖w₀‖ ^ 2 * (E u u + ‖((v (σ k)).toSub : Lp ℝ 2 μ)‖ ^ 2) := fun k ↦ by
    have hcs : ⟪w₀, v (σ k)⟫_ℝ ^ 2 ≤ ‖w₀‖ ^ 2 * ‖v (σ k)‖ ^ 2 := by
      have := abs_real_inner_le_norm w₀ (v (σ k))
      rw [← sq_abs ⟪w₀, v (σ k)⟫_ℝ]
      nlinarith [abs_nonneg ⟪w₀, v (σ k)⟫_ℝ, norm_nonneg w₀, norm_nonneg (v (σ k))]
    exact hcs.trans (mul_le_mul_of_nonneg_left (hv_norm_sq (σ k)) (sq_nonneg _))
  have hsq_le : (‖w₀‖ ^ 2) ^ 2 ≤ ‖w₀‖ ^ 2 * (E u u + ‖f‖ ^ 2) :=
    le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall hbound)
  by_cases hw0 : ‖w₀‖ = 0
  · have hnorm0 : E w₀.toSub w₀.toSub ≤ ‖w₀‖ ^ 2 := w₀.energy_le_norm_sq
    rw [hw0, sq, mul_zero] at hnorm0
    exact hnorm0.trans (hE.nonneg u)
  · have hpos : 0 < ‖w₀‖ ^ 2 := sq_pos_of_ne_zero hw0
    rw [sq (‖w₀‖ ^ 2)] at hsq_le
    have hle : ‖w₀‖ ^ 2 ≤ E u u + ‖f‖ ^ 2 := le_of_mul_le_mul_left hsq_le hpos
    rw [DirichletEnergyVec.norm_sq_eq, one_mul, hw₀_eq] at hle
    linarith

/-- **Fukushima's Normal Contraction Theorem**: for every normal contraction `φ` (`φ 0 = 0`,
`1`-Lipschitz) and `u ∈ D`, there exists `u_φ ∈ D` with
`u_φ =ᵐ[μ] φ ∘ u` and `E u_φ u_φ ≤ E u u`. -/
theorem IsBeurlingDenyDirichletForm.normalContraction
    (hE : IsBeurlingDenyDirichletForm μ D E) {φ : ℝ → ℝ}
    (hφ : ProbabilityTheory.IsNormalContraction φ) (u : D) :
    ∃ u_φ : D, (u_φ : Lp ℝ 2 μ) =ᵐ[μ] (fun x ↦ φ ((u : Lp ℝ 2 μ) x)) ∧
      E u_φ u_φ ≤ E u u := by
  obtain ⟨u_φ, hu_eq, hu_le⟩ := hE.normalContraction_lp hφ u
  refine ⟨u_φ, ?_, hu_le⟩
  rw [hu_eq]
  exact hφ.2.coeFn_compLp hφ.1 (u : Lp ℝ 2 μ)

/-- The domain `D` of a Beurling–Deny Dirichlet form is closed under pointwise absolute value. -/
theorem IsBeurlingDenyDirichletForm.abs_mem (hE : IsBeurlingDenyDirichletForm μ D E) (u : D) :
    |(u : Lp ℝ 2 μ)| ∈ D := by
  obtain ⟨u_abs, hu_ae, -⟩ := hE.normalContraction ProbabilityTheory.isNormalContraction_abs u
  have heq : |(u : Lp ℝ 2 μ)| = (u_abs : Lp ℝ 2 μ) :=
    Lp.ext ((Lp.coeFn_abs (u : Lp ℝ 2 μ)).trans hu_ae.symm)
  exact heq ▸ u_abs.2

/-- Absolute-value energy contraction `E |u| |u| ≤ E u u`. -/
theorem IsBeurlingDenyDirichletForm.energy_abs_le (hE : IsBeurlingDenyDirichletForm μ D E)
    (u : D) : E ⟨|(u : Lp ℝ 2 μ)|, hE.abs_mem u⟩ ⟨|(u : Lp ℝ 2 μ)|, hE.abs_mem u⟩ ≤ E u u := by
  obtain ⟨u_abs, hu_ae, hu_le⟩ := hE.normalContraction ProbabilityTheory.isNormalContraction_abs u
  have heq : (⟨|(u : Lp ℝ 2 μ)|, hE.abs_mem u⟩ : D) = u_abs :=
    Subtype.ext (Lp.ext ((Lp.coeFn_abs (u : Lp ℝ 2 μ)).trans hu_ae.symm))
  exact heq ▸ hu_le

/-- The domain `D` of a Beurling–Deny Dirichlet form is closed under `⊔` in `Lp ℝ 2 μ`. -/
theorem IsBeurlingDenyDirichletForm.sup_mem (hE : IsBeurlingDenyDirichletForm μ D E) (u v : D) :
    (u : Lp ℝ 2 μ) ⊔ (v : Lp ℝ 2 μ) ∈ D := by
  have h1 : (u : Lp ℝ 2 μ) ⊔ (v : Lp ℝ 2 μ) =
      (1 / 2 : ℝ) • ((u : Lp ℝ 2 μ) + (v : Lp ℝ 2 μ) + |(u : Lp ℝ 2 μ) - (v : Lp ℝ 2 μ)|) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sup (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ),
      Lp.coeFn_smul (1 / 2 : ℝ)
        ((u : Lp ℝ 2 μ) + (v : Lp ℝ 2 μ) + |(u : Lp ℝ 2 μ) - (v : Lp ℝ 2 μ)|),
      Lp.coeFn_add ((u : Lp ℝ 2 μ) + (v : Lp ℝ 2 μ)) (|(u : Lp ℝ 2 μ) - (v : Lp ℝ 2 μ)|),
      Lp.coeFn_add (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ),
      Lp.coeFn_abs ((u : Lp ℝ 2 μ) - (v : Lp ℝ 2 μ)),
      Lp.coeFn_sub (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ)] with x hsup hsm ha1 ha2 habs hsub
    rw [hsup, hsm, Pi.smul_apply, smul_eq_mul, ha1, Pi.add_apply, ha2, Pi.add_apply, habs, hsub,
      Pi.sub_apply, Pi.sup_apply]
    rcases le_total ((u : Lp ℝ 2 μ) x) ((v : Lp ℝ 2 μ) x) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [h1]
  exact D.smul_mem _ (D.add_mem (D.add_mem u.2 v.2) (hE.abs_mem (u - v)))

/-- The domain `D` of a Beurling–Deny Dirichlet form is closed under `⊓` in `Lp ℝ 2 μ`. -/
theorem IsBeurlingDenyDirichletForm.inf_mem (hE : IsBeurlingDenyDirichletForm μ D E) (u v : D) :
    (u : Lp ℝ 2 μ) ⊓ (v : Lp ℝ 2 μ) ∈ D := by
  have h1 : (u : Lp ℝ 2 μ) ⊓ (v : Lp ℝ 2 μ) =
      (1 / 2 : ℝ) • ((u : Lp ℝ 2 μ) + (v : Lp ℝ 2 μ) - |(u : Lp ℝ 2 μ) - (v : Lp ℝ 2 μ)|) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_inf (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ),
      Lp.coeFn_smul (1 / 2 : ℝ)
        ((u : Lp ℝ 2 μ) + (v : Lp ℝ 2 μ) - |(u : Lp ℝ 2 μ) - (v : Lp ℝ 2 μ)|),
      Lp.coeFn_sub ((u : Lp ℝ 2 μ) + (v : Lp ℝ 2 μ)) (|(u : Lp ℝ 2 μ) - (v : Lp ℝ 2 μ)|),
      Lp.coeFn_add (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ),
      Lp.coeFn_abs ((u : Lp ℝ 2 μ) - (v : Lp ℝ 2 μ)),
      Lp.coeFn_sub (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ)] with x hinf hsm hs1 ha2 habs hsub
    rw [hinf, hsm, Pi.smul_apply, smul_eq_mul, hs1, Pi.sub_apply, ha2, Pi.add_apply, habs, hsub,
      Pi.sub_apply, Pi.inf_apply]
    rcases le_total ((u : Lp ℝ 2 μ) x) ((v : Lp ℝ 2 μ) x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [h1]
  exact D.smul_mem _ (D.sub_mem (D.add_mem u.2 v.2) (hE.abs_mem (u - v)))

/-- Lattice submodularity for `E`: `E (u ⊔ v) (u ⊔ v) + E (u ⊓ v) (u ⊓ v) ≤ E u u + E v v`. -/
theorem IsBeurlingDenyDirichletForm.energy_sup_add_energy_inf_le
    (hE : IsBeurlingDenyDirichletForm μ D E) (u v : D) :
    E ⟨(u : Lp ℝ 2 μ) ⊔ (v : Lp ℝ 2 μ), hE.sup_mem u v⟩
        ⟨(u : Lp ℝ 2 μ) ⊔ (v : Lp ℝ 2 μ), hE.sup_mem u v⟩ +
      E ⟨(u : Lp ℝ 2 μ) ⊓ (v : Lp ℝ 2 μ), hE.inf_mem u v⟩
        ⟨(u : Lp ℝ 2 μ) ⊓ (v : Lp ℝ 2 μ), hE.inf_mem u v⟩ ≤ E u u + E v v := by
  let s : D := ⟨(u : Lp ℝ 2 μ) ⊔ (v : Lp ℝ 2 μ), hE.sup_mem u v⟩
  let t : D := ⟨(u : Lp ℝ 2 μ) ⊓ (v : Lp ℝ 2 μ), hE.inf_mem u v⟩
  let a : D := ⟨|((u - v : D) : Lp ℝ 2 μ)|, hE.abs_mem (u - v)⟩
  have hst_add : s + t = u + v := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [Lp.coeFn_add (s : Lp ℝ 2 μ) (t : Lp ℝ 2 μ),
      Lp.coeFn_sup (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ),
      Lp.coeFn_inf (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ),
      Lp.coeFn_add (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ)] with x h1 h2 h3 h4
    change ((s : Lp ℝ 2 μ) + (t : Lp ℝ 2 μ)) x = ((u : Lp ℝ 2 μ) + (v : Lp ℝ 2 μ)) x
    rw [h1, Pi.add_apply, h2, h3, h4, Pi.add_apply]
    exact max_add_min _ _
  have hst_sub : s - t = a := by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [Lp.coeFn_sub (s : Lp ℝ 2 μ) (t : Lp ℝ 2 μ),
      Lp.coeFn_sup (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ),
      Lp.coeFn_inf (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ),
      Lp.coeFn_abs ((u - v : D) : Lp ℝ 2 μ),
      Lp.coeFn_sub (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ)] with x h1 h2 h3 h4 h5
    change ((s : Lp ℝ 2 μ) - (t : Lp ℝ 2 μ)) x = (|((u - v : D) : Lp ℝ 2 μ)|) x
    rw [h1, Pi.sub_apply, h2, h3, h4, Submodule.coe_sub, h5, Pi.sub_apply, Pi.sup_apply,
      Pi.inf_apply]
    rcases le_total ((u : Lp ℝ 2 μ) x) ((v : Lp ℝ 2 μ) x) with h | h
    · rw [sup_eq_right.mpr h, inf_eq_left.mpr h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [sup_eq_left.mpr h, inf_eq_right.mpr h, abs_of_nonneg (sub_nonneg.mpr h)]
  have hpara1 : E (s + t) (s + t) + E (s - t) (s - t) = 2 * E s s + 2 * E t t := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hE.symm t s]
    ring
  have hpara2 : E (u + v) (u + v) + E (u - v) (u - v) = 2 * E u u + 2 * E v v := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hE.symm v u]
    ring
  have habs := hE.energy_abs_le (u - v)
  rw [hst_add, hst_sub] at hpara1
  change E s s + E t t ≤ E u u + E v v
  linarith

/-- Lattice submodularity for the `E₁`-energy `(E u u + ‖u‖_{L²}^2)`. -/
theorem IsBeurlingDenyDirichletForm.energyOne_sup_add_inf_le
    (hE : IsBeurlingDenyDirichletForm μ D E) (u v : D) :
    (E ⟨(u : Lp ℝ 2 μ) ⊔ (v : Lp ℝ 2 μ), hE.sup_mem u v⟩
        ⟨(u : Lp ℝ 2 μ) ⊔ (v : Lp ℝ 2 μ), hE.sup_mem u v⟩ +
      ‖(u : Lp ℝ 2 μ) ⊔ (v : Lp ℝ 2 μ)‖ ^ 2) +
    (E ⟨(u : Lp ℝ 2 μ) ⊓ (v : Lp ℝ 2 μ), hE.inf_mem u v⟩
        ⟨(u : Lp ℝ 2 μ) ⊓ (v : Lp ℝ 2 μ), hE.inf_mem u v⟩ +
      ‖(u : Lp ℝ 2 μ) ⊓ (v : Lp ℝ 2 μ)‖ ^ 2) ≤
      (E u u + ‖(u : Lp ℝ 2 μ)‖ ^ 2) + (E v v + ‖(v : Lp ℝ 2 μ)‖ ^ 2) := by
  have hL2 : ‖(u : Lp ℝ 2 μ) ⊔ (v : Lp ℝ 2 μ)‖ ^ 2 + ‖(u : Lp ℝ 2 μ) ⊓ (v : Lp ℝ 2 μ)‖ ^ 2 =
      ‖(u : Lp ℝ 2 μ)‖ ^ 2 + ‖(v : Lp ℝ 2 μ)‖ ^ 2 := by
    have hsq (w : Lp ℝ 2 μ) : ‖w‖ ^ 2 = ∫ x, (w x) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only
        rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
    rw [hsq, hsq, hsq, hsq, ← integral_add ((Lp.memLp _).integrable_sq)
      ((Lp.memLp _).integrable_sq), ← integral_add ((Lp.memLp _).integrable_sq)
      ((Lp.memLp _).integrable_sq)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sup (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ),
      Lp.coeFn_inf (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ)] with x h1 h2
    change ((u : Lp ℝ 2 μ) ⊔ (v : Lp ℝ 2 μ)) x ^ 2 +
        ((u : Lp ℝ 2 μ) ⊓ (v : Lp ℝ 2 μ)) x ^ 2 =
      (u : Lp ℝ 2 μ) x ^ 2 + (v : Lp ℝ 2 μ) x ^ 2
    rw [h1, h2, Pi.sup_apply, Pi.inf_apply]
    rcases le_total ((u : Lp ℝ 2 μ) x) ((v : Lp ℝ 2 μ) x) with h | h
    · rw [sup_eq_right.mpr h, inf_eq_left.mpr h]; ring
    · rw [sup_eq_left.mpr h, inf_eq_right.mpr h]
  linarith [hE.energy_sup_add_energy_inf_le u v]

end ApproximatingFormsAndContractions

end Analysis
