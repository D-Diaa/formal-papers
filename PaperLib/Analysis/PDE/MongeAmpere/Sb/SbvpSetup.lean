/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.Continuation
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.DirichletExistence

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Sequences

/-!
# Setup and Continuity Infrastructure for Fourth-Order Monge–Ampère Continuation

This module provides the reusable functional-analytic building blocks for the two-stage
Leray–Schauder continuation in `Z = DomainCkHolderSpace 3 (β / 2) × DomainCkHolderSpace 2 (β / 2)`:

1. **Basic `DomainCkHolderSpace` builders & sign bridges**:
   - `exists_const_domainCk`: constant functions in `DomainCkHolderSpace k α`.
   - `exists_domainCk_c0_of_holder`: embedding a bounded `HolderOnWith` forcing into
     `DomainCkHolderSpace 0 β` with norm bound `≤ 2 * KF`.
   - `exists_inv_domainCk_bound`: uniform `DomainCkHolderSpace 2 θ` reciprocal bound via
     `LocalCkHolder.inv`.
   - `nonDivOpCLM_const_eq_zero`, `nonDivOpCLM_cofactor_eq_neg_nonDivergenceOp`: exact sign
     relation between `nonDivOpCLM (cofactorCoeffs ...)` and `nonDivergenceOp`.
2. **Closed-domain Hessian matrix `hessMatrix3` and open/closed set primitives**:
   - `hessMatrix3` with `@[simp]` entry API, quadratic form equality
     `hessMatrix3_quad_eq_iteratedFDeriv`, determinant Lipschitz bound, convexity transfer, and
     `IsOpen` / `IsClosed` lemmas for pointwise strict/non-strict inequalities on `closure Ω` and
     `closure Ω × sphere 0 1`.
3. **Sequential continuity of the linearized cofactor solver (`tendsto_nonDiv_cofactor_sol`)**:
   proves `C^{2, γ}` convergence of solutions `w_k` of
   `nonDivergenceOp (mongeAmpereCofactor v_k) 0 0 w_k = t_k * f_k` with Dirichlet data
   `(1 - t_k) + t_k * ψ` via compact embedding `C^{2, β} ↪ C^{2, γ}`, pointwise limits,
   `GlobalSchauder.bijective_nonDivZeroCLM`, and `tendsto_of_subseq_limit_unique`.
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass dense_open_in_closure
  dotProduct_mongeAmpereHessian_mulVec mongeAmpereCofactor mongeAmpereCofactor_def
  mongeAmpereHessian mongeAmpereHessian_apply)
open Metric Set Topology Filter
open scoped ContDiff Matrix NNReal

namespace TauCeti.PDE

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Section 1: Builders and Sign Bridges -/

section Builders

/-- Construct the constant element `c` in `DomainCkHolderSpace k α`. -/
theorem exists_const_domainCk {m k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {α : ℝ≥0} (hα : 0 < α) (c : ℝ) :
    ∃ f : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ,
      ∀ z : closure Ω, f z = c := by
  have hloc := LocalCkHolder.const k α c Ω
  obtain ⟨f, hf_eq, -⟩ := exists_domainCkHolder_of_localCkHolder hΩ_open hΩ_conv hα hloc
  have hcl : EqOn f.toAmbientFun (fun _ ↦ c) (closure Ω) :=
    eqOn_closure_of_continuousOn_eqOn_open_euc f.continuousOn_closure continuousOn_const
      fun x hx ↦ by
        rw [f.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe, hf_eq x hx]
  refine ⟨f, fun z ↦ ?_⟩
  have h := hcl z.2
  rwa [f.toAmbientFun_of_mem z.2, DomainCkHolderSpace.toFun_eq_coe] at h

/-- Embed a bounded `β`-Hölder forcing function on `Ω` into `DomainCkHolderSpace 0 β` with norm
bounded by `2 * KF`. -/
theorem exists_domainCk_c0_of_holder {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {β : ℝ≥0} (hβ : 0 < β)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {KF : ℝ} (hKF : 0 ≤ KF)
    (hf_bnd : ∀ x ∈ Ω, |f x| ≤ KF)
    (hf_hol : HolderOnWith KF.toNNReal β f Ω) :
    ∃ f_dom : DomainCkHolderSpace 0 β ⟨Ω, hΩ_open⟩ ℝ,
      (∀ x (hx : x ∈ Ω), f_dom ⟨x, subset_closure hx⟩ = f x) ∧
      ‖f_dom‖ ≤ 2 * KF := by
  have hcont : ContinuousOn f Ω := hf_hol.continuousOn hβ
  have hloc : LocalCkHolder 0 β KF.toNNReal KF.toNNReal f Ω := by
    refine ⟨contDiffOn_zero.2 hcont, fun r hr x hx ↦ ?_, ?_⟩
    · have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
      subst hr0
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.coe_toNNReal KF hKF]
      exact hf_bnd x hx
    · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      have hd : dist (iteratedFDeriv ℝ 0 f x) (iteratedFDeriv ℝ 0 f y) = dist (f x) (f y) := by
        rw [dist_eq_norm, dist_eq_norm]
        have heq : iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 f y =
            (continuousMultilinearCurryFin0 ℝ (Euc m) ℝ).symm (f x - f y) := by
          ext v; simp
        rw [heq, LinearIsometryEquiv.norm_map]
      rw [hd]
      exact hf_hol.dist_le hx hy
  obtain ⟨f_dom, hf_eq, hf_norm⟩ :=
    exists_domainCkHolder_of_localCkHolder hΩ_open hΩ_conv hβ hloc
  refine ⟨f_dom, hf_eq, hf_norm.trans (le_of_eq ?_)⟩
  rw [Real.coe_toNNReal KF hKF]
  norm_num
  ring

/-- Uniform reciprocal closure inside `DomainCkHolderSpace 2 θ`: for any `c_w > 0` and `M_w ≥ 0`,
there exists `M_inv ≥ 0` such that every `w ∈ DomainCkHolderSpace 2 θ` with `‖w‖ ≤ M_w` and
`c_w ≤ w z` on `closure Ω` admits `g ∈ DomainCkHolderSpace 2 θ` with `g z = (w z)⁻¹` on `closure Ω`
and `‖g‖ ≤ M_inv`. -/
theorem exists_inv_domainCk_bound {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {θ : ℝ≥0} (hθ : 0 < θ) (hθ1 : θ < 1) {c_w M_w : ℝ} (hc_w : 0 < c_w) (hMw : 0 ≤ M_w) :
    ∃ M_inv : ℝ, 0 ≤ M_inv ∧
      ∀ w : DomainCkHolderSpace 2 θ ⟨Ω, hΩ_open⟩ ℝ,
        ‖w‖ ≤ M_w → (∀ z : closure Ω, c_w ≤ w z) →
        ∃ g : DomainCkHolderSpace 2 θ ⟨Ω, hΩ_open⟩ ℝ,
          (∀ z : closure Ω, g z = (w z)⁻¹) ∧ ‖g‖ ≤ M_inv := by
  let D : ℝ≥0 := (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - θ)
  let c_nn : ℝ≥0 := c_w.toNNReal
  have hc_nn : 0 < c_nn := Real.toNNReal_pos.2 hc_w
  let B_nn : ℝ≥0 := M_w.toNNReal
  let p := invBound D c_nn 2 B_nn B_nn
  let M_inv : ℝ := ((2 + 1 : ℕ) : ℝ) * (p.1 : ℝ) + (p.2 : ℝ)
  refine ⟨M_inv, by positivity, fun w hw_norm hw_low ↦ ?_⟩
  have hw_nn : ‖w‖₊ ≤ B_nn := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M_w hMw]
    exact hw_norm
  have hw_loc : LocalCkHolder 2 θ B_nn B_nn w.toAmbientFun Ω :=
    (LocalCkHolder.of_domainCkHolder w).mono Subset.rfl hw_nn hw_nn
  have hw_abs : ∀ x ∈ Ω, (c_nn : ℝ) ≤ |w.toAmbientFun x| := fun x hx ↦ by
    rw [Real.coe_toNNReal c_w hc_w.le, w.toAmbientFun_of_mem (subset_closure hx),
      DomainCkHolderSpace.toFun_eq_coe]
    have h := hw_low ⟨x, subset_closure hx⟩
    rwa [abs_of_pos (lt_of_lt_of_le hc_w h)]
  have hinv_loc := LocalCkHolder.inv hΩ_open hΩ_conv hΩ_bdd hθ1.le hc_nn hw_loc hw_abs
  obtain ⟨g, hg_eq, hg_norm⟩ :=
    exists_domainCkHolder_of_localCkHolder hΩ_open hΩ_conv hθ hinv_loc
  have hinv_cont : ContinuousOn (fun x ↦ (w.toAmbientFun x)⁻¹) (closure Ω) :=
    w.continuousOn_closure.inv₀ fun x hx ↦ by
      rw [w.toAmbientFun_of_mem hx, DomainCkHolderSpace.toFun_eq_coe]
      exact (lt_of_lt_of_le hc_w (hw_low ⟨x, hx⟩)).ne'
  have hcl := eqOn_closure_of_continuousOn_eqOn_open_euc g.continuousOn_closure hinv_cont
    fun x hx ↦ by
      rw [g.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe, hg_eq x hx]
  refine ⟨g, fun z ↦ ?_, hg_norm⟩
  have h := hcl z.2
  dsimp only at h
  rwa [g.toAmbientFun_of_mem z.2, w.toAmbientFun_of_mem z.2,
    DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe] at h

/-- A constant function in `DomainCkHolderSpace 2 α` lies in the kernel of `nonDivOpCLM E`
whenever `E.b = 0` and `E.c = 0`. -/
theorem nonDivOpCLM_const_eq_zero {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (E : EllipticCoeffs m α Ω)
    (hb : ∀ x, E.b x = 0) (hc : ∀ x, E.c x = 0)
    (w : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ) (c₀ : ℝ) (hw : ∀ z : closure Ω, w z = c₀) :
    nonDivOpCLM (U := ⟨Ω, hΩ_open⟩) hΩ_bdd hΩ_conv hα hα1 E w = 0 := by
  let L := nonDivOpCLM (U := ⟨Ω, hΩ_open⟩) hΩ_bdd hΩ_conv hα hα1 E w
  have hcl := eqOn_closure_of_continuousOn_eqOn_open_euc L.continuousOn_closure continuousOn_const
    (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
      rw [L.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe]
      change nonDivOpCLM (U := ⟨Ω, hΩ_open⟩) hΩ_bdd hΩ_conv hα hα1 E w ⟨x, subset_closure hx⟩ = 0
      rw [nonDivOpCLM_apply_mem hΩ_bdd hΩ_conv hα hα1 E w hx, hb x, hc x]
      have hev : w.toAmbientFun =ᶠ[𝓝 x] fun _ ↦ c₀ :=
        Filter.eventually_of_mem (hΩ_open.mem_nhds hx) fun y hy ↦ by
          rw [w.toAmbientFun_of_mem (subset_closure hy), DomainCkHolderSpace.toFun_eq_coe,
            hw ⟨y, subset_closure hy⟩]
      have hfd : fderiv ℝ (fderiv ℝ w.toAmbientFun) x = 0 := by
        rw [hev.fderiv.fderiv_eq]; simp
      simp [hfd]
  refine DomainCkHolderSpace.ext fun z ↦ ?_
  rw [DomainCkHolderSpace.coe_zero, Pi.zero_apply]
  have h := hcl z.2
  rwa [L.toAmbientFun_of_mem z.2, DomainCkHolderSpace.toFun_eq_coe] at h

/-- Exact sign bridge at interior points `x ∈ Ω`:
`nonDivOpCLM (cofactorCoeffs v₂) w x = - nonDivergenceOp (mongeAmpereCofactor v₂) 0 0 w x`. -/
theorem nonDivOpCLM_cofactor_eq_neg_nonDivergenceOp {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (v₂ : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_U Lam_U : ℝ} (hlam_U : 0 < lam_U)
    (hell : UniformlyEllipticOn Ω (mongeAmpereCofactor v₂.toAmbientFun) lam_U Lam_U)
    (w : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) :
    nonDivOpCLM (U := ⟨Ω, hΩ_open⟩) hΩ_bdd hΩ_conv hα hα1
        (cofactorCoeffs hΩ_open v₂ hlam_U hell) w ⟨x, subset_closure hx⟩ =
      -nonDivergenceOp (mongeAmpereCofactor v₂.toAmbientFun) 0 0 w.toAmbientFun x := by
  rw [nonDivOpCLM_apply_mem hΩ_bdd hΩ_conv hα hα1 _ w hx,
    cofactorCoeffs_a_eq_cofactor hΩ_open v₂ hlam_U hell hx,
    cofactorCoeffs_b, cofactorCoeffs_c, nonDivergenceOp_apply]
  simp

end Builders

/-! ## Section 2: Extended Hessian Matrix on `closure Ω` and Open/Closed Sets -/

section HessianSets

/-- Continuous extension of the Hessian matrix of `v ∈ DomainCkHolderSpace 3 α` to `closure Ω`. -/
def hessMatrix3 {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ) (z : closure Ω) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    v.iteratedFDeriv ⟨2, by omega⟩ z ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]

@[simp]
theorem hessMatrix3_apply {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ) (z : closure Ω) (i j : Fin (m + 1)) :
    hessMatrix3 hΩ_open v z i j =
      v.iteratedFDeriv ⟨2, by omega⟩ z ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  rw [hessMatrix3, Matrix.of_apply]

/-- On `Ω`, `hessMatrix3` coincides with `mongeAmpereHessian v.toAmbientFun`. -/
theorem hessMatrix3_eq_mongeAmpereHessian {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) :
    hessMatrix3 hΩ_open v ⟨x, subset_closure hx⟩ = mongeAmpereHessian v.toAmbientFun x := by
  ext i j
  rw [hessMatrix3_apply, ← v.iteratedFDeriv_toAmbientFun_eq ⟨2, by omega⟩ hx]
  simp [mongeAmpereHessian_apply, iteratedFDeriv_two_apply]

/-- Uniform entrywise norm bound on `hessMatrix3`. -/
theorem hessMatrix3_entry_abs_le {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ) (z : closure Ω) (i j : Fin (m + 1)) :
    |hessMatrix3 hΩ_open v z i j| ≤ ‖v‖ := by
  rw [hessMatrix3_apply]
  have hi : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hj : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have h1 := (v.iteratedFDeriv ⟨2, by omega⟩ z).le_opNorm
    ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
  have h1' : |v.iteratedFDeriv ⟨2, by omega⟩ z
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤
      ‖v.iteratedFDeriv ⟨2, by omega⟩ z‖ := by
    simpa [Fin.prod_univ_two, hi, hj, Real.norm_eq_abs] using h1
  exact h1'.trans ((BoundedContinuousFunction.norm_coe_le_norm _ z).trans
    (v.norm_iteratedFDeriv_le ⟨2, by omega⟩))

/-- Uniform entrywise difference bound for `hessMatrix3`. -/
theorem hessMatrix3_entry_sub_le {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (v w : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ) (z : closure Ω) (i j : Fin (m + 1)) :
    |hessMatrix3 hΩ_open v z i j - hessMatrix3 hΩ_open w z i j| ≤ ‖v - w‖ := by
  have hk2 : 2 < 3 + 1 := by omega
  have hdiff : (v - w).iteratedFDeriv ⟨2, hk2⟩ =
      v.iteratedFDeriv ⟨2, hk2⟩ - w.iteratedFDeriv ⟨2, hk2⟩ := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ w, DomainCkHolderSpace.iteratedFDeriv_add,
      DomainCkHolderSpace.iteratedFDeriv_smul, neg_one_smul, sub_eq_add_neg]
  have heq : hessMatrix3 hΩ_open v z i j - hessMatrix3 hΩ_open w z i j =
      hessMatrix3 hΩ_open (v - w) z i j := by
    rw [hessMatrix3_apply, hessMatrix3_apply, hessMatrix3_apply, hdiff]
    rfl
  rw [heq]
  exact hessMatrix3_entry_abs_le hΩ_open (v - w) z i j

private lemma continuous_sum_aux {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun z : X ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have heq : (fun z : X ↦ ∑ i ∈ insert a t, f i z) = fun z ↦ f a z + ∑ i ∈ t, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_aux {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun z : X ↦ ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have heq : (fun z : X ↦ ∏ i ∈ insert a t, f i z) = fun z ↦ f a z * ∏ i ∈ t, f i z := by
      ext z; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Each entry of `hessMatrix3 hΩ_open v` is continuous on `closure Ω`. -/
theorem continuous_hessMatrix3_entry {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ) (i j : Fin (m + 1)) :
    Continuous (fun z : closure Ω ↦ hessMatrix3 hΩ_open v z i j) := by
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc m) ℝ
    ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
  exact ev.continuous.comp (v.iteratedFDeriv ⟨2, by omega⟩).continuous

/-- Quadratic form identity on `closure Ω`:
`(hessMatrix3 hΩ_open v z).toQuadraticForm' ξ = v.iteratedFDeriv ⟨2, _⟩ z ![ξ, ξ]`. -/
theorem hessMatrix3_quad_eq_iteratedFDeriv {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ) (z : closure Ω)
    (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    (hessMatrix3 hΩ_open v z).toQuadraticForm' ξ = v.iteratedFDeriv ⟨2, by omega⟩ z ![ξ, ξ] := by
  let f : closure Ω → ℝ := fun y ↦ (hessMatrix3 hΩ_open v y).toQuadraticForm' ξ
  let g : closure Ω → ℝ := fun y ↦ v.iteratedFDeriv ⟨2, by omega⟩ y ![ξ, ξ]
  have hf_cont : Continuous f := by
    have heq : f = fun y : closure Ω ↦ ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))),
        WithLp.ofLp ξ i * ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))),
          hessMatrix3 hΩ_open v y i j * WithLp.ofLp ξ j := by
      ext y; simp [f, Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec]
    rw [heq]
    exact continuous_sum_aux Finset.univ
      (fun i (y : closure Ω) ↦ WithLp.ofLp ξ i *
        ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))),
          hessMatrix3 hΩ_open v y i j * WithLp.ofLp ξ j)
      fun i _ ↦ continuous_const.mul (continuous_sum_aux Finset.univ
        (fun j (y : closure Ω) ↦ hessMatrix3 hΩ_open v y i j * WithLp.ofLp ξ j)
        fun j _ ↦ (continuous_hessMatrix3_entry hΩ_open v i j).mul continuous_const)
  have hg_cont : Continuous g :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc m) ℝ ![ξ, ξ]).continuous.comp
      (v.iteratedFDeriv ⟨2, by omega⟩).continuous
  have hcl : IsClosed {y : closure Ω | f y = g y} := isClosed_eq hf_cont hg_cont
  have hsub : {y : closure Ω | y.1 ∈ Ω} ⊆ {y : closure Ω | f y = g y} := fun y hy ↦ by
    change (hessMatrix3 hΩ_open v y).toQuadraticForm' ξ =
      v.iteratedFDeriv ⟨2, by omega⟩ y ![ξ, ξ]
    cases y with
    | mk x hx =>
      rw [hessMatrix3_eq_mongeAmpereHessian hΩ_open v hy, Matrix.toQuadraticForm'_apply,
        dotProduct_mongeAmpereHessian_mulVec, ← v.iteratedFDeriv_toAmbientFun_eq ⟨2, by omega⟩ hy]
      simp [iteratedFDeriv_two_apply]
  have hmem : z ∈ closure {y : closure Ω | y.1 ∈ Ω} := by
    rw [(dense_open_in_closure Ω).closure_eq]; exact mem_univ z
  exact (closure_minimal hsub hcl hmem : f z = g z)

/-- Sharp quadratic form difference bound on `closure Ω` (no dimensional constants). -/
theorem hessMatrix3_quad_sub_le {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (v w : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ) (z : closure Ω)
    (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    |(hessMatrix3 hΩ_open v z).toQuadraticForm' ξ -
        (hessMatrix3 hΩ_open w z).toQuadraticForm' ξ| ≤
      ‖v - w‖ * ‖ξ‖ ^ 2 := by
  rw [hessMatrix3_quad_eq_iteratedFDeriv hΩ_open v z ξ,
    hessMatrix3_quad_eq_iteratedFDeriv hΩ_open w z ξ]
  have hk2 : 2 < 3 + 1 := by omega
  have hdiff : (v - w).iteratedFDeriv ⟨2, hk2⟩ =
      v.iteratedFDeriv ⟨2, hk2⟩ - w.iteratedFDeriv ⟨2, hk2⟩ := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ w, DomainCkHolderSpace.iteratedFDeriv_add,
      DomainCkHolderSpace.iteratedFDeriv_smul, neg_one_smul, sub_eq_add_neg]
  have heq : v.iteratedFDeriv ⟨2, hk2⟩ z ![ξ, ξ] -
      w.iteratedFDeriv ⟨2, hk2⟩ z ![ξ, ξ] =
      (v - w).iteratedFDeriv ⟨2, hk2⟩ z ![ξ, ξ] := by
    rw [hdiff]; rfl
  rw [heq, ← Real.norm_eq_abs]
  calc ‖(v - w).iteratedFDeriv ⟨2, by omega⟩ z ![ξ, ξ]‖
      ≤ ‖(v - w).iteratedFDeriv ⟨2, by omega⟩ z‖ *
          ∏ i : Fin 2, ‖(![ξ, ξ] : Fin 2 → Euc m) i‖ :=
        ((v - w).iteratedFDeriv ⟨2, by omega⟩ z).le_opNorm _
    _ = ‖(v - w).iteratedFDeriv ⟨2, by omega⟩ z‖ * ‖ξ‖ ^ 2 := by simp [Fin.prod_univ_two, sq]
    _ ≤ ‖v - w‖ * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right
        ((BoundedContinuousFunction.norm_coe_le_norm _ z).trans
          ((v - w).norm_iteratedFDeriv_le ⟨2, by omega⟩)) (sq_nonneg _)

/-- Joint continuity of `(z, ξ) ↦ (hessMatrix3 hΩ_open v z).toQuadraticForm' ξ`. -/
theorem continuous_hessMatrix3_quad_prod {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ) :
    Continuous (fun p : closure Ω × EuclideanSpace ℝ (Fin (m + 1)) ↦
      (hessMatrix3 hΩ_open v p.1).toQuadraticForm' p.2) := by
  have heq : (fun p : closure Ω × Euc m ↦ (hessMatrix3 hΩ_open v p.1).toQuadraticForm' p.2) =
      fun p : closure Ω × Euc m ↦ ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))),
        WithLp.ofLp p.2 i * ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))),
          hessMatrix3 hΩ_open v p.1 i j * WithLp.ofLp p.2 j := by
    ext p; simp [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec]
  rw [heq]
  have hcoord : ∀ i : Fin (m + 1),
      Continuous (fun p : closure Ω × Euc m ↦ WithLp.ofLp p.2 i) := fun i ↦
    (EuclideanSpace.proj i).continuous.comp continuous_snd
  exact continuous_sum_aux Finset.univ
    (fun i (p : closure Ω × Euc m) ↦ WithLp.ofLp p.2 i *
      ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))),
        hessMatrix3 hΩ_open v p.1 i j * WithLp.ofLp p.2 j)
    fun i _ ↦ (hcoord i).mul (continuous_sum_aux Finset.univ
      (fun j (p : closure Ω × Euc m) ↦ hessMatrix3 hΩ_open v p.1 i j * WithLp.ofLp p.2 j)
      fun j _ ↦ ((continuous_hessMatrix3_entry hΩ_open v i j).comp continuous_fst).mul (hcoord j))

/-- Continuity of `z ↦ (hessMatrix3 hΩ_open v z).det` on `closure Ω`. -/
theorem continuous_hessMatrix3_det {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ) :
    Continuous (fun z : closure Ω ↦ (hessMatrix3 hΩ_open v z).det) := by
  classical
  have heq : (fun z : closure Ω ↦ (hessMatrix3 hΩ_open v z).det) =
      fun z : closure Ω ↦ ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (m + 1)))),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ i ∈ (Finset.univ : Finset (Fin (m + 1))), hessMatrix3 hΩ_open v z (σ i) i := by
    ext z
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [heq]
  exact continuous_sum_aux Finset.univ
    (fun σ (z : closure Ω) ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i ∈ (Finset.univ : Finset (Fin (m + 1))), hessMatrix3 hΩ_open v z (σ i) i)
    fun σ _ ↦ continuous_const.mul (continuous_prod_aux Finset.univ
      (fun i (z : closure Ω) ↦ hessMatrix3 hΩ_open v z (σ i) i)
      fun i _ ↦ continuous_hessMatrix3_entry hΩ_open v (σ i) i)

/-- Uniform determinant difference bound for `hessMatrix3` on `closure Ω`. -/
theorem hessMatrix3_det_sub_le {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (v w : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ) (z : closure Ω) :
    |(hessMatrix3 hΩ_open v z).det - (hessMatrix3 hΩ_open w z).det| ≤
      (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * (max ‖v‖ ‖w‖) ^ m * ‖v - w‖ := by
  have h := det_sub_det_abs_le (M := max ‖v‖ ‖w‖) (δ := ‖v - w‖)
    (le_trans (norm_nonneg v) (le_max_left _ _)) (norm_nonneg _)
    (fun i j ↦ (hessMatrix3_entry_abs_le hΩ_open v z i j).trans (le_max_left _ _))
    (fun i j ↦ (hessMatrix3_entry_abs_le hΩ_open w z i j).trans (le_max_right _ _))
    (fun i j ↦ hessMatrix3_entry_sub_le hΩ_open v w z i j)
  simpa only [Nat.add_sub_cancel] using h

/-- Nonnegativity of `hessMatrix3`'s quadratic form on unit vectors implies `ConvexOn ℝ Ω`. -/
theorem convexOn_of_hessMatrix3_quad_nonneg {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ)
    (hquad : ∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
      0 ≤ (hessMatrix3 hΩ_open v z).toQuadraticForm' ξ) :
    ConvexOn ℝ Ω v.toAmbientFun := by
  refine convexOn_of_fderiv_fderiv_nonneg hΩ_open hΩ_conv (v.contDiffOn.of_le (by norm_num))
    fun x hx ξ ↦ ?_
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    let η : Euc m := ‖ξ‖⁻¹ • ξ
    have hη_norm : ‖η‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnorm_pos),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hq := hquad ⟨x, subset_closure hx⟩ η hη_norm
    rw [hessMatrix3_eq_mongeAmpereHessian hΩ_open v hx, Matrix.toQuadraticForm'_apply,
      dotProduct_mongeAmpereHessian_mulVec] at hq
    have hscale : fderiv ℝ (fderiv ℝ v.toAmbientFun) x ξ ξ =
        ‖ξ‖ ^ 2 * fderiv ℝ (fderiv ℝ v.toAmbientFun) x η η := by
      have hξ_eq : ξ = ‖ξ‖ • η := by
        simp [η, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
      conv_lhs => rw [hξ_eq]
      simp [map_smul, smul_eq_mul]; ring
    rw [hscale]
    exact mul_nonneg (sq_nonneg _) hq

/-- Openness of `{w | ∀ z : closure Ω, a < w z}` when `closure Ω` is compact. -/
theorem isOpen_domainCk_eval_gt {m k : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (hΩ_cpt : IsCompact (closure Ω)) (a : ℝ) :
    IsOpen {w : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ | ∀ z : closure Ω, a < w z} := by
  rw [Metric.isOpen_iff]
  intro w hw
  by_cases hne : (closure Ω).Nonempty
  · have hcont : Continuous (fun z : closure Ω ↦ w z) :=
      (continuousOn_iff_continuous_domRestrict.1 w.continuousOn_closure).congr fun z ↦ by
        change w.toAmbientFun z.1 = w z
        rw [w.toAmbientFun_of_mem z.2, DomainCkHolderSpace.toFun_eq_coe]
    let _ : CompactSpace (closure Ω) := isCompact_iff_compactSpace.1 hΩ_cpt
    obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn
      (⟨⟨hne.some, hne.some_mem⟩, mem_univ _⟩) hcont.continuousOn
    have hgap : 0 < w z₀ - a := sub_pos.2 (hw z₀)
    refine ⟨(w z₀ - a) / 2, half_pos hgap, fun q hq z ↦ ?_⟩
    have hd : ‖q - w‖ < (w z₀ - a) / 2 := by simpa only [mem_ball, dist_eq_norm] using hq
    have hdiff := (domainCk_sub_eval_abs_le hΩ_open q w z).trans_lt hd
    have hmin : w z₀ ≤ w z := hz₀ (mem_univ z)
    linarith [(abs_le.1 hdiff.le).1, hdiff]
  · refine ⟨1, one_pos, fun _ _ z ↦ (hne ⟨z.1, z.2⟩).elim⟩

/-- Openness of `{w | ∀ z : closure Ω, w z < b}` when `closure Ω` is compact. -/
theorem isOpen_domainCk_eval_lt {m k : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (hΩ_cpt : IsCompact (closure Ω)) (b : ℝ) :
    IsOpen {w : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ | ∀ z : closure Ω, w z < b} := by
  rw [Metric.isOpen_iff]
  intro w hw
  by_cases hne : (closure Ω).Nonempty
  · have hcont : Continuous (fun z : closure Ω ↦ w z) :=
      (continuousOn_iff_continuous_domRestrict.1 w.continuousOn_closure).congr fun z ↦ by
        change w.toAmbientFun z.1 = w z
        rw [w.toAmbientFun_of_mem z.2, DomainCkHolderSpace.toFun_eq_coe]
    let _ : CompactSpace (closure Ω) := isCompact_iff_compactSpace.1 hΩ_cpt
    obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMaxOn
      (⟨⟨hne.some, hne.some_mem⟩, mem_univ _⟩) hcont.continuousOn
    have hgap : 0 < b - w z₀ := sub_pos.2 (hw z₀)
    refine ⟨(b - w z₀) / 2, half_pos hgap, fun q hq z ↦ ?_⟩
    have hd : ‖q - w‖ < (b - w z₀) / 2 := by simpa only [mem_ball, dist_eq_norm] using hq
    have hdiff := (domainCk_sub_eval_abs_le hΩ_open q w z).trans_lt hd
    have hmax : w z ≤ w z₀ := hz₀ (mem_univ z)
    linarith [(abs_le.1 hdiff.le).2, hdiff]
  · refine ⟨1, one_pos, fun _ _ z ↦ (hne ⟨z.1, z.2⟩).elim⟩

/-- Closedness of `{w | ∀ z : closure Ω, a ≤ w z}`. -/
theorem isClosed_domainCk_eval_ge {m k : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (a : ℝ) :
    IsClosed {w : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ | ∀ z : closure Ω, a ≤ w z} := by
  have heq : {w : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ | ∀ z : closure Ω, a ≤ w z} =
      ⋂ z : closure Ω, {w | a ≤ w z} := by ext w; simp
  rw [heq]
  refine isClosed_iInter fun z ↦ isClosed_le continuous_const ?_
  exact Metric.continuous_iff.2 fun w ε hε ↦ ⟨ε, hε, fun q hq ↦ by
    rw [Real.dist_eq]
    exact (domainCk_sub_eval_abs_le hΩ_open q w z).trans_lt (by simpa [dist_eq_norm] using hq)⟩

/-- Closedness of `{w | ∀ z : closure Ω, w z ≤ b}`. -/
theorem isClosed_domainCk_eval_le {m k : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (b : ℝ) :
    IsClosed {w : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ | ∀ z : closure Ω, w z ≤ b} := by
  have heq : {w : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ | ∀ z : closure Ω, w z ≤ b} =
      ⋂ z : closure Ω, {w | w z ≤ b} := by ext w; simp
  rw [heq]
  refine isClosed_iInter fun z ↦ isClosed_le ?_ continuous_const
  exact Metric.continuous_iff.2 fun w ε hε ↦ ⟨ε, hε, fun q hq ↦ by
    rw [Real.dist_eq]
    exact (domainCk_sub_eval_abs_le hΩ_open q w z).trans_lt (by simpa [dist_eq_norm] using hq)⟩

/-- Openness of `{v | ∀ z ξ, ‖ξ‖ = 1 → c < (hessMatrix3 v z).toQuadraticForm' ξ}`. -/
theorem isOpen_hessMatrix3_quad_gt {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (hΩ_cpt : IsCompact (closure Ω)) (c : ℝ) :
    IsOpen {v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ |
      ∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        c < (hessMatrix3 hΩ_open v z).toQuadraticForm' ξ} := by
  rw [Metric.isOpen_iff]
  intro v hv
  by_cases hne : (closure Ω).Nonempty
  · let _ : CompactSpace (closure Ω) := isCompact_iff_compactSpace.1 hΩ_cpt
    let S : Set (closure Ω × EuclideanSpace ℝ (Fin (m + 1))) :=
      univ ×ˢ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
    have hS_cpt : IsCompact S := isCompact_univ.prod (isCompact_sphere 0 1)
    have hS_ne : S.Nonempty := by
      refine ⟨(⟨hne.some, hne.some_mem⟩, EuclideanSpace.single 0 1), mem_univ _, ?_⟩
      simp [PiLp.norm_single]
    let qf : closure Ω × EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun p ↦ (hessMatrix3 hΩ_open v p.1).toQuadraticForm' p.2
    have hqf_cont : ContinuousOn qf S := (continuous_hessMatrix3_quad_prod hΩ_open v).continuousOn
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hS_cpt.exists_isMinOn hS_ne hqf_cont
    have hp₀_norm : ‖p₀.2‖ = 1 := by simpa [S, mem_sphere_zero_iff_norm] using hp₀_mem.2
    have hgap : 0 < qf p₀ - c := sub_pos.2 (hv p₀.1 p₀.2 hp₀_norm)
    refine ⟨(qf p₀ - c) / 2, half_pos hgap, fun q hq z ξ hξ ↦ ?_⟩
    have hd : ‖q - v‖ < (qf p₀ - c) / 2 := by simpa only [mem_ball, dist_eq_norm] using hq
    have hdiff := hessMatrix3_quad_sub_le hΩ_open q v z ξ
    rw [hξ, one_pow, mul_one] at hdiff
    have hmem_z : (z, ξ) ∈ S := ⟨mem_univ z, by rwa [mem_sphere_zero_iff_norm]⟩
    have hmin : qf p₀ ≤ qf (z, ξ) := hp₀_min hmem_z
    have hq_eq : qf (z, ξ) = (hessMatrix3 hΩ_open v z).toQuadraticForm' ξ := rfl
    have hlt := abs_lt.1 (hdiff.trans_lt hd)
    linarith [hlt.1, hmin, hq_eq]
  · refine ⟨1, one_pos, fun _ _ z _ _ ↦ (hne ⟨z.1, z.2⟩).elim⟩

/-- Closedness of `{v | ∀ z ξ, ‖ξ‖ = 1 → c ≤ (hessMatrix3 v z).toQuadraticForm' ξ}`. -/
theorem isClosed_hessMatrix3_quad_ge {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (c : ℝ) :
    IsClosed {v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ |
      ∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        c ≤ (hessMatrix3 hΩ_open v z).toQuadraticForm' ξ} := by
  have heq : {v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ |
      ∀ (z : closure Ω) (ξ : EuclideanSpace ℝ (Fin (m + 1))), ‖ξ‖ = 1 →
        c ≤ (hessMatrix3 hΩ_open v z).toQuadraticForm' ξ} =
      ⋂ z : closure Ω, ⋂ ξ : {ξ : Euc m // ‖ξ‖ = 1},
        {v | c ≤ (hessMatrix3 hΩ_open v z).toQuadraticForm' ξ.1} := by
    ext v; simp
  rw [heq]
  refine isClosed_iInter fun z ↦ isClosed_iInter fun ξ ↦ isClosed_le continuous_const ?_
  exact Metric.continuous_iff.2 fun v ε hε ↦ ⟨ε, hε, fun q hq ↦ by
    rw [Real.dist_eq]
    have h := hessMatrix3_quad_sub_le hΩ_open q v z ξ.1
    rw [ξ.2, one_pow, mul_one] at h
    exact h.trans_lt (by simpa [dist_eq_norm] using hq)⟩

private lemma hessMatrix3_det_sub_lt_of_norm_lt {m : ℕ} {α : ℝ≥0}
    {Ω : Set (Euc m)} (hΩ_open : IsOpen Ω)
    (v q : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ) (z : closure Ω) {ε : ℝ}
    (hd : ‖q - v‖ < min 1 (ε /
      ((Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * (‖v‖ + 1) ^ m + 1))) :
    |(hessMatrix3 hΩ_open q z).det - (hessMatrix3 hΩ_open v z).det| < ε := by
  let M : ℝ := ‖v‖ + 1
  let C : ℝ := (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * M ^ m + 1
  have hC_pos : 0 < C := by positivity
  have hq_le : ‖q‖ ≤ M := by
    have htri := norm_add_le (q - v) v
    simp only [sub_add_cancel] at htri
    linarith [hd.trans_le (min_le_left _ _)]
  have hmax_le : max ‖q‖ ‖v‖ ≤ M := max_le hq_le (by linarith)
  calc |(hessMatrix3 hΩ_open q z).det - (hessMatrix3 hΩ_open v z).det|
      ≤ (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * (max ‖q‖ ‖v‖) ^ m * ‖q - v‖ :=
        hessMatrix3_det_sub_le hΩ_open q v z
    _ ≤ (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * M ^ m * ‖q - v‖ := by gcongr
    _ ≤ C * ‖q - v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < C * min 1 (ε / C) := mul_lt_mul_of_pos_left hd hC_pos
    _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- Openness of `{v | ∀ z : closure Ω, a < (hessMatrix3 v z).det}`. -/
theorem isOpen_hessMatrix3_det_gt {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (hΩ_cpt : IsCompact (closure Ω)) (a : ℝ) :
    IsOpen {v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ |
      ∀ z : closure Ω, a < (hessMatrix3 hΩ_open v z).det} := by
  rw [Metric.isOpen_iff]
  intro v hv
  by_cases hne : (closure Ω).Nonempty
  · let _ : CompactSpace (closure Ω) := isCompact_iff_compactSpace.1 hΩ_cpt
    obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn
      (⟨⟨hne.some, hne.some_mem⟩, mem_univ _⟩)
      (continuous_hessMatrix3_det hΩ_open v).continuousOn
    let C : ℝ := (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * (‖v‖ + 1) ^ m + 1
    let ε : ℝ := ((hessMatrix3 hΩ_open v z₀).det - a) / 2
    have hε : 0 < ε := half_pos (sub_pos.2 (hv z₀))
    refine ⟨min 1 (ε / C), lt_min one_pos (by positivity), fun q hq z ↦ ?_⟩
    have hd : ‖q - v‖ < min 1 (ε / C) := by simpa only [mem_ball, dist_eq_norm] using hq
    have hdiff := hessMatrix3_det_sub_lt_of_norm_lt hΩ_open v q z hd
    have hmin : (hessMatrix3 hΩ_open v z₀).det ≤ (hessMatrix3 hΩ_open v z).det := hz₀ (mem_univ z)
    have hε_eq : ε = ((hessMatrix3 hΩ_open v z₀).det - a) / 2 := rfl
    linarith [(abs_lt.1 hdiff).1, hε_eq, hmin]
  · refine ⟨1, one_pos, fun _ _ z ↦ (hne ⟨z.1, z.2⟩).elim⟩

/-- Openness of `{v | ∀ z : closure Ω, (hessMatrix3 v z).det < b}`. -/
theorem isOpen_hessMatrix3_det_lt {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (hΩ_cpt : IsCompact (closure Ω)) (b : ℝ) :
    IsOpen {v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ |
      ∀ z : closure Ω, (hessMatrix3 hΩ_open v z).det < b} := by
  rw [Metric.isOpen_iff]
  intro v hv
  by_cases hne : (closure Ω).Nonempty
  · let _ : CompactSpace (closure Ω) := isCompact_iff_compactSpace.1 hΩ_cpt
    obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMaxOn
      (⟨⟨hne.some, hne.some_mem⟩, mem_univ _⟩)
      (continuous_hessMatrix3_det hΩ_open v).continuousOn
    let C : ℝ := (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * (‖v‖ + 1) ^ m + 1
    let ε : ℝ := (b - (hessMatrix3 hΩ_open v z₀).det) / 2
    have hε : 0 < ε := half_pos (sub_pos.2 (hv z₀))
    refine ⟨min 1 (ε / C), lt_min one_pos (by positivity), fun q hq z ↦ ?_⟩
    have hd : ‖q - v‖ < min 1 (ε / C) := by simpa only [mem_ball, dist_eq_norm] using hq
    have hdiff := hessMatrix3_det_sub_lt_of_norm_lt hΩ_open v q z hd
    have hmax : (hessMatrix3 hΩ_open v z).det ≤ (hessMatrix3 hΩ_open v z₀).det := hz₀ (mem_univ z)
    have hε_eq : ε = (b - (hessMatrix3 hΩ_open v z₀).det) / 2 := rfl
    linarith [(abs_lt.1 hdiff).2, hε_eq, hmax]
  · refine ⟨1, one_pos, fun _ _ z ↦ (hne ⟨z.1, z.2⟩).elim⟩

private lemma continuous_hessMatrix3_det_at {m : ℕ} {α : ℝ≥0}
    {Ω : Set (Euc m)} (hΩ_open : IsOpen Ω) (z : closure Ω) :
    Continuous (fun v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ ↦
      (hessMatrix3 hΩ_open v z).det) := by
  refine Metric.continuous_iff.2 fun v ε hε ↦ ?_
  let C : ℝ := (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * (‖v‖ + 1) ^ m + 1
  refine ⟨min 1 (ε / C), lt_min one_pos (by positivity), fun q hq ↦ ?_⟩
  rw [Real.dist_eq]
  exact hessMatrix3_det_sub_lt_of_norm_lt hΩ_open v q z (by simpa only [dist_eq_norm] using hq)

/-- Closedness of `{v | ∀ z : closure Ω, a ≤ (hessMatrix3 v z).det}`. -/
theorem isClosed_hessMatrix3_det_ge {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (a : ℝ) :
    IsClosed {v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ |
      ∀ z : closure Ω, a ≤ (hessMatrix3 hΩ_open v z).det} := by
  have heq : {v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ |
      ∀ z : closure Ω, a ≤ (hessMatrix3 hΩ_open v z).det} =
      ⋂ z : closure Ω, {v | a ≤ (hessMatrix3 hΩ_open v z).det} := by ext v; simp
  rw [heq]
  exact isClosed_iInter fun z ↦
    isClosed_le continuous_const (continuous_hessMatrix3_det_at hΩ_open z)

/-- Closedness of `{v | ∀ z : closure Ω, (hessMatrix3 v z).det ≤ b}`. -/
theorem isClosed_hessMatrix3_det_le {m : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (b : ℝ) :
    IsClosed {v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ |
      ∀ z : closure Ω, (hessMatrix3 hΩ_open v z).det ≤ b} := by
  have heq : {v : DomainCkHolderSpace 3 α ⟨Ω, hΩ_open⟩ ℝ |
      ∀ z : closure Ω, (hessMatrix3 hΩ_open v z).det ≤ b} =
      ⋂ z : closure Ω, {v | (hessMatrix3 hΩ_open v z).det ≤ b} := by ext v; simp
  rw [heq]
  exact isClosed_iInter fun z ↦
    isClosed_le (continuous_hessMatrix3_det_at hΩ_open z) continuous_const

end HessianSets

/-! ## Section 3: Sequential Continuity of the Linearized Cofactor Solver -/

section CofactorSolverContinuity

/-- **Sequential continuity of the linearized cofactor Dirichlet solver**:
if `t_k → t`, `v_k → v` in `DomainCkHolderSpace 3 γ` (`0 < γ < β < 1`), `f_k x → f x` pointwise
on `Ω`, and `w_k ∈ DomainCkHolderSpace 2 β` (`‖w_k‖ ≤ M_w`) solve
`nonDivergenceOp (mongeAmpereCofactor v_k) 0 0 w_k = t_k * f_k` with `w_k = (1 - t_k) + t_k * ψ`
on `frontier Ω`, while `w ∈ DomainCkHolderSpace 2 β` solves the limit equation at `(t, v, f)`, then
`inclusionExponentL w_k → inclusionExponentL w` in `DomainCkHolderSpace 2 γ`. -/
theorem tendsto_nonDiv_cofactor_sol {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {γ β : ℝ≥0}
    (hγ : 0 < γ) (hγβ : γ < β) (hβ1 : β < 1)
    {ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {t_seq : ℕ → ℝ} {t : ℝ} (ht_tend : Tendsto t_seq atTop (𝓝 t))
    {v_seq : ℕ → DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ}
    {v : DomainCkHolderSpace 3 γ ⟨Ω, hΩ.isOpen⟩ ℝ}
    (hv_tend : Tendsto v_seq atTop (𝓝 v))
    {lam_U Lam_U : ℝ} (hlam_U : 0 < lam_U)
    (hell_v : UniformlyEllipticOn Ω (mongeAmpereCofactor v.toAmbientFun) lam_U Lam_U)
    {f_seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {f_lim : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf_tend : ∀ x ∈ Ω, Tendsto (fun k ↦ f_seq k x) atTop (𝓝 (f_lim x)))
    {M_w : ℝ} {w_seq : ℕ → DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ}
    {w : DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ}
    (hw_norm : ∀ k, ‖w_seq k‖ ≤ M_w)
    (hw_bdry : ∀ k, ∀ z (hz : z ∈ frontier Ω),
      w_seq k ⟨z, frontier_subset_closure hz⟩ = (1 - t_seq k) + t_seq k * ψ z)
    (hw_pde : ∀ k, ∀ x ∈ Ω,
      nonDivergenceOp (mongeAmpereCofactor (v_seq k).toAmbientFun) 0 0
        (w_seq k).toAmbientFun x = t_seq k * f_seq k x)
    (hw_lim_bdry : ∀ z (hz : z ∈ frontier Ω),
      w ⟨z, frontier_subset_closure hz⟩ = (1 - t) + t * ψ z)
    (hw_lim_pde : ∀ x ∈ Ω,
      nonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w.toAmbientFun x = t * f_lim x) :
    Tendsto (fun k ↦ DomainCkHolderSpace.inclusionExponentL hΩ.isBounded hγβ.le (w_seq k))
      atTop (𝓝 (DomainCkHolderSpace.inclusionExponentL hΩ.isBounded hγβ.le w)) := by
  have hγ1 : γ < 1 := hγβ.trans hβ1
  let incl : DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionExponentL hΩ.isBounded hγβ.le
  have hcpt_op : IsCompactOperator (incl : DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ →ₗ[ℝ]
      DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ) :=
    DomainCkHolderSpace.isCompactOperator_inclusionExponentL hΩ.isBounded hΩ.convex hγβ
  have hK_cpt : IsCompact (closure ((incl : DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ →ₗ[ℝ]
      DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ) '' closedBall 0 M_w)) :=
    hcpt_op.isCompact_closure_image_closedBall M_w
  have hx_mem : ∀ k, incl (w_seq k) ∈
      closure ((incl : DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ →ₗ[ℝ]
        DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ) '' closedBall 0 M_w) := fun k ↦
    subset_closure ⟨w_seq k, by simpa [mem_closedBall, dist_zero_right] using hw_norm k, rfl⟩
  refine tendsto_of_subseq_limit_unique hK_cpt hx_mem fun φ hφ_mono w_lim hw_lim ↦ ?_
  have hincl_ev : ∀ u : DomainCkHolderSpace 2 β ⟨Ω, hΩ.isOpen⟩ ℝ,
      ∀ x ∈ Ω, (incl u).toAmbientFun =ᶠ[𝓝 x] u.toAmbientFun := fun u x hx ↦
    Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
      rw [(incl u).toAmbientFun_of_mem (subset_closure hy),
        u.toAmbientFun_of_mem (subset_closure hy),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
      exact DomainCkHolderSpace.inclusionExponentL_apply hΩ.isBounded hγβ.le u
        ⟨y, subset_closure hy⟩
  have htφ : Tendsto (t_seq ∘ φ) atTop (𝓝 t) := ht_tend.comp hφ_mono.tendsto_atTop
  have hvφ : Tendsto (v_seq ∘ φ) atTop (𝓝 v) := hv_tend.comp hφ_mono.tendsto_atTop
  -- 1. Boundary agreement: `w_lim = incl w` on `frontier Ω`.
  have hbdry_eq : ∀ z (hz : z ∈ frontier Ω),
      w_lim ⟨z, frontier_subset_closure hz⟩ = incl w ⟨z, frontier_subset_closure hz⟩ := by
    intro z hz
    have hL := tendsto_eval_of_tendsto_domainCk hΩ.isOpen hw_lim ⟨z, frontier_subset_closure hz⟩
    dsimp only [Function.comp_apply] at hL
    have heq : (fun k ↦ incl (w_seq (φ k)) ⟨z, frontier_subset_closure hz⟩) =
        fun k ↦ (1 - t_seq (φ k)) + t_seq (φ k) * ψ z := funext fun k ↦ by
      rw [DomainCkHolderSpace.inclusionExponentL_apply hΩ.isBounded hγβ.le (w_seq (φ k))
        ⟨z, frontier_subset_closure hz⟩, hw_bdry (φ k) z hz]
    rw [heq] at hL
    have hR : Tendsto (fun k ↦ (1 - t_seq (φ k)) + t_seq (φ k) * ψ z) atTop
        (𝓝 ((1 - t) + t * ψ z)) :=
      (tendsto_const_nhds.sub htφ).add (htφ.mul tendsto_const_nhds)
    rw [DomainCkHolderSpace.inclusionExponentL_apply hΩ.isBounded hγβ.le w
      ⟨z, frontier_subset_closure hz⟩, hw_lim_bdry z hz]
    exact tendsto_nhds_unique hL hR
  -- 2. Pointwise PDE agreement on `Ω`.
  have hpde_eq : ∀ x ∈ Ω,
      nonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 w_lim.toAmbientFun x =
        nonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 (incl w).toAmbientFun x := by
    intro x hx
    have hcof_tend : ∀ i j : Fin (m + 1),
        Tendsto (fun k ↦ mongeAmpereCofactor (v_seq (φ k)).toAmbientFun x i j) atTop
          (𝓝 (mongeAmpereCofactor v.toAmbientFun x i j)) := fun i j ↦ by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let M : ℝ := max (‖v‖ + 1) 1
      let C : ℝ := (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * M ^ m + 1
      have hC_pos : 0 < C := by positivity
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hvφ) (min 1 (ε / C))
        (lt_min one_pos (div_pos hε hC_pos))
      refine ⟨N, fun k hk ↦ ?_⟩
      have hd : ‖v_seq (φ k) - v‖ < min 1 (ε / C) := by
        simpa only [Function.comp_apply, dist_eq_norm] using hN k hk
      have hvk_le : ‖v_seq (φ k)‖ ≤ ‖v‖ + 1 := by
        have htri := norm_add_le (v_seq (φ k) - v) v
        simp only [sub_add_cancel] at htri
        linarith [hd.trans_le (min_le_left _ _)]
      have hmax : max (max ‖v_seq (φ k)‖ ‖v‖) 1 ≤ M :=
        max_le_max_right 1 (max_le hvk_le (by linarith))
      rw [Real.dist_eq, mongeAmpereCofactor_def, mongeAmpereCofactor_def]
      have hadj := adjugate_sub_adjugate_abs_le (M := max ‖v_seq (φ k)‖ ‖v‖)
        (δ := ‖v_seq (φ k) - v‖) (norm_nonneg _)
        (fun r c ↦ (hessian_entry_abs_le_of_domainCk (by omega) hΩ.isOpen
          (v_seq (φ k)) hx r c).trans (le_max_left _ _))
        (fun r c ↦ (hessian_entry_abs_le_of_domainCk (by omega) hΩ.isOpen v hx r c).trans
          (le_max_right _ _))
        (fun r c ↦ hessian_entry_sub_abs_le_of_domainCk (by omega) hΩ.isOpen
          (v_seq (φ k)) v hx r c) i j
      simp only [Nat.add_sub_cancel] at hadj
      calc |(mongeAmpereHessian (v_seq (φ k)).toAmbientFun x).adjugate i j -
              (mongeAmpereHessian v.toAmbientFun x).adjugate i j|
          ≤ (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) *
              (max (max ‖v_seq (φ k)‖ ‖v‖) 1) ^ m * ‖v_seq (φ k) - v‖ := hadj
        _ ≤ (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * M ^ m * ‖v_seq (φ k) - v‖ := by
            gcongr
        _ ≤ C * ‖v_seq (φ k) - v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < C * min 1 (ε / C) := mul_lt_mul_of_pos_left hd hC_pos
        _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    have hD2_tend : ∀ i j : Fin (m + 1),
        Tendsto (fun k ↦ mongeAmpereHessian (incl (w_seq (φ k))).toAmbientFun x i j) atTop
          (𝓝 (mongeAmpereHessian w_lim.toAmbientFun x i j)) := fun i j ↦ by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hw_lim) ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      exact (hessian_entry_sub_abs_le_of_domainCk (by omega) hΩ.isOpen
        (incl (w_seq (φ k))) w_lim hx i j).trans_lt
        (by simpa only [Function.comp_apply, dist_eq_norm] using hN k hk)
    have hL : Tendsto (fun k ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          mongeAmpereCofactor (v_seq (φ k)).toAmbientFun x i j *
            mongeAmpereHessian (incl (w_seq (φ k))).toAmbientFun x i j) atTop
        (𝓝 (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          mongeAmpereCofactor v.toAmbientFun x i j *
            mongeAmpereHessian w_lim.toAmbientFun x i j)) := by
      have hsum : ∀ (s : Finset (Fin (m + 1))) (f : Fin (m + 1) → ℕ → ℝ) (l : Fin (m + 1) → ℝ),
          (∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) →
          Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
        intro s f l hf
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          have heq1 : (fun k ↦ ∑ i ∈ insert a t, f i k) = fun k ↦ f a k + ∑ i ∈ t, f i k :=
            funext fun k ↦ Finset.sum_insert ha
          rw [heq1, Finset.sum_insert ha]
          exact (hf a (Finset.mem_insert_self a t)).add
            (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      exact hsum Finset.univ
        (fun i k ↦ ∑ j : Fin (m + 1),
          mongeAmpereCofactor (v_seq (φ k)).toAmbientFun x i j *
            mongeAmpereHessian (incl (w_seq (φ k))).toAmbientFun x i j)
        (fun i ↦ ∑ j : Fin (m + 1),
          mongeAmpereCofactor v.toAmbientFun x i j *
            mongeAmpereHessian w_lim.toAmbientFun x i j)
        fun i _ ↦ hsum Finset.univ
          (fun j k ↦ mongeAmpereCofactor (v_seq (φ k)).toAmbientFun x i j *
            mongeAmpereHessian (incl (w_seq (φ k))).toAmbientFun x i j)
          (fun j ↦ mongeAmpereCofactor v.toAmbientFun x i j *
            mongeAmpereHessian w_lim.toAmbientFun x i j)
          fun j _ ↦ (hcof_tend i j).mul (hD2_tend i j)
    have hL_eq : (fun k ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          mongeAmpereCofactor (v_seq (φ k)).toAmbientFun x i j *
            mongeAmpereHessian (incl (w_seq (φ k))).toAmbientFun x i j) =
        fun k ↦ t_seq (φ k) * f_seq (φ k) x := funext fun k ↦ by
      have h1 := hw_pde (φ k) x hx
      rw [nonDivergenceOp_apply] at h1
      simp only [Pi.zero_apply, map_zero, zero_mul, add_zero] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mongeAmpereHessian_apply, (hincl_ev (w_seq (φ k)) x hx).fderiv.fderiv_eq]
    rw [hL_eq] at hL
    have hR : Tendsto (fun k ↦ t_seq (φ k) * f_seq (φ k) x) atTop (𝓝 (t * f_lim x)) :=
      htφ.mul ((hf_tend x hx).comp hφ_mono.tendsto_atTop)
    have hlim_val := tendsto_nhds_unique hL hR
    have hwincl : nonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0
        (incl w).toAmbientFun x = t * f_lim x := by
      rw [nonDivergenceOp_apply]
      have h1 := hw_lim_pde x hx
      rw [nonDivergenceOp_apply] at h1
      simp only [Pi.zero_apply, map_zero, zero_mul, add_zero] at h1 ⊢
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hincl_ev w x hx).fderiv.fderiv_eq]
    rw [hwincl, nonDivergenceOp_apply]
    simp only [Pi.zero_apply, map_zero, zero_mul, add_zero]
    rw [← hlim_val]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mongeAmpereHessian_apply]
  -- 3. Apply injectivity of `nonDivZeroCLM` for `E = cofactorCoeffs v₂`.
  let v₂ : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ :=
    DomainCkHolderSpace.inclusionOrderL (k := 2) hΩ.isBounded hΩ.convex hγ1.le v
  have hv2_ev : ∀ x ∈ Ω, v₂.toAmbientFun =ᶠ[𝓝 x] v.toAmbientFun := fun x hx ↦
    Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
      rw [v₂.toAmbientFun_of_mem (subset_closure hy), v.toAmbientFun_of_mem (subset_closure hy),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
      exact DomainCkHolderSpace.inclusionOrderL_apply hΩ.isBounded hΩ.convex hγ1.le v
        ⟨y, subset_closure hy⟩
  have hv2_cof : ∀ x ∈ Ω, mongeAmpereCofactor v₂.toAmbientFun x =
      mongeAmpereCofactor v.toAmbientFun x := fun x hx ↦ by
    rw [mongeAmpereCofactor_def, mongeAmpereCofactor_def]
    congr 1; ext i j
    rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, (hv2_ev x hx).fderiv.fderiv_eq]
  have hell_v2 : UniformlyEllipticOn Ω (mongeAmpereCofactor v₂.toAmbientFun) lam_U Lam_U := by
    rw [uniformlyEllipticOn_iff] at hell_v ⊢
    exact ⟨hell_v.1, hell_v.2.1, fun x hx ↦ by rw [hv2_cof x hx]; exact hell_v.2.2 hx⟩
  let E : EllipticCoeffs m γ Ω := cofactorCoeffs hΩ.isOpen v₂ hlam_U hell_v2
  have hmem : w_lim - incl w ∈
      DomainCkHolderSpace.zeroBoundarySubmodule 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ := by
    rw [DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff]
    intro z hz
    have hsub : (w_lim - incl w) ⟨z, frontier_subset_closure hz⟩ =
        w_lim ⟨z, frontier_subset_closure hz⟩ - incl w ⟨z, frontier_subset_closure hz⟩ := by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ (incl w), DomainCkHolderSpace.coe_add,
        DomainCkHolderSpace.coe_smul]
      simp [sub_eq_add_neg]
    rw [hsub, hbdry_eq z hz, sub_self]
  let Ldiff := nonDivOpCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hγ hγ1.le E (w_lim - incl w)
  have hLdiff_zero : Ldiff = 0 := by
    have hcl := eqOn_closure_of_continuousOn_eqOn_open_euc Ldiff.continuousOn_closure
      continuousOn_const (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
        rw [Ldiff.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe]
        change (nonDivOpCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hγ hγ1.le E
          (w_lim - incl w)) ⟨x, subset_closure hx⟩ = 0
        rw [map_sub]
        have hsub : (nonDivOpCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hγ hγ1.le E w_lim -
            nonDivOpCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hγ hγ1.le E (incl w))
            ⟨x, subset_closure hx⟩ =
            nonDivOpCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hγ hγ1.le E w_lim
              ⟨x, subset_closure hx⟩ -
            nonDivOpCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hγ hγ1.le E (incl w)
              ⟨x, subset_closure hx⟩ := by
          rw [sub_eq_add_neg, ← neg_one_smul ℝ _, DomainCkHolderSpace.coe_add,
            DomainCkHolderSpace.coe_smul]
          simp [sub_eq_add_neg]
        rw [hsub, nonDivOpCLM_cofactor_eq_neg_nonDivergenceOp hΩ.isOpen hΩ.isBounded hΩ.convex
          hγ hγ1.le v₂ hlam_U hell_v2 w_lim hx,
          nonDivOpCLM_cofactor_eq_neg_nonDivergenceOp hΩ.isOpen hΩ.isBounded hΩ.convex
          hγ hγ1.le v₂ hlam_U hell_v2 (incl w) hx]
        have heq_op : ∀ u : DomainCkHolderSpace 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ,
            nonDivergenceOp (mongeAmpereCofactor v₂.toAmbientFun) 0 0 u.toAmbientFun x =
              nonDivergenceOp (mongeAmpereCofactor v.toAmbientFun) 0 0 u.toAmbientFun x := by
          intro u
          rw [nonDivergenceOp_apply, nonDivergenceOp_apply, hv2_cof x hx]
        rw [heq_op w_lim, heq_op (incl w), hpde_eq x hx, sub_self]
    refine DomainCkHolderSpace.ext fun z ↦ ?_
    rw [DomainCkHolderSpace.coe_zero, Pi.zero_apply]
    have h := hcl z.2
    rwa [Ldiff.toAmbientFun_of_mem z.2, DomainCkHolderSpace.toFun_eq_coe] at h
  have hbij := bijective_nonDivZeroCLM hΩ hγ hγ1 E
  have hzero : (⟨w_lim - incl w, hmem⟩ :
      DomainCkHolderSpace.zeroBoundarySubmodule 2 γ ⟨Ω, hΩ.isOpen⟩ ℝ) = 0 := by
    apply hbij.1
    rw [map_zero, nonDivZeroCLM_apply]
    exact hLdiff_zero
  exact sub_eq_zero.1 (congrArg Subtype.val hzero)

end CofactorSolverContinuity

end TauCeti.PDE

end
