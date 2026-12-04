/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.HolderSpaces
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.KahlerIntegration
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.RicciPotential

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-!
# Holomorphic Chart Identities and Smoothness Helpers for Kähler Operators

This file establishes the coordinate and Banach-space foundations used by `MongeAmpereOp`:
1. **`C^∞` lifting into closed subspaces** (`contDiff_infty_toManifoldC0Alpha`) and the
   **real Jacobi determinant derivative** (`hasDerivAt_det_add_smul`).
2. **Holomorphic chart formulas on Kähler manifolds**:
   - `ofComplexManifold_symm_trivializationAt`: `J` acts as `Complex.I • ·` in holomorphic charts.
   - `realIDelDelBar_eval₂_symm_trivializationAt` and `realIDelDelBar_eval₂_chartLocalFrame_J`:
     `(i∂∂̄ φ)(X_a, J X_c) = (1/2) (D²(φ ∘ e⁻¹)(b_a, b_c) + D²(φ ∘ e⁻¹)(i b_a, i b_c))`.
   - `kahlerLaplacian_eq_sum_chartInvGramMatrix_secondFDeriv`: pure second-order coordinate formula
     for the Kähler Laplacian `Δ_σ φ`.
   - `laplaceCoeffB_eq_zero_of_isKahler`: vanishing of the first-order Laplacian coefficient
     `laplaceCoeffB` in every holomorphic coordinate chart.
-/

@[expose] public section
noncomputable section

open Bundle Filter Metric Set Topology VectorField
open scoped ContDiff Manifold Matrix NNReal RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti
namespace BandoMabuchi

/-! ### Part 1: `C^∞` Lifting into Closed Subspaces and Real Matrix Jacobi Formula -/

section SmoothHelpers

/-- Post-composition by a linear isometry with closed range is itself a linear isometry with
closed range on continuous linear maps. -/
private theorem isometry_compL_of_isometry {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : G →L[ℝ] F) (hι : Isometry ι) (hclosed : IsClosed (range ι)) :
    let ι' : (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] F) := ContinuousLinearMap.compL ℝ E G F ι
    Isometry ι' ∧ IsClosed (range ι') := by
  intro ι'
  have hnorm : ∀ L : E →L[ℝ] G, ‖ι' L‖ = ‖L‖ := fun L ↦ by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun v ↦ ?_
      change ‖ι (L v)‖ ≤ ‖L‖ * ‖v‖
      rw [hι.norm_map_of_map_zero (map_zero ι)]
      exact L.le_opNorm v
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (ι' L)) fun v ↦ ?_
      rw [← hι.norm_map_of_map_zero (map_zero ι)]
      exact (ι' L).le_opNorm v
  have hisom : Isometry ι' := AddMonoidHomClass.isometry_of_norm ι' hnorm
  refine ⟨hisom, isClosed_iff_clusterPt.2 fun T hT ↦ ?_⟩
  have hmem : ∀ v : E, T v ∈ range ι := fun v ↦ by
    have hcont : Continuous (fun S : E →L[ℝ] F ↦ S v) :=
      (ContinuousLinearMap.apply ℝ F v).continuous
    have hcl : ClusterPt (T v) (𝓟 (range ι)) :=
      (hT.map hcont.continuousAt (tendsto_principal_principal.2 fun S hS ↦ by
        rcases hS with ⟨L, rfl⟩
        exact ⟨L v, rfl⟩))
    exact hclosed.closure_eq ▸ mem_closure_iff_clusterPt.2 hcl
  choose g hg using hmem
  have hadd : ∀ u v : E, g (u + v) = g u + g v := fun u v ↦
    hι.injective (by rw [map_add, hg, hg, hg, map_add])
  have hsmul : ∀ (c : ℝ) (v : E), g (c • v) = c • g v := fun c v ↦
    hι.injective (by rw [map_smul, hg, hg, map_smul])
  let Llin : E →ₗ[ℝ] G := ⟨⟨g, hadd⟩, hsmul⟩
  let L : E →L[ℝ] G := Llin.mkContinuous ‖T‖ fun v ↦ by
    change ‖g v‖ ≤ ‖T‖ * ‖v‖
    rw [← hι.norm_map_of_map_zero (map_zero ι), hg v]
    exact T.le_opNorm v
  refine ⟨L, ContinuousLinearMap.ext fun v ↦ hg v⟩

/-- One-step lifting of Fréchet differentiability through a linear isometry with closed range. -/
private theorem differentiable_and_compL_fderiv_of_isometry {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : G →L[ℝ] F) (hι : Isometry ι) (hclosed : IsClosed (range ι))
    {f : E → G} (hf_diff : Differentiable ℝ (ι ∘ f)) :
    Differentiable ℝ f ∧
      (ContinuousLinearMap.compL ℝ E G F ι) ∘ fderiv ℝ f = fderiv ℝ (ι ∘ f) := by
  have hfd_mem : ∀ x v : E, fderiv ℝ (ι ∘ f) x v ∈ range ι := fun x v ↦ by
    have hderiv : HasDerivAt (fun t : ℝ ↦ (ι ∘ f) (x + t • v)) (fderiv ℝ (ι ∘ f) x v) 0 := by
      have h1 : HasFDerivAt (ι ∘ f) (fderiv ℝ (ι ∘ f) x) (x + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using (hf_diff x).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      exact h1.comp_hasDerivAt 0 h2
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • ((ι ∘ f) (x + t • v) - (ι ∘ f) x))
        (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ (ι ∘ f) x v)) := by
      simpa only [zero_smul, add_zero, sub_zero, zero_add, slope_def_module] using
        hderiv.tendsto_slope_zero
    refine hclosed.mem_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    refine ⟨t⁻¹ • (f (x + t • v) - f x), ?_⟩
    simp only [Function.comp_apply, map_smul, map_sub]
  let D : E → (E →L[ℝ] G) := fun x ↦
    let g : E → G := fun v ↦ Classical.choose (hfd_mem x v)
    have hg : ∀ v, ι (g v) = fderiv ℝ (ι ∘ f) x v := fun v ↦ Classical.choose_spec (hfd_mem x v)
    let Llin : E →ₗ[ℝ] G :=
      { toFun := g
        map_add' := fun u v ↦ hι.injective (by rw [map_add, hg, hg, hg, map_add])
        map_smul' := fun c v ↦ hι.injective (by
          simp only [RingHom.id_apply]
          rw [map_smul, hg, hg, map_smul]) }
    Llin.mkContinuous ‖fderiv ℝ (ι ∘ f) x‖ fun v ↦ by
      change ‖g v‖ ≤ ‖fderiv ℝ (ι ∘ f) x‖ * ‖v‖
      rw [← hι.norm_map_of_map_zero (map_zero ι), hg v]
      exact (fderiv ℝ (ι ∘ f) x).le_opNorm v
  have hD_comp : ∀ x : E, ι.comp (D x) = fderiv ℝ (ι ∘ f) x := fun x ↦
    ContinuousLinearMap.ext fun v ↦ Classical.choose_spec (hfd_mem x v)
  have hHasFDeriv : ∀ x : E, HasFDerivAt f (D x) x := fun x ↦ by
    have hcomp := (hf_diff x).hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hcomp ⊢
    rw [Asymptotics.isLittleO_iff] at hcomp ⊢
    intro c hc
    filter_upwards [hcomp hc] with h hh
    have hnorm : ‖f (x + h) - f x - D x h‖ =
        ‖(ι ∘ f) (x + h) - (ι ∘ f) x - fderiv ℝ (ι ∘ f) x h‖ := by
      rw [← hι.norm_map_of_map_zero (map_zero ι), map_sub, map_sub]
      have h1 : ι (D x h) = fderiv ℝ (ι ∘ f) x h := by
        simpa only [ContinuousLinearMap.comp_apply] using congrArg (· h) (hD_comp x)
      rw [h1]; rfl
    rwa [hnorm]
  have hfderiv_eq : fderiv ℝ f = D := funext fun x ↦ (hHasFDeriv x).fderiv
  refine ⟨fun x ↦ (hHasFDeriv x).differentiableAt, funext fun x ↦ ?_⟩
  rw [Function.comp_apply, hfderiv_eq]
  exact hD_comp x

/-- Universe-stabilized induction for lifting `C^n` regularity through a closed-range isometry. -/
private theorem contDiff_nat_of_isometry_clm_aux.{u, v, w} :
    ∀ (n : ℕ) {E : Type u} {G : Type (max u v)} {F : Type (max u w)}
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      (ι : G →L[ℝ] F) (_hι : Isometry ι) (_hclosed : IsClosed (range ι))
      {f : E → G} (_hf : ContDiff ℝ n (ι ∘ f)), ContDiff ℝ n f
  | 0, _, _, _, _, _, _, _, _, _, ι, hι, _, _, hf => by
      rw [Nat.cast_zero, contDiff_zero] at hf ⊢
      refine Metric.continuous_iff.2 fun x ε hε ↦ ?_
      obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hf x ε hε
      exact ⟨δ, hδ, fun y hy ↦ by rw [← hι.dist_eq]; exact h y hy⟩
  | n + 1, E, G, F, _, _, _, _, _, _, ι, hι, hclosed, f, hf => by
      have hf_diff : Differentiable ℝ (ι ∘ f) :=
        hf.differentiable (by exact_mod_cast Nat.succ_ne_zero n)
      obtain ⟨hf_diff', hcomp_eq⟩ :=
        differentiable_and_compL_fderiv_of_isometry ι hι hclosed hf_diff
      let ι' : (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] F) := ContinuousLinearMap.compL ℝ E G F ι
      obtain ⟨hι', hclosed'⟩ := isometry_compL_of_isometry (E := E) ι hι hclosed
      have hfd_cd : ContDiff ℝ n (fderiv ℝ (ι ∘ f)) := by
        rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from by push_cast; rfl] at hf
        exact (contDiff_succ_iff_fderiv.1 hf).2.2
      have hD_cd : ContDiff ℝ n (fderiv ℝ f) :=
        contDiff_nat_of_isometry_clm_aux n ι' hι' hclosed' (hcomp_eq.symm ▸ hfd_cd)
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from by push_cast; rfl,
        contDiff_succ_iff_fderiv]
      exact ⟨hf_diff', by simp, hD_cd⟩

/-- A map into the domain of a linear isometry with closed range is `C^n` whenever its composition
with the isometry is `C^n` (fully universe-polymorphic). -/
private theorem contDiff_nat_of_isometry_clm {E G F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) (ι : G →L[ℝ] F) (hι : Isometry ι) (hclosed : IsClosed (range ι))
    {f : E → G} (hf : ContDiff ℝ n (ι ∘ f)) : ContDiff ℝ n f := by
  cases n with
  | zero =>
      rw [Nat.cast_zero, contDiff_zero] at hf ⊢
      refine Metric.continuous_iff.2 fun x ε hε ↦ ?_
      obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hf x ε hε
      exact ⟨δ, hδ, fun y hy ↦ by rw [← hι.dist_eq]; exact h y hy⟩
  | succ m =>
      have hf_diff : Differentiable ℝ (ι ∘ f) :=
        hf.differentiable (by exact_mod_cast Nat.succ_ne_zero m)
      obtain ⟨hf_diff', hcomp_eq⟩ :=
        differentiable_and_compL_fderiv_of_isometry ι hι hclosed hf_diff
      let ι' : (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] F) := ContinuousLinearMap.compL ℝ E G F ι
      obtain ⟨hι', hclosed'⟩ := isometry_compL_of_isometry (E := E) ι hι hclosed
      have hfd_cd : ContDiff ℝ m (fderiv ℝ (ι ∘ f)) := by
        rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from by push_cast; rfl] at hf
        exact (contDiff_succ_iff_fderiv.1 hf).2.2
      have hD_cd : ContDiff ℝ m (fderiv ℝ f) :=
        contDiff_nat_of_isometry_clm_aux m ι' hι' hclosed' (hcomp_eq.symm ▸ hfd_cd)
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from by push_cast; rfl,
        contDiff_succ_iff_fderiv]
      exact ⟨hf_diff', by simp, hD_cd⟩

/-- A map into `ManifoldC0Alpha A α` is `ContDiff ℝ ∞` whenever every chart component is
`ContDiff ℝ ∞` into `HolderSpace α (A.innerClosedBall i) ℝ`. -/
theorem contDiff_infty_toManifoldC0Alpha {X E M : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {A : PrecompactAtlas E M} {α : ℝ≥0} {f : X → ManifoldC0Alpha A α}
    (hf : ∀ i : Fin A.N, ContDiff ℝ ∞ (fun x ↦ (f x).chartVal i)) :
    ContDiff ℝ ∞ f := by
  let ι : ManifoldC0Alpha A α →L[ℝ] C0ChartProd A α := (c0CompatSubmodule A α).subtypeL
  have hι : Isometry ι := isometry_subtype_coe
  have hclosed : IsClosed (range ι) := by
    have hr : range ι = (c0CompatSubmodule A α : Set (C0ChartProd A α)) := Subtype.range_coe
    rw [hr]
    exact isClosed_c0CompatSubmodule A α
  have hcomp : ContDiff ℝ ∞ (ι ∘ f) := contDiff_pi.2 fun i ↦ hf i
  exact contDiff_infty.2 fun n ↦
    contDiff_nat_of_isometry_clm n ι hι hclosed (hcomp.of_le (by simp))

/-- Product rule for a `Finset` product of real functions. -/
private theorem hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ} (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) * f' i) x := by
  induction s using Finset.induction_on with
  | empty =>
      simpa using hasDerivAt_const x (1 : ℝ)
  | @insert a s ha ih =>
      have ha_d : HasDerivAt (f a) (f' a) x := h a (Finset.mem_insert_self a s)
      have hs_d := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
      have hmul := ha_d.mul hs_d
      have hfun : (fun t ↦ ∏ i ∈ insert a s, f i t) =
          fun t ↦ f a t * ∏ i ∈ s, f i t :=
        funext fun t ↦ Finset.prod_insert ha
      rw [hfun]
      refine hmul.congr_deriv ?_
      rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (f' a), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : a ≠ i := fun hEq ↦ ha (hEq ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]), mul_assoc]

/-- **Real Jacobi determinant derivative**: for any invertible real matrix `A` and matrix `B`,
`d/ds|_{s=0} det(A + s B) = det(A) * tr(A⁻¹ B)`. -/
theorem hasDerivAt_det_add_smul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsUnit A.det) :
    HasDerivAt (fun s : ℝ ↦ (A + s • B).det) (A.det * (A⁻¹ * B).trace) 0 := by
  let C : Matrix (Fin d) (Fin d) ℝ := A⁻¹ * B
  have hrew : (fun s : ℝ ↦ (A + s • B).det) =
      fun s : ℝ ↦ A.det * (1 + s • C).det := funext fun s ↦ by
    have hmul : A * (1 + s • C) = A + s • B := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv A hA, Matrix.one_mul]
    rw [← Matrix.det_mul, hmul]
  rw [hrew]
  refine HasDerivAt.const_mul A.det ?_
  have hdet : (fun s : ℝ ↦ (1 + s • C).det) =
      fun s : ℝ ↦ ∑ p : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign p : ℤ) : ℝ) *
          ∏ a : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) (p a) a + s * C (p a) a) :=
    funext fun s ↦ by
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
      rfl
  rw [hdet]
  have hterm : ∀ p : Equiv.Perm (Fin d),
      HasDerivAt
        (fun s : ℝ ↦ ((Equiv.Perm.sign p : ℤ) : ℝ) *
          ∏ a : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) (p a) a + s * C (p a) a))
        (if p = 1 then C.trace else 0) 0 := fun p ↦ by
    have hprod : HasDerivAt
        (fun s : ℝ ↦ ∏ a : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) (p a) a + s * C (p a) a))
        (∑ a : Fin d, (∏ b ∈ Finset.univ.erase a,
            ((1 : Matrix (Fin d) (Fin d) ℝ) (p b) b + 0 * C (p b) b)) * C (p a) a) 0 :=
      hasDerivAt_finset_prod Finset.univ fun a _ ↦ by
        simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (C (p a) a)).const_add
          ((1 : Matrix (Fin d) (Fin d) ℝ) (p a) a)
    have hmul := hprod.const_mul ((Equiv.Perm.sign p : ℤ) : ℝ)
    refine hmul.congr_deriv ?_
    split_ifs with hp
    · subst hp
      simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, zero_mul, add_zero,
        Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have h1 : ∏ b ∈ Finset.univ.erase a,
          (1 : Matrix (Fin d) (Fin d) ℝ) ((1 : Equiv.Perm (Fin d)) b) b = 1 :=
        Finset.prod_eq_one fun b _ ↦ by rw [Equiv.Perm.one_apply]; exact Matrix.one_apply_eq b
      rw [h1, one_mul, Equiv.Perm.one_apply]
    · have hex : ∃ a₁ : Fin d, p a₁ ≠ a₁ := by
        by_contra hall
        push Not at hall
        exact hp (Equiv.ext hall)
      obtain ⟨a₁, ha₁⟩ := hex
      have ha₂ : p (p a₁) ≠ p a₁ := fun h ↦ ha₁ (p.injective h)
      suffices hsum : ∑ a : Fin d,
          (∏ b ∈ Finset.univ.erase a,
            ((1 : Matrix (Fin d) (Fin d) ℝ) (p b) b + 0 * C (p b) b)) * C (p a) a = 0 by
        rw [hsum, mul_zero]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hzero : ∏ b ∈ Finset.univ.erase a,
          ((1 : Matrix (Fin d) (Fin d) ℝ) (p b) b + 0 * C (p b) b) = 0 := by
        by_cases h1 : a = a₁
        · refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h1 ▸ ha₁, Finset.mem_univ (p a₁)⟩) ?_
          simp [Matrix.one_apply_ne ha₂]
        · refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm h1, Finset.mem_univ a₁⟩) ?_
          simp [Matrix.one_apply_ne ha₁]
      rw [hzero, zero_mul]
  have hsum := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) ↦ hterm p
  refine hsum.congr_deriv ?_
  simp [C]

end SmoothHelpers

/-! ### Part 2: Holomorphic Chart Formula for `i∂∂̄` and Vanishing of `laplaceCoeffB` -/

section HolomorphicChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The `RiemannianBundle` instance on `M` associated with a Kähler form `hσ`. -/
@[instance_reducible]
def kahlerRiemannianBundle {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩

/-- Smoothness of `kahlerRiemannianBundle hσ`. -/
theorem kahlerContMDiffRiemannianBundle {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    let _ := kahlerRiemannianBundle hσ
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  let _ := kahlerRiemannianBundle hσ
  Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric

omit [FiniteDimensional ℂ E] in
/-- In any holomorphic chart `p`, `J` acts on the inverse tangent trivialization by
multiplication with `Complex.I` in the model space `E`. -/
theorem ofComplexManifold_symm_trivializationAt (p : M) {x : M} (hx : x ∈ (chartAt E p).source)
    (v : E) :
    SmoothAlmostComplexStructure.ofComplexManifold E M x
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symm x v) =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symm x (Complex.I • v) := by
  have hxbase : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have h1 : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symm x v =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ x v :=
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL_apply (R := ℝ) hxbase v).symm
  have h2 : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symm x (Complex.I • v) =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ x (Complex.I • v) :=
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL_apply (R := ℝ) hxbase (Complex.I • v)).symm
  let w : E := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symm x v
  change SmoothAlmostComplexStructure.ofComplexManifold E M x w =
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symm x (Complex.I • v)
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply x w]
  have hw : w = (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL ℝ x v := h1
  rw [hw, h2, TangentBundle.symmL_trivializationAt_eq_core hx]
  exact (tangentCoordChange_smul ℝ (𝕜' := ℂ) ⟨hx, mem_chart_source E x⟩ Complex.I v).symm

/-- Directional derivative along `(trivializationAt p).symm x v` is the model-space directional
derivative of `f ∘ (extChartAt p).symm` along `v`. -/
theorem mvfderiv_symm_trivializationAt (p : M) {x : M} (hx : x ∈ (chartAt E p).source)
    {f : M → ℝ} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f x) (v : E) :
    mvfderiv 𝓘(ℝ, E) f x ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symm x v) =
      fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) (extChartAt 𝓘(ℝ, E) p x) v := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hxbase : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  let b := Module.finBasis ℝ E
  have hv : v = ∑ a : Fin (Module.finrank ℝ E), b.repr v a • b a := (b.sum_repr v).symm
  have hsymm : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symm x v =
      ∑ a : Fin (Module.finrank ℝ E),
        b.repr v a • Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) p a x := by
    rw [← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL_apply (R := ℝ) hxbase v]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, Riemannian.Tensor.chartLocalFrame_eq_symmL]
  rw [hsymm, map_sum]
  conv_rhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, map_smul, Riemannian.Tensor.mvfderiv_chartLocalFrame (I := 𝓘(ℝ, E)) p hx hf a]

/-- Constant coordinate vector field `y ↦ (trivializationAt p).symm y v` is `MDifferentiableAt`
at every point of `(chartAt E p).source`. -/
private theorem mdifferentiableAt_symm_trivializationAt (p : M) {x : M}
    (hx : x ∈ (chartAt E p).source) (v : E) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun y : M ↦ (⟨y, (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symm y v⟩ :
        TangentBundle 𝓘(ℝ, E) M)) x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  let _ : ContMDiffVectorBundle ∞ E (TangentSpace 𝓘(ℝ, E) : M → Type _) 𝓘(ℝ, E) :=
    TangentBundle.contMDiffVectorBundle
  have hxbase : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have hopen : IsOpen (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet :=
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).open_baseSet
  have hcm := TauCeti.Manifold.contMDiffOn_symm_baseSet (I := 𝓘(ℝ, E)) (n := ∞)
    (e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p) v
  exact (hcm.contMDiffAt (hopen.mem_nhds hxbase)).mdifferentiableAt (by simp)

/-- **Holomorphic chart formula for `realIDelDelBar`**: in any holomorphic chart `p` and for any
smooth function `φ`, `(i∂∂̄ φ)(X_v, J X_w) = (1/2) (D²(φ ∘ e⁻¹)(v, w) + D²(φ ∘ e⁻¹)(i v, i w))`.
There are no Christoffel symbols and no first-order derivatives of `φ`. -/
theorem realIDelDelBar_eval₂_symm_trivializationAt (p : M)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {x : M} (hx : x ∈ (chartAt E p).source) (v w : E) :
    let e := extChartAt 𝓘(ℝ, E) p
    let t := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
    (realIDelDelBar E φ).eval₂ x (t.symm x v)
        (SmoothAlmostComplexStructure.ofComplexManifold E M x (t.symm x w)) =
      (2⁻¹ : ℝ) *
        (fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e x) v w +
         fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e x) (Complex.I • v) (Complex.I • w)) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (WithTop.coe_le_coe.2 le_top)
  intro e t
  let X : (y : M) → TangentSpace 𝓘(ℝ, E) y := fun y ↦ t.symm y v
  let Y : (y : M) → TangentSpace 𝓘(ℝ, E) y := fun y ↦ t.symm y (Complex.I • w)
  have hX_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) x :=
    mdifferentiableAt_symm_trivializationAt p hx v
  have hY_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun y ↦ (⟨y, Y y⟩ : TangentBundle 𝓘(ℝ, E) M)) x :=
    mdifferentiableAt_symm_trivializationAt p hx (Complex.I • w)
  have hJeq : SmoothAlmostComplexStructure.ofComplexManifold E M x (t.symm x w) = Y x :=
    ofComplexManifold_symm_trivializationAt p hx w
  rw [hJeq, SmoothBundleForm.eval₂_apply, coe_realIDelDelBar,
    SmoothForm.mextDeriv_apply_one (φ := realHalfDC E φ) hX_md hY_md]
  have hbr : mlieBracket 𝓘(ℝ, E) X Y x = 0 :=
    TauCeti.Manifold.mlieBracket_symm_trivializationAt (I := 𝓘(ℝ, E)) p
      (by rwa [extChartAt_source]) v (Complex.I • w)
  rw [hbr]
  have h0 : (realHalfDC E φ).1 x ![(0 : TangentSpace 𝓘(ℝ, E) x)] = 0 := by
    rw [realHalfDC_apply]
    dsimp only
    rw [map_zero, map_zero, mul_zero]
  rw [h0, sub_zero]
  have hy : e x ∈ e.target := e.map_source (by rwa [extChartAt_source])
  have hφ_cd : ContDiffOn ℝ 2 (φ ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp ((φ.contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) p)).of_le (by simp))
  have hφ_at : ContDiffAt ℝ 2 (φ ∘ e.symm) (e x) :=
    hφ_cd.contDiffAt ((isOpen_extChartAt_target p).mem_nhds hy)
  have hdφ_diff : DifferentiableAt ℝ (fderiv ℝ (φ ∘ e.symm)) (e x) :=
    ((hφ_cd.fderiv_of_isOpen (isOpen_extChartAt_target p) (by norm_num)).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hy)).differentiableAt one_ne_zero
  have hderiv_pair (a b : E) :
      mvfderiv 𝓘(ℝ, E) (fun y ↦ (realHalfDC E φ).1 y ![t.symm y b]) x (t.symm x a) =
        -(2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e x) a (Complex.I • b) := by
    have hev : (fun y ↦ (realHalfDC E φ).1 y ![t.symm y b]) =ᶠ[𝓝 x]
        fun y ↦ -(2⁻¹ : ℝ) * fderiv ℝ (φ ∘ e.symm) (e y) (Complex.I • b) := by
      filter_upwards [(chartAt E p).open_source.mem_nhds hx] with y hy_src
      rw [realHalfDC_apply, ofComplexManifold_symm_trivializationAt p hy_src b,
        mvfderiv_symm_trivializationAt p hy_src (φ.contMDiff.mdifferentiable (by simp) y)]
    have hcomp_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ)
        (fun y ↦ -(2⁻¹ : ℝ) * fderiv ℝ (φ ∘ e.symm) (e y) (Complex.I • b)) x := by
      have hfd_apply : DifferentiableAt ℝ
          (fun z : E ↦ -(2⁻¹ : ℝ) * fderiv ℝ (φ ∘ e.symm) z (Complex.I • b)) (e x) :=
        (hdφ_diff.clm_apply (differentiableAt_const _)).const_mul _
      exact hfd_apply.mdifferentiableAt.comp x
        ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hx).mdifferentiableAt (by simp))
    have hmd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ)
        (fun y ↦ (realHalfDC E φ).1 y ![t.symm y b]) x :=
      hcomp_md.congr_of_eventuallyEq hev
    rw [mvfderiv_symm_trivializationAt p hx hmd a]
    have hev_chart : ((fun y ↦ (realHalfDC E φ).1 y ![t.symm y b]) ∘ e.symm) =ᶠ[𝓝 (e x)]
        fun z : E ↦ -(2⁻¹ : ℝ) * fderiv ℝ (φ ∘ e.symm) z (Complex.I • b) := by
      filter_upwards [(isOpen_extChartAt_target p).mem_nhds hy] with z hz
      have hzs : e.symm z ∈ (chartAt E p).source := by
        simpa only [← extChartAt_source (I := 𝓘(ℝ, E))] using e.map_target hz
      simp only [Function.comp_apply]
      rw [realHalfDC_apply, ofComplexManifold_symm_trivializationAt p hzs b,
        mvfderiv_symm_trivializationAt p hzs (φ.contMDiff.mdifferentiable (by simp) _),
        e.right_inv hz]
    rw [hev_chart.fderiv_eq]
    have hfd_eval : HasFDerivAt
        (fun z : E ↦ -(2⁻¹ : ℝ) * fderiv ℝ (φ ∘ e.symm) z (Complex.I • b))
        (-(2⁻¹ : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • b)).comp
          (fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e x)))) (e x) :=
      ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • b)).hasFDerivAt.comp (e x)
        hdφ_diff.hasFDerivAt).const_mul (-(2⁻¹ : ℝ))
    rw [hfd_eval.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul]
  have h1 := hderiv_pair v (Complex.I • w)
  have h2 := hderiv_pair (Complex.I • w) v
  rw [h1, h2]
  have hII : Complex.I • (Complex.I • w) = -w := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hsymm : fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e x) (Complex.I • w) (Complex.I • v) =
      fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e x) (Complex.I • v) (Complex.I • w) :=
    hφ_at.isSymmSndFDerivAt (by simp) (Complex.I • w) (Complex.I • v)
  rw [hII, map_neg, hsymm]
  ring

/-- Specialization of `realIDelDelBar_eval₂_symm_trivializationAt` to `chartLocalFrame`. -/
theorem realIDelDelBar_eval₂_chartLocalFrame_J (p : M)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {x : M} (hx : x ∈ (chartAt E p).source)
    (a c : Fin (Module.finrank ℝ E)) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let e := extChartAt 𝓘(ℝ, E) p
    let b := Module.finBasis ℝ E
    (realIDelDelBar E φ).eval₂ x
        (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) p a x)
        (SmoothAlmostComplexStructure.ofComplexManifold E M x
          (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) p c x)) =
      (2⁻¹ : ℝ) *
        (fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e x) (b a) (b c) +
         fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e x) (Complex.I • b a) (Complex.I • b c)) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  dsimp only
  have hxbase : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  have hframe (k : Fin (Module.finrank ℝ E)) :
      Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) p k x =
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symm x (Module.finBasis ℝ E k) := by
    rw [Riemannian.Tensor.chartLocalFrame_eq_symmL,
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symmL_apply (R := ℝ) hxbase]
  rw [hframe a, hframe c]
  exact realIDelDelBar_eval₂_symm_trivializationAt p φ hx
    (Module.finBasis ℝ E a) (Module.finBasis ℝ E c)

/-- Linear algebra trace identity: for any bilinear form `B` on an inner product space `V` with
basis `X`, Gram matrix `G`, and orthonormal basis `d`,
`∑ k, B (d k) (d k) = ∑ a, ∑ c, G⁻¹ a c * B (X a) (X c)`. -/
private theorem sum_orthonormal_eq_sum_inv_gram_mul {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ}
    (X : Module.Basis (Fin m) ℝ V) (d : OrthonormalBasis (Fin m) ℝ V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ∑ k : Fin m, B (d k) (d k) =
      ∑ a : Fin m, ∑ c : Fin m, (Matrix.gram ℝ X)⁻¹ a c * B (X a) (X c) := by
  let G : Matrix (Fin m) (Fin m) ℝ := Matrix.gram ℝ X
  let P : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k a ↦ X.repr (d k) a
  have hd_exp (k : Fin m) : d k = ∑ a : Fin m, P k a • X a := by
    simp [P]
  have hPGP : P * G * Pᵀ = 1 := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, G, Matrix.gram_apply]
    have hinner : inner ℝ (d k) (d l) =
        ∑ a : Fin m, ∑ c : Fin m, P k a * P l c * inner ℝ (X a) (X c) := by
      conv_lhs => rw [hd_exp k, hd_exp l]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [orthonormal_iff_ite.1 d.orthonormal k l] at hinner
    rw [hinner]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  have hG_inv : Pᵀ * P = G⁻¹ := by
    have hdet1 : P.det * G.det * P.det = 1 := by
      have h1 := congrArg Matrix.det hPGP
      simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using h1
    have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.2 fun h0 ↦ by
      rw [h0, mul_zero, zero_mul] at hdet1; norm_num at hdet1
    have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.2 fun h0 ↦ by
      rw [h0, zero_mul, zero_mul] at hdet1; norm_num at hdet1
    have hleft : G * (Pᵀ * P) = 1 := by
      have h1 : P * (G * Pᵀ * P) = P := by
        calc P * (G * Pᵀ * P) = (P * G * Pᵀ) * P := by simp only [Matrix.mul_assoc]
          _ = 1 * P := by rw [hPGP]
          _ = P := Matrix.one_mul P
      have h2 := congrArg (P⁻¹ * ·) h1
      simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP_unit, Matrix.one_mul] at h2
      simpa only [Matrix.mul_assoc] using h2
    calc Pᵀ * P = G⁻¹ * (G * (Pᵀ * P)) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG_unit, Matrix.one_mul]
      _ = G⁻¹ := by rw [hleft, Matrix.mul_one]
  calc ∑ k : Fin m, B (d k) (d k)
      = ∑ k : Fin m, ∑ a : Fin m, ∑ c : Fin m, P k a * P k c * B (X a) (X c) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          conv_lhs => rw [hd_exp k]
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    _ = ∑ a : Fin m, ∑ c : Fin m, (∑ k : Fin m, P k a * P k c) * B (X a) (X c) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_mul]
    _ = ∑ a : Fin m, ∑ c : Fin m, G⁻¹ a c * B (X a) (X c) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          have hent : (Pᵀ * P) a c = G⁻¹ a c := congrFun (congrFun hG_inv a) c
          rw [← hent, Matrix.mul_apply]
          simp only [Matrix.transpose_apply]

/-- On a Kähler manifold, `chartInvGramMatrix` is `J`-invariant in holomorphic coordinates:
contracting with `Q (I • b a) (I • b c)` equals contracting with `Q (b a) (b c)` for any bilinear
form `Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ`. -/
theorem sum_chartInvGramMatrix_mul_I {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (p : M) {x : M} (hx : x ∈ (chartAt E p).source) (Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := kahlerRiemannianBundle hσ
    let b := Module.finBasis ℝ E
    ∑ a : Fin (Module.finrank ℝ E), ∑ c : Fin (Module.finrank ℝ E),
        Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p x a c *
          Q (Complex.I • b a) (Complex.I • b c) =
      ∑ a : Fin (Module.finrank ℝ E), ∑ c : Fin (Module.finrank ℝ E),
        Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p x a c * Q (b a) (b c) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRiemannianBundle hσ
  dsimp only
  let b := Module.finBasis ℝ E
  have hxbase : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  let eL := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).linearEquivAt ℝ x hxbase
  let X : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).basisAt b hxbase
  have hG : Matrix.gram ℝ X = Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) p x := by
    ext a c
    simp only [Matrix.gram_apply, Riemannian.Tensor.chartGramMatrix_apply,
      Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source p hx, X]
    rfl
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let T : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] E := eL.toLinearMap
  have hXa_symm (a : Fin (Module.finrank ℝ E)) :
      X a = (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symm x (b a) := by
    simp only [X, Trivialization.basisAt, Module.Basis.map_apply,
      Trivialization.linearEquivAt_symm_apply]
  have hTX (a : Fin (Module.finrank ℝ E)) : T (X a) = b a := by
    simp only [T, X, Trivialization.basisAt, Module.Basis.map_apply,
      LinearEquiv.coe_coe, eL]
    exact eL.apply_symm_apply (b a)
  have hTJX (a : Fin (Module.finrank ℝ E)) : T (J.toEndomorphism x (X a)) = Complex.I • b a := by
    have hJe : J.toEndomorphism x (X a) =
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).symm x (Complex.I • b a) := by
      rw [hXa_symm a]
      exact ofComplexManifold_symm_trivializationAt p hx (b a)
    rw [hJe, ← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).linearEquivAt_symm_apply (R := ℝ)
      x hxbase]
    exact eL.apply_symm_apply (Complex.I • b a)
  let B : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ Q (T u) (T v))
      (fun u₁ u₂ v ↦ by rw [map_add, map_add, LinearMap.add_apply])
      (fun r u v ↦ by rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul])
      (fun u v₁ v₂ ↦ by rw [map_add, map_add])
      (fun r u v ↦ by rw [map_smul, map_smul, smul_eq_mul])
  let BJ : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ B (J.toEndomorphism x u) (J.toEndomorphism x v))
      (fun u₁ u₂ v ↦ by rw [map_add, map_add, LinearMap.add_apply])
      (fun r u v ↦ by rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul])
      (fun u v₁ v₂ ↦ by rw [map_add, map_add])
      (fun r u v ↦ by rw [map_smul, map_smul, smul_eq_mul])
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = Module.finrank ℝ E := rfl
  let d : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x) |>.reindex (finCongr hdim)
  have hJ_inner (u v : TangentSpace 𝓘(ℝ, E) x) :
      inner ℝ (J.toEndomorphism x u) (J.toEndomorphism x v) = inner ℝ u v := by
    change hσ.toContMDiffRiemannianMetric.inner x (J x u) (J x v) =
      hσ.toContMDiffRiemannianMetric.inner x u v
    rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
      SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
    exact SmoothTwoForm.invariant_iff.mp hσ.invariant x u (J x v)
  let Jiso : TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (J.toEndomorphism x).toLinearMap
        (-(J.toEndomorphism x)).toLinearMap
        (LinearMap.ext fun v ↦ by
          change (J.toEndomorphism x) (-(J.toEndomorphism x v)) = v
          rw [map_neg]
          change -(J x (J x v)) = v
          rw [J.apply_apply, neg_neg])
        (LinearMap.ext fun v ↦ by
          change -(J x (J x v)) = v
          rw [J.apply_apply, neg_neg])
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq]
        exact hJ_inner v v }
  let dJ : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x) := d.map Jiso
  have h1 := sum_orthonormal_eq_sum_inv_gram_mul X d BJ
  have h2 := sum_orthonormal_eq_sum_inv_gram_mul X dJ B
  have htr : ∑ k : Fin (Module.finrank ℝ E), BJ (d k) (d k) =
      ∑ k : Fin (Module.finrank ℝ E), B (dJ k) (dJ k) :=
    Finset.sum_congr rfl fun k _ ↦ rfl
  rw [htr, h2] at h1
  have hinv : (Matrix.gram ℝ X)⁻¹ =
      Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p x := by
    rw [hG, Riemannian.Tensor.chartInvGramMatrix_def]
  rw [hinv] at h1
  have hL : ∑ a : Fin (Module.finrank ℝ E), ∑ c : Fin (Module.finrank ℝ E),
        Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p x a c *
          Q (Complex.I • b a) (Complex.I • b c) =
      ∑ a : Fin (Module.finrank ℝ E), ∑ c : Fin (Module.finrank ℝ E),
        Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p x a c * BJ (X a) (X c) :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by simp [BJ, B, hTJX]
  have hR : ∑ a : Fin (Module.finrank ℝ E), ∑ c : Fin (Module.finrank ℝ E),
        Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p x a c * Q (b a) (b c) =
      ∑ a : Fin (Module.finrank ℝ E), ∑ c : Fin (Module.finrank ℝ E),
        Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p x a c * B (X a) (X c) :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by simp [B, hTX]
  exact hL.trans (h1.symm.trans hR.symm)

/-- **Holomorphic coordinate formula for the Kähler Laplacian**: for every smooth `φ` and every
point `x ∈ (chartAt E p).source` with `y = extChartAt 𝓘(ℝ, E) p x`,
`kahlerLaplacian hσ φ x = ∑ a, ∑ c, chartInvGramMatrix p x a c * D²(φ ∘ e⁻¹) y (b a) (b c)`. -/
theorem kahlerLaplacian_eq_sum_chartInvGramMatrix_secondFDeriv
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (p : M) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {x : M} (hx : x ∈ (chartAt E p).source) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := kahlerRiemannianBundle hσ
    let e := extChartAt 𝓘(ℝ, E) p
    let b := Module.finBasis ℝ E
    kahlerLaplacian hσ φ x =
      ∑ a : Fin (Module.finrank ℝ E), ∑ c : Fin (Module.finrank ℝ E),
        Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p x a c *
          fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e x) (b a) (b c) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRiemannianBundle hσ
  dsimp only
  let e := extChartAt 𝓘(ℝ, E) p
  let b := Module.finBasis ℝ E
  set n := Module.finrank ℂ E
  have hnR : Module.finrank ℝ E = 2 * n := _root_.finrank_real_of_complex E
  obtain ⟨c, hc00, hc11, hc01⟩ := exists_unitaryBasis hσ (n := n) rfl x
  have hsum_half := sum_realIDelDelBar_eval₂_eq_half_kahlerLaplacian hσ φ x hc00 hc11 hc01
  let d0 : Module.Basis (Fin (2 * n)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    unitaryRealBasis (E := E) c
  have hortho : Orthonormal ℝ d0 := by
    have hK := unitaryRealBasis_orthonormal_kahlerSpace hσ x hc00 hc11 hc01
    rw [orthonormal_iff_ite] at hK ⊢
    intro i j
    have hij := hK i j
    rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
      WithMetric.mfderiv_ofWithMetric_apply] at hij
    exact hij
  let d : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    (d0.toOrthonormalBasis hortho).reindex (finCongr hnR.symm)
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let B : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ (realIDelDelBar E φ).eval₂ x u (J.toEndomorphism x v))
      (fun u₁ u₂ v ↦ SmoothBundleForm.eval₂_add_left _ _ _ _ _)
      (fun r u v ↦ SmoothBundleForm.eval₂_smul_left _ _ _ _ _)
      (fun u v₁ v₂ ↦ by rw [map_add, SmoothBundleForm.eval₂_add_right])
      (fun r u v ↦ by rw [map_smul, SmoothBundleForm.eval₂_smul_right])
  have hsumB : ∑ k : Fin (Module.finrank ℝ E), B (d k) (d k) = kahlerLaplacian hσ φ x := by
    have hre : ∑ k : Fin (Module.finrank ℝ E), B (d k) (d k) =
        ∑ k : Fin (2 * n), B (d0 k) (d0 k) :=
      Fintype.sum_equiv (finCongr hnR) _ _ fun k ↦ by
        simp [d, OrthonormalBasis.reindex_apply, Module.Basis.coe_toOrthonormalBasis]
    rw [hre]
    have hsplit : ∑ k : Fin (2 * n), B (d0 k) (d0 k) =
        ∑ j : Fin n, (B (c j) (c j) + B (Complex.I • c j) (Complex.I • c j)) := by
      let idx := complexRealIndexEquiv n
      rw [← Equiv.sum_comp idx, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.sum_univ_two]
      have h0 : d0 (idx (j, 0)) = c j := by
        change (c.complexToReal.reindex idx) (idx (j, 0)) = c j
        rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]; simp
      have h1 : d0 (idx (j, 1)) = Complex.I • c j := by
        change (c.complexToReal.reindex idx) (idx (j, 1)) = Complex.I • c j
        rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]; simp
      rw [h0, h1]
    rw [hsplit]
    have hB_I (j : Fin n) : B (Complex.I • c j) (Complex.I • c j) = B (c j) (c j) := by
      let vj : TangentSpace 𝓘(ℝ, E) x := c j
      let wj : TangentSpace 𝓘(ℝ, E) x := Complex.I • c j
      change (realIDelDelBar E φ).eval₂ x wj (J.toEndomorphism x wj) =
        (realIDelDelBar E φ).eval₂ x vj (J.toEndomorphism x vj)
      have hJ1 : J.toEndomorphism x wj = -vj := by
        change J x (Complex.I • c j) = -c j
        rw [SmoothAlmostComplexStructure.ofComplexManifold_apply x (Complex.I • c j),
          smul_smul, Complex.I_mul_I, neg_one_smul]
      have hJ2 : J.toEndomorphism x vj = wj :=
        SmoothAlmostComplexStructure.ofComplexManifold_apply x (c j)
      rw [hJ1, hJ2, SmoothBundleForm.eval₂_neg_right, SmoothBundleForm.eval₂_swap, neg_neg]
    simp_rw [hB_I, ← two_mul, ← Finset.mul_sum]
    have hB_eq (j : Fin n) :
        B (c j) (c j) = (realIDelDelBar E φ).eval₂ x (c j) (Complex.I • c j) := by
      change (realIDelDelBar E φ).eval₂ x (c j) (J x (c j)) = _
      rw [SmoothAlmostComplexStructure.ofComplexManifold_apply x (c j)]
    simp_rw [hB_eq]
    rw [hsum_half]
    ring
  have hxbase : x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  let X : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).basisAt b hxbase
  have hG : (Matrix.gram ℝ X)⁻¹ = Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p x := by
    rw [Riemannian.Tensor.chartInvGramMatrix_def]
    congr 1
    ext a c
    simp only [Matrix.gram_apply, Riemannian.Tensor.chartGramMatrix_apply,
      Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source p hx, X]
    rfl
  rw [← hsumB, sum_orthonormal_eq_sum_inv_gram_mul X d B, hG]
  have hB_frame (a c : Fin (Module.finrank ℝ E)) :
      B (X a) (X c) = (2⁻¹ : ℝ) *
        (fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e x) (b a) (b c) +
         fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e x) (Complex.I • b a) (Complex.I • b c)) := by
    change (realIDelDelBar E φ).eval₂ x (X a) (J x (X c)) = _
    have hXa : X a = Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) p a x :=
      (Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source p hx a).symm
    have hXc : X c = Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) p c x :=
      (Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source p hx c).symm
    rw [hXa, hXc]
    exact realIDelDelBar_eval₂_chartLocalFrame_J p φ hx a c
  simp_rw [hB_frame, mul_add, ← mul_assoc, mul_comm _ (2⁻¹ : ℝ), mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  let Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e x) u v)
      (fun u₁ u₂ v ↦ by simp) (fun r u v ↦ by simp)
      (fun u v₁ v₂ ↦ by simp) (fun r u v ↦ by simp)
  have hI_eq :
      ∑ a : Fin (Module.finrank ℝ E), ∑ c : Fin (Module.finrank ℝ E),
          Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p x a c *
            fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e x) (Complex.I • b a) (Complex.I • b c) =
        ∑ a : Fin (Module.finrank ℝ E), ∑ c : Fin (Module.finrank ℝ E),
          Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) p x a c *
            fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e x) (b a) (b c) :=
    sum_chartInvGramMatrix_mul_I hσ p hx Q
  rw [hI_eq]
  ring

/-- The Kähler Laplacian `kahlerLaplacian hσ u x` agrees with `Manifold.laplaceBeltrami` on `M`
equipped with `kahlerRiemannianBundle hσ`. -/
theorem kahlerLaplacian_eq_laplaceBeltrami {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {u : M → ℝ} {x : M} (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 u x) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := kahlerRiemannianBundle hσ
    let _ := kahlerContMDiffRiemannianBundle hσ
    kahlerLaplacian hσ u x = TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerContMDiffRiemannianBundle hσ
  let x' : KahlerSpace hσ := WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x
  let toKS : TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E) x' :=
    { toLinearEquiv :=
        { toFun := fun v : TangentSpace 𝓘(ℝ, E) x ↦ (v : TangentSpace 𝓘(ℝ, E) x')
          invFun := fun v : TangentSpace 𝓘(ℝ, E) x' ↦ (v : TangentSpace 𝓘(ℝ, E) x)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      norm_map' := fun v ↦ by
        let v' : TangentSpace 𝓘(ℝ, E) x' := v
        have hsq : ‖v'‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq v', ← real_inner_self_eq_norm_sq v]
          have hw := WithMetric.inner_def (g := hσ.toContMDiffRiemannianMetric) (x := x') v' v'
          rw [WithMetric.mfderiv_ofWithMetric_apply] at hw
          exact hw
        have h1 : 0 ≤ ‖v'‖ := norm_nonneg _
        have h2 : 0 ≤ ‖v‖ := norm_nonneg _
        change ‖v'‖ = ‖v‖
        nlinarith }
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
  change TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric) x' =
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x
  rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ _ (b.map toKS),
    TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) u x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := WithMetric.hessian_comp_ofWithMetric (g := hσ.toContMDiffRiemannianMetric)
    (by simp : (1 : ℕ∞ω) ≤ ∞) hu (b i) (b i)
  rw [WithMetric.mfderiv_toWithMetric_apply] at h
  exact h

/-- **Harmonicity of holomorphic coordinates**: on any Kähler manifold, the first-order Laplacian
coefficient `laplaceCoeffB` vanishes identically in every holomorphic coordinate chart. -/
theorem laplaceCoeffB_eq_zero_of_isKahler [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (p : M) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).target)
    (l : Fin (Module.finrank ℝ E)) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ := kahlerRiemannianBundle hσ
    laplaceCoeffB (E := E) p y l = 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ := kahlerRiemannianBundle hσ
  let _ := kahlerContMDiffRiemannianBundle hσ
  let e := extChartAt 𝓘(ℝ, E) p
  let b := Module.finBasis ℝ E
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p) y hy
  let bump : ContDiffBump y :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  let coord : E →L[ℝ] ℝ := (ContinuousLinearMap.proj l).comp b.equivFunL.toContinuousLinearMap
  let fE : E → ℝ := fun z ↦ bump z * coord z
  have hfE_cd : ContDiff ℝ ∞ fE := bump.contDiff.mul coord.contDiff
  have hfE_supp_sub : tsupport fE ⊆ closedBall y (r / 2) :=
    (tsupport_mul_subset_left (f := (bump : E → ℝ)) (g := coord)).trans
      (by simpa [bump] using bump.tsupport_eq.subset)
  have hfE_compact : HasCompactSupport fE :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y (r / 2))
      (subset_tsupport fE |>.trans hfE_supp_sub)
  have hfE_target : tsupport fE ⊆ e.target := hfE_supp_sub.trans fun z hz ↦
    hball (mem_ball.2 ((mem_closedBall.1 hz).trans_lt (by linarith)))
  obtain ⟨φFun, hφ_cd, _, _, hφ_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := 𝓘(ℝ, E)) (c := p)
      hfE_cd hfE_compact hfE_target
  let φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨φFun, hφ_cd⟩
  have hxs : e.symm y ∈ (chartAt E p).source := by
    simpa only [← extChartAt_source (I := 𝓘(ℝ, E))] using e.map_target hy
  have hlap1 := laplaceBeltrami_comp_symm_eq (E := E) p (φ.contMDiff.of_le (by simp)) hy
  have hlap2 : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) φ (e.symm y) =
      ∑ a : Fin (Module.finrank ℝ E), ∑ c : Fin (Module.finrank ℝ E),
        laplaceCoeffA (E := E) p y a c *
          fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) y (b a) (b c) := by
    have hK := kahlerLaplacian_eq_sum_chartInvGramMatrix_secondFDeriv hσ p φ hxs
    dsimp only at hK
    rw [e.right_inv hy] at hK
    have hlb : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) φ (e.symm y) =
        kahlerLaplacian hσ φ (e.symm y) :=
      (kahlerLaplacian_eq_laplaceBeltrami hσ (φ.contMDiff.of_le (by simp)).contMDiffAt).symm
    rw [hlb, hK]
    rfl
  have hev_lin : (φ ∘ e.symm) =ᶠ[𝓝 y] (coord : E → ℝ) := by
    have hopen : IsOpen (ball y (r / 4) ∩ e.target) :=
      isOpen_ball.inter (isOpen_extChartAt_target p)
    filter_upwards [hopen.mem_nhds ⟨mem_ball_self (by linarith), hy⟩] with z ⟨hzb, hzt⟩
    simp only [Function.comp_apply]
    change φFun (e.symm z) = coord z
    rw [hφ_eq z hzt]
    have h1 : bump z = 1 := bump.one_of_mem_closedBall (ball_subset_closedBall hzb)
    simp only [fE, h1, one_mul]
  have hfderiv : fderiv ℝ (φ ∘ e.symm) y = coord := by
    rw [hev_lin.fderiv_eq, coord.fderiv]
  have hsum_zero : ∑ j : Fin (Module.finrank ℝ E),
      laplaceCoeffB (E := E) p y j * fderiv ℝ (φ ∘ e.symm) y (b j) = 0 := by
    linarith [hlap1, hlap2]
  have hdelta (j : Fin (Module.finrank ℝ E)) : coord (b j) = if j = l then 1 else 0 := by
    simp only [coord, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearEquiv.coe_coe, Module.Basis.equivFunL_apply, Module.Basis.repr_self,
      Finsupp.single_apply, eq_comm]
  rw [hfderiv] at hsum_zero
  simp only [hdelta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hsum_zero
  exact hsum_zero

end HolomorphicChart

end BandoMabuchi
end TauCeti

end
