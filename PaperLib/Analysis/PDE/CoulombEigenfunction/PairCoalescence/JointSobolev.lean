/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.KSLift
public import PaperLib.Analysis.PDE.CoulombEigenfunction.PairCoalescence.TangentialAnalytic

import PaperLib.Analysis.PDE.EllipticAnalytic.ConcentricH2
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.ContDiffRepresentative
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Joint $(z, y)$ Coordinate Derivatives, Cylinder Domains, and Weighted Leibniz Bounds

This module provides the joint $\mathbb{R}^4 \times \mathbb{R}^d$ coordinate-derivative
infrastructure supporting `LocalAnalytic`:

1. **Coordinate list derivatives and commutation**: `listDeriv`, `splitList4d`,
   `listDeriv_splitList4d`, `norm_iteratedFDeriv_le_sum_listDeriv`, and the local
   $H^{n+1} \hookrightarrow L^\infty$ Sobolev embedding `exists_abs_le_sum_lpNorm_iteratedFDeriv`.
2. **Product cylinders `boxSet` and $z$-Laplacian commutation**: `boxSet`,
   `setIntegral_boxSet_eq_prod`, `zListDeriv`, `laplacian_zListDeriv_pair4d`,
   `tangDeriv_ksLift_eq_listDeriv`.
3. **Weighted $L^2$ Leibniz estimate**: `lpNorm_zListDeriv_mul_boxSet` propagating `L^2` Gevrey-1
   estimates across products on concentric cylinders `boxSet y₀ (2 * r_z - k * ρ) r_y`.
-/

@[expose] public section

noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 1: Coordinate List Derivatives, Splitting, and Sobolev Embeddings -/

section ListDerivatives

private theorem fderiv_fderiv_apply_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℝ} {x : E} (hw : ContDiffAt ℝ 2 w x) (u v : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ w y v) x u = fderiv ℝ (fun y ↦ fderiv ℝ w y u) x v := by
  have hw1 : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hw1 (differentiableAt_const v),
    fderiv_clm_apply hw1 (differentiableAt_const u)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (ContDiffAt.isSymmSndFDerivAt hw (by simp)).eq u v

/-- Iterated coordinate directional derivative along a list of basis indices. -/
def listDeriv {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    List (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ
  | [] => g
  | i :: l => fun x ↦ fderiv ℝ (listDeriv g l) x (EuclideanSpace.basisFun (Fin n) ℝ i)

/-- Smoothness of `listDeriv g l` on an open set `U`. -/
lemma listDeriv_contDiffOn {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ ∞ g U) :
    ∀ l : List (Fin n), ContDiffOn ℝ ∞ (listDeriv g l) U
  | [] => hg
  | _ :: l => ((listDeriv_contDiffOn hU hg l).fderiv_of_isOpen hU (by simp)).clm_apply
      contDiffOn_const

/-- Concatenation property for `listDeriv`. -/
lemma listDeriv_append {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (l₁ l₂ : List (Fin n)) : listDeriv g (l₁ ++ l₂) = listDeriv (listDeriv g l₂) l₁ := by
  induction l₁ with
  | nil => rfl
  | cons i l₁ ih => funext x; simp only [List.cons_append, listDeriv, ih]

/-- Congruence of `listDeriv` on an open set. -/
lemma listDeriv_congr_open {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} (heq : EqOn g₁ g₂ U) :
    ∀ l : List (Fin n), EqOn (listDeriv g₁ l) (listDeriv g₂ l) U
  | [] => heq
  | _ :: l => fun x hx ↦ by
      have hev : listDeriv g₁ l =ᶠ[𝓝 x] listDeriv g₂ l :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, listDeriv_congr_open hU heq l⟩
      simp only [listDeriv, hev.fderiv_eq]

private lemma listDeriv_eq_iteratedFDeriv {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ ∞ g U) :
    ∀ (l : List (Fin n)) {x : EuclideanSpace ℝ (Fin n)}, x ∈ U →
      listDeriv g l x =
        iteratedFDeriv ℝ l.length g x (fun j ↦ EuclideanSpace.basisFun (Fin n) ℝ (l.get j))
  | [], _, _ => by simp [listDeriv, iteratedFDeriv_zero_apply]
  | i :: l, x, hx => by
      let e := EuclideanSpace.basisFun (Fin n) ℝ
      let w : Fin l.length → EuclideanSpace ℝ (Fin n) := fun j ↦ e (l.get j)
      have hev : listDeriv g l =ᶠ[𝓝 x] fun y ↦ iteratedFDeriv ℝ l.length g y w :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hx, fun y hy ↦ listDeriv_eq_iteratedFDeriv hU hg l hy⟩
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ l.length g) x := by
        have hlt : (l.length : WithTop ℕ∞) < (∞ : WithTop ℕ∞) :=
          WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top l.length)
        have h1 := hg.differentiableOn_iteratedFDerivWithin hlt hU.uniqueDiffOn x hx
        have h2 : iteratedFDerivWithin ℝ l.length g U =ᶠ[𝓝 x] iteratedFDeriv ℝ l.length g :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨U, hU.mem_nhds hx, fun y hy ↦ iteratedFDerivWithin_of_isOpen l.length hU hy⟩
        exact (h1.differentiableAt (hU.mem_nhds hx)).congr_of_eventuallyEq h2.symm
      have hfd : HasFDerivAt (fun y ↦ iteratedFDeriv ℝ l.length g y w)
          ((ContinuousMultilinearMap.apply ℝ _ ℝ w).comp (fderiv ℝ (iteratedFDeriv ℝ l.length g) x))
          x := (ContinuousMultilinearMap.apply ℝ _ ℝ w).hasFDerivAt.comp x hdiff.hasFDerivAt
      dsimp only [listDeriv]
      rw [hev.fderiv_eq, hfd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
        List.length_cons, iteratedFDeriv_succ_apply_left]
      rfl

/-- Pointwise bound of `|listDeriv g l x|` by `‖iteratedFDeriv ℝ l.length g x‖`. -/
lemma norm_listDeriv_le {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ ∞ g U) (l : List (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    |listDeriv g l x| ≤ ‖iteratedFDeriv ℝ l.length g x‖ := by
  rw [listDeriv_eq_iteratedFDeriv hU hg l hx, ← Real.norm_eq_abs]
  exact ((iteratedFDeriv ℝ l.length g x).le_opNorm _).trans_eq (by simp)

/-- Pointwise bound of `‖iteratedFDeriv ℝ k g x‖` by the sum of coordinate `listDeriv`s. -/
lemma norm_iteratedFDeriv_le_sum_listDeriv {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ ∞ g U) (k : ℕ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ k g x‖ ≤ ∑ α : Fin k → Fin n, |listDeriv g (List.ofFn α) x| := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
  have hv : v = fun j ↦ ∑ i : Fin n, (v j i) • e i := funext fun j ↦
    ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (v j)).symm
  conv_lhs => rw [hv]
  have hexp : iteratedFDeriv ℝ k g x (fun j ↦ ∑ i : Fin n, (v j i) • e i) =
      ∑ α : Fin k → Fin n, (∏ j : Fin k, v j (α j)) * iteratedFDeriv ℝ k g x (fun j ↦ e (α j)) := by
    change ((iteratedFDeriv ℝ k g x).toMultilinearMap) (fun j ↦ ∑ i : Fin n, (v j i) • e i) = _
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [MultilinearMap.map_smul_univ]
  rw [hexp]
  calc ‖∑ α : Fin k → Fin n, (∏ j, v j (α j)) * iteratedFDeriv ℝ k g x (fun j ↦ e (α j))‖
      ≤ ∑ α : Fin k → Fin n, ‖(∏ j, v j (α j)) * iteratedFDeriv ℝ k g x (fun j ↦ e (α j))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ α : Fin k → Fin n, |listDeriv g (List.ofFn α) x| * ∏ j : Fin k, ‖v j‖ := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        rw [norm_mul, norm_prod, Real.norm_eq_abs, mul_comm]
        have hld : listDeriv g (List.ofFn α) x = iteratedFDeriv ℝ k g x (fun j ↦ e (α j)) := by
          have hcast : ∀ (l : List (Fin n)) (hl : l.length = k),
              iteratedFDeriv ℝ l.length g x (fun j ↦ e (l.get j)) =
                iteratedFDeriv ℝ k g x (fun j ↦ e (l.get (j.cast hl.symm))) := by
            rintro l rfl; rfl
          rw [listDeriv_eq_iteratedFDeriv hU hg (List.ofFn α) hx, hcast _ (List.length_ofFn)]
          congr 1; ext j; simp
        rw [hld]
        gcongr with j
        exact PiLp.norm_apply_le (v j) (α j)
    _ = (∑ α : Fin k → Fin n, |listDeriv g (List.ofFn α) x|) * ∏ j : Fin k, ‖v j‖ :=
        (Finset.sum_mul _ _ _).symm

private lemma listDeriv_insert_comm {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiffOn ℝ ∞ h U) (i : Fin n) :
    ∀ (L₁ L₂ : List (Fin n)) {x : EuclideanSpace ℝ (Fin n)}, x ∈ U →
      listDeriv h (L₁ ++ i :: L₂) x = listDeriv h (i :: (L₁ ++ L₂)) x
  | [], _, _, _ => rfl
  | j :: L₁, L₂, x, hx => by
      have hev : listDeriv h (L₁ ++ i :: L₂) =ᶠ[𝓝 x] listDeriv h (i :: (L₁ ++ L₂)) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hx, fun y hy ↦ listDeriv_insert_comm hU hh i L₁ L₂ hy⟩
      have hcd : ContDiffAt ℝ 2 (listDeriv h (L₁ ++ L₂)) x :=
        ((listDeriv_contDiffOn hU hh (L₁ ++ L₂)).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
      change fderiv ℝ (listDeriv h (L₁ ++ i :: L₂)) x (EuclideanSpace.basisFun (Fin n) ℝ j) =
        fderiv ℝ (listDeriv h (j :: (L₁ ++ L₂))) x (EuclideanSpace.basisFun (Fin n) ℝ i)
      rw [hev.fderiv_eq]
      exact fderiv_fderiv_apply_comm hcd _ _

/-- Splits a list of `Fin (4 + d)` indices into `(zPart, yPart) : List (Fin 4) × List (Fin d)`. -/
def splitList4d {d : ℕ} : List (Fin (4 + d)) → List (Fin 4) × List (Fin d)
  | [] => ([], [])
  | i :: l =>
      let p := splitList4d l
      Fin.addCases (fun a ↦ (a :: p.1, p.2)) (fun b ↦ (p.1, b :: p.2)) i

/-- Length conservation under `splitList4d`. -/
lemma splitList4d_length {d : ℕ} :
    ∀ l : List (Fin (4 + d)), (splitList4d l).1.length + (splitList4d l).2.length = l.length
  | [] => rfl
  | i :: l => by
      have ih := splitList4d_length l
      induction i using Fin.addCases with
      | left a => simp [splitList4d]; omega
      | right b => simp [splitList4d]; omega

/-- Rewrites `listDeriv h l` by separating the `z`-indices before the `y`-indices. -/
lemma listDeriv_splitList4d {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (4 + d)))}
    (hU : IsOpen U) {h : EuclideanSpace ℝ (Fin (4 + d)) → ℝ} (hh : ContDiffOn ℝ ∞ h U) :
    ∀ (l : List (Fin (4 + d))) {x : EuclideanSpace ℝ (Fin (4 + d))}, x ∈ U →
      listDeriv h l x = listDeriv h
        ((splitList4d l).1.map (Fin.castAdd d) ++ (splitList4d l).2.map (Fin.natAdd 4)) x
  | [], _, _ => rfl
  | i :: l, x, hx => by
      have hev : listDeriv h l =ᶠ[𝓝 x] listDeriv h
          ((splitList4d l).1.map (Fin.castAdd d) ++ (splitList4d l).2.map (Fin.natAdd 4)) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hx, fun y hy ↦ listDeriv_splitList4d hU hh l hy⟩
      change fderiv ℝ (listDeriv h l) x (EuclideanSpace.basisFun (Fin (4 + d)) ℝ i) = _
      rw [hev.fderiv_eq]
      induction i using Fin.addCases with
      | left a =>
          simp only [splitList4d, Fin.addCases_left, List.map_cons, List.cons_append]
          rfl
      | right b =>
          simp only [splitList4d, Fin.addCases_right, List.map_cons]
          exact (listDeriv_insert_comm hU hh (Fin.natAdd 4 b)
            ((splitList4d l).1.map (Fin.castAdd d)) ((splitList4d l).2.map (Fin.natAdd 4)) hx).symm

private lemma laplacian_fderiv_apply {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiffOn ℝ ∞ h U)
    (v : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    Δ (fun y ↦ fderiv ℝ h y v) x = fderiv ℝ (Δ h) x v := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hdv : ContDiffOn ℝ ∞ (fun y ↦ fderiv ℝ h y v) U :=
    (hh.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hΔ_eq : EqOn (Δ h) (fun y ↦ ∑ i : Fin n, fderiv ℝ (fun z ↦ fderiv ℝ h z (e i)) y (e i)) U :=
    fun y hy ↦ laplacian_eq_sum_fderiv_fderiv_apply e
      (((hh.fderiv_of_isOpen hU (m := 1) (by simp)).differentiableOn one_ne_zero y
        hy).differentiableAt (hU.mem_nhds hy))
  have hΔ_ev : Δ h =ᶠ[𝓝 x] fun y ↦ ∑ i : Fin n, fderiv ℝ (fun z ↦ fderiv ℝ h z (e i)) y (e i) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, hΔ_eq⟩
  rw [hΔ_ev.fderiv_eq, fderiv_fun_sum fun i _ ↦ ?_, FunLike.coe_sum, Finset.sum_apply,
    laplacian_eq_sum_fderiv_fderiv_apply e
      (((hdv.fderiv_of_isOpen hU (m := 1) (by simp)).differentiableOn one_ne_zero x
        hx).differentiableAt (hU.mem_nhds hx))]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ h z v) y (e i)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ h z (e i)) y v :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, fun y hy ↦
        fderiv_fderiv_apply_comm ((hh.contDiffAt (hU.mem_nhds hy)).of_le (by simp)) (e i) v⟩
    rw [h1.fderiv_eq]
    have hdi : ContDiffOn ℝ ∞ (fun z ↦ fderiv ℝ h z (e i)) U :=
      (hh.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    exact fderiv_fderiv_apply_comm ((hdi.contDiffAt (hU.mem_nhds hx)).of_le (by simp)) (e i) v
  · have hdi : ContDiffOn ℝ ∞ (fun z ↦ fderiv ℝ h z (e i)) U :=
      (hh.fderiv_of_isOpen hU (by simp)).clm_apply (contDiffOn_const (c := e i))
    exact (((hdi.fderiv_of_isOpen hU (m := 1) (by simp)).clm_apply
      (contDiffOn_const (c := e i))).differentiableOn one_ne_zero x hx).differentiableAt
        (hU.mem_nhds hx)

private lemma laplacian_listDeriv {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ ∞ g U) :
    ∀ (l : List (Fin n)) {x : EuclideanSpace ℝ (Fin n)}, x ∈ U →
      Δ (listDeriv g l) x = listDeriv (Δ g) l x
  | [], _, _ => rfl
  | _ :: l, x, hx => by
      have hev : Δ (listDeriv g l) =ᶠ[𝓝 x] listDeriv (Δ g) l :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hx, fun y hy ↦ laplacian_listDeriv hU hg l hy⟩
      dsimp only [listDeriv]
      rw [laplacian_fderiv_apply hU (listDeriv_contDiffOn hU hg l) _ hx, hev.fderiv_eq]

/-- Addition rule for `listDeriv` on an open set. -/
lemma listDeriv_add {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hf₁ : ContDiffOn ℝ ∞ f₁ U) (hf₂ : ContDiffOn ℝ ∞ f₂ U) :
    ∀ (l : List (Fin n)) {x : EuclideanSpace ℝ (Fin n)}, x ∈ U →
      listDeriv (fun y ↦ f₁ y + f₂ y) l x = listDeriv f₁ l x + listDeriv f₂ l x
  | [], _, _ => rfl
  | _ :: l, x, hx => by
      have hev : listDeriv (fun y ↦ f₁ y + f₂ y) l =ᶠ[𝓝 x]
          fun y ↦ listDeriv f₁ l y + listDeriv f₂ l y :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hx, fun y hy ↦ listDeriv_add hU hf₁ hf₂ l hy⟩
      have hd1 := ((listDeriv_contDiffOn hU hf₁ l).differentiableOn (by simp) x
        hx).differentiableAt (hU.mem_nhds hx)
      have hd2 := ((listDeriv_contDiffOn hU hf₂ l).differentiableOn (by simp) x
        hx).differentiableAt (hU.mem_nhds hx)
      dsimp only [listDeriv]
      rw [hev.fderiv_eq, fderiv_fun_add hd1 hd2, add_apply]

/-- Subtraction rule for `listDeriv` on an open set. -/
lemma listDeriv_sub {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hf₁ : ContDiffOn ℝ ∞ f₁ U) (hf₂ : ContDiffOn ℝ ∞ f₂ U) :
    ∀ (l : List (Fin n)) {x : EuclideanSpace ℝ (Fin n)}, x ∈ U →
      listDeriv (fun y ↦ f₁ y - f₂ y) l x = listDeriv f₁ l x - listDeriv f₂ l x
  | [], _, _ => rfl
  | _ :: l, x, hx => by
      have hev : listDeriv (fun y ↦ f₁ y - f₂ y) l =ᶠ[𝓝 x]
          fun y ↦ listDeriv f₁ l y - listDeriv f₂ l y :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hx, fun y hy ↦ listDeriv_sub hU hf₁ hf₂ l hy⟩
      have hd1 := ((listDeriv_contDiffOn hU hf₁ l).differentiableOn (by simp) x
        hx).differentiableAt (hU.mem_nhds hx)
      have hd2 := ((listDeriv_contDiffOn hU hf₂ l).differentiableOn (by simp) x
        hx).differentiableAt (hU.mem_nhds hx)
      dsimp only [listDeriv]
      rw [hev.fderiv_eq, fderiv_fun_sub hd1 hd2, sub_apply]

/-- Smoothness of a finite list sum of smooth functions on `U`. -/
lemma contDiffOn_list_sum {n : ℕ} {ι : Type*} {U : Set (EuclideanSpace ℝ (Fin n))}
    (L : List ι) {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ a ∈ L, ContDiffOn ℝ ∞ (f a) U) :
    ContDiffOn ℝ ∞ (fun y ↦ (L.map fun a ↦ f a y).sum) U := by
  induction L with
  | nil => simpa using contDiffOn_const
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hf a List.mem_cons_self).add
        (ih fun b hb ↦ hf b (List.mem_cons_of_mem a hb))

/-- List-sum rule for `listDeriv` on an open set. -/
lemma listDeriv_sum_list {n : ℕ} {ι : Type*} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (L : List ι) (f : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ a ∈ L, ContDiffOn ℝ ∞ (f a) U) :
    ∀ (l : List (Fin n)) {x : EuclideanSpace ℝ (Fin n)}, x ∈ U →
      listDeriv (fun y ↦ (L.map fun a ↦ f a y).sum) l x =
        (L.map fun a ↦ listDeriv (f a) l x).sum := by
  induction L with
  | nil =>
      intro l
      induction l with
      | nil => intro x _; simp [listDeriv]
      | cons i l ih =>
          intro x hx
          have hev : listDeriv (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) l =ᶠ[𝓝 x] 0 :=
            Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, fun y hy ↦ ih hy⟩
          simp [listDeriv, hev.fderiv_eq]
  | cons a L ihL =>
      have hcdL : ContDiffOn ℝ ∞ (fun y ↦ (L.map fun b ↦ f b y).sum) U :=
        contDiffOn_list_sum L fun b hb ↦ hf b (List.mem_cons_of_mem a hb)
      have hfa := hf a List.mem_cons_self
      intro l
      induction l with
      | nil => intro x _; simp [listDeriv]
      | cons i l ihl =>
          intro x hx
          have hev : listDeriv (fun y ↦ f a y + (L.map fun b ↦ f b y).sum) l =ᶠ[𝓝 x]
              fun y ↦ listDeriv (f a) l y + listDeriv (fun z ↦ (L.map fun b ↦ f b z).sum) l y :=
            Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, fun y hy ↦ by
              have haL' := ihl hy
              have hL' := ihL (fun b hb ↦ hf b (List.mem_cons_of_mem a hb)) l hy
              simp only [List.map_cons, List.sum_cons] at haL'
              exact haL'.trans (congrArg _ hL'.symm)⟩
          have hd1 := ((listDeriv_contDiffOn hU hfa l).differentiableOn (by simp) x
            hx).differentiableAt (hU.mem_nhds hx)
          have hd2 := ((listDeriv_contDiffOn hU hcdL l).differentiableOn (by simp) x
            hx).differentiableAt (hU.mem_nhds hx)
          simp only [List.map_cons, List.sum_cons] at hev ⊢
          change fderiv ℝ (listDeriv (fun y ↦ f a y + (L.map fun b ↦ f b y).sum) l) x _ = _
          rw [hev.fderiv_eq, fderiv_fun_add hd1 hd2, add_apply]
          congr 1
          exact ihL (fun b hb ↦ hf b (List.mem_cons_of_mem a hb)) (i :: l) hx

/-- Finset-sum rule for `listDeriv` on an open set. -/
lemma listDeriv_finset_sum {n : ℕ} {ι : Type*} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ∀ a ∈ s, ContDiffOn ℝ ∞ (f a) U) :
    ∀ (l : List (Fin n)) {x : EuclideanSpace ℝ (Fin n)}, x ∈ U →
      listDeriv (fun y ↦ ∑ a ∈ s, f a y) l x = ∑ a ∈ s, listDeriv (f a) l x := by
  intro l x hx
  have h1 := listDeriv_sum_list hU s.toList f (fun a ha ↦ hf a (Finset.mem_toList.mp ha)) l hx
  have hfn1 : (fun y ↦ ∑ a ∈ s, f a y) = fun y ↦ (s.toList.map fun a ↦ f a y).sum :=
    funext fun y ↦ by rw [Finset.sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rw [hfn1, h1, Finset.sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]

private def subseqSplits {α : Type*} : List α → List (List α × List α)
  | [] => [([], [])]
  | a :: l => (subseqSplits l).map (fun p ↦ (a :: p.1, p.2)) ++
      (subseqSplits l).map (fun p ↦ (p.1, a :: p.2))

private lemma subseqSplits_length_add {α : Type*} :
    ∀ (l : List α) (p : List α × List α), p ∈ subseqSplits l → p.1.length + p.2.length = l.length
  | [], p, hp => by simp [subseqSplits] at hp; simp [hp]
  | _ :: l, p, hp => by
      simp only [subseqSplits, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;>
        · have := subseqSplits_length_add l q hq; simp; omega

private lemma listDeriv_mul {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {W g : EuclideanSpace ℝ (Fin n) → ℝ} (hW : ContDiffOn ℝ ∞ W U) (hg : ContDiffOn ℝ ∞ g U) :
    ∀ (l : List (Fin n)) {x : EuclideanSpace ℝ (Fin n)}, x ∈ U →
      listDeriv (fun y ↦ W y * g y) l x =
        ((subseqSplits l).map fun p ↦ listDeriv W p.1 x * listDeriv g p.2 x).sum
  | [], _, _ => by simp [listDeriv, subseqSplits]
  | _ :: l, x, hx => by
      have hev : listDeriv (fun y ↦ W y * g y) l =ᶠ[𝓝 x]
          fun y ↦ ((subseqSplits l).map fun p ↦ listDeriv W p.1 y * listDeriv g p.2 y).sum :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hx, fun y hy ↦ listDeriv_mul hU hW hg l hy⟩
      have hhd : ∀ (L : List (List (Fin n) × List (Fin n))),
          HasFDerivAt (fun y ↦ (L.map fun p ↦ listDeriv W p.1 y * listDeriv g p.2 y).sum)
            (L.map fun p ↦ listDeriv g p.2 x • fderiv ℝ (listDeriv W p.1) x +
              listDeriv W p.1 x • fderiv ℝ (listDeriv g p.2) x).sum x := fun L ↦ by
        induction L with
        | nil => simpa using hasFDerivAt_const (0 : ℝ) x
        | cons p L ih =>
            have h1 := (((listDeriv_contDiffOn hU hW p.1).differentiableOn (by simp) x
              hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
            have h2 := (((listDeriv_contDiffOn hU hg p.2).differentiableOn (by simp) x
              hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
            have h3 : HasFDerivAt
                (fun y ↦ listDeriv W p.1 y * listDeriv g p.2 y +
                  (L.map fun q ↦ listDeriv W q.1 y * listDeriv g q.2 y).sum)
                ((listDeriv g p.2 x • fderiv ℝ (listDeriv W p.1) x +
                  listDeriv W p.1 x • fderiv ℝ (listDeriv g p.2) x) +
                  (L.map fun q ↦ listDeriv g q.2 x • fderiv ℝ (listDeriv W q.1) x +
                    listDeriv W q.1 x • fderiv ℝ (listDeriv g q.2) x).sum) x := by
              simpa only [Pi.add_def, Pi.mul_apply, add_comm (listDeriv W p.1 x • _)] using
                (h1.mul h2).add ih
            simpa only [List.map_cons, List.sum_cons] using h3
      dsimp only [listDeriv]
      rw [hev.fderiv_eq, (hhd (subseqSplits l)).fderiv]
      have hsum_apply : ∀ (L : List (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
          (v : EuclideanSpace ℝ (Fin n)), L.sum v = (L.map fun T ↦ T v).sum := fun L v ↦ by
        induction L with | nil => simp | cons T L ih => simp [ih]
      rw [hsum_apply]
      simp only [subseqSplits, List.map_append, List.sum_append, List.map_map, Function.comp_def,
        add_apply, smul_apply, smul_eq_mul, listDeriv]
      induction subseqSplits l with
      | nil => simp
      | cons p L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma sum_subseqSplits_length {α : Type*} (F : ℕ → ℕ → ℝ) :
    ∀ l : List α,
      ((subseqSplits l).map fun p ↦ F p.1.length p.2.length).sum =
        ∑ j ∈ Finset.range (l.length + 1), (l.length.choose j : ℝ) * F j (l.length - j)
  | [] => by simp [subseqSplits]
  | _ :: l => by
      simp only [subseqSplits, List.map_append, List.sum_append, List.map_map, Function.comp_def,
        List.length_cons]
      rw [sum_subseqSplits_length (fun j k ↦ F (j + 1) k) l,
        sum_subseqSplits_length (fun j k ↦ F j (k + 1)) l]
      have h1 : ∑ j ∈ Finset.range (l.length + 1),
            (l.length.choose j : ℝ) * F (j + 1) (l.length - j) =
          (∑ j ∈ Finset.range l.length, (l.length.choose j : ℝ) * F (j + 1) (l.length - j)) +
            F (l.length + 1) 0 := by
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
      have h2 : ∑ j ∈ Finset.range (l.length + 1),
            (l.length.choose j : ℝ) * F j (l.length - j + 1) =
          F 0 (l.length + 1) + ∑ j ∈ Finset.range l.length,
            (l.length.choose (j + 1) : ℝ) * F (j + 1) (l.length - j) := by
        rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
          add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < l.length := Finset.mem_range.mp hj
        rw [show l.length - (j + 1) + 1 = l.length - j by omega]
      have h3 : ∑ j ∈ Finset.range (l.length + 1 + 1),
            ((l.length + 1).choose j : ℝ) * F j (l.length + 1 - j) =
          F 0 (l.length + 1) +
            (∑ j ∈ Finset.range l.length,
              ((l.length + 1).choose (j + 1) : ℝ) * F (j + 1) (l.length - j)) +
            F (l.length + 1) 0 := by
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
          Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        have heq : ∑ j ∈ Finset.range l.length,
              ((l.length + 1).choose (j + 1) : ℝ) * F (j + 1) (l.length + 1 - (j + 1)) =
            ∑ j ∈ Finset.range l.length,
              ((l.length + 1).choose (j + 1) : ℝ) * F (j + 1) (l.length - j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_add_right]
        rw [heq]; ring
      rw [h1, h2, h3]
      have hmid : (∑ j ∈ Finset.range l.length,
              (l.length.choose j : ℝ) * F (j + 1) (l.length - j)) +
          (∑ j ∈ Finset.range l.length, (l.length.choose (j + 1) : ℝ) * F (j + 1) (l.length - j)) =
          ∑ j ∈ Finset.range l.length,
            ((l.length + 1).choose (j + 1) : ℝ) * F (j + 1) (l.length - j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
      linarith

/-- Elementary Stirling-type bound `N^N ≤ exp(N) * N!`. -/
lemma pow_self_le_exp_mul_factorial (N : ℕ) :
    (N : ℝ) ^ N ≤ Real.exp N * (N.factorial : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg N) (N + 1)
  have hmem : (N : ℝ) ^ N / (N.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (N + 1), (N : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ (N : ℝ) ^ i / (i.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N))
  exact (div_le_iff₀ (by positivity)).mp (hmem.trans h)

/-- Local $L^2$ membership of a continuous function on a closed ball. -/
private lemma memLp_two_ball_of_continuousOn {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin n) → F} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hf : ContinuousOn f (closedBall x₀ r)) :
    MemLp f 2 (volume.restrict (ball x₀ r)) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact hf (isCompact_closedBall x₀ r) measurableSet_ball
    ball_subset_closedBall 2

/-- Quantitative local $H^{n+1} \hookrightarrow L^\infty$ Sobolev bound on `ball x₀ (r₀ / 2)`. -/
lemma exists_abs_le_sum_lpNorm_iteratedFDeriv {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ C_sob : ℝ, 0 ≤ C_sob ∧ ∀ {U : Set (EuclideanSpace ℝ (Fin n))}, IsOpen U →
      closedBall x₀ r₀ ⊆ U → ∀ {h : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ ∞ h U →
        ∀ x ∈ ball x₀ (r₀ / 2),
          |h x| ≤ C_sob * ∑ j ∈ Finset.range (n + 2),
            lpNorm (iteratedFDeriv ℝ j h) 2 (volume.restrict (ball x₀ r₀)) := by
  let m : ℕ := n + 1
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) < 2 * m := by
    rw [finrank_euclideanSpace_fin]; omega
  let S := Wkp.toZeroAtInfty (E := EuclideanSpace ℝ (Fin n)) hm
  let ζ : ContDiffBump x₀ := ⟨r₀ / 2, 3 * r₀ / 4, half_pos hr₀, by linarith⟩
  have hζ_sub : tsupport (ζ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ ball x₀ r₀ := by
    rw [ζ.tsupport_eq]; exact closedBall_subset_ball (by dsimp only [ζ]; linarith)
  have hζ_bnd : ∃ B_ζ : ℝ, 0 ≤ B_ζ ∧ ∀ j ∈ Finset.range (m + 1), ∀ y,
      ‖iteratedFDeriv ℝ j (ζ : EuclideanSpace ℝ (Fin n) → ℝ) y‖ ≤ B_ζ := by
    have h1 : ∀ j : Fin (m + 1), ∃ B : ℝ, ∀ y ∈ closedBall x₀ r₀,
        ‖iteratedFDeriv ℝ j (ζ : EuclideanSpace ℝ (Fin n) → ℝ) y‖ ≤ B := fun j ↦
      (isCompact_closedBall x₀ r₀).exists_bound_of_continuousOn
        (ζ.contDiff.continuous_iteratedFDeriv
          (by simp : (j : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).continuousOn
    choose B hB using h1
    refine ⟨∑ j : Fin (m + 1), max (B j) 0, Finset.sum_nonneg fun _ _ ↦ le_max_right _ _,
      fun j hj y ↦ ?_⟩
    by_cases hy : y ∈ ball x₀ r₀
    · exact (hB ⟨j, Finset.mem_range.mp hj⟩ y (ball_subset_closedBall hy)).trans
        ((le_max_left _ _).trans (Finset.single_le_sum (f := fun k : Fin (m + 1) ↦ max (B k) 0)
          (fun _ _ ↦ le_max_right _ _)
          (Finset.mem_univ (⟨j, Finset.mem_range.mp hj⟩ : Fin (m + 1)))))
    · have h0 : iteratedFDeriv ℝ j (ζ : EuclideanSpace ℝ (Fin n) → ℝ) y = 0 :=
        image_eq_zero_of_notMem_tsupport fun hy' ↦
          hy (hζ_sub (tsupport_iteratedFDeriv_subset j hy'))
      rw [h0, norm_zero]
      exact Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  obtain ⟨B_ζ, hB_ζ, hζ_le⟩ := hζ_bnd
  let C_sob : ℝ := ‖S‖ * ((m + 1 : ℝ) * ((2 : ℝ) ^ m * B_ζ))
  refine ⟨C_sob, by positivity, fun {U} hU hsub {h} hh x hx ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ζ y * h y
  have hw_cd : ContDiff ℝ ∞ w :=
    ContDiffOn.contDiff_smul_of_tsupport_subset (hh.mono (ball_subset_closedBall.trans hsub))
      isOpen_ball ζ.contDiff.contDiffOn hζ_sub
  have hw_cs : HasCompactSupport w := ζ.hasCompactSupport.mul_right
  have hw_mem : ∀ i ≤ m, MemLp (iteratedFDeriv ℝ i w) 2
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) := fun i _ ↦ by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (hw_cd.continuous_iteratedFDeriv
      (by simp : (i : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).memLp_of_hasCompactSupport
        (hw_cs.iteratedFDeriv i)
  obtain ⟨u, hu⟩ := Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume) (Omega := ⊤) (p := 2)
    m (hw_cd.of_le (by simp)).contDiffOn hw_mem
  have hu' : (Wkp.value m u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] w := by
    simpa [Opens.coe_top] using hu
  have hSu_eq : (S u : EuclideanSpace ℝ (Fin n) → ℝ) = w :=
    Continuous.ae_eq_iff_eq volume (S u).continuous hw_cd.continuous |>.mp
      ((Wkp.value_ae_eq_toZeroAtInfty hm u).symm.trans hu')
  have hwx : w x = h x := by
    simp only [w, ζ.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]
  have hSu_x : |h x| ≤ ‖S‖ * ‖u‖ := by
    rw [← hwx, ← hSu_eq, ← Real.norm_eq_abs]
    exact ((S u).toBCF.norm_coe_le_norm x).trans
      (by rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]; exact S.le_opNorm u)
  have hu_le := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn m u
    (hw_cd.of_le (by simp)).contDiffOn hu
  have hterm : ∀ i ∈ Finset.range (m + 1),
      lpNorm (iteratedFDeriv ℝ i w) 2
          (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) ≤
        (2 : ℝ) ^ m * B_ζ * ∑ j ∈ Finset.range (m + 1),
          lpNorm (iteratedFDeriv ℝ j h) 2 (volume.restrict (ball x₀ r₀)) := fun i hi ↦ by
    rw [Opens.coe_top, Measure.restrict_univ]
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpt : ∀ y, ‖iteratedFDeriv ℝ i w y‖ ≤
        (ball x₀ r₀).indicator (fun z ↦ (2 : ℝ) ^ m * B_ζ *
          ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j h z‖) y := fun y ↦ by
      by_cases hy : y ∈ ball x₀ r₀
      · rw [indicator_of_mem hy]
        have hmul := norm_iteratedFDerivWithin_mul_le ζ.contDiff.contDiffOn
          (hh.mono (ball_subset_closedBall.trans hsub)) isOpen_ball.uniqueDiffOn hy (n := i)
          (by simp)
        rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hy] at hmul
        refine hmul.trans ?_
        have hch : ∀ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
            ‖iteratedFDerivWithin ℝ j (ζ : EuclideanSpace ℝ (Fin n) → ℝ) (ball x₀ r₀) y‖ *
            ‖iteratedFDerivWithin ℝ (i - j) h (ball x₀ r₀) y‖ ≤
            (2 : ℝ) ^ m * B_ζ * ‖iteratedFDeriv ℝ (i - j) h y‖ := fun j hj ↦ by
          rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hy,
            iteratedFDerivWithin_of_isOpen (i - j) isOpen_ball hy]
          have hj_le : j ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hi_le
          have h1 : (i.choose j : ℝ) ≤ (2 : ℝ) ^ m := by
            exact_mod_cast
              (Nat.choose_le_two_pow i j).trans (Nat.pow_le_pow_right (by norm_num) hi_le)
          have h2 := hζ_le j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)) y
          gcongr
        refine (Finset.sum_le_sum hch).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have href : ∑ j ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ (i - j) h y‖ =
            ∑ j ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ j h y‖ := by
          simpa using Finset.sum_range_reflect (fun k ↦ ‖iteratedFDeriv ℝ k h y‖) (i + 1)
        rw [href]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ hi_le)) fun _ _ _ ↦ norm_nonneg _
      · rw [indicator_of_notMem hy]
        have h0 : iteratedFDeriv ℝ i w y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hy' ↦
            hy (hζ_sub ((tsupport_mul_subset_left (f := ζ) (g := h))
              (tsupport_iteratedFDeriv_subset i hy')))
        rw [h0, norm_zero]
    have hMem_sum : MemLp (fun z ↦ ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j h z‖) 2
        (volume.restrict (ball x₀ r₀)) :=
      memLp_two_ball_of_continuousOn (continuousOn_finsetSum _ fun j _ ↦
        ((ContinuousOn.continuousOn_iteratedFDeriv hh hU (by simp)).mono hsub).norm)
    have hMem_ind : MemLp ((ball x₀ r₀).indicator fun z ↦
        (2 : ℝ) ^ m * B_ζ * ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j h z‖) 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr
        (hMem_sum.const_mul _)
    refine (lpNorm_mono_real hMem_ind hpt).trans ?_
    rw [← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict
      measurableSet_ball.nullMeasurableSet, toReal_eLpNorm]
    have hsmul : lpNorm (fun z ↦ (2 : ℝ) ^ m * B_ζ *
        ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j h z‖) 2 (volume.restrict (ball x₀ r₀)) =
        (2 : ℝ) ^ m * B_ζ * lpNorm (fun z ↦ ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j h z‖)
          2 (volume.restrict (ball x₀ r₀)) := by
      have h1 := lpNorm_const_smul ((2 : ℝ) ^ m * B_ζ)
        (fun z ↦ ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j h z‖)
        (volume.restrict (ball x₀ r₀)) (p := 2)
      simpa [Pi.smul_def, smul_eq_mul,
        Real.nnNorm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ m * B_ζ)] using h1
    rw [hsmul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hls := lpNorm_sum_le (s := Finset.range (m + 1))
      (f := fun j z ↦ ‖iteratedFDeriv ℝ j h z‖) (p := 2) (μ := volume.restrict (ball x₀ r₀))
      (fun j _ ↦ (memLp_two_ball_of_continuousOn
        ((ContinuousOn.continuousOn_iteratedFDeriv hh hU (by simp)).mono hsub)).norm) (by norm_num)
    have hls' : lpNorm (fun z ↦ ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j h z‖) 2
          (volume.restrict (ball x₀ r₀)) ≤
        ∑ j ∈ Finset.range (m + 1),
          lpNorm (fun z ↦ ‖iteratedFDeriv ℝ j h z‖) 2 (volume.restrict (ball x₀ r₀)) := by
      have heq : (fun z ↦ ∑ j ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ j h z‖) =
          ∑ j ∈ Finset.range (m + 1), fun z ↦ ‖iteratedFDeriv ℝ j h z‖ := by ext z; simp
      rwa [heq]
    refine hls'.trans (Finset.sum_le_sum fun j _ ↦ le_of_eq ?_)
    exact lpNorm_norm (memLp_two_ball_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hh hU (by simp)).mono hsub)).aestronglyMeasurable 2
  calc |h x| ≤ ‖S‖ * ∑ i ∈ Finset.range (m + 1),
          lpNorm (iteratedFDeriv ℝ i w) 2
            (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) :=
        hSu_x.trans (mul_le_mul_of_nonneg_left hu_le (norm_nonneg S))
    _ ≤ ‖S‖ * ∑ _i ∈ Finset.range (m + 1), ((2 : ℝ) ^ m * B_ζ *
          ∑ j ∈ Finset.range (m + 1),
            lpNorm (iteratedFDeriv ℝ j h) 2 (volume.restrict (ball x₀ r₀))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (norm_nonneg S)
    _ = C_sob * ∑ j ∈ Finset.range (n + 2),
          lpNorm (iteratedFDeriv ℝ j h) 2 (volume.restrict (ball x₀ r₀)) := by
        simp [Finset.sum_const, nsmul_eq_mul, C_sob, m]; ring

end ListDerivatives

/-! ### Section 2: Cylinder Domains `boxSet`, Fubini Identity, and Weighted Leibniz Bounds -/

section BoxSetHelpers

/-- Nested product cylinder `B_z(0, R) × B_y(y₀, r_y)` inside `EuclideanSpace ℝ (Fin (4 + d))`. -/
def boxSet {d : ℕ} (y₀ : EuclideanSpace ℝ (Fin d)) (R r_y : ℝ) :
    Set (EuclideanSpace ℝ (Fin (4 + d))) :=
  {p | ‖proj4 p‖ < R ∧ dist (projY4 p) y₀ < r_y}

/-- Openness of `boxSet y₀ R r_y`. -/
lemma isOpen_boxSet {d : ℕ} (y₀ : EuclideanSpace ℝ (Fin d)) (R r_y : ℝ) :
    IsOpen (boxSet y₀ R r_y) :=
  (isOpen_lt (proj4CLM d).continuous.norm continuous_const).inter
    (isOpen_lt ((projY4CLM d).continuous.dist continuous_const) continuous_const)

/-- Monotonicity of `boxSet` in the `z`-radius. -/
lemma boxSet_mono_left {d : ℕ} (y₀ : EuclideanSpace ℝ (Fin d)) {R₁ R₂ r_y : ℝ}
    (hR : R₁ ≤ R₂) : boxSet y₀ R₁ r_y ⊆ boxSet y₀ R₂ r_y := fun _ ⟨h1, h2⟩ ↦
  ⟨h1.trans_le hR, h2⟩

/-- Containment of a Euclidean ball in a `boxSet` cylinder. -/
lemma ball_subset_boxSet {d : ℕ} (y₀ : EuclideanSpace ℝ (Fin d)) {R r_y r : ℝ}
    (hR : r ≤ R) (hry : r ≤ r_y) : ball (pair4d 0 y₀) r ⊆ boxSet y₀ R r_y := fun p hp ↦ by
  rw [mem_ball, dist_eq_norm] at hp
  have hp4 : ‖proj4 p‖ < R := by
    have h1 : proj4 (p - pair4d 0 y₀) = proj4 p := by
      rw [← proj4CLM_apply, map_sub, proj4CLM_apply, proj4CLM_apply, proj4_pair4d, sub_zero]
    have h2 : ‖proj4 p‖ ≤ ‖p - pair4d 0 y₀‖ := h1 ▸ norm_proj4_le _
    exact (h2.trans_lt hp).trans_le hR
  have hpy : dist (projY4 p) y₀ < r_y := by
    have h1 : projY4 (p - pair4d 0 y₀) = projY4 p - y₀ := by
      rw [← projY4CLM_apply, map_sub, projY4CLM_apply, projY4CLM_apply, projY4_pair4d]
    have h2 : dist (projY4 p) y₀ ≤ ‖p - pair4d 0 y₀‖ := by
      rw [dist_eq_norm, ← h1]; exact norm_projY4_le _
    exact (h2.trans_lt hp).trans_le hry
  exact ⟨hp4, hpy⟩

/-- Fubini product integral identity on `boxSet y₀ R r_y`. -/
lemma setIntegral_boxSet_eq_prod {d : ℕ} (y₀ : EuclideanSpace ℝ (Fin d)) (R r_y : ℝ)
    {h : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hh : IntegrableOn h (boxSet y₀ R r_y) volume) :
    ∫ p in boxSet y₀ R r_y, h p =
      ∫ y in ball y₀ r_y, ∫ z in ball (0 : EuclideanSpace ℝ (Fin 4)) R, h (pair4d z y) := by
  let e : EuclideanSpace ℝ (Fin (4 + d)) ≃ᵐ
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d) :=
    (split4dEquiv d).toHomeomorph.toMeasurableEquiv.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin d))).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin d))).comp (split4dEquiv d).measurePreserving
  have hpre : boxSet y₀ R r_y =
      e ⁻¹' (ball (0 : EuclideanSpace ℝ (Fin 4)) R ×ˢ ball y₀ r_y) := by
    ext p; rw [mem_preimage, mem_prod, mem_ball, mem_ball, dist_zero_right]; rfl
  have hpre_symm : e.symm ⁻¹' boxSet y₀ R r_y =
      ball (0 : EuclideanSpace ℝ (Fin 4)) R ×ˢ ball y₀ r_y := by
    rw [hpre, Set.preimage_preimage]
    ext q; simp
  have hsymm : ∀ q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d),
      e.symm q = pair4d q.1 q.2 := fun ⟨_, _⟩ ↦ rfl
  have hh_prod : IntegrableOn (fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d) ↦
      h (e.symm q)) (ball (0 : EuclideanSpace ℝ (Fin 4)) R ×ˢ ball y₀ r_y)
      (volume.prod volume) := by
    rw [← hpre_symm]
    exact (hmp.symm.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hh
  have h1 : ∫ p in boxSet y₀ R r_y, h p =
      ∫ q in ball (0 : EuclideanSpace ℝ (Fin 4)) R ×ˢ ball y₀ r_y, h (e.symm q) := by
    rw [hpre, ← hmp.setIntegral_preimage_emb e.measurableEmbedding (fun q ↦ h (e.symm q))
      (ball (0 : EuclideanSpace ℝ (Fin 4)) R ×ˢ ball y₀ r_y)]
    simp_rw [e.symm_apply_apply]
  have h2 : ∫ q in ball (0 : EuclideanSpace ℝ (Fin 4)) R ×ˢ ball y₀ r_y, h (e.symm q) =
      ∫ y in ball y₀ r_y, ∫ z in ball (0 : EuclideanSpace ℝ (Fin 4)) R, h (e.symm (z, y)) := by
    have hh_prod' : Integrable (fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin d) ↦
        h (e.symm q)) ((volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 4)) R)).prod
          (volume.restrict (ball y₀ r_y))) := by
      rwa [Measure.prod_restrict]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hh_prod']
  rw [h1, h2]
  simp_rw [hsymm]

/-- Local $L^2$ membership on a bounded `boxSet` cylinder. -/
lemma memLp_two_boxSet {d : ℕ} (y₀ : EuclideanSpace ℝ (Fin d)) {R r_y : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (4 + d)))} (hsub : closure (boxSet y₀ R r_y) ⊆ U)
    {p₀ : EuclideanSpace ℝ (Fin (4 + d))} {rad : ℝ} (hsub_ball : boxSet y₀ R r_y ⊆ ball p₀ rad)
    {f : EuclideanSpace ℝ (Fin (4 + d)) → ℝ} (hf : ContinuousOn f U) :
    MemLp f 2 (volume.restrict (boxSet y₀ R r_y)) := by
  have hcpct : IsCompact (closure (boxSet y₀ R r_y)) :=
    (isCompact_closedBall p₀ rad).of_isClosed_subset isClosed_closure
      (closure_minimal (hsub_ball.trans ball_subset_closedBall) isClosed_closedBall)
  exact ContinuousOn.memLp_restrict_of_subset_isCompact (hf.mono hsub) hcpct
    (isOpen_boxSet y₀ R r_y).measurableSet subset_closure 2

/-- Explicit integral formula for the $L^2$ norm on `boxSet`. -/
lemma lpNorm_two_boxSet_eq_sqrt {d : ℕ} (y₀ : EuclideanSpace ℝ (Fin d)) {R r_y : ℝ}
    {f : EuclideanSpace ℝ (Fin (4 + d)) → ℝ} (hf : MemLp f 2 (volume.restrict (boxSet y₀ R r_y))) :
    lpNorm f 2 (volume.restrict (boxSet y₀ R r_y)) =
      Real.sqrt (∫ p in boxSet y₀ R r_y, (f p) ^ 2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero (by simp) hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div]

/-- Monotonicity of `lpNorm` on `boxSet` in the `z`-radius. -/
lemma lpNorm_two_boxSet_mono_left {d : ℕ} (y₀ : EuclideanSpace ℝ (Fin d)) {R₁ R₂ r_y : ℝ}
    (hR : R₁ ≤ R₂) {f : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hf : MemLp f 2 (volume.restrict (boxSet y₀ R₂ r_y))) :
    lpNorm f 2 (volume.restrict (boxSet y₀ R₁ r_y)) ≤
      lpNorm f 2 (volume.restrict (boxSet y₀ R₂ r_y)) := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure f (Measure.restrict_mono_set volume (boxSet_mono_left y₀ hR)))

/-- Triangle inequality for list sums in `L^2(boxSet)`. -/
lemma lpNorm_list_sum_boxSet_le {d : ℕ} (y₀ : EuclideanSpace ℝ (Fin d)) (R r_y : ℝ) :
    ∀ L : List (EuclideanSpace ℝ (Fin (4 + d)) → ℝ),
      (∀ f ∈ L, MemLp f 2 (volume.restrict (boxSet y₀ R r_y))) →
      lpNorm (fun p ↦ (L.map (· p)).sum) 2 (volume.restrict (boxSet y₀ R r_y)) ≤
        (L.map fun f ↦ lpNorm f 2 (volume.restrict (boxSet y₀ R r_y))).sum
  | [], _ => by
      simp only [List.map_nil, List.sum_nil]
      rw [show (fun _ : EuclideanSpace ℝ (Fin (4 + d)) ↦ (0 : ℝ)) = 0 from rfl, lpNorm_zero]
  | f :: L, hL => by
      simp only [List.map_cons, List.sum_cons]
      have hf := hL f List.mem_cons_self
      exact (lpNorm_add_le (f := f) (g := fun x ↦ (L.map (· x)).sum) hf (by norm_num)).trans
        (add_le_add_right
          (lpNorm_list_sum_boxSet_le y₀ R r_y L fun g hg ↦ hL g (List.mem_cons_of_mem _ hg)) _)

/-- Iterated `z`-coordinate directional derivative on `EuclideanSpace ℝ (Fin (4 + d))`. -/
def zListDeriv {d : ℕ} (f : EuclideanSpace ℝ (Fin (4 + d)) → ℝ) (α : List (Fin 4)) :
    EuclideanSpace ℝ (Fin (4 + d)) → ℝ :=
  listDeriv f (α.map (Fin.castAdd d))

lemma zListDeriv_def {d : ℕ} (f : EuclideanSpace ℝ (Fin (4 + d)) → ℝ) (α : List (Fin 4)) :
    zListDeriv f α = listDeriv f (α.map (Fin.castAdd d)) := rfl

@[simp] lemma zListDeriv_nil {d : ℕ} (f : EuclideanSpace ℝ (Fin (4 + d)) → ℝ) :
    zListDeriv f [] = f := rfl

@[simp] lemma zListDeriv_cons {d : ℕ} (f : EuclideanSpace ℝ (Fin (4 + d)) → ℝ) (a : Fin 4)
    (α : List (Fin 4)) (p : EuclideanSpace ℝ (Fin (4 + d))) :
    zListDeriv f (a :: α) p = fderiv ℝ (zListDeriv f α) p (zBasis4 a) := rfl

/-- Smoothness of `zListDeriv f α` on an open set. -/
lemma zListDeriv_contDiffOn {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (4 + d)))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin (4 + d)) → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (α : List (Fin 4)) : ContDiffOn ℝ ∞ (zListDeriv f α) U :=
  listDeriv_contDiffOn hU hf _

private lemma fderiv_comp_pair4d_basis {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (4 + d)))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin (4 + d)) → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {y : EuclideanSpace ℝ (Fin d)} {z : EuclideanSpace ℝ (Fin 4)} (hz : pair4d z y ∈ U)
    (a : Fin 4) :
    fderiv ℝ (fun w ↦ f (pair4d w y)) z (EuclideanSpace.basisFun (Fin 4) ℝ a) =
      fderiv ℝ f (pair4d z y) (zBasis4 a) := by
  have ha_eq : pair4d (EuclideanSpace.basisFun (Fin 4) ℝ a) (0 : EuclideanSpace ℝ (Fin d)) =
      zBasis4 a := by
    rw [← pair4d_proj4_projY4 (zBasis4 (d := d) a), proj4_zBasis4, projY4_zBasis4]
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) ↦ pair4d w y)
      ((pair4dCLM d).comp (ContinuousLinearMap.prod
        (ContinuousLinearMap.id ℝ _) (0 : _ →L[ℝ] _))) z :=
    ((pair4dCLM d).hasFDerivAt).comp z ((hasFDerivAt_id z).prodMk (hasFDerivAt_const _ z))
  have hdf := ((hf.differentiableOn (by simp) _ hz).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  change fderiv ℝ (f ∘ fun w ↦ pair4d w y) z _ = _
  rw [(hdf.comp z hlin).fderiv]
  change fderiv ℝ f (pair4d z y) (pair4d (EuclideanSpace.basisFun (Fin 4) ℝ a) 0) = _
  rw [ha_eq]

/-- Equivalence of `zListDeriv f α (pair4d z y)` with 4D `listDeriv` on the `z`-slice. -/
lemma zListDeriv_pair4d {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (4 + d)))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin (4 + d)) → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {y : EuclideanSpace ℝ (Fin d)} :
    ∀ (α : List (Fin 4)) {z : EuclideanSpace ℝ (Fin 4)}, pair4d z y ∈ U →
      zListDeriv f α (pair4d z y) = listDeriv (fun w ↦ f (pair4d w y)) α z
  | [], _, _ => rfl
  | a :: α, z, hz => by
      let Vz : Set (EuclideanSpace ℝ (Fin 4)) := {w | pair4d w y ∈ U}
      have hVz : IsOpen Vz :=
        hU.preimage ((pair4dCLM d).continuous.comp (continuous_id.prodMk continuous_const))
      have hev : (fun w ↦ zListDeriv f α (pair4d w y)) =ᶠ[𝓝 z]
          listDeriv (fun w ↦ f (pair4d w y)) α :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Vz, hVz.mem_nhds hz, fun w hw ↦
          zListDeriv_pair4d hU hf α hw⟩
      rw [zListDeriv_cons, ← fderiv_comp_pair4d_basis hU (zListDeriv_contDiffOn hU hf α) hz a,
        hev.fderiv_eq]
      rfl

/-- Smoothness of the slice `z`-Laplacian on an open set. -/
lemma laplacian_pair4d_contDiffOn {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (4 + d)))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin (4 + d)) → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun q ↦ Δ (fun w ↦ f (pair4d w (projY4 q))) (proj4 q)) U := by
  have hΔ_eq : EqOn (fun q ↦ Δ (fun w ↦ f (pair4d w (projY4 q))) (proj4 q))
      (fun q ↦ ∑ a : Fin 4, zListDeriv f [a, a] q) U := fun q hq ↦ by
    have hfq : ContDiffOn ℝ ∞ (fun w ↦ f (pair4d w (projY4 q)))
        {w | pair4d w (projY4 q) ∈ U} :=
      hf.comp ((pair4dCLM d).contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
        fun _ hw ↦ hw
    have hq_mem : proj4 q ∈ {w | pair4d w (projY4 q) ∈ U} := by simpa using hq
    have hopen_q : IsOpen {w : EuclideanSpace ℝ (Fin 4) | pair4d w (projY4 q) ∈ U} :=
      hU.preimage ((pair4dCLM d).continuous.comp (continuous_id.prodMk continuous_const))
    have hdiff := ((hfq.fderiv_of_isOpen hopen_q (m := 1) (by simp)).differentiableOn one_ne_zero _
      hq_mem).differentiableAt (hopen_q.mem_nhds hq_mem)
    dsimp only
    rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 4) ℝ) hdiff]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hev_a : (fun w ↦ fderiv ℝ (fun v ↦ f (pair4d v (projY4 q))) w
          (EuclideanSpace.basisFun (Fin 4) ℝ a)) =ᶠ[𝓝 (proj4 q)]
        fun w ↦ zListDeriv f [a] (pair4d w (projY4 q)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen_q.mem_nhds hq_mem, fun w hw ↦
        fderiv_comp_pair4d_basis hU hf hw a⟩
    rw [hev_a.fderiv_eq]
    have hfb := fderiv_comp_pair4d_basis hU (zListDeriv_contDiffOn hU hf [a])
      (by simpa using hq : pair4d (proj4 q) (projY4 q) ∈ U) a
    change _ = fderiv ℝ (zListDeriv f [a]) q (zBasis4 a)
    simpa only [pair4d_proj4_projY4] using hfb
  exact (ContDiffOn.sum fun a _ ↦ zListDeriv_contDiffOn hU hf [a, a]).congr hΔ_eq

/-- Expresses `zListDeriv f (a :: b :: α)` on a slice as the 4D Hessian entry of
`zListDeriv f α`. -/
lemma zListDeriv_cons_cons_pair4d {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (4 + d)))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin (4 + d)) → ℝ} (hf : ContDiffOn ℝ ∞ f U) (a b : Fin 4)
    (α : List (Fin 4)) {y : EuclideanSpace ℝ (Fin d)} {z : EuclideanSpace ℝ (Fin 4)}
    (hz : pair4d z y ∈ U) :
    zListDeriv f (a :: b :: α) (pair4d z y) =
      fderiv ℝ (fun w ↦ fderiv ℝ (fun z' ↦ zListDeriv f α (pair4d z' y)) w
        (EuclideanSpace.basisFun (Fin 4) ℝ b)) z (EuclideanSpace.basisFun (Fin 4) ℝ a) := by
  have h1 : zListDeriv f (a :: b :: α) (pair4d z y) =
      zListDeriv (zListDeriv f α) [a, b] (pair4d z y) := rfl
  rw [h1, zListDeriv_pair4d hU (zListDeriv_contDiffOn hU hf α) [a, b] hz]
  rfl

/-- Commutativity of the `z`-Laplacian with `zListDeriv`. -/
lemma laplacian_zListDeriv_pair4d {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin (4 + d)))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin (4 + d)) → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    {y : EuclideanSpace ℝ (Fin d)} :
    ∀ (α : List (Fin 4)) {z : EuclideanSpace ℝ (Fin 4)}, pair4d z y ∈ U →
      Δ (fun w ↦ zListDeriv f α (pair4d w y)) z =
        zListDeriv (fun q ↦ Δ (fun w ↦ f (pair4d w (projY4 q))) (proj4 q)) α (pair4d z y) := by
  let Vz : Set (EuclideanSpace ℝ (Fin 4)) := {w | pair4d w y ∈ U}
  have hVz : IsOpen Vz :=
    hU.preimage ((pair4dCLM d).continuous.comp (continuous_id.prodMk continuous_const))
  have hf_Δ_cd : ContDiffOn ℝ ∞ (fun q ↦ Δ (fun w ↦ f (pair4d w (projY4 q))) (proj4 q)) U :=
    laplacian_pair4d_contDiffOn hU hf
  intro α
  induction α with
  | nil => intro z _; simp [zListDeriv_nil]
  | cons a α ih =>
      intro z hz
      have hfz_cd : ContDiffOn ℝ ∞ (fun w ↦ f (pair4d w y)) Vz :=
        hf.comp ((pair4dCLM d).contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
          fun _ hw ↦ hw
      have hslice_eq : EqOn (fun w ↦ zListDeriv f (a :: α) (pair4d w y))
          (listDeriv (fun w ↦ f (pair4d w y)) (a :: α)) Vz := fun w hw ↦
        zListDeriv_pair4d hU hf (a :: α) hw
      have hev1 : (fun w ↦ zListDeriv f (a :: α) (pair4d w y)) =ᶠ[𝓝 z]
          listDeriv (fun w ↦ f (pair4d w y)) (a :: α) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Vz, hVz.mem_nhds hz, hslice_eq⟩
      have hev2 : Δ (listDeriv (fun w ↦ f (pair4d w y)) α) =ᶠ[𝓝 z]
          fun w ↦ zListDeriv (fun q ↦ Δ (fun v ↦ f (pair4d v (projY4 q))) (proj4 q)) α
            (pair4d w y) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Vz, hVz.mem_nhds hz, fun w hw ↦ by
          have hev_α : (fun v ↦ zListDeriv f α (pair4d v y)) =ᶠ[𝓝 w]
              listDeriv (fun v ↦ f (pair4d v y)) α :=
            Filter.eventuallyEq_iff_exists_mem.mpr ⟨Vz, hVz.mem_nhds hw, fun v hv ↦
              zListDeriv_pair4d hU hf α hv⟩
          rw [← (laplacian_congr_nhds hev_α).eq_of_nhds, ih hw]⟩
      have hev_Δ : listDeriv (Δ fun w ↦ f (pair4d w y)) α =ᶠ[𝓝 z]
          Δ (listDeriv (fun w ↦ f (pair4d w y)) α) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Vz, hVz.mem_nhds hz, fun w hw ↦
          (laplacian_listDeriv hVz hfz_cd α hw).symm⟩
      rw [(laplacian_congr_nhds hev1).eq_of_nhds, laplacian_listDeriv hVz hfz_cd (a :: α) hz]
      dsimp only [listDeriv]
      rw [hev_Δ.fderiv_eq, hev2.fderiv_eq,
        fderiv_comp_pair4d_basis hU (zListDeriv_contDiffOn hU hf_Δ_cd α) hz a]
      rfl

/-- Tangential derivatives of `W` evaluated at `ksLift p` agree with `y`-list derivatives of
`W ∘ ksLift`. -/
lemma tangDeriv_ksLift_eq_listDeriv {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (3 + d)))} (hU : IsOpen U)
    {W : EuclideanSpace ℝ (Fin (3 + d)) → ℝ} (hW : ContDiffOn ℝ ∞ W U) :
    ∀ (s : List (Fin d)) {p : EuclideanSpace ℝ (Fin (4 + d))}, ksLift p ∈ U →
      tangDeriv W s (ksLift p) = listDeriv (fun q ↦ W (ksLift q)) (s.map (Fin.natAdd 4)) p
  | [], _, _ => rfl
  | m :: s, p, hp => by
      have hUp_open : IsOpen (ksLift ⁻¹' U) := hU.preimage (contDiff_ksLift d).continuous
      have hev : (fun q ↦ tangDeriv W s (ksLift q)) =ᶠ[𝓝 p]
          listDeriv (fun q ↦ W (ksLift q)) (s.map (Fin.natAdd 4)) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨ksLift ⁻¹' U, hUp_open.mem_nhds hp, fun q hq ↦
          tangDeriv_ksLift_eq_listDeriv hU hW s hq⟩
      have hlin : ∀ t : ℝ, ksLift (p + t • tangBasis4 m) = ksLift p + t • tangBasis m := fun t ↦ by
        rw [← pair3d_proj (ksLift (p + t • tangBasis4 m)),
          ← pair3d_proj (ksLift p + t • tangBasis m)]
        congr 1
        · rw [proj3_ksLift, ← proj4CLM_apply, map_add, map_smul, proj4CLM_apply,
            proj4CLM_apply, proj4_tangBasis4, smul_zero, add_zero, ← proj3_ksLift]
          conv_rhs =>
            rw [← proj3CLM_apply, map_add, map_smul, proj3CLM_apply, proj3CLM_apply,
              proj3_tangBasis, smul_zero, add_zero]
        · have hY_tb : projY (tangBasis (d := d) m) = EuclideanSpace.basisFun (Fin d) ℝ m := by
            ext k; simp [projY_apply, tangBasis_apply]
          rw [projY_ksLift, ← projY4CLM_apply, map_add, map_smul, projY4CLM_apply,
            projY4CLM_apply, projY4_tangBasis4, ← projY_ksLift]
          conv_rhs =>
            rw [← projYCLM_apply, map_add, map_smul, projYCLM_apply, projYCLM_apply, hY_tb]
      have h1 : HasDerivAt (fun t : ℝ ↦ tangDeriv W s (ksLift (p + t • tangBasis4 m)))
          (fderiv ℝ (tangDeriv W s) (ksLift p) (tangBasis m)) 0 := by
        have hfn : (fun t : ℝ ↦ tangDeriv W s (ksLift (p + t • tangBasis4 m))) =
            fun t ↦ tangDeriv W s (ksLift p + t • tangBasis m) :=
          funext fun t ↦ congrArg (tangDeriv W s) (hlin t)
        rw [hfn]
        have hd := ((tangDeriv_contDiffOn hU hW s).differentiableOn (by simp) _
          hp).differentiableAt (hU.mem_nhds hp)
        exact hd.hasFDerivAt.hasLineDerivAt (tangBasis m)
      have h2 : HasDerivAt (fun t : ℝ ↦ tangDeriv W s (ksLift (p + t • tangBasis4 m)))
          (fderiv ℝ (fun q ↦ tangDeriv W s (ksLift q)) p (tangBasis4 m)) 0 := by
        have hcomp := (tangDeriv_contDiffOn hU hW s).comp (contDiff_ksLift d).contDiffOn
          fun _ (hq : _ ∈ ksLift ⁻¹' U) ↦ hq
        have hd := (hcomp.differentiableOn (by simp) p hp).differentiableAt (hUp_open.mem_nhds hp)
        exact hd.hasFDerivAt.hasLineDerivAt (tangBasis4 m)
      have hfeq := h1.unique h2
      change fderiv ℝ (tangDeriv W s) (ksLift p) (tangBasis m) =
        fderiv ℝ (listDeriv (fun q ↦ W (ksLift q)) (s.map (Fin.natAdd 4))) p (tangBasis4 m)
      rw [hfeq, hev.fderiv_eq]

/-- Expresses `g β` as a `y`-coordinate `listDeriv` of `g []`. -/
lemma g_eq_listDeriv_y {d : ℕ} {p₀ : EuclideanSpace ℝ (Fin (4 + d))} {δ : ℝ}
    {g : List (Fin d) → EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hg_cd : ∀ l, ContDiffOn ℝ ∞ (g l) (ball p₀ (δ / 2)))
    (hg_ld : ∀ l m, ∀ p ∈ ball p₀ (δ / 2), lineDeriv ℝ (g l) p (tangBasis4 m) = g (m :: l) p) :
    ∀ (β : List (Fin d)) {p : EuclideanSpace ℝ (Fin (4 + d))}, p ∈ ball p₀ (δ / 2) →
      g β p = listDeriv (g []) (β.map (Fin.natAdd 4)) p
  | [], _, _ => rfl
  | m :: β, p, hp => by
      have hev : g β =ᶠ[𝓝 p] listDeriv (g []) (β.map (Fin.natAdd 4)) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨ball p₀ (δ / 2), isOpen_ball.mem_nhds hp, fun q hq ↦ g_eq_listDeriv_y hg_cd hg_ld β hq⟩
      have hd :=
        ((hg_cd β).differentiableOn (by simp) p hp).differentiableAt (isOpen_ball.mem_nhds hp)
      rw [← hg_ld β m p hp, hd.lineDeriv_eq_fderiv, hev.fderiv_eq]
      rfl

/-- Weighted $L^2$ Leibniz estimate for `zListDeriv (F * G) α` on `boxSet`. -/
lemma lpNorm_zListDeriv_mul_boxSet {d : ℕ}
    {p₀ : EuclideanSpace ℝ (Fin (4 + d))} {y₀ : EuclideanSpace ℝ (Fin d)}
    {δ r_z r_y ρ : ℝ} (hρ : 0 < ρ)
    {U : Set (EuclideanSpace ℝ (Fin (4 + d)))} (hU : IsOpen U)
    (hbox_sub : ∀ {R : ℝ}, R ≤ 2 * r_z → closure (boxSet y₀ R r_y) ⊆ U)
    (hbox_ball : ∀ {R : ℝ}, R ≤ 2 * r_z → boxSet y₀ R r_y ⊆ ball p₀ (δ / 2))
    {F G : EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U)
    {C_F B_F A_G K_z : ℝ} {s₀ k N : ℕ}
    (hCF : 0 ≤ C_F) (hBF : 0 ≤ B_F) (hAG : 0 ≤ A_G) (hKz : 4 * B_F ≤ K_z)
    (hN : 1 ≤ N) (hkN : k ≤ N)
    (hFb : ∀ γ : List (Fin 4), ∀ q ∈ boxSet y₀ (2 * r_z - (k : ℝ) * ρ) r_y,
      |zListDeriv F γ q| ≤ C_F * B_F ^ (γ.length + s₀) * ((γ.length + s₀).factorial : ℝ))
    (hGb : ∀ γ : List (Fin 4), γ.length ≤ k →
      lpNorm (zListDeriv G γ) 2 (volume.restrict (boxSet y₀ (2 * r_z - (γ.length : ℝ) * ρ) r_y)) ≤
        A_G * (K_z * (N : ℝ)) ^ γ.length)
    {α : List (Fin 4)} (hα : α.length = k) :
    lpNorm (zListDeriv (fun q ↦ F q * G q) α) 2
        (volume.restrict (boxSet y₀ (2 * r_z - (k : ℝ) * ρ) r_y)) ≤
      2 * C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) * A_G * (K_z * (N : ℝ)) ^ k := by
  let R_k : ℝ := 2 * r_z - (k : ℝ) * ρ
  have hRk_le : R_k ≤ 2 * r_z := by dsimp [R_k]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hmem_fn : ∀ f : EuclideanSpace ℝ (Fin (4 + d)) → ℝ, ContDiffOn ℝ ∞ f U →
      MemLp f 2 (volume.restrict (boxSet y₀ R_k r_y)) := fun f hf ↦
    memLp_two_boxSet y₀ (hbox_sub hRk_le) (hbox_ball hRk_le) hf.continuousOn
  have hcongr : lpNorm (zListDeriv (fun q ↦ F q * G q) α) 2 (volume.restrict (boxSet y₀ R_k r_y)) =
      lpNorm (fun q ↦ ((subseqSplits (α.map (Fin.castAdd d))).map fun p ↦
        listDeriv F p.1 q * listDeriv G p.2 q).sum) 2 (volume.restrict (boxSet y₀ R_k r_y)) := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    filter_upwards [ae_restrict_mem (isOpen_boxSet y₀ R_k r_y).measurableSet] with q hq
    exact listDeriv_mul hU hF hG (α.map (Fin.castAdd d)) (hbox_sub hRk_le (subset_closure hq))
  rw [hcongr]
  have hsum_le := lpNorm_list_sum_boxSet_le y₀ R_k r_y
    ((subseqSplits (α.map (Fin.castAdd d))).map fun p q ↦ listDeriv F p.1 q * listDeriv G p.2 q)
    (fun f hf ↦ by
      simp only [List.mem_map] at hf
      rcases hf with ⟨p, _, rfl⟩
      exact hmem_fn _ ((listDeriv_contDiffOn hU hF p.1).mul (listDeriv_contDiffOn hU hG p.2)))
  have hsplits_map : subseqSplits (α.map (Fin.castAdd d)) =
      (subseqSplits α).map fun p ↦ (p.1.map (Fin.castAdd d), p.2.map (Fin.castAdd d)) := by
    clear * -
    induction α with
    | nil => simp [subseqSplits]
    | cons a α ih =>
        simp only [List.map_cons, subseqSplits, ih, List.map_append, List.map_map,
          Function.comp_def]
  simp_rw [hsplits_map, List.map_map, Function.comp_def] at hsum_le ⊢
  refine hsum_le.trans ?_
  have hterm : ∀ p ∈ subseqSplits α,
      lpNorm (fun q ↦ zListDeriv F p.1 q * zListDeriv G p.2 q) 2
          (volume.restrict (boxSet y₀ R_k r_y)) ≤
        C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) * (2 * B_F) ^ p.1.length *
          (p.1.length.factorial : ℝ) * A_G * (K_z * (N : ℝ)) ^ p.2.length := fun p hp ↦ by
    have hlen := subseqSplits_length_add α p hp
    have hp2k : p.2.length ≤ k := by omega
    have hRp2 : R_k ≤ 2 * r_z - (p.2.length : ℝ) * ρ := by
      dsimp [R_k]
      have : (p.2.length : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp2k
      nlinarith
    have hR2_le : 2 * r_z - (p.2.length : ℝ) * ρ ≤ 2 * r_z := by
      nlinarith [Nat.cast_nonneg (α := ℝ) p.2.length]
    have hae : ∀ᵐ q ∂volume.restrict (boxSet y₀ R_k r_y),
        ‖zListDeriv F p.1 q * zListDeriv G p.2 q‖ ≤
          (C_F * B_F ^ (p.1.length + s₀) * ((p.1.length + s₀).factorial : ℝ)) *
            ‖zListDeriv G p.2 q‖ := by
      filter_upwards [ae_restrict_mem (isOpen_boxSet y₀ R_k r_y).measurableSet] with q hq
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hFb p.1 q hq) (abs_nonneg _)
    have hC_nn : 0 ≤ C_F * B_F ^ (p.1.length + s₀) * ((p.1.length + s₀).factorial : ℝ) := by
      positivity
    have hmul_lp : lpNorm (fun q ↦ zListDeriv F p.1 q * zListDeriv G p.2 q) 2
          (volume.restrict (boxSet y₀ R_k r_y)) ≤
        (C_F * B_F ^ (p.1.length + s₀) * ((p.1.length + s₀).factorial : ℝ)) *
          lpNorm (zListDeriv G p.2) 2 (volume.restrict (boxSet y₀ R_k r_y)) := by
      let C : ℝ := C_F * B_F ^ (p.1.length + s₀) * ((p.1.length + s₀).factorial : ℝ)
      have hC_eq : C * lpNorm (zListDeriv G p.2) 2 (volume.restrict (boxSet y₀ R_k r_y)) =
          lpNorm (fun q ↦ C * ‖zListDeriv G p.2 q‖) 2
            (volume.restrict (boxSet y₀ R_k r_y)) := by
        have h1 := lpNorm_const_smul C (fun q ↦ ‖zListDeriv G p.2 q‖)
          (volume.restrict (boxSet y₀ R_k r_y)) (p := 2)
        rw [Pi.smul_def, Real.nnNorm_of_nonneg hC_nn, NNReal.coe_mk,
          lpNorm_norm (hmem_fn _ (zListDeriv_contDiffOn hU hG p.2)).aestronglyMeasurable 2] at h1
        simpa only [smul_eq_mul] using h1.symm
      rw [hC_eq, ← toReal_eLpNorm, ← toReal_eLpNorm]
      refine ENNReal.toReal_mono
        ((hmem_fn _ (zListDeriv_contDiffOn hU hG p.2)).norm.const_mul C).eLpNorm_ne_top
        (eLpNorm_mono_ae_real (hmem_fn _ ((zListDeriv_contDiffOn hU hF p.1).mul
          (zListDeriv_contDiffOn hU hG p.2))).aestronglyMeasurable hae)
    have hG_mono := (lpNorm_two_boxSet_mono_left y₀ hRp2
      (memLp_two_boxSet y₀ (hbox_sub hR2_le) (hbox_ball hR2_le)
        (zListDeriv_contDiffOn hU hG p.2).continuousOn)).trans (hGb p.2 hp2k)
    have hfac_eq : ((p.1.length + s₀).factorial : ℝ) ≤
        (2 : ℝ) ^ (p.1.length + s₀) * (p.1.length.factorial : ℝ) * (s₀.factorial : ℝ) := by
      have h2 : (p.1.length + s₀).choose s₀ * p.1.length.factorial * s₀.factorial =
          (p.1.length + s₀).factorial :=
        Nat.add_choose_mul_factorial_mul_factorial p.1.length s₀
      have hch : ((p.1.length + s₀).choose s₀ : ℝ) ≤ (2 : ℝ) ^ (p.1.length + s₀) := by
        exact_mod_cast Nat.choose_le_two_pow (p.1.length + s₀) s₀
      rw [← h2]; push_cast; gcongr
    have hKz0 : 0 ≤ K_z := by linarith
    calc lpNorm (fun q ↦ zListDeriv F p.1 q * zListDeriv G p.2 q) 2
            (volume.restrict (boxSet y₀ R_k r_y))
        ≤ (C_F * B_F ^ (p.1.length + s₀) * ((p.1.length + s₀).factorial : ℝ)) *
            lpNorm (zListDeriv G p.2) 2 (volume.restrict (boxSet y₀ R_k r_y)) := hmul_lp
      _ ≤ (C_F * B_F ^ (p.1.length + s₀) * ((p.1.length + s₀).factorial : ℝ)) *
            (A_G * (K_z * (N : ℝ)) ^ p.2.length) := by gcongr
      _ ≤ (C_F * B_F ^ (p.1.length + s₀) *
            ((2 : ℝ) ^ (p.1.length + s₀) * (p.1.length.factorial : ℝ) * (s₀.factorial : ℝ))) *
            (A_G * (K_z * (N : ℝ)) ^ p.2.length) := by gcongr
      _ = C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) * (2 * B_F) ^ p.1.length *
            (p.1.length.factorial : ℝ) * A_G * (K_z * (N : ℝ)) ^ p.2.length := by
          rw [pow_add, pow_add, mul_pow, mul_pow]; ring
  have hsum_map : ((subseqSplits α).map fun p ↦
        lpNorm (fun q ↦ zListDeriv F p.1 q * zListDeriv G p.2 q) 2
          (volume.restrict (boxSet y₀ R_k r_y))).sum ≤
      ((subseqSplits α).map fun p ↦ C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) *
        (2 * B_F) ^ p.1.length * (p.1.length.factorial : ℝ) * A_G *
        (K_z * (N : ℝ)) ^ p.2.length).sum := by
    have h_list : ∀ L : List (List (Fin 4) × List (Fin 4)), (∀ p ∈ L,
        lpNorm (fun q ↦ zListDeriv F p.1 q * zListDeriv G p.2 q) 2
          (volume.restrict (boxSet y₀ R_k r_y)) ≤
        C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) * (2 * B_F) ^ p.1.length *
          (p.1.length.factorial : ℝ) * A_G * (K_z * (N : ℝ)) ^ p.2.length) →
        (L.map fun p ↦ lpNorm (fun q ↦ zListDeriv F p.1 q * zListDeriv G p.2 q) 2
          (volume.restrict (boxSet y₀ R_k r_y))).sum ≤
        (L.map fun p ↦ C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) *
          (2 * B_F) ^ p.1.length * (p.1.length.factorial : ℝ) * A_G *
          (K_z * (N : ℝ)) ^ p.2.length).sum := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons p L ih =>
          intro hL
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hL p List.mem_cons_self)
            (ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq))
    exact h_list (subseqSplits α) hterm
  refine hsum_map.trans ?_
  rw [sum_subseqSplits_length (fun i j ↦ C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) *
    (2 * B_F) ^ i * (i.factorial : ℝ) * A_G * (K_z * (N : ℝ)) ^ j) α, hα]
  have hKz0 : 0 ≤ K_z := by linarith
  have hterm_i : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * (C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) *
        (2 * B_F) ^ i * (i.factorial : ℝ) * A_G * (K_z * (N : ℝ)) ^ (k - i)) ≤
        C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) * A_G * (K_z * (N : ℝ)) ^ k *
          (1 / 2 : ℝ) ^ i := fun i hi ↦ by
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : (k.choose i : ℝ) * (i.factorial : ℝ) ≤ (N : ℝ) ^ i := by
      have hdesc : k.choose i * i.factorial = k.descFactorial i := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      have hpow : k.choose i * i.factorial ≤ N ^ i :=
        hdesc ▸ (Nat.descFactorial_le_pow k i).trans (Nat.pow_le_pow_left hkN i)
      exact_mod_cast hpow
    have h12 : (2 * B_F) ^ i ≤ (1 / 2 : ℝ) ^ i * K_z ^ i := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) i
    have hpow_k : (N : ℝ) ^ i * (K_z * (N : ℝ)) ^ (k - i) * K_z ^ i = (K_z * (N : ℝ)) ^ k := by
      have hk_eq : i + (k - i) = k := Nat.add_sub_cancel' hik
      calc (N : ℝ) ^ i * (K_z * (N : ℝ)) ^ (k - i) * K_z ^ i
          = (K_z ^ (k - i) * K_z ^ i) * ((N : ℝ) ^ (k - i) * (N : ℝ) ^ i) := by
            rw [mul_pow]; ring
        _ = K_z ^ k * (N : ℝ) ^ k := by
            rw [← pow_add, ← pow_add, add_comm (k - i) i, hk_eq]
        _ = (K_z * (N : ℝ)) ^ k := (mul_pow K_z (N : ℝ) k).symm
    calc (k.choose i : ℝ) * (C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) *
            (2 * B_F) ^ i * (i.factorial : ℝ) * A_G * (K_z * (N : ℝ)) ^ (k - i))
        = C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) * A_G *
            (((k.choose i : ℝ) * (i.factorial : ℝ)) *
              (2 * B_F) ^ i * (K_z * (N : ℝ)) ^ (k - i)) := by
          ring
      _ ≤ C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) * A_G *
            ((N : ℝ) ^ i * ((1 / 2 : ℝ) ^ i * K_z ^ i) * (K_z * (N : ℝ)) ^ (k - i)) := by
          gcongr
      _ = C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) * A_G *
            ((N : ℝ) ^ i * (K_z * (N : ℝ)) ^ (k - i) * K_z ^ i) * (1 / 2 : ℝ) ^ i := by ring
      _ = C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) * A_G * (K_z * (N : ℝ)) ^ k *
            (1 / 2 : ℝ) ^ i := by rw [hpow_k]
  have hgeom : ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i ≤ 2 := by
    have hsum : ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i = 2 - (1 / 2 : ℝ) ^ k := by
      clear * -
      induction k with
      | zero => simp; norm_num
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hsum]; linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) k]
  calc ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * (C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) *
          (2 * B_F) ^ i * (i.factorial : ℝ) * A_G * (K_z * (N : ℝ)) ^ (k - i))
      ≤ ∑ i ∈ Finset.range (k + 1),
          C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) * A_G * (K_z * (N : ℝ)) ^ k *
            (1 / 2 : ℝ) ^ i := Finset.sum_le_sum hterm_i
    _ = C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) * A_G * (K_z * (N : ℝ)) ^ k *
          ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i := (Finset.mul_sum _ _ _).symm
    _ ≤ C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) * A_G * (K_z * (N : ℝ)) ^ k * 2 := by gcongr
    _ = 2 * C_F * (2 * B_F) ^ s₀ * (s₀.factorial : ℝ) * A_G * (K_z * (N : ℝ)) ^ k := by ring

/-- Geometric tail bound `∑_{1 ≤ j ≤ b} (1/2)^j ≤ 1`. -/
lemma sum_half_pow_Ico_le (b : ℕ) :
    ∑ j ∈ Finset.range (b + 1), (if 1 ≤ j then (1 / 2 : ℝ) ^ j else 0) ≤ 1 := by
  have hsum : ∑ j ∈ Finset.range (b + 1), (1 / 2 : ℝ) ^ j = 2 - (1 / 2 : ℝ) ^ b := by
    induction b with
    | zero => simp; norm_num
    | succ b ih => rw [Finset.sum_range_succ, ih]; ring
  rw [Finset.sum_range_succ', ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_le.mpr zero_lt_one)),
    add_zero]
  have h2 : ∑ j ∈ Finset.range b, (if 1 ≤ j + 1 then (1 / 2 : ℝ) ^ (j + 1) else 0) =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range b, (1 / 2 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [pow_succ']
  rw [h2]
  have hsum_b : ∑ j ∈ Finset.range b, (1 / 2 : ℝ) ^ j ≤ 2 := by
    have h0 : ∑ j ∈ Finset.range (b + 1), (1 / 2 : ℝ) ^ j =
        (∑ j ∈ Finset.range b, (1 / 2 : ℝ) ^ j) + (1 / 2 : ℝ) ^ b := Finset.sum_range_succ ..
    linarith [hsum, pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) b]
  linarith

/-- Deduces joint real-analyticity of `g []` at `pair4d 0 y₀` from weighted $L^2$ Gevrey-1
estimates on shrinking cylinders `boxSet y₀ (2 * r_z - a * (r_z / N)) r_y`. -/
lemma analyticAt_of_weighted_lpNorm_boxSet {d : ℕ}
    {y₀ : EuclideanSpace ℝ (Fin d)} {δ r_z r_y : ℝ} (hr_z : 0 < r_z) (hr_y : 0 < r_y)
    {U_box : Set (EuclideanSpace ℝ (Fin (4 + d)))} (hU_box : IsOpen U_box)
    (hbox_sub_U : ∀ {R : ℝ}, R ≤ 2 * r_z → closure (boxSet y₀ R r_y) ⊆ U_box)
    (hbox_ball : ∀ {R : ℝ}, R ≤ 2 * r_z → boxSet y₀ R r_y ⊆ ball (pair4d 0 y₀) (δ / 2))
    (hU_sub_delta : U_box ⊆ ball (pair4d 0 y₀) (δ / 2))
    {M₀ K_y K_z : ℝ} (hM₀_pos : 0 < M₀) (hKy_ge1 : 1 ≤ K_y) (hKz_ge1 : 1 ≤ K_z)
    {g : List (Fin d) → EuclideanSpace ℝ (Fin (4 + d)) → ℝ}
    (hg_cd : ∀ l, ContDiffOn ℝ ∞ (g l) (ball (pair4d 0 y₀) (δ / 2)))
    (hg_ld : ∀ l m, ∀ p ∈ ball (pair4d 0 y₀) (δ / 2),
      lineDeriv ℝ (g l) p (tangBasis4 m) = g (m :: l) p)
    (hMain : ∀ (N : ℕ), 1 ≤ N → ∀ (a : ℕ), a ≤ N →
      ∀ (α : List (Fin 4)) (β : List (Fin d)), α.length = a → a + β.length ≤ N →
      lpNorm (zListDeriv (g β) α) 2
          (volume.restrict (boxSet y₀ (2 * r_z - (a : ℝ) * (r_z / (N : ℝ))) r_y)) ≤
        M₀ * (K_z * (N : ℝ)) ^ a * (K_y * (N : ℝ)) ^ β.length) :
    AnalyticAt ℝ (g []) (pair4d 0 y₀) := by
  let p₀ : EuclideanSpace ℝ (Fin (4 + d)) := pair4d 0 y₀
  let n : ℕ := 4 + d
  let r_ball : ℝ := min r_z r_y / 3
  have hr_ball : 0 < r_ball := by positivity
  have h2r_sub_box : ball p₀ (2 * r_ball) ⊆ boxSet y₀ r_z r_y := fun q hq ↦
    ball_subset_boxSet y₀ (by dsimp [r_ball]; linarith [min_le_left r_z r_y])
      (by dsimp [r_ball]; linarith [min_le_right r_z r_y]) hq
  have h2r_cl_sub : closedBall p₀ (2 * r_ball) ⊆ U_box := by
    have hmin_pos : 0 < min r_z r_y := lt_min hr_z hr_y
    have h1 : closedBall p₀ (2 * r_ball) ⊆ ball p₀ (min r_z r_y) :=
      closedBall_subset_ball (by dsimp [r_ball]; linarith)
    have h2 : ball p₀ (min r_z r_y) ⊆ boxSet y₀ r_z r_y :=
      ball_subset_boxSet y₀ (min_le_left _ _) (min_le_right _ _)
    exact h1.trans (h2.trans (subset_closure.trans (hbox_sub_U (by linarith))))
  have h2r_sub_delta : ball p₀ (2 * r_ball) ⊆ ball p₀ (δ / 2) :=
    fun _ hq ↦ hU_sub_delta (h2r_cl_sub (ball_subset_closedBall hq))
  obtain ⟨C_sob, hCsob, hSob⟩ :=
    exists_abs_le_sum_lpNorm_iteratedFDeriv p₀ (by positivity : 0 < 2 * r_ball)
  let K_max : ℝ := max K_z K_y
  have hKmax_ge1 : 1 ≤ K_max := hKz_ge1.trans (le_max_left _ _)
  have hKy_nn : 0 ≤ K_y := by linarith
  let K_tot : ℝ := K_max * Real.exp 1
  have hKtot_pos : 0 < K_tot := by positivity
  let M_fin : ℝ := C_sob * (n + 2 : ℝ) * (n : ℝ) ^ (n + 1) * M₀ *
    ((2 * K_tot) ^ (n + 2) * ((n + 2).factorial : ℝ))
  have hMfin_nn : 0 ≤ M_fin := by positivity
  let A_fin : ℝ := 2 * (n : ℝ) * K_tot
  have hAfin_pos : 0 < A_fin := by positivity
  refine analyticAt_of_norm_iteratedFDeriv_le_factorial hr_ball hMfin_nn hAfin_pos
    ((hg_cd []).mono fun _ hq ↦ h2r_sub_delta (ball_subset_ball (by linarith) hq)) fun k x hx ↦ ?_
  have hx2 : x ∈ ball p₀ ((2 * r_ball) / 2) := by
    simpa [mul_div_cancel_left₀ _ two_ne_zero] using hx
  have hxU : x ∈ U_box := h2r_cl_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hx))
  have h_ld_bnd : ∀ (j : ℕ), j ≤ k + (n + 1) → ∀ (γ : List (Fin (4 + d))), γ.length = j →
      lpNorm (listDeriv (g []) γ) 2 (volume.restrict (ball p₀ (2 * r_ball))) ≤
        M₀ * K_tot ^ (k + (n + 2)) * ((k + (n + 2)).factorial : ℝ) := fun j hj γ hγ ↦ by
    let N : ℕ := k + (n + 2)
    have hN1 : 1 ≤ N := by omega
    let sp := splitList4d γ
    have hsp_len : sp.1.length + sp.2.length = j := by
      simpa [sp, hγ] using splitList4d_length γ
    have hsp_leN : sp.1.length + sp.2.length ≤ N := by omega
    have hRa_ge : r_z ≤ 2 * r_z - (sp.1.length : ℝ) * (r_z / (N : ℝ)) := by
      have h1 : (sp.1.length : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : sp.1.length ≤ N)
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have h2 : (sp.1.length : ℝ) * (r_z / (N : ℝ)) ≤ r_z := by
        rw [mul_div_assoc', div_le_iff₀ hNpos]
        exact (mul_le_mul_of_nonneg_right h1 hr_z.le).trans_eq (mul_comm _ _)
      linarith
    have hbox_sub_N : ball p₀ (2 * r_ball) ⊆
        boxSet y₀ (2 * r_z - (sp.1.length : ℝ) * (r_z / (N : ℝ))) r_y :=
      h2r_sub_box.trans (boxSet_mono_left y₀ hRa_ge)
    have hcongr : lpNorm (listDeriv (g []) γ) 2 (volume.restrict (ball p₀ (2 * r_ball))) =
        lpNorm (zListDeriv (g sp.2) sp.1) 2 (volume.restrict (ball p₀ (2 * r_ball))) := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
      filter_upwards [ae_restrict_mem measurableSet_ball] with q hq
      have hqU : q ∈ U_box := h2r_cl_sub (ball_subset_closedBall hq)
      rw [listDeriv_splitList4d hU_box ((hg_cd []).mono hU_sub_delta) γ hqU,
        listDeriv_append (g []) (sp.1.map (Fin.castAdd d)) (sp.2.map (Fin.natAdd 4))]
      exact listDeriv_congr_open hU_box (fun w hw ↦
        (g_eq_listDeriv_y hg_cd hg_ld sp.2 (hU_sub_delta hw)).symm) (sp.1.map (Fin.castAdd d)) hqU
    rw [hcongr]
    have hR_le : 2 * r_z - (sp.1.length : ℝ) * (r_z / (N : ℝ)) ≤ 2 * r_z :=
      sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hr_z.le (Nat.cast_nonneg _)))
    have hmem_box : MemLp (zListDeriv (g sp.2) sp.1) 2
        (volume.restrict (boxSet y₀ (2 * r_z - (sp.1.length : ℝ) * (r_z / (N : ℝ))) r_y)) :=
      memLp_two_boxSet y₀ (hbox_sub_U hR_le) (hbox_ball hR_le)
        ((zListDeriv_contDiffOn hU_box ((hg_cd sp.2).mono hU_sub_delta) sp.1).continuousOn)
    have hmono : lpNorm (zListDeriv (g sp.2) sp.1) 2 (volume.restrict (ball p₀ (2 * r_ball))) ≤
        lpNorm (zListDeriv (g sp.2) sp.1) 2
          (volume.restrict (boxSet y₀ (2 * r_z - (sp.1.length : ℝ) * (r_z / (N : ℝ))) r_y)) := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hmem_box.eLpNorm_ne_top
        (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hbox_sub_N))
    refine hmono.trans ((hMain N hN1 sp.1.length (by omega) sp.1 sp.2 rfl hsp_leN).trans ?_)
    have hpow_le : (K_z * (N : ℝ)) ^ sp.1.length * (K_y * (N : ℝ)) ^ sp.2.length ≤
        K_max ^ N * (N : ℝ) ^ N := by
      have h1 : (K_z * (N : ℝ)) ^ sp.1.length ≤ (K_max * (N : ℝ)) ^ sp.1.length := by
        gcongr; exact le_max_left _ _
      have h2 : (K_y * (N : ℝ)) ^ sp.2.length ≤ (K_max * (N : ℝ)) ^ sp.2.length := by
        gcongr; exact le_max_right _ _
      calc (K_z * (N : ℝ)) ^ sp.1.length * (K_y * (N : ℝ)) ^ sp.2.length
          ≤ (K_max * (N : ℝ)) ^ sp.1.length * (K_max * (N : ℝ)) ^ sp.2.length := by gcongr
        _ = (K_max * (N : ℝ)) ^ (sp.1.length + sp.2.length) := (pow_add _ _ _).symm
        _ ≤ (K_max * (N : ℝ)) ^ N :=
          pow_le_pow_right₀ (by nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hN1]) hsp_leN
        _ = K_max ^ N * (N : ℝ) ^ N := mul_pow _ _ _
    have hstir := pow_self_le_exp_mul_factorial N
    have hexp_eq : (Real.exp (N : ℕ) : ℝ) = Real.exp 1 ^ N := by
      rw [← Real.exp_nat_mul, mul_one]
    calc M₀ * (K_z * (N : ℝ)) ^ sp.1.length * (K_y * (N : ℝ)) ^ sp.2.length
        = M₀ * ((K_z * (N : ℝ)) ^ sp.1.length * (K_y * (N : ℝ)) ^ sp.2.length) := by ring
      _ ≤ M₀ * (K_max ^ N * (N : ℝ) ^ N) := by gcongr
      _ ≤ M₀ * (K_max ^ N * (Real.exp N * (N.factorial : ℝ))) := by gcongr
      _ = M₀ * K_tot ^ N * (N.factorial : ℝ) := by rw [hexp_eq, mul_pow]; ring
  have h_all_ld : ∀ (σ : Fin k → Fin n),
      |listDeriv (g []) (List.ofFn σ) x| ≤
        C_sob * (n + 2 : ℝ) * (n : ℝ) ^ (n + 1) * M₀ * K_tot ^ (k + (n + 2)) *
          ((k + (n + 2)).factorial : ℝ) := fun σ ↦ by
    have hsob_σ := hSob hU_box h2r_cl_sub ((hg_cd []).mono hU_sub_delta |> fun hc ↦
      listDeriv_contDiffOn hU_box hc (List.ofFn σ)) x hx2
    refine hsob_σ.trans ?_
    have hsum_sob : ∑ j ∈ Finset.range (n + 2),
          lpNorm (iteratedFDeriv ℝ j (listDeriv (g []) (List.ofFn σ))) 2
            (volume.restrict (ball p₀ (2 * r_ball))) ≤
        (n + 2 : ℝ) * (n : ℝ) ^ (n + 1) * M₀ * K_tot ^ (k + (n + 2)) *
          ((k + (n + 2)).factorial : ℝ) := by
      have hterm_j : ∀ j ∈ Finset.range (n + 2),
          lpNorm (iteratedFDeriv ℝ j (listDeriv (g []) (List.ofFn σ))) 2
              (volume.restrict (ball p₀ (2 * r_ball))) ≤
            (n : ℝ) ^ (n + 1) * M₀ * K_tot ^ (k + (n + 2)) * ((k + (n + 2)).factorial : ℝ) :=
        fun j hj ↦ by
          have hj_le : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hpt : ∀ᵐ q ∂volume.restrict (ball p₀ (2 * r_ball)),
              ‖iteratedFDeriv ℝ j (listDeriv (g []) (List.ofFn σ)) q‖ ≤
                ‖∑ τ : Fin j → Fin n, |listDeriv (g []) (List.ofFn τ ++ List.ofFn σ) q|‖ := by
            filter_upwards [ae_restrict_mem measurableSet_ball] with q hq
            have hqU : q ∈ U_box := h2r_cl_sub (ball_subset_closedBall hq)
            have hcd_σ := listDeriv_contDiffOn hU_box ((hg_cd []).mono hU_sub_delta) (List.ofFn σ)
            have h1 := norm_iteratedFDeriv_le_sum_listDeriv hU_box hcd_σ j hqU
            have h2 : ∑ τ : Fin j → Fin n, |listDeriv (listDeriv (g []) (List.ofFn σ))
                  (List.ofFn τ) q| =
                ∑ τ : Fin j → Fin n, |listDeriv (g []) (List.ofFn τ ++ List.ofFn σ) q| :=
              Finset.sum_congr rfl fun τ _ ↦ by rw [listDeriv_append]
            rw [h2] at h1
            exact h1.trans (le_abs_self _)
          have hmem_lhs : MemLp (iteratedFDeriv ℝ j (listDeriv (g []) (List.ofFn σ))) 2
              (volume.restrict (ball p₀ (2 * r_ball))) :=
            memLp_two_ball_of_continuousOn
              ((ContinuousOn.continuousOn_iteratedFDeriv
                (listDeriv_contDiffOn hU_box ((hg_cd []).mono hU_sub_delta) (List.ofFn σ))
                hU_box (by simp)).mono h2r_cl_sub)
          have hmem_rhs : MemLp (fun q ↦ ∑ τ : Fin j → Fin n,
                |listDeriv (g []) (List.ofFn τ ++ List.ofFn σ) q|) 2
              (volume.restrict (ball p₀ (2 * r_ball))) :=
            memLp_two_ball_of_continuousOn
              ((continuousOn_finsetSum _ fun τ _ ↦
                ((listDeriv_contDiffOn hU_box ((hg_cd []).mono hU_sub_delta)
                  (List.ofFn τ ++ List.ofFn σ)).continuousOn).abs).mono h2r_cl_sub)
          have h_lp1 : lpNorm (iteratedFDeriv ℝ j (listDeriv (g []) (List.ofFn σ))) 2
                (volume.restrict (ball p₀ (2 * r_ball))) ≤
              lpNorm (fun q ↦ ∑ τ : Fin j → Fin n,
                  |listDeriv (g []) (List.ofFn τ ++ List.ofFn σ) q|) 2
                (volume.restrict (ball p₀ (2 * r_ball))) := by
            rw [← toReal_eLpNorm, ← toReal_eLpNorm]
            exact ENNReal.toReal_mono hmem_rhs.eLpNorm_ne_top
              (eLpNorm_mono_ae hmem_lhs.aestronglyMeasurable hpt)
          have h_lp2 := lpNorm_sum_le (s := (Finset.univ : Finset (Fin j → Fin n)))
            (f := fun τ q ↦ |listDeriv (g []) (List.ofFn τ ++ List.ofFn σ) q|) (p := 2)
            (μ := volume.restrict (ball p₀ (2 * r_ball))) (fun τ _ ↦
              (memLp_two_ball_of_continuousOn (((listDeriv_contDiffOn hU_box
                ((hg_cd []).mono hU_sub_delta) (List.ofFn τ ++ List.ofFn σ)).continuousOn).mono
                h2r_cl_sub)).abs) (by norm_num)
          have h_lp2' : lpNorm (fun q ↦ ∑ τ : Fin j → Fin n,
                |listDeriv (g []) (List.ofFn τ ++ List.ofFn σ) q|) 2
                (volume.restrict (ball p₀ (2 * r_ball))) ≤
              ∑ τ : Fin j → Fin n, lpNorm (listDeriv (g []) (List.ofFn τ ++ List.ofFn σ)) 2
                (volume.restrict (ball p₀ (2 * r_ball))) := by
            have heq : (fun q ↦ ∑ τ : Fin j → Fin n,
                  |listDeriv (g []) (List.ofFn τ ++ List.ofFn σ) q|) =
                ∑ τ : Fin j → Fin n, fun q ↦
                  |listDeriv (g []) (List.ofFn τ ++ List.ofFn σ) q| := by ext q; simp
            rw [heq]
            refine h_lp2.trans (Finset.sum_le_sum fun τ _ ↦ le_of_eq ?_)
            exact lpNorm_abs (memLp_two_ball_of_continuousOn (((listDeriv_contDiffOn hU_box
              ((hg_cd []).mono hU_sub_delta) (List.ofFn τ ++ List.ofFn σ)).continuousOn).mono
              h2r_cl_sub)).aestronglyMeasurable 2
          refine h_lp1.trans (h_lp2'.trans ?_)
          have hcard : (Fintype.card (Fin j → Fin n) : ℝ) ≤ (n : ℝ) ^ (n + 1) := by
            simp only [Fintype.card_fun, Fintype.card_fin]
            exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ n) hj_le
          have hC_nn : 0 ≤ M₀ * K_tot ^ (k + (n + 2)) * ((k + (n + 2)).factorial : ℝ) := by
            positivity
          calc ∑ τ : Fin j → Fin n, lpNorm (listDeriv (g []) (List.ofFn τ ++ List.ofFn σ)) 2
                  (volume.restrict (ball p₀ (2 * r_ball)))
              ≤ ∑ _τ : Fin j → Fin n, M₀ * K_tot ^ (k + (n + 2)) *
                    ((k + (n + 2)).factorial : ℝ) :=
                  Finset.sum_le_sum fun τ _ ↦ h_ld_bnd (j + k) (by omega)
                    (List.ofFn τ ++ List.ofFn σ) (by simp)
            _ = (Fintype.card (Fin j → Fin n) : ℝ) *
                  (M₀ * K_tot ^ (k + (n + 2)) * ((k + (n + 2)).factorial : ℝ)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (n : ℝ) ^ (n + 1) *
                  (M₀ * K_tot ^ (k + (n + 2)) * ((k + (n + 2)).factorial : ℝ)) :=
                mul_le_mul_of_nonneg_right hcard hC_nn
            _ = (n : ℝ) ^ (n + 1) * M₀ * K_tot ^ (k + (n + 2)) *
                  ((k + (n + 2)).factorial : ℝ) := by ring
      calc ∑ j ∈ Finset.range (n + 2),
              lpNorm (iteratedFDeriv ℝ j (listDeriv (g []) (List.ofFn σ))) 2
                (volume.restrict (ball p₀ (2 * r_ball)))
          ≤ ∑ _j ∈ Finset.range (n + 2),
              (n : ℝ) ^ (n + 1) * M₀ * K_tot ^ (k + (n + 2)) * ((k + (n + 2)).factorial : ℝ) :=
            Finset.sum_le_sum hterm_j
        _ = (n + 2 : ℝ) * ((n : ℝ) ^ (n + 1) * M₀ * K_tot ^ (k + (n + 2)) *
              ((k + (n + 2)).factorial : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (n + 2 : ℝ) * (n : ℝ) ^ (n + 1) * M₀ * K_tot ^ (k + (n + 2)) *
              ((k + (n + 2)).factorial : ℝ) := by ring
    exact (mul_le_mul_of_nonneg_left hsum_sob hCsob).trans_eq (by ring)
  have hfac_kn : ((k + (n + 2)).factorial : ℝ) ≤
      (2 : ℝ) ^ (k + (n + 2)) * ((n + 2).factorial : ℝ) * (k.factorial : ℝ) := by
    have h2 : (k + (n + 2)).choose (n + 2) * k.factorial * (n + 2).factorial =
        (k + (n + 2)).factorial :=
      Nat.add_choose_mul_factorial_mul_factorial k (n + 2)
    have hch : ((k + (n + 2)).choose (n + 2) : ℝ) ≤ (2 : ℝ) ^ (k + (n + 2)) := by
      exact_mod_cast Nat.choose_le_two_pow (k + (n + 2)) (n + 2)
    rw [← h2]; push_cast
    calc ((k + (n + 2)).choose (n + 2) : ℝ) * (k.factorial : ℝ) * ((n + 2).factorial : ℝ)
        ≤ (2 : ℝ) ^ (k + (n + 2)) * (k.factorial : ℝ) * ((n + 2).factorial : ℝ) := by gcongr
      _ = (2 : ℝ) ^ (k + (n + 2)) * ((n + 2).factorial : ℝ) * (k.factorial : ℝ) := by ring
  calc ‖iteratedFDeriv ℝ k (g []) x‖
      ≤ ∑ σ : Fin k → Fin n, |listDeriv (g []) (List.ofFn σ) x| :=
        norm_iteratedFDeriv_le_sum_listDeriv hU_box ((hg_cd []).mono hU_sub_delta) k hxU
    _ ≤ ∑ _σ : Fin k → Fin n,
          C_sob * (n + 2 : ℝ) * (n : ℝ) ^ (n + 1) * M₀ * K_tot ^ (k + (n + 2)) *
            ((k + (n + 2)).factorial : ℝ) :=
        Finset.sum_le_sum fun σ _ ↦ h_all_ld σ
    _ = (n : ℝ) ^ k * (C_sob * (n + 2 : ℝ) * (n : ℝ) ^ (n + 1) * M₀ * K_tot ^ (k + (n + 2)) *
          ((k + (n + 2)).factorial : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin]
    _ ≤ (n : ℝ) ^ k * (C_sob * (n + 2 : ℝ) * (n : ℝ) ^ (n + 1) * M₀ * K_tot ^ (k + (n + 2)) *
          ((2 : ℝ) ^ (k + (n + 2)) * ((n + 2).factorial : ℝ) * (k.factorial : ℝ))) := by
        gcongr
    _ = M_fin * A_fin ^ k * (k.factorial : ℝ) := by
        dsimp only [M_fin, A_fin]
        rw [pow_add, pow_add, mul_pow, mul_pow]
        ring

end BoxSetHelpers

end CoulombEigenfunction

