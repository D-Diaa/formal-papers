/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.EllipticAnalytic.ConcentricH2
public import TauCeti.Analysis.PDE.Regularity.Smooth

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.MeasureTheory.Function.LocalRepresentative
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Morrey–Nirenberg Interior Real Analyticity for Smooth and Weak $H^1$ Solutions

This module proves interior real analyticity for smooth and weak $H^1$ solutions of
constant-principal-part linear Schrödinger and Helmholtz equations
$$-\Delta g + W \cdot g = F$$
on open subsets $U \subseteq \mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) whenever the potential $W$
and forcing $F$ are real-analytic on $U$:

1. **Morrey–Nirenberg induction and Sobolev cube bound**: differentiating `Δ g = W * g - F` along
   coordinate tuples and stepping across $N$ concentric balls of step `ρ = r₀ / N` produces
   `L²`-Gevrey-1 bounds on `B(x₀, r₀)`, which convert via the local `H^{n+1} ↪ L∞` Sobolev
   embedding into `L∞`-Gevrey-1 bounds on `B(x₀, r₀ / 2)` and hence `AnalyticAt ℝ g x₀`.
2. **Weak $H^1$ bridge and witnesses**: a local Sobolev bootstrap via
   `TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL` upgrades weak $H^1$ solutions
   of `-\Delta u + W u = F` to smooth classical solutions, hence real-analytic representatives on
   the domain. Positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` verify non-vacuity and
   sharpness of the real-analyticity hypothesis on the potential.

## Main declarations

* `TauCeti.PDE.analyticAt_of_neg_laplacian_add_mul_eq`,
  `TauCeti.PDE.analyticOnNhd_of_neg_laplacian_add_mul_eq`: interior real analyticity for smooth
  solutions of `-Δ g + W * g = F`.
* `TauCeti.PDE.exists_analyticOnNhd_ae_eq_of_forall_energyFormH1_ofTestFunctionₗ`,
  `TauCeti.PDE.exists_analyticOnNhd_ae_eq_of_forall_energyFormH1`: interior real analyticity for
  weak $H^1$ solutions of `-Δ u + W * u = F`.
* `TauCeti.PDE.analyticOnNhd_exp_fst_solves_helmholtz`,
  `TauCeti.PDE.exists_smooth_sol_not_analyticAt_of_nonanalytic_potential`: non-vacuity and
  sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian NNReal Topology

namespace TauCeti.PDE

/-! ### Section 3: Coordinate Derivatives, Sobolev Bound, and Morrey–Nirenberg Induction -/

section MorreyNirenberg

/-- Second directional derivatives of a `C²` function commute at every point. -/
private theorem fderiv_fderiv_apply_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℝ} {x : E} (hw : ContDiffAt ℝ 2 w x) (u v : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ w y v) x u = fderiv ℝ (fun y ↦ fderiv ℝ w y u) x v := by
  have hw1 : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hw1 (differentiableAt_const v),
    fderiv_clm_apply hw1 (differentiableAt_const u)]
  simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hw.isSymmSndFDerivAt (by simp)).eq u v

/-- Iterated coordinate directional derivative along a list of basis indices. -/
private noncomputable def listDeriv {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    List (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ
  | [] => g
  | i :: l => fun x ↦ fderiv ℝ (listDeriv g l) x (EuclideanSpace.basisFun (Fin n) ℝ i)

private lemma listDeriv_contDiffOn {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ ∞ g U) :
    ∀ l : List (Fin n), ContDiffOn ℝ ∞ (listDeriv g l) U
  | [] => hg
  | _ :: l => ((listDeriv_contDiffOn hU hg l).fderiv_of_isOpen hU (by simp)).clm_apply
      contDiffOn_const

private lemma listDeriv_append {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (l₁ l₂ : List (Fin n)) : listDeriv g (l₁ ++ l₂) = listDeriv (listDeriv g l₂) l₁ := by
  induction l₁ with
  | nil => rfl
  | cons i l₁ ih => funext x; simp only [List.cons_append, listDeriv, ih]

private lemma listDeriv_congr_open {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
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

private lemma norm_listDeriv_le {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ ∞ g U) (l : List (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    |listDeriv g l x| ≤ ‖iteratedFDeriv ℝ l.length g x‖ := by
  rw [listDeriv_eq_iteratedFDeriv hU hg l hx, ← Real.norm_eq_abs]
  exact ((iteratedFDeriv ℝ l.length g x).le_opNorm _).trans_eq (by simp)

private lemma norm_iteratedFDeriv_le_sum_listDeriv {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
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
  rw [hΔ_ev.fderiv_eq, fderiv_fun_sum fun i _ ↦ ?_, sum_apply,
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

private lemma listDeriv_sub {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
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

private lemma laplacian_listDeriv {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ ∞ g U) :
    ∀ (l : List (Fin n)) {x : EuclideanSpace ℝ (Fin n)}, x ∈ U →
      Δ (listDeriv g l) x = listDeriv (Δ g) l x
  | [], _, _ => rfl
  | i :: l, x, hx => by
      have hev : Δ (listDeriv g l) =ᶠ[𝓝 x] listDeriv (Δ g) l :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hx, fun y hy ↦ laplacian_listDeriv hU hg l hy⟩
      dsimp only [listDeriv]
      rw [laplacian_fderiv_apply hU (listDeriv_contDiffOn hU hg l) _ hx, hev.fderiv_eq]

/-- All complementary subsequence splits of a list, indexing the iterated Leibniz rule. -/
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
  | i :: l, x, hx => by
      have hev : listDeriv (fun y ↦ W y * g y) l =ᶠ[𝓝 x]
          fun y ↦ ((subseqSplits l).map fun p ↦ listDeriv W p.1 y * listDeriv g p.2 y).sum :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hx, fun y hy ↦ listDeriv_mul hU hW hg l hy⟩
      have hhd : ∀ (L : List (List (Fin n) × List (Fin n))),
          HasFDerivAt (fun y ↦ (L.map fun p ↦ listDeriv W p.1 y * listDeriv g p.2 y).sum)
            (L.map fun p ↦ listDeriv g p.2 x • fderiv ℝ (listDeriv W p.1) x +
              listDeriv W p.1 x • fderiv ℝ (listDeriv g p.2) x).sum x := by
        intro L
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

private lemma memLp_two_ball_of_continuousOn {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin n) → F} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hf : ContinuousOn f (closedBall x₀ r)) :
    MemLp f 2 (volume.restrict (ball x₀ r)) :=
  hf.memLp_restrict_of_subset_isCompact (isCompact_closedBall x₀ r) measurableSet_ball
    ball_subset_closedBall 2

private lemma lpNorm_two_ball_eq_sqrt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hf : ContinuousOn f (closedBall x₀ r)) :
    lpNorm f 2 (volume.restrict (ball x₀ r)) = Real.sqrt (∫ x in ball x₀ r, (f x) ^ 2) := by
  have hm := (memLp_two_ball_of_continuousOn hf).aestronglyMeasurable
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero (by simp) hm, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div]

private lemma lpNorm_two_ball_mono {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (hf : ContinuousOn f (closedBall x₀ r₂)) :
    lpNorm f 2 (volume.restrict (ball x₀ r₁)) ≤ lpNorm f 2 (volume.restrict (ball x₀ r₂)) := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono (memLp_two_ball_of_continuousOn hf).eLpNorm_ne_top
    (eLpNorm_mono_measure f (Measure.restrict_mono_set volume (ball_subset_ball hr)))

private lemma lpNorm_list_sum_le {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    ∀ L : List (EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ f ∈ L, MemLp f 2 (volume.restrict (ball x₀ r))) →
      lpNorm (fun x ↦ (L.map (· x)).sum) 2 (volume.restrict (ball x₀ r)) ≤
        (L.map fun f ↦ lpNorm f 2 (volume.restrict (ball x₀ r))).sum
  | [], _ => by simp
  | f :: L, hL => by
      simp only [List.map_cons, List.sum_cons]
      have hf := hL f List.mem_cons_self
      exact (lpNorm_add_le (f := f) (g := fun x ↦ (L.map (· x)).sum) hf (by norm_num)).trans
        (add_le_add_right (lpNorm_list_sum_le L fun g hg ↦ hL g (List.mem_cons_of_mem _ hg)) _)

/-- Quantitative local $H^{n+1} \hookrightarrow L^\infty$ Sobolev bound on `ball x₀ (r₀ / 2)`
via `TauCeti.Wkp.toZeroAtInfty` and `TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn`.
-/
private lemma exists_abs_le_sum_lpNorm_iteratedFDeriv {n : ℕ}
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
    (hh.mono (ball_subset_closedBall.trans hsub)).contDiff_smul_of_tsupport_subset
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
        hSu_x.trans (mul_le_mul_of_nonneg_left hu_le (norm_nonneg _))
    _ ≤ ‖S‖ * ∑ _i ∈ Finset.range (m + 1), ((2 : ℝ) ^ m * B_ζ *
          ∑ j ∈ Finset.range (m + 1),
            lpNorm (iteratedFDeriv ℝ j h) 2 (volume.restrict (ball x₀ r₀))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (norm_nonneg _)
    _ = C_sob * ∑ j ∈ Finset.range (n + 2),
          lpNorm (iteratedFDeriv ℝ j h) 2 (volume.restrict (ball x₀ r₀)) := by
        simp [Finset.sum_const, nsmul_eq_mul, C_sob, m]; ring

/-- Elementary Stirling-type bound `N^N ≤ exp(N) * N!`. -/
private lemma pow_self_le_exp_mul_factorial (N : ℕ) :
    (N : ℝ) ^ N ≤ Real.exp N * (N.factorial : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg N) (N + 1)
  have hmem : (N : ℝ) ^ N / (N.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (N + 1), (N : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ (N : ℝ) ^ i / (i.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self N))
  exact (div_le_iff₀ (by positivity)).mp (hmem.trans h)

/-- Inductive Leibniz $L^2$ bound for `listDeriv (W * g) l'` inside the Morrey–Nirenberg step. -/
private lemma lpNorm_listDeriv_mul_step {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r₀ ρ : ℝ} (hρ : 0 < ρ)
    (hsub : closedBall x₀ (2 * r₀) ⊆ U) {W g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : ContDiffOn ℝ ∞ W U) (hg : ContDiffOn ℝ ∞ g U)
    {C_W B M K : ℝ} (hCW : 0 ≤ C_W) (hB : 0 ≤ B) (hM : 0 ≤ M) (hK : 2 * B ≤ K)
    {N : ℕ} (hN : 1 ≤ N) {l' : List (Fin n)} (hkN : l'.length ≤ N)
    (hWb : ∀ j, ∀ x ∈ ball x₀ (2 * r₀), ‖iteratedFDeriv ℝ j W x‖ ≤ C_W * B ^ j * (j.factorial : ℝ))
    (ih : ∀ p : List (Fin n), p.length ≤ l'.length →
      lpNorm (listDeriv g p) 2 (volume.restrict (ball x₀ (2 * r₀ - (p.length : ℝ) * ρ))) ≤
        M * (K * (N : ℝ)) ^ p.length) :
    lpNorm (listDeriv (fun y ↦ W y * g y) l') 2
        (volume.restrict (ball x₀ (2 * r₀ - (l'.length : ℝ) * ρ))) ≤
      2 * C_W * M * (K * (N : ℝ)) ^ l'.length := by
  let k := l'.length
  let Rk : ℝ := 2 * r₀ - (k : ℝ) * ρ
  have hRk_le : Rk ≤ 2 * r₀ := by simp only [Rk]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hsub_k : closedBall x₀ Rk ⊆ U := (closedBall_subset_closedBall hRk_le).trans hsub
  have hball_2r : ball x₀ Rk ⊆ ball x₀ (2 * r₀) := ball_subset_ball hRk_le
  have hcongr : lpNorm (listDeriv (fun y ↦ W y * g y) l') 2 (volume.restrict (ball x₀ Rk)) =
      lpNorm (fun x ↦ ((subseqSplits l').map fun p ↦ listDeriv W p.1 x * listDeriv g p.2 x).sum)
        2 (volume.restrict (ball x₀ Rk)) := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact listDeriv_mul hU hW hg l' (hsub_k (ball_subset_closedBall hx))
  rw [hcongr]
  have hsum_le := lpNorm_list_sum_le
    ((subseqSplits l').map fun p x ↦ listDeriv W p.1 x * listDeriv g p.2 x)
    (fun f hf ↦ by
      simp only [List.mem_map] at hf; rcases hf with ⟨p, _, rfl⟩
      exact memLp_two_ball_of_continuousOn
        (((listDeriv_contDiffOn hU hW p.1).continuousOn.mono hsub_k).mul
          ((listDeriv_contDiffOn hU hg p.2).continuousOn.mono hsub_k)))
  simp only [List.map_map, Function.comp_def] at hsum_le
  have hterm : ∀ p ∈ subseqSplits l',
      lpNorm (fun x ↦ listDeriv W p.1 x * listDeriv g p.2 x) 2 (volume.restrict (ball x₀ Rk)) ≤
        (C_W * B ^ p.1.length * (p.1.length.factorial : ℝ)) *
          (M * (K * (N : ℝ)) ^ p.2.length) := fun p hp ↦ by
    have hlen := subseqSplits_length_add l' p hp
    have hp2_le : p.2.length ≤ k := by omega
    have hr_p2 : Rk ≤ 2 * r₀ - (p.2.length : ℝ) * ρ := by
      simp only [Rk]; have : (p.2.length : ℝ) ≤ k := Nat.cast_le.mpr hp2_le; nlinarith
    have hg_p2 : lpNorm (listDeriv g p.2) 2 (volume.restrict (ball x₀ Rk)) ≤
        M * (K * (N : ℝ)) ^ p.2.length :=
      (lpNorm_two_ball_mono hr_p2 ((listDeriv_contDiffOn hU hg p.2).continuousOn.mono
        ((closedBall_subset_closedBall
          (by nlinarith [Nat.cast_nonneg (α := ℝ) p.2.length])).trans hsub))).trans (ih p.2 hp2_le)
    have hmul := lpNorm_le_mul_lpNorm_of_ae_le_mul
      (f := fun x ↦ listDeriv W p.1 x * listDeriv g p.2 x)
      (memLp_two_ball_of_continuousOn (((listDeriv_contDiffOn hU hW p.1).continuousOn.mono
        hsub_k).mul ((listDeriv_contDiffOn hU hg p.2).continuousOn.mono
          hsub_k))).aestronglyMeasurable
      (memLp_two_ball_of_continuousOn ((listDeriv_contDiffOn hU hg p.2).continuousOn.mono hsub_k))
      (c := C_W * B ^ p.1.length * (p.1.length.factorial : ℝ)) (by
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((norm_listDeriv_le hU hW p.1 (hsub_k (ball_subset_closedBall hx))).trans
            (hWb p.1.length x (hball_2r hx))) (abs_nonneg _))
    exact hmul.trans (mul_le_mul_of_nonneg_left hg_p2 (by positivity))
  have hlist_mono : ∀ (L : List (List (Fin n) × List (Fin n)))
      (F₁ F₂ : List (Fin n) × List (Fin n) → ℝ),
      (∀ p ∈ L, F₁ p ≤ F₂ p) → (L.map F₁).sum ≤ (L.map F₂).sum := by
    intro L F₁ F₂ hle; induction L with
    | nil => simp
    | cons p L ih' =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hle p List.mem_cons_self)
          (ih' fun q hq ↦ hle q (List.mem_cons_of_mem _ hq))
  refine (hsum_le.trans (hlist_mono _ _ _ hterm)).trans ?_
  rw [sum_subseqSplits_length
    (fun a b ↦ (C_W * B ^ a * (a.factorial : ℝ)) * (M * (K * (N : ℝ)) ^ b)) l']
  have hK_nn : 0 ≤ K := by linarith
  have hgeo : ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * ((C_W * B ^ j * (j.factorial : ℝ)) *
          (M * (K * (N : ℝ)) ^ (k - j))) ≤
      C_W * M * (K * (N : ℝ)) ^ k * ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch_fac : (k.choose j : ℝ) * (j.factorial : ℝ) ≤ (N : ℝ) ^ j := by
      have h1 : k.choose j * j.factorial = k.descFactorial j := by
        rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose k j).symm
      exact_mod_cast h1.le.trans ((Nat.descFactorial_le_pow k j).trans (Nat.pow_le_pow_left hkN j))
    have hBK : B ^ j ≤ (1 / 2 : ℝ) ^ j * K ^ j := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hB (by linarith) j
    have hpow_split : (K * (N : ℝ)) ^ k = (K * (N : ℝ)) ^ j * (K * (N : ℝ)) ^ (k - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    calc (k.choose j : ℝ) * ((C_W * B ^ j * (j.factorial : ℝ)) *
            (M * (K * (N : ℝ)) ^ (k - j)))
        = C_W * M * ((k.choose j : ℝ) * (j.factorial : ℝ)) * B ^ j *
            (K * (N : ℝ)) ^ (k - j) := by ring
      _ ≤ C_W * M * (N : ℝ) ^ j * ((1 / 2 : ℝ) ^ j * K ^ j) *
            (K * (N : ℝ)) ^ (k - j) := by gcongr
      _ = C_W * M * ((K * (N : ℝ)) ^ j * (K * (N : ℝ)) ^ (k - j)) *
            (1 / 2 : ℝ) ^ j := by rw [mul_pow]; ring
      _ = C_W * M * (K * (N : ℝ)) ^ k * (1 / 2 : ℝ) ^ j := by rw [← hpow_split]
  have hsum_two : ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have heq : ((1 / 2 : ℝ) ^ (k + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (k + 1) := by ring
    linarith
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc _ ≤ C_W * M * (K * (N : ℝ)) ^ k * 2 :=
        hgeo.trans (mul_le_mul_of_nonneg_left hsum_two (by positivity))
    _ = 2 * C_W * M * (K * (N : ℝ)) ^ k := by ring

/-- Morrey–Nirenberg concentric-ball $L^2$-Gevrey-1 estimate for smooth solutions of
`-Δ g + W * g = F` when `W` and `F` satisfy local Cauchy bounds on `ball x₀ (2 * r₀)`. -/
private lemma exists_lpNorm_listDeriv_le_factorial {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {x₀ : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsub : closedBall x₀ (2 * r₀) ⊆ U)
    {W F g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : ContDiffOn ℝ ∞ W U) (hF : ContDiffOn ℝ ∞ F U) (hg : ContDiffOn ℝ ∞ g U)
    (hEq : ∀ x ∈ U, -Δ g x + W x * g x = F x)
    {C_W C_F B : ℝ} (hCW : 0 ≤ C_W) (hCF : 0 ≤ C_F) (hB : 1 ≤ B)
    (hWb : ∀ k, ∀ x ∈ ball x₀ (2 * r₀),
      ‖iteratedFDeriv ℝ k W x‖ ≤ C_W * B ^ k * (k.factorial : ℝ))
    (hFb : ∀ k, ∀ x ∈ ball x₀ (2 * r₀),
      ‖iteratedFDeriv ℝ k F x‖ ≤ C_F * B ^ k * (k.factorial : ℝ)) :
    ∃ M A : ℝ, 0 ≤ M ∧ 1 ≤ A ∧ ∀ l : List (Fin n),
      lpNorm (listDeriv g l) 2 (volume.restrict (ball x₀ r₀)) ≤
        M * A ^ l.length * (l.length.factorial : ℝ) := by
  obtain ⟨C₀, hC₀, hH2⟩ := exists_setIntegral_hessian_sq_le_laplacian n
  let Vvol : ℝ := Real.sqrt (volume.real (ball x₀ (2 * r₀)))
  let M₀ : ℝ := max (lpNorm g 2 (volume.restrict (ball x₀ (2 * r₀)))) (C_F * Vvol)
  let M1 : ℝ := ∑ i : Fin n, lpNorm (listDeriv g [i]) 2 (volume.restrict (ball x₀ (2 * r₀)))
  let M : ℝ := max (max M₀ M1) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₀_le : M₀ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM1_le : ∀ i : Fin n, lpNorm (listDeriv g [i]) 2 (volume.restrict (ball x₀ (2 * r₀))) ≤ M :=
    fun i ↦ (Finset.single_le_sum (f := fun j : Fin n ↦
      lpNorm (listDeriv g [j]) 2 (volume.restrict (ball x₀ (2 * r₀))))
      (fun _ _ ↦ lpNorm_nonneg) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  let C_s : ℝ := Real.sqrt C₀
  let K : ℝ := max (2 * B) (max (Real.sqrt (C_s * (1 + 2 * C_W + 1 / (4 * r₀ ^ 2)))) 1)
  have hK_ge1 : 1 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK_2B : 2 * B ≤ K := le_max_left _ _
  have hK_sq : C_s * (1 + 2 * C_W + 1 / (4 * r₀ ^ 2)) ≤ K ^ 2 := by
    have hle : Real.sqrt (C_s * (1 + 2 * C_W + 1 / (4 * r₀ ^ 2))) ≤ K :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hMain : ∀ (N : ℕ), 1 ≤ N → ∀ (m : ℕ), m ≤ N → ∀ (l : List (Fin n)), l.length = m →
      lpNorm (listDeriv g l) 2 (volume.restrict (ball x₀ (2 * r₀ - (m : ℝ) * (r₀ / (N : ℝ))))) ≤
        M * (K * (N : ℝ)) ^ m := by
    intro N hN m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmN l hl
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
      have hKN_ge1 : 1 ≤ K * (N : ℝ) := by nlinarith
      let ρ : ℝ := r₀ / (N : ℝ)
      have hρ_pos : 0 < ρ := div_pos hr₀ hN_pos
      match l with
      | [] =>
          simp only [List.length_nil] at hl; subst hl
          simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, mul_one, listDeriv]
          exact (le_max_left _ _).trans hM₀_le
      | [i] =>
          simp only [List.length_singleton] at hl; subst hl
          simp only [Nat.cast_one, one_mul, pow_one]
          exact (lpNorm_two_ball_mono (by linarith)
            ((listDeriv_contDiffOn hU hg [i]).continuousOn.mono hsub)).trans
            ((hM1_le i).trans (le_mul_of_one_le_right hM_pos.le hKN_ge1))
      | i :: j :: l' =>
          have hm_eq : m = l'.length + 2 := by simpa using hl.symm
          let k := l'.length
          have hk_lt : k < m := by omega
          have hk_leN : k ≤ N := by omega
          let R_m : ℝ := 2 * r₀ - (m : ℝ) * ρ
          have hR_m_pos : 0 < R_m := by
            have : (m : ℝ) * ρ ≤ r₀ := by
              rw [show ρ = r₀ / (N : ℝ) from rfl, mul_div_assoc', div_le_iff₀ hN_pos]
              have : (m : ℝ) ≤ N := Nat.cast_le.mpr hmN
              nlinarith
            linarith
          have hR_k_eq : R_m + 2 * ρ = 2 * r₀ - (k : ℝ) * ρ := by
            simp only [R_m, hm_eq, Nat.cast_add, Nat.cast_ofNat]; ring
          have hR_k_le : R_m + 2 * ρ ≤ 2 * r₀ := by
            rw [hR_k_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
          have hsub_k : closedBall x₀ (R_m + 2 * ρ) ⊆ U :=
            (closedBall_subset_closedBall hR_k_le).trans hsub
          have hsub_m : closedBall x₀ R_m ⊆ U :=
            (closedBall_subset_closedBall (by linarith : R_m ≤ 2 * r₀)).trans hsub
          have hH2_l' := hH2 x₀ hR_m_pos (by linarith : 0 < 2 * ρ) hU hsub_k
            (listDeriv_contDiffOn hU hg l')
          have hsingle : ∫ x in ball x₀ R_m, (listDeriv g (i :: j :: l') x) ^ 2 ≤
              ∫ x in ball x₀ R_m, ∑ i' : Fin n, ∑ j' : Fin n,
                (fderiv ℝ (fun y ↦ fderiv ℝ (listDeriv g l') y
                  (EuclideanSpace.basisFun (Fin n) ℝ j')) x
                  (EuclideanSpace.basisFun (Fin n) ℝ i')) ^ 2 := by
            refine setIntegral_mono_on
              ((((listDeriv_contDiffOn hU hg (i :: j :: l')).continuousOn.pow 2).mono
                hsub_m).integrableOn_compact (isCompact_closedBall x₀ R_m) |>.mono_set
                ball_subset_closedBall)
              (integrable_finsetSum _ fun i' _ ↦ integrable_finsetSum _ fun j' _ ↦
                (((listDeriv_contDiffOn hU hg (i' :: j' :: l')).continuousOn.pow 2).mono
                  hsub_m).integrableOn_compact (isCompact_closedBall x₀ R_m) |>.mono_set
                ball_subset_closedBall)
              measurableSet_ball fun x _ ↦
                (Finset.single_le_sum (f := fun j' : Fin n ↦ (listDeriv g (i :: j' :: l') x) ^ 2)
                  (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
                (Finset.single_le_sum (f := fun i' : Fin n ↦
                  ∑ j' : Fin n, (listDeriv g (i' :: j' :: l') x) ^ 2)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
          have hL2_step : lpNorm (listDeriv g (i :: j :: l')) 2 (volume.restrict (ball x₀ R_m)) ≤
              C_s * (lpNorm (Δ (listDeriv g l')) 2 (volume.restrict (ball x₀ (R_m + 2 * ρ))) +
                (2 * ρ)⁻¹ ^ 2 * lpNorm (listDeriv g l') 2
                  (volume.restrict (ball x₀ (R_m + 2 * ρ)))) := by
            rw [lpNorm_two_ball_eq_sqrt ((listDeriv_contDiffOn hU hg _).continuousOn.mono hsub_m),
              lpNorm_two_ball_eq_sqrt
                ((((listDeriv_contDiffOn hU hg l').of_le (by simp)).continuousOn_laplacian
                  hU).mono hsub_k),
              lpNorm_two_ball_eq_sqrt ((listDeriv_contDiffOn hU hg l').continuousOn.mono hsub_k)]
            have h1 := Real.sqrt_le_sqrt (hsingle.trans hH2_l')
            rw [Real.sqrt_mul hC₀] at h1
            refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
            refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
            rw [add_sq, mul_pow, ← pow_mul, show (2 * 2 : ℕ) = 4 by norm_num,
              Real.sq_sqrt (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _),
              Real.sq_sqrt (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)]
            have ha := Real.sqrt_nonneg (∫ x in ball x₀ (R_m + 2 * ρ), (Δ (listDeriv g l') x) ^ 2)
            have hb := Real.sqrt_nonneg (∫ x in ball x₀ (R_m + 2 * ρ), (listDeriv g l' x) ^ 2)
            have hc : 0 ≤ (2 * ρ)⁻¹ ^ 2 := by positivity
            nlinarith [mul_nonneg (mul_nonneg ha hc) hb]
          have hΔ_eq_on : EqOn (Δ (listDeriv g l'))
              (fun x ↦ listDeriv (fun y ↦ W y * g y) l' x - listDeriv F l' x) U := fun x hx ↦ by
            rw [laplacian_listDeriv hU hg l' hx]
            have hΔg : EqOn (Δ g) (fun y ↦ W y * g y - F y) U := fun y hy ↦ by linarith [hEq y hy]
            rw [listDeriv_congr_open hU hΔg l' hx, listDeriv_sub hU (hW.mul hg) hF l' hx]
          have hΔ_bound : lpNorm (Δ (listDeriv g l')) 2 (volume.restrict (ball x₀ (R_m + 2 * ρ))) ≤
              lpNorm (listDeriv (fun y ↦ W y * g y) l') 2
                (volume.restrict (ball x₀ (R_m + 2 * ρ))) +
              lpNorm (listDeriv F l') 2 (volume.restrict (ball x₀ (R_m + 2 * ρ))) := by
            have hce : lpNorm (Δ (listDeriv g l')) 2 (volume.restrict (ball x₀ (R_m + 2 * ρ))) =
                lpNorm (listDeriv (fun y ↦ W y * g y) l' - listDeriv F l') 2
                  (volume.restrict (ball x₀ (R_m + 2 * ρ))) := by
              rw [← toReal_eLpNorm, ← toReal_eLpNorm]
              refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
              filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
              exact hΔ_eq_on (hsub_k (ball_subset_closedBall hx))
            rw [hce]
            exact lpNorm_sub_le (memLp_two_ball_of_continuousOn
              ((listDeriv_contDiffOn hU (hW.mul hg) l').continuousOn.mono hsub_k)) (by norm_num)
          have hF_L2 : lpNorm (listDeriv F l') 2 (volume.restrict (ball x₀ (R_m + 2 * ρ))) ≤
              M * (K * (N : ℝ)) ^ k := by
            have hFb' : ∀ᵐ x ∂volume.restrict (ball x₀ (R_m + 2 * ρ)),
                ‖listDeriv F l' x‖ ≤ (C_F * B ^ k * (k.factorial : ℝ)) * ‖(1 : ℝ)‖ := by
              filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
              rw [Real.norm_eq_abs, norm_one, mul_one]
              exact (norm_listDeriv_le hU hF l' (hsub_k (ball_subset_closedBall hx))).trans
                (hFb k x (ball_subset_ball hR_k_le hx))
            have h1 := lpNorm_le_mul_lpNorm_of_ae_le_mul
              (memLp_two_ball_of_continuousOn
                ((listDeriv_contDiffOn hU hF l').continuousOn.mono hsub_k)).aestronglyMeasurable
              (memLp_two_ball_of_continuousOn (f := fun _ ↦ (1 : ℝ)) continuousOn_const) hFb'
            have h1_val : lpNorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) 2
                (volume.restrict (ball x₀ (R_m + 2 * ρ))) ≤ Vvol := by
              rw [lpNorm_two_ball_eq_sqrt continuousOn_const]
              simp only [one_pow, setIntegral_const, smul_eq_mul, mul_one]
              exact Real.sqrt_le_sqrt
                (measureReal_mono (ball_subset_ball hR_k_le) measure_ball_lt_top.ne)
            have hfact_le : (k.factorial : ℝ) ≤ (N : ℝ) ^ k := by
              exact_mod_cast (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hk_leN k)
            calc lpNorm (listDeriv F l') 2 (volume.restrict (ball x₀ (R_m + 2 * ρ)))
                ≤ (C_F * B ^ k * (k.factorial : ℝ)) * Vvol :=
                  h1.trans (mul_le_mul_of_nonneg_left h1_val (by positivity))
              _ = (C_F * Vvol) * (B ^ k * (k.factorial : ℝ)) := by ring
              _ ≤ M * (K ^ k * (N : ℝ) ^ k) := by
                  gcongr; · exact (le_max_right _ _).trans hM₀_le
                  · linarith
              _ = M * (K * (N : ℝ)) ^ k := by rw [mul_pow]
          have hWg_L2 : lpNorm (listDeriv (fun y ↦ W y * g y) l') 2
              (volume.restrict (ball x₀ (R_m + 2 * ρ))) ≤ 2 * C_W * M * (K * (N : ℝ)) ^ k := by
            rw [hR_k_eq]
            exact lpNorm_listDeriv_mul_step hU hρ_pos hsub hW hg hCW (by linarith) hM_pos.le
              hK_2B hN hk_leN hWb fun p hp ↦ ih p.length (by omega) (by omega) p rfl
          have hg_k : lpNorm (listDeriv g l') 2 (volume.restrict (ball x₀ (R_m + 2 * ρ))) ≤
              M * (K * (N : ℝ)) ^ k := by rw [hR_k_eq]; exact ih k hk_lt hk_leN l' rfl
          have h2ρ_inv : (2 * ρ)⁻¹ ^ 2 = (1 / (4 * r₀ ^ 2)) * (N : ℝ) ^ 2 := by
            simp only [ρ]; field_simp [hr₀.ne', hN_pos.ne']; ring
          have hpow_m : (K * (N : ℝ)) ^ m = (K * (N : ℝ)) ^ k * K ^ 2 * (N : ℝ) ^ 2 := by
            rw [hm_eq, pow_add, mul_pow]; ring
          have hN2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN_ge1
          calc lpNorm (listDeriv g (i :: j :: l')) 2 (volume.restrict (ball x₀ R_m))
              ≤ C_s * ((2 * C_W * M * (K * (N : ℝ)) ^ k + M * (K * (N : ℝ)) ^ k) +
                  ((1 / (4 * r₀ ^ 2)) * (N : ℝ) ^ 2) * (M * (K * (N : ℝ)) ^ k)) := by
                refine hL2_step.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
                rw [h2ρ_inv]
                exact add_le_add (hΔ_bound.trans (add_le_add hWg_L2 hF_L2))
                  (mul_le_mul_of_nonneg_left hg_k (by positivity))
            _ ≤ C_s * (1 + 2 * C_W + 1 / (4 * r₀ ^ 2)) *
                  (M * (K * (N : ℝ)) ^ k * (N : ℝ) ^ 2) := by
                have hpos1 : 0 ≤ M * (K * (N : ℝ)) ^ k := by positivity
                have hpos2 : 0 ≤ C_s * (1 + 2 * C_W) := by positivity
                have hstep1 : C_s * (1 + 2 * C_W) * (M * (K * (N : ℝ)) ^ k) ≤
                    C_s * (1 + 2 * C_W) * (M * (K * (N : ℝ)) ^ k) * (N : ℝ) ^ 2 :=
                  le_mul_of_one_le_right (mul_nonneg hpos2 hpos1) hN2_ge1
                linarith
            _ ≤ K ^ 2 * (M * (K * (N : ℝ)) ^ k * (N : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right hK_sq (by positivity)
            _ = M * (K * (N : ℝ)) ^ m := by rw [hpow_m]; ring
  refine ⟨M, Real.exp 1 * K, hM_pos.le, by
    have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one; nlinarith, fun l ↦ ?_⟩
  cases hlen : l.length with
  | zero =>
      obtain rfl : l = [] := List.eq_nil_of_length_eq_zero hlen
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, listDeriv]
      exact (lpNorm_two_ball_mono (by linarith : r₀ ≤ 2 * r₀)
        (hg.continuousOn.mono hsub)).trans ((le_max_left _ _).trans hM₀_le)
  | succ N' =>
      let N := N' + 1
      have hstep := hMain N (Nat.succ_pos N') N le_rfl l hlen
      have hr_eq : 2 * r₀ - (N : ℝ) * (r₀ / (N : ℝ)) = r₀ := by
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N')
        field_simp [hN0]; ring
      rw [hr_eq] at hstep
      refine hstep.trans ?_
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
      calc M * (K ^ N * (N : ℝ) ^ N)
          ≤ M * (K ^ N * (Real.exp N * (N.factorial : ℝ))) := by
            gcongr; exact pow_self_le_exp_mul_factorial N
        _ = M * (Real.exp N * K ^ N) * (N.factorial : ℝ) := by ring

/-- **Interior real analyticity at a point for smooth Schrödinger/Helmholtz solutions.**
If `g` is smooth on an open set `U ⊆ ℝⁿ`, solves `-Δ g + W * g = F` on `U`, and both the
potential `W` and forcing `F` are real-analytic on `U`, then `g` is real-analytic at every point
`x₀ ∈ U`. -/
theorem analyticAt_of_neg_laplacian_add_mul_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {W F g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : AnalyticOnNhd ℝ W U) (hF : AnalyticOnNhd ℝ F U) (hg : ContDiffOn ℝ ∞ g U)
    (hEq : ∀ x ∈ U, -Δ g x + W x * g x = F x)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U) :
    AnalyticAt ℝ g x₀ := by
  obtain ⟨rW, hrW, C_W, hCW, B_W, hBW, hWb⟩ :=
    exists_norm_iteratedFDeriv_le_factorial_of_analyticAt (hW x₀ hx₀)
  obtain ⟨rF, hrF, C_F, hCF, B_F, hBF, hFb⟩ :=
    exists_norm_iteratedFDeriv_le_factorial_of_analyticAt (hF x₀ hx₀)
  obtain ⟨rU, hrU, hUball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let r₀ : ℝ := min (min rW rF) (rU / 3) / 2
  have hr₀ : 0 < r₀ := by positivity
  have h2r_W : 2 * r₀ ≤ rW := by
    simp only [r₀]; linarith [min_le_left (min rW rF) (rU / 3), min_le_left rW rF]
  have h2r_F : 2 * r₀ ≤ rF := by
    simp only [r₀]; linarith [min_le_left (min rW rF) (rU / 3), min_le_right rW rF]
  have h2r_U : closedBall x₀ (2 * r₀) ⊆ U :=
    (closedBall_subset_ball (by simp only [r₀]; linarith [min_le_right (min rW rF) (rU / 3)])).trans
      hUball
  have hr_U : closedBall x₀ r₀ ⊆ U := (closedBall_subset_closedBall (by linarith)).trans h2r_U
  let B : ℝ := max B_W B_F
  obtain ⟨M, A, hM, hA, hL2⟩ := exists_lpNorm_listDeriv_le_factorial hU hr₀ h2r_U
    (hW.contDiffOn hU.uniqueDiffOn) (hF.contDiffOn hU.uniqueDiffOn) hg hEq hCW hCF (B := B)
    (hBW.trans (le_max_left _ _))
    (fun k x hx ↦ (hWb k x (ball_subset_ball h2r_W hx)).trans (by gcongr; exact le_max_left _ _))
    (fun k x hx ↦ (hFb k x (ball_subset_ball h2r_F hx)).trans (by gcongr; exact le_max_right _ _))
  obtain ⟨C_sob, hC_sob, hSob⟩ := exists_abs_le_sum_lpNorm_iteratedFDeriv x₀ hr₀
  let C_fin : ℝ := C_sob * (n + 2 : ℝ) * ((2 * ((n : ℝ) + 1) * A) ^ (n + 1) *
    ((n + 1).factorial : ℝ)) * M
  let A' : ℝ := max (2 * ((n : ℝ) + 1) * A) 1
  refine analyticAt_of_norm_iteratedFDeriv_le_factorial (r₀ := r₀ / 2) (half_pos hr₀)
    (M := C_fin) (A := A') (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (hg.mono ((ball_subset_ball (by linarith : r₀ / 2 ≤ r₀)).trans
      (ball_subset_closedBall.trans hr_U))) fun k x hx ↦ ?_
  have hxU : x ∈ U := hr_U (ball_subset_closedBall (ball_subset_ball (by linarith) hx))
  refine (norm_iteratedFDeriv_le_sum_listDeriv hU hg k hxU).trans ?_
  have hpt : ∀ α : Fin k → Fin n, |listDeriv g (List.ofFn α) x| ≤
      C_fin * (2 * A) ^ k * (k.factorial : ℝ) := fun α ↦ by
    refine (hSob hU hr_U (listDeriv_contDiffOn hU hg (List.ofFn α)) x hx).trans ?_
    have hterm : ∀ j ∈ Finset.range (n + 2),
        lpNorm (iteratedFDeriv ℝ j (listDeriv g (List.ofFn α))) 2 (volume.restrict (ball x₀ r₀)) ≤
          ((2 * ((n : ℝ) + 1) * A) ^ (n + 1) * ((n + 1).factorial : ℝ)) * M *
            (2 * A) ^ k * (k.factorial : ℝ) := fun j hj ↦ by
      have hj_le : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpw : ∀ᵐ y ∂volume.restrict (ball x₀ r₀),
          ‖iteratedFDeriv ℝ j (listDeriv g (List.ofFn α)) y‖ ≤
            ∑ β : Fin j → Fin n, |listDeriv g (List.ofFn β ++ List.ofFn α) y| := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        have h1 := norm_iteratedFDeriv_le_sum_listDeriv hU
          (listDeriv_contDiffOn hU hg (List.ofFn α)) j (hr_U (ball_subset_closedBall hy))
        simpa only [← listDeriv_append] using h1
      have hMem_lhs : MemLp (iteratedFDeriv ℝ j (listDeriv g (List.ofFn α))) 2
          (volume.restrict (ball x₀ r₀)) := memLp_two_ball_of_continuousOn
        ((ContinuousOn.continuousOn_iteratedFDeriv (listDeriv_contDiffOn hU hg (List.ofFn α)) hU
          (by simp)).mono hr_U)
      have hMem_sum : MemLp (fun y ↦ ∑ β : Fin j → Fin n,
          |listDeriv g (List.ofFn β ++ List.ofFn α) y|) 2 (volume.restrict (ball x₀ r₀)) :=
        memLp_two_ball_of_continuousOn (continuousOn_finsetSum _ fun β _ ↦
          ((listDeriv_contDiffOn hU hg _).continuousOn.mono hr_U).abs)
      have h1 : lpNorm (iteratedFDeriv ℝ j (listDeriv g (List.ofFn α))) 2
            (volume.restrict (ball x₀ r₀)) ≤
          lpNorm (fun y ↦ ∑ β : Fin j → Fin n, |listDeriv g (List.ofFn β ++ List.ofFn α) y|)
            2 (volume.restrict (ball x₀ r₀)) := by
        rw [← toReal_eLpNorm, ← toReal_eLpNorm]
        exact ENNReal.toReal_mono hMem_sum.eLpNorm_ne_top
          (eLpNorm_mono_ae hMem_lhs.aestronglyMeasurable (hpw.mono fun y hy ↦ by
            simpa only [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] using hy))
      have h2 := lpNorm_sum_le (s := Finset.univ)
        (f := fun (β : Fin j → Fin n) y ↦ |listDeriv g (List.ofFn β ++ List.ofFn α) y|)
        (p := 2) (μ := volume.restrict (ball x₀ r₀))
        (fun β _ ↦ (memLp_two_ball_of_continuousOn
          ((listDeriv_contDiffOn hU hg _).continuousOn.mono hr_U)).abs) (by norm_num)
      have h2' : lpNorm (fun y ↦ ∑ β : Fin j → Fin n,
            |listDeriv g (List.ofFn β ++ List.ofFn α) y|) 2 (volume.restrict (ball x₀ r₀)) ≤
          ∑ β : Fin j → Fin n, lpNorm (fun y ↦ |listDeriv g (List.ofFn β ++ List.ofFn α) y|) 2
            (volume.restrict (ball x₀ r₀)) := by
        have heq : (fun y ↦ ∑ β : Fin j → Fin n, |listDeriv g (List.ofFn β ++ List.ofFn α) y|) =
            ∑ β : Fin j → Fin n, fun y ↦ |listDeriv g (List.ofFn β ++ List.ofFn α) y| := by
          ext y; simp
        rwa [heq]
      refine (h1.trans h2').trans ?_
      have hfac : ((j + k).factorial : ℝ) ≤
          (2 : ℝ) ^ (j + k) * (j.factorial : ℝ) * (k.factorial : ℝ) := by
        have heq := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j k)
        rw [Nat.add_sub_cancel_left] at heq
        exact_mod_cast (by
          rw [← heq]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)) :
          (j + k).factorial ≤ 2 ^ (j + k) * j.factorial * k.factorial)
      have hβ_le : ∀ β : Fin j → Fin n,
          lpNorm (fun y ↦ |listDeriv g (List.ofFn β ++ List.ofFn α) y|) 2
              (volume.restrict (ball x₀ r₀)) ≤
            M * (2 * A) ^ j * (j.factorial : ℝ) * ((2 * A) ^ k * (k.factorial : ℝ)) := fun β ↦ by
        rw [lpNorm_fun_abs (memLp_two_ball_of_continuousOn
          ((listDeriv_contDiffOn hU hg _).continuousOn.mono hr_U)).aestronglyMeasurable]
        have hlen : (List.ofFn β ++ List.ofFn α).length = j + k := by simp
        calc lpNorm (listDeriv g (List.ofFn β ++ List.ofFn α)) 2 (volume.restrict (ball x₀ r₀))
            ≤ M * A ^ (j + k) * ((j + k).factorial : ℝ) := by
              simpa only [hlen] using hL2 (List.ofFn β ++ List.ofFn α)
          _ ≤ M * A ^ (j + k) * ((2 : ℝ) ^ (j + k) * (j.factorial : ℝ) * (k.factorial : ℝ)) := by
              gcongr
          _ = M * (2 * A) ^ j * (j.factorial : ℝ) * ((2 * A) ^ k * (k.factorial : ℝ)) := by
              rw [mul_pow, pow_add, pow_add]; ring
      calc ∑ β : Fin j → Fin n, lpNorm (fun y ↦ |listDeriv g (List.ofFn β ++ List.ofFn α) y|) 2
              (volume.restrict (ball x₀ r₀))
          ≤ ∑ _β : Fin j → Fin n,
              (M * (2 * A) ^ j * (j.factorial : ℝ) * ((2 * A) ^ k * (k.factorial : ℝ))) :=
            Finset.sum_le_sum fun β _ ↦ hβ_le β
        _ = (n : ℝ) ^ j * (M * (2 * A) ^ j * (j.factorial : ℝ) *
              ((2 * A) ^ k * (k.factorial : ℝ))) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin]
        _ ≤ ((n : ℝ) + 1) ^ j * (M * (2 * A) ^ j * (j.factorial : ℝ) *
              ((2 * A) ^ k * (k.factorial : ℝ))) := by gcongr; linarith
        _ = ((2 * ((n : ℝ) + 1) * A) ^ j * (j.factorial : ℝ)) * M *
              (2 * A) ^ k * (k.factorial : ℝ) := by
            rw [show (2 * ((n : ℝ) + 1) * A) ^ j = ((n : ℝ) + 1) ^ j * (2 * A) ^ j by
              rw [← mul_pow]; ring_nf]
            ring
        _ ≤ ((2 * ((n : ℝ) + 1) * A) ^ (n + 1) * ((n + 1).factorial : ℝ)) * M *
              (2 * A) ^ k * (k.factorial : ℝ) := by
            have hbase : 1 ≤ 2 * ((n : ℝ) + 1) * A := by nlinarith
            have hfac_le : (j.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
              exact_mod_cast Nat.factorial_le hj_le
            gcongr
    calc C_sob * ∑ j ∈ Finset.range (n + 2),
            lpNorm (iteratedFDeriv ℝ j (listDeriv g (List.ofFn α))) 2 (volume.restrict (ball x₀ r₀))
        ≤ C_sob * ∑ _j ∈ Finset.range (n + 2),
            (((2 * ((n : ℝ) + 1) * A) ^ (n + 1) * ((n + 1).factorial : ℝ)) * M *
              (2 * A) ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hC_sob
      _ = C_fin * (2 * A) ^ k * (k.factorial : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, C_fin]; ring
  calc ∑ α : Fin k → Fin n, |listDeriv g (List.ofFn α) x|
      ≤ ∑ _α : Fin k → Fin n, (C_fin * (2 * A) ^ k * (k.factorial : ℝ)) :=
        Finset.sum_le_sum fun α _ ↦ hpt α
    _ = (n : ℝ) ^ k * (C_fin * (2 * A) ^ k * (k.factorial : ℝ)) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin]
    _ ≤ ((n : ℝ) + 1) ^ k * (C_fin * (2 * A) ^ k * (k.factorial : ℝ)) := by gcongr; linarith
    _ = C_fin * (2 * ((n : ℝ) + 1) * A) ^ k * (k.factorial : ℝ) := by
        rw [show (2 * ((n : ℝ) + 1) * A) ^ k = ((n : ℝ) + 1) ^ k * (2 * A) ^ k by
          rw [← mul_pow]; ring_nf]
        ring
    _ ≤ C_fin * A' ^ k * (k.factorial : ℝ) := by gcongr; exact le_max_left _ _

/-- **Interior real analyticity on an open set for smooth Schrödinger/Helmholtz solutions.**
Every smooth solution `g` of `-Δ g + W * g = F` on an open set `U ⊆ ℝⁿ` with real-analytic
potential `W` and forcing `F` is real-analytic on `U`. -/
theorem analyticOnNhd_of_neg_laplacian_add_mul_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {W F g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : AnalyticOnNhd ℝ W U) (hF : AnalyticOnNhd ℝ F U) (hg : ContDiffOn ℝ ∞ g U)
    (hEq : ∀ x ∈ U, -Δ g x + W x * g x = F x) :
    AnalyticOnNhd ℝ g U := fun _ hx ↦
  analyticAt_of_neg_laplacian_add_mul_eq hU hW hF hg hEq hx

end MorreyNirenberg

/-! ### Section 4: Weak $H^1$ Solutions and Concrete Witnesses -/

section WeakSolutionsAndWitnesses

private lemma divMatrixGradient_one_eq_laplacian {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiffOn ℝ ∞ g U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    divMatrixGradient (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) g x = Δ g x := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  rw [divMatrixGradient_def, laplacian_eq_sum_fderiv_fderiv_apply e
    (((hg.fderiv_of_isOpen hU (m := 1) (by simp)).differentiableOn one_ne_zero x
      hx).differentiableAt (hU.mem_nhds hx))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : (fun y ↦ matrixBilinearForm (1 : Matrix (Fin n) (Fin n) ℝ) (e i) (∇ g y)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ g y (e i) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, fun y _ ↦ ?_⟩
    dsimp only
    rw [matrixBilinearForm_one_apply, ← inner_gradient_left (f := g) (x := y) (y := e i),
      EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℝ)]
    simp
  have hd : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g y (e i)) x :=
    (((hg.fderiv_of_isOpen hU (m := 1) (by simp)).clm_apply
      contDiffOn_const).differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  rw [hev.lineDeriv_eq, hd.lineDeriv_eq_fderiv]

/-- **Interior real analyticity for weak $H^1$ Schrödinger/Helmholtz solutions (test-function
formulation).** Let `Ω ⊆ ℝⁿ` be open, let `W` and `F` be real-analytic on `Ω`, and let
`u ∈ H¹(Ω)` solve `-Δ u + W u = F` weakly against all test functions `φ ∈ 𝓓(Ω, ℝ)`:
`energyFormH1 (fun _ ↦ 1) 0 W u (ofTestFunctionₗ φ) = ∫ x in Ω, F x * φ x`.
Then `u` agrees almost everywhere on `Ω` with a real-analytic function `g : ℝⁿ → ℝ` satisfying
`-Δ g + W * g = F` pointwise on `Ω`. -/
theorem exists_analyticOnNhd_ae_eq_of_forall_energyFormH1_ofTestFunctionₗ {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {W F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : AnalyticOnNhd ℝ W Omega) (hF : AnalyticOnNhd ℝ F Omega)
    {u : W1p volume Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 W u
          (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in Omega, F x * φ x) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      AnalyticOnNhd ℝ g Omega ∧
      (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Omega : Set _)] g ∧
      ∀ x ∈ Omega, -Δ g x + W x * g x = F x := by
  have hW_cd : ContDiffOn ℝ ∞ W Omega := hW.contDiffOn Omega.isOpen.uniqueDiffOn
  have hF_cd : ContDiffOn ℝ ∞ F Omega := hF.contDiffOn Omega.isOpen.uniqueDiffOn
  -- Move the mass term `W * u * φ` to the right-hand side.
  have hu0 : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 u
          (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in Omega, (F x - W x * W1p.value u x) * φ x := fun φ ↦ by
    let v := W1p.ofTestFunctionₗ volume Omega 2 φ
    have hv_ae : (W1p.value v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
        φ := W1p.value_ofTestFunctionₗ_ae (p := 2) φ
    have hWφ_lp : MemLp (fun x ↦ W x * φ x) 2 (volume.restrict (Omega : Set _)) := by
      have hK : IsCompact (tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)) := φ.hasCompactSupport
      have hcont : ContinuousOn (fun x ↦ W x * φ x) (tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
        (hW_cd.continuousOn.mono φ.tsupport_subset).mul φ.contDiff.continuous.continuousOn
      have hsub : ∀ x ∉ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ), W x * φ x = 0 := fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
      have hfin : IsFiniteMeasure ((volume.restrict (Omega : Set _)).restrict
          (tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ))) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact (Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top⟩
      refine MemLp.mono' ((memLp_indicator_iff_restrict
        hK.isClosed.measurableSet.nullMeasurableSet).mpr
        (memLp_const C (μ := (volume.restrict (Omega : Set _)).restrict
          (tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ))) (p := 2)))
        ((hW_cd.continuousOn.mul φ.contDiff.continuous.continuousOn).aestronglyMeasurable
          Omega.isOpen.measurableSet) ?_
      filter_upwards with x
      by_cases hx : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)
      · rw [indicator_of_mem hx]; exact hC x hx
      · rw [indicator_of_notMem hx, hsub x hx, norm_zero]
    have hWuφ_int : Integrable (fun x ↦ W x * W1p.value u x * φ x)
        (volume.restrict (Omega : Set _)) := by
      have h1 := (Lp.memLp (W1p.value u)).integrable_mul hWφ_lp
      refine h1.congr (.of_forall fun x ↦ ?_)
      simp only [Pi.mul_apply]; ring
    have hFφ_int : Integrable (fun x ↦ F x * φ x) (volume.restrict (Omega : Set _)) := by
      have hloc := hF_cd.continuousOn.locallyIntegrableOn (μ := volume) Omega.isOpen.measurableSet
      have hi := φ.integrable_smul hloc
      exact hi.integrableOn.congr_fun (fun x _ ↦ by simp [smul_eq_mul, mul_comm])
        Omega.isOpen.measurableSet
    have h0_int : Integrable (fun x ↦ energyIntegrand (1 : Matrix (Fin n) (Fin n) ℝ) 0 0
        (jetField u x) (jetField v x)) (volume.restrict (Omega : Set _)) := by
      have h := L2.integrable_inner (𝕜 := ℝ) (W1p.gradient u) (W1p.gradient v)
      refine h.congr (.of_forall fun x ↦ ?_)
      simp [jetField_apply, EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℝ)]
    have hmass_ae : (fun x ↦ energyIntegrand (1 : Matrix (Fin n) (Fin n) ℝ) 0 (W x)
        (jetField u x) (jetField v x)) =ᵐ[volume.restrict (Omega : Set _)]
        fun x ↦ energyIntegrand (1 : Matrix (Fin n) (Fin n) ℝ) 0 0
          (jetField u x) (jetField v x) + W x * W1p.value u x * φ x := by
      filter_upwards [hv_ae] with x hx
      simp [massForm_apply, jetField_apply, hx]
    have hsplit : energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 W u v =
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 u v +
          ∫ x in Omega, W x * W1p.value u x * φ x := by
      simp only [energyFormH1_def, Pi.zero_apply]
      rw [integral_congr_ae hmass_ae, integral_add h0_int hWuφ_int]
    have hsub_int : ∫ x in Omega, (F x - W x * W1p.value u x) * φ x =
        (∫ x in Omega, F x * φ x) - ∫ x in Omega, W x * W1p.value u x * φ x := by
      rw [← integral_sub hFφ_int hWuφ_int]
      exact integral_congr_ae (.of_forall fun x ↦ by ring)
    linarith [hu φ]
  -- Local Sobolev bootstrap `u ∈ H^m_loc(Ω)` for every `m` to obtain a smooth representative `g`.
  have hsmooth : ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ g Omega ∧
      (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Omega : Set _)] g := by
    refine exists_contDiffOn_ae_eq_of_locally fun x₀ hx₀ ↦ ?_
    obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds hx₀)
    have hboot : ∀ m : ℕ, ∀ r : ℝ, 0 < r → r < R →
        ∃ U : Wkp volume ⟨ball x₀ r, isOpen_ball⟩ 2 m,
          (Wkp.value m U : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (ball x₀ r)]
            W1p.value u := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro r hr hrR
        let B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ r, isOpen_ball⟩
        have hBΩ : B ≤ Omega := fun y hy ↦
          hRΩ (ball_subset_closedBall (ball_subset_ball hrR.le hy))
        match m with
        | 0 =>
            refine ⟨W1p.value (W1p.restrictL hBΩ u), ?_⟩
            rw [Wkp.value_zero]; exact W1p.value_restrictL_ae hBΩ u
        | 1 =>
            let U₁ : Wkp volume B 2 1 := W1p.restrictL hBΩ u
            refine ⟨U₁, ?_⟩
            rw [Wkp.value_one U₁]; exact W1p.value_restrictL_ae hBΩ u
        | k + 2 =>
            let r' : ℝ := (r + R) / 2
            have hr'_pos : 0 < r' := by simp only [r']; linarith
            have hr_lt : r < r' := by simp only [r']; linarith
            have hr'_lt : r' < R := by simp only [r']; linarith
            let B' : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ r', isOpen_ball⟩
            have hB'Ω : B' ≤ Omega := fun y hy ↦
              hRΩ (ball_subset_closedBall (ball_subset_ball hr'_lt.le hy))
            have hclB' : closure (B' : Set (EuclideanSpace ℝ (Fin n))) ⊆ Omega :=
              closure_ball_subset_closedBall.trans
                ((closedBall_subset_closedBall hr'_lt.le).trans hRΩ)
            have hcpB' : IsCompact (closure (B' : Set (EuclideanSpace ℝ (Fin n)))) :=
              (isCompact_closedBall x₀ r').of_isClosed_subset isClosed_closure
                closure_ball_subset_closedBall
            obtain ⟨Uk, hUk⟩ := ih k (by omega) r' hr'_pos hr'_lt
            obtain ⟨WUk, hWUk⟩ := Wkp.exists_value_ae_eq_mul_of_contDiffOn
              Omega.isOpen.uniqueDiffOn hcpB' hclB' k hW_cd Uk
            obtain ⟨Fk, hFk⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
              (Omega := B') (p := 2) k Omega.isOpen (hF_cd.of_le (by simp))
              (isCompact_closedBall x₀ r') ball_subset_closedBall
              ((closedBall_subset_closedBall hr'_lt.le).trans hRΩ)
            let RHS : Wkp volume B' 2 k := Fk - WUk
            have hRHS_ae : (Wkp.value k RHS : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
                volume.restrict (B' : Set _)] fun y ↦ F y - W y * W1p.value u y := by
              have hval : (Wkp.value k RHS : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
                  volume.restrict (B' : Set _)]
                  fun y ↦ Wkp.value k Fk y - Wkp.value k WUk y := by
                have hsubL : Wkp.value k RHS = Wkp.value k Fk - Wkp.value k WUk := by
                  simp only [RHS, ← Wkp.valueL_apply, map_sub]
                rw [hsubL]
                exact Lp.coeFn_sub (Wkp.value k Fk) (Wkp.value k WUk)
              filter_upwards [hval, hFk, hWUk, hUk] with y hy1 hy2 hy3 hy4
              rw [hy1, hy2, hy3, hy4]
            have hRHS_mem : MemLp (fun y ↦ F y - W y * W1p.value u y) 2
                (volume.restrict (B' : Set _)) :=
              (Lp.memLp (Wkp.value k RHS)).ae_eq hRHS_ae
            have huB' : ∀ v : W1p0 volume B' 2,
                energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
                    (W1p.restrictL hB'Ω u) (v : W1p volume B' 2) =
                  ∫ y in B', Wkp.value k RHS y * W1p.value (v : W1p volume B' 2) y := fun v ↦ by
              have hfinB' :
                  IsFiniteMeasure (volume.restrict (B' : Set (EuclideanSpace ℝ (Fin n)))) := ⟨by
                rw [Measure.restrict_apply_univ]
                exact measure_ball_lt_top (x := x₀) (r := r')⟩
              rw [forall_energyFormH1_restrictL_eq_setIntegral hB'Ω (memLp_const _) hu0 hRHS_mem v]
              refine integral_congr_ae ?_
              filter_upwards [hRHS_ae] with y hy; rw [hy]
            have hB_cl : closure (B : Set (EuclideanSpace ℝ (Fin n))) ⊆ B' :=
              closure_ball_subset_closedBall.trans (closedBall_subset_ball hr_lt)
            have hB_cp : IsCompact (closure (B : Set (EuclideanSpace ℝ (Fin n)))) :=
              (isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure
                closure_ball_subset_closedBall
            have hA : ∀ ξ : EuclideanSpace ℝ (Fin n),
                (1 : ℝ) * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec 1 ξ) := fun ξ ↦ by
              rw [one_mul, EuclideanSpace.norm_sq_eq]
              simp [dotProduct, sq]
            obtain ⟨U, hU⟩ := UniformlyEllipticOn.exists_value_eq_value_restrictL
              (A := (1 : Matrix (Fin n) (Fin n) ℝ)) zero_lt_one hA contDiffOn_const
              contDiffOn_const k huB' hB_cp hB_cl
            refine ⟨U, ?_⟩
            rw [hU]
            exact (W1p.value_restrictL_ae _ _).trans (ae_restrict_of_ae_restrict_of_subset
              (subset_closure.trans hB_cl) (W1p.value_restrictL_ae hB'Ω u))
    let B₀ : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ (R / 2), isOpen_ball⟩
    obtain ⟨g, hg, hug⟩ := exists_contDiffOn_ae_eq_of_forall_wkp (Omega := B₀) fun m ↦
      hboot m (R / 2) (half_pos hR) (half_lt_self hR)
    exact ⟨B₀, isOpen_ball.mem_nhds (mem_ball_self (half_pos hR)), g, hg, hug⟩
  obtain ⟨g, hg, hug⟩ := hsmooth
  have hu0_g : ∀ φ : 𝓓(Omega, ℝ),
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 u
          (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in Omega, (F x - W x * g x) * φ x := fun φ ↦ by
    rw [hu0 φ]
    refine integral_congr_ae ?_
    filter_upwards [hug] with x hx; rw [hx]
  have hdiv := divMatrixGradient_eq_neg_of_forall_energyFormH1_eq
    (A := (1 : Matrix (Fin n) (Fin n) ℝ)) (hg.of_le (by simp))
    (hF_cd.continuousOn.sub (hW_cd.continuousOn.mul hg.continuousOn)) hug hu0_g
  have hEq : ∀ x ∈ Omega, -Δ g x + W x * g x = F x := fun x hx ↦ by
    have h1 := hdiv x hx
    rw [divMatrixGradient_one_eq_laplacian Omega.isOpen hg hx] at h1
    simp only [Pi.sub_apply, Pi.mul_apply] at h1
    linarith
  exact ⟨g, analyticOnNhd_of_neg_laplacian_add_mul_eq Omega.isOpen hW hF hg hEq, hug, hEq⟩

/-- **Interior real analyticity for weak $H^1$ Schrödinger/Helmholtz solutions ($H^1_0$
formulation).** Every `u ∈ H¹(Ω)` satisfying
`energyFormH1 (fun _ ↦ 1) 0 W u v = ∫ x in Ω, F x * W1p.value v x` for all `v ∈ H¹₀(Ω)` with
real-analytic `W` and `F` agrees almost everywhere on `Ω` with a real-analytic classical solution
`g` of `-Δ g + W * g = F`. -/
theorem exists_analyticOnNhd_ae_eq_of_forall_energyFormH1 {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {W F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : AnalyticOnNhd ℝ W Omega) (hF : AnalyticOnNhd ℝ F Omega)
    {u : W1p volume Omega 2}
    (hu : ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 W u (v : W1p volume Omega 2) =
        ∫ x in Omega, F x * W1p.value (v : W1p volume Omega 2) x) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      AnalyticOnNhd ℝ g Omega ∧
      (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Omega : Set _)] g ∧
      ∀ x ∈ Omega, -Δ g x + W x * g x = F x := by
  refine exists_analyticOnNhd_ae_eq_of_forall_energyFormH1_ofTestFunctionₗ hW hF fun φ ↦ ?_
  have h := hu ⟨W1p.ofTestFunctionₗ volume Omega 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [W1p.value_ofTestFunctionₗ_ae (p := 2) φ] with x hx; rw [hx]

/-- **Positive non-vacuity witness.** On `ℝ²`, `g(x) = exp(x₀)` is real-analytic on all of `ℝ²`
and satisfies the Helmholtz equation `-Δ g + 1 · g = 0` everywhere. -/
theorem analyticOnNhd_exp_fst_solves_helmholtz :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (x 0)
    AnalyticOnNhd ℝ g univ ∧ ∀ x, -Δ g x + 1 * g x = 0 := by
  intro g
  let hproj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    EuclideanSpace.proj (0 : Fin 2)
  have hg_an : AnalyticOnNhd ℝ g univ := fun x _ ↦
    (hproj.analyticAt x).rexp'
  refine ⟨hg_an, fun x ↦ ?_⟩
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hcd : ContDiff ℝ ∞ g := Real.contDiff_exp.comp (hproj.contDiff (n := ∞))
  have hfd : ∀ y, fderiv ℝ g y = Real.exp (y 0) • hproj := fun y ↦ by
    change fderiv ℝ (Real.exp ∘ hproj) y = Real.exp (y 0) • hproj
    exact ((Real.hasDerivAt_exp (y 0)).comp_hasFDerivAt y hproj.hasFDerivAt).fderiv
  have hlap : Δ g x = Real.exp (x 0) := by
    rw [laplacian_eq_sum_fderiv_fderiv_apply e
      (((hcd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) x),
      Fin.sum_univ_two]
    have h0 : (fun y ↦ fderiv ℝ g y (e 0)) = g := funext fun y ↦ by
      simp [hfd, hproj, e, g]
    have h1 : (fun y ↦ fderiv ℝ g y (e 1)) = fun _ ↦ 0 := funext fun y ↦ by
      simp [hfd, hproj, e]
    rw [h0, h1, hfd, (hasFDerivAt_const (0 : ℝ) x).fderiv]
    simp [hproj, e]
  simp only [hlap, g]; ring

/-- **Sharpness witness.** Real analyticity of the potential `W` cannot be relaxed to `C^∞`: on
`ℝ²`, `g(x) = 1 + expNegInvGlue(x₀)` and `W(x) = Δ g(x) / g(x)` are both `C^∞` on all of `ℝ²`
and solve `-Δ g + W · g = 0` everywhere, yet neither `g` nor `W` is real-analytic at `0`. -/
theorem exists_smooth_sol_not_analyticAt_of_nonanalytic_potential :
    ∃ g W : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiffOn ℝ ∞ g univ ∧ ContDiffOn ℝ ∞ W univ ∧
      (∀ x, -Δ g x + W x * g x = 0) ∧
      ¬ AnalyticAt ℝ g 0 ∧ ¬ AnalyticAt ℝ W 0 := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 + expNegInvGlue (x 0)
  let W : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Δ g x / g x
  have hg_pos : ∀ x, 0 < g x := fun x ↦ by
    have := expNegInvGlue.nonneg (x 0); dsimp only [g]; linarith
  have hg_cd : ContDiff ℝ ∞ g :=
    contDiff_const.add (expNegInvGlue.contDiff.comp p₀.contDiff)
  have hΔ_cd : ContDiff ℝ ∞ (Δ g) := by
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    have heq : Δ g = fun x ↦ ∑ i : Fin 2, fderiv ℝ (fun y ↦ fderiv ℝ g y (e i)) x (e i) :=
      funext fun x ↦ laplacian_eq_sum_fderiv_fderiv_apply e
        (((hg_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero) x)
    rw [heq]
    exact ContDiff.sum fun i _ ↦
      (((hg_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).fderiv_right
        (m := ∞) (by simp)).clm_apply contDiff_const
  have hW_cd : ContDiff ℝ ∞ W := hΔ_cd.div hg_cd fun x ↦ (hg_pos x).ne'
  have hEq : ∀ x, -Δ g x + W x * g x = 0 := fun x ↦ by
    dsimp only [W]; rw [div_mul_cancel₀ _ (hg_pos x).ne']; ring
  have hnot_g : ¬ AnalyticAt ℝ g 0 := fun hga ↦ by
    let ι : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ 0)
    have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ g (ι t) - 1) 0 :=
      (hga.fun_comp_of_eq (ι.analyticAt (0 : ℝ)) (by simp [ι])).sub analyticAt_const
    have hfun : (fun t : ℝ ↦ g (ι t) - 1) = expNegInvGlue := funext fun t ↦ by
      simp [g, ι]
    exact expNegInvGlue.not_analyticAt_zero (hfun ▸ hcomp)
  have hnot_W : ¬ AnalyticAt ℝ W 0 := fun hWa ↦ by
    obtain ⟨r, hr, hWU⟩ := hWa.exists_ball_analyticOnNhd
    exact hnot_g (analyticAt_of_neg_laplacian_add_mul_eq isOpen_ball
      hWU (fun _ _ ↦ analyticAt_const)
      hg_cd.contDiffOn (fun y _ ↦ hEq y) (mem_ball_self hr))
  exact ⟨g, W, hg_cd.contDiffOn, hW_cd.contDiffOn, hEq, hnot_g, hnot_W⟩

end WeakSolutionsAndWitnesses

end TauCeti.PDE
