/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FirstOrderElliptic.Ornstein

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Data.Fintype.Pi
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Constant-Coefficient Differential Operators, Ellipticity, and Canceling Symbols

Develops $k$-th order homogeneous constant-coefficient linear differential operators
$A(D) u = \sum_{|\alpha| = k} A_\alpha \partial^\alpha u$ on $\mathbb{R}^n$, multi-index
partial-derivative calculus for `TauCeti.coordDeriv` and `TauCeti.iteratedPartialDeriv`, Leibniz
and integration-by-parts identities, injective ellipticity, cancellation, cocancellation, and the
first-order witnesses `CancelingOperator.gradOp` and `CancelingOperator.curl2DOp`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace CancelingOperator

/-! ### Section 1: Coordinate and Multi-Index Partial Derivative Calculus -/

section CoordDerivCalculus

variable {n : ℕ} {V E : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinate partial derivatives are additive at differentiable points. -/
theorem coordDeriv_add {f g : EuclideanSpace ℝ (Fin n) → V} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    TauCeti.coordDeriv i (f + g) x = TauCeti.coordDeriv i f x + TauCeti.coordDeriv i g x := by
  simp only [TauCeti.coordDeriv_def, fderiv_add hf hg, add_apply]

/-- Coordinate partial derivatives respect real scalar multiplication at differentiable points. -/
theorem coordDeriv_smul (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → V} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    TauCeti.coordDeriv i (c • f) x = c • TauCeti.coordDeriv i f x := by
  simp only [TauCeti.coordDeriv_def, fderiv_const_smul hf, smul_apply]

/-- Coordinate partial derivatives distribute over finite sums of differentiable functions. -/
theorem coordDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin n) → V}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (i : Fin n) :
    TauCeti.coordDeriv i (fun y ↦ ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, TauCeti.coordDeriv i (f a) x := by
  simp only [TauCeti.coordDeriv_def, fderiv_fun_sum hf, FunLike.coe_sum, Finset.sum_apply]

/-- Coordinate partial derivatives commute with postcomposition by a continuous linear map. -/
theorem coordDeriv_clm_comp (L : V →L[ℝ] E) {f : EuclideanSpace ℝ (Fin n) → V}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    TauCeti.coordDeriv i (fun y ↦ L (f y)) x = L (TauCeti.coordDeriv i f x) := by
  have h : HasFDerivAt (fun y ↦ L (f y)) (L.comp (fderiv ℝ f x)) x :=
    L.hasFDerivAt.comp x hf.hasFDerivAt
  rw [TauCeti.coordDeriv_def, h.fderiv, ContinuousLinearMap.comp_apply, TauCeti.coordDeriv_def]

/-- `TauCeti.coordDeriv i` drops `ContDiffAt` regularity by at most one order (`m + 1 ≤ N`). -/
theorem contDiffAt_coordDeriv_of_le {m N : ℕ∞ω} (hN : m + 1 ≤ N)
    {f : EuclideanSpace ℝ (Fin n) → V} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ N f x) (i : Fin n) : ContDiffAt ℝ m (TauCeti.coordDeriv i f) x := by
  have hfun : TauCeti.coordDeriv i f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1) :=
    funext fun y ↦ TauCeti.coordDeriv_def i f y
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ V (EuclideanSpace.single i 1)).contDiff.contDiffAt.comp x
    (hf.fderiv_right hN)

/-- `TauCeti.coordDeriv i` maps `C^{m + 1}` points to `C^m` points. -/
theorem contDiffAt_coordDeriv_of_succ {m : ℕ∞ω} {f : EuclideanSpace ℝ (Fin n) → V}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ (m + 1) f x) (i : Fin n) :
    ContDiffAt ℝ m (TauCeti.coordDeriv i f) x := contDiffAt_coordDeriv_of_le le_rfl hf i

/-- `TauCeti.coordDeriv i` drops global `ContDiff` regularity (`m + 1 ≤ N`). -/
theorem contDiff_coordDeriv_of_le {m N : ℕ∞ω} (hN : m + 1 ≤ N)
    {f : EuclideanSpace ℝ (Fin n) → V} (hf : ContDiff ℝ N f) (i : Fin n) :
    ContDiff ℝ m (TauCeti.coordDeriv i f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_coordDeriv_of_le hN hf.contDiffAt i

/-- `TauCeti.coordDeriv i` maps globally `C^{m + 1}` maps to globally `C^m` maps. -/
theorem contDiff_coordDeriv_of_succ {m : ℕ∞ω} {f : EuclideanSpace ℝ (Fin n) → V}
    (hf : ContDiff ℝ (m + 1) f) (i : Fin n) : ContDiff ℝ m (TauCeti.coordDeriv i f) :=
  contDiff_coordDeriv_of_le le_rfl hf i

/-- Schwarz symmetry for coordinate partial derivatives at a `C^2` point. -/
theorem coordDeriv_comm {f : EuclideanSpace ℝ (Fin n) → V} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    TauCeti.coordDeriv i (TauCeti.coordDeriv j f) x =
      TauCeti.coordDeriv j (TauCeti.coordDeriv i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hstep (a b : Fin n) : TauCeti.coordDeriv a (TauCeti.coordDeriv b f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    have hfun : TauCeti.coordDeriv b f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single b 1) :=
      funext fun y ↦ TauCeti.coordDeriv_def b f y
    rw [TauCeti.coordDeriv_def, hfun, fderiv_clm_apply hd (differentiableAt_const _)]; simp
  rw [hstep i j, hstep j i]
  exact (hf.isSymmSndFDerivAt (by simp)).eq
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The topological support of `TauCeti.coordDeriv i f` is contained in `tsupport f`. -/
theorem tsupport_coordDeriv_subset (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → V) :
    tsupport (TauCeti.coordDeriv i f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)
  have hfd : fderiv ℝ f x ≠ 0 := fun h0 ↦ hx (by rw [TauCeti.coordDeriv_def, h0, zero_apply])
  exact tsupport_fderiv_subset ℝ (subset_tsupport _ hfd)

/-- `TauCeti.coordDeriv i` preserves compact support. -/
theorem hasCompactSupport_coordDeriv (i : Fin n) {f : EuclideanSpace ℝ (Fin n) → V}
    (hf : HasCompactSupport f) : HasCompactSupport (TauCeti.coordDeriv i f) :=
  HasCompactSupport.of_support_subset_isCompact hf
    ((subset_tsupport _).trans (tsupport_coordDeriv_subset i f))

end CoordDerivCalculus

section IteratedPartialDerivCalculus

variable {n : ℕ} {V E : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem sum_map_finRange (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp

private def indexList (l : List (Fin n)) (α : Fin n → ℕ) : List (Fin n) :=
  l.flatMap fun i ↦ List.replicate (α i) i

private def dirList (n : ℕ) (α : Fin n → ℕ) : List (EuclideanSpace ℝ (Fin n)) :=
  (indexList (List.finRange n) α).map fun i ↦ EuclideanSpace.single i (1 : ℝ)

private theorem indexList_length (l : List (Fin n)) (α : Fin n → ℕ) :
    (indexList l α).length = (l.map α).sum := by
  induction l with | nil => simp [indexList] | cons _ _ _ => simp [indexList, *]

private theorem dirList_length (α : Fin n → ℕ) : (dirList n α).length = ∑ i : Fin n, α i := by
  rw [dirList, List.length_map, indexList_length, sum_map_finRange]

private theorem iteratedFDerivAlong_replicate_coord (i : Fin n) (m : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → V) :
    TauCeti.iteratedFDerivAlong ℝ (List.replicate m (EuclideanSpace.single i 1)) g =
      (TauCeti.coordDeriv i)^[m] g := by
  induction m with
  | zero => rw [List.replicate_zero, TauCeti.iteratedFDerivAlong_nil]; rfl
  | succ m ih =>
    rw [List.replicate_succ, TauCeti.iteratedFDerivAlong_cons, ih, Function.iterate_succ_apply']
    ext x; rw [TauCeti.coordDeriv_def]

private theorem foldr_eq_iteratedFDerivAlong (l : List (Fin n)) (α : Fin n → ℕ)
    (f : EuclideanSpace ℝ (Fin n) → V) :
    l.foldr (fun i g ↦ (TauCeti.coordDeriv i)^[α i] g) f =
      TauCeti.iteratedFDerivAlong ℝ
        ((indexList l α).map fun i ↦ EuclideanSpace.single i (1 : ℝ)) f := by
  induction l with
  | nil => simp [indexList, TauCeti.iteratedFDerivAlong_nil]
  | cons a t ih =>
    rw [List.foldr_cons, ih]; simp only [indexList, List.flatMap_cons, List.map_append,
      List.map_replicate, TauCeti.iteratedFDerivAlong_append, iteratedFDerivAlong_replicate_coord]

private theorem iteratedPartialDeriv_eq_iteratedFDerivAlong (α : Fin n → ℕ)
    (f : EuclideanSpace ℝ (Fin n) → V) :
    TauCeti.iteratedPartialDeriv α f = TauCeti.iteratedFDerivAlong ℝ (dirList n α) f := by
  rw [TauCeti.iteratedPartialDeriv_def, foldr_eq_iteratedFDerivAlong, dirList]

private theorem open_nhds_contDiffOn {k : ℕ} {f : EuclideanSpace ℝ (Fin n) → V}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ (k : ℕ) f x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ (k : ℕ) f U := by
  obtain ⟨U, hU, hxU, hcont⟩ := hf.contDiffOn' le_rfl (by simp)
  rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hcont; exact ⟨U, hU, hxU, hcont⟩

private theorem contDiffAt_iteratedFDerivAlong {E₀ V₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    {m N : ℕ∞ω} (vs : List E₀) (hvs : (vs.length : ℕ∞ω) + m ≤ N) {f : E₀ → V₀} {x : E₀}
    (hf : ContDiffAt ℝ N f x) : ContDiffAt ℝ m (TauCeti.iteratedFDerivAlong ℝ vs f) x := by
  induction vs generalizing m with
  | nil => rw [TauCeti.iteratedFDerivAlong_nil]; exact hf.of_le (by simpa using hvs)
  | cons v vs ih =>
    have hN' : (vs.length : ℕ∞ω) + (m + 1) ≤ N :=
      le_trans (by simp only [List.length_cons]; push_cast; ring_nf; exact le_rfl) hvs
    rw [TauCeti.iteratedFDerivAlong_cons]
    exact (ContinuousLinearMap.apply ℝ V₀ v).contDiff.contDiffAt.comp x
      ((ih hN').fderiv_right le_rfl)

private theorem iteratedFDerivAlong_clm_comp_apply_of_isOpen {E₀ V₀ W₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] (L : V₀ →L[ℝ] W₀) {s : Set E₀} (hs : IsOpen s)
    {f : E₀ → V₀} (vs : List E₀) (hf : ContDiffOn ℝ (vs.length : ℕ) f s) {x : E₀} (hx : x ∈ s) :
    TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ L (f y)) x =
      L (TauCeti.iteratedFDerivAlong ℝ vs f x) := by
  induction vs generalizing x with
  | nil => rw [TauCeti.iteratedFDerivAlong_nil, TauCeti.iteratedFDerivAlong_nil]
  | cons v vs ih =>
    have hlt : (vs.length : ℕ∞ω) < ((v :: vs).length : ℕ) := by exact_mod_cast Nat.lt_succ_self _
    have hev : TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ L (f y)) =ᶠ[𝓝 x]
        fun y ↦ L (TauCeti.iteratedFDerivAlong ℝ vs f y) :=
      Filter.Eventually.mono (hs.mem_nhds hx) fun y hy ↦ ih (hf.of_le hlt.le) hy
    have hdf := (hf.differentiableOn_iteratedFDerivAlong hs vs hlt).differentiableAt
      (hs.mem_nhds hx)
    have hfd : fderiv ℝ (fun y ↦ L (TauCeti.iteratedFDerivAlong ℝ vs f y)) x =
        L.comp (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs f) x) :=
      (L.hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
    rw [TauCeti.iteratedFDerivAlong_cons_apply, hev.fderiv_eq, hfd,
      ContinuousLinearMap.comp_apply, TauCeti.iteratedFDerivAlong_cons_apply]

private theorem tsupport_iteratedFDerivAlong_subset {E₀ V₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    (vs : List E₀) (f : E₀ → V₀) : tsupport (TauCeti.iteratedFDerivAlong ℝ vs f) ⊆ tsupport f := by
  induction vs with
  | nil => rw [TauCeti.iteratedFDerivAlong_nil]
  | cons v vs ih =>
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)
    have hfd : fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs f) x ≠ 0 := fun h0 ↦ hx (by simp [h0])
    exact ih (tsupport_fderiv_subset ℝ (subset_tsupport _ hfd))

/-- `TauCeti.iteratedPartialDeriv α` drops `ContDiffAt` regularity by at most `∑ i, α i`. -/
theorem contDiffAt_iteratedPartialDeriv_of_le {m N : ℕ∞ω} (α : Fin n → ℕ)
    (hN : ((∑ i, α i : ℕ) : ℕ∞ω) + m ≤ N) {f : EuclideanSpace ℝ (Fin n) → V}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ N f x) :
    ContDiffAt ℝ m (TauCeti.iteratedPartialDeriv α f) x := by
  rw [iteratedPartialDeriv_eq_iteratedFDerivAlong]
  exact contDiffAt_iteratedFDerivAlong (dirList n α) (by simpa [dirList_length] using hN) hf

/-- `TauCeti.iteratedPartialDeriv α` drops global `ContDiff` regularity by at most `∑ i, α i`. -/
theorem contDiff_iteratedPartialDeriv_of_le {m N : ℕ∞ω} (α : Fin n → ℕ)
    (hN : ((∑ i, α i : ℕ) : ℕ∞ω) + m ≤ N) {f : EuclideanSpace ℝ (Fin n) → V}
    (hf : ContDiff ℝ N f) : ContDiff ℝ m (TauCeti.iteratedPartialDeriv α f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_iteratedPartialDeriv_of_le α hN hf.contDiffAt

/-- The topological support of `TauCeti.iteratedPartialDeriv α f` is contained in `tsupport f`. -/
theorem tsupport_iteratedPartialDeriv_subset (α : Fin n → ℕ) (f : EuclideanSpace ℝ (Fin n) → V) :
    tsupport (TauCeti.iteratedPartialDeriv α f) ⊆ tsupport f := by
  rw [iteratedPartialDeriv_eq_iteratedFDerivAlong]
  exact tsupport_iteratedFDerivAlong_subset (dirList n α) f

/-- `TauCeti.iteratedPartialDeriv α` preserves compact support. -/
theorem hasCompactSupport_iteratedPartialDeriv (α : Fin n → ℕ)
    {f : EuclideanSpace ℝ (Fin n) → V} (hf : HasCompactSupport f) :
    HasCompactSupport (TauCeti.iteratedPartialDeriv α f) :=
  HasCompactSupport.of_support_subset_isCompact hf
    ((subset_tsupport _).trans (tsupport_iteratedPartialDeriv_subset α f))

/-- Iterated partial derivatives are additive at points where both maps are `C^{|α|}`. -/
theorem iteratedPartialDeriv_add_fun (α : Fin n → ℕ)
    {f g : EuclideanSpace ℝ (Fin n) → V} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ (∑ i, α i : ℕ) f x) (hg : ContDiffAt ℝ (∑ i, α i : ℕ) g x) :
    TauCeti.iteratedPartialDeriv α (f + g) x =
      TauCeti.iteratedPartialDeriv α f x + TauCeti.iteratedPartialDeriv α g x := by
  obtain ⟨U₁, hU₁, hx₁, hf₁⟩ := open_nhds_contDiffOn hf
  obtain ⟨U₂, hU₂, hx₂, hg₂⟩ := open_nhds_contDiffOn hg
  simp only [iteratedPartialDeriv_eq_iteratedFDerivAlong]
  exact TauCeti.iteratedFDerivAlong_add_apply_of_isOpen (hf₁.mono Set.inter_subset_left)
    (hg₂.mono Set.inter_subset_right) (hU₁.inter hU₂) (dirList n α)
    (by simp [dirList_length]) ⟨hx₁, hx₂⟩

/-- Iterated partial derivatives commute with postcomposition by a continuous linear map. -/
theorem iteratedPartialDeriv_clm_comp (L : V →L[ℝ] E) (α : Fin n → ℕ)
    {f : EuclideanSpace ℝ (Fin n) → V} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ (∑ i, α i : ℕ) f x) :
    TauCeti.iteratedPartialDeriv α (fun y ↦ L (f y)) x =
      L (TauCeti.iteratedPartialDeriv α f x) := by
  obtain ⟨U, hU, hxU, hcont⟩ := open_nhds_contDiffOn hf
  simp only [iteratedPartialDeriv_eq_iteratedFDerivAlong]
  exact iteratedFDerivAlong_clm_comp_apply_of_isOpen L hU (dirList n α)
    (by simpa [dirList_length] using hcont) hxU

/-- Iterated partial derivatives respect real scalar multiplication at `C^{|α|}` points. -/
theorem iteratedPartialDeriv_smul_fun (α : Fin n → ℕ) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → V} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ (∑ i, α i : ℕ) f x) :
    TauCeti.iteratedPartialDeriv α (c • f) x = c • TauCeti.iteratedPartialDeriv α f x :=
  iteratedPartialDeriv_clm_comp (c • ContinuousLinearMap.id ℝ V) α hf

/-- Iterated partial derivatives distribute over finite sums of `C^{|α|}` functions. -/
theorem iteratedPartialDeriv_sum_fun {ι : Type*} (s : Finset ι) (α : Fin n → ℕ)
    {f : ι → EuclideanSpace ℝ (Fin n) → V} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ a ∈ s, ContDiffAt ℝ (∑ i, α i : ℕ) (f a) x) :
    TauCeti.iteratedPartialDeriv α (fun y ↦ ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, TauCeti.iteratedPartialDeriv α (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; exact congrFun (TauCeti.iteratedPartialDeriv_zero_fun α) x
  | insert a s ha ih =>
    have hsum_cd := ContDiffAt.sum fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hfun : (fun y ↦ ∑ b ∈ insert a s, f b y) = f a + fun y ↦ ∑ b ∈ s, f b y := by
      ext y; simp [Finset.sum_insert ha]
    rw [hfun, iteratedPartialDeriv_add_fun α (hf a (Finset.mem_insert_self a s)) hsum_cd,
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb), Finset.sum_insert ha]

private theorem iteratedFDerivAlong_swap_of_isOpen {E₀ V₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    {N : ℕ∞ω} {f : E₀ → V₀} {U : Set E₀} (hU : IsOpen U) (hf : ContDiffOn ℝ N f U)
    (v w : E₀) (vs : List E₀) (hvs : ((v :: w :: vs).length : ℕ∞ω) ≤ N)
    {x : E₀} (hx : x ∈ U) :
    TauCeti.iteratedFDerivAlong ℝ (v :: w :: vs) f x =
      TauCeti.iteratedFDerivAlong ℝ (w :: v :: vs) f x := by
  have h2 : ContDiffOn ℝ 2 (TauCeti.iteratedFDerivAlong ℝ vs f) U :=
    hf.iteratedFDerivAlong hU vs
      (le_of_eq_of_le (by simp only [List.length_cons]; push_cast; ring) hvs)
  have hcons (a b : E₀) : TauCeti.iteratedFDerivAlong ℝ (a :: b :: vs) f x =
      fderiv ℝ (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs f)) x a b := by
    have hd := ((h2.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons,
      fderiv_clm_apply hd (differentiableAt_const b)]; simp
  rw [hcons v w, hcons w v]
  exact ((h2.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)).eq v w

private theorem iteratedFDerivAlong_perm_eqOn {E₀ V₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    {N : ℕ∞ω} {f : E₀ → V₀} {U : Set E₀} (hU : IsOpen U) (hf : ContDiffOn ℝ N f U)
    {vs ws : List E₀} (h : vs.Perm ws) (hvs : (vs.length : ℕ∞ω) ≤ N) :
    ∀ x ∈ U, TauCeti.iteratedFDerivAlong ℝ vs f x = TauCeti.iteratedFDerivAlong ℝ ws f x := by
  induction h with
  | nil => intro _ _; rfl
  | @cons v l₁ l₂ _ ih =>
    intro x hx
    have hle : (l₁.length : ℕ∞ω) ≤ N := le_trans (by exact_mod_cast Nat.le_succ _) hvs
    have hev : TauCeti.iteratedFDerivAlong ℝ l₁ f =ᶠ[𝓝 x]
        TauCeti.iteratedFDerivAlong ℝ l₂ f :=
      Filter.Eventually.mono (hU.mem_nhds hx) fun y hy ↦ ih hle y hy
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons_apply,
      hev.fderiv_eq]
  | swap v w l => intro x hx; exact iteratedFDerivAlong_swap_of_isOpen hU hf w v l hvs hx
  | trans h₁₂ _ ih₁ ih₂ =>
    intro x hx; exact (ih₁ hvs x hx).trans (ih₂ (h₁₂.length_eq ▸ hvs) x hx)

private theorem iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_on {E₀ V₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    {k : ℕ} {f : E₀ → V₀} {U : Set E₀} (hU : IsOpen U) (hf : ContDiffOn ℝ k f U) :
    ∀ (m : Fin k → E₀) {x : E₀}, x ∈ U →
      TauCeti.iteratedFDerivAlong ℝ (List.ofFn m) f x = iteratedFDeriv ℝ k f x m := by
  induction k with
  | zero => intro m x _; simp [Subsingleton.elim m Fin.elim0]
  | succ k ih =>
    intro m x hx
    have hev : TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun i ↦ m i.succ) f =ᶠ[𝓝 x]
        fun y ↦ iteratedFDeriv ℝ k f y fun i ↦ m i.succ :=
      Filter.Eventually.mono (hU.mem_nhds hx) fun y hy ↦
        ih (hf.of_le (by exact_mod_cast Nat.le_succ k)) (fun i ↦ m i.succ) hy
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
      (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self k)
    rw [List.ofFn_succ, TauCeti.iteratedFDerivAlong_cons_apply, hev.fderiv_eq,
      fderiv_continuousMultilinear_apply_const_apply hdiff, iteratedFDeriv_succ_apply_left]; rfl

private theorem indexList_add_perm (l : List (Fin n)) (α β : Fin n → ℕ) :
    (indexList l (α + β)).Perm (indexList l α ++ indexList l β) := by
  induction l with
  | nil => simp [indexList]
  | cons a t ih =>
    rw [indexList, indexList, indexList, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      Pi.add_apply, List.replicate_add]
    simp only [List.append_assoc]
    have h1 : (List.replicate (α a) a ++ (List.replicate (β a) a ++ indexList t (α + β))).Perm
        (List.replicate (α a) a ++
          (List.replicate (β a) a ++ (indexList t α ++ indexList t β))) :=
      List.Perm.append_left _ (List.Perm.append_left _ ih)
    have h2 : (List.replicate (β a) a ++ (indexList t α ++ indexList t β)).Perm
        (indexList t α ++ (List.replicate (β a) a ++ indexList t β)) := by
      simpa only [List.append_assoc] using
        List.Perm.append_right (indexList t β)
          (List.perm_append_comm (l₁ := List.replicate (β a) a) (l₂ := indexList t α))
    exact h1.trans (List.Perm.append_left _ h2)

private theorem dirList_add_perm (α β : Fin n → ℕ) :
    (dirList n (α + β)).Perm (dirList n α ++ dirList n β) := by
  simpa only [dirList, List.map_append] using
    (indexList_add_perm (List.finRange n) α β).map fun i ↦ EuclideanSpace.single i (1 : ℝ)

/-- Additive composition law `∂^{α + β} f(x) = ∂^α (∂^β f)(x)` at a `C^{|α| + |β|}` point. -/
theorem iteratedPartialDeriv_add_index (α β : Fin n → ℕ)
    {f : EuclideanSpace ℝ (Fin n) → V} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ (∑ i, α i + ∑ i, β i : ℕ) f x) :
    TauCeti.iteratedPartialDeriv (α + β) f x =
      TauCeti.iteratedPartialDeriv α (TauCeti.iteratedPartialDeriv β f) x := by
  have hsum : ∑ i : Fin n, (α + β) i = ∑ i, α i + ∑ i, β i := by
    simp [Pi.add_apply, Finset.sum_add_distrib]
  have hf' : ContDiffAt ℝ (∑ i, (α + β) i : ℕ) f x := by rwa [hsum]
  obtain ⟨U, hU, hxU, hcont⟩ := open_nhds_contDiffOn hf'
  rw [iteratedPartialDeriv_eq_iteratedFDerivAlong, iteratedPartialDeriv_eq_iteratedFDerivAlong,
    iteratedPartialDeriv_eq_iteratedFDerivAlong, ← TauCeti.iteratedFDerivAlong_append]
  refine iteratedFDerivAlong_perm_eqOn hU hcont (dirList_add_perm α β) ?_ x hxU
  rw [dirList_length]

private theorem norm_iteratedFDerivAlong_le_of_isOpen
    {f : EuclideanSpace ℝ (Fin n) → V} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (l : List (EuclideanSpace ℝ (Fin n))) (k : ℕ) (hk : l.length = k)
    (hf : ContDiffOn ℝ k f U) (hunit : ∀ v ∈ l, ‖v‖ = 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ‖TauCeti.iteratedFDerivAlong ℝ l f x‖ ≤ ‖iteratedFDeriv ℝ k f x‖ := by
  subst hk
  have hofFn : List.ofFn l.get = l := List.ofFn_get l
  conv_lhs => rw [← hofFn]
  rw [iteratedFDerivAlong_ofFn_eq_iteratedFDeriv_on hU hf l.get hx]
  calc ‖iteratedFDeriv ℝ l.length f x l.get‖
      ≤ ‖iteratedFDeriv ℝ l.length f x‖ * ∏ j : Fin l.length, ‖l.get j‖ :=
        (iteratedFDeriv ℝ l.length f x).le_opNorm l.get
    _ = ‖iteratedFDeriv ℝ l.length f x‖ := by
        have hprod : ∏ j : Fin l.length, ‖l.get j‖ = 1 :=
          Finset.prod_eq_one fun j _ ↦ hunit _ (List.get_mem l j)
        rw [hprod, mul_one]

/-- Norm bound `‖∂^α f(x)‖ ≤ ‖D^{|α|} f(x)‖` at any `C^{|α|}` point. -/
theorem norm_iteratedPartialDeriv_le_iteratedFDeriv (α : Fin n → ℕ)
    {f : EuclideanSpace ℝ (Fin n) → V} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ (∑ i, α i : ℕ) f x) :
    ‖TauCeti.iteratedPartialDeriv α f x‖ ≤ ‖iteratedFDeriv ℝ (∑ i, α i) f x‖ := by
  obtain ⟨U, hU, hxU, hcont⟩ := open_nhds_contDiffOn (k := ∑ i, α i) hf
  have hunit : ∀ v ∈ dirList n α, ‖v‖ = 1 := by
    intro v hv; simp only [dirList, List.mem_map] at hv; rcases hv with ⟨i, _, rfl⟩; simp
  rw [iteratedPartialDeriv_eq_iteratedFDerivAlong]
  exact norm_iteratedFDerivAlong_le_of_isOpen hU (dirList n α) (∑ i, α i)
    (dirList_length α) hcont hunit hxU

end IteratedPartialDerivCalculus

section LeibnizRule

variable {n : ℕ} {F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

/-- The finite set of all sub-multi-indices `β : Fin n → ℕ` bounded coordinatewise by `α`. -/
def subMultiIndexFinset (α : Fin n → ℕ) : Finset { β : Fin n → ℕ // ∀ i, β i ≤ α i } :=
  (Fintype.piFinset fun i : Fin n ↦ Finset.range (α i + 1)).subtype fun β ↦ ∀ i, β i ≤ α i

@[simp]
theorem mem_subMultiIndexFinset (α : Fin n → ℕ) (β : { β : Fin n → ℕ // ∀ i, β i ≤ α i }) :
    β ∈ subMultiIndexFinset α := by
  rw [subMultiIndexFinset, Finset.mem_subtype, Fintype.mem_piFinset]
  exact fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (β.2 i))

/-- First-order coordinate product rule for a continuous bilinear map. -/
theorem coordDeriv_bilinear (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (i : Fin n)
    {f : EuclideanSpace ℝ (Fin n) → F₁} {g : EuclideanSpace ℝ (Fin n) → F₂}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    TauCeti.coordDeriv i (fun y ↦ B (f y) (g y)) x =
      B (TauCeti.coordDeriv i f x) (g x) + B (f x) (TauCeti.coordDeriv i g x) := by
  have h := (B.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).fderiv
  simp only [TauCeti.coordDeriv_def, h, add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply]
  exact add_comm _ _

private theorem coordDeriv_iteratedPartialDeriv {W₀ : Type*}
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
    (i : Fin n) (γ : Fin n → ℕ) {h : EuclideanSpace ℝ (Fin n) → W₀}
    {x : EuclideanSpace ℝ (Fin n)} (hh : ContDiffAt ℝ (∑ j, γ j + 1 : ℕ) h x) :
    TauCeti.coordDeriv i (TauCeti.iteratedPartialDeriv γ h) x =
      TauCeti.iteratedPartialDeriv (γ + (TauCeti.MultiIndex.single i).1) h x := by
  have heq : ∑ j, (TauCeti.MultiIndex.single i).1 j = 1 := (TauCeti.MultiIndex.single i).2
  rw [TauCeti.coordDeriv_def, ← TauCeti.iteratedPartialDeriv_single,
    ← iteratedPartialDeriv_add_index _ _ (by rw [heq, add_comm]; exact hh), add_comm]

private theorem mem_box_iff {α β : Fin n → ℕ} :
    β ∈ Fintype.piFinset (fun j : Fin n ↦ Finset.range (α j + 1)) ↔ ∀ j, β j ≤ α j := by
  simp [Fintype.mem_piFinset]

private theorem iteratedPartialDeriv_bilinear_on (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (k : ℕ) :
    ∀ (α : Fin n → ℕ), ∑ i, α i = k →
      ∀ {U : Set (EuclideanSpace ℝ (Fin n))}, IsOpen U →
      ∀ {f : EuclideanSpace ℝ (Fin n) → F₁} {g : EuclideanSpace ℝ (Fin n) → F₂},
      ContDiffOn ℝ (k : ℕ) f U → ContDiffOn ℝ (k : ℕ) g U →
      ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ U →
        TauCeti.iteratedPartialDeriv α (fun y ↦ B (f y) (g y)) x =
          ∑ β ∈ Fintype.piFinset (fun i : Fin n ↦ Finset.range (α i + 1)),
            (∏ i : Fin n, (Nat.choose (α i) (β i) : ℝ)) •
              B (TauCeti.iteratedPartialDeriv β f x)
                (TauCeti.iteratedPartialDeriv (α - β) g x) := by
  induction k with
  | zero =>
    intro α hα U _ f g _ _ x _
    have h0 : α = 0 := funext fun i ↦ Finset.sum_eq_zero_iff.mp hα i (Finset.mem_univ i)
    subst h0
    have hpi : Fintype.piFinset (fun i : Fin n ↦ Finset.range ((0 : Fin n → ℕ) i + 1)) = {0} := by
      ext β; simp [funext_iff]
    have h00 : (0 : Fin n → ℕ) - 0 = 0 := by ext i; simp
    rw [hpi, Finset.sum_singleton, h00]; simp [TauCeti.iteratedPartialDeriv_zero_index]
  | succ k ih =>
    intro α hα U hU f g hf hg x hx
    obtain ⟨i, hi0⟩ : ∃ i : Fin n, 0 < α i := by
      by_contra h; push Not at h
      have hz : ∑ i, α i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h i)
      omega
    let e : Fin n → ℕ := (TauCeti.MultiIndex.single i).1
    let α' : Fin n → ℕ := fun j ↦ if j = i then α i - 1 else α j
    have hα'e : α' + e = α := by
      ext j; by_cases hj : j = i <;> simp [α', e, hj, Nat.sub_add_cancel hi0]
    have he_sum : ∑ j, e j = 1 := (TauCeti.MultiIndex.single i).2
    have hsum_α' : ∑ j, α' j = k := by
      have hsum := congrArg (Finset.sum Finset.univ) hα'e
      simp only [Pi.add_apply, Finset.sum_add_distrib] at hsum; rw [he_sum, hα] at hsum; omega
    let S' := Fintype.piFinset fun j : Fin n ↦ Finset.range (α' j + 1)
    let S := Fintype.piFinset fun j : Fin n ↦ Finset.range (α j + 1)
    have hB_cd : ContDiffAt ℝ ((k + 1 : ℕ)) (fun y ↦ B (f y) (g y)) x :=
      (B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.prodMk hg)).contDiffAt (hU.mem_nhds hx)
    have hev : TauCeti.iteratedPartialDeriv α' (fun y ↦ B (f y) (g y)) =ᶠ[𝓝 x]
        fun y ↦ ∑ β ∈ S', (∏ j : Fin n, (Nat.choose (α' j) (β j) : ℝ)) •
          B (TauCeti.iteratedPartialDeriv β f y) (TauCeti.iteratedPartialDeriv (α' - β) g y) :=
      Filter.Eventually.mono (hU.mem_nhds hx) fun y hy ↦
        ih α' hsum_α' hU (hf.of_le (by exact_mod_cast Nat.le_succ k))
          (hg.of_le (by exact_mod_cast Nat.le_succ k)) hy
    have hf_cd : ∀ β ∈ S', ContDiffAt ℝ (∑ j, β j + 1 : ℕ) f x := fun β hβ ↦
      (hf.contDiffAt (hU.mem_nhds hx)).of_le (by
        exact_mod_cast Nat.succ_le_succ
          (hsum_α' ▸ Finset.sum_le_sum fun j _ ↦ mem_box_iff.mp hβ j))
    have hg_cd : ∀ β ∈ S', ContDiffAt ℝ (∑ j, (α' - β) j + 1 : ℕ) g x := fun β _ ↦
      (hg.contDiffAt (hU.mem_nhds hx)).of_le (by
        exact_mod_cast Nat.succ_le_succ
          (hsum_α' ▸ Finset.sum_le_sum fun j _ ↦ Nat.sub_le (α' j) (β j)))
    have hdf_at : ∀ β ∈ S', DifferentiableAt ℝ (TauCeti.iteratedPartialDeriv β f) x :=
      fun β hβ ↦ (contDiffAt_iteratedPartialDeriv_of_le β (by simp) (hf_cd β hβ)).differentiableAt
        one_ne_zero
    have hdg_at : ∀ β ∈ S', DifferentiableAt ℝ (TauCeti.iteratedPartialDeriv (α' - β) g) x :=
      fun β hβ ↦
        (contDiffAt_iteratedPartialDeriv_of_le (α' - β) (by simp) (hg_cd β hβ)).differentiableAt
          one_ne_zero
    have hdiff_term : ∀ β ∈ S', DifferentiableAt ℝ (fun y ↦
        (∏ j : Fin n, (Nat.choose (α' j) (β j) : ℝ)) •
          B (TauCeti.iteratedPartialDeriv β f y)
            (TauCeti.iteratedPartialDeriv (α' - β) g y)) x := fun β hβ ↦
      (B.hasFDerivAt_of_bilinear (hdf_at β hβ).hasFDerivAt
        (hdg_at β hβ).hasFDerivAt).differentiableAt.const_smul _
    conv_lhs =>
      rw [← hα'e, add_comm α' e, iteratedPartialDeriv_add_index e α'
        (by rw [he_sum, hsum_α', add_comm]; exact hB_cd),
        TauCeti.iteratedPartialDeriv_single, hev.fderiv_eq, ← TauCeti.coordDeriv_def,
        coordDeriv_sum _ hdiff_term i]
    have hderiv_sum : ∑ β ∈ S', TauCeti.coordDeriv i (fun y ↦
        (∏ j : Fin n, (Nat.choose (α' j) (β j) : ℝ)) •
          B (TauCeti.iteratedPartialDeriv β f y)
            (TauCeti.iteratedPartialDeriv (α' - β) g y)) x =
        (∑ β ∈ S', (∏ j : Fin n, (Nat.choose (α' j) (β j) : ℝ)) •
          B (TauCeti.iteratedPartialDeriv (β + e) f x)
            (TauCeti.iteratedPartialDeriv (α - (β + e)) g x)) +
        ∑ β ∈ S', (∏ j : Fin n, (Nat.choose (α' j) (β j) : ℝ)) •
          B (TauCeti.iteratedPartialDeriv β f x)
            (TauCeti.iteratedPartialDeriv (α - β) g x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hbil := (B.hasFDerivAt_of_bilinear (hdf_at β hβ).hasFDerivAt
        (hdg_at β hβ).hasFDerivAt).differentiableAt
      have hsmul_fn : (fun y ↦ (∏ j : Fin n, (Nat.choose (α' j) (β j) : ℝ)) •
          B (TauCeti.iteratedPartialDeriv β f y) (TauCeti.iteratedPartialDeriv (α' - β) g y)) =
          (∏ j : Fin n, (Nat.choose (α' j) (β j) : ℝ)) • fun y ↦
            B (TauCeti.iteratedPartialDeriv β f y)
              (TauCeti.iteratedPartialDeriv (α' - β) g y) := rfl
      rw [hsmul_fn, coordDeriv_smul _ hbil i,
        coordDeriv_bilinear B i (hdf_at β hβ) (hdg_at β hβ), smul_add,
        coordDeriv_iteratedPartialDeriv i β (hf_cd β hβ),
        coordDeriv_iteratedPartialDeriv i (α' - β) (hg_cd β hβ)]
      have hsub1 : α' - β = α - (β + e) := by
        ext j; have := congrFun hα'e j
        simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; omega
      have hsub2 : (α' - β) + (TauCeti.MultiIndex.single i).1 = α - β := by
        ext j; have hβj := mem_box_iff.mp hβ j
        by_cases hj : j = i
        · subst hj
          simp only [Pi.add_apply, Pi.sub_apply, α', TauCeti.MultiIndex.single_apply,
            ↓reduceIte] at hβj ⊢
          omega
        · simp [α', hj]
      rw [hsub2, hsub1]
    rw [hderiv_sum]
    let rest (γ : Fin n → ℕ) : ℝ := ∏ j ∈ Finset.univ.erase i, (Nat.choose (α j) (γ j) : ℝ)
    have hprod_factor (γ : Fin n → ℕ) : (∏ j : Fin n, (Nat.choose (α' j) (γ j) : ℝ)) =
        (Nat.choose (α' i) (γ i) : ℝ) * rest γ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (Nat.choose (α' j) (γ j) : ℝ))
        (Finset.mem_univ i)]
      congr 1; exact Finset.prod_congr rfl fun j hj ↦ by simp [α', (Finset.mem_erase.mp hj).1]
    have hsum1 : ∑ β ∈ S', (∏ j : Fin n, (Nat.choose (α' j) (β j) : ℝ)) •
          B (TauCeti.iteratedPartialDeriv (β + e) f x)
            (TauCeti.iteratedPartialDeriv (α - (β + e)) g x) =
        ∑ γ ∈ S, (if γ i = 0 then (0 : ℝ) else (Nat.choose (α' i) (γ i - 1) : ℝ) * rest γ) •
          B (TauCeti.iteratedPartialDeriv γ f x) (TauCeti.iteratedPartialDeriv (α - γ) g x) := by
      have hfilt : ∑ β ∈ S', (∏ j : Fin n, (Nat.choose (α' j) (β j) : ℝ)) •
            B (TauCeti.iteratedPartialDeriv (β + e) f x)
              (TauCeti.iteratedPartialDeriv (α - (β + e)) g x) =
          ∑ γ ∈ S.filter (fun γ ↦ γ i ≠ 0),
            ((Nat.choose (α' i) (γ i - 1) : ℝ) * rest γ) •
              B (TauCeti.iteratedPartialDeriv γ f x)
                (TauCeti.iteratedPartialDeriv (α - γ) g x) := by
        refine Finset.sum_bij (fun β _ ↦ β + e) (fun β hβ ↦ ?_) (fun _ _ _ _ h ↦ add_right_cancel h)
          (fun γ hγ ↦ ?_) (fun β _ ↦ ?_)
        · rw [Finset.mem_filter, mem_box_iff]
          refine ⟨fun j ↦ ?_, by simp [e]⟩
          have hβj := mem_box_iff.mp hβ j
          by_cases hj : j = i
          · subst hj; simp only [Pi.add_apply, e, TauCeti.MultiIndex.single_apply, ↓reduceIte,
              α'] at hβj ⊢; omega
          · simp [e, hj, α'] at hβj ⊢; omega
        · rcases Finset.mem_filter.mp hγ with ⟨hγS, hγi⟩
          refine ⟨fun j ↦ if j = i then γ i - 1 else γ j, mem_box_iff.mpr fun j ↦ ?_, ?_⟩
          · have hγj := mem_box_iff.mp hγS j
            by_cases hj : j = i
            · subst hj; simp only [α', ↓reduceIte]; omega
            · simp only [α', hj, ↓reduceIte]; exact hγj
          · ext j; by_cases hj : j = i
            · subst hj; simp only [Pi.add_apply, e, TauCeti.MultiIndex.single_apply, ↓reduceIte]
              omega
            · simp [e, hj]
        · rw [hprod_factor]; congr 1; congr 1
          · simp [e]
          · exact Finset.prod_congr rfl fun j hj ↦ by simp [e, (Finset.mem_erase.mp hj).1]
      rw [hfilt, Finset.sum_filter]
      exact Finset.sum_congr rfl fun γ _ ↦ by by_cases h0 : γ i = 0 <;> simp [h0]
    have hsum2 : ∑ β ∈ S', (∏ j : Fin n, (Nat.choose (α' j) (β j) : ℝ)) •
          B (TauCeti.iteratedPartialDeriv β f x) (TauCeti.iteratedPartialDeriv (α - β) g x) =
        ∑ γ ∈ S, ((Nat.choose (α' i) (γ i) : ℝ) * rest γ) •
          B (TauCeti.iteratedPartialDeriv γ f x) (TauCeti.iteratedPartialDeriv (α - γ) g x) := by
      have hsub : S' ⊆ S := by
        intro β hβ; refine mem_box_iff.mpr fun j ↦ ?_
        have hβj := mem_box_iff.mp hβ j
        by_cases hj : j = i
        · subst hj; simp only [α', ↓reduceIte] at hβj; omega
        · simp only [α', hj, ↓reduceIte] at hβj; exact hβj
      rw [Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun γ _ ↦ by rw [hprod_factor]
      · intro γ hγS hγS'
        rw [mem_box_iff] at hγS hγS'; push Not at hγS'; rcases hγS' with ⟨j, hj⟩
        have hγj := hγS j
        have hji : j = i := by
          by_contra hne
          exact Nat.not_lt_of_ge (by simp only [α', hne, ↓reduceIte]; exact hγj) hj
        subst hji
        rw [hprod_factor]; simp [Nat.choose_eq_zero_of_lt hj]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← add_smul]; congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (Nat.choose (α j) (γ j) : ℝ))
      (Finset.mem_univ i)]
    have hα_succ : α i = α' i + 1 := by simp [α']; omega
    cases hγi : γ i with
    | zero => simp [hα_succ, rest]
    | succ m =>
      have hc := Nat.choose_succ_succ (α' i) m
      simp only [Nat.succ_eq_add_one] at hc; rw [← hα_succ] at hc
      have hcR : (Nat.choose (α' i) m : ℝ) + (Nat.choose (α' i) (m + 1) : ℝ) =
          (Nat.choose (α i) (m + 1) : ℝ) := by exact_mod_cast hc.symm
      calc (Nat.choose (α' i) (m + 1 - 1) : ℝ) * rest γ + (Nat.choose (α' i) (m + 1) : ℝ) * rest γ
          = ((Nat.choose (α' i) m : ℝ) + (Nat.choose (α' i) (m + 1) : ℝ)) * rest γ := by
            simp only [Nat.add_one_sub_one]; ring
        _ = (Nat.choose (α i) (m + 1) : ℝ) * rest γ := by rw [hcR]

/-- **Multi-index Leibniz rule**: for a continuous bilinear map `B : F₁ →L[ℝ] F₂ →L[ℝ] F₃` and
`C^{|α|}` functions `f, g` at `x`, `∂^α (B f g) x` expands over `β ≤ α`. -/
theorem iteratedPartialDeriv_bilinear (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (α : Fin n → ℕ)
    {f : EuclideanSpace ℝ (Fin n) → F₁} {g : EuclideanSpace ℝ (Fin n) → F₂}
    {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ (∑ i, α i : ℕ) f x) (hg : ContDiffAt ℝ (∑ i, α i : ℕ) g x) :
    TauCeti.iteratedPartialDeriv α (fun y ↦ B (f y) (g y)) x =
      ∑ β ∈ subMultiIndexFinset α,
        (∏ i : Fin n, (Nat.choose (α i) (β.1 i) : ℝ)) •
          B (TauCeti.iteratedPartialDeriv β.1 f x)
            (TauCeti.iteratedPartialDeriv (α - β.1) g x) := by
  obtain ⟨U₁, hU₁, hx₁, hf₁⟩ := open_nhds_contDiffOn hf
  obtain ⟨U₂, hU₂, hx₂, hg₂⟩ := open_nhds_contDiffOn hg
  have h := iteratedPartialDeriv_bilinear_on B (∑ i, α i) α rfl (hU₁.inter hU₂)
    (hf₁.mono Set.inter_subset_left) (hg₂.mono Set.inter_subset_right) ⟨hx₁, hx₂⟩
  rw [h, subMultiIndexFinset]
  exact (Finset.sum_subtype_of_mem _ fun β hβ ↦ mem_box_iff.mp hβ).symm

end LeibnizRule

section IntegrationByParts

variable {n : ℕ} {F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]

private theorem hasCompactSupport_bilinear_right (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (f : EuclideanSpace ℝ (Fin n) → F₁) {g : EuclideanSpace ℝ (Fin n) → F₂}
    (hg : HasCompactSupport g) : HasCompactSupport (fun x ↦ B (f x) (g x)) :=
  HasCompactSupport.of_support_subset_isCompact hg fun _ hx ↦
    subset_tsupport _ fun h0 ↦ hx (by simp [h0])

private theorem integral_iteratedFDerivAlong_bilinear_eq (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    (vs : List (EuclideanSpace ℝ (Fin n)))
    {f : EuclideanSpace ℝ (Fin n) → F₁} {g : EuclideanSpace ℝ (Fin n) → F₂}
    (hf : ContDiff ℝ vs.length f) (hg : ContDiff ℝ vs.length g)
    (hg_supp : HasCompactSupport g) :
    ∫ x, B (TauCeti.iteratedFDerivAlong ℝ vs f x) (g x) =
      (-1 : ℝ) ^ vs.length • ∫ x, B (f x) (TauCeti.iteratedFDerivAlong ℝ vs.reverse g x) := by
  induction vs generalizing f g with
  | nil => simp
  | cons v vs ih =>
    have hf_vs : ContDiff ℝ 1 (TauCeti.iteratedFDerivAlong ℝ vs f) :=
      hf.iteratedFDerivAlong vs (by simp [add_comm])
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.succ_pos _)
    have hvf_cont : Continuous (fun x ↦ fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs f) x v) :=
      ((hf_vs.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
    have hvg_cont : Continuous (fun x ↦ fderiv ℝ g x v) :=
      ((hg1.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
    have hvg_supp : HasCompactSupport (fun x ↦ fderiv ℝ g x v) :=
      HasCompactSupport.of_support_subset_isCompact (hg_supp.fderiv ℝ) fun x hx ↦
        subset_tsupport _ fun h0 ↦ hx (by simp [h0])
    have hint1 : Integrable (fun x ↦ B (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs f) x v) (g x))
        volume := (B.isBoundedBilinearMap.continuous.comp
          (hvf_cont.prodMk hg1.continuous)).integrable_of_hasCompactSupport
            (hasCompactSupport_bilinear_right B _ hg_supp)
    have hint2 : Integrable (fun x ↦ B (TauCeti.iteratedFDerivAlong ℝ vs f x) (fderiv ℝ g x v))
        volume := (B.isBoundedBilinearMap.continuous.comp
          (hf_vs.continuous.prodMk hvg_cont)).integrable_of_hasCompactSupport
            (hasCompactSupport_bilinear_right B _ hvg_supp)
    have hint3 : Integrable (fun x ↦ B (TauCeti.iteratedFDerivAlong ℝ vs f x) (g x)) volume :=
      (B.isBoundedBilinearMap.continuous.comp
        (hf_vs.continuous.prodMk hg1.continuous)).integrable_of_hasCompactSupport
          (hasCompactSupport_bilinear_right B _ hg_supp)
    have hibp := integral_bilinear_fderiv_right_eq_neg_left_of_integrable hint1 hint2 hint3
      (fun x _ ↦ hf_vs.differentiable one_ne_zero x) (fun x _ ↦ hg1.differentiable one_ne_zero x)
    have h1 : ∫ x, B (TauCeti.iteratedFDerivAlong ℝ (v :: vs) f x) (g x) =
        -∫ x, B (TauCeti.iteratedFDerivAlong ℝ vs f x) (fderiv ℝ g x v) := by
      simpa only [← TauCeti.iteratedFDerivAlong_cons_apply] using neg_eq_iff_eq_neg.mp hibp.symm
    have hvg_cd : ContDiff ℝ vs.length (fun x ↦ fderiv ℝ g x v) :=
      (hg.fderiv_right (by simp)).clm_apply contDiff_const
    have h2 := ih (hf.of_le (by exact_mod_cast Nat.le_succ _)) hvg_cd hvg_supp
    have hrev : TauCeti.iteratedFDerivAlong ℝ (v :: vs).reverse g =
        TauCeti.iteratedFDerivAlong ℝ vs.reverse (fun x ↦ fderiv ℝ g x v) := by
      rw [List.reverse_cons, TauCeti.iteratedFDerivAlong_append, TauCeti.iteratedFDerivAlong_cons,
        TauCeti.iteratedFDerivAlong_nil]
    rw [h1, h2, hrev, List.length_cons, pow_succ', mul_smul, neg_one_smul]

/-- **Multi-index integration by parts**: if `f` is `C^{|α|}` and `g` is smooth with compact
support, then `∫ x, B (∂^α f x) (g x) = (-1)^|α| • ∫ x, B (f x) (∂^α g x)`. -/
theorem integral_iteratedPartialDeriv_bilinear_eq (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃) (α : Fin n → ℕ)
    {f : EuclideanSpace ℝ (Fin n) → F₁} {g : EuclideanSpace ℝ (Fin n) → F₂}
    (hf : ContDiff ℝ (∑ i, α i : ℕ) f) (hg : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    ∫ x, B (TauCeti.iteratedPartialDeriv α f x) (g x) =
      (-1 : ℝ) ^ (∑ i, α i) • ∫ x, B (f x) (TauCeti.iteratedPartialDeriv α g x) := by
  have hlen : (dirList n α).length = ∑ i, α i := dirList_length α
  have hg' : ContDiff ℝ (∑ i, α i : ℕ) g := hg.of_le (by simp)
  rw [iteratedPartialDeriv_eq_iteratedFDerivAlong, iteratedPartialDeriv_eq_iteratedFDerivAlong]
  have h := integral_iteratedFDerivAlong_bilinear_eq B (dirList n α)
    (by simpa [hlen] using hf) (by simpa [hlen] using hg') hg_supp
  have hperm : TauCeti.iteratedFDerivAlong ℝ (dirList n α).reverse g =
      TauCeti.iteratedFDerivAlong ℝ (dirList n α) g :=
    (List.reverse_perm _).iteratedFDerivAlong_eq hg' (by simp [hlen])
  simpa [hlen, hperm] using h

end IntegrationByParts

/-! ### Section 2: Constant-Coefficient Operators, Symbols, and Canceling Conditions -/

section ConstantCoeffOperators

variable {n k ℓ : ℕ} {V E F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Evaluation of a `k`-th order homogeneous constant-coefficient linear differential operator. -/
def constCoeffApply (A : TauCeti.MultiIndex n k → (V →L[ℝ] E))
    (u : EuclideanSpace ℝ (Fin n) → V) (x : EuclideanSpace ℝ (Fin n)) : E :=
  TauCeti.kthOrderApply (fun α _ ↦ A α) u x

theorem constCoeffApply_def (A : TauCeti.MultiIndex n k → (V →L[ℝ] E))
    (u : EuclideanSpace ℝ (Fin n) → V) (x : EuclideanSpace ℝ (Fin n)) :
    constCoeffApply A u x = TauCeti.kthOrderApply (fun α _ ↦ A α) u x := by rfl

/-- Expanded multi-index sum formula for `constCoeffApply`. -/
theorem constCoeffApply_eq_sum (A : TauCeti.MultiIndex n k → (V →L[ℝ] E))
    (u : EuclideanSpace ℝ (Fin n) → V) (x : EuclideanSpace ℝ (Fin n)) :
    constCoeffApply A u x =
      ∑ α : TauCeti.MultiIndex n k, A α (TauCeti.iteratedPartialDeriv α.1 u x) := by
  rw [constCoeffApply_def, TauCeti.kthOrderApply_def]

@[simp, grind =]
theorem constCoeffApply_zero (A : TauCeti.MultiIndex n k → (V →L[ℝ] E))
    (x : EuclideanSpace ℝ (Fin n)) :
    constCoeffApply A (0 : EuclideanSpace ℝ (Fin n) → V) x = 0 := by
  rw [constCoeffApply_def, TauCeti.kthOrderApply_zero]

/-- `constCoeffApply A` is additive at points where both inputs are `C^k`. -/
theorem constCoeffApply_add (A : TauCeti.MultiIndex n k → (V →L[ℝ] E))
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → V} {x : EuclideanSpace ℝ (Fin n)}
    (h₁ : ContDiffAt ℝ k u₁ x) (h₂ : ContDiffAt ℝ k u₂ x) :
    constCoeffApply A (u₁ + u₂) x = constCoeffApply A u₁ x + constCoeffApply A u₂ x := by
  simp only [constCoeffApply_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [iteratedPartialDeriv_add_fun α.1 (by rwa [α.2]) (by rwa [α.2]), map_add]

/-- `constCoeffApply A` respects real scalar multiplication at `C^k` points. -/
theorem constCoeffApply_smul (A : TauCeti.MultiIndex n k → (V →L[ℝ] E)) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → V} {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ k u x) :
    constCoeffApply A (c • u) x = c • constCoeffApply A u x := by
  simp only [constCoeffApply_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [iteratedPartialDeriv_smul_fun α.1 c (by rwa [α.2]), map_smul]

/-- `constCoeffApply A` preserves `C^∞` smoothness. -/
theorem contDiff_constCoeffApply (A : TauCeti.MultiIndex n k → (V →L[ℝ] E))
    {u : EuclideanSpace ℝ (Fin n) → V} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (constCoeffApply A u) := by
  have heq : constCoeffApply A u =
      fun x ↦ ∑ α : TauCeti.MultiIndex n k, A α (TauCeti.iteratedPartialDeriv α.1 u x) :=
    funext (constCoeffApply_eq_sum A u)
  rw [heq]
  exact ContDiff.sum fun α _ ↦
    (A α).contDiff.comp (contDiff_iteratedPartialDeriv_of_le α.1 (by simp) hu)

/-- The topological support of `constCoeffApply A u` is contained in `tsupport u`. -/
theorem tsupport_constCoeffApply_subset (A : TauCeti.MultiIndex n k → (V →L[ℝ] E))
    (u : EuclideanSpace ℝ (Fin n) → V) : tsupport (constCoeffApply A u) ⊆ tsupport u := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport u)
  by_contra hnu; apply hx; rw [constCoeffApply_eq_sum]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [image_eq_zero_of_notMem_tsupport
    fun hxα ↦ hnu (tsupport_iteratedPartialDeriv_subset α.1 u hxα), map_zero]

/-- `constCoeffApply A` preserves compact support. -/
theorem hasCompactSupport_constCoeffApply (A : TauCeti.MultiIndex n k → (V →L[ℝ] E))
    {u : EuclideanSpace ℝ (Fin n) → V} (hc : HasCompactSupport u) :
    HasCompactSupport (constCoeffApply A u) :=
  HasCompactSupport.of_support_subset_isCompact hc
    ((subset_tsupport _).trans (tsupport_constCoeffApply_subset A u))

/-- Predicate asserting that `P` agrees on `C_c^∞` maps with a `k`-th order homogeneous
constant-coefficient operator. -/
def IsConstantCoeffOp (n k : ℕ)
    (P : (EuclideanSpace ℝ (Fin n) → V) → (EuclideanSpace ℝ (Fin n) → E)) : Prop :=
  ∃ A : TauCeti.MultiIndex n k → (V →L[ℝ] E),
    ∀ u, ContDiff ℝ ∞ u → HasCompactSupport u → ∀ x, P u x = constCoeffApply A u x

theorem isConstantCoeffOp_def (n k : ℕ)
    (P : (EuclideanSpace ℝ (Fin n) → V) → (EuclideanSpace ℝ (Fin n) → E)) :
    IsConstantCoeffOp n k P =
      (∃ A : TauCeti.MultiIndex n k → (V →L[ℝ] E),
        ∀ u, ContDiff ℝ ∞ u → HasCompactSupport u → ∀ x, P u x = constCoeffApply A u x) := by rfl

@[simp, grind =]
theorem isConstantCoeffOp_iff (n k : ℕ)
    (P : (EuclideanSpace ℝ (Fin n) → V) → (EuclideanSpace ℝ (Fin n) → E)) :
    IsConstantCoeffOp n k P ↔
      ∃ A : TauCeti.MultiIndex n k → (V →L[ℝ] E),
        ∀ u, ContDiff ℝ ∞ u → HasCompactSupport u → ∀ x, P u x = constCoeffApply A u x := by rfl

/-- Every `constCoeffApply A` is a `k`-th order homogeneous constant-coefficient operator. -/
theorem isConstantCoeffOp_constCoeffApply (A : TauCeti.MultiIndex n k → (V →L[ℝ] E)) :
    IsConstantCoeffOp n k (constCoeffApply A) := ⟨A, fun _ _ _ _ ↦ rfl⟩

/-- Algebraic principal symbol `A(ξ) = ∑_{|α|=k} ξ^α A_α : V →L[ℝ] E`. -/
def constCoeffSymbol (A : TauCeti.MultiIndex n k → (V →L[ℝ] E))
    (ξ : EuclideanSpace ℝ (Fin n)) : V →L[ℝ] E :=
  ∑ α : TauCeti.MultiIndex n k, (∏ i : Fin n, ξ i ^ α.1 i) • A α

theorem constCoeffSymbol_def (A : TauCeti.MultiIndex n k → (V →L[ℝ] E))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    constCoeffSymbol A ξ =
      ∑ α : TauCeti.MultiIndex n k, (∏ i : Fin n, ξ i ^ α.1 i) • A α := by rfl

@[simp, grind =]
theorem constCoeffSymbol_apply (A : TauCeti.MultiIndex n k → (V →L[ℝ] E))
    (ξ : EuclideanSpace ℝ (Fin n)) (v : V) :
    constCoeffSymbol A ξ v =
      ∑ α : TauCeti.MultiIndex n k, (∏ i : Fin n, ξ i ^ α.1 i) • A α v := by
  simp [constCoeffSymbol_def]

/-- Positive homogeneity of degree `k` for `constCoeffSymbol A`. -/
theorem constCoeffSymbol_smul (A : TauCeti.MultiIndex n k → (V →L[ℝ] E))
    (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    constCoeffSymbol A (t • ξ) = t ^ k • constCoeffSymbol A ξ := by
  simp only [constCoeffSymbol_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hprod : (∏ i : Fin n, (t • ξ) i ^ α.1 i) = t ^ k * ∏ i : Fin n, ξ i ^ α.1 i := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, α.2]
  rw [hprod, mul_smul]

/-- A `k`-th order operator `A` is **injectively elliptic** if `ker A(ξ) = ⊥` for all `ξ ≠ 0`. -/
def IsInjectivelyElliptic (A : TauCeti.MultiIndex n k → (V →L[ℝ] E)) : Prop :=
  ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
    LinearMap.ker (constCoeffSymbol A ξ).toLinearMap = ⊥

theorem isInjectivelyElliptic_def (A : TauCeti.MultiIndex n k → (V →L[ℝ] E)) :
    IsInjectivelyElliptic A =
      (∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
        LinearMap.ker (constCoeffSymbol A ξ).toLinearMap = ⊥) := by rfl

@[simp, grind =]
theorem isInjectivelyElliptic_iff (A : TauCeti.MultiIndex n k → (V →L[ℝ] E)) :
    IsInjectivelyElliptic A ↔
      ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → Function.Injective (constCoeffSymbol A ξ) :=
  forall₂_congr fun _ _ ↦ LinearMap.ker_eq_bot

/-- A `k`-th order operator `A` is **canceling** if `⋂_{ξ ≠ 0} ran A(ξ) = {0}`. -/
def IsCanceling (A : TauCeti.MultiIndex n k → (V →L[ℝ] E)) : Prop :=
  (⨅ ξ ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
    LinearMap.range (constCoeffSymbol A ξ).toLinearMap) = ⊥

theorem isCanceling_def (A : TauCeti.MultiIndex n k → (V →L[ℝ] E)) :
    IsCanceling A =
      ((⨅ ξ ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
        LinearMap.range (constCoeffSymbol A ξ).toLinearMap) = ⊥) := by rfl

@[simp, grind =]
theorem isCanceling_iff (A : TauCeti.MultiIndex n k → (V →L[ℝ] E)) :
    IsCanceling A ↔
      ∀ e : E, (∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
        e ∈ LinearMap.range (constCoeffSymbol A ξ).toLinearMap) → e = 0 := by
  rw [isCanceling_def, Submodule.eq_bot_iff]
  simp only [Submodule.mem_iInf, Set.mem_compl_iff, Set.mem_singleton_iff]

/-- Existential characterization of `IsCanceling`. -/
theorem isCanceling_iff_forall_exists (A : TauCeti.MultiIndex n k → (V →L[ℝ] E)) :
    IsCanceling A ↔
      ∀ e : E, (∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → ∃ v : V, constCoeffSymbol A ξ v = e) →
        e = 0 := by
  simp only [isCanceling_iff, LinearMap.mem_range, ContinuousLinearMap.coe_coe]

/-- An `ℓ`-th order operator `L` is **cocanceling** if `⋂_{ξ ≠ 0} ker L(ξ) = {0}`. -/
def IsCocanceling (L : TauCeti.MultiIndex n ℓ → (E →L[ℝ] F)) : Prop :=
  (⨅ ξ ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
    LinearMap.ker (constCoeffSymbol L ξ).toLinearMap) = ⊥

theorem isCocanceling_def (L : TauCeti.MultiIndex n ℓ → (E →L[ℝ] F)) :
    IsCocanceling L =
      ((⨅ ξ ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
        LinearMap.ker (constCoeffSymbol L ξ).toLinearMap) = ⊥) := by rfl

@[simp, grind =]
theorem isCocanceling_iff (L : TauCeti.MultiIndex n ℓ → (E →L[ℝ] F)) :
    IsCocanceling L ↔
      ∀ e : E, (∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → constCoeffSymbol L ξ e = 0) → e = 0 := by
  rw [isCocanceling_def, Submodule.eq_bot_iff]
  simp only [Submodule.mem_iInf, Set.mem_compl_iff, Set.mem_singleton_iff, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

/-- Any operator `A` annihilated by a cocanceling operator `L` at the symbol level is canceling. -/
theorem IsCocanceling.isCanceling_of_comp_eq_zero
    {A : TauCeti.MultiIndex n k → (V →L[ℝ] E)} {L : TauCeti.MultiIndex n ℓ → (E →L[ℝ] F)}
    (hL : IsCocanceling L)
    (hcomp : ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      (constCoeffSymbol L ξ).comp (constCoeffSymbol A ξ) = 0) : IsCanceling A := by
  rw [isCanceling_iff_forall_exists]; intro e he; rw [isCocanceling_iff] at hL
  refine hL e fun ξ hξ ↦ ?_; obtain ⟨v, rfl⟩ := he ξ hξ; exact DFunLike.congr_fun (hcomp ξ hξ) v

private def compCoeff (A : TauCeti.MultiIndex n k → (V →L[ℝ] E))
    (L : TauCeti.MultiIndex n ℓ → (E →L[ℝ] F)) (γ : TauCeti.MultiIndex n (k + ℓ)) :
    V →L[ℝ] F :=
  ∑ β : TauCeti.MultiIndex n ℓ, ∑ α : TauCeti.MultiIndex n k,
    if α.1 + β.1 = γ.1 then (L β).comp (A α) else 0

private theorem sum_comp_group {M : Type*} [AddCommMonoid M]
    (g : TauCeti.MultiIndex n ℓ → TauCeti.MultiIndex n k → M) :
    (∑ β : TauCeti.MultiIndex n ℓ, ∑ α : TauCeti.MultiIndex n k, g β α) =
      ∑ γ : TauCeti.MultiIndex n (k + ℓ),
        ∑ β : TauCeti.MultiIndex n ℓ, ∑ α : TauCeti.MultiIndex n k,
          if α.1 + β.1 = γ.1 then g β α else 0 := by
  have hsplit : ∀ β α,
      g β α = ∑ γ : TauCeti.MultiIndex n (k + ℓ), if α.1 + β.1 = γ.1 then g β α else 0 := by
    intro β α
    let γ₀ : TauCeti.MultiIndex n (k + ℓ) :=
      ⟨α.1 + β.1, by simp [Pi.add_apply, Finset.sum_add_distrib, α.2, β.2]⟩
    have hsingle : (∑ γ : TauCeti.MultiIndex n (k + ℓ), if α.1 + β.1 = γ.1 then g β α else 0) =
        if α.1 + β.1 = γ₀.1 then g β α else 0 :=
      Finset.sum_eq_single γ₀
        (fun γ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hne)
        (fun hm ↦ absurd (Finset.mem_univ γ₀) hm)
    exact (hsingle.trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)).symm
  calc (∑ β : TauCeti.MultiIndex n ℓ, ∑ α : TauCeti.MultiIndex n k, g β α)
      = ∑ β : TauCeti.MultiIndex n ℓ, ∑ α : TauCeti.MultiIndex n k,
          ∑ γ : TauCeti.MultiIndex n (k + ℓ), if α.1 + β.1 = γ.1 then g β α else 0 :=
        Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ hsplit β α
    _ = ∑ β : TauCeti.MultiIndex n ℓ, ∑ γ : TauCeti.MultiIndex n (k + ℓ),
          ∑ α : TauCeti.MultiIndex n k, if α.1 + β.1 = γ.1 then g β α else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ γ : TauCeti.MultiIndex n (k + ℓ),
          ∑ β : TauCeti.MultiIndex n ℓ, ∑ α : TauCeti.MultiIndex n k,
            if α.1 + β.1 = γ.1 then g β α else 0 :=
        Finset.sum_comm

private theorem constCoeffSymbol_comp_eq_sum
    (A : TauCeti.MultiIndex n k → (V →L[ℝ] E))
    (L : TauCeti.MultiIndex n ℓ → (E →L[ℝ] F)) (ξ : EuclideanSpace ℝ (Fin n)) :
    (constCoeffSymbol L ξ).comp (constCoeffSymbol A ξ) =
      ∑ γ : TauCeti.MultiIndex n (k + ℓ), (∏ i : Fin n, ξ i ^ γ.1 i) • compCoeff A L γ := by
  have hexpand : (constCoeffSymbol L ξ).comp (constCoeffSymbol A ξ) =
      ∑ β : TauCeti.MultiIndex n ℓ, ∑ α : TauCeti.MultiIndex n k,
        (∏ i : Fin n, ξ i ^ (α.1 i + β.1 i)) • (L β).comp (A α) := by
    ext v
    rw [ContinuousLinearMap.comp_apply, constCoeffSymbol_apply]
    calc ∑ β : TauCeti.MultiIndex n ℓ, (∏ i, ξ i ^ β.1 i) • L β ((constCoeffSymbol A ξ) v)
        = ∑ β : TauCeti.MultiIndex n ℓ, ∑ α : TauCeti.MultiIndex n k,
            ((∏ i, ξ i ^ α.1 i) * (∏ i, ξ i ^ β.1 i)) • L β (A α v) := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [constCoeffSymbol_apply, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [map_smul, smul_smul, mul_comm]
      _ = (∑ β : TauCeti.MultiIndex n ℓ, ∑ α : TauCeti.MultiIndex n k,
            (∏ i : Fin n, ξ i ^ (α.1 i + β.1 i)) • (L β).comp (A α)) v := by
          simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply]
          refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
          rw [← Finset.prod_mul_distrib]; congr 1
          exact Finset.prod_congr rfl fun i _ ↦ (pow_add (ξ i) (α.1 i) (β.1 i)).symm
  rw [hexpand, sum_comp_group]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  simp only [compCoeff, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs with h
  · rw [← h]; rfl
  · simp

private theorem compCoeff_eq_zero_of_symbol_comp_eq_zero
    {A : TauCeti.MultiIndex n k → (V →L[ℝ] E)} {L : TauCeti.MultiIndex n ℓ → (E →L[ℝ] F)}
    (h : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (constCoeffSymbol L ξ).comp (constCoeffSymbol A ξ) = 0)
    (γ : TauCeti.MultiIndex n (k + ℓ)) : compCoeff A L γ = 0 := by
  classical
  ext v; refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_
  let P : MvPolynomial (Fin n) ℝ :=
    ∑ δ : TauCeti.MultiIndex n (k + ℓ),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm δ.1) (φ (compCoeff A L δ v))
  have hP_eval : ∀ x : Fin n → ℝ, MvPolynomial.eval x P = 0 := fun x ↦ by
    let ξ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hsym := DFunLike.congr_fun (h ξ) v
    rw [constCoeffSymbol_comp_eq_sum] at hsym
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, zero_apply] at hsym
    have hφ := congrArg φ hsym; rw [map_zero, map_sum] at hφ; rw [← hφ]
    simp only [P, map_sum, MvPolynomial.eval_monomial, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    have hprod : (Finsupp.equivFunOnFinite.symm δ.1).prod (fun i e ↦ x i ^ e) =
        ∏ i : Fin n, ξ i ^ δ.1 i := by rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]; rfl
    rw [hprod, mul_comm]
  have hP_zero : P = 0 := MvPolynomial.funext fun x ↦ by simpa using hP_eval x
  have hcoeff := congrArg
    (fun p : MvPolynomial (Fin n) ℝ ↦ p.coeff (Finsupp.equivFunOnFinite.symm γ.1)) hP_zero
  simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    AddMonoidAlgebra.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single γ] at hcoeff
  · simpa using hcoeff
  · intro δ _ hne
    have hne' : Finsupp.equivFunOnFinite.symm δ.1 ≠ Finsupp.equivFunOnFinite.symm γ.1 :=
      fun heq ↦ hne (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective heq))
    simp [hne']
  · intro hm; exact absurd (Finset.mem_univ γ) hm

/-- **Polynomial symbol annihilator theorem**: if `(constCoeffSymbol L ξ).comp
(constCoeffSymbol A ξ) = 0` for all `ξ : ℝⁿ`, then `constCoeffApply L (constCoeffApply A u) = 0`
for every `C^∞` map `u : ℝⁿ → V`. -/
theorem constCoeffApply_comp_eq_zero_of_symbol_comp_eq_zero
    {A : TauCeti.MultiIndex n k → (V →L[ℝ] E)} {L : TauCeti.MultiIndex n ℓ → (E →L[ℝ] F)}
    (h : ∀ ξ : EuclideanSpace ℝ (Fin n),
      (constCoeffSymbol L ξ).comp (constCoeffSymbol A ξ) = 0)
    {u : EuclideanSpace ℝ (Fin n) → V} (hu : ContDiff ℝ ∞ u) :
    constCoeffApply L (constCoeffApply A u) = 0 := by
  ext x
  have hu' : ContDiffAt ℝ (k + ℓ : ℕ) u x := hu.contDiffAt.of_le (by simp)
  have hcomp_eq : constCoeffApply L (constCoeffApply A u) x =
      ∑ γ : TauCeti.MultiIndex n (k + ℓ),
        compCoeff A L γ (TauCeti.iteratedPartialDeriv γ.1 u x) := by
    rw [constCoeffApply_eq_sum]
    have hterm : ∀ β : TauCeti.MultiIndex n ℓ,
        L β (TauCeti.iteratedPartialDeriv β.1 (constCoeffApply A u) x) =
          ∑ α : TauCeti.MultiIndex n k,
            (L β).comp (A α) (TauCeti.iteratedPartialDeriv (α.1 + β.1) u x) := fun β ↦ by
      have heq_Au : constCoeffApply A u =
          fun y ↦ ∑ α : TauCeti.MultiIndex n k, A α (TauCeti.iteratedPartialDeriv α.1 u y) :=
        funext (constCoeffApply_eq_sum A u)
      have hα_cd : ∀ α : TauCeti.MultiIndex n k,
          ContDiffAt ℝ (∑ i, β.1 i : ℕ) (TauCeti.iteratedPartialDeriv α.1 u) x := fun α ↦
        contDiffAt_iteratedPartialDeriv_of_le α.1 (by rw [α.2, β.2]; exact_mod_cast le_rfl) hu'
      have hsummand : ∀ α ∈ (Finset.univ : Finset (TauCeti.MultiIndex n k)),
          ContDiffAt ℝ (∑ i, β.1 i : ℕ)
            (fun y ↦ A α (TauCeti.iteratedPartialDeriv α.1 u y)) x := fun α _ ↦
        (A α).contDiff.contDiffAt.comp x (hα_cd α)
      rw [heq_Au, iteratedPartialDeriv_sum_fun Finset.univ β.1 hsummand, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [iteratedPartialDeriv_clm_comp (A α) β.1 (hα_cd α)]
      have hba : ∑ i, β.1 i + ∑ i, α.1 i = k + ℓ := by rw [β.2, α.2, add_comm]
      rw [← iteratedPartialDeriv_add_index β.1 α.1 (by rwa [hba]), add_comm β.1 α.1]; rfl
    simp_rw [hterm]
    rw [sum_comp_group]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp only [compCoeff, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    split_ifs with hγ <;> simp [hγ]
  rw [hcomp_eq, Pi.zero_apply]
  refine Finset.sum_eq_zero fun γ _ ↦ ?_
  rw [compCoeff_eq_zero_of_symbol_comp_eq_zero h γ, zero_apply]

end ConstantCoeffOperators

/-! ### Section 3: Canonical First-Order Witnesses (`gradOp` and `curl2DOp`) -/

section Witnesses

private theorem constCoeffApply_one_eq {n : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : TauCeti.MultiIndex n 1 → (V →L[ℝ] E))
    (u : EuclideanSpace ℝ (Fin n) → V) (x : EuclideanSpace ℝ (Fin n)) :
    constCoeffApply A u x =
      ∑ i : Fin n, A (TauCeti.MultiIndex.single i) (TauCeti.coordDeriv i u x) := by
  rw [constCoeffApply_eq_sum]
  refine Fintype.sum_equiv (TauCeti.MultiIndex.singleEquiv n).symm _ _ fun α ↦ ?_
  have hα : TauCeti.MultiIndex.single ((TauCeti.MultiIndex.singleEquiv n).symm α) = α := by
    rw [← TauCeti.MultiIndex.singleEquiv_apply,
      (TauCeti.MultiIndex.singleEquiv n).apply_symm_apply]
  conv_lhs => rw [← hα, TauCeti.iteratedPartialDeriv_single, ← TauCeti.coordDeriv_def]

private theorem constCoeffSymbol_one_eq {n : ℕ} {V E : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : TauCeti.MultiIndex n 1 → (V →L[ℝ] E)) (ξ : EuclideanSpace ℝ (Fin n)) (v : V) :
    constCoeffSymbol A ξ v = ∑ i : Fin n, ξ i • A (TauCeti.MultiIndex.single i) v := by
  rw [constCoeffSymbol_apply]
  refine Fintype.sum_equiv (TauCeti.MultiIndex.singleEquiv n).symm _ _ fun α ↦ ?_
  have hα : TauCeti.MultiIndex.single ((TauCeti.MultiIndex.singleEquiv n).symm α) = α := by
    rw [← TauCeti.MultiIndex.singleEquiv_apply,
      (TauCeti.MultiIndex.singleEquiv n).apply_symm_apply]
  conv_lhs => rw [← hα]
  congr 1; rw [Finset.prod_eq_single ((TauCeti.MultiIndex.singleEquiv n).symm α)]
  · simp
  · intro j _ hj; simp [TauCeti.MultiIndex.single_apply, hj]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Coefficient family of the first-order scalar gradient operator `∇ : (ℝⁿ → ℝ) → (ℝⁿ → ℝⁿ)`. -/
def gradOp (n : ℕ) : TauCeti.MultiIndex n 1 → (ℝ →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  fun α ↦ (1 : ℝ →L[ℝ] ℝ).smulRight
    (EuclideanSpace.single ((TauCeti.MultiIndex.singleEquiv n).symm α) 1)

theorem gradOp_def (n : ℕ) (α : TauCeti.MultiIndex n 1) :
    gradOp n α = (1 : ℝ →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single ((TauCeti.MultiIndex.singleEquiv n).symm α) 1) := by rfl

@[simp, grind =]
theorem gradOp_single_apply (n : ℕ) (i : Fin n) (c : ℝ) :
    gradOp n (TauCeti.MultiIndex.single i) c = c • EuclideanSpace.single i 1 := by
  simp [gradOp_def]

/-- Action of `gradOp n` recovers the coordinate gradient sum `∑ i, (∂_i u x) • e_i`. -/
theorem constCoeffApply_gradOp (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    constCoeffApply (gradOp n) u x =
      ∑ i : Fin n, TauCeti.coordDeriv i u x • EuclideanSpace.single i 1 := by
  rw [constCoeffApply_one_eq]; simp

/-- The principal symbol of `gradOp n` is scalar multiplication `c ↦ c • ξ`. -/
theorem constCoeffSymbol_gradOp (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    constCoeffSymbol (gradOp n) ξ c = c • ξ := by
  rw [constCoeffSymbol_one_eq]
  have hbasis : (∑ i : Fin n, ξ i • EuclideanSpace.single i (1 : ℝ)) = ξ := by
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' ξ
  calc ∑ i : Fin n, ξ i • gradOp n (TauCeti.MultiIndex.single i) c
      = ∑ i : Fin n, c • (ξ i • EuclideanSpace.single i (1 : ℝ)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [gradOp_single_apply, smul_comm]
    _ = c • ∑ i : Fin n, ξ i • EuclideanSpace.single i (1 : ℝ) := (Finset.smul_sum).symm
    _ = c • ξ := by rw [hbasis]

/-- For every dimension `n`, the gradient operator `gradOp n` is injectively elliptic. -/
theorem isInjectivelyElliptic_gradOp (n : ℕ) : IsInjectivelyElliptic (gradOp n) := by
  rw [isInjectivelyElliptic_iff]; intro ξ hξ c₁ c₂ h
  rw [constCoeffSymbol_gradOp, constCoeffSymbol_gradOp] at h
  have h' : (c₁ - c₂) • ξ = 0 := by rw [sub_smul, sub_eq_zero]; exact h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hξ)

/-- In every dimension `n ≥ 2`, the gradient operator `gradOp n` is canceling. -/
theorem isCanceling_gradOp {n : ℕ} (hn : 2 ≤ n) : IsCanceling (gradOp n) := by
  rw [isCanceling_iff_forall_exists]; intro e he
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hξ₀ : EuclideanSpace.single i₀ (1 : ℝ) ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) h; simp at this
  have hξ₁ : EuclideanSpace.single i₁ (1 : ℝ) ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₁) h; simp at this
  obtain ⟨c₀, hc₀⟩ := he (EuclideanSpace.single i₀ 1) hξ₀
  obtain ⟨c₁, hc₁⟩ := he (EuclideanSpace.single i₁ 1) hξ₁
  rw [constCoeffSymbol_gradOp] at hc₀ hc₁
  ext j; by_cases hj : j = i₀
  · subst hj; simpa [PiLp.single_apply, h01] using
      (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) hc₁).symm
  · simpa [PiLp.single_apply, hj] using
      (congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hc₀).symm

/-- Coefficient family of the 2D scalar curl operator `curl(u) = ∂₀ u₁ - ∂₁ u₀`. -/
def curl2DOp : TauCeti.MultiIndex 2 1 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  fun α ↦ if (TauCeti.MultiIndex.singleEquiv 2).symm α = 0
    then PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    else -PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0

theorem curl2DOp_def (α : TauCeti.MultiIndex 2 1) :
    curl2DOp α = if (TauCeti.MultiIndex.singleEquiv 2).symm α = 0
      then PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
      else -PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 := by rfl

@[simp, grind =]
theorem curl2DOp_single_zero (v : EuclideanSpace ℝ (Fin 2)) :
    curl2DOp (TauCeti.MultiIndex.single 0) v = v 1 := by simp [curl2DOp_def]

@[simp, grind =]
theorem curl2DOp_single_one (v : EuclideanSpace ℝ (Fin 2)) :
    curl2DOp (TauCeti.MultiIndex.single 1) v = -v 0 := by simp [curl2DOp_def]

/-- Action of `curl2DOp` recovers `∂₀ u₁ - ∂₁ u₀`. -/
theorem constCoeffApply_curl2DOp (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    constCoeffApply curl2DOp u x = TauCeti.coordDeriv 0 u x 1 - TauCeti.coordDeriv 1 u x 0 := by
  rw [constCoeffApply_one_eq, Fin.sum_univ_two, curl2DOp_single_zero, curl2DOp_single_one,
    sub_eq_add_neg]

/-- Principal symbol of `curl2DOp`: `(ξ, v) ↦ ξ₀ v₁ - ξ₁ v₀`. -/
theorem constCoeffSymbol_curl2DOp (ξ v : EuclideanSpace ℝ (Fin 2)) :
    constCoeffSymbol curl2DOp ξ v = ξ 0 * v 1 - ξ 1 * v 0 := by
  rw [constCoeffSymbol_one_eq, Fin.sum_univ_two, curl2DOp_single_zero, curl2DOp_single_one]
  simp [smul_eq_mul]; ring

/-- The 2D curl operator `curl2DOp` is cocanceling. -/
theorem isCocanceling_curl2DOp : IsCocanceling curl2DOp := by
  rw [isCocanceling_iff]; intro e he
  have hξ₀ : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
    intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp at this
  have hξ₁ : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ≠ 0 := by
    intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0; simp at this
  have he1 := he (EuclideanSpace.single 0 1) hξ₀
  have he0 := he (EuclideanSpace.single 1 1) hξ₁
  rw [constCoeffSymbol_curl2DOp] at he1 he0
  simp only [PiLp.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte, zero_ne_one, one_mul,
    zero_mul, sub_zero, zero_sub, neg_eq_zero] at he1 he0
  ext i; fin_cases i <;> simp [he0, he1]

/-- `curl2DOp` annihilates `gradOp 2` at the symbol level, hence `curl(∇u) = 0` for smooth `u`. -/
theorem curl2DOp_comp_gradOp {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ ∞ u) :
    constCoeffApply curl2DOp (constCoeffApply (gradOp 2) u) = 0 := by
  refine constCoeffApply_comp_eq_zero_of_symbol_comp_eq_zero (fun ξ ↦ ?_) hu
  ext; simp only [ContinuousLinearMap.comp_apply, constCoeffSymbol_curl2DOp,
    constCoeffSymbol_gradOp, PiLp.smul_apply, smul_eq_mul, zero_apply]; ring

end Witnesses

end CancelingOperator
