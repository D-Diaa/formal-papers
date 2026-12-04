/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Combinatorial.MultilinearExtension
public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import PaperLib.Optimization.Combinatorial.MultilinearCalculus
import PaperLib.Optimization.Combinatorial.PipageRounding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DR-Submodular Multilinear Geometry, Continuous Greedy, Matroid Pipage, and Frank Separation

This module establishes four foundational results in continuous and discrete submodular
optimization, all proved from standard Lean axioms:

1. **Multilinear extension DR-submodularity, up-concavity, negative cross-partials, and swap
   convexity (`Optimization.ADMMMultilinearNetCode.multilinearExtension_upConcave_crossNeg`)**:
   unified second-order and directional curvature theorem for `Optimization.multilinearExtension f`
   of any submodular set function `f : Finset E → ℝ`, together with general continuous
   DR-submodular directional concavity and gradient domination lemmas.
2. **Downward-closed box polytopes and the continuous greedy `(1 - 1/e)` theorem
   (`Optimization.ADMMMultilinearNetCode.IsDownwardClosedBoxPolytope`,
   `Optimization.ADMMMultilinearNetCode.calinescuContinuousGreedy_oneSubInvE`)**:
   characterization of downward-closed convex polytopes inside `[0, 1]^E` (including capped
   polymatroids and matroid independence polytopes) and the Calinescu–Chekuri–Pál–Vondrák
   `(1 - e⁻¹)` continuous greedy differential inequality and endpoint approximation bound over
   any downward-closed box polytope.
3. **Zero-loss deterministic pipage rounding over any finite matroid base polytope
   (`Optimization.ADMMMultilinearNetCode.matroidBasePolytope_pipageRounding_zeroLoss`)**:
   for every finite matroid `M : Matroid E`, submodular `f : Finset E → ℝ`, and fractional point
   `x` in the matroid base polyhedron `basePolyhedron (fun S ↦ (M.rk (S : Set E) : ℝ))`, there
   exists a matroid base `B : Finset E` with `Optimization.multilinearExtension f x ≤ f B`, proved
   by tight-set uncrossing along minimal fractional tight sets and swap convexity.
4. **Frank's discrete separation theorem
   (`Optimization.ADMMMultilinearNetCode.frankDiscreteSeparation_submodularSup`)**:
   over any linearly ordered abelian group `K` (with explicit corollaries for `ℝ` and `ℤ`),
   whenever a normalized supermodular function `g` lies pointwise below a normalized submodular
   function `h`, there exists an additive modular function `m : E → K` sandwiched between `g` and
   `h` on every finite subset.

## Main declarations

* `Optimization.ADMMMultilinearNetCode.drSubmodular_concaveOn_line_nonneg`,
  `Optimization.ADMMMultilinearNetCode.drSubmodular_gradient_domination_of_le`,
  `Optimization.ADMMMultilinearNetCode.drSubmodular_gradient_domination_monotone`,
  `Optimization.ADMMMultilinearNetCode.multilinearExtension_upConcave_crossNeg`.
* `Optimization.ADMMMultilinearNetCode.IsDownwardClosedBoxPolytope`,
  `Optimization.ADMMMultilinearNetCode.isDownwardClosedBoxPolytope_polymatroid_inter_box`,
  `Optimization.ADMMMultilinearNetCode.isDownwardClosedBoxPolytope_matroidIndepPolytope`,
  `Optimization.ADMMMultilinearNetCode.calinescuContinuousGreedy_oneSubInvE`.
* `Optimization.ADMMMultilinearNetCode.matroidBasePolytope_pipageRounding_zeroLoss`.
* `Optimization.ADMMMultilinearNetCode.frankDiscreteSeparation_submodularSup`,
  `Optimization.ADMMMultilinearNetCode.frankDiscreteSeparation_real`,
  `Optimization.ADMMMultilinearNetCode.frankDiscreteSeparation_int`.
-/

public section

namespace Optimization.ADMMMultilinearNetCode

/-! ### Section 1: Continuous DR-Submodular Curvature and Multilinear Geometry -/

/-- Directional concavity along any nonnegative step `d ≥ 0` inside `[l, u]` for a continuous
DR-submodular function `F`. -/
theorem drSubmodular_concaveOn_line_nonneg {E : Type*} [Finite E] [DecidableEq E]
    {l u : E → ℝ} {F : (E → ℝ) → ℝ} (hF : Optimization.IsDRSubmodularOn (Set.Icc l u) F)
    (hcont : ContinuousOn F (Set.Icc l u)) {x d : E → ℝ} (hx : x ∈ Set.Icc l u) (hd : 0 ≤ d)
    (hxd : x + d ∈ Set.Icc l u) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ F (x + t • d)) := by
  have := Fintype.ofFinite E
  exact hF.concaveOn_line_nonneg hcont hx hd hxd

/-- Upward gradient domination for a continuous DR-submodular function on `[l, u]`: whenever
`x ≤ z` in `[l, u]` and `F` is Fréchet differentiable at `x`,
`F z - F x ≤ ∑ e, (z e - x e) * fderiv ℝ F x (Pi.single e 1)`. -/
theorem drSubmodular_gradient_domination_of_le {E : Type*} [Fintype E] [DecidableEq E]
    {l u : E → ℝ} {F : (E → ℝ) → ℝ} (hF : Optimization.IsDRSubmodularOn (Set.Icc l u) F)
    (hcont : ContinuousOn F (Set.Icc l u)) {x z : E → ℝ} (hx : x ∈ Set.Icc l u)
    (hz : z ∈ Set.Icc l u) (hxz : x ≤ z) (hdiff : DifferentiableAt ℝ F x) :
    F z - F x ≤ ∑ e : E, (z e - x e) * fderiv ℝ F x (Pi.single e 1) := by
  have hle := hF.sub_le_fderiv_of_le hcont hx hz hxz hdiff
  have hdecomp : z - x = ∑ e : E, (z e - x e) • Pi.single e (1 : ℝ) := by
    ext e
    simp [Finset.sum_apply, Pi.single_apply]
  have hfderiv : fderiv ℝ F x (z - x) = ∑ e : E, (z e - x e) * fderiv ℝ F x (Pi.single e 1) := by
    conv_lhs => rw [hdecomp]
    simp [map_sum, map_smul, smul_eq_mul]
  rwa [hfderiv] at hle

/-- Monotone DR-submodular gradient domination on the unit cube `[0, 1]^E`: if `F` is continuous,
monotone, and DR-submodular on `[0, 1]^E`, differentiable at `x ∈ [0, 1]^E` with nonnegative
partial derivatives, then for every `y ∈ [0, 1]^E`,
`F y - F x ≤ ∑ e, y e * fderiv ℝ F x (Pi.single e 1)`. -/
theorem drSubmodular_gradient_domination_monotone {E : Type*} [Fintype E] [DecidableEq E]
    {F : (E → ℝ) → ℝ} (hF : Optimization.IsDRSubmodularOn (Set.Icc (0 : E → ℝ) 1) F)
    (hcont : ContinuousOn F (Set.Icc (0 : E → ℝ) 1))
    (hmono : MonotoneOn F (Set.Icc (0 : E → ℝ) 1))
    {x y : E → ℝ} (hx : x ∈ Set.Icc (0 : E → ℝ) 1) (hy : y ∈ Set.Icc (0 : E → ℝ) 1)
    (hdiff : DifferentiableAt ℝ F x)
    (hgrad : ∀ e : E, 0 ≤ fderiv ℝ F x (Pi.single e 1)) :
    F y - F x ≤ ∑ e : E, y e * fderiv ℝ F x (Pi.single e 1) := by
  have hsup_mem : x ⊔ y ∈ Set.Icc (0 : E → ℝ) 1 := by
    refine ⟨fun e ↦ le_trans (hx.1 e) (le_sup_left : x e ≤ (x ⊔ y) e), fun e ↦ ?_⟩
    exact sup_le (hx.2 e) (hy.2 e)
  have hFy_le : F y ≤ F (x ⊔ y) := hmono hy hsup_mem le_sup_right
  have hdom := drSubmodular_gradient_domination_of_le hF hcont hx hsup_mem le_sup_left hdiff
  have hsum_le : ∑ e : E, ((x ⊔ y) e - x e) * fderiv ℝ F x (Pi.single e 1) ≤
      ∑ e : E, y e * fderiv ℝ F x (Pi.single e 1) := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (hgrad e)
    have hxe : 0 ≤ x e := hx.1 e
    have hye : 0 ≤ y e := hy.1 e
    change max (x e) (y e) - x e ≤ y e
    rcases le_total (x e) (y e) with hxy | hyx
    · rw [max_eq_right hxy]; linarith
    · rw [max_eq_left hyx]; linarith
  linarith

/-- Unified second-order and directional curvature theorem for the multilinear extension
`Optimization.multilinearExtension f` of any submodular set function `f : Finset E → ℝ`:
(a) `Optimization.multilinearExtension f` is DR-submodular on `[0, 1]^E` and all off-diagonal
second partial derivatives are nonpositive on `[0, 1]^E`;
(b) it is concave along every nonnegative ray segment `[x, x + d] ⊆ [0, 1]^E`;
(c) it is globally convex along every coordinate-swap line `t ↦ x + t • (e_i - e_j)` (`i ≠ j`)
based at any `x ∈ [0, 1]^E`. -/
theorem multilinearExtension_upConcave_crossNeg {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f) :
    (Optimization.IsDRSubmodularOn (Set.Icc (0 : E → ℝ) 1) (Optimization.multilinearExtension f) ∧
      ∀ x ∈ Set.Icc (0 : E → ℝ) 1, ∀ i j : E, i ≠ j →
        fderiv ℝ (fun z ↦ fderiv ℝ (Optimization.multilinearExtension f) z (Pi.single i 1))
          x (Pi.single j 1) ≤ 0) ∧
    (∀ x d : E → ℝ, x ∈ Set.Icc (0 : E → ℝ) 1 → 0 ≤ d → x + d ∈ Set.Icc (0 : E → ℝ) 1 →
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun t ↦ Optimization.multilinearExtension f (x + t • d))) ∧
    (∀ x : E → ℝ, x ∈ Set.Icc (0 : E → ℝ) 1 → ∀ i j : E, i ≠ j →
      ConvexOn ℝ Set.univ
        (fun t : ℝ ↦ Optimization.multilinearExtension f
          (x + t • (Pi.single i 1 - Pi.single j 1)))) := by
  have hdr : Optimization.IsDRSubmodularOn (Set.Icc (0 : E → ℝ) 1)
      (Optimization.multilinearExtension f) :=
    Optimization.isDRSubmodularOn_Icc_multilinearExtension_iff.mpr hf
  have hcross : ∀ x ∈ Set.Icc (0 : E → ℝ) 1, ∀ i j : E, i ≠ j →
      fderiv ℝ (fun z ↦ fderiv ℝ (Optimization.multilinearExtension f) z (Pi.single i 1))
        x (Pi.single j 1) ≤ 0 := by
    have hiff := Optimization.isDRSubmodularOn_Icc_iff_secondPartial_nonpos
      (l := (0 : E → ℝ)) (u := (1 : E → ℝ)) (fun _ ↦ zero_lt_one)
      (fun z _ ↦ Optimization.differentiable_multilinearExtension f z)
      (fun i z _ ↦ Optimization.differentiable_fderiv_multilinearExtension_single f i z)
    intro x hx i j _
    exact (hiff.mp hdr) x hx i j
  refine ⟨⟨hdr, hcross⟩, ?_, ?_⟩
  · intro x d hx hd hxd
    exact hdr.concaveOn_line_nonneg (Optimization.continuous_multilinearExtension f).continuousOn
      hx hd hxd
  · intro x hx i j hij
    exact hf.convexOn_multilinearExtension_swap (fun e ↦ ⟨hx.1 e, hx.2 e⟩) hij

/-! ### Section 2: Downward-Closed Box Polytopes and Continuous Greedy `(1 - 1/e)` -/

/-- A subset `P ⊆ (E → ℝ)` is a downward-closed box polytope if it is a convex subset of the unit
cube `[0, 1]^E` containing `0` and closed under coordinatewise decrease within the nonnegative
orthant. -/
@[expose] def IsDownwardClosedBoxPolytope {E : Type*} (P : Set (E → ℝ)) : Prop :=
  P ⊆ Set.Icc 0 1 ∧ Convex ℝ P ∧ (0 : E → ℝ) ∈ P ∧
    ∀ ⦃x : E → ℝ⦄, x ∈ P → ∀ ⦃y : E → ℝ⦄, 0 ≤ y → y ≤ x → y ∈ P

/-- Definitional unfolding of `IsDownwardClosedBoxPolytope`. -/
theorem isDownwardClosedBoxPolytope_def {E : Type*} (P : Set (E → ℝ)) :
    IsDownwardClosedBoxPolytope P =
      (P ⊆ Set.Icc 0 1 ∧ Convex ℝ P ∧ (0 : E → ℝ) ∈ P ∧
        ∀ ⦃x : E → ℝ⦄, x ∈ P → ∀ ⦃y : E → ℝ⦄, 0 ≤ y → y ≤ x → y ∈ P) :=
  rfl

/-- Characterization of `IsDownwardClosedBoxPolytope`. -/
@[simp]
theorem isDownwardClosedBoxPolytope_iff {E : Type*} {P : Set (E → ℝ)} :
    IsDownwardClosedBoxPolytope P ↔
      P ⊆ Set.Icc 0 1 ∧ Convex ℝ P ∧ (0 : E → ℝ) ∈ P ∧
        ∀ ⦃x : E → ℝ⦄, x ∈ P → ∀ ⦃y : E → ℝ⦄, 0 ≤ y → y ≤ x → y ∈ P :=
  Iff.rfl

/-- Every downward-closed box polytope lies in `[0, 1]^E`. -/
theorem IsDownwardClosedBoxPolytope.subset_box {E : Type*} {P : Set (E → ℝ)}
    (hP : IsDownwardClosedBoxPolytope P) : P ⊆ Set.Icc 0 1 :=
  hP.1

/-- Every downward-closed box polytope is convex. -/
theorem IsDownwardClosedBoxPolytope.convex {E : Type*} {P : Set (E → ℝ)}
    (hP : IsDownwardClosedBoxPolytope P) : Convex ℝ P :=
  hP.2.1

/-- Every downward-closed box polytope contains `0`. -/
theorem IsDownwardClosedBoxPolytope.zero_mem {E : Type*} {P : Set (E → ℝ)}
    (hP : IsDownwardClosedBoxPolytope P) : (0 : E → ℝ) ∈ P :=
  hP.2.2.1

/-- Every downward-closed box polytope is closed downward in the nonnegative orthant. -/
theorem IsDownwardClosedBoxPolytope.downward_closed {E : Type*} {P : Set (E → ℝ)}
    (hP : IsDownwardClosedBoxPolytope P) {x y : E → ℝ} (hx : x ∈ P) (hy0 : 0 ≤ y)
    (hyx : y ≤ x) : y ∈ P :=
  hP.2.2.2 hx hy0 hyx

/-- Every downward-closed box polytope is nonempty. -/
theorem IsDownwardClosedBoxPolytope.nonempty {E : Type*} {P : Set (E → ℝ)}
    (hP : IsDownwardClosedBoxPolytope P) : P.Nonempty :=
  ⟨0, hP.zero_mem⟩

/-- The intersection of two downward-closed box polytopes is a downward-closed box polytope. -/
theorem IsDownwardClosedBoxPolytope.inter {E : Type*} {P Q : Set (E → ℝ)}
    (hP : IsDownwardClosedBoxPolytope P) (hQ : IsDownwardClosedBoxPolytope Q) :
    IsDownwardClosedBoxPolytope (P ∩ Q) :=
  ⟨Set.inter_subset_left.trans hP.subset_box, hP.convex.inter hQ.convex,
    ⟨hP.zero_mem, hQ.zero_mem⟩,
    fun _ hx _ hy0 hyx ↦ ⟨hP.downward_closed hx.1 hy0 hyx, hQ.downward_closed hx.2 hy0 hyx⟩⟩

/-- For any polymatroid rank function `f : Finset E → ℝ`, the capped polymatroid
`polymatroid f ∩ Set.Icc 0 1` is a downward-closed box polytope. -/
theorem isDownwardClosedBoxPolytope_polymatroid_inter_box {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} (hf : IsPolymatroidFn f) :
    IsDownwardClosedBoxPolytope (polymatroid f ∩ Set.Icc 0 1) := by
  refine ⟨Set.inter_subset_right, (convex_polymatroid f).inter (convex_Icc 0 1),
    ⟨hf.zero_mem_polymatroid, ⟨le_rfl, fun _ ↦ zero_le_one⟩⟩, ?_⟩
  intro x hx y hy0 hyx
  refine ⟨⟨fun e ↦ hy0 e, mem_extendedPolymatroid_of_le hx.1.2 hyx⟩,
    ⟨hy0, hyx.trans hx.2.2⟩⟩

private theorem matroid_rk_coe_finset_eq_finsetRk {E : Type*} (M : Matroid E) (S : Finset E) :
    M.rk (S : Set E) = M.finsetRk S :=
  rfl

/-- For any matroid `M : Matroid E`, its independence polytope
`{x : E → ℝ | 0 ≤ x ∧ x ∈ extendedPolymatroid (fun S ↦ (M.rk (S : Set E) : ℝ))}`
is a downward-closed box polytope. -/
theorem isDownwardClosedBoxPolytope_matroidIndepPolytope {E : Type*} (M : Matroid E) :
    IsDownwardClosedBoxPolytope
      {x : E → ℝ | 0 ≤ x ∧
        x ∈ extendedPolymatroid (fun S : Finset E ↦ (M.rk (S : Set E) : ℝ))} := by
  classical
  let r : Finset E → ℝ := fun S ↦ (M.rk (S : Set E) : ℝ)
  have hr : IsPolymatroidFn r :=
    M.isPolymatroidFn_cast_finsetRk
  have hpoly : {x : E → ℝ | 0 ≤ x ∧ x ∈ extendedPolymatroid r} = polymatroid r ∩ Set.Icc 0 1 := by
    ext x
    simp only [Set.mem_inter_iff, mem_polymatroid_iff, Set.mem_Icc]
    change (0 ≤ x ∧ x ∈ extendedPolymatroid r) ↔ _
    constructor
    · rintro ⟨hx0, hxext⟩
      refine ⟨⟨fun e ↦ hx0 e, hxext⟩, hx0, fun e ↦ ?_⟩
      have h1 : x e ≤ r {e} := apply_le_singleton_of_mem_extendedPolymatroid hxext e
      have h2 : M.rk (({e} : Finset E) : Set E) ≤ 1 := by
        rw [matroid_rk_coe_finset_eq_finsetRk]
        exact M.finsetRk_singleton_le e
      have h2r : r {e} ≤ 1 := by
        simpa [r] using (Nat.cast_le (α := ℝ)).mpr h2
      exact h1.trans h2r
    · rintro ⟨⟨hx0, hxext⟩, _⟩
      exact ⟨fun e ↦ hx0 e, hxext⟩
  rw [hpoly]
  exact isDownwardClosedBoxPolytope_polymatroid_inter_box hr

/-- Any continuous trajectory `x : ℝ → E → ℝ` on `[0, 1]` starting at `x 0 = 0` whose velocity
`v t` on `(0, 1)` lies in a downward-closed box polytope `P` remains inside `[0, 1]^E` for all
`t ∈ [0, 1]`. -/
theorem trajectory_mem_box_of_deriv_mem_downwardClosedBox {E : Type*}
    {P : Set (E → ℝ)} (hP : IsDownwardClosedBoxPolytope P)
    {x : ℝ → E → ℝ} (hx_cont : ContinuousOn x (Set.Icc 0 1)) (hx0 : x 0 = 0)
    {v : ℝ → E → ℝ} (hv_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, v t ∈ P)
    (hx_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt x (v t) t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    x t ∈ Set.Icc (0 : E → ℝ) 1 := by
  have hcoord_deriv : ∀ e : E, ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun u ↦ x u e) (v s e) s :=
    fun e s hs ↦ (hasDerivAt_pi.mp (hx_deriv s hs)) e
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
  · have hxe_cont : ContinuousOn (fun s ↦ x s e) (Set.Icc 0 1) :=
      (continuous_apply e).comp_continuousOn hx_cont
    have hmono : MonotoneOn (fun s ↦ x s e) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hxe_cont ?_ ?_
      · rw [interior_Icc]
        exact fun s hs ↦ (hcoord_deriv e s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        rw [(hcoord_deriv e s hs).deriv]
        exact (hP.subset_box (hv_mem s hs)).1 e
    have h0le := hmono (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
    simpa [hx0] using h0le
  · have hge_cont : ContinuousOn (fun s ↦ s - x s e) (Set.Icc 0 1) :=
      continuousOn_id.sub ((continuous_apply e).comp_continuousOn hx_cont)
    have hge_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun u ↦ u - x u e) (1 - v s e) s :=
      fun s hs ↦ (hasDerivAt_id s).sub (hcoord_deriv e s hs)
    have hmono : MonotoneOn (fun s ↦ s - x s e) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hge_cont ?_ ?_
      · rw [interior_Icc]
        exact fun s hs ↦ (hge_deriv s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        rw [(hge_deriv s hs).deriv]
        have hv1 : v s e ≤ 1 := (hP.subset_box (hv_mem s hs)).2 e
        linarith
    have h0le := hmono (Set.left_mem_Icc.mpr zero_le_one) ht ht.1
    simp only [hx0, Pi.zero_apply, sub_zero] at h0le
    have ht1 : t ≤ 1 := ht.2
    change x t e ≤ 1
    linarith

private theorem fderiv_multilinearExtension_single_eq_partialDeriv {E : Type*} [Fintype E]
    [DecidableEq E] (f : Finset E → ℝ) (y : E → ℝ) (e : E) :
    fderiv ℝ (Optimization.multilinearExtension f) y (Pi.single e 1) =
      Optimization.multilinearPartialDeriv f e y := by
  rw [Optimization.fderiv_multilinearExtension_single,
    Optimization.multilinearPartialDeriv_eq_update_sub]

/-- **Calinescu–Chekuri–Pál–Vondrák Continuous Greedy `(1 - 1/e)` Theorem** over any
downward-closed box polytope `P`: for a polymatroid rank function `f : Finset E → ℝ` and a
continuous trajectory `x : ℝ → E → ℝ` on `[0, 1]` starting at `x 0 = 0` whose velocity `v t ∈ P`
maximizes the linear inner product with `∇F(x t)` over `P` at every `t ∈ (0, 1)`:
(i) `t ↦ F(x t)` has derivative `∑ e, v t e * ∂_e F(x t)` on `(0, 1)`, and for every feasible
target subset `O` whose indicator lies in `P`, `f O - F(x t) ≤ (d/dt) F(x t)`;
(ii) at `t = 1`, `(1 - e⁻¹) * f O ≤ F(x 1)` for every feasible target subset `O`. -/
theorem calinescuContinuousGreedy_oneSubInvE {E : Type*} [Fintype E] [DecidableEq E]
    {P : Set (E → ℝ)} (hP : IsDownwardClosedBoxPolytope P)
    {f : Finset E → ℝ} (hf : IsPolymatroidFn f)
    {x : ℝ → E → ℝ} (hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) 1)) (hx0 : x 0 = 0)
    {v : ℝ → E → ℝ} (hv_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, v t ∈ P)
    (hx_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt x (v t) t)
    (hgreedy : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ P,
      ∑ e : E, w e * fderiv ℝ (Optimization.multilinearExtension f) (x t) (Pi.single e 1) ≤
        ∑ e : E, v t e * fderiv ℝ (Optimization.multilinearExtension f) (x t) (Pi.single e 1)) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Optimization.multilinearExtension f (x s))
        (∑ e : E, v t e * fderiv ℝ (Optimization.multilinearExtension f) (x t) (Pi.single e 1)) t ∧
      ∀ O : Finset E, (fun e ↦ if e ∈ O then (1 : ℝ) else 0) ∈ P →
        f O - Optimization.multilinearExtension f (x t) ≤
          deriv (fun s ↦ Optimization.multilinearExtension f (x s)) t) ∧
    (∀ O : Finset E, (fun e ↦ if e ∈ O then (1 : ℝ) else 0) ∈ P →
      (1 - Real.exp (-1)) * f O ≤ Optimization.multilinearExtension f (x 1)) := by
  let F : (E → ℝ) → ℝ := Optimization.multilinearExtension f
  have hx_box : ∀ t ∈ Set.Icc (0 : ℝ) 1, x t ∈ Set.Icc (0 : E → ℝ) 1 :=
    fun t ht ↦ trajectory_mem_box_of_deriv_mem_downwardClosedBox hP hx_cont hx0 hv_mem hx_deriv ht
  have hFt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ F (x s))
        (∑ e : E, v t e * fderiv ℝ F (x t) (Pi.single e 1)) t := by
    intro t ht
    have hcomp := (Optimization.hasFDerivAt_multilinearExtension f (x t)).comp_hasDerivAt t
      (hx_deriv t ht)
    have hval : (∑ e : E, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).smulRight
        (Optimization.multilinearPartialDeriv f e (x t))) (v t) =
        ∑ e : E, v t e * fderiv ℝ F (x t) (Pi.single e 1) := by
      simp only [FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, F]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [fderiv_multilinearExtension_single_eq_partialDeriv]
    rwa [hval] at hcomp
  have hdiff_ineq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ O : Finset E,
      (fun e ↦ if e ∈ O then (1 : ℝ) else 0) ∈ P →
        f O - F (x t) ≤ deriv (fun s ↦ F (x s)) t := by
    intro t ht O hO
    rw [(hFt t ht).deriv]
    have hdom := hf.sub_multilinearExtension_le_sum_partialDeriv
      (fun e ↦ ⟨(hx_box t (Set.Ioo_subset_Icc_self ht)).1 e,
        (hx_box t (Set.Ioo_subset_Icc_self ht)).2 e⟩) O
    have hind : ∑ s ∈ O, Optimization.multilinearPartialDeriv f s (x t) =
        ∑ e : E, (if e ∈ O then (1 : ℝ) else 0) * fderiv ℝ F (x t) (Pi.single e 1) := by
      calc
        ∑ s ∈ O, Optimization.multilinearPartialDeriv f s (x t)
            = ∑ e : E, if e ∈ O then Optimization.multilinearPartialDeriv f e (x t) else 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ e : E, (if e ∈ O then (1 : ℝ) else 0) * fderiv ℝ F (x t) (Pi.single e 1) := by
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              by_cases he : e ∈ O <;>
                simp [he, F, fderiv_multilinearExtension_single_eq_partialDeriv]
    have hgr := hgreedy t ht (fun e ↦ if e ∈ O then (1 : ℝ) else 0) hO
    linarith
  refine ⟨fun t ht ↦ ⟨hFt t ht, hdiff_ineq t ht⟩, fun O hO ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ Real.exp t * (F (x t) - f O)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    Real.continuous_exp.continuousOn.mul
      (((Optimization.continuous_multilinearExtension f).comp_continuousOn hx_cont).sub
        continuousOn_const)
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ deriv g t := by
    intro t ht
    have hgt : HasDerivAt g (Real.exp t * (F (x t) - f O) +
        Real.exp t * (∑ e : E, v t e * fderiv ℝ F (x t) (Pi.single e 1))) t :=
      (Real.hasDerivAt_exp t).mul ((hFt t ht).sub_const (f O))
    rw [hgt.deriv]
    have hineq := hdiff_ineq t ht O hO
    rw [(hFt t ht).deriv] at hineq
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    nlinarith
  have hg_mono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hg_cont ?_ ?_
    · rw [interior_Icc]
      intro t ht
      exact ((Real.hasDerivAt_exp t).mul
        ((hFt t ht).sub_const (f O))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact hg_deriv
  have h01 : g 0 ≤ g 1 := hg_mono (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hg0 : g 0 = -f O := by
    simp [g, F, hx0, Optimization.multilinearExtension_zero_vec, hf.map_empty]
  have hg1 : g 1 = Real.exp 1 * (F (x 1) - f O) := rfl
  rw [hg0, hg1] at h01
  have hmul := mul_le_mul_of_nonneg_left h01 (Real.exp_pos (-1)).le
  have hexp_cancel : Real.exp (-1) * (Real.exp 1 * (F (x 1) - f O)) = F (x 1) - f O := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hexp_cancel] at hmul
  linarith [show (1 - Real.exp (-1)) * f O = f O + Real.exp (-1) * (-f O) by ring]

/-! ### Section 3: Zero-Loss Deterministic Pipage Rounding on Matroid Base Polytopes -/

private theorem matroid_basePolyhedron_mem_Icc {E : Type*} [Fintype E]
    (M : Matroid E) {x : E → ℝ}
    (hx : x ∈ basePolyhedron (fun S : Finset E ↦ (M.rk (S : Set E) : ℝ))) (e : E) :
    x e ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  let r : Finset E → ℝ := fun S ↦ (M.rk (S : Set E) : ℝ)
  have hr : IsPolymatroidFn r :=
    M.isPolymatroidFn_cast_finsetRk
  have hx_poly : x ∈ polymatroid r := hr.basePolyhedron_subset_polymatroid hx
  refine ⟨hx_poly.1 e, ?_⟩
  have h1 : x e ≤ r {e} := apply_le_singleton_of_mem_extendedPolymatroid hx.1 e
  have h2 : M.rk (({e} : Finset E) : Set E) ≤ 1 := by
    rw [matroid_rk_coe_finset_eq_finsetRk]
    exact M.finsetRk_singleton_le e
  exact h1.trans (by simpa [r] using (Nat.cast_le (α := ℝ)).mpr h2)

private theorem matroid_integral_mem_basePolyhedron_isBase {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matroid E) {x : E → ℝ}
    (hx : x ∈ basePolyhedron (fun S : Finset E ↦ (M.rk (S : Set E) : ℝ)))
    (hint : ∀ e : E, x e = 0 ∨ x e = 1) :
    let B : Finset E := Finset.univ.filter (fun e ↦ x e = 1)
    M.IsBase (B : Set E) ∧ x = fun e ↦ if e ∈ B then (1 : ℝ) else 0 := by
  intro B
  have hx_ind : x = fun e ↦ if e ∈ B then (1 : ℝ) else 0 := by
    ext e
    rcases hint e with h0 | h1
    · have hne : e ∉ B := by simp [B, h0]
      simp [hne, h0]
    · have hmem : e ∈ B := by simp [B, h1]
      simp [hmem, h1]
  have hsumB : ∑ e ∈ B, x e = (B.card : ℝ) := by
    calc
      ∑ e ∈ B, x e = ∑ _e ∈ B, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        exact (Finset.mem_filter.mp he).2
      _ = (B.card : ℝ) := by simp
  have hsumU : ∑ e : E, x e = (B.card : ℝ) := by
    rw [hx_ind]
    simp [Finset.sum_ite_mem]
  have hB_le : B.card ≤ M.finsetRk B := by
    have hle : (B.card : ℝ) ≤ (M.rk (B : Set E) : ℝ) := by
      rw [← hsumB]
      exact hx.1 B
    rw [matroid_rk_coe_finset_eq_finsetRk] at hle
    exact (Nat.cast_le (α := ℝ)).mp hle
  have hB_eq : M.finsetRk B = B.card :=
    le_antisymm (M.finsetRk_le_card B) hB_le
  have hB_indep : M.Indep (B : Set E) :=
    (M.indep_coe_finset_iff_finsetRk_eq_card B).mpr hB_eq
  have hB_card : B.card = M.finsetRk Finset.univ := by
    have heq : (B.card : ℝ) = (M.rk ((Finset.univ : Finset E) : Set E) : ℝ) := by
      rw [← hsumU]
      simpa using hx.2
    rw [matroid_rk_coe_finset_eq_finsetRk] at heq
    exact (Nat.cast_inj (R := ℝ)).mp heq
  exact ⟨(M.isBase_coe_finset_iff (B := B)).mpr ⟨hB_indep, hB_card⟩, hx_ind⟩

private theorem exists_second_frac_of_isTightSet_matroid {E : Type*}
    (M : Matroid E) {x : E → ℝ} (hx_box : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1)
    {T : Finset E} (hT : IsTightSet (fun S : Finset E ↦ (M.rk (S : Set E) : ℝ)) x T)
    {a : E} (haT : a ∈ T) (ha0 : 0 < x a) (ha1 : x a < 1) :
    ∃ b ∈ T, b ≠ a ∧ 0 < x b ∧ x b < 1 := by
  classical
  by_contra hno
  push Not at hno
  have hint : ∀ e ∈ T.erase a, x e = 0 ∨ x e = 1 := by
    intro e he
    have heT : e ∈ T := (Finset.mem_erase.mp he).2
    have hne : e ≠ a := (Finset.mem_erase.mp he).1
    have h01 := hx_box e
    by_cases h0 : x e = 0
    · exact Or.inl h0
    · right
      have hpos : 0 < x e := lt_of_le_of_ne h01.1 (Ne.symm h0)
      exact le_antisymm h01.2 (hno e heT hne hpos)
  let K : Finset E := (T.erase a).filter (fun e ↦ x e = 1)
  have hsum_erase : ∑ e ∈ T.erase a, x e = (K.card : ℝ) := by
    calc
      ∑ e ∈ T.erase a, x e = ∑ e ∈ T.erase a, if x e = 1 then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rcases hint e he with h0 | h1
        · simp [h0]
        · simp [h1]
      _ = (K.card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
  have hsum_T : ∑ e ∈ T, x e = x a + ∑ e ∈ T.erase a, x e :=
    (Finset.add_sum_erase T x haT).symm
  have hxa_eq : x a = ((M.rk (T : Set E) : ℤ) - (K.card : ℤ) : ℤ) := by
    have htight : ∑ e ∈ T, x e = (M.rk (T : Set E) : ℝ) := hT
    push_cast
    linarith
  set z : ℤ := (M.rk (T : Set E) : ℤ) - (K.card : ℤ)
  have hz0 : (0 : ℤ) < z := by
    have : ((0 : ℤ) : ℝ) < (z : ℝ) := by simpa [hxa_eq] using ha0
    exact Int.cast_lt.mp this
  have hz1 : z < (1 : ℤ) := by
    have : (z : ℝ) < ((1 : ℤ) : ℝ) := by simpa [hxa_eq] using ha1
    exact Int.cast_lt.mp this
  omega

private theorem sum_add_smul_single_sub_single {E : Type*} [DecidableEq E]
    (x : E → ℝ) {a b : E} (hab : a ≠ b) (δ : ℝ) (S : Finset E) :
    ∑ e ∈ S, (x + δ • (Pi.single (M := fun _ : E ↦ ℝ) a 1 -
        Pi.single (M := fun _ : E ↦ ℝ) b 1)) e =
      (∑ e ∈ S, x e) + (if a ∈ S then δ else 0) - (if b ∈ S then δ else 0) := by
  have hpt : ∀ e : E, (x + δ • (Pi.single (M := fun _ : E ↦ ℝ) a 1 -
        Pi.single (M := fun _ : E ↦ ℝ) b 1)) e =
      x e + (if e = a then δ else 0) - (if e = b then δ else 0) := by
    intro e
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
    by_cases hea : e = a
    · subst hea
      simp [hab]
    · by_cases heb : e = b
      · subst heb; simp [hea]; ring
      · simp [hea, heb]
  calc
    ∑ e ∈ S, (x + δ • (Pi.single (M := fun _ : E ↦ ℝ) a 1 -
        Pi.single (M := fun _ : E ↦ ℝ) b 1)) e
        = ∑ e ∈ S, (x e + (if e = a then δ else 0) - (if e = b then δ else 0)) :=
          Finset.sum_congr rfl fun e _ ↦ hpt e
    _ = (∑ e ∈ S, x e) + (∑ e ∈ S, if e = a then δ else 0) -
          (∑ e ∈ S, if e = b then δ else 0) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = (∑ e ∈ S, x e) + (if a ∈ S then δ else 0) - (if b ∈ S then δ else 0) := by
          simp

private theorem pipage_swap_step_mem_basePolyhedron {E : Type*} [Fintype E] [DecidableEq E]
    {r : Finset E → ℝ} {x : E → ℝ} (hx : x ∈ basePolyhedron r)
    {a b : E} (hab : a ≠ b)
    (hcoup : ∀ S : Finset E, IsTightSet r x S → (a ∈ S ↔ b ∈ S)) :
    ∃ δ : ℝ, 0 < δ ∧
      let x' := x + δ • (Pi.single (M := fun _ : E ↦ ℝ) a 1 -
        Pi.single (M := fun _ : E ↦ ℝ) b 1)
      x' ∈ basePolyhedron r ∧
      (∀ S : Finset E, IsTightSet r x S → IsTightSet r x' S) ∧
      ∃ S₀ : Finset E, ¬ IsTightSet r x S₀ ∧ IsTightSet r x' S₀ := by
  let 𝒜 : Finset (Finset E) := Finset.univ.filter (fun S : Finset E ↦ a ∈ S ∧ b ∉ S)
  have h𝒜_ne : 𝒜.Nonempty := by
    refine ⟨{a}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self a, ?_⟩⟩
    simpa using hab.symm
  have hslack_pos : ∀ S ∈ 𝒜, 0 < r S - ∑ e ∈ S, x e := by
    intro S hS
    have hmem := (Finset.mem_filter.mp hS).2
    have hnot_tight : ¬ IsTightSet r x S := fun ht ↦ hmem.2 ((hcoup S ht).mp hmem.1)
    have hle : ∑ e ∈ S, x e ≤ r S := hx.1 S
    have hne : ∑ e ∈ S, x e ≠ r S := hnot_tight
    linarith [lt_of_le_of_ne hle hne]
  let δ : ℝ := 𝒜.inf' h𝒜_ne (fun S ↦ r S - ∑ e ∈ S, x e)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff h𝒜_ne).mpr hslack_pos
  obtain ⟨S₀, hS₀_mem, hS₀_eq⟩ := Finset.exists_mem_eq_inf' h𝒜_ne (fun S ↦ r S - ∑ e ∈ S, x e)
  refine ⟨δ, hδ_pos, ?_, ?_, ?_⟩
  · refine ⟨fun S ↦ ?_, ?_⟩
    · rw [sum_add_smul_single_sub_single x hab δ S]
      by_cases haS : a ∈ S
      · by_cases hbS : b ∈ S
        · simp [haS, hbS, hx.1 S]
        · have hS𝒜 : S ∈ 𝒜 := Finset.mem_filter.mpr ⟨Finset.mem_univ S, haS, hbS⟩
          have hδ_le : δ ≤ r S - ∑ e ∈ S, x e := Finset.inf'_le _ hS𝒜
          simp only [haS, hbS, ↓reduceIte, sub_zero]
          linarith
      · by_cases hbS : b ∈ S
        · simp only [haS, hbS, ↓reduceIte, add_zero]
          linarith [hx.1 S]
        · simp [haS, hbS, hx.1 S]
    · rw [sum_add_smul_single_sub_single x hab δ Finset.univ]
      simp [hx.2]
  · intro S hS
    rw [isTightSet_iff, sum_add_smul_single_sub_single x hab δ S]
    have hiff := hcoup S hS
    by_cases haS : a ∈ S
    · have hbS : b ∈ S := hiff.mp haS
      simpa [haS, hbS] using hS
    · have hbS : b ∉ S := fun hb ↦ haS (hiff.mpr hb)
      simpa [haS, hbS] using hS
  · refine ⟨S₀, ?_, ?_⟩
    · have hmem := (Finset.mem_filter.mp hS₀_mem).2
      exact fun ht ↦ hmem.2 ((hcoup S₀ ht).mp hmem.1)
    · have hmem := (Finset.mem_filter.mp hS₀_mem).2
      rw [isTightSet_iff, sum_add_smul_single_sub_single x hab δ S₀]
      simp only [hmem.1, hmem.2, ↓reduceIte, sub_zero]
      linarith

/-- **Zero-loss deterministic pipage rounding over any finite matroid base polytope**:
for any finite matroid `M : Matroid E`, any submodular set function `f : Finset E → ℝ`, and any
fractional point `x ∈ basePolyhedron (fun S ↦ (M.rk (S : Set E) : ℝ))`, there exists a matroid
base `B : Finset E` (`M.IsBase (B : Set E)`) such that
`Optimization.multilinearExtension f x ≤ f B`. -/
theorem matroidBasePolytope_pipageRounding_zeroLoss {E : Type*} [Fintype E] [DecidableEq E]
    (M : Matroid E) {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    {x : E → ℝ} (hx : x ∈ basePolyhedron (fun S : Finset E ↦ (M.rk (S : Set E) : ℝ))) :
    ∃ B : Finset E, M.IsBase (B : Set E) ∧ Optimization.multilinearExtension f x ≤ f B := by
  classical
  let r : Finset E → ℝ := fun S ↦ (M.rk (S : Set E) : ℝ)
  have hr : IsPolymatroidFn r :=
    M.isPolymatroidFn_cast_finsetRk
  suffices hmain : ∀ k : ℕ, ∀ x : E → ℝ, x ∈ basePolyhedron r →
      Fintype.card (Finset E) - (Finset.univ.filter (IsTightSet r x)).card ≤ k →
      ∃ B : Finset E, M.IsBase (B : Set E) ∧ Optimization.multilinearExtension f x ≤ f B by
    exact hmain _ x hx le_rfl
  intro k
  induction k with
  | zero =>
    intro x hx hcard
    have hall : ∀ S : Finset E, IsTightSet r x S := by
      have hle : Fintype.card (Finset E) ≤ (Finset.univ.filter (IsTightSet r x)).card :=
        Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hcard)
      have heq : Finset.univ.filter (IsTightSet r x) = Finset.univ :=
        Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hle)
      intro S
      have : S ∈ Finset.univ.filter (IsTightSet r x) := by rw [heq]; exact Finset.mem_univ S
      exact (Finset.mem_filter.mp this).2
    have hint : ∀ e : E, x e = 0 ∨ x e = 1 := by
      intro e
      have hsing : x e = (M.rk (({e} : Finset E) : Set E) : ℝ) := by
        simpa [isTightSet_iff, r] using hall {e}
      have hle1 : M.rk (({e} : Finset E) : Set E) ≤ 1 := by
        rw [matroid_rk_coe_finset_eq_finsetRk]
        exact M.finsetRk_singleton_le e
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · left; rw [hsing, h0]; simp
      · right; rw [hsing, h1]; simp
    obtain ⟨hB_base, hx_ind⟩ := matroid_integral_mem_basePolyhedron_isBase M hx hint
    refine ⟨Finset.univ.filter (fun e ↦ x e = 1), hB_base, ?_⟩
    conv_lhs => rw [hx_ind]
    rw [Optimization.multilinearExtension_indicator]
  | succ k ih =>
    intro x hx hcard
    by_cases hint : ∀ e : E, x e = 0 ∨ x e = 1
    · obtain ⟨hB_base, hx_ind⟩ := matroid_integral_mem_basePolyhedron_isBase M hx hint
      refine ⟨Finset.univ.filter (fun e ↦ x e = 1), hB_base, ?_⟩
      conv_lhs => rw [hx_ind]
      rw [Optimization.multilinearExtension_indicator]
    · push Not at hint
      obtain ⟨a₀, ha₀0, ha₀1⟩ := hint
      have hx_box : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1 := matroid_basePolyhedron_mem_Icc M hx
      have ha₀_frac : 0 < x a₀ ∧ x a₀ < 1 :=
        ⟨lt_of_le_of_ne (hx_box a₀).1 (Ne.symm ha₀0), lt_of_le_of_ne (hx_box a₀).2 ha₀1⟩
      let 𝒯 : Finset (Finset E) :=
        Finset.univ.filter (fun S : Finset E ↦ IsTightSet r x S ∧ ∃ e ∈ S, 0 < x e ∧ x e < 1)
      have h𝒯_ne : 𝒯.Nonempty :=
        ⟨Finset.univ, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, isTightSet_univ_of_mem_basePolyhedron hx,
            a₀, Finset.mem_univ a₀, ha₀_frac⟩⟩
      obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image 𝒯 Finset.card h𝒯_ne
      obtain ⟨hT_tight, a, haT, ha0, ha1⟩ := (Finset.mem_filter.mp hT_mem).2
      obtain ⟨b, hbT, hba, hb0, hb1⟩ :=
        exists_second_frac_of_isTightSet_matroid M hx_box hT_tight haT ha0 ha1
      have hab : a ≠ b := hba.symm
      have hcoup : ∀ S : Finset E, IsTightSet r x S → (a ∈ S ↔ b ∈ S) := by
        intro S hS
        constructor
        · intro haS
          have hST_tight : IsTightSet r x (S ∩ T) := hS.inter hr.submodular hx.1 hT_tight
          have hST_mem : S ∩ T ∈ 𝒯 := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hST_tight, a, Finset.mem_inter.mpr ⟨haS, haT⟩, ha0, ha1⟩
          have hST_eq : S ∩ T = T :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hT_min _ hST_mem)
          exact (Finset.mem_inter.mp (hST_eq ▸ hbT)).1
        · intro hbS
          have hST_tight : IsTightSet r x (S ∩ T) := hS.inter hr.submodular hx.1 hT_tight
          have hST_mem : S ∩ T ∈ 𝒯 := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hST_tight, b, Finset.mem_inter.mpr ⟨hbS, hbT⟩, hb0, hb1⟩
          have hST_eq : S ∩ T = T :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hT_min _ hST_mem)
          exact (Finset.mem_inter.mp (hST_eq ▸ haT)).1
      obtain ⟨δ₁, hδ₁_pos, hx₁_mem, hx₁_pres, S₁, hS₁_not, hS₁_tight⟩ :=
        pipage_swap_step_mem_basePolyhedron hx hab hcoup
      obtain ⟨δ₂, hδ₂_pos, hx₂_mem, hx₂_pres, S₂, hS₂_not, hS₂_tight⟩ :=
        pipage_swap_step_mem_basePolyhedron hx hba (fun S hS ↦ (hcoup S hS).symm)
      set x₁ := x + δ₁ • (Pi.single a (1 : ℝ) - Pi.single b (1 : ℝ))
      set x₂ := x + δ₂ • (Pi.single b (1 : ℝ) - Pi.single a (1 : ℝ))
      have hx₂_eq : x₂ = x + (-δ₂) • (Pi.single a (1 : ℝ) - Pi.single b (1 : ℝ)) := by
        ext e; simp [x₂]; ring
      have hconv := hf.convexOn_multilinearExtension_swap hx_box hab
      have hden_pos : 0 < δ₁ + δ₂ := add_pos hδ₁_pos hδ₂_pos
      have hw₁ : 0 ≤ δ₂ / (δ₁ + δ₂) := div_nonneg hδ₂_pos.le hden_pos.le
      have hw₂ : 0 ≤ δ₁ / (δ₁ + δ₂) := div_nonneg hδ₁_pos.le hden_pos.le
      have hw_sum : δ₂ / (δ₁ + δ₂) + δ₁ / (δ₁ + δ₂) = 1 := by
        field_simp [hden_pos.ne']; ring
      have hcomb : (δ₂ / (δ₁ + δ₂)) • δ₁ + (δ₁ / (δ₁ + δ₂)) • (-δ₂) = 0 := by
        simp only [smul_eq_mul]; field_simp [hden_pos.ne']; ring
      have hineq := hconv.2 (Set.mem_univ δ₁) (Set.mem_univ (-δ₂)) hw₁ hw₂ hw_sum
      dsimp only at hineq
      rw [hcomb, zero_smul, add_zero, ← hx₂_eq] at hineq
      simp only [smul_eq_mul] at hineq
      change Optimization.multilinearExtension f x ≤
        δ₂ / (δ₁ + δ₂) * Optimization.multilinearExtension f x₁ +
          δ₁ / (δ₁ + δ₂) * Optimization.multilinearExtension f x₂ at hineq
      have hcard_lt : ∀ y : E → ℝ, (∀ S, IsTightSet r x S → IsTightSet r y S) →
          (∃ S₀, ¬ IsTightSet r x S₀ ∧ IsTightSet r y S₀) →
          Fintype.card (Finset E) - (Finset.univ.filter (IsTightSet r y)).card ≤ k := by
        intro y hpres ⟨S₀, hS₀n, hS₀t⟩
        have hss : Finset.univ.filter (IsTightSet r x) ⊂ Finset.univ.filter (IsTightSet r y) := by
          rw [Finset.ssubset_iff_of_subset
            (fun S hS ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ S, hpres S (Finset.mem_filter.mp hS).2⟩)]
          exact ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hS₀t⟩,
            fun h ↦ hS₀n (Finset.mem_filter.mp h).2⟩
        have hlt : (Finset.univ.filter (IsTightSet r x)).card <
            (Finset.univ.filter (IsTightSet r y)).card := Finset.card_lt_card hss
        have hle_tot : (Finset.univ.filter (IsTightSet r y)).card ≤ Fintype.card (Finset E) :=
          Finset.card_le_univ _
        omega
      rcases le_total (Optimization.multilinearExtension f x₁)
          (Optimization.multilinearExtension f x₂) with h12 | h21
      · have hle2 : Optimization.multilinearExtension f x ≤
            Optimization.multilinearExtension f x₂ := by
          have hmul : δ₂ / (δ₁ + δ₂) * Optimization.multilinearExtension f x₁ ≤
              δ₂ / (δ₁ + δ₂) * Optimization.multilinearExtension f x₂ :=
            mul_le_mul_of_nonneg_left h12 hw₁
          calc
            Optimization.multilinearExtension f x
                ≤ δ₂ / (δ₁ + δ₂) * Optimization.multilinearExtension f x₁ +
                    δ₁ / (δ₁ + δ₂) * Optimization.multilinearExtension f x₂ := hineq
            _ ≤ δ₂ / (δ₁ + δ₂) * Optimization.multilinearExtension f x₂ +
                    δ₁ / (δ₁ + δ₂) * Optimization.multilinearExtension f x₂ :=
                  add_le_add hmul le_rfl
            _ = (δ₂ / (δ₁ + δ₂) + δ₁ / (δ₁ + δ₂)) *
                    Optimization.multilinearExtension f x₂ := by ring
            _ = Optimization.multilinearExtension f x₂ := by rw [hw_sum, one_mul]
        obtain ⟨B, hB_base, hBf⟩ :=
          ih x₂ hx₂_mem (hcard_lt x₂ hx₂_pres ⟨S₂, hS₂_not, hS₂_tight⟩)
        exact ⟨B, hB_base, hle2.trans hBf⟩
      · have hle1 : Optimization.multilinearExtension f x ≤
            Optimization.multilinearExtension f x₁ := by
          have hmul : δ₁ / (δ₁ + δ₂) * Optimization.multilinearExtension f x₂ ≤
              δ₁ / (δ₁ + δ₂) * Optimization.multilinearExtension f x₁ :=
            mul_le_mul_of_nonneg_left h21 hw₂
          calc
            Optimization.multilinearExtension f x
                ≤ δ₂ / (δ₁ + δ₂) * Optimization.multilinearExtension f x₁ +
                    δ₁ / (δ₁ + δ₂) * Optimization.multilinearExtension f x₂ := hineq
            _ ≤ δ₂ / (δ₁ + δ₂) * Optimization.multilinearExtension f x₁ +
                    δ₁ / (δ₁ + δ₂) * Optimization.multilinearExtension f x₁ :=
                  add_le_add le_rfl hmul
            _ = (δ₂ / (δ₁ + δ₂) + δ₁ / (δ₁ + δ₂)) *
                    Optimization.multilinearExtension f x₁ := by ring
            _ = Optimization.multilinearExtension f x₁ := by rw [hw_sum, one_mul]
        obtain ⟨B, hB_base, hBf⟩ :=
          ih x₁ hx₁_mem (hcard_lt x₁ hx₁_pres ⟨S₁, hS₁_not, hS₁_tight⟩)
        exact ⟨B, hB_base, hle1.trans hBf⟩

/-! ### Section 4: Frank's Discrete Separation / Sandwich Theorem (1982) -/

private theorem frank_lift_union {E : Type*} [DecidableEq E] (e₀ : E)
    (A B : Finset {e : E // e ≠ e₀}) :
    let ι : {e : E // e ≠ e₀} ↪ E := Function.Embedding.subtype (· ≠ e₀)
    insert e₀ (A.map ι) ∪ B.map ι = insert e₀ ((A ∪ B).map ι) := by
  intro ι
  ext e
  by_cases he : e = e₀ <;> simp [ι, he]

private theorem frank_lift_inter {E : Type*} [DecidableEq E] (e₀ : E)
    (A B : Finset {e : E // e ≠ e₀}) :
    let ι : {e : E // e ≠ e₀} ↪ E := Function.Embedding.subtype (· ≠ e₀)
    insert e₀ (A.map ι) ∩ B.map ι = (A ∩ B).map ι := by
  intro ι
  ext e
  by_cases he : e = e₀ <;> simp [ι, he]

private theorem frank_lift_insert_union {E : Type*} [DecidableEq E] (e₀ : E)
    (A B : Finset {e : E // e ≠ e₀}) :
    let ι : {e : E // e ≠ e₀} ↪ E := Function.Embedding.subtype (· ≠ e₀)
    insert e₀ (A.map ι) ∪ insert e₀ (B.map ι) = insert e₀ ((A ∪ B).map ι) := by
  intro ι
  ext e
  by_cases he : e = e₀ <;> simp [ι, he]

private theorem frank_lift_insert_inter {E : Type*} [DecidableEq E] (e₀ : E)
    (A B : Finset {e : E // e ≠ e₀}) :
    let ι : {e : E // e ≠ e₀} ↪ E := Function.Embedding.subtype (· ≠ e₀)
    insert e₀ (A.map ι) ∩ insert e₀ (B.map ι) = insert e₀ ((A ∩ B).map ι) := by
  intro ι
  ext e
  by_cases he : e = e₀ <;> simp [ι, he]

private theorem frank_sub_add_le {K : Type*} [AddCommGroup K] [PartialOrder K]
    [IsOrderedAddMonoid K] {a b u v c : K} (h : a + b ≤ u + v) :
    (a - c) + b ≤ (u - c) + v := by
  rw [sub_add_eq_add_sub, sub_add_eq_add_sub]
  exact sub_le_sub_right h c

private theorem frank_sub_add_sub_le {K : Type*} [AddCommGroup K] [PartialOrder K]
    [IsOrderedAddMonoid K] {a b u v c : K} (h : a + b ≤ u + v) :
    (a - c) + (b - c) ≤ (u - c) + (v - c) := by
  rw [← add_sub_right_comm, ← add_sub_assoc, ← add_sub_right_comm, ← add_sub_assoc]
  exact sub_le_sub_right (sub_le_sub_right h c) c

private theorem frank_supermodular_step {E K : Type*} [DecidableEq E]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (e₀ : E) {g : Finset E → K}
    (hg : ∀ A B : Finset E, g A + g B ≤ g (A ∪ B) + g (A ∩ B)) (c : K) :
    let ι : {e : E // e ≠ e₀} ↪ E := Function.Embedding.subtype (· ≠ e₀)
    ∀ A B : Finset {e : E // e ≠ e₀},
      max (g (A.map ι)) (g (insert e₀ (A.map ι)) - c) +
        max (g (B.map ι)) (g (insert e₀ (B.map ι)) - c) ≤
      max (g ((A ∪ B).map ι)) (g (insert e₀ ((A ∪ B).map ι)) - c) +
        max (g ((A ∩ B).map ι)) (g (insert e₀ ((A ∩ B).map ι)) - c) := by
  intro ι A B
  have h11 : g (A.map ι) + g (B.map ι) ≤
      g ((A ∪ B).map ι) + g ((A ∩ B).map ι) := by
    have h := hg (A.map ι) (B.map ι)
    rwa [← Finset.map_union, ← Finset.map_inter] at h
  have h22 : (g (insert e₀ (A.map ι)) - c) + (g (insert e₀ (B.map ι)) - c) ≤
      (g (insert e₀ ((A ∪ B).map ι)) - c) + (g (insert e₀ ((A ∩ B).map ι)) - c) := by
    have h := hg (insert e₀ (A.map ι)) (insert e₀ (B.map ι))
    rw [frank_lift_insert_union e₀ A B, frank_lift_insert_inter e₀ A B] at h
    exact frank_sub_add_sub_le h
  have h21 : (g (insert e₀ (A.map ι)) - c) + g (B.map ι) ≤
      (g (insert e₀ ((A ∪ B).map ι)) - c) + g ((A ∩ B).map ι) := by
    have h := hg (insert e₀ (A.map ι)) (B.map ι)
    rw [frank_lift_union e₀ A B, frank_lift_inter e₀ A B] at h
    exact frank_sub_add_le h
  have h12 : g (A.map ι) + (g (insert e₀ (B.map ι)) - c) ≤
      (g (insert e₀ ((A ∪ B).map ι)) - c) + g ((A ∩ B).map ι) := by
    have h := hg (insert e₀ (B.map ι)) (A.map ι)
    rw [frank_lift_union e₀ B A, frank_lift_inter e₀ B A,
      Finset.union_comm B A, Finset.inter_comm B A] at h
    rw [add_comm (g (A.map ι))]
    exact frank_sub_add_le h
  rcases le_total (g (A.map ι)) (g (insert e₀ (A.map ι)) - c) with hA | hA <;>
    rcases le_total (g (B.map ι)) (g (insert e₀ (B.map ι)) - c) with hB | hB
  · rw [max_eq_right hA, max_eq_right hB]
    exact h22.trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  · rw [max_eq_right hA, max_eq_left hB]
    exact h21.trans (add_le_add (le_max_right _ _) (le_max_left _ _))
  · rw [max_eq_left hA, max_eq_right hB]
    exact h12.trans (add_le_add (le_max_right _ _) (le_max_left _ _))
  · rw [max_eq_left hA, max_eq_left hB]
    exact h11.trans (add_le_add (le_max_left _ _) (le_max_left _ _))

private theorem frank_submodular_step {E K : Type*} [DecidableEq E]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (e₀ : E) {h : Finset E → K} (hh : TauCeti.IsSubmodular h) (c : K) :
    let ι : {e : E // e ≠ e₀} ↪ E := Function.Embedding.subtype (· ≠ e₀)
    TauCeti.IsSubmodular
      (fun S : Finset {e : E // e ≠ e₀} ↦ min (h (S.map ι)) (h (insert e₀ (S.map ι)) - c)) := by
  intro ι
  rw [TauCeti.isSubmodular_def]
  intro A B
  change min (h ((A ∪ B).map ι)) (h (insert e₀ ((A ∪ B).map ι)) - c) +
      min (h ((A ∩ B).map ι)) (h (insert e₀ ((A ∩ B).map ι)) - c) ≤
    min (h (A.map ι)) (h (insert e₀ (A.map ι)) - c) +
      min (h (B.map ι)) (h (insert e₀ (B.map ι)) - c)
  have h11 : h ((A ∪ B).map ι) + h ((A ∩ B).map ι) ≤
      h (A.map ι) + h (B.map ι) := by
    have h1 := hh.apply (A.map ι) (B.map ι)
    rwa [← Finset.map_union, ← Finset.map_inter] at h1
  have h22 : (h (insert e₀ ((A ∪ B).map ι)) - c) + (h (insert e₀ ((A ∩ B).map ι)) - c) ≤
      (h (insert e₀ (A.map ι)) - c) + (h (insert e₀ (B.map ι)) - c) := by
    have h1 := hh.apply (insert e₀ (A.map ι)) (insert e₀ (B.map ι))
    change h (insert e₀ (A.map ι) ∪ insert e₀ (B.map ι)) +
        h (insert e₀ (A.map ι) ∩ insert e₀ (B.map ι)) ≤ _ at h1
    rw [frank_lift_insert_union e₀ A B, frank_lift_insert_inter e₀ A B] at h1
    exact frank_sub_add_sub_le h1
  have h21 : (h (insert e₀ ((A ∪ B).map ι)) - c) + h ((A ∩ B).map ι) ≤
      (h (insert e₀ (A.map ι)) - c) + h (B.map ι) := by
    have h1 := hh.apply (insert e₀ (A.map ι)) (B.map ι)
    change h (insert e₀ (A.map ι) ∪ B.map ι) + h (insert e₀ (A.map ι) ∩ B.map ι) ≤ _ at h1
    rw [frank_lift_union e₀ A B, frank_lift_inter e₀ A B] at h1
    exact frank_sub_add_le h1
  have h12 : (h (insert e₀ ((A ∪ B).map ι)) - c) + h ((A ∩ B).map ι) ≤
      h (A.map ι) + (h (insert e₀ (B.map ι)) - c) := by
    have h1 := hh.apply (insert e₀ (B.map ι)) (A.map ι)
    change h (insert e₀ (B.map ι) ∪ A.map ι) + h (insert e₀ (B.map ι) ∩ A.map ι) ≤ _ at h1
    rw [frank_lift_union e₀ B A, frank_lift_inter e₀ B A,
      Finset.union_comm B A, Finset.inter_comm B A] at h1
    rw [add_comm (h (A.map ι))]
    exact frank_sub_add_le h1
  rcases le_total (h (A.map ι)) (h (insert e₀ (A.map ι)) - c) with hA | hA <;>
    rcases le_total (h (B.map ι)) (h (insert e₀ (B.map ι)) - c) with hB | hB
  · rw [min_eq_left hA, min_eq_left hB]
    exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans h11
  · rw [min_eq_left hA, min_eq_right hB]
    exact (add_le_add (min_le_right _ _) (min_le_left _ _)).trans h12
  · rw [min_eq_right hA, min_eq_left hB]
    exact (add_le_add (min_le_right _ _) (min_le_left _ _)).trans h21
  · rw [min_eq_right hA, min_eq_right hB]
    exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans h22

/-- **Frank's Discrete Separation / Sandwich Theorem (1982)** over any linearly ordered abelian
group `K`: if `g : Finset E → K` is supermodular with `g ∅ = 0`, `h : Finset E → K` is submodular
with `h ∅ = 0`, and `g S ≤ h S` for every finite subset `S`, then there exists an additive vector
`m : E → K` such that `g S ≤ ∑ e ∈ S, m e ≤ h S` for all `S : Finset E`. -/
theorem frankDiscreteSeparation_submodularSup {E K : Type*} [Finite E] [DecidableEq E]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {g h : Finset E → K} (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hg : ∀ A B : Finset E, g A + g B ≤ g (A ∪ B) + g (A ∩ B)) (hh : TauCeti.IsSubmodular h)
    (hgh : ∀ S : Finset E, g S ≤ h S) :
    ∃ m : E → K, ∀ S : Finset E, g S ≤ ∑ e ∈ S, m e ∧ ∑ e ∈ S, m e ≤ h S := by
  have := Fintype.ofFinite E
  suffices hind : ∀ n : ℕ, ∀ (E : Type _) [Fintype E] [DecidableEq E], Fintype.card E = n →
      ∀ (g h : Finset E → K), g ∅ = 0 → h ∅ = 0 →
      (∀ A B : Finset E, g A + g B ≤ g (A ∪ B) + g (A ∩ B)) → TauCeti.IsSubmodular h →
      (∀ S : Finset E, g S ≤ h S) →
      ∃ m : E → K, ∀ S : Finset E, g S ≤ ∑ e ∈ S, m e ∧ ∑ e ∈ S, m e ≤ h S by
    exact hind (Fintype.card E) E rfl g h hg0 hh0 hg hh hgh
  intro n
  induction n with
  | zero =>
    intro E _ _ hcard g h hg0 hh0 _ _ _
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨0, fun S ↦ ?_⟩
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS
    simp [hg0, hh0]
  | succ n ih =>
    intro E _ _ hcard g h hg0 hh0 hg hh hgh
    have hpos : 0 < Fintype.card E := by omega
    obtain ⟨e₀⟩ := Fintype.card_pos_iff.mp hpos
    let E' := {e : E // e ≠ e₀}
    let ι : E' ↪ E := Function.Embedding.subtype (· ≠ e₀)
    have hcard' : Fintype.card E' = n := by
      change Fintype.card {e : E // e ≠ e₀} = n
      have hc : Fintype.card {e : E // e ≠ e₀} = Fintype.card E - Fintype.card {e : E // e = e₀} :=
        Fintype.card_subtype_compl (fun e : E ↦ e = e₀)
      have hc1 : Fintype.card {e : E // e = e₀} = 1 := Fintype.card_unique
      omega
    let α : K := (Finset.univ : Finset (Finset E')).sup' Finset.univ_nonempty
      (fun A ↦ g (insert e₀ (A.map ι)) - h (A.map ι))
    let β : K := (Finset.univ : Finset (Finset E')).inf' Finset.univ_nonempty
      (fun B ↦ h (insert e₀ (B.map ι)) - g (B.map ι))
    have hαβ : α ≤ β := by
      rw [Finset.sup'_le_iff]
      intro A _
      rw [Finset.le_inf'_iff]
      intro B _
      have hsup := hg (insert e₀ (A.map ι)) (B.map ι)
      have hsub := hh.apply (insert e₀ (B.map ι)) (A.map ι)
      change h (insert e₀ (B.map ι) ∪ A.map ι) + h (insert e₀ (B.map ι) ∩ A.map ι) ≤ _ at hsub
      rw [frank_lift_union e₀ A B, frank_lift_inter e₀ A B] at hsup
      rw [frank_lift_union e₀ B A, frank_lift_inter e₀ B A,
        Finset.union_comm B A, Finset.inter_comm B A] at hsub
      have hmid : g (insert e₀ ((A ∪ B).map ι)) + g ((A ∩ B).map ι) ≤
          h (insert e₀ ((A ∪ B).map ι)) + h ((A ∩ B).map ι) :=
        add_le_add (hgh _) (hgh _)
      have htot : g (insert e₀ (A.map ι)) + g (B.map ι) ≤
          h (insert e₀ (B.map ι)) + h (A.map ι) :=
        hsup.trans (hmid.trans hsub)
      exact sub_le_sub_iff.mpr htot
    let g' : Finset E' → K := fun S ↦ max (g (S.map ι)) (g (insert e₀ (S.map ι)) - α)
    let h' : Finset E' → K := fun S ↦ min (h (S.map ι)) (h (insert e₀ (S.map ι)) - α)
    have hα_ge : ∀ A : Finset E', g (insert e₀ (A.map ι)) - h (A.map ι) ≤ α :=
      fun A ↦ Finset.le_sup' (f := fun S : Finset E' ↦ g (insert e₀ (S.map ι)) - h (S.map ι))
        (Finset.mem_univ A)
    have hα_le : ∀ B : Finset E', α ≤ h (insert e₀ (B.map ι)) - g (B.map ι) :=
      fun B ↦ hαβ.trans (Finset.inf'_le
        (f := fun S : Finset E' ↦ h (insert e₀ (S.map ι)) - g (S.map ι)) (Finset.mem_univ B))
    have hg'0 : g' ∅ = 0 := by
      have h0 : g {e₀} - 0 ≤ α := by simpa [hh0] using hα_ge ∅
      have h0' : g {e₀} - α ≤ 0 := sub_nonpos.mpr (by simpa using h0)
      simpa [g', hg0] using h0'
    have hh'0 : h' ∅ = 0 := by
      have h0 : α ≤ h {e₀} - 0 := by simpa [hg0] using hα_le ∅
      have h0' : 0 ≤ h {e₀} - α := sub_nonneg.mpr (by simpa using h0)
      simpa [h', hh0] using h0'
    have hg'h' : ∀ S : Finset E', g' S ≤ h' S := by
      intro S
      simp only [g', h', max_le_iff, le_min_iff]
      have h1 : g (insert e₀ (S.map ι)) - α ≤ h (S.map ι) := sub_le_comm.mp (hα_ge S)
      have h2 : g (S.map ι) ≤ h (insert e₀ (S.map ι)) - α := le_sub_comm.mp (hα_le S)
      exact ⟨⟨hgh _, h1⟩, ⟨h2, sub_le_sub_right (hgh _) α⟩⟩
    obtain ⟨m', hm'⟩ := ih E' hcard' g' h' hg'0 hh'0
      (frank_supermodular_step e₀ hg α) (frank_submodular_step e₀ hh α) hg'h'
    let m : E → K := fun e ↦ if he : e = e₀ then α else m' ⟨e, he⟩
    refine ⟨m, fun S ↦ ?_⟩
    let S' : Finset E' := Finset.univ.filter (fun u : E' ↦ u.1 ∈ S)
    have hsum_eq : ∑ e ∈ S'.map ι, m e = ∑ u ∈ S', m' u := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      change (if he : u.1 = e₀ then α else m' ⟨u.1, he⟩) = m' u
      simp [u.2]
    have hbounds := hm' S'
    by_cases he₀ : e₀ ∈ S
    · have hS_eq : S = insert e₀ (S'.map ι) := by
        ext e
        by_cases he : e = e₀
        · subst he; simp [he₀]
        · simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, he, false_or, S', ι]
          exact ⟨fun h ↦ ⟨⟨e, he⟩, h, rfl⟩, fun ⟨u, hu, hue⟩ ↦ hue ▸ hu⟩
      have he₀_not : e₀ ∉ S'.map ι := by
        simp only [Finset.mem_map, ι, not_exists, not_and]
        intro u _
        exact u.2
      have hsumS : ∑ e ∈ S, m e = α + ∑ u ∈ S', m' u := by
        rw [hS_eq, Finset.sum_insert he₀_not, hsum_eq]
        simp [m]
      have hg_le : g S - α ≤ ∑ u ∈ S', m' u := by
        rw [hS_eq]
        exact (le_max_right _ _).trans hbounds.1
      have hh_ge : ∑ u ∈ S', m' u ≤ h S - α := by
        rw [hS_eq]
        exact hbounds.2.trans (min_le_right _ _)
      refine ⟨?_, ?_⟩
      · rw [hsumS, add_comm]
        exact sub_le_iff_le_add.mp hg_le
      · rw [hsumS, add_comm]
        exact le_sub_iff_add_le.mp hh_ge
    · have hS_eq : S = S'.map ι := by
        ext e
        by_cases he : e = e₀
        · subst he
          simp only [Finset.mem_map, ι, he₀, false_iff, not_exists, not_and]
          intro u _
          exact u.2
        · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, S', ι]
          exact ⟨fun h ↦ ⟨⟨e, he⟩, h, rfl⟩, fun ⟨u, hu, hue⟩ ↦ hue ▸ hu⟩
      have hsumS : ∑ e ∈ S, m e = ∑ u ∈ S', m' u := by
        rw [hS_eq, hsum_eq]
      rw [hsumS, hS_eq]
      exact ⟨(le_max_left _ _).trans hbounds.1, hbounds.2.trans (min_le_left _ _)⟩

/-- Negation-duality form of Frank's discrete separation theorem using
`TauCeti.IsSubmodular (fun S ↦ -g S)` directly. -/
theorem frankDiscreteSeparation_of_isSubmodular_neg {E K : Type*} [Finite E] [DecidableEq E]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {g h : Finset E → K} (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hg : TauCeti.IsSubmodular (fun S ↦ -g S)) (hh : TauCeti.IsSubmodular h)
    (hgh : ∀ S : Finset E, g S ≤ h S) :
    ∃ m : E → K, ∀ S : Finset E, g S ≤ ∑ e ∈ S, m e ∧ ∑ e ∈ S, m e ≤ h S := by
  refine frankDiscreteSeparation_submodularSup hg0 hh0 ?_ hh hgh
  intro A B
  have h1 : -g (A ∪ B) + -g (A ∩ B) ≤ -g A + -g B := hg.apply A B
  have h2 := neg_le_neg h1
  simpa [neg_add, add_comm] using h2

/-- Real-valued corollary of Frank's discrete separation theorem. -/
theorem frankDiscreteSeparation_real {E : Type*} [Finite E] [DecidableEq E]
    {g h : Finset E → ℝ} (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hg : ∀ A B : Finset E, g A + g B ≤ g (A ∪ B) + g (A ∩ B)) (hh : TauCeti.IsSubmodular h)
    (hgh : ∀ S : Finset E, g S ≤ h S) :
    ∃ m : E → ℝ, ∀ S : Finset E, g S ≤ ∑ e ∈ S, m e ∧ ∑ e ∈ S, m e ≤ h S :=
  frankDiscreteSeparation_submodularSup hg0 hh0 hg hh hgh

/-- Integer-valued (integral) corollary of Frank's discrete separation theorem. -/
theorem frankDiscreteSeparation_int {E : Type*} [Finite E] [DecidableEq E]
    {g h : Finset E → ℤ} (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hg : ∀ A B : Finset E, g A + g B ≤ g (A ∪ B) + g (A ∩ B)) (hh : TauCeti.IsSubmodular h)
    (hgh : ∀ S : Finset E, g S ≤ h S) :
    ∃ m : E → ℤ, ∀ S : Finset E, g S ≤ ∑ e ∈ S, m e ∧ ∑ e ∈ S, m e ≤ h S :=
  frankDiscreteSeparation_submodularSup hg0 hh0 hg hh hgh

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness on `Fin 2` for `multilinearExtension_upConcave_crossNeg`: the rank-one
uniform cap function `S ↦ min (S.card : ℝ) 1` is submodular, its multilinear extension satisfies
all three curvature properties, and its off-diagonal second partial derivative is strictly negative
(`-1 < 0`) at `![1 / 2, 1 / 2]`. -/
theorem multilinearExtension_upConcave_crossNeg_finTwo_witness :
    let f : Finset (Fin 2) → ℝ := fun S ↦ min (S.card : ℝ) 1
    TauCeti.IsSubmodular f ∧
      Optimization.IsDRSubmodularOn (Set.Icc (0 : Fin 2 → ℝ) 1)
        (Optimization.multilinearExtension f) ∧
      fderiv ℝ (fun z ↦ fderiv ℝ (Optimization.multilinearExtension f) z (Pi.single 0 1))
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) (Pi.single 1 1) = -1 ∧
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun t ↦ Optimization.multilinearExtension f (0 + t • (1 : Fin 2 → ℝ))) ∧
      ConvexOn ℝ Set.univ
        (fun t : ℝ ↦ Optimization.multilinearExtension f
          ((![1 / 2, 1 / 2] : Fin 2 → ℝ) + t • (Pi.single 0 1 - Pi.single 1 1))) := by
  intro f
  have hf_eq : f = Optimization.uniformCapOneRealFinTwo := rfl
  have hf : TauCeti.IsSubmodular f :=
    Optimization.isPolymatroidFn_uniformCapOneRealFinTwo.submodular
  have hmain := multilinearExtension_upConcave_crossNeg hf
  have hhalf : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ Set.Icc (0 : Fin 2 → ℝ) 1 := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> norm_num
  have hcross : fderiv ℝ (fun z ↦ fderiv ℝ (Optimization.multilinearExtension f) z (Pi.single 0 1))
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) (Pi.single 1 1) = -1 := by
    rw [Optimization.fderiv_fderiv_multilinearExtension_single_of_ne f _
      (by decide : (0 : Fin 2) ≠ 1)]
    have hfun : Optimization.multilinearExtension f = fun y ↦ y 0 + y 1 - y 0 * y 1 :=
      funext Optimization.multilinearExtension_uniformCapOneRealFinTwo
    rw [hfun]
    norm_num [Function.update]
  refine ⟨hf, hmain.1.1, hcross, ?_, hmain.2.2 _ hhalf 0 1 (by decide)⟩
  exact hmain.2.1 0 1 ⟨le_rfl, fun _ ↦ zero_le_one⟩ (fun _ ↦ zero_le_one)
    (by rw [zero_add]; exact ⟨fun _ ↦ zero_le_one, le_rfl⟩)

/-- Non-vacuity witness on `Fin 2` for `IsDownwardClosedBoxPolytope` and
`calinescuContinuousGreedy_oneSubInvE`: on the rank-one matroid independence polytope
`P = {x : Fin 2 → ℝ | 0 ≤ x ∧ x ∈ extendedPolymatroid r}`, the constant-velocity greedy trajectory
`x t = ![t, 0]` satisfies all continuous-greedy hypotheses and attains
`(1 - Real.exp (-1)) * f {0} ≤ F (x 1)`. -/
theorem calinescuContinuousGreedy_finTwo_witness :
    let M : Matroid (Fin 2) := Matroid.unif 1 2
    let P : Set (Fin 2 → ℝ) :=
      {x : Fin 2 → ℝ | 0 ≤ x ∧
        x ∈ extendedPolymatroid (fun S : Finset (Fin 2) ↦ (M.rk (S : Set (Fin 2)) : ℝ))}
    let f : Finset (Fin 2) → ℝ := fun S ↦ min (S.card : ℝ) 1
    let x : ℝ → Fin 2 → ℝ := fun t ↦ ![t, 0]
    IsDownwardClosedBoxPolytope P ∧
      (fun e : Fin 2 ↦ if e ∈ ({0} : Finset (Fin 2)) then (1 : ℝ) else 0) ∈ P ∧
      (1 - Real.exp (-1)) * f {0} ≤ Optimization.multilinearExtension f (x 1) := by
  intro M P f x
  have hP : IsDownwardClosedBoxPolytope P := isDownwardClosedBoxPolytope_matroidIndepPolytope M
  have hrk : ∀ S : Finset (Fin 2), M.rk (S : Set (Fin 2)) = min S.card 1 := by
    intro S
    simpa [M] using Matroid.unif_rk_eq 1 2 (S : Set (Fin 2))
  have hunit_mem : (fun e : Fin 2 ↦ if e ∈ ({0} : Finset (Fin 2)) then (1 : ℝ) else 0) ∈ P := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun S ↦ ?_⟩
    dsimp only
    rw [hrk S]
    by_cases h0 : (0 : Fin 2) ∈ S
    · have hcard : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0⟩
      have hmin : min S.card 1 = 1 := min_eq_right hcard
      have hsum : ∑ e ∈ S, (if e ∈ ({0} : Finset (Fin 2)) then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_ite_mem, Finset.inter_singleton_of_mem h0, Finset.sum_singleton]
      rw [hsum, hmin]
      norm_num
    · have hsum : ∑ e ∈ S, (if e ∈ ({0} : Finset (Fin 2)) then (1 : ℝ) else 0) = 0 := by
        rw [Finset.sum_ite_mem, Finset.inter_singleton_of_notMem h0, Finset.sum_empty]
      rw [hsum]
      exact Nat.cast_nonneg _
  let v : ℝ → Fin 2 → ℝ :=
    fun _ ↦ fun e : Fin 2 ↦ if e ∈ ({0} : Finset (Fin 2)) then (1 : ℝ) else 0
  have hx_eq : x = fun t : ℝ ↦ t • v 0 := by
    ext t i
    fin_cases i <;> simp [x, v]
  have hx_cont : ContinuousOn x (Set.Icc 0 1) := by
    rw [hx_eq]
    exact (continuous_id.smul continuous_const).continuousOn
  have hx0 : x 0 = 0 := by ext i; fin_cases i <;> simp [x]
  have hx_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt x (v t) t := by
    intro t _
    rw [hx_eq]
    simpa [v] using (hasDerivAt_id t).smul_const (v 0)
  have hgreedy : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ P,
      ∑ e : Fin 2, w e * fderiv ℝ (Optimization.multilinearExtension f) (x t) (Pi.single e 1) ≤
        ∑ e : Fin 2, v t e * fderiv ℝ (Optimization.multilinearExtension f) (x t) (Pi.single e 1)
          := by
    intro t ht w hw
    have hpd := Optimization.multilinearPartialDeriv_uniformCapOneRealFinTwo (x t)
    have hd0 : fderiv ℝ (Optimization.multilinearExtension f) (x t) (Pi.single 0 1) = 1 := by
      rw [fderiv_multilinearExtension_single_eq_partialDeriv]
      change Optimization.multilinearPartialDeriv Optimization.uniformCapOneRealFinTwo 0 (x t) = 1
      rw [hpd.1]; simp [x]
    have hd1 : fderiv ℝ (Optimization.multilinearExtension f) (x t) (Pi.single 1 1) = 1 - t := by
      rw [fderiv_multilinearExtension_single_eq_partialDeriv]
      change Optimization.multilinearPartialDeriv Optimization.uniformCapOneRealFinTwo 1 (x t) =
        1 - t
      rw [hpd.2]; simp [x]
    have hw0 : 0 ≤ w 1 := hw.1 1
    have hw_sum : w 0 + w 1 ≤ 1 := by
      have h := hw.2 Finset.univ
      dsimp only at h
      rw [hrk Finset.univ, Fin.sum_univ_two] at h
      simpa using h
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hd0, hd1]
    simp only [v, Finset.mem_singleton, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    nlinarith [ht.1]
  have hpoly_f : IsPolymatroidFn f := Optimization.isPolymatroidFn_uniformCapOneRealFinTwo
  have hres := (calinescuContinuousGreedy_oneSubInvE hP hpoly_f hx_cont hx0
    (fun _ _ ↦ hunit_mem) hx_deriv hgreedy).2 {0} hunit_mem
  exact ⟨hP, hunit_mem, hres⟩

/-- Non-vacuity witness on `Matroid.unif 1 2` for `matroidBasePolytope_pipageRounding_zeroLoss`:
the strictly fractional interior point `![1 / 2, 1 / 2]` lies in the base polyhedron of `U_{1,2}`
and rounds deterministically without loss to a base `B` with strictly higher multilinear value
`3 / 4 < 1`. -/
theorem matroidBasePolytope_pipageRounding_unifOneTwo_witness :
    let M : Matroid (Fin 2) := Matroid.unif 1 2
    let f : Finset (Fin 2) → ℝ := fun S ↦ min (S.card : ℝ) 1
    let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    x ∈ basePolyhedron (fun S : Finset (Fin 2) ↦ (M.rk (S : Set (Fin 2)) : ℝ)) ∧
      ∃ B : Finset (Fin 2), M.IsBase (B : Set (Fin 2)) ∧
        Optimization.multilinearExtension f x < f B := by
  intro M f x
  have hrk : ∀ S : Finset (Fin 2), M.rk (S : Set (Fin 2)) = min S.card 1 := by
    intro S
    simpa [M] using Matroid.unif_rk_eq 1 2 (S : Set (Fin 2))
  have hx_mem : x ∈ basePolyhedron (fun S : Finset (Fin 2) ↦ (M.rk (S : Set (Fin 2)) : ℝ)) := by
    refine ⟨fun S ↦ ?_, ?_⟩
    · dsimp only
      rw [hrk S]
      by_cases hS : S = ∅
      · subst hS; simp
      · have hpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        have hmin : min S.card 1 = 1 := min_eq_right hpos
        rw [hmin]
        have hle : ∑ e ∈ S, x e ≤ ∑ e : Fin 2, x e :=
          Finset.sum_le_univ_sum_of_nonneg (fun i ↦ by fin_cases i <;> norm_num [x])
        have huniv : ∑ e : Fin 2, x e = 1 := by rw [Fin.sum_univ_two]; norm_num [x]
        push_cast
        linarith
    · dsimp only
      rw [hrk Finset.univ, Fin.sum_univ_two]
      norm_num [x]
  refine ⟨hx_mem, ?_⟩
  have hf_sub : TauCeti.IsSubmodular f :=
    Optimization.isPolymatroidFn_uniformCapOneRealFinTwo.submodular
  obtain ⟨B, hB_base, _⟩ := matroidBasePolytope_pipageRounding_zeroLoss M hf_sub hx_mem
  have hFx : Optimization.multilinearExtension f x = 3 / 4 := by
    change Optimization.multilinearExtension Optimization.uniformCapOneRealFinTwo x = 3 / 4
    rw [Optimization.multilinearExtension_uniformCapOneRealFinTwo]
    norm_num [x]
  have hB_card : B.card = 1 := by
    have h := (Matroid.unif_isBase_iff (k := 1) (n := 2) (by decide)).mp hB_base
    simpa using congrArg ENat.toNat h
  have hfB : f B = 1 := by
    simp [f, hB_card]
  exact ⟨B, hB_base, by linarith⟩

/-- Positive integer separation witness on `Fin 2` for `frankDiscreteSeparation_int`:
`g S = if S.card = 2 then 3 else S.card` (supermodular) and `h S = min (2 * S.card) 3`
(submodular) satisfy `g ≤ h` and admit an integral modular separator `m : Fin 2 → ℤ`. -/
theorem frankDiscreteSeparation_int_witness :
    let g : Finset (Fin 2) → ℤ := fun S ↦ if S.card = 2 then 3 else (S.card : ℤ)
    let h : Finset (Fin 2) → ℤ := fun S ↦ min (2 * (S.card : ℤ)) 3
    g ∅ = 0 ∧ h ∅ = 0 ∧
      (∀ A B : Finset (Fin 2), g A + g B ≤ g (A ∪ B) + g (A ∩ B)) ∧ TauCeti.IsSubmodular h ∧
      (∀ S : Finset (Fin 2), g S ≤ h S) ∧
      ∃ m : Fin 2 → ℤ, ∀ S : Finset (Fin 2), g S ≤ ∑ e ∈ S, m e ∧ ∑ e ∈ S, m e ≤ h S := by
  intro g h
  have hg0 : g ∅ = 0 := by simp [g]
  have hh0 : h ∅ = 0 := by simp [h]
  have hg : ∀ A B : Finset (Fin 2), g A + g B ≤ g (A ∪ B) + g (A ∩ B) := by decide
  have hh : TauCeti.IsSubmodular h := by
    rw [TauCeti.isSubmodular_def]
    decide
  have hgh : ∀ S : Finset (Fin 2), g S ≤ h S := by decide
  exact ⟨hg0, hh0, hg, hh, hgh, frankDiscreteSeparation_int hg0 hh0 hg hh hgh⟩

/-- Negative sharpness witness on `Fin 2` for Frank's discrete separation theorem: when `g ≤ h`
fails (`g S = 2 * S.card` supermodular and `h S = S.card` submodular), no modular separator
`m : Fin 2 → ℤ` exists. -/
theorem frankDiscreteSeparation_neg_witness :
    let g : Finset (Fin 2) → ℤ := fun S ↦ 2 * (S.card : ℤ)
    let h : Finset (Fin 2) → ℤ := fun S ↦ (S.card : ℤ)
    g ∅ = 0 ∧ h ∅ = 0 ∧
      (∀ A B : Finset (Fin 2), g A + g B ≤ g (A ∪ B) + g (A ∩ B)) ∧ TauCeti.IsSubmodular h ∧
      ¬ ∃ m : Fin 2 → ℤ, ∀ S : Finset (Fin 2), g S ≤ ∑ e ∈ S, m e ∧ ∑ e ∈ S, m e ≤ h S := by
  intro g h
  have hg0 : g ∅ = 0 := by simp [g]
  have hh0 : h ∅ = 0 := by simp [h]
  have hg : ∀ A B : Finset (Fin 2), g A + g B ≤ g (A ∪ B) + g (A ∩ B) := by decide
  have hh : TauCeti.IsSubmodular h := by
    rw [TauCeti.isSubmodular_def]
    decide
  refine ⟨hg0, hh0, hg, hh, ?_⟩
  rintro ⟨m, hm⟩
  have h0 := hm {0}
  simp [g, h] at h0
  omega

end Optimization.ADMMMultilinearNetCode
