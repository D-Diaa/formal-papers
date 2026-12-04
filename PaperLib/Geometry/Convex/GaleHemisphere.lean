/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.OrderType.Defs
public import Mathlib.Analysis.Convex.Extreme

import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic
import PaperLib.Combinatorics.SimpleGraph.Schrijver.Defs
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Gale–Petty Open-Hemisphere Depth, Convex-Hull Interiors, and Moment-Curve Realizations

This module develops under standard Lean axioms the combinatorial and convex geometry of
open-hemisphere depth for finite point configurations in `EuclideanSpace ℝ (Fin d)`:

1. **Open-hemisphere depth for finite sets and indexed families**:
   `EuclideanSpace.OpenHalfspaceDepth` and `EuclideanSpace.OpenHalfspaceDepthFamily`, together
   with monotonicity, single-point erasure bounds, positive scaling invariance, equivalence with
   indexed families, and bijection invariance.
2. **Extreme-point, convex-hull interior, and ball perturbation stability criteria**:
   general-position characterization of extreme points via supporting closed halfspaces
   (`EuclideanSpace.mem_extremePoints_convexHull_iff_exists_openHalfspace`), duality between
   origin extremality in `insert 0 S` and depth `1`
   (`EuclideanSpace.zero_mem_extremePoints_convexHull_insert_iff`), equivalence between
   `0 ∈ interior (convexHull ℝ S)` and `OpenHalfspaceDepth S 1`
   (`EuclideanSpace.zero_mem_interior_convexHull_iff_openHalfspaceDepth_one`), inscribed
   closed-ball extraction
   (`EuclideanSpace.exists_closedBall_subset_interior_convexHull_of_openHalfspaceDepth`),
   and quantitative perturbation stability of inscribed closed balls around any center `y`
   (`EuclideanSpace.closedBall_quarter_subset_interior_convexHull_of_dist_lt`).
3. **Gale–Petty lower bound, general-position existence, and concrete `m = 1` witness**:
   the sharp lower bound `d + 2 * m - 1 ≤ Fintype.card ι` via orthogonal projection induction
   (`EuclideanSpace.openHalfspaceDepthFamily_card_ge`,
   `EuclideanSpace.openHalfspaceDepth_card_ge`),
   sharpness below the threshold (`EuclideanSpace.not_openHalfspaceDepthFamily_of_card_lt`,
   `EuclideanSpace.not_openHalfspaceDepth_of_card_lt`), existence of general-position realizing
   configurations of exact cardinality `d + 2 * m - 1` via compactness on the unit sphere and
   Baire perturbation of the alternating moment curve
   (`EuclideanSpace.exists_openHalfspaceDepth_generalPosition`), and the explicit `m = 1` centered
   coordinate simplex witness (`EuclideanSpace.centeredCoordSimplex`,
   `EuclideanSpace.openHalfspaceDepth_centeredCoordSimplex`,
   `EuclideanSpace.not_openHalfspaceDepth_centeredCoordSimplex_erase`).

## Main declarations

* `EuclideanSpace.OpenHalfspaceDepth`, `EuclideanSpace.openHalfspaceDepth_def`,
  `EuclideanSpace.openHalfspaceDepth_iff`, `EuclideanSpace.OpenHalfspaceDepth.mono`,
  `EuclideanSpace.OpenHalfspaceDepth.superset`, `EuclideanSpace.OpenHalfspaceDepth.of_le`,
  `EuclideanSpace.OpenHalfspaceDepth.card_filter_pos`,
  `EuclideanSpace.OpenHalfspaceDepth.erase_ge`, `EuclideanSpace.OpenHalfspaceDepth.smul_pos`
* `EuclideanSpace.OpenHalfspaceDepthFamily`, `EuclideanSpace.openHalfspaceDepthFamily_def`,
  `EuclideanSpace.openHalfspaceDepthFamily_iff`, `EuclideanSpace.openHalfspaceDepth_iff_family`,
  `EuclideanSpace.openHalfspaceDepth_image_iff_family`,
  `EuclideanSpace.OpenHalfspaceDepthFamily.comp_equiv`,
  `EuclideanSpace.openHalfspaceDepthFamily_comp_equiv_iff`,
  `EuclideanSpace.OpenHalfspaceDepthFamily.mono`,
  `EuclideanSpace.OpenHalfspaceDepthFamily.smul_pos`
* `EuclideanSpace.mem_extremePoints_convexHull_iff_exists_openHalfspace`,
  `EuclideanSpace.zero_mem_extremePoints_convexHull_insert_iff`,
  `EuclideanSpace.zero_mem_interior_convexHull_iff_openHalfspaceDepth_one`,
  `EuclideanSpace.exists_closedBall_subset_interior_convexHull_of_openHalfspaceDepth`,
  `EuclideanSpace.closedBall_quarter_subset_interior_convexHull_of_dist_lt`
* `EuclideanSpace.openHalfspaceDepthFamily_card_ge`, `EuclideanSpace.openHalfspaceDepth_card_ge`,
  `EuclideanSpace.not_openHalfspaceDepthFamily_of_card_lt`,
  `EuclideanSpace.not_openHalfspaceDepth_of_card_lt`
* `EuclideanSpace.exists_openHalfspaceDepth_generalPosition`
* `EuclideanSpace.centeredCoordSimplex`, `EuclideanSpace.centeredCoordSimplex_def`,
  `EuclideanSpace.card_centeredCoordSimplex`, `EuclideanSpace.zero_notMem_centeredCoordSimplex`,
  `EuclideanSpace.isInGeneralPositionSet_insert_zero_centeredCoordSimplex`,
  `EuclideanSpace.openHalfspaceDepth_centeredCoordSimplex`,
  `EuclideanSpace.not_openHalfspaceDepth_centeredCoordSimplex_erase`
-/

public section

namespace EuclideanSpace

open Finset PaperLib.EuclideanSpace
open scoped InnerProductSpace

/-! ### 1. Open-Hemisphere Depth for Finite Sets and Families -/

section OpenHalfspaceDepth

/-- A finite set `S : Finset (EuclideanSpace ℝ (Fin d))` has *open-hemisphere depth `m`* if
every open linear halfspace `{x | 0 < ⟪u, x⟫_ℝ}` (`u ≠ 0`) contains at least `m` points of
`S`. -/
def OpenHalfspaceDepth {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (m : ℕ) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 → m ≤ (S.filter fun x ↦ 0 < ⟪u, x⟫_ℝ).card

/-- Definitional unfolding of `EuclideanSpace.OpenHalfspaceDepth`. -/
theorem openHalfspaceDepth_def {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (m : ℕ) :
    OpenHalfspaceDepth S m =
      (∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 → m ≤ (S.filter fun x ↦ 0 < ⟪u, x⟫_ℝ).card) := by
  rfl

/-- Characterization of `EuclideanSpace.OpenHalfspaceDepth`. -/
theorem openHalfspaceDepth_iff {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))} {m : ℕ} :
    OpenHalfspaceDepth S m ↔
      ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 → m ≤ (S.filter fun x ↦ 0 < ⟪u, x⟫_ℝ).card := by
  exact Iff.rfl

/-- Monotonicity of `OpenHalfspaceDepth` in both the point set (`S ⊆ T`) and depth (`n ≤ m`). -/
theorem OpenHalfspaceDepth.mono {d m n : ℕ} {S T : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : OpenHalfspaceDepth S m) (hST : S ⊆ T) (hnm : n ≤ m) :
    OpenHalfspaceDepth T n := by
  intro u hu
  exact (hnm.trans (hS u hu)).trans (Finset.card_le_card (Finset.filter_subset_filter _ hST))

/-- Passing to a superset preserves `OpenHalfspaceDepth`. -/
theorem OpenHalfspaceDepth.superset {d m : ℕ} {S T : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : OpenHalfspaceDepth S m) (hST : S ⊆ T) :
    OpenHalfspaceDepth T m :=
  hS.mono hST le_rfl

/-- Decreasing the depth threshold preserves `OpenHalfspaceDepth`. -/
theorem OpenHalfspaceDepth.of_le {d m n : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : OpenHalfspaceDepth S m) (hnm : n ≤ m) :
    OpenHalfspaceDepth S n :=
  hS.mono Subset.rfl hnm

/-- Direct open-halfspace cardinality lower bound from `OpenHalfspaceDepth`. -/
theorem OpenHalfspaceDepth.card_filter_pos {d m : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : OpenHalfspaceDepth S m) {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    m ≤ (S.filter fun x ↦ 0 < ⟪u, x⟫_ℝ).card :=
  hS u hu

/-- Erasing a single point from `S` reduces open-hemisphere depth by at most `1`. -/
theorem OpenHalfspaceDepth.erase_ge {d m : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : OpenHalfspaceDepth S m) (x : EuclideanSpace ℝ (Fin d)) :
    OpenHalfspaceDepth (S.erase x) (m - 1) := by
  classical
  intro u hu
  have hle : (S.filter fun y ↦ 0 < ⟪u, y⟫_ℝ).card ≤
      ((S.erase x).filter fun y ↦ 0 < ⟪u, y⟫_ℝ).card + 1 := by
    rw [Finset.filter_erase]
    have hpred := Finset.pred_card_le_card_erase (s := S.filter fun y ↦ 0 < ⟪u, y⟫_ℝ) (a := x)
    omega
  have hm := hS u hu
  omega

/-- Positive uniform scaling of `S` preserves `OpenHalfspaceDepth`. -/
theorem OpenHalfspaceDepth.smul_pos {d m : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : OpenHalfspaceDepth S m) {c : ℝ} (hc : 0 < c) :
    OpenHalfspaceDepth (S.image fun x ↦ c • x) m := by
  classical
  intro u hu
  have hinj : Function.Injective (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) :=
    smul_right_injective _ hc.ne'
  have hsub : ((S.filter fun x ↦ 0 < ⟪u, x⟫_ℝ).image fun x ↦ c • x) ⊆
      (S.image fun x ↦ c • x).filter fun y ↦ 0 < ⟪u, y⟫_ℝ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_image_of_mem _ hx.1, ?_⟩
    rw [real_inner_smul_right]
    exact mul_pos hc hx.2
  calc
    m ≤ (S.filter fun x ↦ 0 < ⟪u, x⟫_ℝ).card := hS u hu
    _ = ((S.filter fun x ↦ 0 < ⟪u, x⟫_ℝ).image fun x ↦ c • x).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((S.image fun x ↦ c • x).filter fun y ↦ 0 < ⟪u, y⟫_ℝ).card :=
      Finset.card_le_card hsub

/-- An indexed finite family `s : ι → EuclideanSpace ℝ (Fin d)` has *open-hemisphere depth `m`*
if every open linear halfspace `{x | 0 < ⟪u, x⟫_ℝ}` (`u ≠ 0`) contains at least `m` indices
`i : ι`. -/
def OpenHalfspaceDepthFamily {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (m : ℕ) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 → m ≤ (Finset.univ.filter fun i ↦ 0 < ⟪u, s i⟫_ℝ).card

/-- Definitional unfolding of `EuclideanSpace.OpenHalfspaceDepthFamily`. -/
theorem openHalfspaceDepthFamily_def {d : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    OpenHalfspaceDepthFamily s m =
      (∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
        m ≤ (Finset.univ.filter fun i ↦ 0 < ⟪u, s i⟫_ℝ).card) := by
  rfl

/-- Characterization of `EuclideanSpace.OpenHalfspaceDepthFamily`. -/
theorem openHalfspaceDepthFamily_iff {d : ℕ} {ι : Type*} [Fintype ι]
    {s : ι → EuclideanSpace ℝ (Fin d)} {m : ℕ} :
    OpenHalfspaceDepthFamily s m ↔
      ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 →
        m ≤ (Finset.univ.filter fun i ↦ 0 < ⟪u, s i⟫_ℝ).card := by
  exact Iff.rfl

/-- Equivalence between `OpenHalfspaceDepth` of a `Finset` and `OpenHalfspaceDepthFamily` of its
canonical subtype inclusion. -/
theorem openHalfspaceDepth_iff_family {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (m : ℕ) :
    OpenHalfspaceDepth S m ↔ OpenHalfspaceDepthFamily ((↑) : S → EuclideanSpace ℝ (Fin d)) m := by
  rw [openHalfspaceDepth_iff, openHalfspaceDepthFamily_iff]
  refine forall₂_congr fun u _ ↦ ?_
  have hcard :
      (Finset.univ.filter fun x : S ↦ 0 < ⟪u, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ).card =
        (S.filter fun x ↦ 0 < ⟪u, x⟫_ℝ).card := by
    refine Finset.card_bij (fun x _ ↦ (x : EuclideanSpace ℝ (Fin d))) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨x.2, hx.2⟩
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact ⟨⟨y, hy.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩, rfl⟩
  rw [hcard]

/-- Equivalence between `OpenHalfspaceDepth` of the image of an injective family and
`OpenHalfspaceDepthFamily` of the family itself. -/
theorem openHalfspaceDepth_image_iff_family {d : ℕ} {ι : Type*} [Fintype ι]
    {s : ι → EuclideanSpace ℝ (Fin d)} (hs : Function.Injective s) (m : ℕ) :
    OpenHalfspaceDepth (Finset.univ.image s) m ↔ OpenHalfspaceDepthFamily s m := by
  classical
  rw [openHalfspaceDepth_iff, openHalfspaceDepthFamily_iff]
  refine forall₂_congr fun u _ ↦ ?_
  have himg :
      (Finset.univ.image s).filter (fun x ↦ 0 < ⟪u, x⟫_ℝ) =
        (Finset.univ.filter fun i ↦ 0 < ⟪u, s i⟫_ℝ).image s := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, hpos⟩
      exact ⟨i, hpos, rfl⟩
    · rintro ⟨i, hpos, rfl⟩
      exact ⟨⟨i, rfl⟩, hpos⟩
  rw [himg, Finset.card_image_of_injective _ hs]

/-- Precomposing an indexed family with an equivalence preserves `OpenHalfspaceDepthFamily`. -/
theorem OpenHalfspaceDepthFamily.comp_equiv {d m : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {s : ι → EuclideanSpace ℝ (Fin d)} (hs : OpenHalfspaceDepthFamily s m) (e : ι' ≃ ι) :
    OpenHalfspaceDepthFamily (s ∘ e) m := by
  intro u hu
  have hcard :
      (Finset.univ.filter fun i' ↦ 0 < ⟪u, (s ∘ e) i'⟫_ℝ).card =
        (Finset.univ.filter fun i ↦ 0 < ⟪u, s i⟫_ℝ).card := by
    refine Finset.card_bij (fun i' _ ↦ e i') ?_ ?_ ?_
    · intro i' hi'
      rw [Finset.mem_filter] at hi' ⊢
      exact ⟨Finset.mem_univ _, hi'.2⟩
    · intro a _ b _ hab
      exact e.injective hab
    · intro i hi
      rw [Finset.mem_filter] at hi
      refine ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply i⟩
      simpa using hi.2
  rw [hcard]
  exact hs u hu

/-- Equivalence invariance of `OpenHalfspaceDepthFamily` under index bijections. -/
theorem openHalfspaceDepthFamily_comp_equiv_iff {d m : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) {s : ι → EuclideanSpace ℝ (Fin d)} :
    OpenHalfspaceDepthFamily (s ∘ e) m ↔ OpenHalfspaceDepthFamily s m := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_equiv e⟩
  simpa [Function.comp_def] using h.comp_equiv e.symm

/-- Monotonicity of `OpenHalfspaceDepthFamily` in the depth threshold (`n ≤ m`). -/
theorem OpenHalfspaceDepthFamily.mono {d m n : ℕ} {ι : Type*} [Fintype ι]
    {s : ι → EuclideanSpace ℝ (Fin d)} (hs : OpenHalfspaceDepthFamily s m) (hnm : n ≤ m) :
    OpenHalfspaceDepthFamily s n :=
  fun u hu ↦ hnm.trans (hs u hu)

/-- Elementwise positive scaling preserves `OpenHalfspaceDepthFamily`. -/
theorem OpenHalfspaceDepthFamily.smul_pos {d m : ℕ} {ι : Type*} [Fintype ι]
    {s : ι → EuclideanSpace ℝ (Fin d)} (hs : OpenHalfspaceDepthFamily s m)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    OpenHalfspaceDepthFamily (fun i ↦ c i • s i) m := by
  intro u hu
  have heq :
      (Finset.univ.filter fun i ↦ 0 < ⟪u, c i • s i⟫_ℝ) =
        Finset.univ.filter fun i ↦ 0 < ⟪u, s i⟫_ℝ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, real_inner_smul_right]
    exact mul_pos_iff_of_pos_left (hc i)
  rw [heq]
  exact hs u hu

end OpenHalfspaceDepth

/-! ### 2. Extreme Points, Convex-Hull Interiors, and Ball Perturbation Stability -/

section InteriorAndExtremePoints

private lemma isLinearMap_inner {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    IsLinearMap ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫_ℝ) :=
  { map_add := fun x y ↦ inner_add_right u x y
    map_smul := fun c x ↦ real_inner_smul_right u x c }

private lemma mem_extremePoints_convexHull_of_affineIndependent {d : ℕ}
    {H : Finset (EuclideanSpace ℝ (Fin d))}
    (haff : AffineIndependent ℝ ((↑) : H → EuclideanSpace ℝ (Fin d)))
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ H) :
    p ∈ (convexHull ℝ (H : Set (EuclideanSpace ℝ (Fin d)))).extremePoints ℝ := by
  classical
  refine mem_extremePoints.mpr ⟨subset_convexHull ℝ _ hp, fun x₁ hx₁ x₂ hx₂ hopen ↦ ?_⟩
  rcases Finset.mem_convexHull'.mp hx₁ with ⟨a, ha0, hasum, hax₁⟩
  rcases Finset.mem_convexHull'.mp hx₂ with ⟨b, hb0, hbsum, hbx₂⟩
  rcases hopen with ⟨r, t, hr, ht, hrt, hcombo⟩
  let c : H → ℝ := fun y ↦ r * a y.1 + t * b y.1 - if y.1 = p then 1 else 0
  have hsum_c : ∑ y : H, c y = 0 := by
    have h1 : ∑ y : H, a y.1 = 1 := by
      simpa using (Finset.sum_coe_sort H a).trans hasum
    have h2 : ∑ y : H, b y.1 = 1 := by
      simpa using (Finset.sum_coe_sort H b).trans hbsum
    have h3 : (∑ y : H, if y.1 = p then (1 : ℝ) else 0) = 1 := by
      have hp' : (⟨p, hp⟩ : H) ∈ (Finset.univ : Finset H) := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨p, hp⟩]
      · simp
      · intro y _ hy
        simp [Subtype.ext_iff] at hy
        simp [hy]
      · intro hnot
        exact absurd hp' hnot
    simp only [c, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h3]
    linarith
  have hcomb_c : Finset.univ.weightedVSub ((↑) : H → EuclideanSpace ℝ (Fin d)) c = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum_c 0]
    simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero]
    have hxa : ∑ y : H, a y.1 • (y : EuclideanSpace ℝ (Fin d)) = x₁ := by
      simpa using (Finset.sum_coe_sort H (fun y ↦ a y • y)).trans hax₁
    have hxb : ∑ y : H, b y.1 • (y : EuclideanSpace ℝ (Fin d)) = x₂ := by
      simpa using (Finset.sum_coe_sort H (fun y ↦ b y • y)).trans hbx₂
    have hxp : (∑ y : H, (if y.1 = p then (1 : ℝ) else 0) •
        (y : EuclideanSpace ℝ (Fin d))) = p := by
      rw [Finset.sum_eq_single ⟨p, hp⟩]
      · simp
      · intro y _ hy
        simp [Subtype.ext_iff] at hy
        simp [hy]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    have hsplit : ∑ y : H, c y • (y : EuclideanSpace ℝ (Fin d)) =
        r • (∑ y : H, a y.1 • (y : EuclideanSpace ℝ (Fin d))) +
          t • (∑ y : H, b y.1 • (y : EuclideanSpace ℝ (Fin d))) -
          ∑ y : H, (if y.1 = p then (1 : ℝ) else 0) • (y : EuclideanSpace ℝ (Fin d)) := by
      simp only [c, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.smul_sum, mul_smul]
    rw [hsplit, hxa, hxb, hxp, ← hcombo]
    simp
  rw [affineIndependent_iff_of_fintype] at haff
  have hc0 := haff c hsum_c hcomb_c
  have ha_eq : ∀ y ∈ H, y ≠ p → a y = 0 := by
    intro y hy hne
    have hcy := hc0 ⟨y, hy⟩
    simp only [c, hne, ↓reduceIte, sub_zero] at hcy
    have ha_nonneg : 0 ≤ r * a y := mul_nonneg hr.le (ha0 y hy)
    have hb_nonneg : 0 ≤ t * b y := mul_nonneg ht.le (hb0 y hy)
    have hra : r * a y = 0 := by linarith
    exact (mul_eq_zero.mp hra).resolve_left hr.ne'
  have hb_eq : ∀ y ∈ H, y ≠ p → b y = 0 := by
    intro y hy hne
    have hcy := hc0 ⟨y, hy⟩
    simp only [c, hne, ↓reduceIte, sub_zero] at hcy
    have ha_nonneg : 0 ≤ r * a y := mul_nonneg hr.le (ha0 y hy)
    have hb_nonneg : 0 ≤ t * b y := mul_nonneg ht.le (hb0 y hy)
    have htb : t * b y = 0 := by linarith
    exact (mul_eq_zero.mp htb).resolve_left ht.ne'
  have hap : a p = 1 := by
    rw [← hasum, Finset.sum_eq_single p]
    · exact fun y hy hne ↦ ha_eq y hy hne
    · intro hnot
      exact absurd hp hnot
  have hbp : b p = 1 := by
    rw [← hbsum, Finset.sum_eq_single p]
    · exact fun y hy hne ↦ hb_eq y hy hne
    · intro hnot
      exact absurd hp hnot
  refine ⟨?_, ?_⟩
  · rw [← hax₁, Finset.sum_eq_single p]
    · simp [hap]
    · intro y hy hne
      simp [ha_eq y hy hne]
    · intro hnot
      exact absurd hp hnot
  · rw [← hbx₂, Finset.sum_eq_single p]
    · simp [hbp]
    · intro y hy hne
      simp [hb_eq y hy hne]
    · intro hnot
      exact absurd hp hnot

/-- In positive dimension `1 ≤ d`, a point `p ∈ P` of a finite general-position set `P` is an
extreme point of `convexHull ℝ P` if and only if there exists a nonzero vector `u` maximizing
`x ↦ ⟪u, x⟫_ℝ` over `P` at `p`. -/
theorem mem_extremePoints_convexHull_iff_exists_openHalfspace {d : ℕ} (hd : 1 ≤ d)
    {P : Finset (EuclideanSpace ℝ (Fin d))} (hP : IsInGeneralPositionSet P)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ P) :
    p ∈ (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d)))).extremePoints ℝ ↔
      ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ ∀ x ∈ P, ⟪u, x⟫_ℝ ≤ ⟪u, p⟫_ℝ := by
  classical
  constructor
  · intro hp_ext
    by_cases hPe : (P.erase p).Nonempty
    · have hnot : p ∉ convexHull ℝ ((P.erase p : Finset _) : Set (EuclideanSpace ℝ (Fin d))) := by
        have hP_conv : Convex ℝ (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d)))) :=
          convex_convexHull ℝ _
        have hp_diff := hP_conv.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hp_ext
        intro hmem
        apply hp_diff.2
        refine convexHull_mono (fun x hx ↦ ?_) hmem
        rcases Finset.mem_coe.mp hx with hx'
        rw [Finset.mem_erase] at hx'
        exact ⟨subset_convexHull ℝ _ hx'.2, hx'.1⟩
      let K' : Set (EuclideanSpace ℝ (Fin d)) :=
        convexHull ℝ ((P.erase p : Finset _) : Set (EuclideanSpace ℝ (Fin d)))
      have hK'_conv : Convex ℝ K' := convex_convexHull ℝ _
      have hK'_comp : IsCompact K' := (P.erase p).finite_toSet.isCompact_convexHull ℝ
      have hdisj : Disjoint K' ({p} : Set (EuclideanSpace ℝ (Fin d))) :=
        Set.disjoint_singleton_right.mpr hnot
      obtain ⟨f, a, b, hfa, hab, hfb⟩ :=
        geometric_hahn_banach_compact_closed hK'_conv hK'_comp (convex_singleton p)
          isClosed_singleton hdisj
      let u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
      have hu_apply : ∀ x, ⟪u, x⟫_ℝ = f x :=
        fun x ↦ InnerProductSpace.toDual_symm_apply
      rcases hPe with ⟨x₀, hx₀⟩
      have hx₀_K' : x₀ ∈ K' := subset_convexHull ℝ _ hx₀
      have hfp_gt : f x₀ < f p := (hfa x₀ hx₀_K').trans (hab.trans (hfb p rfl))
      have hu0 : u ≠ 0 := by
        intro hzero
        rw [← hu_apply x₀, ← hu_apply p, hzero, inner_zero_left, inner_zero_left] at hfp_gt
        exact lt_irrefl 0 hfp_gt
      refine ⟨u, hu0, fun x hx ↦ ?_⟩
      rw [hu_apply, hu_apply]
      by_cases hxp : x = p
      · subst hxp
        exact le_rfl
      · have hxK' : x ∈ K' := subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hxp, hx⟩)
        exact ((hfa x hxK').trans (hab.trans (hfb p rfl))).le
    · rw [Finset.not_nonempty_iff_eq_empty] at hPe
      let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
      have hu0 : u ≠ 0 := by
        intro hzero
        have h0 := congr_fun (congr_arg WithLp.ofLp hzero) ⟨0, hd⟩
        simp [u] at h0
      refine ⟨u, hu0, fun x hx ↦ ?_⟩
      by_cases hxp : x = p
      · subst hxp
        exact le_rfl
      · exfalso
        have : x ∈ P.erase p := Finset.mem_erase.mpr ⟨hxp, hx⟩
        rw [hPe] at this
        exact Finset.notMem_empty _ this
  · rintro ⟨u, hu0, hle⟩
    let K : Set (EuclideanSpace ℝ (Fin d)) :=
      convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin d)))
    let f : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := InnerProductSpace.toDual ℝ _ u
    have hf_apply : ∀ x, f x = ⟪u, x⟫_ℝ :=
      fun x ↦ InnerProductSpace.toDual_apply_apply
    let F : Set (EuclideanSpace ℝ (Fin d)) := f.toExposed K
    have hK_le : ∀ y ∈ K, f y ≤ f p := by
      intro y hy
      have hsub : (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ {x | f x ≤ f p} := by
        intro x hx
        rw [Set.mem_ofPred_eq, hf_apply, hf_apply]
        exact hle x hx
      have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin d) | f x ≤ f p} :=
        convex_halfSpace_le f.toLinearMap.isLinear (f p)
      exact convexHull_min hsub hconv hy
    have hpF : p ∈ F := ⟨subset_convexHull ℝ _ hp, fun y hy ↦ hK_le y hy⟩
    have hF_ext : IsExtreme ℝ K F := ContinuousLinearMap.toExposed.isExposed.isExtreme
    let H : Finset (EuclideanSpace ℝ (Fin d)) := P.filter fun x ↦ ⟪u, x⟫_ℝ = ⟪u, p⟫_ℝ
    have hpH : p ∈ H := Finset.mem_filter.mpr ⟨hp, rfl⟩
    have hHP : H ⊆ P := Finset.filter_subset _ _
    have hF_eq : F = convexHull ℝ (H : Set (EuclideanSpace ℝ (Fin d))) := by
      apply Set.Subset.antisymm
      · intro z ⟨hzK, hzmax⟩
        rcases Finset.mem_convexHull'.mp hzK with ⟨w, hw0, hwsum, hwz⟩
        have hfz_eq : f z = f p := le_antisymm (hK_le z hzK) (hzmax p (subset_convexHull ℝ _ hp))
        have hsum_zero : ∑ x ∈ P, w x * (⟪u, p⟫_ℝ - ⟪u, x⟫_ℝ) = 0 := by
          have h1 : ∑ x ∈ P, w x * ⟪u, x⟫_ℝ = f z := by
            rw [← hwz, hf_apply]
            simp [inner_sum, real_inner_smul_right]
          have h2 : ∑ x ∈ P, w x * ⟪u, p⟫_ℝ = f p := by
            rw [← Finset.sum_mul, hwsum, one_mul, hf_apply]
          simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, hfz_eq, sub_self]
        have hw_zero : ∀ x ∈ P, x ∉ H → w x = 0 := by
          intro x hxP hxH
          have hterm : w x * (⟪u, p⟫_ℝ - ⟪u, x⟫_ℝ) = 0 := by
            refine (Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦ ?_).mp hsum_zero x hxP
            exact mul_nonneg (hw0 y hy) (sub_nonneg.mpr (hle y hy))
          rcases mul_eq_zero.mp hterm with hwx | hdiff
          · exact hwx
          · exfalso
            apply hxH
            exact Finset.mem_filter.mpr ⟨hxP, (sub_eq_zero.mp hdiff).symm⟩
        refine Finset.mem_convexHull'.mpr ⟨w, fun y hy ↦ hw0 y (hHP hy), ?_, ?_⟩
        · rw [← hwsum]
          exact Finset.sum_subset hHP fun x hx hxH ↦ hw_zero x hx hxH
        · rw [← hwz]
          exact Finset.sum_subset hHP fun x hx hxH ↦ by simp [hw_zero x hx hxH]
      · refine convexHull_min (fun x hx ↦ ?_) (ContinuousLinearMap.toExposed.isExposed.convex
          (convex_convexHull ℝ _))
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        refine ⟨subset_convexHull ℝ _ hx.1, fun y hy ↦ ?_⟩
        rw [hf_apply x, hx.2, ← hf_apply p]
        exact hK_le y hy
    have hH_card : H.card ≤ d := by
      by_contra! hgt
      obtain ⟨s, hsH, hscard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
      have hsP : s ⊆ P := hsH.trans hHP
      have hs_aff : AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin d)) :=
        (isInGeneralPositionSet_iff.mp hP) s hsP (by omega)
      have hfinrank_s :
          Module.finrank ℝ (vectorSpan ℝ (s : Set (EuclideanSpace ℝ (Fin d)))) = d := by
        have hrange : Set.range ((↑) : s → EuclideanSpace ℝ (Fin d)) = (s : Set _) := by
          ext x
          simp
        rw [← hrange]
        exact hs_aff.finrank_vectorSpan (by simpa using hscard)
      have hsub_orth :
          vectorSpan ℝ (s : Set (EuclideanSpace ℝ (Fin d))) ≤ (Submodule.span ℝ {u})ᗮ := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro v ⟨x, hx, y, hy, rfl⟩
        dsimp only
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
        have hxH := (Finset.mem_filter.mp (hsH hx)).2
        have hyH := (Finset.mem_filter.mp (hsH hy)).2
        rw [vsub_eq_sub, inner_sub_right, hxH, hyH, sub_self]
      have hfinrank_orth :
          Module.finrank ℝ (Submodule.span ℝ {u})ᗮ = d - 1 := by
        have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({u} : Set _))
        rw [finrank_span_singleton hu0, finrank_euclideanSpace_fin] at hsum
        omega
      have hle_fin := (Submodule.finrank_mono hsub_orth).trans_eq hfinrank_orth
      rw [hfinrank_s] at hle_fin
      omega
    have hH_aff : AffineIndependent ℝ ((↑) : H → EuclideanSpace ℝ (Fin d)) :=
      (isInGeneralPositionSet_iff.mp hP) H hHP (by omega)
    have hp_extF : p ∈ F.extremePoints ℝ := by
      rw [hF_eq]
      exact mem_extremePoints_convexHull_of_affineIndependent hH_aff hpH
    exact hF_ext.extremePoints_subset_extremePoints hp_extF

/-- For a finite set `S` such that `insert 0 S` is in general position (`1 ≤ d`), `0` is an
extreme point of `convexHull ℝ (insert 0 S)` if and only if `S` fails to have open-hemisphere
depth `1`. -/
theorem zero_mem_extremePoints_convexHull_insert_iff {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hgp : IsInGeneralPositionSet (insert 0 S)) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈
        (convexHull ℝ ((insert 0 S : Finset _) : Set _)).extremePoints ℝ ↔
      ¬ OpenHalfspaceDepth S 1 := by
  rw [mem_extremePoints_convexHull_iff_exists_openHalfspace hd hgp (Finset.mem_insert_self 0 S),
    openHalfspaceDepth_iff]
  push Not
  constructor
  · rintro ⟨u, hu0, hle⟩
    refine ⟨u, hu0, ?_⟩
    have hemp : (S.filter fun x ↦ 0 < ⟪u, x⟫_ℝ) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_filter] at hx
      have hx_le := hle x (Finset.mem_insert_of_mem hx.1)
      rw [inner_zero_right] at hx_le
      exact absurd (lt_of_lt_of_le hx.2 hx_le) (lt_irrefl 0)
    rw [hemp, Finset.card_empty]
    omega
  · rintro ⟨v, hv0, hlt⟩
    refine ⟨v, hv0, fun x hx ↦ ?_⟩
    rw [inner_zero_right]
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · simp
    · have hemp : (S.filter fun y ↦ 0 < ⟪v, y⟫_ℝ) = ∅ :=
        Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt)
      have hnot : x ∉ S.filter fun y ↦ 0 < ⟪v, y⟫_ℝ := by
        rw [hemp]
        exact Finset.notMem_empty _
      rw [Finset.mem_filter] at hnot
      exact not_lt.mp fun hpos ↦ hnot ⟨hxS, hpos⟩

/-- In positive dimension `1 ≤ d`, `0` lies in the interior of `convexHull ℝ S` if and only if
`S` has open-hemisphere depth at least `1`. -/
theorem zero_mem_interior_convexHull_iff_openHalfspaceDepth_one {d : ℕ} (hd : 1 ≤ d)
    (S : Finset (EuclideanSpace ℝ (Fin d))) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set _)) ↔
      OpenHalfspaceDepth S 1 := by
  rw [openHalfspaceDepth_iff]
  constructor
  · intro h0 u hu0
    by_contra! hlt
    have hemp : (S.filter fun x ↦ 0 < ⟪u, x⟫_ℝ) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have hle : ∀ x ∈ S, ⟪u, x⟫_ℝ ≤ 0 := by
      intro x hx
      by_contra! hpos
      have hmem : x ∈ S.filter fun y ↦ 0 < ⟪u, y⟫_ℝ := Finset.mem_filter.mpr ⟨hx, hpos⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    have hsub : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) ⊆
        {x : EuclideanSpace ℝ (Fin d) | ⟪u, x⟫_ℝ ≤ 0} :=
      convexHull_min (fun x hx ↦ hle x hx) (convex_halfSpace_le (isLinearMap_inner u) 0)
    obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
    let v : EuclideanSpace ℝ (Fin d) := (r / (2 * ‖u‖)) • u
    have hv_ball : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
      have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hpos : 0 < r / (2 * ‖u‖) := by positivity
      have hmul : r / (2 * ‖u‖) * ‖u‖ = r / 2 := by field_simp [hunorm.ne']
      rw [abs_of_pos hpos, hmul]
      linarith
    have hv_hull : v ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) :=
      interior_subset (hball hv_ball)
    have hv_le := hsub hv_hull
    rw [Set.mem_ofPred_eq, real_inner_smul_right, real_inner_self_eq_norm_sq] at hv_le
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hv_pos : 0 < (r / (2 * ‖u‖)) * ‖u‖ ^ 2 := by positivity
    linarith
  · intro hS
    let K : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
    have hS_ne : S.Nonempty := by
      let u₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
      have hu₀ : u₀ ≠ 0 := by
        intro hzero
        have h0 := congr_fun (congr_arg WithLp.ofLp hzero) ⟨0, hd⟩
        simp [u₀] at h0
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hS u₀ hu₀))
      exact ⟨x, (Finset.mem_filter.mp hx).1⟩
    have hspan_top : affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d))) = ⊤ := by
      by_contra hne
      have hdir_lt :
          (affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d)))).direction < ⊤ := by
        refine lt_of_le_of_ne le_top fun htop ↦ hne ?_
        obtain ⟨x₀, hx₀⟩ := hS_ne
        have hx₀_span : x₀ ∈ affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d))) :=
          subset_affineSpan ℝ _ hx₀
        refine eq_top_iff.mpr fun y _ ↦ ?_
        have hmem_dir :
            y -ᵥ x₀ ∈ (affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d)))).direction := by
          rw [htop]
          trivial
        simpa using AffineSubspace.vadd_mem_of_mem_direction hmem_dir hx₀_span
      have horth_ne :
          (affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d)))).directionᗮ ≠ ⊥ := by
        intro heq
        rw [Submodule.orthogonal_eq_bot_iff] at heq
        exact hdir_lt.ne heq
      obtain ⟨u, hu_mem, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
      obtain ⟨x₀, hx₀⟩ := hS_ne
      have hconst : ∀ x ∈ S, ⟪u, x⟫_ℝ = ⟪u, x₀⟫_ℝ := by
        intro x hx
        have hsub_mem :
            x - x₀ ∈ (affineSpan ℝ (S : Set (EuclideanSpace ℝ (Fin d)))).direction := by
          rw [direction_affineSpan]
          exact vsub_mem_vectorSpan ℝ hx hx₀
        have horth := (Submodule.mem_orthogonal' _ u).mp hu_mem (x - x₀) hsub_mem
        rw [inner_sub_right] at horth
        linarith
      rcases le_or_gt ⟪u, x₀⟫_ℝ 0 with hc | hc
      · have hemp : (S.filter fun x ↦ 0 < ⟪u, x⟫_ℝ) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rw [Finset.mem_filter] at hx
          linarith [hconst x hx.1]
        have hcard := hS u hu0
        rw [hemp, Finset.card_empty] at hcard
        omega
      · have hemp : (S.filter fun x ↦ 0 < ⟪-u, x⟫_ℝ) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rw [Finset.mem_filter] at hx
          rw [inner_neg_left] at hx
          linarith [hconst x hx.1]
        have hcard := hS (-u) (neg_ne_zero.mpr hu0)
        rw [hemp, Finset.card_empty] at hcard
        omega
    have hint_ne : (interior K).Nonempty :=
      interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspan_top
    by_contra h0
    have hK_conv : Convex ℝ K := convex_convexHull ℝ _
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK_conv.interior isOpen_interior h0
    let u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
    have hu_apply : ∀ x, ⟪u, x⟫_ℝ = f x :=
      fun x ↦ InnerProductSpace.toDual_symm_apply
    have hu0 : u ≠ 0 := by
      obtain ⟨y, hy⟩ := hint_ne
      have hfy : f y < f 0 := hf y hy
      rw [map_zero] at hfy
      intro hzero
      rw [← hu_apply y, hzero, inner_zero_left] at hfy
      exact lt_irrefl 0 hfy
    have hcl : closure (interior K) = closure K :=
      hK_conv.closure_interior_eq_closure_of_nonempty_interior hint_ne
    have hf_le : ∀ x ∈ S, ⟪u, x⟫_ℝ ≤ 0 := by
      intro x hx
      rw [hu_apply]
      have hx_cl : x ∈ closure (interior K) := by
        rw [hcl]
        exact subset_closure (subset_convexHull ℝ _ hx)
      have hle_zero : interior K ⊆ {y : EuclideanSpace ℝ (Fin d) | f y ≤ 0} := fun y hy ↦ by
        rw [Set.mem_ofPred_eq]
        simpa only [map_zero] using (hf y hy).le
      exact (isClosed_le f.continuous continuous_const).closure_subset_iff.mpr hle_zero hx_cl
    have hemp : (S.filter fun x ↦ 0 < ⟪u, x⟫_ℝ) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_filter] at hx
      linarith [hf_le x hx.1]
    have hcard := hS u hu0
    rw [hemp, Finset.card_empty] at hcard
    omega

/-- If `S` has open-hemisphere depth at least `1` in positive dimension `1 ≤ d`, then
`interior (convexHull ℝ S)` contains a closed ball of positive radius centered at `0`. -/
theorem exists_closedBall_subset_interior_convexHull_of_openHalfspaceDepth {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hS : OpenHalfspaceDepth S 1) :
    ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆
        interior (convexHull ℝ (S : Set _)) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (S : Set _)) :=
    (zero_mem_interior_convexHull_iff_openHalfspaceDepth_one hd S).mpr hS
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  refine ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (by linarith)).trans hball⟩

/-- **Quantitative ball-perturbation stability**: if
`Metric.closedBall y r ⊆ interior (convexHull ℝ (p '' J))` for `r > 0` and
`dist (q i) (p i) < r / 2` for all `i ∈ J`, then
`Metric.closedBall y (r / 4) ⊆ interior (convexHull ℝ (q '' J))`. -/
theorem closedBall_quarter_subset_interior_convexHull_of_dist_lt {d : ℕ} {ι : Type*}
    (J : Finset ι) {p q : ι → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall y r ⊆ interior (convexHull ℝ (p '' (J : Set ι))))
    (hdist : ∀ i ∈ J, dist (q i) (p i) < r / 2) :
    Metric.closedBall y (r / 4) ⊆ interior (convexHull ℝ (q '' (J : Set ι))) := by
  have hy_mem : y ∈ convexHull ℝ (p '' (J : Set ι)) :=
    interior_subset (hball (Metric.mem_closedBall_self hr.le))
  have hJ_ne : J.Nonempty := by
    by_contra h_emp
    rw [Finset.not_nonempty_iff_eq_empty] at h_emp
    subst h_emp
    simp at hy_mem
  have hhalf_subset : Metric.closedBall y (r / 2) ⊆ convexHull ℝ (q '' (J : Set ι)) := by
    intro z hz
    by_contra hz_not
    let Kq : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (q '' (J : Set ι))
    have hKq_conv : Convex ℝ Kq := convex_convexHull ℝ _
    have hKq_comp : IsCompact Kq := (J.finite_toSet.image q).isCompact_convexHull ℝ
    have hdisj : Disjoint Kq ({z} : Set (EuclideanSpace ℝ (Fin d))) :=
      Set.disjoint_singleton_right.mpr hz_not
    obtain ⟨f, a, b, hfa, hab, hfb⟩ :=
      geometric_hahn_banach_compact_closed hKq_conv hKq_comp (convex_singleton z)
        isClosed_singleton hdisj
    let u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
    have hu_apply : ∀ x, ⟪u, x⟫_ℝ = f x :=
      fun x ↦ InnerProductSpace.toDual_symm_apply
    have hu0 : u ≠ 0 := by
      rcases hJ_ne with ⟨i₀, hi₀⟩
      have hlt : f (q i₀) < f z :=
        (hfa (q i₀) (subset_convexHull ℝ _ ⟨i₀, hi₀, rfl⟩)).trans (hab.trans (hfb z rfl))
      intro hzero
      rw [← hu_apply (q i₀), ← hu_apply z, hzero, inner_zero_left, inner_zero_left] at hlt
      exact lt_irrefl 0 hlt
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let v : EuclideanSpace ℝ (Fin d) := y + (r / ‖u‖) • u
    have hv_ball : v ∈ Metric.closedBall y r := by
      rw [Metric.mem_closedBall, dist_eq_norm, show v - y = (r / ‖u‖) • u by simp [v],
        norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hunorm),
        div_mul_cancel₀ _ hunorm.ne']
    have hv_hull : v ∈ convexHull ℝ (p '' (J : Set ι)) := interior_subset (hball hv_ball)
    have hex_i : ∃ i ∈ J, f v ≤ f (p i) := by
      by_contra! hlt_all
      have hsub : p '' (J : Set ι) ⊆ {x | f x < f v} := by
        rintro _ ⟨i, hi, rfl⟩
        exact hlt_all i hi
      have hconv_lt : Convex ℝ {x : EuclideanSpace ℝ (Fin d) | f x < f v} :=
        convex_halfSpace_lt f.toLinearMap.isLinear (f v)
      have hv_lt : f v < f v := convexHull_min hsub hconv_lt hv_hull
      exact lt_irrefl _ hv_lt
    rcases hex_i with ⟨i, hi, hfv_le⟩
    have hfv_eq : f v = f y + r * ‖u‖ := by
      rw [← hu_apply v, ← hu_apply y]
      simp only [v, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hsq : r / ‖u‖ * ‖u‖ ^ 2 = r * ‖u‖ := by
        field_simp [hunorm.ne']
      rw [hsq]
    have hpi_qi : f (p i) - f (q i) < (r / 2) * ‖u‖ := by
      rw [← hu_apply (p i), ← hu_apply (q i), ← inner_sub_right]
      calc
        ⟪u, p i - q i⟫_ℝ ≤ ‖u‖ * ‖p i - q i‖ := real_inner_le_norm u (p i - q i)
        _ = ‖u‖ * dist (q i) (p i) := by rw [dist_comm, dist_eq_norm]
        _ < ‖u‖ * (r / 2) := mul_lt_mul_of_pos_left (hdist i hi) hunorm
        _ = (r / 2) * ‖u‖ := mul_comm _ _
    have hfz_fy : f z - f y ≤ (r / 2) * ‖u‖ := by
      rw [← hu_apply z, ← hu_apply y, ← inner_sub_right]
      have hz_norm : ‖z - y‖ ≤ r / 2 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      calc
        ⟪u, z - y⟫_ℝ ≤ ‖u‖ * ‖z - y‖ := real_inner_le_norm u (z - y)
        _ ≤ ‖u‖ * (r / 2) := mul_le_mul_of_nonneg_left hz_norm hunorm.le
        _ = (r / 2) * ‖u‖ := mul_comm _ _
    have hqi_z : f (q i) < f z :=
      (hfa (q i) (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)).trans (hab.trans (hfb z rfl))
    linarith
  have hquarter : Metric.closedBall y (r / 4) ⊆ Metric.ball y (r / 2) :=
    Metric.closedBall_subset_ball (by linarith)
  exact hquarter.trans
    (Set.Subset.trans Metric.ball_subset_interior_closedBall (interior_mono hhalf_subset))

end InteriorAndExtremePoints

/-! ### 3. Gale–Petty Lower Bound and Sharpness Below Threshold -/

section LowerBound

private theorem openHalfspaceDepthFamily_card_ge_aux :
    ∀ k : ℕ, ∀ {m : ℕ}, 1 ≤ m →
      ∀ {ι : Type*} [Fintype ι], ∀ {s : ι → EuclideanSpace ℝ (Fin (k + 1))},
        OpenHalfspaceDepthFamily s m → (k + 1) + 2 * m - 1 ≤ Fintype.card ι := by
  intro k
  classical
  induction k with
  | zero =>
    intro m _ ι _ s hs
    let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have hu0 : u ≠ 0 := by
      intro hzero
      have h0 := congr_fun (congr_arg WithLp.ofLp hzero) 0
      simp [u] at h0
    let A : Finset ι := Finset.univ.filter fun i ↦ 0 < ⟪u, s i⟫_ℝ
    let B : Finset ι := Finset.univ.filter fun i ↦ 0 < ⟪-u, s i⟫_ℝ
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hiA hiB
      rw [Finset.mem_filter] at hiA hiB
      rw [inner_neg_left] at hiB
      linarith
    have hA : m ≤ A.card := hs u hu0
    have hB : m ≤ B.card := hs (-u) (neg_ne_zero.mpr hu0)
    have hsum : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
    have hle : (A ∪ B).card ≤ Fintype.card ι := Finset.card_le_univ _
    omega
  | succ k ih =>
    intro m hm ι _ s hs
    let u₀ : EuclideanSpace ℝ (Fin (k + 1 + 1)) := EuclideanSpace.single 0 (1 : ℝ)
    have hu₀ : u₀ ≠ 0 := by
      intro hzero
      have h0 := congr_fun (congr_arg WithLp.ofLp hzero) 0
      simp [u₀] at h0
    obtain ⟨i₀, hi₀_mem⟩ := Finset.card_pos.mp (lt_of_lt_of_le hm (hs u₀ hu₀))
    have hi₀_pos : 0 < ⟪u₀, s i₀⟫_ℝ := (Finset.mem_filter.mp hi₀_mem).2
    have hsi₀_ne : s i₀ ≠ 0 := by
      intro hzero
      rw [hzero, inner_zero_right] at hi₀_pos
      exact lt_irrefl 0 hi₀_pos
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin (k + 1 + 1))) := (Submodule.span ℝ {s i₀})ᗮ
    let b : OrthonormalBasis (Fin (k + 1)) ℝ W :=
      OrthonormalBasis.fromOrthogonalSpanSingleton (k + 1) hsi₀_ne
    let π : EuclideanSpace ℝ (Fin (k + 1 + 1)) →L[ℝ] W := W.orthogonalProjectionOnto
    let ι' := {i : ι // i ≠ i₀}
    let s' : ι' → EuclideanSpace ℝ (Fin (k + 1)) := fun i ↦ b.repr (π (s i.1))
    have hs' : OpenHalfspaceDepthFamily s' m := by
      intro w hw
      let z : W := b.repr.symm w
      let u : EuclideanSpace ℝ (Fin (k + 1 + 1)) := (z : EuclideanSpace ℝ (Fin (k + 1 + 1)))
      have hu0 : u ≠ 0 := by
        intro hzero
        have hz0 : z = 0 := Subtype.ext hzero
        have hw0 : w = 0 := by
          simpa [z] using congr_arg b.repr hz0
        exact hw hw0
      have hui₀ : ⟪u, s i₀⟫_ℝ = 0 := by
        have hz_orth : u ∈ (Submodule.span ℝ {s i₀})ᗮ := z.2
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hz_orth
        exact hz_orth
      have hinner : ∀ i : ι', ⟪w, s' i⟫_ℝ = ⟪u, s i.1⟫_ℝ := by
        intro i
        have hw_repr : w = b.repr z := (b.repr.apply_symm_apply w).symm
        calc
          ⟪w, s' i⟫_ℝ = ⟪b.repr z, b.repr (π (s i.1))⟫_ℝ := by rw [hw_repr]
          _ = ⟪z, π (s i.1)⟫_ℝ := b.repr.inner_map_map z (π (s i.1))
          _ = ⟪u, (π (s i.1) : EuclideanSpace ℝ (Fin (k + 1 + 1)))⟫_ℝ := rfl
          _ = ⟪u, s i.1⟫_ℝ := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left z (s i.1)
      have hcard_eq :
          (Finset.univ.filter fun i : ι' ↦ 0 < ⟪w, s' i⟫_ℝ).card =
            (Finset.univ.filter fun i : ι ↦ 0 < ⟪u, s i⟫_ℝ).card := by
        refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, hinner i ▸ hi.2⟩
        · intro a _ b _ hab
          exact Subtype.ext hab
        · intro i hi
          rw [Finset.mem_filter] at hi
          have hne : i ≠ i₀ := by
            intro heq
            subst heq
            linarith [hi.2, hui₀]
          refine ⟨⟨i, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [hinner]
          exact hi.2
      rw [hcard_eq]
      exact hs u hu0
    have hIH := ih hm hs'
    have hcard_split : Fintype.card ι = Fintype.card ι' + 1 := by
      have h := Fintype.card_subtype_compl (fun i : ι ↦ i = i₀)
      have h1 : Fintype.card {i : ι // i = i₀} = 1 := by simp
      have h2 : Fintype.card ι' = Fintype.card {i : ι // ¬ (i = i₀)} :=
        Fintype.card_congr (Equiv.refl _)
      omega
    omega

/-- **Gale–Petty lower bound (family form)**: in dimension `1 ≤ d`, any finite family
`s : ι → EuclideanSpace ℝ (Fin d)` of open-hemisphere depth `m` (`1 ≤ m`) has cardinality at
least `d + 2 * m - 1`. -/
theorem openHalfspaceDepthFamily_card_ge {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {ι : Type*} [Fintype ι] {s : ι → EuclideanSpace ℝ (Fin d)}
    (hs : OpenHalfspaceDepthFamily s m) :
    d + 2 * m - 1 ≤ Fintype.card ι := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact openHalfspaceDepthFamily_card_ge_aux k hm hs

/-- **Gale–Petty lower bound (`Finset` form)**: in dimension `1 ≤ d`, any finite set
`S : Finset (EuclideanSpace ℝ (Fin d))` of open-hemisphere depth `m` (`1 ≤ m`) has cardinality at
least `d + 2 * m - 1`. -/
theorem openHalfspaceDepth_card_ge {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hs : OpenHalfspaceDepth S m) :
    d + 2 * m - 1 ≤ S.card := by
  have hfam := (openHalfspaceDepth_iff_family S m).mp hs
  simpa using openHalfspaceDepthFamily_card_ge hd hm hfam

/-- Threshold sharpness (family form): for `1 ≤ d` and `1 ≤ m`, no indexed family of cardinality
strictly less than `d + 2 * m - 1` can have open-hemisphere depth `m`. -/
theorem not_openHalfspaceDepthFamily_of_card_lt {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {ι : Type*} [Fintype ι] (s : ι → EuclideanSpace ℝ (Fin d))
    (hcard : Fintype.card ι < d + 2 * m - 1) :
    ¬ OpenHalfspaceDepthFamily s m :=
  fun hs ↦ absurd (openHalfspaceDepthFamily_card_ge hd hm hs) (not_le_of_gt hcard)

/-- Threshold sharpness (`Finset` form): for `1 ≤ d` and `1 ≤ m`, no finite point set of
cardinality strictly less than `d + 2 * m - 1` can have open-hemisphere depth `m`. -/
theorem not_openHalfspaceDepth_of_card_lt {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {S : Finset (EuclideanSpace ℝ (Fin d))} (hcard : S.card < d + 2 * m - 1) :
    ¬ OpenHalfspaceDepth S m :=
  fun hs ↦ absurd (openHalfspaceDepth_card_ge hd hm hs) (not_le_of_gt hcard)

end LowerBound

/-! ### 4. Gale–Petty General-Position Existence via Moment Curve Perturbation -/

section UpperBound

private lemma isInGeneralPositionSet_of_inGeneralPosition_image {d : ℕ} {ι : Type*} [Fintype ι]
    {q : ι → EuclideanSpace ℝ (Fin d)} (hq : InGeneralPosition q) (hinj : Function.Injective q) :
    IsInGeneralPositionSet (Finset.univ.image q) := by
  classical
  rw [isInGeneralPositionSet_iff]
  intro s hs hscard
  let t : Finset ι := Finset.univ.filter fun i ↦ q i ∈ s
  have ht_card : t.card = s.card := by
    refine Finset.card_bij (fun i _ ↦ q i) ?_ ?_ ?_
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ hij
      exact hinj hij
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hs hx)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have haff := hq t (by omega)
  let e : s ≃ t :=
    { toFun := fun x ↦
        ⟨(Finset.mem_image.mp (hs x.2)).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [(Finset.mem_image.mp (hs x.2)).choose_spec.2]
          exact x.2⟩⟩
      invFun := fun i ↦ ⟨q i.1, (Finset.mem_filter.mp i.2).2⟩
      left_inv := fun x ↦ Subtype.ext (Finset.mem_image.mp (hs x.2)).choose_spec.2
      right_inv := fun i ↦ Subtype.ext (hinj (Finset.mem_image.mp (hs
        ((Finset.mem_filter.mp i.2).2))).choose_spec.2) }
  have hcomp : ((↑) : s → EuclideanSpace ℝ (Fin d)) = (fun i : t ↦ q i.1) ∘ e := by
    ext x j
    change x.1 j = q (Finset.mem_image.mp (hs x.2)).choose j
    rw [(Finset.mem_image.mp (hs x.2)).choose_spec.2]
  rw [hcomp]
  exact haff.comp_embedding e.toEmbedding

/-- **Gale–Petty existence theorem**: for every `1 ≤ d` and `1 ≤ m`, there exists a finite set
`S : Finset (EuclideanSpace ℝ (Fin d))` of exact cardinality `d + 2 * m - 1` such that `0 ∉ S`,
`insert 0 S` is in general position, and `S` has open-hemisphere depth `m`. -/
theorem exists_openHalfspaceDepth_generalPosition {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      S.card = d + 2 * m - 1 ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∉ S ∧
      IsInGeneralPositionSet (insert 0 S) ∧
      OpenHalfspaceDepth S m := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let N := k + 2 * m
  have hN_pos : 0 < N := by omega
  let g₀ : Fin N → EuclideanSpace ℝ (Fin (k + 1)) :=
    fun i ↦ WithLp.toLp 2 (galeMomentVec k i.1)
  have hN_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  let M : ℝ := (Finset.univ : Finset (Fin N)).sup' hN_ne (fun i ↦ ‖g₀ i‖) + 1
  have hM_ge : 1 ≤ M := by
    have h0 : 0 ≤ (Finset.univ : Finset (Fin N)).sup' hN_ne (fun i ↦ ‖g₀ i‖) :=
      le_trans (norm_nonneg _) (Finset.le_sup' (fun i ↦ ‖g₀ i‖) (Finset.mem_univ ⟨0, hN_pos⟩))
    linarith
  have hM_pos : 0 < M := by linarith
  have hnorm_lt : ∀ i : Fin N, ‖g₀ i‖ < M := fun i ↦ by
    have hle := Finset.le_sup' (fun i ↦ ‖g₀ i‖) (Finset.mem_univ i)
    linarith
  have hsphere_cov :
      ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
        ∃ A : Finset (Fin N), ∃ c : ℝ,
          A.card = m ∧ 0 < c ∧ ∀ i ∈ A, c ≤ ⟪u, g₀ i⟫_ℝ := by
    intro u hu
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hu0 : u ≠ 0 := fun hzero ↦ by simp [hzero] at hu_norm
    let x : Fin (k + 1) → ℝ := fun j ↦ u j
    have hx0 : x ≠ 0 := fun hzero ↦ hu0 (PiLp.ext fun j ↦ congrFun hzero j)
    obtain ⟨A, hA_mem, hA_pos⟩ := exists_cyclicallyStable_in_open_hemisphere hm hx0
    have hA_card : A.card = m := (Finset.mem_cyclicallyStableFinsets.mp hA_mem).1
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    let c : ℝ := A.inf' hA_ne fun i ↦ ⟪u, g₀ i⟫_ℝ
    have hc_pos : 0 < c := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      have hsum : ∑ j : Fin (k + 1), x j * galeMomentVec k i.1 j = ⟪u, g₀ i⟫_ℝ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [x, g₀, mul_comm]
      rw [← hsum]
      exact hA_pos i hi
    exact ⟨A, c, hA_card, hc_pos, fun i hi ↦ Finset.inf'_le _ hi⟩
  choose A_fn c_fn hA_card hA_pos hA_le using hsphere_cov
  let U : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 →
      Set (EuclideanSpace ℝ (Fin (k + 1))) :=
    fun u ↦ Metric.ball u.1 (c_fn u.1 u.2 / (2 * M))
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    isCompact_sphere 0 1
  have hcov : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ⊆ ⋃ u, U u := by
    intro u hu
    refine Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self ?_⟩
    exact div_pos (hA_pos u hu) (by positivity)
  obtain ⟨T, hT_cov⟩ :=
    hcomp.elim_finite_subcover U (fun _ ↦ Metric.isOpen_ball) hcov
  have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1).Nonempty := by
    refine ⟨EuclideanSpace.single 0 (1 : ℝ), ?_⟩
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp
  have hT_ne : T.Nonempty := by
    rcases hsphere_ne with ⟨u₀, hu₀⟩
    obtain ⟨u, huT, _⟩ := Set.mem_iUnion₂.mp (hT_cov hu₀)
    exact ⟨u, huT⟩
  let ε₀ : ℝ := T.inf' hT_ne fun u ↦ c_fn u.1 u.2 / 2
  have hε₀_pos : 0 < ε₀ := by
    rw [Finset.lt_inf'_iff]
    intro u _
    exact half_pos (hA_pos u.1 u.2)
  have hsphere_eps :
      ∀ w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
        ∃ A : Finset (Fin N), A.card = m ∧ ∀ i ∈ A, ε₀ < ⟪w, g₀ i⟫_ℝ := by
    intro w hw
    obtain ⟨u, huT, hwu⟩ := Set.mem_iUnion₂.mp (hT_cov hw)
    refine ⟨A_fn u.1 u.2, hA_card u.1 u.2, fun i hi ↦ ?_⟩
    have hε₀_le : ε₀ ≤ c_fn u.1 u.2 / 2 := Finset.inf'_le (fun v ↦ c_fn v.1 v.2 / 2) huT
    have hdiff : ⟪u.1 - w, g₀ i⟫_ℝ < c_fn u.1 u.2 / 2 := by
      have hdist : ‖u.1 - w‖ < c_fn u.1 u.2 / (2 * M) := by
        simpa [U, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hwu
      calc
        ⟪u.1 - w, g₀ i⟫_ℝ ≤ ‖u.1 - w‖ * ‖g₀ i‖ := real_inner_le_norm (u.1 - w) (g₀ i)
        _ ≤ ‖u.1 - w‖ * M := mul_le_mul_of_nonneg_left (hnorm_lt i).le (norm_nonneg _)
        _ < (c_fn u.1 u.2 / (2 * M)) * M := mul_lt_mul_of_pos_right hdist hM_pos
        _ = c_fn u.1 u.2 / 2 := by field_simp [hM_pos.ne']
    have hcu := hA_le u.1 u.2 i hi
    rw [inner_sub_left] at hdiff
    linarith
  let p₀ : Option (Fin N) → EuclideanSpace ℝ (Fin (k + 1)) := fun x ↦ Option.elim x 0 g₀
  obtain ⟨p, hp_gp, hp_dist⟩ := exists_inGeneralPosition_dist_lt p₀ (by linarith : 0 < ε₀ / 3)
  let q : Option (Fin N) → EuclideanSpace ℝ (Fin (k + 1)) := fun x ↦ p x - p none
  have hq_gp : InGeneralPosition q := hp_gp.sub_const (p none)
  have hq_inj : Function.Injective q := hq_gp.injective (Nat.succ_pos k)
  let q' : Fin N → EuclideanSpace ℝ (Fin (k + 1)) := fun i ↦ q (some i)
  have hq'_inj : Function.Injective q' := fun i j hij ↦ Option.some.inj (hq_inj hij)
  let S : Finset (EuclideanSpace ℝ (Fin (k + 1))) := Finset.univ.image q'
  have hS_card : S.card = (k + 1) + 2 * m - 1 := by
    rw [Finset.card_image_of_injective _ hq'_inj, Finset.card_fin]
    omega
  have h0_not : (0 : EuclideanSpace ℝ (Fin (k + 1))) ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    have hq_eq : q (some i) = q none := by
      change q' i = p none - p none
      rw [hi, sub_self]
    cases hq_inj hq_eq
  have hins_eq : insert 0 S = Finset.univ.image q := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, S, q']
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨none, by simp [q]⟩
      · exact ⟨some i, rfl⟩
    · rintro ⟨(_ | i), rfl⟩
      · left; simp [q]
      · right; exact ⟨i, rfl⟩
  have hS_gp : IsInGeneralPositionSet (insert 0 S) := by
    rw [hins_eq]
    exact isInGeneralPositionSet_of_inGeneralPosition_image hq_gp hq_inj
  have hS_depth : OpenHalfspaceDepth S m := by
    intro u hu0
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let w : EuclideanSpace ℝ (Fin (k + 1)) := ‖u‖⁻¹ • u
    have hw_sph : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hunorm),
        inv_mul_cancel₀ hunorm.ne']
    obtain ⟨A, hA_card, hA_eps⟩ := hsphere_eps w hw_sph
    have hsub : A.image q' ⊆ S.filter fun x ↦ 0 < ⟪u, x⟫_ℝ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      have hdiff_norm : ‖q' i - g₀ i‖ < 2 * ε₀ / 3 := by
        have h1 : ‖p (some i) - g₀ i‖ < ε₀ / 3 := by
          simpa [dist_eq_norm, p₀] using hp_dist (some i)
        have h2 : ‖p none‖ < ε₀ / 3 := by
          simpa [dist_eq_norm, p₀] using hp_dist none
        have heq : q' i - g₀ i = (p (some i) - g₀ i) - p none := by
          simp only [q', q]
          abel
        calc
          ‖q' i - g₀ i‖ = ‖(p (some i) - g₀ i) - p none‖ := by rw [heq]
          _ ≤ ‖p (some i) - g₀ i‖ + ‖p none‖ := norm_sub_le _ _
          _ < ε₀ / 3 + ε₀ / 3 := add_lt_add h1 h2
          _ = 2 * ε₀ / 3 := by ring
      have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw_sph
      have hbound : ⟪w, g₀ i - q' i⟫_ℝ < 2 * ε₀ / 3 := by
        calc
          ⟪w, g₀ i - q' i⟫_ℝ ≤ ‖w‖ * ‖g₀ i - q' i‖ :=
            real_inner_le_norm w (g₀ i - q' i)
          _ = ‖q' i - g₀ i‖ := by rw [hw_norm, one_mul, norm_sub_rev]
          _ < 2 * ε₀ / 3 := hdiff_norm
      have hw_pos : 0 < ⟪w, q' i⟫_ℝ := by
        rw [inner_sub_right] at hbound
        linarith [hA_eps i hi]
      have hu_eq : ⟪u, q' i⟫_ℝ = ‖u‖ * ⟪w, q' i⟫_ℝ := by
        have hsmul : u = ‖u‖ • w := by
          simp only [w, smul_smul, mul_inv_cancel₀ hunorm.ne', one_smul]
        conv_lhs => rw [hsmul, real_inner_smul_left]
      rw [hu_eq]
      exact mul_pos hunorm hw_pos
    calc
      m = A.card := hA_card.symm
      _ = (A.image q').card := (Finset.card_image_of_injective _ hq'_inj).symm
      _ ≤ (S.filter fun x ↦ 0 < ⟪u, x⟫_ℝ).card := Finset.card_le_card hsub
  exact ⟨S, hS_card, h0_not, hS_gp, hS_depth⟩

end UpperBound

/-! ### 5. Base Case (under standard Lean axioms): Centered Coordinate Simplex (`m = 1`) -/

section CenteredCoordSimplex

/-- The `d + 1` vertex set `{e₀, ..., e_{d-1}, -∑ e_k}` of the centered coordinate simplex in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def centeredCoordSimplex (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  insert (- ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ))
    (Finset.univ.image fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding of `EuclideanSpace.centeredCoordSimplex`. -/
theorem centeredCoordSimplex_def (d : ℕ) :
    centeredCoordSimplex d =
      insert (- ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ))
        (Finset.univ.image fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) := by
  rfl

private lemma single_one_injective (d : ℕ) :
    Function.Injective (fun i : Fin d ↦ (EuclideanSpace.single i (1 : ℝ))) := by
  intro i j hij
  by_contra hne
  have h0 := congr_fun (congr_arg WithLp.ofLp hij) i
  simp [EuclideanSpace.single, hne] at h0

private lemma neg_sum_single_notMem_image (d : ℕ) :
    (- ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)) ∉
      Finset.univ.image (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ)) := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  have hval := congr_fun (congr_arg WithLp.ofLp hj) j
  have hlhs : (- ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)) j = -1 := by
    simp [EuclideanSpace.single, PiLp.neg_apply]
  have hrhs : EuclideanSpace.single j (1 : ℝ) j = 1 := by
    simp [EuclideanSpace.single]
  linarith

/-- `centeredCoordSimplex d` has cardinality `d + 1`. -/
@[simp, grind =]
theorem card_centeredCoordSimplex (d : ℕ) :
    (centeredCoordSimplex d).card = d + 1 := by
  rw [centeredCoordSimplex_def, Finset.card_insert_of_notMem (neg_sum_single_notMem_image d),
    Finset.card_image_of_injective _ (single_one_injective d), Finset.card_fin]

/-- In positive dimension `1 ≤ d`, `0` does not belong to `centeredCoordSimplex d`. -/
theorem zero_notMem_centeredCoordSimplex {d : ℕ} (hd : 1 ≤ d) :
    (0 : EuclideanSpace ℝ (Fin d)) ∉ centeredCoordSimplex d := by
  rw [centeredCoordSimplex_def, Finset.mem_insert, Finset.mem_image]
  rintro (h0 | ⟨i, _, hi⟩)
  · have hval := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, hd⟩
    simp [EuclideanSpace.single, PiLp.neg_apply] at hval
  · have hval := congr_fun (congr_arg WithLp.ofLp hi) i
    simp [EuclideanSpace.single] at hval

/-- In positive dimension `1 ≤ d`, `insert 0 (centeredCoordSimplex d)` is in general position. -/
theorem isInGeneralPositionSet_insert_zero_centeredCoordSimplex {d : ℕ} (hd : 1 ≤ d) :
    IsInGeneralPositionSet (insert 0 (centeredCoordSimplex d)) := by
  classical
  rw [isInGeneralPositionSet_iff]
  intro s hs hscard
  let X := insert (0 : EuclideanSpace ℝ (Fin d)) (centeredCoordSimplex d)
  have hX_card : X.card = d + 2 := by
    rw [Finset.card_insert_of_notMem (zero_notMem_centeredCoordSimplex hd),
      card_centeredCoordSimplex]
  have hex_miss : ∃ z ∈ X, z ∉ s := by
    by_contra! hsub
    have hle := Finset.card_le_card hsub
    omega
  rcases hex_miss with ⟨z, hzX, hzs⟩
  rw [affineIndependent_iff_of_fintype]
  intro w hw hcomb
  let W : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ if hx : x ∈ s then w ⟨x, hx⟩ else 0
  have hW_miss : W z = 0 := by simp [W, hzs]
  have hsum_W : ∑ x ∈ X, W x = 0 := by
    have h1 : ∑ x ∈ X, W x = ∑ x ∈ s, W x :=
      (Finset.sum_subset hs fun x _ hx ↦ by simp [W, hx]).symm
    have h2 : ∑ x ∈ s, W x = ∑ p : s, w p := by
      rw [← Finset.sum_coe_sort s W]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [W, p.2]
    rw [h1, h2, hw]
  have hlin_W : ∑ x ∈ X, W x • x = 0 := by
    have h1 : ∑ x ∈ X, W x • x = ∑ x ∈ s, W x • x :=
      (Finset.sum_subset hs fun x _ hx ↦ by simp [W, hx]).symm
    have h2 : ∑ x ∈ s, W x • x = ∑ p : s, w p • (p : EuclideanSpace ℝ (Fin d)) := by
      rw [← Finset.sum_coe_sort s (fun x ↦ W x • x)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [W, p.2]
    have h3 : ∑ p : s, w p • (p : EuclideanSpace ℝ (Fin d)) = 0 := by
      have hcomb' := hcomb
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw 0] at hcomb'
      simpa [Finset.weightedVSubOfPoint_apply] using hcomb'
    rw [h1, h2, h3]
  let vLast : EuclideanSpace ℝ (Fin d) := - ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ)
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hX_sum : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ∑ x ∈ X, f x = f 0 + f vLast + ∑ i : Fin d, f (e i) := by
    intro f
    rw [show X = insert 0 (centeredCoordSimplex d) from rfl,
      Finset.sum_insert (zero_notMem_centeredCoordSimplex hd), centeredCoordSimplex_def,
      Finset.sum_insert (neg_sum_single_notMem_image d),
      Finset.sum_image (fun a _ b _ hab ↦ single_one_injective d hab)]
    ring
  have hX_vsum :
      ∑ x ∈ X, W x • x = W 0 • 0 + W vLast • vLast + ∑ i : Fin d, W (e i) • e i := by
    rw [show X = insert 0 (centeredCoordSimplex d) from rfl,
      Finset.sum_insert (zero_notMem_centeredCoordSimplex hd), centeredCoordSimplex_def,
      Finset.sum_insert (neg_sum_single_notMem_image d),
      Finset.sum_image (fun a _ b _ hab ↦ single_one_injective d hab)]
    abel
  have hcoord : ∀ j : Fin d, W (e j) = W vLast := by
    intro j
    have h0 : ⟪e j, ∑ x ∈ X, W x • x⟫_ℝ = 0 := by rw [hlin_W, inner_zero_right]
    rw [hX_vsum, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_zero_right, mul_zero, zero_add, inner_sum] at h0
    have hev : ⟪e j, vLast⟫_ℝ = -1 := by
      simp [e, vLast, EuclideanSpace.inner_single_left]
    have hsum_ej : (∑ i : Fin d, ⟪e j, W (e i) • e i⟫_ℝ) = W (e j) := by
      rw [Finset.sum_eq_single j]
      · rw [real_inner_smul_right]
        simp [e]
      · intro i _ hij
        rw [real_inner_smul_right]
        simp [e, EuclideanSpace.inner_single_left, EuclideanSpace.single, hij.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hev, hsum_ej] at h0
    linarith
  have hW_sum_eq : W 0 + (d + 1 : ℝ) * W vLast = 0 := by
    have h := hsum_W
    rw [hX_sum] at h
    have hsum_const : ∑ i : Fin d, W (e i) = (d : ℝ) * W vLast := by
      simp [hcoord]
    rw [hsum_const] at h
    linarith
  have hvLast_zero : W vLast = 0 := by
    have hz_cases : z = 0 ∨ z = vLast ∨ ∃ j : Fin d, e j = z := by
      simpa [X, centeredCoordSimplex_def, vLast, e] using hzX
    rcases hz_cases with rfl | rfl | ⟨j, hj⟩
    · rw [hW_miss, zero_add] at hW_sum_eq
      have hd_ne : (d + 1 : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hW_sum_eq).resolve_left hd_ne
    · exact hW_miss
    · rw [← hcoord j, hj, hW_miss]
  have hW0_zero : W 0 = 0 := by
    rw [hvLast_zero, mul_zero, add_zero] at hW_sum_eq
    exact hW_sum_eq
  intro p
  have hpX : (p : EuclideanSpace ℝ (Fin d)) ∈ X := hs p.2
  have hp_cases : (p : EuclideanSpace ℝ (Fin d)) = 0 ∨
      (p : EuclideanSpace ℝ (Fin d)) = vLast ∨
      ∃ j : Fin d, e j = (p : EuclideanSpace ℝ (Fin d)) := by
    simpa [X, centeredCoordSimplex_def, vLast, e] using hpX
  have hWp : W p.1 = w p := by simp [W, p.2]
  rw [← hWp]
  rcases hp_cases with hp0 | hpv | ⟨j, hpe⟩
  · rw [hp0, hW0_zero]
  · rw [hpv, hvLast_zero]
  · rw [← hpe, hcoord j, hvLast_zero]

/-- Base case `m = 1` without Gale's lemma: `centeredCoordSimplex d` has open-hemisphere depth
`1` in every dimension `d`. -/
theorem openHalfspaceDepth_centeredCoordSimplex (d : ℕ) :
    OpenHalfspaceDepth (centeredCoordSimplex d) 1 := by
  intro u hu0
  refine Finset.card_pos.mpr ?_
  by_cases hpos : ∃ i : Fin d, 0 < u i
  · rcases hpos with ⟨i, hi⟩
    refine ⟨EuclideanSpace.single i (1 : ℝ), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · rw [centeredCoordSimplex_def]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · rw [EuclideanSpace.inner_single_right]
      simpa using hi
  · push Not at hpos
    have hex_neg : ∃ i : Fin d, u i < 0 := by
      by_contra! hge
      exact hu0 (PiLp.ext fun i ↦ le_antisymm (hpos i) (hge i))
    rcases hex_neg with ⟨i₀, hi₀⟩
    have hsum_neg : ∑ i : Fin d, u i < 0 := by
      have hneg_le : -u i₀ ≤ ∑ i : Fin d, -u i :=
        Finset.single_le_sum (fun i _ ↦ neg_nonneg.mpr (hpos i)) (Finset.mem_univ i₀)
      rw [Finset.sum_neg_distrib] at hneg_le
      linarith
    refine ⟨- ∑ i : Fin d, EuclideanSpace.single i (1 : ℝ), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · rw [centeredCoordSimplex_def]
      exact Finset.mem_insert_self _ _
    · rw [inner_neg_right, inner_sum]
      simp only [EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
      linarith

/-- Sharpness of `centeredCoordSimplex d` at `m = 1`: removing any vertex drops the
open-hemisphere depth below `1`. -/
theorem not_openHalfspaceDepth_centeredCoordSimplex_erase {d : ℕ} (hd : 1 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ centeredCoordSimplex d) :
    ¬ OpenHalfspaceDepth ((centeredCoordSimplex d).erase x) 1 := by
  refine not_openHalfspaceDepth_of_card_lt hd le_rfl ?_
  rw [Finset.card_erase_of_mem hx, card_centeredCoordSimplex]
  omega

end CenteredCoordSimplex

end EuclideanSpace
