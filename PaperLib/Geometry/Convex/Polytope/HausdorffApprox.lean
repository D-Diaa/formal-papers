module

public import PaperLib.Analysis.PolyhedralBanach.UnitBall
public import PaperLib.Geometry.Convex.MinkowskiNorm
public import PaperLib.Geometry.PolyhedralNorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Geometry.RandomPolytope.CapCovering
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Exposed

/-!
# Symmetric Polytope Reduction and Bronshteyn–Ivanov Hausdorff Approximation

Irreducible symmetric generating sets for polyhedral unit balls and polar facet polytopes,
Hilbert-space nearest-point projection and the quadratic Bronshteyn–Ivanov cap inequality,
quantitative outer facet and inner vertex Bronshteyn–Ivanov polynomial-rate approximations in
dimension `d ≥ 2`, and planar Euclidean witnesses:

- **Irreducible symmetric generating sets (`Convex.IsSymmetricIrreducible`)**: characterization of
  minimally generated symmetric polytopes (`Geometry.polyhedralUnitBall v`), reduction of any
  nonzero or spanning finite symmetric family to an irreducible one of size `N₀ ≤ N` with
  `2 * N₀` vertices (`Convex.exists_irreducible_polyhedralUnitBall_eq`), and polar duality via
  `Convex.MinkowskiNormedSpace` and `NormedSpace.IsPolyhedral.normExposedFaceEquivFacet` yielding
  `2 * M₀` facets for `{x | ∀ j : Fin M₀, |⟪g j, x⟫_ℝ| ≤ 1}`
  (`Convex.exists_irreducible_facet_representation_eq`).
- **Nearest-point projection and quadratic cap bound**: variational nearest-point projection onto
  nonempty closed convex sets (`Convex.exists_nearestPoint_inner_le_zero`), non-expansiveness
  (`Convex.norm_sub_le_of_nearestPoint`), and the Bronshteyn–Ivanov quadratic inner-product bound
  `⟪y₀ - p₀, p₀ - x⟫_ℝ ≤ ‖y₀ - y‖ ^ 2 / 4` (`Convex.inner_sub_le_norm_sq_div_four`).
- **Bronshteyn–Ivanov approximation theorems**: transported sphere covering nets without
  measurability assumptions (`Convex.exists_sphere_covering_net`), quantitative outer facet
  approximation (`Convex.exists_bronshteynIvanov_facet_approx`), and quantitative inner vertex
  approximation via polar duality (`Convex.exists_bronshteynIvanov_vertex_approx`) at rate
  `O(N ^ (-2 / (d - 1)))` in Hausdorff distance.
- **Concrete witnesses on `EuclideanSpace ℝ (Fin 2)`**: irreducibility of the standard basis
  diamond, failure of irreducibility for interior/antipodal/repeated generators, and joint
  non-vacuity of the Bronshteyn–Ivanov theorems on the Euclidean unit disk.

## Main declarations

- `Convex.IsSymmetricIrreducible` (`_def`, `_iff`, `ne_zero`,
  `extremePoints_polyhedralUnitBall_eq`, `natCard_extremePoints_polyhedralUnitBall`).
- `Convex.isPolytope_polyhedralUnitBall`,
  `Convex.isCenteredSymmetricConvexBody_polyhedralUnitBall`,
  `Convex.isPolyhedral_minkowskiNormedSpace_polyhedralUnitBall`,
  `Convex.exists_irreducible_polyhedralUnitBall_eq_of_ne_zero`,
  `Convex.exists_irreducible_polyhedralUnitBall_eq`.
- `Convex.oneSidedPolar_polyhedralUnitBall_eq`,
  `Convex.IsCenteredSymmetricConvexBody.oneSidedPolar`,
  `Convex.isCenteredSymmetricConvexBody_abs_inner_le_one`,
  `Convex.isPolyhedral_minkowskiNormedSpace_abs_inner_le_one`, `Convex.isPolytope_abs_inner_le_one`,
  `Convex.natCard_facets_abs_inner_le_one_eq`, `Convex.exists_irreducible_facet_representation_eq`.
- `Convex.exists_nearestPoint_inner_le_zero`, `Convex.norm_sub_le_of_nearestPoint`,
  `Convex.inner_sub_le_norm_sq_div_four`.
- `Convex.exists_sphere_covering_net`, `Convex.exists_bronshteynIvanov_facet_approx`,
  `Convex.exists_bronshteynIvanov_vertex_approx`.
- Witnesses: `Convex.isSymmetricIrreducible_euclideanSingle_two`,
  `Convex.not_isSymmetricIrreducible_with_interior_two`,
  `Convex.exists_bronshteynIvanov_unitBall_euclideanTwo_witness`.
-/

public section

open Set Metric Filter
open scoped Pointwise InnerProductSpace RealInnerProductSpace

namespace Convex

/-! ### 1. Irreducible Symmetric Generating Sets and Polytope/Facet Reduction -/

section IrreducibleBasic

variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A finite family `v : Fin N → E` is **symmetrically irreducible** if every vector `±v i` is an
extreme point of `convexHull ℝ (Set.range v ∪ Set.range (-v))`, `v` is injective, and no
`v i` equals `-v j`. -/
@[expose] def IsSymmetricIrreducible (v : Fin N → E) : Prop :=
  extremePoints ℝ (convexHull ℝ (Set.range v ∪ Set.range (-v))) = Set.range v ∪ Set.range (-v) ∧
    Function.Injective v ∧ ∀ i j : Fin N, v i ≠ -v j

/-- Definitional unfolding of `Convex.IsSymmetricIrreducible`. -/
theorem isSymmetricIrreducible_def (v : Fin N → E) :
    IsSymmetricIrreducible v =
      (extremePoints ℝ (convexHull ℝ (Set.range v ∪ Set.range (-v))) =
          Set.range v ∪ Set.range (-v) ∧
        Function.Injective v ∧ ∀ i j : Fin N, v i ≠ -v j) :=
  rfl

/-- Characterization of `Convex.IsSymmetricIrreducible`. -/
@[simp, grind =]
theorem isSymmetricIrreducible_iff {v : Fin N → E} :
    IsSymmetricIrreducible v ↔
      extremePoints ℝ (convexHull ℝ (Set.range v ∪ Set.range (-v))) =
          Set.range v ∪ Set.range (-v) ∧
        Function.Injective v ∧ ∀ i j : Fin N, v i ≠ -v j :=
  Iff.rfl

/-- Every vector in a symmetrically irreducible family is nonzero. -/
theorem IsSymmetricIrreducible.ne_zero {v : Fin N → E} (hv : IsSymmetricIrreducible v)
    (i : Fin N) : v i ≠ 0 := fun h0 ↦ (hv.2.2 i i) (by simp [h0])

/-- Every polyhedral unit ball `Geometry.polyhedralUnitBall v` is a convex polytope. -/
theorem isPolytope_polyhedralUnitBall (v : Fin N → E) :
    IsPolytope (Geometry.polyhedralUnitBall v) := by
  classical
  refine ⟨insert (0 : E) (Finset.univ.image v ∪ Finset.univ.image (-v)), ?_⟩
  rw [Geometry.polyhedralUnitBall_eq_convexHull_insert_zero]
  simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- When `1 ≤ N` and `v` is symmetrically irreducible, the extreme points of
`Geometry.polyhedralUnitBall v` are precisely `Set.range v ∪ Set.range (-v)`. -/
theorem IsSymmetricIrreducible.extremePoints_polyhedralUnitBall_eq (hN : 1 ≤ N)
    {v : Fin N → E} (hv : IsSymmetricIrreducible v) :
    (Geometry.polyhedralUnitBall v).extremePoints ℝ = Set.range v ∪ Set.range (-v) := by
  rw [Geometry.polyhedralUnitBall_eq_convexHull_pm hN v]; exact hv.1

/-- When `1 ≤ N` and `v` is symmetrically irreducible, `Geometry.polyhedralUnitBall v` has
exactly `2 * N` extreme points. -/
theorem IsSymmetricIrreducible.natCard_extremePoints_polyhedralUnitBall (hN : 1 ≤ N)
    {v : Fin N → E} (hv : IsSymmetricIrreducible v) :
    Nat.card ((Geometry.polyhedralUnitBall v).extremePoints ℝ) = 2 * N := by
  classical
  rw [hv.extremePoints_polyhedralUnitBall_eq hN]
  have h1 : Nat.card (Set.range v) = N := by
    rw [Nat.card_coe_set_eq, Set.ncard_range_of_injective hv.2.1, Nat.card_fin]
  have hinj_neg : Function.Injective (-v) := fun i j hij ↦
    hv.2.1 (neg_inj.mp (by simpa using hij))
  have h2 : Nat.card (Set.range (-v)) = N := by
    rw [Nat.card_coe_set_eq, Set.ncard_range_of_injective hinj_neg, Nat.card_fin]
  have hdisj : Disjoint (Set.range v) (Set.range (-v)) := by
    rw [Set.disjoint_iff]; rintro x ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
    exact hv.2.2 i j (by simpa using hj.symm)
  rw [Nat.card_coe_set_eq,
    Set.ncard_union_eq hdisj (Set.finite_range v) (Set.finite_range (-v)),
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, h1, h2]
  omega

end IrreducibleBasic

section Reduction

private lemma neg_mem_extremePoints_polyhedralUnitBall_iff {N : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (v : Fin N → E) {x : E} :
    -x ∈ (Geometry.polyhedralUnitBall v).extremePoints ℝ ↔
      x ∈ (Geometry.polyhedralUnitBall v).extremePoints ℝ := by
  let e : E ≃ₗ[ℝ] E := LinearEquiv.neg ℝ
  have himg : e '' Geometry.polyhedralUnitBall v = Geometry.polyhedralUnitBall v := by
    ext y; simp only [mem_image, e, LinearEquiv.neg_apply]
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact Geometry.symmetric_polyhedralUnitBall v hz,
      fun hy ↦ ⟨-y, Geometry.symmetric_polyhedralUnitBall v hy, neg_neg y⟩⟩
  have hext : e '' (Geometry.polyhedralUnitBall v).extremePoints ℝ =
      (Geometry.polyhedralUnitBall v).extremePoints ℝ := by
    simpa [himg] using image_extremePoints e (Geometry.polyhedralUnitBall v)
  constructor <;> intro hx
  · rcases hext.symm ▸ hx with ⟨y, hy, hyx⟩
    rwa [← neg_inj.mp (show -y = -x from hyx)]
  · exact hext ▸ ⟨x, hx, rfl⟩

private lemma exists_antipodal_gen_finset {E : Type*} [AddCommGroup E] [Module ℝ E] :
    ∀ (n : ℕ) (S : Finset E), S.card = n → (∀ x ∈ S, -x ∈ S) → (∀ x ∈ S, x ≠ 0) →
      ∃ (N₀ : ℕ) (w : Fin N₀ → E), S.card = 2 * N₀ ∧
        (S : Set E) = Set.range w ∪ Set.range (-w) ∧
        Function.Injective w ∧ ∀ i j : Fin N₀, w i ≠ -w j := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hsym hnz
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, Fin.elim0, by simp, by simp, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · have hnx_ne : -x ≠ x := fun heq ↦ by
        have h2 : (2 : ℝ) • x = 0 := by
          rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq.symm
        exact hnz x hx ((smul_eq_zero.mp h2).resolve_left (by norm_num))
      let S' : Finset E := (S.erase x).erase (-x)
      have hnx_mem : -x ∈ S.erase x := Finset.mem_erase.mpr ⟨hnx_ne, hsym x hx⟩
      have hcard' : S'.card + 2 = S.card := by
        have h1 := Finset.card_erase_add_one hnx_mem
        have h2 := Finset.card_erase_add_one hx
        dsimp [S']; omega
      have hsub : S' ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hsym' : ∀ y ∈ S', -y ∈ S' := fun y hy ↦
        Finset.mem_erase.mpr ⟨fun heq ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1 (neg_inj.mp heq),
          Finset.mem_erase.mpr ⟨fun heq' ↦
            (Finset.mem_erase.mp hy).1 (by have h := congrArg (-·) heq'; simpa using h),
            hsym y (hsub hy)⟩⟩
      obtain ⟨N', w', hcardw', hrangew', hinjw', hantiw'⟩ :=
        ih S'.card (by omega) S' rfl hsym' (fun y hy ↦ hnz y (hsub hy))
      let w : Fin (N' + 1) → E := Fin.cons x w'
      have hx_not : x ∉ S' := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have hnx_not : -x ∉ S' := fun h ↦ (Finset.mem_erase.mp h).1 rfl
      have hw'_mem : ∀ j : Fin N', w' j ∈ S' := fun j ↦ by
        rw [← Finset.mem_coe, hrangew']; exact Or.inl ⟨j, rfl⟩
      have hnw'_mem : ∀ j : Fin N', -w' j ∈ S' := fun j ↦ by
        rw [← Finset.mem_coe, hrangew']; exact Or.inr ⟨j, rfl⟩
      refine ⟨N' + 1, w, by omega, ?_, ?_, ?_⟩
      · ext y
        simp only [Finset.mem_coe, mem_union, mem_range, Pi.neg_apply]
        constructor
        · intro hy
          by_cases hyx : y = x
          · exact Or.inl ⟨0, by simp [w, hyx]⟩
          · by_cases hynx : y = -x
            · exact Or.inr ⟨0, by simp [w, hynx]⟩
            · have hyS' : y ∈ (S' : Set E) :=
                Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hynx, Finset.mem_erase.mpr ⟨hyx, hy⟩⟩)
              rw [hrangew'] at hyS'
              rcases hyS' with ⟨j, rfl⟩ | ⟨j, hj⟩
              · exact Or.inl ⟨j.succ, by simp [w]⟩
              · exact Or.inr ⟨j.succ, by simpa [w] using hj⟩
        · rintro (⟨i, rfl⟩ | ⟨i, hi⟩)
          · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · simpa [w] using hx
            · exact hsub (hw'_mem j)
          · rw [← hi]
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · simpa [w] using hsym x hx
            · exact hsub (hnw'_mem j)
      · intro i j hij
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · rfl
        · have heq : x = w' j' := by simpa [w] using hij
          exact absurd (heq ▸ hw'_mem j') hx_not
        · have heq : w' i' = x := by simpa [w] using hij
          exact absurd (heq ▸ hw'_mem i') hx_not
        · exact congrArg Fin.succ (hinjw' (by simpa [w] using hij))
      · intro i j hij
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact hnx_ne.symm (by simpa [w] using hij)
        · have heq : x = -w' j' := by simpa [w] using hij
          exact absurd (heq ▸ hnw'_mem j') hx_not
        · have heq : w' i' = -x := by simpa [w] using hij
          exact absurd (heq ▸ hw'_mem i') hnx_not
        · exact hantiw' i' j' (by simpa [w] using hij)

/-- Any polyhedral unit ball with at least one nonzero generator is equal to the polyhedral unit
ball of a symmetrically irreducible generating family `w : Fin N₀ → E` with `1 ≤ N₀ ≤ N` having
the exact same span and `2 * N₀` extreme points. -/
theorem exists_irreducible_polyhedralUnitBall_eq_of_ne_zero {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {v : Fin N → E} (hv : ∃ i, v i ≠ 0) :
    ∃ (N₀ : ℕ) (w : Fin N₀ → E), 1 ≤ N₀ ∧ N₀ ≤ N ∧ IsSymmetricIrreducible w ∧
      Geometry.polyhedralUnitBall w = Geometry.polyhedralUnitBall v ∧
      Submodule.span ℝ (Set.range w) = Submodule.span ℝ (Set.range v) ∧
      Nat.card ((Geometry.polyhedralUnitBall w).extremePoints ℝ) = 2 * N₀ := by
  classical
  obtain ⟨i₀, hi₀⟩ := hv
  have hN : 1 ≤ N := Fin.pos_iff_nonempty.mpr ⟨i₀⟩
  let P : Set E := Geometry.polyhedralUnitBall v
  have hP_poly : IsPolytope P := isPolytope_polyhedralUnitBall v
  have hP_fin : (P.extremePoints ℝ).Finite := hP_poly.extremePoints_finite
  have hP_hull : P = convexHull ℝ (P.extremePoints ℝ) := hP_poly.convexHull_extremePoints
  have hP_pm : P = convexHull ℝ (Set.range v ∪ Set.range (-v)) :=
    Geometry.polyhedralUnitBall_eq_convexHull_pm hN v
  have h0_not : (0 : E) ∉ P.extremePoints ℝ := fun h0 ↦ by
    have hseg : (0 : E) ∈ openSegment ℝ (v i₀) (-v i₀) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩
    exact hi₀ ((mem_extremePoints_iff_left.mp h0).2 (v i₀)
      (Geometry.apply_mem_polyhedralUnitBall v i₀) (-v i₀)
      (Geometry.neg_apply_mem_polyhedralUnitBall v i₀) hseg)
  let S : Finset E := hP_fin.toFinset
  have hS_coe : (S : Set E) = P.extremePoints ℝ := hP_fin.coe_toFinset
  obtain ⟨N₀, w, hScard, hSrange, hinj, hanti⟩ := exists_antipodal_gen_finset S.card S rfl
    (fun x hx ↦ hP_fin.mem_toFinset.mpr
      ((neg_mem_extremePoints_polyhedralUnitBall_iff v).mpr (hP_fin.mem_toFinset.mp hx)))
    (fun x hx heq ↦ h0_not (heq ▸ hP_fin.mem_toFinset.mp hx))
  have hS_ne : S.Nonempty := by
    by_contra hSemp
    rw [Finset.not_nonempty_iff_eq_empty] at hSemp
    have hPemp : P = ∅ := by rw [hP_hull, ← hS_coe, hSemp, Finset.coe_empty, convexHull_empty]
    have h0P : (0 : E) ∈ P := Geometry.zero_mem_polyhedralUnitBall v
    rwa [hPemp] at h0P
  have hN₀ : 1 ≤ N₀ := by have := hS_ne.card_pos; omega
  have hsub_gen : (S : Set E) ⊆ Set.range v ∪ Set.range (-v) := by
    rw [hS_coe, hP_pm]; exact extremePoints_convexHull_subset
  have hcard_le : S.card ≤ 2 * N := by
    let T : Finset E := Finset.univ.image v ∪ Finset.univ.image (-v)
    have hST : S ⊆ T := fun x hx ↦ by simpa [T] using hsub_gen (Finset.mem_coe.mpr hx)
    calc S.card ≤ T.card := Finset.card_le_card hST
      _ ≤ (Finset.univ.image v).card + (Finset.univ.image (-v)).card := Finset.card_union_le _ _
      _ ≤ Finset.univ.card + Finset.univ.card :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * N := by simp; omega
  have hw_hull : convexHull ℝ (Set.range w ∪ Set.range (-w)) = P := by
    rw [← hSrange, hS_coe, ← hP_hull]
  have hw_ball : Geometry.polyhedralUnitBall w = P := by
    rw [Geometry.polyhedralUnitBall_eq_convexHull_pm hN₀ w, hw_hull]
  have hw_irred : IsSymmetricIrreducible w := by
    rw [isSymmetricIrreducible_iff, hw_hull, ← hS_coe, hSrange]; exact ⟨rfl, hinj, hanti⟩
  have hspan_eq : Submodule.span ℝ (Set.range w) = Submodule.span ℝ (Set.range v) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
      have hmem := Geometry.apply_mem_polyhedralUnitBall w j
      rw [hw_ball] at hmem
      exact Geometry.polyhedralUnitBall_subset_span v hmem
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      have hmem : v i ∈ P := Geometry.apply_mem_polyhedralUnitBall v i
      rw [← hw_ball] at hmem
      exact Geometry.polyhedralUnitBall_subset_span w hmem
  exact ⟨N₀, w, hN₀, by omega, hw_irred, hw_ball, hspan_eq,
    hw_irred.natCard_extremePoints_polyhedralUnitBall hN₀⟩

/-- In any nontrivial real normed space, any spanning finite family `v : Fin N → E` reduces to a
symmetrically irreducible spanning family `w : Fin N₀ → E` (`1 ≤ N₀ ≤ N`) generating the same
polyhedral unit ball with `2 * N₀` extreme points. -/
theorem exists_irreducible_polyhedralUnitBall_eq {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {v : Fin N → E}
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ (N₀ : ℕ) (w : Fin N₀ → E), 1 ≤ N₀ ∧ N₀ ≤ N ∧ IsSymmetricIrreducible w ∧
      Geometry.polyhedralUnitBall w = Geometry.polyhedralUnitBall v ∧
      Submodule.span ℝ (Set.range w) = ⊤ ∧
      Nat.card ((Geometry.polyhedralUnitBall w).extremePoints ℝ) = 2 * N₀ := by
  have hv : ∃ i, v i ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hbot : Submodule.span ℝ (Set.range v) = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro _ ⟨i, rfl⟩; exact hnone i
    exact bot_ne_top (hbot.symm.trans hspan)
  obtain ⟨N₀, w, hN₀, hN₀_le, hw_irred, hw_ball, hspan_eq, hcard⟩ :=
    exists_irreducible_polyhedralUnitBall_eq_of_ne_zero hv
  exact ⟨N₀, w, hN₀, hN₀_le, hw_irred, hw_ball, hspan_eq.trans hspan, hcard⟩

end Reduction

section PolyhedralDuality

private lemma minkowski_image_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hK : IsCenteredSymmetricConvexBody K) :
    (MinkowskiNormedSpace.continuousLinearEquiv K hK) ''
      Metric.closedBall (0 : MinkowskiNormedSpace K hK) 1 = K := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨MinkowskiNormedSpace.toMinkowski K hK y,
    MinkowskiNormedSpace.mem_closedBall_zero_one_iff.mpr hy, rfl⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact MinkowskiNormedSpace.mem_closedBall_zero_one_iff.mp hx

/-- When `Submodule.span ℝ (Set.range v) = ⊤` in a finite-dimensional real normed space,
`Geometry.polyhedralUnitBall v` is a centered symmetric convex body. -/
theorem isCenteredSymmetricConvexBody_polyhedralUnitBall {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {v : Fin N → E}
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) :
    IsCenteredSymmetricConvexBody (Geometry.polyhedralUnitBall v) := by
  classical
  let d := Module.finrank ℝ E
  let b := Module.finBasis ℝ E
  have hrep : ∀ k : Fin d, ∃ β : Fin N → ℝ, ∑ i, β i • v i = b k := fun k ↦
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan ▸ Submodule.mem_top)
  choose β hβ using hrep
  let w : Fin d → ℝ := fun k ↦ ∑ i : Fin N, |β k i|
  let φ : E → ℝ := fun x ↦ ∑ k : Fin d, |b.equivFun x k| * w k
  have hφ_cont : Continuous φ := by
    refine continuous_finsetSum Finset.univ fun k _ ↦ Continuous.mul ?_ continuous_const
    have hlin : Continuous (b.equivFun.toLinearMap : E → (Fin d → ℝ)) :=
      LinearMap.continuous_of_finiteDimensional _
    exact ((continuous_apply k).comp hlin).abs
  have hU_open : IsOpen (φ ⁻¹' Set.Iio 1) := isOpen_Iio.preimage hφ_cont
  have h0U : (0 : E) ∈ φ ⁻¹' Set.Iio 1 := by simp [φ]
  have hU_sub : φ ⁻¹' Set.Iio 1 ⊆ Geometry.polyhedralUnitBall v := by
    intro x hx; rw [Geometry.mem_polyhedralUnitBall_iff]
    refine ⟨fun i ↦ ∑ k : Fin d, b.equivFun x k * β k i, ?_, ?_⟩
    · calc
        ∑ i : Fin N, (∑ k : Fin d, b.equivFun x k * β k i) • v i
            = ∑ i : Fin N, ∑ k : Fin d, b.equivFun x k • (β k i • v i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_smul]
              exact Finset.sum_congr rfl fun k _ ↦ mul_smul _ _ _
        _ = ∑ k : Fin d, b.equivFun x k • ∑ i : Fin N, β k i • v i := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ ↦ Finset.smul_sum.symm
        _ = ∑ k : Fin d, b.equivFun x k • b k := Finset.sum_congr rfl fun k _ ↦ by rw [hβ k]
        _ = x := b.sum_equivFun x
    · calc
        ∑ i : Fin N, |∑ k : Fin d, b.equivFun x k * β k i|
            ≤ ∑ i : Fin N, ∑ k : Fin d, |b.equivFun x k * β k i| :=
              Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin d, ∑ i : Fin N, |b.equivFun x k| * |β k i| := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
        _ = φ x := Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ 1 := (Set.mem_preimage.mp hx : φ x < 1).le
  have hcomp := Geometry.isCompact_polyhedralUnitBall v
  exact ⟨Geometry.convex_polyhedralUnitBall v, hcomp.isClosed, hcomp.isBounded,
    interior_maximal hU_sub hU_open h0U, fun _ hx ↦ Geometry.symmetric_polyhedralUnitBall v hx⟩

/-- The Minkowski normed space associated with a spanning polyhedral unit ball is polyhedral. -/
theorem isPolyhedral_minkowskiNormedSpace_polyhedralUnitBall {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {v : Fin N → E}
    (hspan : Submodule.span ℝ (Set.range v) = ⊤) :
    NormedSpace.IsPolyhedral
      (MinkowskiNormedSpace (Geometry.polyhedralUnitBall v)
        (isCenteredSymmetricConvexBody_polyhedralUnitBall hspan)) := by
  let hP := isCenteredSymmetricConvexBody_polyhedralUnitBall hspan
  let X := MinkowskiNormedSpace (Geometry.polyhedralUnitBall v) hP
  let eX := MinkowskiNormedSpace.continuousLinearEquiv (Geometry.polyhedralUnitBall v) hP
  rw [NormedSpace.isPolyhedral_iff]
  have himg := minkowski_image_closedBall (Geometry.polyhedralUnitBall v) hP
  have hext : eX.toLinearEquiv '' (Metric.closedBall (0 : X) 1).extremePoints ℝ =
      (Geometry.polyhedralUnitBall v).extremePoints ℝ := by
    have h1 := image_extremePoints eX.toLinearEquiv (Metric.closedBall (0 : X) 1)
    have himg' : eX.toLinearEquiv '' Metric.closedBall (0 : X) 1 =
        Geometry.polyhedralUnitBall v := himg
    rwa [himg'] at h1
  rw [← Set.finite_image_iff eX.toLinearEquiv.injective.injOn, hext]
  exact (isPolytope_polyhedralUnitBall v).extremePoints_finite

/-- The one-sided polar of `Geometry.polyhedralUnitBall f` in a real inner product space is the
symmetric slab intersection `{x : E | ∀ i : Fin M, |⟪f i, x⟫_ℝ| ≤ 1}`. -/
theorem oneSidedPolar_polyhedralUnitBall_eq {M : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : Fin M → E) :
    InnerProductSpace.oneSidedPolar (Geometry.polyhedralUnitBall f) =
      {x : E | ∀ i : Fin M, |⟪f i, x⟫_ℝ| ≤ 1} := by
  rw [Geometry.polyhedralUnitBall_eq_convexHull_insert_zero,
    InnerProductSpace.oneSidedPolar_convexHull, InnerProductSpace.oneSidedPolar_insert_zero,
    InnerProductSpace.oneSidedPolar_union]
  ext x
  simp only [Set.mem_inter_iff, InnerProductSpace.mem_oneSidedPolar, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, Pi.neg_apply, inner_neg_left,
    Set.mem_ofPred_eq, abs_le]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨by linarith [h2 i], h1 i⟩,
    fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ by linarith [(h i).1]⟩⟩

/-- In a finite-dimensional real inner product space, the one-sided polar of any centered
symmetric convex body is again a centered symmetric convex body. -/
theorem IsCenteredSymmetricConvexBody.oneSidedPolar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsCenteredSymmetricConvexBody K) :
    IsCenteredSymmetricConvexBody (InnerProductSpace.oneSidedPolar K) := by
  let KB : ConvexBody E := ⟨K, hK.convex,
    Metric.isCompact_of_isClosed_isBounded hK.isClosed hK.isBounded, hK.nonempty⟩
  let Kcirc : ConvexBody E := KB.polarBody hK.zero_mem_interior
  have hEq : (Kcirc : Set E) = InnerProductSpace.oneSidedPolar K :=
    (KB.coe_polarBody hK.zero_mem_interior).trans
      (congrArg InnerProductSpace.oneSidedPolar rfl)
  rw [← hEq]
  refine ⟨Kcirc.convex, Kcirc.isClosed, Kcirc.isBounded,
    KB.zero_mem_interior_polarBody hK.zero_mem_interior, fun y hy ↦ ?_⟩
  dsimp only [Kcirc] at hy ⊢
  rw [SetLike.mem_coe, ConvexBody.mem_polarBody] at hy ⊢
  intro x hx
  have hnx : ⟪-x, y⟫_ℝ ≤ 1 := hy (-x) (hK.neg_mem hx)
  simpa [inner_neg_left, inner_neg_right] using hnx

/-- When `Submodule.span ℝ (Set.range f) = ⊤` in a finite-dimensional real inner product space, the
symmetric slab intersection `{x : E | ∀ i : Fin M, |⟪f i, x⟫_ℝ| ≤ 1}` is a centered symmetric
convex body. -/
theorem isCenteredSymmetricConvexBody_abs_inner_le_one {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : Fin M → E}
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) :
    IsCenteredSymmetricConvexBody {x : E | ∀ i : Fin M, |⟪f i, x⟫_ℝ| ≤ 1} := by
  rw [← oneSidedPolar_polyhedralUnitBall_eq f]
  exact (isCenteredSymmetricConvexBody_polyhedralUnitBall hspan).oneSidedPolar

private noncomputable def dualEquivOfPolar {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : Fin M → E}
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) :
    let Q : Set E := {x : E | ∀ i : Fin M, |⟪f i, x⟫_ℝ| ≤ 1}
    let hQ := isCenteredSymmetricConvexBody_abs_inner_le_one hspan
    E ≃L[ℝ] StrongDual ℝ (MinkowskiNormedSpace Q hQ) :=
  let Q : Set E := {x : E | ∀ i : Fin M, |⟪f i, x⟫_ℝ| ≤ 1}
  let hQ := isCenteredSymmetricConvexBody_abs_inner_le_one hspan
  let X := MinkowskiNormedSpace Q hQ
  let eX := MinkowskiNormedSpace.continuousLinearEquiv Q hQ
  let Φ : E →L[ℝ] StrongDual ℝ X :=
    ((ContinuousLinearMap.compL ℝ X E ℝ).flip eX.toContinuousLinearMap).comp
      (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hbij : Function.Bijective Φ := by
    refine ⟨fun y₁ y₂ h ↦ (InnerProductSpace.toDual ℝ E).injective ?_, fun ψ ↦ ?_⟩
    · ext z
      simpa [Φ, eX] using DFunLike.congr_fun h (MinkowskiNormedSpace.toMinkowski Q hQ z)
    · refine ⟨(InnerProductSpace.toDual ℝ E).symm (ψ.comp eX.symm.toContinuousLinearMap), ?_⟩
      ext x; simp [Φ, eX]
  let ΦL : E ≃ₗ[ℝ] StrongDual ℝ X := LinearEquiv.ofBijective Φ.toLinearMap hbij
  { ΦL with
    continuous_toFun := Φ.continuous
    continuous_invFun := LinearMap.continuous_of_finiteDimensional ΦL.symm.toLinearMap }

private lemma dualEquivOfPolar_apply {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : Fin M → E}
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) (y : E)
    (x : MinkowskiNormedSpace {x : E | ∀ i : Fin M, |⟪f i, x⟫_ℝ| ≤ 1}
      (isCenteredSymmetricConvexBody_abs_inner_le_one hspan)) :
    dualEquivOfPolar hspan y x = ⟪y, x.ofMinkowski⟫_ℝ := rfl

private lemma dualEquivOfPolar_image_polyhedralUnitBall {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : Fin M → E}
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) :
    let Q : Set E := {x : E | ∀ i : Fin M, |⟪f i, x⟫_ℝ| ≤ 1}
    let hQ := isCenteredSymmetricConvexBody_abs_inner_le_one hspan
    (dualEquivOfPolar hspan) '' Geometry.polyhedralUnitBall f =
      Metric.closedBall (0 : StrongDual ℝ (MinkowskiNormedSpace Q hQ)) 1 := by
  let P : Set E := Geometry.polyhedralUnitBall f
  let Q : Set E := {x : E | ∀ i : Fin M, |⟪f i, x⟫_ℝ| ≤ 1}
  let hP := isCenteredSymmetricConvexBody_polyhedralUnitBall hspan
  let hQ := isCenteredSymmetricConvexBody_abs_inner_le_one hspan
  let X := MinkowskiNormedSpace Q hQ
  let PB : ConvexBody E := ⟨P, hP.convex, Geometry.isCompact_polyhedralUnitBall f, hP.nonempty⟩
  have hQ_eq : Q = (PB.polarBody hP.zero_mem_interior : Set E) :=
    (oneSidedPolar_polyhedralUnitBall_eq f).symm.trans
      ((congrArg InnerProductSpace.oneSidedPolar (rfl : P = (PB : Set E))).trans
        (PB.coe_polarBody hP.zero_mem_interior).symm)
  have hpolarQ : InnerProductSpace.oneSidedPolar Q = P := by
    rw [hQ_eq]; exact PB.oneSidedPolar_polarBody hP.zero_mem_interior
  have hmem_iff : ∀ y : E,
      dualEquivOfPolar hspan y ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 ↔ y ∈ P := fun y ↦ by
    rw [mem_closedBall_zero_iff]
    constructor
    · intro hy; rw [← hpolarQ, InnerProductSpace.mem_oneSidedPolar]; intro x hxQ
      let xX : X := MinkowskiNormedSpace.toMinkowski Q hQ x
      have hxX_norm : ‖xX‖ ≤ 1 := by
        simpa [X, xX] using (MinkowskiNormedSpace.mem_closedBall_zero_one_iff (K := Q)
          (hK := hQ)).mpr hxQ
      have h1 : ‖dualEquivOfPolar hspan y xX‖ ≤ ‖dualEquivOfPolar hspan y‖ * ‖xX‖ :=
        (dualEquivOfPolar hspan y).le_opNorm xX
      have h2 : |⟪y, x⟫_ℝ| ≤ 1 := calc
        |⟪y, x⟫_ℝ| = ‖dualEquivOfPolar hspan y xX‖ := by
          simp [dualEquivOfPolar_apply, xX, Real.norm_eq_abs]
        _ ≤ 1 * 1 := h1.trans (mul_le_mul hy hxX_norm (norm_nonneg _) zero_le_one)
        _ = 1 := one_mul 1
      rw [real_inner_comm]; exact (abs_le.mp h2).2
    · intro hyP
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul, dualEquivOfPolar_apply, Real.norm_eq_abs]
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let u : X := ‖x‖⁻¹ • x
        have hu_norm : ‖u‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
            inv_mul_cancel₀ hx_pos.ne']
        have huQ : u.ofMinkowski ∈ Q :=
          MinkowskiNormedSpace.mem_closedBall_zero_one_iff.mp (mem_closedBall_zero_iff.mpr hu_norm)
        have hpos_le : ⟪y, u.ofMinkowski⟫_ℝ ≤ 1 := by
          rw [real_inner_comm]
          exact InnerProductSpace.mem_oneSidedPolar.mp (hpolarQ.symm ▸ hyP) u.ofMinkowski huQ
        have hneg_le : -⟪y, u.ofMinkowski⟫_ℝ ≤ 1 := by
          have h1 := InnerProductSpace.mem_oneSidedPolar.mp (hpolarQ.symm ▸ hyP)
            (-u.ofMinkowski) (hQ.neg_mem huQ)
          simpa [inner_neg_left, real_inner_comm] using h1
        have habs : |⟪y, u.ofMinkowski⟫_ℝ| ≤ 1 := abs_le.mpr ⟨by linarith, hpos_le⟩
        have hscaled : ‖x‖⁻¹ * |⟪y, x.ofMinkowski⟫_ℝ| ≤ 1 := by
          have hu_eq : u.ofMinkowski = ‖x‖⁻¹ • x.ofMinkowski :=
            (MinkowskiNormedSpace.continuousLinearEquiv Q hQ).map_smul ‖x‖⁻¹ x
          rwa [hu_eq, inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hx_pos)] at habs
        simpa using (inv_mul_le_iff₀ hx_pos).mp hscaled
  ext ψ
  refine ⟨?_, fun hψ ↦ ⟨(dualEquivOfPolar hspan).symm ψ,
    (hmem_iff _).mp (by simpa using hψ), (dualEquivOfPolar hspan).apply_symm_apply ψ⟩⟩
  rintro ⟨y, hy, rfl⟩; exact (hmem_iff y).mpr hy

/-- The Minkowski normed space whose closed unit ball is the symmetric slab intersection
`{x : E | ∀ i : Fin M, |⟪f i, x⟫_ℝ| ≤ 1}` (`Submodule.span ℝ (Set.range f) = ⊤`) is
polyhedral. -/
theorem isPolyhedral_minkowskiNormedSpace_abs_inner_le_one {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : Fin M → E}
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) :
    NormedSpace.IsPolyhedral
      (MinkowskiNormedSpace {x : E | ∀ i : Fin M, |⟪f i, x⟫_ℝ| ≤ 1}
        (isCenteredSymmetricConvexBody_abs_inner_le_one hspan)) := by
  let Q : Set E := {x : E | ∀ i : Fin M, |⟪f i, x⟫_ℝ| ≤ 1}
  let hQ := isCenteredSymmetricConvexBody_abs_inner_le_one hspan
  let X := MinkowskiNormedSpace Q hQ
  have hdual : NormedSpace.IsPolyhedral (StrongDual ℝ X) := by
    rw [NormedSpace.isPolyhedral_iff]
    let Φ := dualEquivOfPolar hspan
    have himg : Φ '' Geometry.polyhedralUnitBall f = Metric.closedBall (0 : StrongDual ℝ X) 1 :=
      dualEquivOfPolar_image_polyhedralUnitBall hspan
    have hext : Φ '' (Geometry.polyhedralUnitBall f).extremePoints ℝ =
        (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ := by
      simpa [himg] using image_extremePoints Φ.toLinearEquiv (Geometry.polyhedralUnitBall f)
    rw [← hext]; exact (isPolytope_polyhedralUnitBall f).extremePoints_finite.image Φ
  exact ((NormedSpace.isPolyhedral_tfae (X := X)).out 4 1).mp hdual

/-- When `Submodule.span ℝ (Set.range f) = ⊤` in a finite-dimensional real inner product space, the
symmetric slab intersection `{x : E | ∀ i : Fin M, |⟪f i, x⟫_ℝ| ≤ 1}` is a convex polytope. -/
theorem isPolytope_abs_inner_le_one {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : Fin M → E}
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) :
    IsPolytope {x : E | ∀ i : Fin M, |⟪f i, x⟫_ℝ| ≤ 1} := by
  let Q : Set E := {x : E | ∀ i : Fin M, |⟪f i, x⟫_ℝ| ≤ 1}
  let hQ := isCenteredSymmetricConvexBody_abs_inner_le_one hspan
  let X := MinkowskiNormedSpace Q hQ
  have hX : NormedSpace.IsPolyhedral X := isPolyhedral_minkowskiNormedSpace_abs_inner_le_one hspan
  change IsPolytope Q
  rw [← minkowski_image_closedBall Q hQ]
  exact hX.isPolytope_closedBall.image_linearMap
    (MinkowskiNormedSpace.continuousLinearEquiv Q hQ).toLinearMap

private lemma isFacet_image_continuousLinearEquiv {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] (e : X ≃L[ℝ] E) {A F : Set X} :
    IsFacet A F ↔ IsFacet (e '' A) (e '' F) := by
  have hface : IsFace A F ↔ IsFace (e '' A) (e '' F) := by
    refine ⟨fun h ↦ h.image_continuousAffineEquiv e.toContinuousAffineEquiv, fun h ↦ ?_⟩
    have hsym := h.image_continuousAffineEquiv e.symm.toContinuousAffineEquiv
    have hA : e.symm.toContinuousAffineEquiv '' (e '' A) = A := by ext x; simp
    have hF : e.symm.toContinuousAffineEquiv '' (e '' F) = F := by ext x; simp
    rwa [hA, hF] at hsym
  have hdim_eq : ∀ S : Set X, affineDim (e '' S) = affineDim S := fun S ↦ by
    rw [affineDim_def, affineDim_def]
    have hv : vectorSpan ℝ (e '' S) = (vectorSpan ℝ S).map e.toLinearMap := by
      rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
      congr 1; ext z
      simp only [Set.mem_vsub, vsub_eq_sub, Set.mem_image, exists_exists_and_eq_and]
      exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a - b, ⟨a, ha, b, hb, rfl⟩, h ▸ map_sub e a b⟩,
        fun ⟨_, ⟨a, ha, b, hb, rfl⟩, h⟩ ↦ ⟨a, ha, b, hb, h ▸ (map_sub e a b).symm⟩⟩
    rw [hv]; exact e.toLinearEquiv.finrank_map_eq _
  simp only [isFacet_iff, hface, Set.image_nonempty, hdim_eq]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ⟨fun hne heq ↦ hne (e.injective.image_injective heq),
      fun hne heq ↦ hne (heq ▸ rfl)⟩

/-- When `g : Fin M₀ → E` is symmetrically irreducible and spans a nontrivial finite-dimensional
real inner product space `E`, the polar polytope `Q = {x : E | ∀ j : Fin M₀, |⟪g j, x⟫_ℝ| ≤ 1}`
has exactly `2 * M₀` facets. -/
theorem natCard_facets_abs_inner_le_one_eq {M₀ : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {g : Fin M₀ → E}
    (hg : IsSymmetricIrreducible g) (hspan : Submodule.span ℝ (Set.range g) = ⊤) :
    Nat.card {F : Set E // IsFacet {x : E | ∀ j : Fin M₀, |⟪g j, x⟫_ℝ| ≤ 1} F} = 2 * M₀ := by
  have hM₀ : 1 ≤ M₀ := by
    by_contra h0; have h0' : M₀ = 0 := by omega
    subst h0'
    have hbot : Submodule.span ℝ (Set.range g) = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro _ ⟨i, _⟩; exact Fin.elim0 i
    exact bot_ne_top (hbot.symm.trans hspan)
  let Q : Set E := {x : E | ∀ j : Fin M₀, |⟪g j, x⟫_ℝ| ≤ 1}
  let hQ := isCenteredSymmetricConvexBody_abs_inner_le_one hspan
  let X := MinkowskiNormedSpace Q hQ
  have hX : NormedSpace.IsPolyhedral X := isPolyhedral_minkowskiNormedSpace_abs_inner_le_one hspan
  let eX := MinkowskiNormedSpace.continuousLinearEquiv Q hQ
  have himgQ := minkowski_image_closedBall Q hQ
  let eqFac : {F : Set X // IsFacet (Metric.closedBall (0 : X) 1) F} ≃
      {F : Set E // IsFacet Q F} :=
    { toFun := fun F ↦ ⟨eX '' F.1,
        Eq.mp (congrArg (fun S ↦ IsFacet S (eX '' F.1)) himgQ)
          ((isFacet_image_continuousLinearEquiv eX).mp F.2)⟩
      invFun := fun G ↦ ⟨eX.symm '' G.1, by
        have hsym := (isFacet_image_continuousLinearEquiv eX.symm).mp G.2
        have himgB : eX.symm '' Q = Metric.closedBall (0 : X) 1 := by
          calc eX.symm '' Q = eX.symm '' (eX '' Metric.closedBall (0 : X) 1) :=
                congrArg (eX.symm '' ·) himgQ.symm
            _ = Metric.closedBall (0 : X) 1 := by ext x; simp
        rwa [himgB] at hsym⟩
      left_inv := fun F ↦ Subtype.ext (by ext x; simp)
      right_inv := fun G ↦ Subtype.ext (by ext x; simp) }
  let Φ := dualEquivOfPolar hspan
  have himgP : Φ '' Geometry.polyhedralUnitBall g = Metric.closedBall (0 : StrongDual ℝ X) 1 :=
    dualEquivOfPolar_image_polyhedralUnitBall hspan
  have hextP : Φ '' (Geometry.polyhedralUnitBall g).extremePoints ℝ =
      (Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ := by
    simpa [himgP] using image_extremePoints Φ.toLinearEquiv (Geometry.polyhedralUnitBall g)
  let eqExt : ((Geometry.polyhedralUnitBall g).extremePoints ℝ) ≃
      ((Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) :=
    { toFun := fun y ↦ ⟨Φ y.1, hextP ▸ ⟨y.1, y.2, rfl⟩⟩
      invFun := fun ψ ↦ ⟨Φ.symm ψ.1, by
        have hψ : ψ.1 ∈ Φ '' (Geometry.polyhedralUnitBall g).extremePoints ℝ :=
          Eq.mp (congrArg (ψ.1 ∈ ·) hextP.symm) ψ.2
        rcases hψ with ⟨y, hy, hyψ⟩; rwa [← hyψ, Φ.symm_apply_apply]⟩
      left_inv := fun y ↦ Subtype.ext (Φ.symm_apply_apply y.1)
      right_inv := fun ψ ↦ Subtype.ext (Φ.apply_symm_apply ψ.1) }
  calc
    Nat.card {F : Set E // IsFacet Q F}
        = Nat.card {F : Set X // IsFacet (Metric.closedBall (0 : X) 1) F} :=
          Nat.card_congr eqFac.symm
    _ = Nat.card ((Metric.closedBall (0 : StrongDual ℝ X) 1).extremePoints ℝ) :=
          NormedSpace.natCard_facets_eq_natCard_extremePoints_dual hX
    _ = Nat.card ((Geometry.polyhedralUnitBall g).extremePoints ℝ) :=
          Nat.card_congr eqExt.symm
    _ = 2 * M₀ := hg.natCard_extremePoints_polyhedralUnitBall hM₀

/-- Any spanning family `f : Fin M → E` in a nontrivial finite-dimensional real inner product
space reduces to a symmetrically irreducible spanning family `g : Fin M₀ → E` (`1 ≤ M₀ ≤ M`)
defining the exact same facet polytope `{x : E | ∀ j : Fin M₀, |⟪g j, x⟫_ℝ| ≤ 1}` with `2 * M₀`
facets. -/
theorem exists_irreducible_facet_representation_eq {M : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] {f : Fin M → E}
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) :
    ∃ (M₀ : ℕ) (g : Fin M₀ → E), 1 ≤ M₀ ∧ M₀ ≤ M ∧ IsSymmetricIrreducible g ∧
      Submodule.span ℝ (Set.range g) = ⊤ ∧
      {x : E | ∀ i : Fin M, |⟪f i, x⟫_ℝ| ≤ 1} = {x : E | ∀ j : Fin M₀, |⟪g j, x⟫_ℝ| ≤ 1} ∧
      Nat.card {F : Set E // IsFacet {x : E | ∀ j : Fin M₀, |⟪g j, x⟫_ℝ| ≤ 1} F} = 2 * M₀ := by
  obtain ⟨M₀, g, hM₀, hM₀_le, hg_irred, hg_ball, hg_span, _⟩ :=
    exists_irreducible_polyhedralUnitBall_eq hspan
  have hQ_eq : {x : E | ∀ i : Fin M, |⟪f i, x⟫_ℝ| ≤ 1} =
      {x : E | ∀ j : Fin M₀, |⟪g j, x⟫_ℝ| ≤ 1} := by
    rw [← oneSidedPolar_polyhedralUnitBall_eq f, ← oneSidedPolar_polyhedralUnitBall_eq g, hg_ball]
  exact ⟨M₀, g, hM₀, hM₀_le, hg_irred, hg_span, hQ_eq,
    natCard_facets_abs_inner_le_one_eq hg_irred hg_span⟩

end PolyhedralDuality

/-! ### 2. Nearest-Point Projection and Quadratic Bronshteyn–Ivanov Cap Bound -/

section NearestPointProjection

/-- **Variational nearest-point projection** onto a nonempty closed convex subset `K` of a complete
real inner product space `E`: for every `y : E` there exists `p ∈ K` satisfying
`⟪y - p, z - p⟫_ℝ ≤ 0` for all `z ∈ K`. -/
theorem exists_nearestPoint_inner_le_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : Set E} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (y : E) :
    ∃ p ∈ K, ∀ z ∈ K, ⟪y - p, z - p⟫_ℝ ≤ 0 := by
  obtain ⟨p, hpK, hpmin⟩ := exists_norm_eq_iInf_of_complete_convex hKne hKcl.isComplete hKconv y
  exact ⟨p, hpK, (norm_eq_iInf_iff_real_inner_le_zero hKconv hpK).mp hpmin⟩

/-- **Non-expansiveness of nearest-point projection**: if `p₁, p₂ ∈ K` satisfy the variational
projection inequalities for `y₁, y₂`, then `‖p₁ - p₂‖ ≤ ‖y₁ - y₂‖`. -/
theorem norm_sub_le_of_nearestPoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {y₁ y₂ p₁ p₂ : E} (hp₁ : p₁ ∈ K) (hp₂ : p₂ ∈ K)
    (h₁ : ∀ z ∈ K, ⟪y₁ - p₁, z - p₁⟫_ℝ ≤ 0) (h₂ : ∀ z ∈ K, ⟪y₂ - p₂, z - p₂⟫_ℝ ≤ 0) :
    ‖p₁ - p₂‖ ≤ ‖y₁ - y₂‖ := by
  have hi₁ : ⟪y₁ - p₁, p₂ - p₁⟫_ℝ ≤ 0 := h₁ p₂ hp₂
  have hi₂ : ⟪y₂ - p₂, p₁ - p₂⟫_ℝ ≤ 0 := h₂ p₁ hp₁
  have hsq : ‖p₁ - p₂‖ ^ 2 ≤ ‖y₁ - y₂‖ * ‖p₁ - p₂‖ := by
    have h1 : ⟪y₁ - p₁, p₁ - p₂⟫_ℝ = -⟪y₁ - p₁, p₂ - p₁⟫_ℝ := by
      rw [← neg_sub p₂ p₁, inner_neg_right (y₁ - p₁) (p₂ - p₁)]
    have h2 : ⟪(p₁ - p₂) + (y₁ - p₁) - (y₂ - p₂), p₁ - p₂⟫_ℝ = ⟪y₁ - y₂, p₁ - p₂⟫_ℝ := by
      congr 1; abel
    rw [inner_sub_left, inner_add_left, h1] at h2
    have hle : ‖p₁ - p₂‖ ^ 2 ≤ ⟪y₁ - y₂, p₁ - p₂⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]; linarith
    exact hle.trans (real_inner_le_norm _ _)
  by_cases h0 : p₁ - p₂ = 0
  · simp [h0]
  · have hpos : 0 < ‖p₁ - p₂‖ := norm_pos_iff.mpr h0; nlinarith

/-- **Quadratic Bronshteyn–Ivanov cap inequality**: if `p₀ ∈ K` and `y` satisfies the outward
normal variational inequality `∀ z ∈ K, ⟪y - x, z - x⟫_ℝ ≤ 0` at `x`, then
`⟪y₀ - p₀, p₀ - x⟫_ℝ ≤ ‖y₀ - y‖ ^ 2 / 4`. -/
theorem inner_sub_le_norm_sq_div_four {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {x y y₀ p₀ : E} (hp₀ : p₀ ∈ K) (hy : ∀ z ∈ K, ⟪y - x, z - x⟫_ℝ ≤ 0) :
    ⟪y₀ - p₀, p₀ - x⟫_ℝ ≤ ‖y₀ - y‖ ^ 2 / 4 := by
  have hyx : ⟪y - x, p₀ - x⟫_ℝ ≤ 0 := hy p₀ hp₀
  have hdecomp : y₀ - p₀ = (y - x) + (y₀ - y) - (p₀ - x) := by abel
  have hcs : ⟪y₀ - y, p₀ - x⟫_ℝ ≤ ‖y₀ - y‖ * ‖p₀ - x‖ := real_inner_le_norm _ _
  calc
    ⟪y₀ - p₀, p₀ - x⟫_ℝ
        = ⟪y - x, p₀ - x⟫_ℝ + ⟪y₀ - y, p₀ - x⟫_ℝ - ⟪p₀ - x, p₀ - x⟫_ℝ := by
          rw [hdecomp, inner_sub_left, inner_add_left]
    _ = ⟪y - x, p₀ - x⟫_ℝ + ⟪y₀ - y, p₀ - x⟫_ℝ - ‖p₀ - x‖ ^ 2 := by
          rw [real_inner_self_eq_norm_sq]
    _ ≤ 0 + ‖y₀ - y‖ * ‖p₀ - x‖ - ‖p₀ - x‖ ^ 2 := by linarith
    _ ≤ ‖y₀ - y‖ ^ 2 / 4 := by nlinarith [sq_nonneg (‖p₀ - x‖ - ‖y₀ - y‖ / 2)]

end NearestPointProjection

/-! ### 3. Transported Sphere Nets and Bronshteyn–Ivanov Approximations -/

section BronshteynIvanov

/-- **Global sphere `ρ`-covering net** in any finite-dimensional real inner product space `E` of
dimension `d ≥ 2`, transported from `EuclideanSpace ℝ (Fin d)` without requiring
`[MeasurableSpace E]` or `[BorelSpace E]`. -/
theorem exists_sphere_covering_net {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ C_net ρ_max : ℝ, 0 < C_net ∧ 0 < ρ_max ∧ ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ ρ_max →
      ∃ Y : Finset E, (Y : Set E) ⊆ Metric.sphere (0 : E) 1 ∧
        Metric.sphere (0 : E) 1 ⊆ ⋃ u ∈ Y, Metric.closedBall u ρ ∧
        (Y.card : ℝ) * ρ ^ (Module.finrank ℝ E - 1) ≤ C_net := by
  classical
  let d := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  have hdim_euc : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; exact hdim
  obtain ⟨C_net, ρ_max, hC_net, hρ_max, hnet⟩ :=
    Metric.exists_sphere_covering_net (E := EuclideanSpace ℝ (Fin d)) hdim_euc
  refine ⟨C_net, ρ_max, hC_net, hρ_max, fun {ρ} hρ hρ_le ↦ ?_⟩
  obtain ⟨Y₀, hY₀_sub, hY₀_cov, hY₀_card⟩ := hnet hρ hρ_le
  let Y : Finset E := Y₀.image b.repr.symm
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    rw [mem_sphere_zero_iff_norm, b.repr.symm.norm_map,
      mem_sphere_zero_iff_norm.mp (hY₀_sub (Finset.mem_coe.mpr hu₀))]
  · intro x hx
    have hbx : b.repr x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_sphere_zero_iff_norm, b.repr.norm_map]; exact mem_sphere_zero_iff_norm.mp hx
    obtain ⟨u₀, hu₀, hdist⟩ := Set.mem_iUnion₂.mp (hY₀_cov hbx)
    refine Set.mem_iUnion₂.mpr ⟨b.repr.symm u₀, Finset.mem_image_of_mem _ hu₀, ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hdist ⊢
    rwa [← b.repr.norm_map, map_sub, b.repr.apply_symm_apply]
  · have hcard : (Y.card : ℝ) ≤ Y₀.card := by exact_mod_cast Finset.card_image_le
    rw [finrank_euclideanSpace_fin] at hY₀_card
    exact (mul_le_mul_of_nonneg_right hcard (pow_nonneg hρ.le _)).trans hY₀_card

private lemma exists_unit_outward_normal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsCenteredSymmetricConvexBody K) {x : E} (hx : x ∈ frontier K) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ z ∈ K, ⟪v, z - x⟫_ℝ ≤ 0 := by
  obtain ⟨l, hl_int⟩ :=
    geometric_hahn_banach_open_point hK.convex.interior isOpen_interior hx.2
  have hcl_int : closure (interior K) = K := by
    rw [hK.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0, hK.zero_mem_interior⟩,
      hK.isClosed.closure_eq]
  have hl_K : ∀ z ∈ K, l z ≤ l x := fun z hz ↦ by
    have hcl := closure_minimal (fun w hw ↦ (hl_int w hw).le) (isClosed_Iic.preimage l.continuous)
    rw [hcl_int] at hcl; exact hcl hz
  have hl_pos : 0 < l x := by simpa using hl_int 0 hK.zero_mem_interior
  let v₀ : E := (InnerProductSpace.toDual ℝ E).symm l
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have hl0 : l = 0 := by simpa [v₀] using congrArg (InnerProductSpace.toDual ℝ E) h0
    rw [hl0, zero_apply] at hl_pos; linarith
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  refine ⟨‖v₀‖⁻¹ • v₀, ?_, fun z hz ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_pos.le), inv_mul_cancel₀ hv₀_pos.ne']
  · rw [inner_sub_right, inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial, v₀, InnerProductSpace.toDual_symm_apply]
    rw [← mul_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hv₀_pos.le) (sub_nonpos.mpr (hl_K z hz))

private lemma exists_ray_sphere_point {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x v : E} {R R_out : ℝ} (hx : ‖x‖ ≤ R) (hv : ‖v‖ = 1)
    (hR : R < R_out) :
    ∃ t : ℝ, 0 < t ∧ ‖x + t • v‖ = R_out := by
  let g : ℝ → ℝ := fun t ↦ ‖x + t • v‖
  have hg_cont : ContinuousOn g (Set.Icc 0 (R_out + R)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm.continuousOn
  have hg0 : g 0 ≤ R_out := by simpa [g] using hx.trans hR.le
  have hg1 : R_out ≤ g (R_out + R) := by
    have hnn : 0 ≤ R_out + R := by linarith [norm_nonneg x]
    have hnorm : ‖(R_out + R) • v‖ = R_out + R := by
      rw [norm_smul, Real.norm_of_nonneg hnn, hv, mul_one]
    have htri : ‖(R_out + R) • v‖ ≤ ‖x + (R_out + R) • v‖ + ‖x‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (x + (R_out + R) • v) x
    dsimp [g]; linarith
  obtain ⟨t, ht_mem, hgt⟩ := intermediate_value_Icc (by linarith [norm_nonneg x]) hg_cont ⟨hg0, hg1⟩
  have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 fun h0 ↦ by
    have : ‖x‖ = R_out := by simpa [g, ← h0] using hgt
    linarith
  exact ⟨t, ht_pos, hgt⟩

private lemma rpow_facet_rate_bound {C M : ℝ} {d : ℕ} {ε : ℝ} (hC : 0 < C) (hM_pos : 0 < M)
    (hdim : 2 ≤ d) (hε : 0 < ε) (hMC : M ≤ C * ε ^ (-((d : ℝ) - 1) / 2)) :
    ε ≤ (2 * C) ^ ((2 : ℝ) / ((d : ℝ) - 1)) / (2 * M) ^ ((2 : ℝ) / ((d : ℝ) - 1)) := by
  have hd_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdim
    linarith
  have hinv_pos : 0 < (2 : ℝ) / ((d : ℝ) - 1) := by positivity
  have h1 : 2 * M ≤ (2 * C) * (ε ^ (((d : ℝ) - 1) / 2))⁻¹ := by
    rw [show -((d : ℝ) - 1) / 2 = -(((d : ℝ) - 1) / 2) by ring, Real.rpow_neg hε.le] at hMC
    linarith
  have hpow_pos : 0 < ε ^ (((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hε _
  have h2 : ε ^ (((d : ℝ) - 1) / 2) ≤ (2 * C) / (2 * M) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right h1 hpow_pos.le
    rw [mul_assoc (2 * C) (ε ^ (((d : ℝ) - 1) / 2))⁻¹ _, inv_mul_cancel₀ hpow_pos.ne',
      mul_one] at hmul
    linarith
  have h3 := Real.rpow_le_rpow hpow_pos.le h2 hinv_pos.le
  rw [← Real.rpow_mul hε.le, show (((d : ℝ) - 1) / 2) * ((2 : ℝ) / ((d : ℝ) - 1)) = 1 by
      field_simp [hd_pos.ne'], Real.rpow_one,
    Real.div_rpow (by positivity) (by positivity)] at h3
  exact h3

private lemma inclusions_from_half_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K Q : Set E} (hK : IsCenteredSymmetricConvexBody K) (hKQ : K ⊆ Q)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hQK_half : (1 - ε / 2) • Q ⊆ K) :
    K ⊆ Q ∧ (1 - ε) • Q ⊆ K ∧ ((1 + ε)⁻¹ • K ⊆ Q ∧ Q ⊆ (1 - ε)⁻¹ • K) := by
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε.2
  have h1mε2 : 0 < 1 - ε / 2 := by linarith [hε.2]
  have h1pε : 0 < 1 + ε := by linarith [hε.1]
  have hQ_sub : (1 - ε) • Q ⊆ K := by
    rintro _ ⟨q, hq, rfl⟩
    let t : ℝ := (1 - ε) / (1 - ε / 2)
    have ht0 : 0 ≤ t := div_nonneg h1mε.le h1mε2.le
    have ht1 : t ≤ 1 := (div_le_one h1mε2).mpr (by linarith [hε.1])
    have hmem := hK.convex (hQK_half ⟨q, hq, rfl⟩) hK.zero_mem ht0 (sub_nonneg.mpr ht1)
      (add_sub_cancel t 1)
    rwa [smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ h1mε2.ne'] at hmem
  have hQ_inv : Q ⊆ (1 - ε)⁻¹ • K := fun q hq ↦ by
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero h1mε.ne'), inv_inv]
    exact hQ_sub ⟨q, hq, rfl⟩
  have hK_inv : (1 + ε)⁻¹ • K ⊆ Q := by
    rintro _ ⟨x, hx, rfl⟩
    have hmem := hK.convex hx hK.zero_mem (inv_nonneg.mpr h1pε.le)
      (sub_nonneg.mpr ((inv_le_one₀ h1pε).mpr (by linarith [hε.1]))) (add_sub_cancel _ 1)
    simpa using hKQ hmem
  exact ⟨hKQ, hQ_sub, hK_inv, hQ_inv⟩

/-- **Bronshteyn–Ivanov outer facet approximation**: every centered symmetric convex body
`K ⊆ E` in dimension `d = Module.finrank ℝ E ≥ 2` admits for every `ε ∈ (0, 1)` an irreducible
symmetric polyhedral outer approximation `Q = {x : E | ∀ i : Fin M, |⟪f i, x⟫_ℝ| ≤ 1}` with
`M ≤ C * ε ^ (-(d - 1) / 2)`, `(1 - ε) • Q ⊆ K ⊆ Q`,
`Metric.hausdorffDist K Q ≤ C' / (2 * M) ^ (2 / (d - 1))`, and `2 * M` facets. -/
theorem exists_bronshteynIvanov_facet_approx {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsCenteredSymmetricConvexBody K) (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (M : ℕ) (f : Fin M → E),
        IsSymmetricIrreducible f ∧
        Submodule.span ℝ (Set.range f) = ⊤ ∧
        (M : ℝ) ≤ C * ε ^ (-((Module.finrank ℝ E : ℝ) - 1) / 2) ∧
        (let Q := {x : E | ∀ i, |⟪f i, x⟫_ℝ| ≤ 1}
         K ⊆ Q ∧ (1 - ε) • Q ⊆ K ∧ ((1 + ε)⁻¹ • K ⊆ Q ∧ Q ⊆ (1 - ε)⁻¹ • K) ∧
           Metric.hausdorffDist K Q ≤ C' / (2 * M : ℝ) ^ (2 / ((Module.finrank ℝ E : ℝ) - 1)) ∧
           Nat.card {F : Set E // IsFacet Q F} = 2 * M) := by
  classical
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hK.mem_nhds_zero
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hr_sub : Metric.closedBall (0 : E) r ⊆ K :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  obtain ⟨R₀, hR₀_sub⟩ := hK.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hR_sub : K ⊆ Metric.closedBall (0 : E) R :=
    hR₀_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  let R_out : ℝ := 2 * R
  have hR_lt : R < R_out := by dsimp [R_out]; linarith
  obtain ⟨C_net, ρ_max, hC_net, hρ_max, hnet⟩ := exists_sphere_covering_net (E := E) hdim
  let c₀ : ℝ := min ρ_max (Real.sqrt (r / (2 * R)))
  have hc₀_pos : 0 < c₀ := lt_min hρ_max (Real.sqrt_pos.mpr (div_pos hr_pos (by positivity)))
  have hc₀_sq : c₀ ^ 2 ≤ r / (2 * R) :=
    (sq_le_sq' (by linarith [hc₀_pos, Real.sqrt_nonneg (r / (2 * R))])
      (min_le_right _ _)).trans_eq (Real.sq_sqrt (div_nonneg hr_pos.le (by positivity)))
  let d := Module.finrank ℝ E
  let C : ℝ := C_net / c₀ ^ (d - 1)
  have hC_pos : 0 < C := div_pos hC_net (pow_pos hc₀_pos _)
  let C' : ℝ := R * (2 * C) ^ ((2 : ℝ) / ((d : ℝ) - 1))
  have hC'_pos : 0 < C' := mul_pos hR_pos (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨C, C', hC_pos, hC'_pos, fun ε hε ↦ ?_⟩
  let ρ : ℝ := c₀ * Real.sqrt ε
  have hρ_pos : 0 < ρ := mul_pos hc₀_pos (Real.sqrt_pos.mpr hε.1)
  have hρ_le : ρ ≤ ρ_max := by
    have hsqrt_le : Real.sqrt ε ≤ 1 := by simpa using Real.sqrt_le_sqrt hε.2.le
    exact (mul_le_mul_of_nonneg_left hsqrt_le hc₀_pos.le).trans ((mul_one c₀).le.trans
      (min_le_left _ _))
  have hρ_quad : (R / r) * ρ ^ 2 ≤ ε / 2 := by
    calc (R / r) * ρ ^ 2 = (R / r) * c₀ ^ 2 * ε := by
          dsimp [ρ]; rw [mul_pow, Real.sq_sqrt hε.1.le]; ring
      _ ≤ (R / r) * (r / (2 * R)) * ε := by gcongr; exact hε.1.le
      _ = ε / 2 := by field_simp [hR_pos.ne', hr_pos.ne']
  obtain ⟨Y, hY_sub, hY_cov, hY_card⟩ := hnet hρ_pos hρ_le
  let e := Y.equivFin
  let uFn : Fin Y.card → E := fun i ↦ (e.symm i).1
  have huFn_sph : ∀ i, uFn i ∈ Metric.sphere (0 : E) 1 := fun i ↦
    hY_sub (Finset.mem_coe.mpr (e.symm i).2)
  choose pFn hpFn_K hpFn_var using fun i : Fin Y.card ↦
    exists_nearestPoint_inner_le_zero hK.nonempty hK.isClosed hK.convex (R_out • uFn i)
  have hdenom : ∀ i : Fin Y.card, r * R ≤ ⟪R_out • uFn i - pFn i, pFn i⟫_ℝ := fun i ↦ by
    let w := R_out • uFn i - pFn i
    have hw_norm_ge : R ≤ ‖w‖ := by
      have hy_norm : ‖R_out • uFn i‖ = R_out := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity),
          mem_sphere_zero_iff_norm.mp (huFn_sph i), mul_one]
      have hp_norm : ‖pFn i‖ ≤ R := mem_closedBall_zero_iff.mp (hR_sub (hpFn_K i))
      have htri : ‖R_out • uFn i‖ ≤ ‖w‖ + ‖pFn i‖ := by
        simpa [w, sub_add_cancel] using norm_add_le w (pFn i)
      dsimp [R_out] at hy_norm; linarith
    have hw_pos : 0 < ‖w‖ := hR_pos.trans_le hw_norm_ge
    let z₀ : E := (r / ‖w‖) • w
    have hz₀_K : z₀ ∈ K := hr_sub <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hw_pos.le),
        div_mul_cancel₀ _ hw_pos.ne']
    have hvar := hpFn_var i z₀ hz₀_K
    rw [inner_sub_right] at hvar
    have hzw : ⟪w, z₀⟫_ℝ = r * ‖w‖ := by
      dsimp [z₀]; rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hw_pos.ne']
    have hmul : r * R ≤ r * ‖w‖ := mul_le_mul_of_nonneg_left hw_norm_ge hr_pos.le
    change r * R ≤ ⟪w, pFn i⟫_ℝ; linarith
  let f₀ : Fin Y.card → E := fun i ↦
    (⟪R_out • uFn i - pFn i, pFn i⟫_ℝ)⁻¹ • (R_out • uFn i - pFn i)
  let Q₀ : Set E := {x : E | ∀ i : Fin Y.card, |⟪f₀ i, x⟫_ℝ| ≤ 1}
  have hKQ₀ : K ⊆ Q₀ := fun z hzK i ↦ by
    have hd_pos : 0 < ⟪R_out • uFn i - pFn i, pFn i⟫_ℝ :=
      (mul_pos hr_pos hR_pos).trans_le (hdenom i)
    have h1 : ⟪R_out • uFn i - pFn i, z⟫_ℝ ≤ ⟪R_out • uFn i - pFn i, pFn i⟫_ℝ := by
      have h := hpFn_var i z hzK; rw [inner_sub_right] at h; linarith
    have h2 : ⟪R_out • uFn i - pFn i, -z⟫_ℝ ≤ ⟪R_out • uFn i - pFn i, pFn i⟫_ℝ := by
      have h := hpFn_var i (-z) (hK.neg_mem hzK); rw [inner_sub_right] at h; linarith
    have h1' : ⟪f₀ i, z⟫_ℝ ≤ 1 := by
      dsimp [f₀]; rw [inner_smul_left, starRingEnd_apply, star_trivial,
        inv_mul_le_iff₀ hd_pos, mul_one]; exact h1
    have h2' : -⟪f₀ i, z⟫_ℝ ≤ 1 := by
      dsimp [f₀]; rw [← inner_neg_right, inner_smul_left, starRingEnd_apply, star_trivial,
        inv_mul_le_iff₀ hd_pos, mul_one]; exact h2
    exact abs_le.mpr ⟨by linarith, h1'⟩
  have hfront_hit : ∀ x ∈ frontier K, ∃ i : Fin Y.card, 1 - ε / 2 ≤ ⟪f₀ i, x⟫_ℝ := by
    intro x hx_fr
    have hxK : x ∈ K := (frontier_subset_closure.trans_eq hK.isClosed.closure_eq) hx_fr
    obtain ⟨v, hv_norm, hv_var⟩ := exists_unit_outward_normal hK hx_fr
    obtain ⟨t, ht_pos, hy_norm⟩ :=
      exists_ray_sphere_point (mem_closedBall_zero_iff.mp (hR_sub hxK)) hv_norm hR_lt
    let y : E := x + t • v
    have hy_var : ∀ z ∈ K, ⟪y - x, z - x⟫_ℝ ≤ 0 := fun z hz ↦ by
      rw [show y - x = t • v by dsimp [y]; abel, inner_smul_left, starRingEnd_apply, star_trivial]
      exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hv_var z hz)
    have hR_out_pos : 0 < R_out := by positivity
    have hy_sph : R_out⁻¹ • y ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_out_pos.le),
        hy_norm, inv_mul_cancel₀ hR_out_pos.ne']
    obtain ⟨u, huY, hdist⟩ := Set.mem_iUnion₂.mp (hY_cov hy_sph)
    let i : Fin Y.card := e ⟨u, huY⟩
    have hui : uFn i = u := by change (e.symm (e ⟨u, huY⟩)).1 = u; rw [e.symm_apply_apply]
    let y₀ : E := R_out • uFn i
    have hy_dist : ‖y₀ - y‖ ≤ R_out * ρ := by
      rw [mem_closedBall, dist_eq_norm] at hdist
      have heq : y₀ - y = R_out • (u - R_out⁻¹ • y) := by
        dsimp [y₀]; rw [hui, smul_sub, smul_smul, mul_inv_cancel₀ hR_out_pos.ne', one_smul]
      rw [heq, norm_smul, Real.norm_of_nonneg hR_out_pos.le, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left hdist hR_out_pos.le
    have hcap := inner_sub_le_norm_sq_div_four (y₀ := y₀) (hpFn_K i) hy_var
    have hcap_le : ⟪y₀ - pFn i, pFn i - x⟫_ℝ ≤ R ^ 2 * ρ ^ 2 := by
      have hsq : ‖y₀ - y‖ ^ 2 / 4 ≤ (R_out * ρ) ^ 2 / 4 := by
        have := sq_le_sq' (by linarith [norm_nonneg (y₀ - y)]) hy_dist; linarith
      exact hcap.trans (hsq.trans_eq (by dsimp [R_out]; ring))
    have hd_pos : 0 < ⟪y₀ - pFn i, pFn i⟫_ℝ := (mul_pos hr_pos hR_pos).trans_le (hdenom i)
    have h1_sub : 1 - ⟪f₀ i, x⟫_ℝ ≤ ε / 2 := by
      have heq : 1 - ⟪f₀ i, x⟫_ℝ = ⟪y₀ - pFn i, pFn i - x⟫_ℝ / ⟪y₀ - pFn i, pFn i⟫_ℝ := by
        dsimp [f₀, y₀]
        rw [inner_sub_right, inner_smul_left, starRingEnd_apply, star_trivial, sub_div,
          div_self hd_pos.ne', inv_mul_eq_div]
      rw [heq]
      calc ⟪y₀ - pFn i, pFn i - x⟫_ℝ / ⟪y₀ - pFn i, pFn i⟫_ℝ
          ≤ (R ^ 2 * ρ ^ 2) / (r * R) := by
            rcases le_total 0 ⟪y₀ - pFn i, pFn i - x⟫_ℝ with hnn | hnp
            · exact div_le_div₀ (by positivity) hcap_le (mul_pos hr_pos hR_pos) (hdenom i)
            · exact (div_nonpos_of_nonpos_of_nonneg hnp hd_pos.le).trans
                (div_nonneg (by positivity) (mul_pos hr_pos hR_pos).le)
        _ = (R / r) * ρ ^ 2 := by field_simp [hR_pos.ne', hr_pos.ne']
        _ ≤ ε / 2 := hρ_quad
    exact ⟨i, by linarith⟩
  have hQ₀K_half : (1 - ε / 2) • Q₀ ⊆ K := by
    rintro _ ⟨q, hq, rfl⟩
    have h1m2 : 0 < 1 - ε / 2 := by linarith [hε.2]
    by_cases hqK : q ∈ K
    · simpa using hK.convex hqK hK.zero_mem h1m2.le (by linarith [hε.1]) (add_sub_cancel _ 1)
    · have hgq_gt : 1 < gauge K q := by
        by_contra hle; exact hqK (hK.mem_iff_gauge_le_one.mpr (not_lt.mp hle))
      let α : ℝ := gauge K q
      have hα_pos : 0 < α := zero_lt_one.trans hgq_gt
      let x : E := α⁻¹ • q
      have hx_fr : x ∈ frontier K := by
        rw [hK.mem_frontier_iff_gauge_eq_one, hK.gauge_smul, abs_of_pos (inv_pos.mpr hα_pos)]
        exact inv_mul_cancel₀ hα_pos.ne'
      obtain ⟨i, hi⟩ := hfront_hit x hx_fr
      have hfq : ⟪f₀ i, q⟫_ℝ ≤ 1 := (abs_le.mp (hq i)).2
      have hfx : ⟪f₀ i, q⟫_ℝ = α * ⟪f₀ i, x⟫_ℝ := by
        dsimp [x]; rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]
      rw [hK.mem_iff_gauge_le_one, hK.gauge_smul, abs_of_pos h1m2]
      calc (1 - ε / 2) * α = α * (1 - ε / 2) := mul_comm _ _
        _ ≤ α * ⟪f₀ i, x⟫_ℝ := mul_le_mul_of_nonneg_left hi hα_pos.le
        _ = ⟪f₀ i, q⟫_ℝ := hfx.symm
        _ ≤ 1 := hfq
  have hQ₀_bdd : ∀ q ∈ Q₀, ‖q‖ ≤ 2 * R := fun q hq ↦ by
    have hnorm : ‖(1 - ε / 2) • q‖ ≤ R :=
      mem_closedBall_zero_iff.mp (hR_sub (hQ₀K_half ⟨q, hq, rfl⟩))
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hε.2])] at hnorm
    nlinarith [norm_nonneg q, hε.2]
  have hspan_f₀ : Submodule.span ℝ (Set.range f₀) = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro w hw; rw [Submodule.mem_bot]; by_contra hw0
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have ht_Q₀ : ((2 * R + 1) / ‖w‖) • w ∈ Q₀ := fun i ↦ by
      have horth : ⟪f₀ i, w⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ w).mp hw (f₀ i) (Submodule.subset_span ⟨i, rfl⟩)
      simp [inner_smul_right, horth]
    have hbd := hQ₀_bdd _ ht_Q₀
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity) hw_pos.le),
      div_mul_cancel₀ _ hw_pos.ne'] at hbd
    linarith
  obtain ⟨M, f, hM_pos, hM_le, hf_irred, hf_span, hQ_eq, hfacets⟩ :=
    exists_irreducible_facet_representation_eq hspan_f₀
  have hρ_rpow : ρ ^ (d - 1) = c₀ ^ (d - 1) * ε ^ (((d : ℝ) - 1) / 2) := by
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      have : 1 ≤ d := by omega
      simp [Nat.cast_sub this]
    rw [mul_pow, ← Real.rpow_natCast (Real.sqrt ε) (d - 1),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hε.1.le, hd1]; ring_nf
  have hM_bound : (M : ℝ) ≤ C * ε ^ (-((d : ℝ) - 1) / 2) := by
    have hYc : (Y.card : ℝ) ≤ C_net / ρ ^ (d - 1) :=
      (le_div_iff₀ (pow_pos hρ_pos _)).mpr hY_card
    refine (by exact_mod_cast hM_le : (M : ℝ) ≤ Y.card).trans (hYc.trans_eq ?_)
    rw [hρ_rpow, show -((d : ℝ) - 1) / 2 = -(((d : ℝ) - 1) / 2) by ring, Real.rpow_neg hε.1.le]
    dsimp [C]; field_simp [(pow_pos hc₀_pos _).ne', (Real.rpow_pos_of_pos hε.1 _).ne']
  have hinc := inclusions_from_half_approx hK hKQ₀ hε hQ₀K_half
  have hdist : Metric.hausdorffDist K Q₀ ≤ R * ε := by
    refine Metric.hausdorffDist_le_of_infDist (mul_nonneg hR_pos.le hε.1.le)
      (fun x hx ↦ by rw [Metric.infDist_zero_of_mem (hKQ₀ hx)]; exact mul_nonneg hR_pos.le hε.1.le)
      fun q hq ↦ ?_
    have hq_dist : dist q ((1 - ε / 2) • q) ≤ R * ε := by
      rw [dist_eq_norm, show q - (1 - ε / 2) • q = (ε / 2) • q by module, norm_smul,
        Real.norm_of_nonneg (half_pos hε.1).le]
      nlinarith [hQ₀_bdd q hq, hε.1]
    exact (Metric.infDist_le_dist_of_mem (hQ₀K_half ⟨q, hq, rfl⟩)).trans hq_dist
  have hrate : Metric.hausdorffDist K Q₀ ≤ C' / (2 * M : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) := by
    have hε_le := rpow_facet_rate_bound hC_pos (by exact_mod_cast hM_pos) hdim hε.1 hM_bound
    calc Metric.hausdorffDist K Q₀ ≤ R * ε := hdist
      _ ≤ R * ((2 * C) ^ ((2 : ℝ) / ((d : ℝ) - 1)) /
          (2 * M : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hε_le hR_pos.le
      _ = C' / (2 * M : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) := by dsimp [C']; ring
  dsimp only [Q₀] at hinc hrate
  rw [hQ_eq] at hinc hrate
  exact ⟨M, f, hf_irred, hf_span, hM_bound, hinc.1, hinc.2.1, hinc.2.2, hrate, hfacets⟩

/-- **Bronshteyn–Ivanov inner vertex approximation via polar duality**: every centered symmetric
convex body `K ⊆ E` in dimension `d = Module.finrank ℝ E ≥ 2` admits for every `ε ∈ (0, 1)` an
irreducible symmetric inner polyhedral approximation
`P = Geometry.polyhedralUnitBall v` (`v : Fin N → E`) with `N ≤ C * ε ^ (-(d - 1) / 2)`,
`P ⊆ K ⊆ (1 + ε) • P`, `Metric.hausdorffDist K P ≤ C' / (2 * N) ^ (2 / (d - 1))`, and `2 * N`
extreme points. -/
theorem exists_bronshteynIvanov_vertex_approx {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsCenteredSymmetricConvexBody K) (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (N : ℕ) (v : Fin N → E),
        IsSymmetricIrreducible v ∧
        Submodule.span ℝ (Set.range v) = ⊤ ∧
        (N : ℝ) ≤ C * ε ^ (-((Module.finrank ℝ E : ℝ) - 1) / 2) ∧
        (let P := Geometry.polyhedralUnitBall v
         P ⊆ K ∧ K ⊆ (1 + ε) • P ∧ ((1 + ε)⁻¹ • K ⊆ P ∧ P ⊆ (1 - ε)⁻¹ • K) ∧
           Metric.hausdorffDist K P ≤ C' / (2 * N : ℝ) ^ (2 / ((Module.finrank ℝ E : ℝ) - 1)) ∧
           Nat.card (P.extremePoints ℝ) = 2 * N) := by
  classical
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let KB : ConvexBody E := ⟨K, hK.convex,
    Metric.isCompact_of_isClosed_isBounded hK.isClosed hK.isBounded, hK.nonempty⟩
  let Kcirc : ConvexBody E := KB.polarBody hK.zero_mem_interior
  have hKcirc_body : IsCenteredSymmetricConvexBody (Kcirc : Set E) := by
    have hEq : (Kcirc : Set E) = InnerProductSpace.oneSidedPolar K :=
      (KB.coe_polarBody hK.zero_mem_interior).trans
        (congrArg InnerProductSpace.oneSidedPolar rfl)
    rw [hEq]; exact hK.oneSidedPolar
  obtain ⟨C₀, _, hC₀, _, hfacet⟩ := exists_bronshteynIvanov_facet_approx hKcirc_body hdim
  obtain ⟨R₀, hR₀_sub⟩ := hK.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hR_sub : K ⊆ Metric.closedBall (0 : E) R :=
    hR₀_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  let d := Module.finrank ℝ E
  let C : ℝ := C₀ * (2 : ℝ) ^ (((d : ℝ) - 1) / 2)
  have hC_pos : 0 < C := mul_pos hC₀ (Real.rpow_pos_of_pos two_pos _)
  let C' : ℝ := R * (2 * C) ^ ((2 : ℝ) / ((d : ℝ) - 1))
  have hC'_pos : 0 < C' := mul_pos hR_pos (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨C, C', hC_pos, hC'_pos, fun ε hε ↦ ?_⟩
  let δ : ℝ := ε / (1 + ε)
  have h1pε : 0 < 1 + ε := by linarith [hε.1]
  have hδ_pos : 0 < δ := div_pos hε.1 h1pε
  have hδ_lt1 : δ < 1 := (div_lt_one h1pε).mpr (by linarith)
  have h1mδ : 1 - δ = (1 + ε)⁻¹ := by dsimp [δ]; field_simp [h1pε.ne']; ring
  obtain ⟨N, v, hv_irred, hv_span, hN_le, hQ_inc₁, hQ_inc₂, _, _, _⟩ :=
    hfacet δ ⟨hδ_pos, hδ_lt1⟩
  let Q : Set E := {x : E | ∀ i : Fin N, |⟪v i, x⟫_ℝ| ≤ 1}
  let P : Set E := Geometry.polyhedralUnitBall v
  have hN_pos : 1 ≤ N := by
    by_contra h0; have h0' : N = 0 := by omega
    subst h0'
    have hbot : Submodule.span ℝ (Set.range v) = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro _ ⟨i, _⟩; exact Fin.elim0 i
    exact bot_ne_top (hbot.symm.trans hv_span)
  have hP_polar : InnerProductSpace.oneSidedPolar Q = P := by
    dsimp only [Q, P]
    rw [← oneSidedPolar_polyhedralUnitBall_eq v]
    exact InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
      (Geometry.isCompact_polyhedralUnitBall v).isClosed
      (Geometry.convex_polyhedralUnitBall v) (Geometry.zero_mem_polyhedralUnitBall v)
  have hKcirc_polar : InnerProductSpace.oneSidedPolar (Kcirc : Set E) = K :=
    KB.oneSidedPolar_polarBody hK.zero_mem_interior
  have hPK : P ⊆ K := by
    rw [← hP_polar, ← hKcirc_polar]; exact InnerProductSpace.oneSidedPolar_antitone hQ_inc₁
  have hK_sub_smul : (1 + ε)⁻¹ • K ⊆ P := by
    have hQ_sub : Q ⊆ (1 - δ)⁻¹ • (Kcirc : Set E) := fun q hq ↦ by
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero (by linarith [hδ_lt1])), inv_inv]
      exact hQ_inc₂ ⟨q, hq, rfl⟩
    have hpol := InnerProductSpace.oneSidedPolar_antitone hQ_sub
    rwa [hP_polar, InnerProductSpace.oneSidedPolar_smul (inv_pos.mpr (by linarith [hδ_lt1])),
      inv_inv, hKcirc_polar, h1mδ] at hpol
  have hK_smul_P : K ⊆ (1 + ε) • P := fun x hx ↦ by
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ h1pε.ne']; exact hK_sub_smul ⟨x, hx, rfl⟩
  have hP_smul_K : P ⊆ (1 - ε)⁻¹ • K := fun p hp ↦ by
    have h1mε : 0 < 1 - ε := sub_pos.mpr hε.2
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero h1mε.ne'), inv_inv]
    simpa using hK.convex (hPK hp) hK.zero_mem h1mε.le (by linarith [hε.1]) (add_sub_cancel _ 1)
  have hN_bound : (N : ℝ) ≤ C * ε ^ (-((d : ℝ) - 1) / 2) := by
    have hδ_ge : ε / 2 ≤ δ := by
      dsimp [δ]; rw [div_le_div_iff₀ two_pos h1pε]; nlinarith [hε.1, hε.2]
    have hexp_neg : -((d : ℝ) - 1) / 2 ≤ 0 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hdim
      linarith
    have hrpow_mono := Real.rpow_le_rpow_of_nonpos (half_pos hε.1) hδ_ge hexp_neg
    have hrpow_div : (ε / 2) ^ (-((d : ℝ) - 1) / 2) =
        (2 : ℝ) ^ (((d : ℝ) - 1) / 2) * ε ^ (-((d : ℝ) - 1) / 2) := by
      rw [div_eq_mul_inv, Real.mul_rpow hε.1.le (inv_nonneg.mpr two_pos.le),
        Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le,
        show -(-((d : ℝ) - 1) / 2) = ((d : ℝ) - 1) / 2 by ring, mul_comm]
    calc (N : ℝ) ≤ C₀ * δ ^ (-((d : ℝ) - 1) / 2) := hN_le
      _ ≤ C₀ * (ε / 2) ^ (-((d : ℝ) - 1) / 2) := mul_le_mul_of_nonneg_left hrpow_mono hC₀.le
      _ = C * ε ^ (-((d : ℝ) - 1) / 2) := by rw [hrpow_div]; dsimp [C]; ring
  have hdist : Metric.hausdorffDist K P ≤ R * ε := by
    refine Metric.hausdorffDist_le_of_infDist (mul_nonneg hR_pos.le hε.1.le)
      (fun x hx ↦ ?_)
      (fun p hp ↦ by rw [Metric.infDist_zero_of_mem (hPK hp)]; exact mul_nonneg hR_pos.le hε.1.le)
    have hx_norm : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hR_sub hx)
    have hdx : dist x ((1 + ε)⁻¹ • x) ≤ R * ε := by
      have hdiff : x - (1 + ε)⁻¹ • x = (ε / (1 + ε)) • x := by
        have h1 : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp [h1pε.ne']; ring
        rw [← h1, sub_smul, one_smul]
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hδ_pos.le]
      have hδ_le_ε : ε / (1 + ε) ≤ ε := div_le_self hε.1.le (by linarith [hε.1])
      nlinarith
    exact (Metric.infDist_le_dist_of_mem (hK_sub_smul ⟨x, hx, rfl⟩)).trans hdx
  have hrate : Metric.hausdorffDist K P ≤ C' / (2 * N : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) := by
    have hε_le := rpow_facet_rate_bound hC_pos (by exact_mod_cast hN_pos) hdim hε.1 hN_bound
    calc Metric.hausdorffDist K P ≤ R * ε := hdist
      _ ≤ R * ((2 * C) ^ ((2 : ℝ) / ((d : ℝ) - 1)) /
          (2 * N : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hε_le hR_pos.le
      _ = C' / (2 * N : ℝ) ^ ((2 : ℝ) / ((d : ℝ) - 1)) := by dsimp [C']; ring
  exact ⟨N, v, hv_irred, hv_span, hN_bound, hPK, hK_smul_P, ⟨hK_sub_smul, hP_smul_K⟩, hrate,
    hv_irred.natCard_extremePoints_polyhedralUnitBall hN_pos⟩

end BronshteynIvanov

/-! ### 4. Concrete Planar Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

private lemma euclideanSingle_two_mem_extremePoints (i₀ : Fin 2) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    s • EuclideanSpace.single i₀ (1 : ℝ) ∈
      (Geometry.polyhedralUnitBall
        (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ))).extremePoints ℝ := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  rw [mem_extremePoints_iff_left]
  refine ⟨?_, fun p hp q hq ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  · rcases hs with rfl | rfl
    · simpa using Geometry.apply_mem_polyhedralUnitBall e i₀
    · simpa using Geometry.neg_apply_mem_polyhedralUnitBall e i₀
  · rw [Geometry.mem_polyhedralUnitBall_euclideanSingle_iff] at hp hq
    have hcoord_i₀ : a * p i₀ + b * q i₀ = s := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i₀) hcomb
      simpa [EuclideanSpace.single, PiLp.single_apply] using this
    have hpi₀_abs : |p i₀| ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (p j)) (Finset.mem_univ i₀)).trans hp
    have hqi₀_abs : |q i₀| ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (q j)) (Finset.mem_univ i₀)).trans hq
    have ⟨hp1, hp2⟩ := abs_le.mp hpi₀_abs
    have ⟨hq1, hq2⟩ := abs_le.mp hqi₀_abs
    have hp_i₀ : p i₀ = s := by
      rcases hs with rfl | rfl <;> nlinarith
    have h_other : ∀ j : Fin 2, j ≠ i₀ → p j = 0 := fun j hj ↦ by
      have hpi₀_one : |p i₀| = 1 := by rcases hs with rfl | rfl <;> simp [hp_i₀]
      have hsum_p : |p i₀| + |p j| ≤ 1 := by
        fin_cases i₀ <;> fin_cases j <;> simp_all [Fin.sum_univ_two]
      exact abs_eq_zero.mp (by linarith [abs_nonneg (p j)])
    ext j
    by_cases hj : j = i₀
    · subst hj; simp [hp_i₀, EuclideanSpace.single]
    · simp [h_other j hj, EuclideanSpace.single, Ne.symm hj]

/-- **Positive planar witness**: the standard orthonormal basis
`e : Fin 2 → EuclideanSpace ℝ (Fin 2)` is symmetrically irreducible, spans
`EuclideanSpace ℝ (Fin 2)`, and generates the planar $\ell^1$ diamond with `4` extreme points. -/
theorem isSymmetricIrreducible_euclideanSingle_two :
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    IsSymmetricIrreducible e ∧
      Submodule.span ℝ (Set.range e) = ⊤ ∧
      Nat.card ((Geometry.polyhedralUnitBall e).extremePoints ℝ) = 4 := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have hext : extremePoints ℝ (convexHull ℝ (Set.range e ∪ Set.range (-e))) =
      Set.range e ∪ Set.range (-e) := by
    rw [← Geometry.polyhedralUnitBall_eq_convexHull_pm (by norm_num) e]
    refine Subset.antisymm ?_ ?_
    · rw [Geometry.polyhedralUnitBall_eq_convexHull_pm (by norm_num) e]
      exact extremePoints_convexHull_subset
    · rintro x (⟨i, rfl⟩ | ⟨i, hi⟩)
      · simpa using euclideanSingle_two_mem_extremePoints i 1 (Or.inl rfl)
      · rw [← hi]; simpa [neg_smul] using euclideanSingle_two_mem_extremePoints i (-1) (Or.inr rfl)
  have hinj : Function.Injective e := fun i j hij ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hij
    by_contra hne; simp [e, EuclideanSpace.single, Ne.symm hne] at h1
  have hanti : ∀ i j : Fin 2, e i ≠ -e j := fun i j hij ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hij
    fin_cases i <;> fin_cases j <;> simp [e, EuclideanSpace.single] at h1 <;> norm_num at h1
  have hirred : IsSymmetricIrreducible e := ⟨hext, hinj, hanti⟩
  exact ⟨hirred, Geometry.span_range_euclideanSingle_eq_top 2,
    by simpa using hirred.natCard_extremePoints_polyhedralUnitBall (by norm_num)⟩

/-- **Negative planar witness**: adjoining the midpoint `(1/2) • e₀ + (1/2) • e₁` to the standard
orthonormal basis on `EuclideanSpace ℝ (Fin 2)` yields the exact same polyhedral unit ball, while
failing `IsSymmetricIrreducible`; similarly, adjoining `-e₀` or `e₀` violates
`IsSymmetricIrreducible`. -/
theorem not_isSymmetricIrreducible_with_interior_two :
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let vInt : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![e 0, e 1, (1 / 2 : ℝ) • e 0 + (1 / 2 : ℝ) • e 1]
    let vNeg : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e 0, e 1, -e 0]
    let vDup : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e 0, e 1, e 0]
    Geometry.polyhedralUnitBall vInt = Geometry.polyhedralUnitBall e ∧
      ¬ IsSymmetricIrreducible vInt ∧
      ¬ IsSymmetricIrreducible vNeg ∧
      ¬ IsSymmetricIrreducible vDup := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let vInt : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![e 0, e 1, (1 / 2 : ℝ) • e 0 + (1 / 2 : ℝ) • e 1]
  let vNeg : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e 0, e 1, -e 0]
  let vDup : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e 0, e 1, e 0]
  have hball : Geometry.polyhedralUnitBall vInt = Geometry.polyhedralUnitBall e := by
    rw [Geometry.polyhedralUnitBall_eq_convexHull_pm (by norm_num) vInt,
      Geometry.polyhedralUnitBall_eq_convexHull_pm (by norm_num) e]
    refine le_antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (convexHull_mono ?_)
    · rintro _ (⟨i, rfl⟩ | ⟨i, hi⟩)
      · fin_cases i
        · exact subset_convexHull ℝ _ (Or.inl ⟨0, rfl⟩)
        · exact subset_convexHull ℝ _ (Or.inl ⟨1, rfl⟩)
        · exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Or.inl ⟨0, rfl⟩))
            (subset_convexHull ℝ _ (Or.inl ⟨1, rfl⟩)) (by norm_num) (by norm_num) (by norm_num)
      · rw [← hi]; fin_cases i
        · exact subset_convexHull ℝ _ (Or.inr ⟨0, rfl⟩)
        · exact subset_convexHull ℝ _ (Or.inr ⟨1, rfl⟩)
        · have heq : -vInt 2 = (1 / 2 : ℝ) • (-e 0) + (1 / 2 : ℝ) • (-e 1) := by
            simp only [vInt, Matrix.cons_val]; module
          change -vInt 2 ∈ _; rw [heq]
          exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Or.inr ⟨0, rfl⟩))
            (subset_convexHull ℝ _ (Or.inr ⟨1, rfl⟩)) (by norm_num) (by norm_num) (by norm_num)
    · rintro _ (⟨i, rfl⟩ | ⟨i, hi⟩)
      · fin_cases i <;> [exact Or.inl ⟨0, rfl⟩; exact Or.inl ⟨1, rfl⟩]
      · rw [← hi]; fin_cases i <;> [exact Or.inr ⟨0, rfl⟩; exact Or.inr ⟨1, rfl⟩]
  have hnot_int : ¬ IsSymmetricIrreducible vInt := fun h ↦ by
    have hmem : vInt 2 ∈ extremePoints ℝ (convexHull ℝ (Set.range vInt ∪ Set.range (-vInt))) := by
      rw [h.1]; exact Or.inl ⟨2, rfl⟩
    have hne : e 0 ≠ e 1 := isSymmetricIrreducible_euclideanSingle_two.1.2.1.ne (by decide)
    have hseg : vInt 2 ∈ openSegment ℝ (vInt 0) (vInt 1) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have heq := (mem_extremePoints_iff_left.mp hmem).2 (vInt 0)
      (subset_convexHull ℝ _ (Or.inl ⟨0, rfl⟩)) (vInt 1)
      (subset_convexHull ℝ _ (Or.inl ⟨1, rfl⟩)) hseg
    have hhalf : (1 / 2 : ℝ) • (e 0 - e 1) = 0 := by
      dsimp [vInt] at heq
      rw [← sub_eq_zero] at heq
      convert heq using 1; module
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp hhalf).resolve_left (by norm_num)))
  have hnot_neg : ¬ IsSymmetricIrreducible vNeg := fun h ↦ h.2.2 0 2 (by simp [vNeg])
  have hnot_dup : ¬ IsSymmetricIrreducible vDup := fun h ↦
    absurd (h.2.1 (by simp [vDup] : vDup (0 : Fin 3) = vDup 2)) (by decide)
  exact ⟨hball, hnot_int, hnot_neg, hnot_dup⟩

/-- **Joint non-vacuity witness on the planar Euclidean unit disk**: both
`exists_bronshteynIvanov_facet_approx` and `exists_bronshteynIvanov_vertex_approx` apply to
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1` at `ε = 1 / 2`, producing explicit symmetric
irreducible outer and inner polyhedral approximations with quantitative `O(N ^ (-2))` Hausdorff
bounds and exact facet/vertex counts. -/
theorem exists_bronshteynIvanov_unitBall_euclideanTwo_witness :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    ∃ C₁ C₁' C₂ C₂' : ℝ, 0 < C₁ ∧ 0 < C₁' ∧ 0 < C₂ ∧ 0 < C₂' ∧
      (∃ (M : ℕ) (f : Fin M → EuclideanSpace ℝ (Fin 2)),
        IsSymmetricIrreducible f ∧ Submodule.span ℝ (Set.range f) = ⊤ ∧
        (M : ℝ) ≤ C₁ * (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2) ∧
        (let Q := {x : EuclideanSpace ℝ (Fin 2) | ∀ i, |⟪f i, x⟫_ℝ| ≤ 1}
         K ⊆ Q ∧ (1 / 2 : ℝ) • Q ⊆ K ∧
           Metric.hausdorffDist K Q ≤ C₁' / (2 * M : ℝ) ^ (2 : ℝ) ∧
           Nat.card {F : Set (EuclideanSpace ℝ (Fin 2)) // IsFacet Q F} = 2 * M)) ∧
      (∃ (N : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin 2)),
        IsSymmetricIrreducible v ∧ Submodule.span ℝ (Set.range v) = ⊤ ∧
        (N : ℝ) ≤ C₂ * (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2) ∧
        (let P := Geometry.polyhedralUnitBall v
         P ⊆ K ∧ K ⊆ (3 / 2 : ℝ) • P ∧
           Metric.hausdorffDist K P ≤ C₂' / (2 * N : ℝ) ^ (2 : ℝ) ∧
           Nat.card (P.extremePoints ℝ) = 2 * N)) := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hK : IsCenteredSymmetricConvexBody K := isCenteredSymmetricConvexBody_closedBall zero_lt_one
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by rw [finrank_euclideanSpace_fin]
  obtain ⟨C₁, C₁', hC₁, hC₁', hfac⟩ := exists_bronshteynIvanov_facet_approx hK hdim
  obtain ⟨C₂, C₂', hC₂, hC₂', hvert⟩ := exists_bronshteynIvanov_vertex_approx hK hdim
  obtain ⟨M, f, hf_irred, hf_span, hM_bd, hKQ, hQK, _, hdist_fac, hcards_fac⟩ :=
    hfac (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨N, v, hv_irred, hv_span, hN_bd, hPK, hKP, _, hdist_vert, hcards_vert⟩ :=
    hvert (1 / 2) ⟨by norm_num, by norm_num⟩
  have hdim_eq : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1 = 1 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [hdim_eq] at hM_bd hdist_fac hN_bd hdist_vert
  rw [div_one] at hdist_fac hdist_vert
  norm_num at hQK hKP
  exact ⟨C₁, C₁', C₂, C₂', hC₁, hC₁', hC₂, hC₂',
    ⟨M, f, hf_irred, hf_span, hM_bd, hKQ, hQK, hdist_fac, hcards_fac⟩,
    ⟨N, v, hv_irred, hv_span, hN_bd, hPK, hKP, hdist_vert, hcards_vert⟩⟩

end PlanarWitnesses

end Convex
