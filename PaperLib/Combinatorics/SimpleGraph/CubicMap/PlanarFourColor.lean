module

public import PaperLib.Combinatorics.SimpleGraph.CubicMap.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMap

import PaperLib.Combinatorics.StructuralDecomposition.FourColor
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Map-Planarity, Wagner-Planarity, and Four-Color Consequences for Cubic Maps

This module connects `PaperLib.RibbonGraph` planarity and Poincaré duality to combinatorial map
planarity (`SimpleGraph.IsPlanarMap`, `SimpleGraph.IsMapPlanar`) and minor-theoretic Wagner
planarity (`SimpleGraph.IsWagnerPlanar`), constructs explicit spherical and toroidal cubic map
sharpness witnesses under standard Lean axioms, and derives the `@[megatheorem_corollary]`
Four-Color consequences for face-bridgeless planar ribbon graphs and planar cubic maps:

1. **Map-planarity and Wagner-planarity bridge (under standard Lean axioms)**:
   - Every planar ribbon graph `M` defines a combinatorial planar dart map
     (`PaperLib.CubicMap.IsPlanar.isPlanarMap`), making both its primal `1`-skeleton
     `M.toSimpleGraph` and its dual face-adjacency simple graph `M.dual.toSimpleGraph` map-planar
     and Wagner-planar (`PaperLib.CubicMap.IsPlanar.isMapPlanar_toSimpleGraph`,
     `PaperLib.CubicMap.IsPlanar.isWagnerPlanar_toSimpleGraph`,
     `PaperLib.CubicMap.IsPlanar.isMapPlanar_dual_toSimpleGraph`,
     `PaperLib.CubicMap.IsPlanar.isWagnerPlanar_dual_toSimpleGraph`).
   - On any face-bridgeless ribbon graph `M`, face `k`-colorability of `M` is equivalent to
     vertex `k`-colorability of `M.dual.toSimpleGraph`
     (`PaperLib.CubicMap.IsFaceBridgeless.isFaceColorable_iff_colorable_dual_toSimpleGraph`).
2. **Explicit base cases and hypothesis-sharpness witnesses (under standard Lean axioms)**:
   - Spherical cubic base cases: `PaperLib.CubicMap.thetaMap` is `3`- and `4`-face-colorable
     (`PaperLib.CubicMap.isFaceColorable_three_thetaMap`,
     `PaperLib.CubicMap.isFaceColorable_four_thetaMap`), while `PaperLib.CubicMap.tetrahedronMap`
     is `4`-face-colorable (`PaperLib.CubicMap.isFaceColorable_four_tetrahedronMap`) and not
     `3`-face-colorable (`PaperLib.CubicMap.not_isFaceColorable_three_tetrahedronMap`).
   - Sharpness of `PaperLib.CubicMap.IsFaceBridgeless` on planar cubic maps:
     `PaperLib.CubicMap.lollipopMap` is planar and cubic with Wagner-planar primal and dual
     skeletons, yet admits no proper face `k`-coloring for any `k`
     (`PaperLib.CubicMap.not_isFaceColorable_lollipopMap`,
     `PaperLib.CubicMap.not_isFaceColorable_four_lollipopMap`).
   - Sharpness of `PaperLib.RibbonGraph.IsPlanar` on cubic face-bridgeless maps
     (`PaperLib.CubicMap.heawoodDualMap` on `Fin 42`, Poincaré dual of the genus-`1` triangular
     $K_7$ map): `PaperLib.CubicMap.heawoodDualMap` is connected, toroidal (`genus = 1`,
     `¬ IsPlanar`), cubic (`14` vertices, `21` edges, `7` hexagonal faces), loopless,
     face-bridgeless, and Tait `3`-edge-colorable, yet its dual face-adjacency graph is neither
     map-planar nor Wagner-planar and `PaperLib.CubicMap.heawoodDualMap` is not
     `k`-face-colorable for any `k < 7` (in particular
     `PaperLib.CubicMap.not_isFaceColorable_four_heawoodDualMap`).
3. **Four-Color consequences (`@[megatheorem_corollary]`)**:
   - Every face-bridgeless planar ribbon graph is `4`-face-colorable
     (`PaperLib.CubicMap.IsPlanar.isFaceColorable_four_of_isFaceBridgeless`).
   - Every face-bridgeless planar cubic ribbon graph is Tait `3`-edge-colorable
     (`PaperLib.CubicMap.IsPlanar.isTaitColorable_of_isCubic_of_isFaceBridgeless`), admits an
     even `2`-factor
     (`PaperLib.CubicMap.IsPlanar.exists_isEvenTwoFactor_of_isCubic_of_isFaceBridgeless`), and
     admits a `1`-factor
     (`PaperLib.CubicMap.IsPlanar.exists_isOneFactor_of_isCubic_of_isFaceBridgeless`).

## Main definitions

* `PaperLib.CubicMap.heawoodDualMap`: toroidal Heawood cubic ribbon map on `Fin 42` darts
  (`14` vertices, `21` edges, `7` pairwise-adjacent hexagonal faces, `genus = 1`).

## Main results

* `PaperLib.CubicMap.IsPlanar.isPlanarMap`,
  `PaperLib.CubicMap.IsPlanar.isMapPlanar_toSimpleGraph`,
  `PaperLib.CubicMap.IsPlanar.isWagnerPlanar_toSimpleGraph`,
  `PaperLib.CubicMap.IsPlanar.isMapPlanar_dual_toSimpleGraph`,
  `PaperLib.CubicMap.IsPlanar.isWagnerPlanar_dual_toSimpleGraph`,
  `PaperLib.CubicMap.IsFaceColorable.colorable_dual_toSimpleGraph`,
  `PaperLib.CubicMap.IsFaceBridgeless.isFaceColorable_iff_colorable_dual_toSimpleGraph`:
  map-planar and Wagner-planar bridge for primal and dual skeletons, and dual coloring
  equivalence.
* `PaperLib.CubicMap.isFaceColorable_three_thetaMap`,
  `PaperLib.CubicMap.isFaceColorable_four_thetaMap`,
  `PaperLib.CubicMap.isFaceColorable_four_tetrahedronMap`,
  `PaperLib.CubicMap.not_isFaceColorable_three_tetrahedronMap`,
  `PaperLib.CubicMap.not_isFaceColorable_lollipopMap`,
  `PaperLib.CubicMap.not_isFaceColorable_four_lollipopMap`: spherical cubic base cases and
  face-bridge sharpness witness.
* `PaperLib.CubicMap.isConnected_heawoodDualMap`,
  `PaperLib.CubicMap.isCubic_heawoodDualMap`,
  `PaperLib.CubicMap.vertexCount_heawoodDualMap`,
  `PaperLib.CubicMap.edgeCount_heawoodDualMap`,
  `PaperLib.CubicMap.faceCount_heawoodDualMap`,
  `PaperLib.CubicMap.eulerChar_heawoodDualMap`,
  `PaperLib.CubicMap.genus_heawoodDualMap`,
  `PaperLib.CubicMap.isToroidal_heawoodDualMap`,
  `PaperLib.CubicMap.not_isPlanar_heawoodDualMap`,
  `PaperLib.CubicMap.isHexangulation_heawoodDualMap`,
  `PaperLib.CubicMap.isFaceBridgeless_heawoodDualMap`,
  `PaperLib.CubicMap.isLoopless_heawoodDualMap`,
  `PaperLib.CubicMap.isTaitColorable_heawoodDualMap`,
  `PaperLib.CubicMap.not_isWagnerPlanar_dual_heawoodDualMap`,
  `PaperLib.CubicMap.not_isMapPlanar_dual_heawoodDualMap`,
  `PaperLib.CubicMap.not_isFaceColorable_heawoodDualMap_of_lt_seven`,
  `PaperLib.CubicMap.not_isFaceColorable_four_heawoodDualMap`: toroidal cubic sharpness witness
  on `Fin 42`.
* `PaperLib.CubicMap.IsPlanar.isFaceColorable_four_of_isFaceBridgeless`,
  `PaperLib.CubicMap.IsPlanar.isTaitColorable_of_isCubic_of_isFaceBridgeless`,
  `PaperLib.CubicMap.IsPlanar.exists_isEvenTwoFactor_of_isCubic_of_isFaceBridgeless`,
  `PaperLib.CubicMap.IsPlanar.exists_isOneFactor_of_isCubic_of_isFaceBridgeless`:
  `@[megatheorem_corollary]` consequences of `PaperLib.FourColor.IsWagnerPlanar.colorable_four`.

## Implementation notes

tex`, and bibliographic
  metadata live in
  `annotations/PaperLib/Combinatorics/SimpleGraph/CubicMap/PlanarFourColor.jsonl`.
* The map-planarity bridge, dual coloring equivalence, and spherical and toroidal witnesses are
  proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); the
  `@[megatheorem_corollary]` consequences invoke
  `PaperLib.FourColor.IsWagnerPlanar.colorable_four` from
  `PaperLib.Combinatorics.StructuralDecomposition.FourColor`.

## References

* P. G. Tait, *4. On the Colouring of Maps*, Proc. R. Soc. Edinb. **10** (1880), 501–503,
  `doi:10.1017/s0370164600044229`.
* K. Appel and W. Haken, *Every planar map is four colorable*, Bull. Amer. Math. Soc. **82**
  (1976), 711–712, `doi:10.1090/s0002-9904-1976-14122-5`.
* K. Appel and W. Haken, *Every planar map is four colorable. Part I: Discharging*, Illinois J.
  Math. **21** (1977), no. 3, 429–490, `doi:10.1215/ijm/1256049011`.
* K. Appel and W. Haken, *Every Planar Map is Four Colorable*, Contemp. Math. **98**, Amer.
  Math. Soc., 1989, `doi:10.1090/conm/098`.
* J. A. Ellis-Monaghan and I. Moffatt, *Graphs on Surfaces*, Springer, 2013,
  `doi:10.1007/978-1-4614-6971-1`.
-/

public section

namespace PaperLib.CubicMap

open Equiv Equiv.Perm TauCeti

universe u

/-! ### 1. Map-Planar and Wagner-Planar Bridge for Planar Ribbon Skeletons -/

section PlanarSkeletonBridge

/-- Every planar ribbon graph `M` defines a combinatorial planar dart map
`SimpleGraph.IsPlanarMap M.rot M.edgeRev`. -/
theorem IsPlanar.isPlanarMap {M : RibbonGraph.{u}} (hM : M.IsPlanar) :
    SimpleGraph.IsPlanarMap M.rot M.edgeRev := by
  obtain ⟨hconn, hχ⟩ := M.isPlanar_iff_eulerChar_eq_two.mp hM
  obtain ⟨hD, hpre⟩ := M.isConnected_iff.mp hconn
  refine ⟨M.involutive_edgeRev, ?_⟩
  rw [← M.vertexCount_eq_orbitCount, ← M.edgeCount_eq_orbitCount,
    ← M.faceCount_eq_orbitCount_mul, Nat.card_eq_fintype_card, ← M.two_mul_edgeCount,
    ← M.monodromyGroup_def]
  have h1 : Nat.card (_root_.MulAction.orbitRel.Quotient M.monodromyGroup M.D) = 1 :=
    @TauCeti.MulAction.card_orbitRelQuotient_eq_one M.monodromyGroup M.D _ _ hD hpre
  rw [h1]
  rw [M.eulerChar_def] at hχ
  omega

/-- For any planar ribbon graph `M`, its underlying simple `1`-skeleton `M.toSimpleGraph` is
map-planar (`SimpleGraph.IsMapPlanar`). -/
theorem IsPlanar.isMapPlanar_toSimpleGraph {M : RibbonGraph.{u}} (hM : M.IsPlanar) :
    M.toSimpleGraph.IsMapPlanar := by
  let e : M.D ≃ Fin (Fintype.card M.D) := Fintype.equivFin M.D
  refine ⟨Fintype.card M.D, e.permCongr M.rot, e.permCongr M.edgeRev,
    fun x ↦ some (M.vertexOf (e.symm x)), (IsPlanar.isPlanarMap hM).permCongr e,
    fun x ↦ ?_, fun x y v hx hy ↦ ?_, fun u v huv ↦ ?_⟩
  · simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, M.vertexOf_rot]
  · have hxy : M.vertexOf (e.symm x) = M.vertexOf (e.symm y) :=
      (Option.some.inj hx).trans (Option.some.inj hy).symm
    exact (Perm.sameCycle_permCongr_iff M.rot e).mpr (M.vertexOf_eq_vertexOf_iff.mp hxy)
  · obtain ⟨-, d, rfl, rfl⟩ := (M.toSimpleGraph_adj u v).mp huv
    exact ⟨e d, by simp, by simp⟩

/-- For any planar ribbon graph `M`, its underlying simple `1`-skeleton `M.toSimpleGraph` is
Wagner-planar (`K₅`- and `K₃,₃`-minor-free). -/
theorem IsPlanar.isWagnerPlanar_toSimpleGraph {M : RibbonGraph.{u}} (hM : M.IsPlanar) :
    M.toSimpleGraph.IsWagnerPlanar :=
  (IsPlanar.isMapPlanar_toSimpleGraph hM).isWagnerPlanar

/-- For any planar ribbon graph `M`, its dual face-adjacency simple graph
`M.dual.toSimpleGraph` is map-planar (`SimpleGraph.IsMapPlanar`). -/
theorem IsPlanar.isMapPlanar_dual_toSimpleGraph {M : RibbonGraph.{u}} (hM : M.IsPlanar) :
    M.dual.toSimpleGraph.IsMapPlanar :=
  IsPlanar.isMapPlanar_toSimpleGraph (M.isPlanar_dual_iff.mpr hM)

/-- For any planar ribbon graph `M`, its dual face-adjacency simple graph
`M.dual.toSimpleGraph` is Wagner-planar (`K₅`- and `K₃,₃`-minor-free). -/
theorem IsPlanar.isWagnerPlanar_dual_toSimpleGraph {M : RibbonGraph.{u}} (hM : M.IsPlanar) :
    M.dual.toSimpleGraph.IsWagnerPlanar :=
  IsPlanar.isWagnerPlanar_toSimpleGraph (M.isPlanar_dual_iff.mpr hM)

/-- Any face `k`-coloring of a ribbon graph `M` descends to a proper vertex `k`-coloring of its
dual face-adjacency simple graph `M.dual.toSimpleGraph`. -/
theorem IsFaceColorable.colorable_dual_toSimpleGraph {M : RibbonGraph.{u}} {k : ℕ}
    (h : IsFaceColorable M k) : M.dual.toSimpleGraph.Colorable k := by
  obtain ⟨c, hc⟩ := (isFaceColorable_iff M k).mp h
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ c (M.dualVertexEquivFace v)) fun {u v} hadj ↦ ?_⟩
  obtain ⟨-, d, rfl, rfl⟩ := (M.dual.toSimpleGraph_adj u v).mp hadj
  change c (M.dualVertexEquivFace (M.dual.vertexOf d)) ≠
    c (M.dualVertexEquivFace (M.dual.vertexOf (M.edgeRev d)))
  rw [M.dualVertexEquivFace_vertexOf d, M.dualVertexEquivFace_vertexOf (M.edgeRev d)]
  exact (isProperFaceKColoring_iff M c).mp hc d

/-- On a face-bridgeless ribbon graph `M`, proper face `k`-colorability of `M` is equivalent to
proper vertex `k`-colorability of the dual face-adjacency simple graph `M.dual.toSimpleGraph`. -/
theorem IsFaceBridgeless.isFaceColorable_iff_colorable_dual_toSimpleGraph {M : RibbonGraph.{u}}
    (hbr : IsFaceBridgeless M) (k : ℕ) :
    IsFaceColorable M k ↔ M.dual.toSimpleGraph.Colorable k := by
  refine ⟨IsFaceColorable.colorable_dual_toSimpleGraph, fun ⟨col⟩ ↦ ?_⟩
  refine (isFaceColorable_iff M k).mpr ⟨fun f ↦ col (M.dualVertexEquivFace.symm f),
    (isProperFaceKColoring_iff M _).mpr fun d ↦ ?_⟩
  have hne : M.dual.vertexOf d ≠ M.dual.vertexOf (M.dual.edgeRev d) := fun h ↦ by
    have h' : M.dual.vertexOf d = M.dual.vertexOf (M.edgeRev d) := h
    have hf := congrArg M.dualVertexEquivFace h'
    rw [M.dualVertexEquivFace_vertexOf d, M.dualVertexEquivFace_vertexOf (M.edgeRev d)] at hf
    exact (isFaceBridgeless_iff M).mp hbr d hf
  have hadj : M.dual.toSimpleGraph.Adj (M.dual.vertexOf d) (M.dual.vertexOf (M.dual.edgeRev d)) :=
    (M.dual.toSimpleGraph_adj _ _).mpr ⟨hne, d, rfl, rfl⟩
  have hval : col (M.dual.vertexOf d) ≠ col (M.dual.vertexOf (M.edgeRev d)) := col.valid hadj
  rwa [← M.dualVertexEquivFace_symm_faceOf d,
    ← M.dualVertexEquivFace_symm_faceOf (M.edgeRev d)] at hval

end PlanarSkeletonBridge

/-! ### 2. Spherical Base Cases and Bridge / Genus Sharpness Witnesses -/

section SphericalBaseCasesAndLollipop

/-- The planar cubic theta map `thetaMap` (`3` digon faces) is `3`-face-colorable. -/
theorem isFaceColorable_three_thetaMap : IsFaceColorable thetaMap 3 :=
  (isFaceColorable_iff thetaMap 3).mpr
    ⟨fun f ↦ if f = thetaMap.faceOf (0 : Fin 6) then 0
        else if f = thetaMap.faceOf (2 : Fin 6) then 1 else 2,
     by rw [isProperFaceKColoring_iff thetaMap]; decide⟩

/-- The planar cubic theta map `thetaMap` is `4`-face-colorable. -/
theorem isFaceColorable_four_thetaMap : IsFaceColorable thetaMap 4 :=
  isFaceColorable_three_thetaMap.mono (by decide)

/-- The spherical cubic tetrahedral map `tetrahedronMap` (`4` pairwise-adjacent triangular faces)
is `4`-face-colorable. -/
theorem isFaceColorable_four_tetrahedronMap : IsFaceColorable tetrahedronMap 4 :=
  (isFaceColorable_iff tetrahedronMap 4).mpr
    ⟨fun f ↦ if f = tetrahedronMap.faceOf (0 : Fin 12) then 0
        else if f = tetrahedronMap.faceOf (1 : Fin 12) then 1
        else if f = tetrahedronMap.faceOf (2 : Fin 12) then 2 else 3,
     by rw [isProperFaceKColoring_iff tetrahedronMap]; decide⟩

private def tetraFaceRep : Fin 4 → Fin 12 := ![0, 1, 2, 4]

private def tetraAdjDart : Fin 4 → Fin 4 → Fin 12
  | 0, 1 => 6 | 0, 2 => 0 | 0, 3 => 5
  | 1, 0 => 1 | 1, 2 => 9 | 1, 3 => 8
  | 2, 0 => 3 | 2, 1 => 2 | 2, 3 => 11
  | 3, 0 => 7 | 3, 1 => 10 | 3, 2 => 4
  | _, _ => 0

/-- Tightness of the `4`-color bound on planar cubic maps: `tetrahedronMap` is not
`3`-face-colorable because its `4` faces are pairwise adjacent across edges. -/
theorem not_isFaceColorable_three_tetrahedronMap : ¬ IsFaceColorable tetrahedronMap 3 := by
  intro hcol
  obtain ⟨c, hc⟩ := (isFaceColorable_iff tetrahedronMap 3).mp hcol
  have hc' := (isProperFaceKColoring_iff tetrahedronMap c).mp hc
  have hadj : ∀ i j : Fin 4, i ≠ j →
      tetrahedronMap.faceOf (tetraAdjDart i j) = tetrahedronMap.faceOf (tetraFaceRep i) ∧
        tetrahedronMap.faceOf (tetrahedronMap.edgeRev (tetraAdjDart i j)) =
          tetrahedronMap.faceOf (tetraFaceRep j) := by decide
  have hinj : Function.Injective (fun i : Fin 4 ↦ c (tetrahedronMap.faceOf (tetraFaceRep i))) :=
    fun i j hij ↦ by
      by_contra hne
      obtain ⟨h₁, h₂⟩ := hadj i j hne
      exact hc' (tetraAdjDart i j) (by rw [h₁, h₂]; exact hij)
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hle
  omega

/-- Sharpness of `IsFaceBridgeless` for planar cubic maps: `lollipopMap` is planar and cubic, yet
admits no proper face `k`-coloring for any `k : ℕ`. -/
theorem not_isFaceColorable_lollipopMap (k : ℕ) : ¬ IsFaceColorable lollipopMap k :=
  fun h ↦ not_isFaceBridgeless_lollipopMap h.isFaceBridgeless

/-- Sharpness of `IsFaceBridgeless` for `4`-face-colorability on planar cubic maps: `lollipopMap`
is not `4`-face-colorable. -/
theorem not_isFaceColorable_four_lollipopMap : ¬ IsFaceColorable lollipopMap 4 :=
  not_isFaceColorable_lollipopMap 4

end SphericalBaseCasesAndLollipop

section ToroidalHeawoodWitness

private theorem permCongr_inv_eq {α β : Type*} (e : α ≃ β) (σ : Perm α) :
    e.permCongr σ⁻¹ = (e.permCongr σ)⁻¹ :=
  map_inv e.permCongrHom σ

private theorem permCongr_pow_eq {α β : Type*} (e : α ≃ β) (σ : Perm α) (n : ℕ) :
    e.permCongr (σ ^ n) = e.permCongr σ ^ n :=
  map_pow e.permCongrHom σ n

/-- **Toroidal Heawood cubic map (`heawoodDualMap`)** on `Fin 42` darts, defined as the Poincaré
dual of the $\mathbb{Z}/7\mathbb{Z}$-equivariant genus-`1` triangular rotation map of $K_7$
(`14` vertices of degree `3`, `21` edges, and `7` pairwise-adjacent hexagonal faces). -/
@[expose] def heawoodDualMap : RibbonGraph.{0} where
  D := Fin 42
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := (finProdFinEquiv : Fin 7 × Fin 6 ≃ Fin 42).permCongr <|
    Equiv.prodCongr (Equiv.refl (Fin 7)) (Equiv.addRight (5 : Fin 6)) *
      { toFun := fun p ↦ (p.1 + (3 : Fin 7) ^ p.2.val, p.2 + 3)
        invFun := fun p ↦ (p.1 + (3 : Fin 7) ^ p.2.val, p.2 + 3)
        left_inv := fun ⟨a, k⟩ ↦ Prod.ext
          (by dsimp only; rw [add_assoc, (by decide :
                ∀ j : Fin 6, (3 : Fin 7) ^ j.val + (3 : Fin 7) ^ (j + 3).val = 0) k, add_zero])
          ((by decide : ∀ j : Fin 6, j + 3 + 3 = j) k)
        right_inv := fun ⟨a, k⟩ ↦ Prod.ext
          (by dsimp only; rw [add_assoc, (by decide :
                ∀ j : Fin 6, (3 : Fin 7) ^ j.val + (3 : Fin 7) ^ (j + 3).val = 0) k, add_zero])
          ((by decide : ∀ j : Fin 6, j + 3 + 3 = j) k) }
  edgeRev := (finProdFinEquiv : Fin 7 × Fin 6 ≃ Fin 42).permCongr
    { toFun := fun p ↦ (p.1 + (3 : Fin 7) ^ p.2.val, p.2 + 3)
      invFun := fun p ↦ (p.1 + (3 : Fin 7) ^ p.2.val, p.2 + 3)
      left_inv := fun ⟨a, k⟩ ↦ Prod.ext
        (by dsimp only; rw [add_assoc, (by decide :
              ∀ j : Fin 6, (3 : Fin 7) ^ j.val + (3 : Fin 7) ^ (j + 3).val = 0) k, add_zero])
        ((by decide : ∀ j : Fin 6, j + 3 + 3 = j) k)
      right_inv := fun ⟨a, k⟩ ↦ Prod.ext
        (by dsimp only; rw [add_assoc, (by decide :
              ∀ j : Fin 6, (3 : Fin 7) ^ j.val + (3 : Fin 7) ^ (j + 3).val = 0) k, add_zero])
        ((by decide : ∀ j : Fin 6, j + 3 + 3 = j) k) }
  isPerfectMatching_edgeRev := by
    let e : Fin 7 × Fin 6 ≃ Fin 42 := finProdFinEquiv
    rw [isPerfectMatching_iff]
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨⟨a, k⟩, rfl⟩ := e.surjective x
      simp only [e, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.coe_fn_mk]
      congr 1; apply Prod.ext
      · dsimp only
        rw [add_assoc, (by decide :
          ∀ j : Fin 6, (3 : Fin 7) ^ j.val + (3 : Fin 7) ^ (j + 3).val = 0) k, add_zero]
      · exact (by decide : ∀ j : Fin 6, j + 3 + 3 = j) k
    · obtain ⟨⟨a, k⟩, rfl⟩ := e.surjective x
      simp only [e, Equiv.permCongr_apply, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq,
        Equiv.coe_fn_mk] at hx
      exact (by decide : ∀ j : Fin 6, j + 3 ≠ j) k (congrArg Prod.snd hx)

private def k7DartEquiv : Fin 7 × Fin 6 ≃ heawoodDualMap.D := finProdFinEquiv

private def k7StepRot : Perm (Fin 7 × Fin 6) :=
  Equiv.prodCongr (Equiv.refl (Fin 7)) (Equiv.addRight (1 : Fin 6))

private def k7Alpha : Perm (Fin 7 × Fin 6) where
  toFun p := (p.1 + (3 : Fin 7) ^ p.2.val, p.2 + 3)
  invFun p := (p.1 + (3 : Fin 7) ^ p.2.val, p.2 + 3)
  left_inv := fun ⟨a, k⟩ ↦ Prod.ext
    (by dsimp only; rw [add_assoc, (by decide :
          ∀ j : Fin 6, (3 : Fin 7) ^ j.val + (3 : Fin 7) ^ (j + 3).val = 0) k, add_zero])
    ((by decide : ∀ j : Fin 6, j + 3 + 3 = j) k)
  right_inv := fun ⟨a, k⟩ ↦ Prod.ext
    (by dsimp only; rw [add_assoc, (by decide :
          ∀ j : Fin 6, (3 : Fin 7) ^ j.val + (3 : Fin 7) ^ (j + 3).val = 0) k, add_zero])
    ((by decide : ∀ j : Fin 6, j + 3 + 3 = j) k)

private theorem k7Alpha_involutive : Function.Involutive k7Alpha := k7Alpha.left_inv

private theorem k7Alpha_inv : k7Alpha⁻¹ = k7Alpha :=
  inv_eq_iff_mul_eq_one.mpr (Equiv.ext k7Alpha_involutive)

private theorem k7StepRot_inv :
    k7StepRot⁻¹ = Equiv.prodCongr (Equiv.refl (Fin 7)) (Equiv.addRight (5 : Fin 6)) := by
  refine inv_eq_iff_mul_eq_one.mpr (Equiv.ext ?_)
  rintro ⟨a, k⟩
  exact Prod.ext rfl ((by decide : ∀ j : Fin 6, j + 5 + 1 = j) k)

private theorem heawoodDualMap_rot_eq :
    heawoodDualMap.rot = k7DartEquiv.permCongr (k7StepRot⁻¹ * k7Alpha) := by
  rw [k7StepRot_inv]; rfl

private theorem heawoodDualMap_edgeRev_eq :
    heawoodDualMap.edgeRev = k7DartEquiv.permCongr k7Alpha := rfl

private theorem heawoodDualMap_facePerm_eq :
    heawoodDualMap.facePerm = (k7Alpha.trans k7DartEquiv).permCongr k7StepRot := by
  rw [heawoodDualMap.facePerm_eq_rot_inv_mul_edgeRev, heawoodDualMap_rot_eq,
    heawoodDualMap_edgeRev_eq, ← permCongr_inv_eq, ← Equiv.permCongr_mul, mul_inv_rev, inv_inv,
    k7Alpha_inv, mul_assoc]
  ext x
  simp only [Equiv.permCongr_apply, Perm.mul_apply, Equiv.trans_apply, Equiv.symm_trans_apply]
  rfl

private theorem k7StepRot_pow_apply (n : ℕ) (p : Fin 7 × Fin 6) :
    (k7StepRot ^ n) p = (p.1, p.2 + ⟨n % 6, Nat.mod_lt n (by decide)⟩) := by
  induction n with
  | zero =>
    change p = (p.1, p.2 + 0)
    simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    refine Prod.ext rfl ?_
    change p.2 + ⟨n % 6, Nat.mod_lt n (by decide)⟩ + 1 =
      p.2 + ⟨(n + 1) % 6, Nat.mod_lt (n + 1) (by decide)⟩
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_one]
    omega

private theorem k7StepRot_sameCycle_iff (p q : Fin 7 × Fin 6) :
    k7StepRot.SameCycle p q ↔ p.1 = q.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq h
    rw [k7StepRot_pow_apply]
  · refine ⟨((q.2 - p.2).val : ℤ), ?_⟩
    rw [zpow_natCast, k7StepRot_pow_apply]
    refine Prod.ext h ?_
    have hrem : ⟨(q.2 - p.2).val % 6, Nat.mod_lt _ (by decide)⟩ = q.2 - p.2 :=
      Fin.ext (Nat.mod_eq_of_lt (q.2 - p.2).isLt)
    rw [hrem, add_sub_cancel]

private theorem heawoodDualMap_faceOf_eq_iff (x y : heawoodDualMap.D) :
    heawoodDualMap.faceOf x = heawoodDualMap.faceOf y ↔
      (k7Alpha (k7DartEquiv.symm x)).1 = (k7Alpha (k7DartEquiv.symm y)).1 := by
  rw [heawoodDualMap.faceOf_eq_faceOf_iff, heawoodDualMap_facePerm_eq,
    Perm.sameCycle_permCongr_iff]
  change k7StepRot.SameCycle (k7Alpha.symm (k7DartEquiv.symm x))
    (k7Alpha.symm (k7DartEquiv.symm y)) ↔ _
  have hsymm : k7Alpha.symm = k7Alpha := by rw [← Perm.inv_def, k7Alpha_inv]
  rw [hsymm, k7StepRot_sameCycle_iff]

/-- `heawoodDualMap` is connected (`IsConnected`). -/
@[simp]
theorem isConnected_heawoodDualMap : heawoodDualMap.IsConnected := by
  rw [heawoodDualMap.isConnected_iff]
  refine ⟨⟨k7DartEquiv (0, 0)⟩, ⟨fun x y ↦ ?_⟩⟩
  let G := heawoodDualMap.monodromyGroup
  let τ : Perm heawoodDualMap.D := k7DartEquiv.permCongr k7StepRot
  have hα2 : k7Alpha * k7Alpha = 1 := Equiv.ext k7Alpha_involutive
  have hτ_inv : τ⁻¹ = heawoodDualMap.rot * heawoodDualMap.edgeRev := by
    rw [heawoodDualMap_rot_eq, heawoodDualMap_edgeRev_eq, ← Equiv.permCongr_mul, mul_assoc,
      hα2, mul_one, permCongr_inv_eq]
  have hτ_mem : τ ∈ G := by
    rw [← inv_inv τ, hτ_inv]
    exact inv_mem (mul_mem heawoodDualMap.rot_mem_monodromyGroup
      heawoodDualMap.edgeRev_mem_monodromyGroup)
  let σ : Perm heawoodDualMap.D := τ ^ 3 * heawoodDualMap.edgeRev
  have hσ_mem : σ ∈ G := mul_mem (pow_mem hτ_mem 3) heawoodDualMap.edgeRev_mem_monodromyGroup
  have hσ_app : ∀ a : Fin 7, σ (k7DartEquiv (a, 0)) = k7DartEquiv (a + 1, 0) := fun a ↦ by
    dsimp only [σ, τ]
    rw [Perm.mul_apply, heawoodDualMap_edgeRev_eq, ← permCongr_pow_eq, Equiv.permCongr_apply,
      Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, k7StepRot_pow_apply]
    exact congrArg k7DartEquiv (Prod.ext (by simp [k7Alpha]) (by simp [k7Alpha]))
  have hσ_pow : ∀ n : ℕ, (σ ^ n) (k7DartEquiv (0, 0)) =
      k7DartEquiv (⟨n % 7, Nat.mod_lt n (by decide)⟩, 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, ih, hσ_app]
      refine congrArg (fun b : Fin 7 ↦ k7DartEquiv (b, 0)) (Fin.ext ?_)
      simp only [Fin.val_add, Fin.val_one]
      omega
  have hreach : ∀ z : heawoodDualMap.D, ∃ g : G, g • k7DartEquiv (0, 0) = z := fun z ↦ by
    obtain ⟨⟨a, k⟩, rfl⟩ := k7DartEquiv.surjective z
    refine ⟨⟨τ ^ k.val * σ ^ a.val, mul_mem (pow_mem hτ_mem k.val) (pow_mem hσ_mem a.val)⟩, ?_⟩
    change (τ ^ k.val) ((σ ^ a.val) (k7DartEquiv (0, 0))) = k7DartEquiv (a, k)
    rw [hσ_pow]
    have ha : (⟨a.val % 7, Nat.mod_lt a.val (by decide)⟩ : Fin 7) = a :=
      Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rw [ha]
    dsimp only [τ]
    rw [← permCongr_pow_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply, k7StepRot_pow_apply]
    refine congrArg k7DartEquiv (Prod.ext rfl ?_)
    have hk : (⟨k.val % 6, Nat.mod_lt k.val (by decide)⟩ : Fin 6) = k :=
      Fin.ext (Nat.mod_eq_of_lt k.isLt)
    rw [hk, zero_add]
  obtain ⟨gx, hgx⟩ := hreach x
  obtain ⟨gy, hgy⟩ := hreach y
  exact ⟨gy * gx⁻¹, by rw [mul_smul, ← hgx, inv_smul_smul, hgy]⟩

/-- `heawoodDualMap` is cubic (`3`-regular). -/
theorem isCubic_heawoodDualMap : IsCubic heawoodDualMap := by
  rw [isCubic_iff heawoodDualMap]
  intro v
  obtain ⟨d, rfl⟩ := heawoodDualMap.vertexOf_surjective v
  rw [heawoodDualMap.vertexDegree_vertexOf_eq_minimalPeriod]
  let ψ : Perm (Fin 7 × Fin 6) := k7StepRot⁻¹ * k7Alpha
  have hψ_app : ∀ (a : Fin 7) (k : Fin 6), ψ (a, k) = (a + (3 : Fin 7) ^ k.val, k + 2) :=
    fun a k ↦ by
      dsimp only [ψ]
      rw [k7StepRot_inv, Perm.mul_apply]
      exact Prod.ext rfl ((by decide : ∀ j : Fin 6, j + 3 + 5 = j + 2) k)
  have hψ3 : ∀ p : Fin 7 × Fin 6, (ψ ^ 3) p = p := fun ⟨a, k⟩ ↦ by
    have hsum :
        (3 : Fin 7) ^ k.val + ((3 : Fin 7) ^ (k + 2).val + (3 : Fin 7) ^ (k + 2 + 2).val) = 0 :=
      (by decide :
        ∀ j : Fin 6,
          (3 : Fin 7) ^ j.val +
            ((3 : Fin 7) ^ (j + 2).val + (3 : Fin 7) ^ (j + 2 + 2).val) = 0) k
    have hk6 : k + 2 + 2 + 2 = k := (by decide : ∀ j : Fin 6, j + 2 + 2 + 2 = j) k
    change ψ (ψ (ψ (a, k))) = (a, k)
    rw [hψ_app, hψ_app, hψ_app]
    refine Prod.ext ?_ hk6
    dsimp only
    rw [add_assoc, add_assoc, hsum, add_zero]
  obtain ⟨⟨a, k⟩, rfl⟩ := k7DartEquiv.surjective d
  have hper3 : Function.IsPeriodicPt heawoodDualMap.rot 3 (k7DartEquiv (a, k)) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
    rw [heawoodDualMap_rot_eq, ← permCongr_pow_eq, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, hψ3]
  have hne1 : heawoodDualMap.rot (k7DartEquiv (a, k)) ≠ k7DartEquiv (a, k) := by
    rw [heawoodDualMap_rot_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    intro h
    have h' := k7DartEquiv.injective h
    rw [hψ_app] at h'
    exact (by decide : ∀ j : Fin 6, j + 2 ≠ j) k (congrArg Prod.snd h')
  have hdvd : Function.minimalPeriod heawoodDualMap.rot (k7DartEquiv (a, k)) ∣ 3 :=
    hper3.minimalPeriod_dvd
  have hle : Function.minimalPeriod heawoodDualMap.rot (k7DartEquiv (a, k)) ≤ 3 :=
    Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < Function.minimalPeriod heawoodDualMap.rot (k7DartEquiv (a, k)) :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨3, by decide, hper3⟩
  have hnot1 : Function.minimalPeriod heawoodDualMap.rot (k7DartEquiv (a, k)) ≠ 1 := fun h1 ↦
    hne1 (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1)
  rcases (by omega : Function.minimalPeriod heawoodDualMap.rot (k7DartEquiv (a, k)) = 2 ∨
      Function.minimalPeriod heawoodDualMap.rot (k7DartEquiv (a, k)) = 3) with h2 | h3
  · rw [h2] at hdvd; norm_num at hdvd
  · exact h3

private theorem card_D_heawoodDualMap : Fintype.card heawoodDualMap.D = 42 :=
  Fintype.card_fin 42

/-- `heawoodDualMap` has `14` vertices. -/
@[simp]
theorem vertexCount_heawoodDualMap : heawoodDualMap.vertexCount = 14 := by
  have h := isCubic_heawoodDualMap.three_mul_vertexCount_eq_card_D
  rw [card_D_heawoodDualMap] at h
  omega

/-- `heawoodDualMap` has `21` edges. -/
@[simp]
theorem edgeCount_heawoodDualMap : heawoodDualMap.edgeCount = 21 := by
  have h := heawoodDualMap.two_mul_edgeCount
  rw [card_D_heawoodDualMap] at h
  omega

private def heawoodFaceRep (i : Fin 7) : heawoodDualMap.D :=
  k7DartEquiv (k7Alpha (i, 0))

private theorem bijective_heawoodFaceRep :
    Function.Bijective (fun i : Fin 7 ↦ heawoodDualMap.faceOf (heawoodFaceRep i)) := by
  refine ⟨fun i j hij ↦ ?_, fun f ↦ ?_⟩
  · have h := (heawoodDualMap_faceOf_eq_iff (heawoodFaceRep i) (heawoodFaceRep j)).mp hij
    dsimp only [heawoodFaceRep] at h
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, k7Alpha_involutive, k7Alpha_involutive] at h
    exact h
  · obtain ⟨x, rfl⟩ := heawoodDualMap.faceOf_surjective f
    refine ⟨(k7Alpha (k7DartEquiv.symm x)).1, (heawoodDualMap_faceOf_eq_iff _ _).mpr ?_⟩
    dsimp only [heawoodFaceRep]
    rw [Equiv.symm_apply_apply, k7Alpha_involutive]

/-- `heawoodDualMap` has `7` faces. -/
@[simp]
theorem faceCount_heawoodDualMap : heawoodDualMap.faceCount = 7 := by
  simpa [heawoodDualMap.faceCount_def] using
    (Fintype.card_of_bijective bijective_heawoodFaceRep).symm

/-- `heawoodDualMap` has Euler characteristic `0`. -/
@[simp]
theorem eulerChar_heawoodDualMap : heawoodDualMap.eulerChar = 0 := by
  rw [heawoodDualMap.eulerChar_def, vertexCount_heawoodDualMap, edgeCount_heawoodDualMap,
    faceCount_heawoodDualMap]
  rfl

/-- `heawoodDualMap` has combinatorial genus `1`. -/
@[simp]
theorem genus_heawoodDualMap : heawoodDualMap.genus = 1 := by
  rw [heawoodDualMap.genus_def, eulerChar_heawoodDualMap]
  rfl

/-- `heawoodDualMap` is toroidal (`IsConnected` and `eulerChar = 0`, equivalently `genus = 1`). -/
@[simp]
theorem isToroidal_heawoodDualMap : heawoodDualMap.IsToroidal :=
  heawoodDualMap.isToroidal_iff.mpr ⟨isConnected_heawoodDualMap, eulerChar_heawoodDualMap⟩

/-- `heawoodDualMap` is not planar (`genus = 1 ≠ 0`). -/
theorem not_isPlanar_heawoodDualMap : ¬ heawoodDualMap.IsPlanar := by
  rw [heawoodDualMap.isPlanar_iff, genus_heawoodDualMap]
  exact fun h ↦ one_ne_zero h.2

/-- Every face of `heawoodDualMap` is hexagonal (`faceDegree = 6`). -/
theorem isHexangulation_heawoodDualMap : heawoodDualMap.IsHexangulation := by
  rw [heawoodDualMap.isHexangulation_iff]
  intro f
  obtain ⟨d, rfl⟩ := heawoodDualMap.faceOf_surjective f
  rw [heawoodDualMap.faceDegree_faceOf_eq_minimalPeriod, heawoodDualMap_facePerm_eq]
  let e := k7Alpha.trans k7DartEquiv
  obtain ⟨p, rfl⟩ := e.surjective d
  have hper6 : Function.IsPeriodicPt (e.permCongr k7StepRot) 6 (e p) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
    rw [← permCongr_pow_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply, k7StepRot_pow_apply]
    exact congrArg e (Prod.ext rfl (add_zero p.2))
  have hle : Function.minimalPeriod (e.permCongr k7StepRot) (e p) ≤ 6 :=
    Function.IsPeriodicPt.minimalPeriod_le (by decide) hper6
  have hpos : 0 < Function.minimalPeriod (e.permCongr k7StepRot) (e p) :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨6, by decide, hper6⟩
  by_contra hne6
  set m := Function.minimalPeriod (e.permCongr k7StepRot) (e p)
  have hm_eq : ((e.permCongr k7StepRot) ^ m) (e p) = e p := by
    simpa only [Perm.coe_pow] using
      Function.iterate_minimalPeriod (f := e.permCongr k7StepRot) (x := e p)
  rw [← permCongr_pow_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hm_eq
  have hm_eq' := e.injective hm_eq
  rw [k7StepRot_pow_apply, Prod.mk.injEq] at hm_eq'
  have hz : (⟨m % 6, Nat.mod_lt m (by decide)⟩ : Fin 6) = 0 := by simpa using hm_eq'.2
  have hm0 : m % 6 = 0 := congrArg Fin.val hz
  omega

/-- `heawoodDualMap` is face-bridgeless (`IsFaceBridgeless`). -/
@[simp]
theorem isFaceBridgeless_heawoodDualMap : IsFaceBridgeless heawoodDualMap := by
  rw [isFaceBridgeless_iff heawoodDualMap]
  intro x hface
  obtain ⟨⟨a, k⟩, rfl⟩ := k7DartEquiv.surjective x
  rw [heawoodDualMap_faceOf_eq_iff, heawoodDualMap_edgeRev_eq, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, k7Alpha_involutive] at hface
  change a + (3 : Fin 7) ^ k.val = a at hface
  have hk0 : (3 : Fin 7) ^ k.val = 0 := by simpa using hface
  exact (by decide : ∀ j : Fin 6, (3 : Fin 7) ^ j.val ≠ 0) k hk0

/-- `heawoodDualMap` is loopless (`IsLoopless`). -/
@[simp]
theorem isLoopless_heawoodDualMap : IsLoopless heawoodDualMap :=
  isCubic_heawoodDualMap.isLoopless_of_isFaceBridgeless isFaceBridgeless_heawoodDualMap

/-- `heawoodDualMap` is Tait `3`-edge-colorable, witnessed by the residue `k mod 3` on darts
`(a, k) : Fin 7 × Fin 6`. -/
theorem isTaitColorable_heawoodDualMap : IsTaitColorable heawoodDualMap := by
  let dartCol : heawoodDualMap.D → Fin 3 := fun x ↦
    ⟨(k7DartEquiv.symm x).2.val % 3, Nat.mod_lt _ (by decide)⟩
  have hrev : ∀ x : heawoodDualMap.D, dartCol (heawoodDualMap.edgeRev x) = dartCol x := fun x ↦ by
    obtain ⟨⟨a, k⟩, rfl⟩ := k7DartEquiv.surjective x
    dsimp only [dartCol]
    rw [heawoodDualMap_edgeRev_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    exact Fin.ext ((by decide : ∀ j : Fin 6, (j + 3).val % 3 = j.val % 3) k)
  let edgeCol : heawoodDualMap.Edge → Fin 3 :=
    Quotient.lift dartCol fun x y hsc ↦ by
      rcases (heawoodDualMap.involutive_edgeRev.sameCycle_iff x y).mp hsc with rfl | rfl
      · rfl
      · exact hrev y
  refine (isTaitColorable_iff heawoodDualMap).mpr
    ⟨edgeCol, (isProperThreeEdgeColoring_iff heawoodDualMap edgeCol).mpr
      fun d₁ d₂ hv hcol ↦ ?_⟩
  let idx := (heawoodDualMap.vertexCycleEquiv d₁).symm ⟨d₂, hv.symm⟩
  have hpow : (heawoodDualMap.rot ^ idx.val) d₁ = d₂ := by
    have happ := congrArg Subtype.val
      ((heawoodDualMap.vertexCycleEquiv d₁).apply_symm_apply ⟨d₂, hv.symm⟩)
    rwa [heawoodDualMap.vertexCycleEquiv_apply_val] at happ
  have hlt3 : idx.val < 3 := by
    simpa [(isCubic_iff heawoodDualMap).mp isCubic_heawoodDualMap (heawoodDualMap.vertexOf d₁)]
      using idx.isLt
  obtain ⟨⟨a, k⟩, rfl⟩ := k7DartEquiv.surjective d₁
  change dartCol (k7DartEquiv (a, k)) = dartCol d₂ at hcol
  have hrot1 : (k7DartEquiv.symm (heawoodDualMap.rot (k7DartEquiv (a, k)))).2 = k + 2 := by
    rw [heawoodDualMap_rot_eq, k7StepRot_inv, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, Perm.mul_apply]
    exact (by decide : ∀ j : Fin 6, j + 3 + 5 = j + 2) k
  have hrot2 :
      (k7DartEquiv.symm ((heawoodDualMap.rot ^ 2) (k7DartEquiv (a, k)))).2 = k + 4 := by
    rw [heawoodDualMap_rot_eq, ← permCongr_pow_eq, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    change ((k7StepRot⁻¹ * k7Alpha) ((k7StepRot⁻¹ * k7Alpha) (a, k))).2 = k + 4
    rw [k7StepRot_inv, Perm.mul_apply, Perm.mul_apply]
    exact (by decide : ∀ j : Fin 6, j + 3 + 5 + 3 + 5 = j + 4) k
  rcases (by omega : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2) with h0 | h1 | h2
  · rw [h0, pow_zero, Perm.one_apply] at hpow; exact hpow
  · rw [h1, pow_one] at hpow; subst hpow
    dsimp only [dartCol] at hcol
    rw [Equiv.symm_apply_apply, hrot1, Fin.ext_iff] at hcol
    exact ((by decide : ∀ j : Fin 6, j.val % 3 ≠ (j + 2).val % 3) k hcol).elim
  · rw [h2] at hpow; subst hpow
    dsimp only [dartCol] at hcol
    rw [Equiv.symm_apply_apply, hrot2, Fin.ext_iff] at hcol
    exact ((by decide : ∀ j : Fin 6, j.val % 3 ≠ (j + 4).val % 3) k hcol).elim

private theorem exists_dart_between_heawoodFaces {i j : Fin 7} (hij : i ≠ j) :
    ∃ d : heawoodDualMap.D,
      heawoodDualMap.faceOf d = heawoodDualMap.faceOf (heawoodFaceRep j) ∧
        heawoodDualMap.faceOf (heawoodDualMap.edgeRev d) =
          heawoodDualMap.faceOf (heawoodFaceRep i) := by
  obtain ⟨m, hm⟩ := (by decide : ∀ z : Fin 7, z ≠ 0 → ∃ m : Fin 6, (3 : Fin 7) ^ m.val = z)
    (j - i) (sub_ne_zero.mpr hij.symm)
  refine ⟨k7DartEquiv (i, m), ?_, ?_⟩
  · rw [heawoodDualMap_faceOf_eq_iff]
    dsimp only [heawoodFaceRep]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, k7Alpha_involutive]
    change i + (3 : Fin 7) ^ m.val = j
    rw [hm, add_sub_cancel]
  · rw [heawoodDualMap_faceOf_eq_iff, heawoodDualMap_edgeRev_eq]
    dsimp only [heawoodFaceRep]
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, k7Alpha_involutive, k7Alpha_involutive]

/-- The dual face-adjacency simple graph `heawoodDualMap.dual.toSimpleGraph` (isomorphic to $K_7$)
is not Wagner-planar. -/
theorem not_isWagnerPlanar_dual_heawoodDualMap :
    ¬ heawoodDualMap.dual.toSimpleGraph.IsWagnerPlanar := by
  intro hw
  let embed57 : Fin 5 → Fin 7 := Fin.castLE (by decide : 5 ≤ 7)
  have hembed : Function.Injective embed57 := Fin.castLE_injective (by decide : 5 ≤ 7)
  let f : Fin 5 → heawoodDualMap.dual.Vertex := fun a ↦
    heawoodDualMap.dualVertexEquivFace.symm
      (heawoodDualMap.faceOf (heawoodFaceRep (embed57 a)))
  have hfinj : Function.Injective f := fun a b hab ↦
    hembed (bijective_heawoodFaceRep.1 (heawoodDualMap.dualVertexEquivFace.symm.injective hab))
  have hfadj : ∀ a b : Fin 5, (SimpleGraph.completeGraph (Fin 5)).Adj a b →
      heawoodDualMap.dual.toSimpleGraph.Adj (f a) (f b) := fun a b hab ↦ by
    obtain ⟨d, hd₁, hd₂⟩ := exists_dart_between_heawoodFaces (hembed.ne hab.symm)
    refine (heawoodDualMap.dual.toSimpleGraph_adj (f a) (f b)).mpr ⟨hfinj.ne hab, d, ?_, ?_⟩
    · apply heawoodDualMap.dualVertexEquivFace.injective
      rw [heawoodDualMap.dualVertexEquivFace_vertexOf d]
      dsimp only [f]
      rw [Equiv.apply_symm_apply]
      exact hd₁
    · change heawoodDualMap.dual.vertexOf (heawoodDualMap.edgeRev d) = f b
      apply heawoodDualMap.dualVertexEquivFace.injective
      rw [heawoodDualMap.dualVertexEquivFace_vertexOf (heawoodDualMap.edgeRev d)]
      dsimp only [f]
      rw [Equiv.apply_symm_apply]
      exact hd₂
  exact hw.not_isMinor_completeGraph_fin5 (SimpleGraph.IsMinor.of_injective_of_adj hfinj hfadj)

/-- The dual face-adjacency simple graph `heawoodDualMap.dual.toSimpleGraph` is not map-planar. -/
theorem not_isMapPlanar_dual_heawoodDualMap :
    ¬ heawoodDualMap.dual.toSimpleGraph.IsMapPlanar :=
  fun h ↦ not_isWagnerPlanar_dual_heawoodDualMap h.isWagnerPlanar

/-- **Heawood `7`-face sharpness**: `heawoodDualMap` admits no proper face `k`-coloring for any
`k < 7`, because its `7` hexagonal faces are pairwise adjacent across edges. -/
theorem not_isFaceColorable_heawoodDualMap_of_lt_seven {k : ℕ} (hk : k < 7) :
    ¬ IsFaceColorable heawoodDualMap k := by
  intro hcol
  obtain ⟨c, hc⟩ := (isFaceColorable_iff heawoodDualMap k).mp hcol
  have hc' := (isProperFaceKColoring_iff heawoodDualMap c).mp hc
  have hinj : Function.Injective (fun i : Fin 7 ↦ c (heawoodDualMap.faceOf (heawoodFaceRep i))) :=
    fun i j hij ↦ by
      by_contra hne
      obtain ⟨d, hd₁, hd₂⟩ := exists_dart_between_heawoodFaces hne
      exact hc' d (by rw [hd₁, hd₂]; exact hij.symm)
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hle
  omega

/-- **Sharpness of `IsPlanar` for `4`-face-colorability**: the toroidal cubic face-bridgeless map
`heawoodDualMap` is not `4`-face-colorable. -/
theorem not_isFaceColorable_four_heawoodDualMap : ¬ IsFaceColorable heawoodDualMap 4 :=
  not_isFaceColorable_heawoodDualMap_of_lt_seven (by decide)

end ToroidalHeawoodWitness

/-! ### 3. `@[megatheorem_corollary]` Four-Color Consequences for Planar Maps -/

section FourColorConsequences

private def kleinEdgeColor : Fin 4 → Fin 4 → Fin 3
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 0
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 => 1
  | _, _ => 2

private theorem kleinEdgeColor_comm (a b : Fin 4) :
    kleinEdgeColor a b = kleinEdgeColor b a := by
  revert a b; decide

private theorem kleinEdgeColor_ne_of_pairwise_ne {x₀ x₁ x₂ : Fin 4}
    (h10 : x₁ ≠ x₀) (h21 : x₂ ≠ x₁) (h02 : x₀ ≠ x₂) :
    kleinEdgeColor x₁ x₀ ≠ kleinEdgeColor x₂ x₁ ∧
      kleinEdgeColor x₁ x₀ ≠ kleinEdgeColor x₀ x₂ := by
  revert x₀ x₁ x₂ h10 h21 h02; decide

private theorem isTaitColorable_of_isCubic_of_isFaceColorable_four {M : RibbonGraph.{u}}
    (hcub : IsCubic M) (hcol : IsFaceColorable M 4) : IsTaitColorable M := by
  obtain ⟨c, hc⟩ := (isFaceColorable_iff M 4).mp hcol
  have hc' := (isProperFaceKColoring_iff M c).mp hc
  let edgeCol : M.Edge → Fin 3 :=
    Quotient.lift (fun d : M.D ↦ kleinEdgeColor (c (M.faceOf d)) (c (M.faceOf (M.edgeRev d))))
      fun d₁ d₂ hsc ↦ by
        rcases (M.involutive_edgeRev.sameCycle_iff d₁ d₂).mp hsc with rfl | rfl
        · rfl
        · rw [M.edgeRev_apply_apply]
          exact kleinEdgeColor_comm _ _
  refine (isTaitColorable_iff M).mpr
    ⟨edgeCol, (isProperThreeEdgeColoring_iff M edgeCol).mpr fun d₁ d₂ hv hce ↦ ?_⟩
  have hcorner : ∀ z : M.D, M.faceOf (M.edgeRev (M.rot z)) = M.faceOf z := fun z ↦ by
    have hfp : M.facePerm (M.edgeRev (M.rot z)) = z := by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, M.edgeRev_apply_apply,
        Perm.inv_def, Equiv.symm_apply_apply]
    exact (M.faceOf_facePerm _).symm.trans (congrArg M.faceOf hfp)
  have hrot3 : (M.rot ^ 3) d₁ = d₁ := by
    simpa [(isCubic_iff M).mp hcub (M.vertexOf d₁)] using M.rot_pow_vertexDegree d₁
  have hface_rot2 : M.faceOf ((M.rot ^ 2) d₁) = M.faceOf (M.edgeRev d₁) := by
    rw [← hcorner ((M.rot ^ 2) d₁)]
    exact congrArg (fun z ↦ M.faceOf (M.edgeRev z))
      (by simpa [pow_succ, Perm.mul_apply] using hrot3)
  let x₀ : Fin 4 := c (M.faceOf (M.edgeRev d₁))
  let x₁ : Fin 4 := c (M.faceOf d₁)
  let x₂ : Fin 4 := c (M.faceOf (M.rot d₁))
  have h10 : x₁ ≠ x₀ := hc' d₁
  have h21 : x₂ ≠ x₁ := by
    have h := hc' (M.rot d₁)
    rwa [hcorner d₁] at h
  have h02 : x₀ ≠ x₂ := by
    have h := hc' ((M.rot ^ 2) d₁)
    rw [hface_rot2, show (M.rot ^ 2) d₁ = M.rot (M.rot d₁) from by simp [pow_succ, Perm.mul_apply],
      hcorner (M.rot d₁)] at h
    exact h
  obtain ⟨hne1, hne2⟩ := kleinEdgeColor_ne_of_pairwise_ne h10 h21 h02
  let idx := (M.vertexCycleEquiv d₁).symm ⟨d₂, hv.symm⟩
  have hpow : (M.rot ^ idx.val) d₁ = d₂ := by
    have happ := congrArg Subtype.val
      ((M.vertexCycleEquiv d₁).apply_symm_apply ⟨d₂, hv.symm⟩)
    rwa [M.vertexCycleEquiv_apply_val] at happ
  have hlt3 : idx.val < 3 := by simpa [(isCubic_iff M).mp hcub (M.vertexOf d₁)] using idx.isLt
  change kleinEdgeColor (c (M.faceOf d₁)) (c (M.faceOf (M.edgeRev d₁))) =
    kleinEdgeColor (c (M.faceOf d₂)) (c (M.faceOf (M.edgeRev d₂))) at hce
  rcases (by omega : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2) with h0 | h1 | h2
  · rw [h0, pow_zero, Perm.one_apply] at hpow; exact hpow
  · rw [h1, pow_one] at hpow; subst hpow
    rw [hcorner d₁] at hce
    exact (hne1 hce).elim
  · rw [h2] at hpow; subst hpow
    rw [hface_rot2, show (M.rot ^ 2) d₁ = M.rot (M.rot d₁) from by simp [pow_succ, Perm.mul_apply],
      hcorner (M.rot d₁)] at hce
    exact (hne2 hce).elim

/-- **Four-Color Theorem for Face-Bridgeless Planar Ribbon Graphs**: every face-bridgeless planar
ribbon graph `M` is `4`-face-colorable. -/
@[megatheorem_corollary]
theorem IsPlanar.isFaceColorable_four_of_isFaceBridgeless {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hbr : IsFaceBridgeless M) : IsFaceColorable M 4 :=
  (hbr.isFaceColorable_iff_colorable_dual_toSimpleGraph 4).mpr
    (PaperLib.FourColor.IsWagnerPlanar.colorable_four
      (IsPlanar.isWagnerPlanar_dual_toSimpleGraph hplan))

/-- **Tait's Three-Edge-Coloring Theorem for Planar Bridgeless Cubic Maps**: every face-bridgeless
planar cubic ribbon graph `M` is Tait `3`-edge-colorable. -/
@[megatheorem_corollary]
theorem IsPlanar.isTaitColorable_of_isCubic_of_isFaceBridgeless {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hcub : IsCubic M) (hbr : IsFaceBridgeless M) :
    IsTaitColorable M :=
  isTaitColorable_of_isCubic_of_isFaceColorable_four hcub
    (IsPlanar.isFaceColorable_four_of_isFaceBridgeless hplan hbr)

/-- **Existence of an Even `2`-Factor in Planar Bridgeless Cubic Maps**: every face-bridgeless
planar cubic ribbon graph `M` admits an even `2`-factor. -/
@[megatheorem_corollary]
theorem IsPlanar.exists_isEvenTwoFactor_of_isCubic_of_isFaceBridgeless {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hcub : IsCubic M) (hbr : IsFaceBridgeless M) :
    ∃ S : Finset M.Edge, IsEvenTwoFactor M S :=
  hcub.isTaitColorable_iff_exists_isEvenTwoFactor.mp
    (IsPlanar.isTaitColorable_of_isCubic_of_isFaceBridgeless hplan hcub hbr)

/-- **Existence of a `1`-Factor in Planar Bridgeless Cubic Maps**: every face-bridgeless planar
cubic ribbon graph `M` admits a `1`-factor (the complement of an even `2`-factor). -/
@[megatheorem_corollary]
theorem IsPlanar.exists_isOneFactor_of_isCubic_of_isFaceBridgeless {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hcub : IsCubic M) (hbr : IsFaceBridgeless M) :
    ∃ S : Finset M.Edge, IsOneFactor M S := by
  obtain ⟨S, hSev⟩ :=
    IsPlanar.exists_isEvenTwoFactor_of_isCubic_of_isFaceBridgeless hplan hcub hbr
  obtain ⟨hS, -⟩ := (isEvenTwoFactor_iff M S).mp hSev
  exact ⟨Sᶜ, (hcub.isTwoFactor_iff_isOneFactor_compl S).mp hS⟩

end FourColorConsequences

end PaperLib.CubicMap
