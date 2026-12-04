module

public import PaperLib.Combinatorics.SimpleGraph.CubicMap.Basic
public import Mathlib.Data.ZMod.Defs

/-!
# Zero-Circulation Klein-Four Potentials and Tait's Four-Color Equivalence

This module develops zero-circulation `ZMod 2 × ZMod 2` cocycles and unique rooted vertex
potentials on planar ribbon graphs, and establishes Tait's classical equivalence between proper face
`4`-colorings and proper `3`-edge-colorings (Tait colorings) on planar cubic ribbon graphs under
standard Lean axioms.

## Main definitions

* `PaperLib.CubicMap.klein4OfFin4`, `PaperLib.CubicMap.klein4OfFin3`,
  `PaperLib.CubicMap.fin3OfKlein4`: canonical encodings between `Fin 4`, `Fin 3`, and the Klein
  four-group `ZMod 2 × ZMod 2`.
* `PaperLib.CubicMap.IsEdgeSymmetric`, `PaperLib.CubicMap.HasZeroFaceCirculation`: edge-reversal
  symmetry and zero face circulation for dart-valued cochains.
* `PaperLib.CubicMap.faceColoringToThreeEdgeColoring`,
  `PaperLib.CubicMap.threeEdgeColoringToFaceColoring`,
  `PaperLib.CubicMap.rootedFaceFourColoringEquivThreeEdgeColoring`: constructive bijective
  correspondence between root-normalized proper face `4`-colorings and Tait `3`-edge-colorings on
  planar cubic ribbon graphs.
* `PaperLib.CubicMap.rootedFaceFourColoringEquivThreeEdgeColoringTetrahedron`: explicit rooted
  correspondence specialized to `PaperLib.CubicMap.tetrahedronMap`.
* `PaperLib.CubicMap.torusThetaMap`: `Fin 6` toroidal cubic witness (`V = 2`, `E = 3`, `F = 1`,
  `genus = 1`) showing sharpness of `IsPlanar` in Tait's equivalence and the planar bridge theorem.

## Main results

* `PaperLib.CubicMap.IsPlanar.existsUnique_potential_of_hasZeroFaceCirculation`: every
  edge-symmetric zero-circulation `ZMod 2 × ZMod 2` cochain on a planar ribbon graph admits a unique
  rooted vertex potential `ψ : M.Vertex → ZMod 2 × ZMod 2`.
* `PaperLib.CubicMap.faceColoringToThreeEdgeColoring_edgeOf`,
  `PaperLib.CubicMap.klein4_faceColoringToThreeEdgeColoring_edgeOf`, and
`PaperLib.CubicMap.IsProperFaceKColoring.isProperThreeEdgeColoring_faceColoringToThreeEdgeColoring`
  establish the coboundary formula and properness of the face-to-edge map on cubic ribbon graphs.
* `PaperLib.CubicMap.threeEdgeColoringToFaceColoring_root`,
  `PaperLib.CubicMap.threeEdgeColoringToFaceColoring_coboundary`,
  `PaperLib.CubicMap.isProperFaceKColoring_threeEdgeColoringToFaceColoring`: root normalization,
  coboundary identity, and properness of the edge-to-face map on planar cubic ribbon graphs.
* `PaperLib.CubicMap.IsPlanar.isFaceColorable_four_iff_isTaitColorable`: Tait's four-color
  equivalence on planar cubic ribbon graphs (`IsFaceColorable M 4 ↔ IsTaitColorable M`).
* `PaperLib.CubicMap.IsPlanar.isFaceBridgeless_of_isCubic_of_isTaitColorable`: every Tait
  colorable planar cubic ribbon graph is face-bridgeless.
* `PaperLib.CubicMap.not_isPlanar_torusThetaMap`, `PaperLib.CubicMap.isCubic_torusThetaMap`,
  `PaperLib.CubicMap.isTaitColorable_torusThetaMap`,
  `PaperLib.CubicMap.not_isFaceBridgeless_torusThetaMap`,
  `PaperLib.CubicMap.not_isFaceColorable_torusThetaMap`: verified invariants of `torusThetaMap`.

## Implementation notes

tex`, and bibliographic
  metadata live in
  `annotations/PaperLib/Combinatorics/SimpleGraph/CubicMap/TaitEquivalence.jsonl`.
* All definitions and proofs work under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) on the finite dart-level ribbon graph carrier `PaperLib.RibbonGraph`.

## References

* P. G. Tait, *4. On the Colouring of Maps*, Proc. R. Soc. Edinb. **10** (1880), 501–503,
  `doi:10.1017/s0370164600044229`.
* K. Appel and W. Haken, *Every Planar Map is Four Colorable*, Contemp. Math. **98**, Amer. Math.
  Soc., 1989, `doi:10.1090/conm/098`.
* J. A. Ellis-Monaghan and I. Moffatt, *Graphs on Surfaces*, Springer, 2013,
  `doi:10.1007/978-1-4614-6971-1`.
-/

public section

namespace PaperLib.CubicMap

open Equiv Equiv.Perm Finset TauCeti

universe u

/-! ### 1. Klein Four-Group Arithmetic (`ZMod 2 × ZMod 2`) -/

section KleinFourHelpers

/-- Canonical bijection from `Fin 4` to the Klein four-group `ZMod 2 × ZMod 2`. -/
@[expose] def klein4OfFin4 : Fin 4 → ZMod 2 × ZMod 2
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (1, 1)

private def fin4OfKlein4 (z : ZMod 2 × ZMod 2) : Fin 4 :=
  if z.1 = 0 then (if z.2 = 0 then 0 else 2) else (if z.2 = 0 then 1 else 3)

private theorem fin4OfKlein4_klein4OfFin4 (a : Fin 4) : fin4OfKlein4 (klein4OfFin4 a) = a := by
  fin_cases a <;> decide

private theorem klein4OfFin4_fin4OfKlein4 (z : ZMod 2 × ZMod 2) :
    klein4OfFin4 (fin4OfKlein4 z) = z := by
  rcases z with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide

private theorem klein4OfFin4_inj {a b : Fin 4} : klein4OfFin4 a = klein4OfFin4 b → a = b := by
  intro h; have h' := congrArg fin4OfKlein4 h
  rwa [fin4OfKlein4_klein4OfFin4, fin4OfKlein4_klein4OfFin4] at h'

/-- Canonical bijection from `Fin 3` to the nonzero elements of `ZMod 2 × ZMod 2`. -/
@[expose] def klein4OfFin3 : Fin 3 → ZMod 2 × ZMod 2
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)

/-- Inverse encoding from nonzero elements of `ZMod 2 × ZMod 2` to `Fin 3`
(mapping `(0, 0)` to `1`). -/
@[expose] def fin3OfKlein4 (z : ZMod 2 × ZMod 2) : Fin 3 :=
  if z.1 = 0 then 1 else if z.2 = 0 then 0 else 2

private theorem fin3OfKlein4_klein4OfFin3 (j : Fin 3) : fin3OfKlein4 (klein4OfFin3 j) = j := by
  fin_cases j <;> decide

private theorem klein4OfFin3_fin3OfKlein4 {z : ZMod 2 × ZMod 2} (hz : z ≠ 0) :
    klein4OfFin3 (fin3OfKlein4 z) = z := by
  rcases z with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;> first | exact absurd rfl hz | rfl

private theorem klein4OfFin3_inj {i j : Fin 3} : klein4OfFin3 i = klein4OfFin3 j → i = j := by
  intro h; have h' := congrArg fin3OfKlein4 h
  rwa [fin3OfKlein4_klein4OfFin3, fin3OfKlein4_klein4OfFin3] at h'

private theorem klein4OfFin3_ne_zero (j : Fin 3) : klein4OfFin3 j ≠ 0 := by
  fin_cases j <;> decide

private theorem klein4OfFin3_add_self (z : ZMod 2 × ZMod 2) : z + z = 0 := by
  rcases z with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> decide

private theorem klein4OfFin3_sum_eq_zero_of_pairwise_ne {a b c : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    klein4OfFin3 a + klein4OfFin3 b + klein4OfFin3 c = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> first
    | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hca | decide

private theorem klein4_add_eq_zero_iff (x y : ZMod 2 × ZMod 2) : x + y = 0 ↔ x = y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private theorem klein4_add_right_cancel {x y z : ZMod 2 × ZMod 2} : x + z = y + z ↔ x = y :=
  add_right_cancel_iff

end KleinFourHelpers

/-! ### 2. Zero-Circulation Klein-Four Potentials on Planar Ribbon Graphs -/

section PlanarPotentials

/-- A cochain `ω : M.D → G` is **edge-symmetric** when opposite darts carry the same value:
`ω (M.edgeRev d) = ω d` for every dart `d`. -/
def IsEdgeSymmetric (M : RibbonGraph.{u}) {G : Type*} (ω : M.D → G) : Prop :=
  ∀ d : M.D, ω (M.edgeRev d) = ω d

theorem isEdgeSymmetric_def (M : RibbonGraph.{u}) {G : Type*} (ω : M.D → G) :
    IsEdgeSymmetric M ω = ∀ d : M.D, ω (M.edgeRev d) = ω d := (rfl)

@[grind =]
theorem isEdgeSymmetric_iff (M : RibbonGraph.{u}) {G : Type*} (ω : M.D → G) :
    IsEdgeSymmetric M ω ↔ ∀ d : M.D, ω (M.edgeRev d) = ω d := Iff.rfl

/-- A cochain `ω : M.D → G` has **zero face circulation** when the sum of `ω` over the dart
fibre of every face of `M` is `0`. -/
def HasZeroFaceCirculation (M : RibbonGraph.{u}) {G : Type*} [AddCommMonoid G]
    (ω : M.D → G) : Prop :=
  ∀ f : M.Face, (∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f), ω d) = 0

theorem hasZeroFaceCirculation_def (M : RibbonGraph.{u}) {G : Type*} [AddCommMonoid G]
    (ω : M.D → G) :
    HasZeroFaceCirculation M ω =
      ∀ f : M.Face, (∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f), ω d) = 0 := (rfl)

@[grind =]
theorem hasZeroFaceCirculation_iff (M : RibbonGraph.{u}) {G : Type*} [AddCommMonoid G]
    (ω : M.D → G) :
    HasZeroFaceCirculation M ω ↔
      ∀ f : M.Face, (∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = f), ω d) = 0 := Iff.rfl

private theorem vertexOf_facePerm (M : RibbonGraph.{u}) (d : M.D) :
    M.vertexOf (M.facePerm d) = M.vertexOf (M.edgeRev d) := by
  rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, M.vertexOf_eq_vertexOf_iff]
  exact ⟨1, by simp⟩

private theorem faceOf_edgeRev_rot (M : RibbonGraph.{u}) (d : M.D) :
    M.faceOf (M.edgeRev (M.rot d)) = M.faceOf d := by
  have hfp : M.facePerm (M.edgeRev (M.rot d)) = d := by
    rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, M.edgeRev_apply_apply,
      Perm.inv_def, Equiv.symm_apply_apply]
  exact (M.faceOf_facePerm _).symm.trans (congrArg M.faceOf hfp)

private theorem potential_unique_of_isConnected {M : RibbonGraph.{u}} (hconn : M.IsConnected)
    (ω : M.D → ZMod 2 × ZMod 2) (r₀ : M.Vertex)
    {ψ₁ ψ₂ : M.Vertex → ZMod 2 × ZMod 2}
    (h1r : ψ₁ r₀ = ψ₂ r₀)
    (h1c : ∀ d : M.D, ψ₁ (M.vertexOf (M.edgeRev d)) + ψ₁ (M.vertexOf d) = ω d)
    (h2c : ∀ d : M.D, ψ₂ (M.vertexOf (M.edgeRev d)) + ψ₂ (M.vertexOf d) = ω d) :
    ψ₁ = ψ₂ := by
  obtain ⟨d₀, hd₀⟩ := M.vertexOf_surjective r₀
  let δ : M.Vertex → ZMod 2 × ZMod 2 := fun v ↦ ψ₁ v + ψ₂ v
  have hδ_rev : ∀ d : M.D, δ (M.vertexOf (M.edgeRev d)) = δ (M.vertexOf d) := fun d ↦ by
    have hsum : δ (M.vertexOf (M.edgeRev d)) + δ (M.vertexOf d) = 0 := by
      calc δ (M.vertexOf (M.edgeRev d)) + δ (M.vertexOf d)
          = (ψ₁ (M.vertexOf (M.edgeRev d)) + ψ₁ (M.vertexOf d)) +
              (ψ₂ (M.vertexOf (M.edgeRev d)) + ψ₂ (M.vertexOf d)) := by
            dsimp only [δ]; exact add_add_add_comm _ _ _ _
        _ = ω d + ω d := by rw [h1c d, h2c d]
        _ = 0 := klein4OfFin3_add_self (ω d)
    exact (klein4_add_eq_zero_iff _ _).mp hsum
  let H : Subgroup (Perm M.D) :=
    { carrier := {σ | ∀ x : M.D, δ (M.vertexOf (σ x)) = δ (M.vertexOf x)}
      one_mem' := fun _ ↦ rfl
      mul_mem' := fun h₁ h₂ x ↦ (h₁ _).trans (h₂ x)
      inv_mem' := fun {σ} h x ↦ (h (σ⁻¹ x)).symm.trans (by
        rw [Perm.inv_def, Equiv.apply_symm_apply]) }
  have hle : M.monodromyGroup ≤ H := by
    rw [M.monodromyGroup_def, Subgroup.closure_le]
    intro ρ hρ x
    rcases hρ with rfl | rfl
    · rw [M.vertexOf_rot]
    · exact hδ_rev x
  funext v
  obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
  obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hconn).2.exists_smul_eq d₀ d
  have hg' : (g : Perm M.D) d₀ = d := hg
  have hconst : δ (M.vertexOf d) = δ r₀ := by
    rw [← hd₀, ← hg']
    exact hle g.2 d₀
  have hzero : δ r₀ = 0 := by
    dsimp only [δ]; rw [h1r, klein4OfFin3_add_self]
  exact (klein4_add_eq_zero_iff _ _).mp (hconst.trans hzero)

private theorem sum_faceFiber_eq_sum_faceCycle {M : RibbonGraph.{u}}
    {G : Type*} [AddCommMonoid G] (d₀ : M.D) (g : M.D → G) :
    (∑ d ∈ Finset.univ.filter (fun d : M.D ↦ M.faceOf d = M.faceOf d₀), g d) =
      ∑ i : Fin (M.faceDegree (M.faceOf d₀)), g (M.faceCycleEquiv d₀ i).1 := by
  let e : Fin (M.faceDegree (M.faceOf d₀)) ≃
      ↥(Finset.univ.filter (fun d : M.D ↦ M.faceOf d = M.faceOf d₀)) :=
    (M.faceCycleEquiv d₀).trans
      { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_coe_sort (Finset.univ.filter (fun d : M.D ↦ M.faceOf d = M.faceOf d₀))]
  exact (Equiv.sum_comp e (fun x ↦ g x.1)).symm

private theorem telescoping_faceCycle_sum {M : RibbonGraph.{u}} (d₀ : M.D)
    (ψ : M.Vertex → ZMod 2 × ZMod 2) :
    (∑ i : Fin (M.faceDegree (M.faceOf d₀)),
      (ψ (M.vertexOf (M.edgeRev (M.faceCycleEquiv d₀ i).1)) +
        ψ (M.vertexOf (M.faceCycleEquiv d₀ i).1))) = 0 := by
  let L := M.faceDegree (M.faceOf d₀)
  have hstep : ∀ i : Fin L,
      ψ (M.vertexOf (M.edgeRev (M.faceCycleEquiv d₀ i).1)) =
        ψ (M.vertexOf (M.faceCycleEquiv d₀ (i + 1)).1) := fun i ↦ by
    rw [M.faceCycleEquiv_add_one d₀ i, vertexOf_facePerm M]
  calc
    (∑ i : Fin L,
        (ψ (M.vertexOf (M.edgeRev (M.faceCycleEquiv d₀ i).1)) +
          ψ (M.vertexOf (M.faceCycleEquiv d₀ i).1)))
      = (∑ i : Fin L, ψ (M.vertexOf (M.faceCycleEquiv d₀ (i + 1)).1)) +
          (∑ i : Fin L, ψ (M.vertexOf (M.faceCycleEquiv d₀ i).1)) := by
        simp_rw [hstep]; exact Finset.sum_add_distrib
    _ = (∑ i : Fin L, ψ (M.vertexOf (M.faceCycleEquiv d₀ i).1)) +
          (∑ i : Fin L, ψ (M.vertexOf (M.faceCycleEquiv d₀ i).1)) := by
        congr 1
        exact Equiv.sum_comp (Equiv.addRight (1 : Fin L))
          (fun i : Fin L ↦ ψ (M.vertexOf (M.faceCycleEquiv d₀ i).1))
    _ = 0 := klein4OfFin3_add_self _

private theorem exists_distinct_face_edge_of_two_le_faceCount {M : RibbonGraph.{u}}
    (hconn : M.IsConnected) (hF : 2 ≤ M.faceCount) :
    ∃ d : M.D, M.faceOf d ≠ M.faceOf (M.edgeRev d) := by
  by_contra hall
  push Not at hall
  let H : Subgroup (Perm M.D) :=
    { carrier := {σ | ∀ x : M.D, M.faceOf (σ x) = M.faceOf x}
      one_mem' := fun _ ↦ rfl
      mul_mem' := fun h₁ h₂ x ↦ (h₁ _).trans (h₂ x)
      inv_mem' := fun {σ} h x ↦ (h (σ⁻¹ x)).symm.trans (by
        rw [Perm.inv_def, Equiv.apply_symm_apply]) }
  have hle : M.monodromyGroup ≤ H := by
    rw [M.monodromyGroup_def, Subgroup.closure_le]
    intro ρ hρ x
    rcases hρ with rfl | rfl
    · exact (hall (M.rot x)).trans (faceOf_edgeRev_rot M x)
    · exact (hall x).symm
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp hconn).1
  have hcard1 : M.faceCount = 1 := by
    rw [M.faceCount_def, Fintype.card_eq_one_iff]
    refine ⟨M.faceOf d₀, fun f ↦ ?_⟩
    obtain ⟨d, rfl⟩ := M.faceOf_surjective f
    obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hconn).2.exists_smul_eq d₀ d
    have hg' : (g : Perm M.D) d₀ = d := hg
    exact hg' ▸ hle g.2 d₀
  omega

private theorem leaf_vertex_exists_of_bridge_tree {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hF1 : M.faceCount = 1) (r₀ : M.Vertex) :
    ∃ v₁ : M.Vertex, v₁ ≠ r₀ ∧ M.vertexDegree v₁ = 1 := by
  have hχ : M.eulerChar = 2 := (M.isPlanar_iff_eulerChar_eq_two.mp hplan).2
  have hV : M.vertexCount = M.edgeCount + 1 := by
    rw [M.eulerChar_def, hF1] at hχ; omega
  let L₁ : Finset M.Vertex := Finset.univ.filter fun v ↦ M.vertexDegree v = 1
  have hsum := M.sum_vertexDegree_eq_two_mul_edgeCount
  have hpart :
      ∑ v : M.Vertex, M.vertexDegree v =
        (∑ v ∈ L₁, M.vertexDegree v) + (∑ v ∈ L₁ᶜ, M.vertexDegree v) :=
    (Finset.sum_add_sum_compl L₁ M.vertexDegree).symm
  have hL1_sum : ∑ v ∈ L₁, M.vertexDegree v = L₁.card := by
    rw [Finset.sum_congr rfl (fun v hv ↦ (Finset.mem_filter.mp hv).2),
      Finset.sum_const, smul_eq_mul, mul_one]
  have hcompl_lb : 2 * L₁ᶜ.card ≤ ∑ v ∈ L₁ᶜ, M.vertexDegree v := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have h1 := M.one_le_vertexDegree v
    have hne : M.vertexDegree v ≠ 1 := fun h ↦
      Finset.mem_compl.mp hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    omega
  have hcard_split : L₁.card + L₁ᶜ.card = M.vertexCount := by
    rw [Finset.card_add_card_compl, M.vertexCount_def]
  have hL1_ge : 2 ≤ L₁.card := by omega
  have h1lt : 1 < L₁.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
  by_cases ha₀ : a = r₀
  · exact ⟨b, fun hb₀ ↦ hab (ha₀.trans hb₀.symm), (Finset.mem_filter.mp hb).2⟩
  · exact ⟨a, ha₀, (Finset.mem_filter.mp ha).2⟩

private theorem deleteEdge_facePerm_eq_on_ne {M : RibbonGraph.{u}} (d₀ : M.D)
    (x : (M.deleteEdge d₀).D) (hx : M.facePerm x.1 ≠ d₀ ∧ M.facePerm x.1 ≠ M.edgeRev d₀) :
    ((M.deleteEdge d₀).facePerm x).1 = M.facePerm x.1 := by
  have h1 : ((M.deleteEdge d₀).facePerm x).1 =
      skipStep (M.facePerm * Equiv.swap d₀ (M.edgeRev d₀)) d₀ (M.edgeRev d₀) x.1 :=
    congrArg (fun σ : Perm (M.DeleteDart d₀) ↦ (σ x).1) (M.facePerm_deleteEdge d₀)
  have h2 : (M.facePerm * Equiv.swap d₀ (M.edgeRev d₀)) x.1 = M.facePerm x.1 := by
    rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne x.2.1 x.2.2]
  rw [h1, skipStep_def]
  simp [h2, hx.1, hx.2]

private theorem sameCycle_facePerm_swap_of_sameFace {M : RibbonGraph.{u}} (d₀ : M.D)
    (hface : M.faceOf d₀ ≠ M.faceOf (M.edgeRev d₀)) :
    let φs : Perm M.D := M.facePerm * Equiv.swap d₀ (M.edgeRev d₀)
    ∀ a b : M.D, φs.SameCycle a b ↔
      M.faceOf a = M.faceOf b ∨
        ((M.faceOf a = M.faceOf d₀ ∨ M.faceOf a = M.faceOf (M.edgeRev d₀)) ∧
          (M.faceOf b = M.faceOf d₀ ∨ M.faceOf b = M.faceOf (M.edgeRev d₀))) := by
  intro φs
  have hsame_of_face : ∀ {x y : M.D}, M.faceOf x = M.faceOf y → φs.SameCycle x y := by
    intro x y hxy
    have hstep_gen : ∀ u : M.D, M.faceOf u = M.faceOf d₀ → φs.SameCycle u d₀ := by
      intro u hu
      obtain ⟨n, -, hn⟩ := (M.faceOf_eq_faceOf_iff.mp hu).exists_pos_pow_eq_of_mem_periodicPts
        (M.facePerm.injective.mem_periodicPts u)
      induction n using Nat.strong_induction_on generalizing u with
      | _ n ih =>
        cases n with
        | zero => simp only [pow_zero, Perm.one_apply] at hn; subst hn; exact SameCycle.refl _ _
        | succ k =>
          by_cases hu_d0 : u = d₀
          · subst hu_d0; exact SameCycle.refl _ _
          · have hu_d0' : u ≠ M.edgeRev d₀ := fun h ↦ hface (hu.symm.trans (congrArg M.faceOf h))
            have hφs_u : φs u = M.facePerm u := by
              dsimp only [φs]; rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hu_d0 hu_d0']
            have hrec := ih k (Nat.lt_succ_self k) (M.facePerm u)
              ((M.faceOf_facePerm u).trans hu) (by simpa [pow_succ, Perm.mul_apply] using hn)
            exact SameCycle.trans ⟨1, by simpa using hφs_u⟩ hrec
    have hstep_gen' : ∀ u : M.D, M.faceOf u = M.faceOf (M.edgeRev d₀) →
        φs.SameCycle u (M.edgeRev d₀) := by
      intro u hu
      obtain ⟨n, -, hn⟩ := (M.faceOf_eq_faceOf_iff.mp hu).exists_pos_pow_eq_of_mem_periodicPts
        (M.facePerm.injective.mem_periodicPts u)
      induction n using Nat.strong_induction_on generalizing u with
      | _ n ih =>
        cases n with
        | zero => simp only [pow_zero, Perm.one_apply] at hn; subst hn; exact SameCycle.refl _ _
        | succ k =>
          by_cases hu_d0' : u = M.edgeRev d₀
          · subst hu_d0'; exact SameCycle.refl _ _
          · have hu_d0 : u ≠ d₀ := fun h ↦ hface ((congrArg M.faceOf h).symm.trans hu)
            have hφs_u : φs u = M.facePerm u := by
              dsimp only [φs]; rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hu_d0 hu_d0']
            have hrec := ih k (Nat.lt_succ_self k) (M.facePerm u)
              ((M.faceOf_facePerm u).trans hu) (by simpa [pow_succ, Perm.mul_apply] using hn)
            exact SameCycle.trans ⟨1, by simpa using hφs_u⟩ hrec
    by_cases hfx : M.faceOf x = M.faceOf d₀
    · exact (hstep_gen x hfx).trans (hstep_gen y (hxy.symm.trans hfx)).symm
    · by_cases hfx' : M.faceOf x = M.faceOf (M.edgeRev d₀)
      · exact (hstep_gen' x hfx').trans (hstep_gen' y (hxy.symm.trans hfx')).symm
      · obtain ⟨n, -, hn⟩ := (M.faceOf_eq_faceOf_iff.mp hxy).exists_pos_pow_eq_of_mem_periodicPts
          (M.facePerm.injective.mem_periodicPts x)
        have hpow : ∀ k : ℕ, (φs ^ k) x = (M.facePerm ^ k) x := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [pow_succ', Perm.mul_apply, ih]
            have hfk : M.faceOf ((M.facePerm ^ k) x) = M.faceOf x :=
              (M.faceOf_eq_faceOf_iff.mpr ⟨(k : ℤ), rfl⟩).symm
            have h1 : (M.facePerm ^ k) x ≠ d₀ := fun h ↦ hfx (hfk.symm.trans (congrArg M.faceOf h))
            have h2 : (M.facePerm ^ k) x ≠ M.edgeRev d₀ :=
              fun h ↦ hfx' (hfk.symm.trans (congrArg M.faceOf h))
            dsimp only [φs]
            rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, ← Perm.mul_apply, ← pow_succ']
        exact ⟨(n : ℤ), by rw [zpow_natCast, hpow n, hn]⟩
  have hmerge_dd' : φs.SameCycle d₀ (M.edgeRev d₀) := by
    have h1 : φs d₀ = M.facePerm (M.edgeRev d₀) := by
      dsimp only [φs]; rw [Perm.mul_apply, Equiv.swap_apply_left]
    have hsc1 : φs.SameCycle d₀ (M.facePerm (M.edgeRev d₀)) :=
      ⟨1, by simpa using h1⟩
    have hsc2 : φs.SameCycle (M.facePerm (M.edgeRev d₀)) (M.edgeRev d₀) :=
      hsame_of_face (M.faceOf_facePerm _)
    exact hsc1.trans hsc2
  let P (u v : M.D) : Prop :=
    M.faceOf u = M.faceOf v ∨
      ((M.faceOf u = M.faceOf d₀ ∨ M.faceOf u = M.faceOf (M.edgeRev d₀)) ∧
        (M.faceOf v = M.faceOf d₀ ∨ M.faceOf v = M.faceOf (M.edgeRev d₀)))
  have hP_step : ∀ u : M.D, P u (φs u) := fun u ↦ by
    dsimp only [P, φs]
    rw [Perm.mul_apply]
    by_cases h1 : u = d₀
    · subst h1; rw [Equiv.swap_apply_left, M.faceOf_facePerm]
      exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
    · by_cases h2 : u = M.edgeRev d₀
      · subst h2; rw [Equiv.swap_apply_right, M.faceOf_facePerm]
        exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, M.faceOf_facePerm]; exact Or.inl rfl
  have hP_symm : ∀ {u v : M.D}, P u v → P v u := fun h ↦ by
    rcases h with h | ⟨hu, hv⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hv, hu⟩
  have hP_trans : ∀ {u v w : M.D}, P u v → P v w → P u w := fun huv hvw ↦ by
    rcases huv with huv | ⟨hu, hv⟩
    · rcases hvw with hvw | ⟨hv, hw⟩
      · exact Or.inl (huv.trans hvw)
      · exact Or.inr ⟨huv ▸ hv, hw⟩
    · rcases hvw with hvw | ⟨_, hw⟩
      · exact Or.inr ⟨hu, hvw ▸ hv⟩
      · exact Or.inr ⟨hu, hw⟩
  intro a b
  constructor
  · rintro ⟨m, rfl⟩
    induction m using Int.induction_on with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
      exact hP_trans ih (hP_step _)
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one, Perm.mul_apply]
      have hback := hP_step (φs⁻¹ ((φs ^ (-k : ℤ)) a))
      rw [Perm.inv_def, Equiv.apply_symm_apply] at hback
      exact hP_trans ih (hP_symm hback)
  · rintro (h | ⟨ha, hb⟩)
    · exact hsame_of_face h
    · have hbridge : ∀ u : M.D,
          M.faceOf u = M.faceOf d₀ ∨ M.faceOf u = M.faceOf (M.edgeRev d₀) →
            φs.SameCycle u d₀ := fun u hu ↦ by
        rcases hu with hu | hu
        · exact hsame_of_face hu
        · exact (hsame_of_face hu).trans hmerge_dd'.symm
      exact (hbridge a ha).trans (hbridge b hb).symm

private theorem vertexEquiv_deleteEdge_of_not_leaf {M : RibbonGraph.{u}} (hconn : M.IsConnected)
    (hE : 2 ≤ M.edgeCount) {d₀ : M.D}
    (hnd : M.rot d₀ ≠ d₀) (hnd' : M.rot (M.edgeRev d₀) ≠ M.edgeRev d₀) :
    ∃ eV : (M.deleteEdge d₀).Vertex ≃ M.Vertex,
      ∀ x : (M.deleteEdge d₀).D, eV ((M.deleteEdge d₀).vertexOf x) = M.vertexOf x.1 := by
  have hrel (x y : (M.deleteEdge d₀).D) :
      (M.deleteEdge d₀).vertexOf x = (M.deleteEdge d₀).vertexOf y ↔
        M.vertexOf x.1 = M.vertexOf y.1 := by
    rw [(M.deleteEdge d₀).vertexOf_eq_vertexOf_iff, M.vertexOf_eq_vertexOf_iff]
    exact sameCycle_skipPerm_iff M.rot d₀ (M.edgeRev d₀) x y
  let incl : (M.deleteEdge d₀).Vertex → M.Vertex :=
    Quotient.lift (fun x ↦ M.vertexOf x.1) fun x y h ↦
      M.vertexOf_eq_vertexOf_iff.mpr ((sameCycle_skipPerm_iff M.rot d₀ (M.edgeRev d₀) x y).mp h)
  have hinj : Function.Injective incl := fun u v huv ↦ by
    obtain ⟨x, rfl⟩ := (M.deleteEdge d₀).vertexOf_surjective u
    obtain ⟨y, rfl⟩ := (M.deleteEdge d₀).vertexOf_surjective v
    exact (hrel x y).mpr huv
  have hdrop0 := hconn.droppedCycles_eq_zero_of_not_leaf hE hnd hnd'
  have hnot2 : ¬ (M.rot d₀ = M.edgeRev d₀ ∧ M.rot (M.edgeRev d₀) = d₀) := fun h ↦ by
    have hdrop1 : droppedCycles M.rot d₀ (M.edgeRev d₀) = 1 := by
      rw [droppedCycles_def]; simp [h.1, h.2]
    omega
  have hex_at (u : M.D) (hu : u = d₀ ∨ u = M.edgeRev d₀) :
      ∃ x : (M.deleteEdge d₀).D, M.vertexOf x.1 = M.vertexOf u := by
    have hrot_ne : M.rot u ≠ u := hu.elim (fun h ↦ h ▸ hnd) (fun h ↦ h ▸ hnd')
    by_cases h1 : M.rot u ≠ d₀ ∧ M.rot u ≠ M.edgeRev d₀
    · refine ⟨⟨M.rot u, h1⟩, ?_⟩
      exact M.vertexOf_rot u
    · have h1' : M.rot u = d₀ ∨ M.rot u = M.edgeRev d₀ := by tauto
      have hstep2_ne : M.rot (M.rot u) ≠ d₀ ∧ M.rot (M.rot u) ≠ M.edgeRev d₀ := by
        rcases hu with h_eq | h_eq
        · rw [h_eq] at h1' ⊢
          have hru : M.rot d₀ = M.edgeRev d₀ := h1'.resolve_left hnd
          have hrr : M.rot (M.edgeRev d₀) ≠ d₀ := fun h ↦ hnot2 ⟨hru, h⟩
          rw [hru]
          exact ⟨hrr, hnd'⟩
        · rw [h_eq] at h1' ⊢
          have hru : M.rot (M.edgeRev d₀) = d₀ := h1'.resolve_right hnd'
          have hrr : M.rot d₀ ≠ M.edgeRev d₀ := fun h ↦ hnot2 ⟨h, hru⟩
          rw [hru]
          exact ⟨hnd, hrr⟩
      refine ⟨⟨M.rot (M.rot u), hstep2_ne⟩, ?_⟩
      exact (M.vertexOf_rot _).trans (M.vertexOf_rot _)
  have hsurj : Function.Surjective incl := fun v ↦ by
    obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
    by_cases h1 : d = d₀
    · obtain ⟨x, hx⟩ := hex_at d (Or.inl h1)
      exact ⟨(M.deleteEdge d₀).vertexOf x, hx⟩
    · by_cases h2 : d = M.edgeRev d₀
      · obtain ⟨x, hx⟩ := hex_at d (Or.inr h2)
        exact ⟨(M.deleteEdge d₀).vertexOf x, hx⟩
      · exact ⟨(M.deleteEdge d₀).vertexOf ⟨d, h1, h2⟩, rfl⟩
  exact ⟨Equiv.ofBijective incl ⟨hinj, hsurj⟩, fun _ ↦ rfl⟩

private theorem sum_filter_faceOf_deleteEdge_eq_of_distinct {M : RibbonGraph.{u}}
    (d₀ : M.D) (hface : M.faceOf d₀ ≠ M.faceOf (M.edgeRev d₀))
    (ω : M.D → ZMod 2 × ZMod 2) (hsym : IsEdgeSymmetric M ω)
    (hcirc : HasZeroFaceCirculation M ω) :
    HasZeroFaceCirculation (M.deleteEdge d₀) (fun x ↦ ω x.1) := by
  rw [hasZeroFaceCirculation_iff (M.deleteEdge d₀)]
  intro f
  obtain ⟨x, rfl⟩ := (M.deleteEdge d₀).faceOf_surjective f
  have hrel (y : (M.deleteEdge d₀).D) :
      (M.deleteEdge d₀).faceOf y = (M.deleteEdge d₀).faceOf x ↔
        M.faceOf y.1 = M.faceOf x.1 ∨
          ((M.faceOf y.1 = M.faceOf d₀ ∨ M.faceOf y.1 = M.faceOf (M.edgeRev d₀)) ∧
            (M.faceOf x.1 = M.faceOf d₀ ∨ M.faceOf x.1 = M.faceOf (M.edgeRev d₀))) := by
    rw [(M.deleteEdge d₀).faceOf_eq_faceOf_iff, M.facePerm_deleteEdge d₀]
    refine (sameCycle_skipPerm_iff _ _ _
      (y : M.DeleteDart d₀) (x : M.DeleteDart d₀)).trans ?_
    exact sameCycle_facePerm_swap_of_sameFace d₀ hface y.1 x.1
  by_cases hmerged : M.faceOf x.1 = M.faceOf d₀ ∨ M.faceOf x.1 = M.faceOf (M.edgeRev d₀)
  · have hfilt : Finset.univ.filter (fun y : (M.deleteEdge d₀).D ↦
        (M.deleteEdge d₀).faceOf y = (M.deleteEdge d₀).faceOf x) =
        Finset.univ.filter (fun y : (M.deleteEdge d₀).D ↦
          M.faceOf y.1 = M.faceOf d₀ ∨ M.faceOf y.1 = M.faceOf (M.edgeRev d₀)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrel y]
      constructor
      · rintro (hy | ⟨hy, _⟩)
        · exact hy ▸ hmerged
        · exact hy
      · intro hy; exact Or.inr ⟨hy, hmerged⟩
    let S₁ : Finset M.D := Finset.univ.filter fun z : M.D ↦ M.faceOf z = M.faceOf d₀
    let S₂ : Finset M.D := Finset.univ.filter fun z : M.D ↦ M.faceOf z = M.faceOf (M.edgeRev d₀)
    have hdisj : Disjoint S₁ S₂ :=
      Finset.disjoint_filter.mpr fun z _ h1 h2 ↦ hface (h1.symm.trans h2)
    have hd0_mem : d₀ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hd0'_mem : M.edgeRev d₀ ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hsum_map :
        (∑ y ∈ Finset.univ.filter (fun y : (M.deleteEdge d₀).D ↦
            M.faceOf y.1 = M.faceOf d₀ ∨ M.faceOf y.1 = M.faceOf (M.edgeRev d₀)), ω y.1) =
          (∑ z ∈ S₁.erase d₀, ω z) + (∑ z ∈ S₂.erase (M.edgeRev d₀), ω z) := by
      have hdisj' : Disjoint (S₁.erase d₀) (S₂.erase (M.edgeRev d₀)) :=
        hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      rw [← Finset.sum_union hdisj']
      refine Finset.sum_bij (fun y _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
      · intro y hy
        rw [Finset.mem_filter] at hy
        rw [Finset.mem_union, Finset.mem_erase, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_filter]
        rcases hy.2 with hy1 | hy2
        · exact Or.inl ⟨y.2.1, Finset.mem_univ _, hy1⟩
        · exact Or.inr ⟨y.2.2, Finset.mem_univ _, hy2⟩
      · intro z hz
        rw [Finset.mem_union, Finset.mem_erase, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_filter] at hz
        rcases hz with ⟨hz1, _, hfz⟩ | ⟨hz2, _, hfz⟩
        · have hz2 : z ≠ M.edgeRev d₀ := fun h ↦ hface (hfz.symm.trans (congrArg M.faceOf h))
          exact ⟨⟨z, hz1, hz2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hfz⟩, rfl⟩
        · have hz1 : z ≠ d₀ := fun h ↦ hface ((congrArg M.faceOf h).symm.trans hfz)
          exact ⟨⟨z, hz1, hz2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hfz⟩, rfl⟩
    have hS1_sum : (∑ z ∈ S₁, ω z) = 0 := (hasZeroFaceCirculation_iff M ω).mp hcirc (M.faceOf d₀)
    have hS2_sum : (∑ z ∈ S₂, ω z) = 0 :=
      (hasZeroFaceCirculation_iff M ω).mp hcirc (M.faceOf (M.edgeRev d₀))
    have hS1_split : ω d₀ + ∑ z ∈ S₁.erase d₀, ω z = 0 := by
      rw [Finset.add_sum_erase S₁ ω hd0_mem]; exact hS1_sum
    have hS2_split : ω (M.edgeRev d₀) + ∑ z ∈ S₂.erase (M.edgeRev d₀), ω z = 0 := by
      rw [Finset.add_sum_erase S₂ ω hd0'_mem]; exact hS2_sum
    rw [hfilt, hsum_map]
    have h1 : (∑ z ∈ S₁.erase d₀, ω z) = ω d₀ := (klein4_add_eq_zero_iff _ _).mp hS1_split |>.symm
    have h2 : (∑ z ∈ S₂.erase (M.edgeRev d₀), ω z) = ω (M.edgeRev d₀) :=
      (klein4_add_eq_zero_iff _ _).mp hS2_split |>.symm
    rw [h1, h2, hsym d₀, klein4OfFin3_add_self]
  · have hfilt : Finset.univ.filter (fun y : (M.deleteEdge d₀).D ↦
        (M.deleteEdge d₀).faceOf y = (M.deleteEdge d₀).faceOf x) =
        Finset.univ.filter (fun y : (M.deleteEdge d₀).D ↦ M.faceOf y.1 = M.faceOf x.1) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrel y]
      exact ⟨fun h ↦ h.elim id fun ⟨_, hx⟩ ↦ absurd hx hmerged, Or.inl⟩
    rw [hfilt]
    have hbij :
        (∑ y ∈ Finset.univ.filter (fun y : (M.deleteEdge d₀).D ↦ M.faceOf y.1 = M.faceOf x.1),
            ω y.1) =
          ∑ z ∈ Finset.univ.filter (fun z : M.D ↦ M.faceOf z = M.faceOf x.1), ω z := by
      refine Finset.sum_bij (fun y _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
      · intro y hy
        rw [Finset.mem_filter] at hy ⊢; exact ⟨Finset.mem_univ _, hy.2⟩
      · intro z hz
        rw [Finset.mem_filter] at hz
        have hz1 : z ≠ d₀ := fun h ↦ hmerged (Or.inl (hz.2.symm.trans (congrArg M.faceOf h)))
        have hz2 : z ≠ M.edgeRev d₀ :=
          fun h ↦ hmerged (Or.inr (hz.2.symm.trans (congrArg M.faceOf h)))
        exact ⟨⟨z, hz1, hz2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.2⟩, rfl⟩
    rw [hbij]
    exact (hasZeroFaceCirculation_iff M ω).mp hcirc (M.faceOf x.1)

private theorem vertexEquiv_deleteEdge_of_leaf {M : RibbonGraph.{u}} (hconn : M.IsConnected)
    (hE : 2 ≤ M.edgeCount) {d₀ : M.D} (hrot_d0 : M.rot d₀ = d₀) :
    M.rot (M.edgeRev d₀) ≠ M.edgeRev d₀ ∧
      ∃ eV : (M.deleteEdge d₀).Vertex ≃ {v : M.Vertex // v ≠ M.vertexOf d₀},
        ∀ x : (M.deleteEdge d₀).D, (eV ((M.deleteEdge d₀).vertexOf x)).1 = M.vertexOf x.1 := by
  have hnd' : M.rot (M.edgeRev d₀) ≠ M.edgeRev d₀ := fun hd' ↦ by
    let H : Subgroup (Perm M.D) :=
      { carrier := {σ | ∀ z : M.D, (z = d₀ ∨ z = M.edgeRev d₀) ↔
          (σ z = d₀ ∨ σ z = M.edgeRev d₀)}
        one_mem' := fun _ ↦ Iff.rfl
        mul_mem' := fun h₁ h₂ z ↦ (h₂ z).trans (h₁ _)
        inv_mem' := fun {σ} h z ↦ by
          have hz := (h (σ⁻¹ z)).symm; rwa [Perm.inv_def, Equiv.apply_symm_apply] at hz }
    have hle : M.monodromyGroup ≤ H := by
      rw [M.monodromyGroup_def, Subgroup.closure_le]
      intro ρ hρ z
      rcases hρ with rfl | rfl
      · exact ⟨fun hz ↦ hz.elim (fun h ↦ Or.inl (h ▸ hrot_d0)) (fun h ↦ Or.inr (h ▸ hd')),
          fun hz ↦ hz.elim (fun h ↦ Or.inl (M.rot.injective (h.trans hrot_d0.symm)))
            (fun h ↦ Or.inr (M.rot.injective (h.trans hd'.symm)))⟩
      · exact ⟨fun hz ↦ hz.elim (fun h ↦ Or.inr (by rw [h]))
            (fun h ↦ Or.inl (by rw [h, M.edgeRev_apply_apply])),
          fun hz ↦ hz.elim
            (fun h ↦ Or.inr (M.edgeRev.injective (h.trans (M.edgeRev_apply_apply d₀).symm)))
            (fun h ↦ Or.inl (M.edgeRev.injective h))⟩
    have hpos : 0 < Fintype.card (M.DeleteDart d₀) := by
      have h1 := M.two_mul_edgeCount
      have h2 := M.card_deleteDart_add_two d₀
      omega
    obtain ⟨y⟩ := Fintype.card_pos_iff.mp hpos
    obtain ⟨g, hg⟩ := (M.isConnected_iff.mp hconn).2.exists_smul_eq d₀ y.1
    have hg' : (g : Perm M.D) d₀ = y.1 := hg
    exact ((hle g.2 d₀).mp (Or.inl rfl)).elim (fun h ↦ y.2.1 (hg'.symm.trans h))
      (fun h ↦ y.2.2 (hg'.symm.trans h))
  have hne_end : ∀ x : (M.deleteEdge d₀).D, M.vertexOf x.1 ≠ M.vertexOf d₀ := fun x h ↦ by
    obtain ⟨k, hk⟩ := M.vertexOf_eq_vertexOf_iff.mp h.symm
    have hfix : ∀ m : ℤ, (M.rot ^ m) d₀ = d₀ := fun m ↦ by
      induction m using Int.induction_on with
      | zero => rfl
      | succ k ih => rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, ih, hrot_d0]
      | pred k ih =>
        rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one, Perm.mul_apply, ih,
          Perm.inv_def, Equiv.symm_apply_eq]; exact hrot_d0.symm
    exact x.2.1 (hk.symm.trans (hfix k))
  let incl : (M.deleteEdge d₀).Vertex → {v : M.Vertex // v ≠ M.vertexOf d₀} :=
    Quotient.lift (fun x ↦ ⟨M.vertexOf x.1, hne_end x⟩) fun x y h ↦
      Subtype.ext (M.vertexOf_eq_vertexOf_iff.mpr
        ((sameCycle_skipPerm_iff M.rot d₀ (M.edgeRev d₀) x y).mp h))
  have hinj : Function.Injective incl := fun u v huv ↦ by
    obtain ⟨x, rfl⟩ := (M.deleteEdge d₀).vertexOf_surjective u
    obtain ⟨y, rfl⟩ := (M.deleteEdge d₀).vertexOf_surjective v
    exact (M.deleteEdge d₀).vertexOf_eq_vertexOf_iff.mpr
      ((sameCycle_skipPerm_iff M.rot d₀ (M.edgeRev d₀) x y).mpr
        (M.vertexOf_eq_vertexOf_iff.mp (congrArg Subtype.val huv)))
  have hsurj : Function.Surjective incl := fun ⟨v, hv⟩ ↦ by
    obtain ⟨d, rfl⟩ := M.vertexOf_surjective v
    have h1 : d ≠ d₀ := fun h ↦ hv (congrArg M.vertexOf h)
    by_cases h2 : d = M.edgeRev d₀
    · subst h2
      have hne_d0 : M.rot (M.edgeRev d₀) ≠ d₀ := fun h ↦
        hv (M.vertexOf_rot (M.edgeRev d₀) |>.symm.trans (congrArg M.vertexOf h))
      exact ⟨(M.deleteEdge d₀).vertexOf ⟨M.rot (M.edgeRev d₀), hne_d0, hnd'⟩,
        Subtype.ext (M.vertexOf_rot (M.edgeRev d₀))⟩
    · exact ⟨(M.deleteEdge d₀).vertexOf ⟨d, h1, h2⟩, rfl⟩
  exact ⟨hnd', Equiv.ofBijective incl ⟨hinj, hsurj⟩, fun _ ↦ rfl⟩

private theorem sum_filter_faceOf_deleteEdge_eq_of_leaf {M : RibbonGraph.{u}}
    {d₀ : M.D} (hrot_d0 : M.rot d₀ = d₀) (hnd' : M.rot (M.edgeRev d₀) ≠ M.edgeRev d₀)
    (hF1 : M.faceCount = 1) (ω : M.D → ZMod 2 × ZMod 2)
    (hsym : IsEdgeSymmetric M ω) (hcirc : HasZeroFaceCirculation M ω) :
    HasZeroFaceCirculation (M.deleteEdge d₀) (fun x ↦ ω x.1) := by
  have hF' : (M.deleteEdge d₀).faceCount = 1 :=
    (M.vertexCount_and_faceCount_deleteEdge_of_leaf hrot_d0 hnd').2.trans hF1
  rw [hasZeroFaceCirculation_iff (M.deleteEdge d₀)]
  intro f
  have hfilt' : Finset.univ.filter (fun x : (M.deleteEdge d₀).D ↦
      (M.deleteEdge d₀).faceOf x = f) = Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hcard1 : Fintype.card (M.deleteEdge d₀).Face = 1 := by
      rw [← (M.deleteEdge d₀).faceCount_def, hF']
    have hsub : Subsingleton (M.deleteEdge d₀).Face :=
      Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    exact Subsingleton.elim _ _
  have hfilt : Finset.univ.filter (fun z : M.D ↦ M.faceOf z = M.faceOf d₀) = Finset.univ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hcard1 : Fintype.card M.Face = 1 := by rw [← M.faceCount_def, hF1]
    have hsub : Subsingleton M.Face := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    exact Subsingleton.elim _ _
  have htot : (∑ z : M.D, ω z) = 0 := by
    have h := (hasZeroFaceCirculation_iff M ω).mp hcirc (M.faceOf d₀)
    rwa [hfilt] at h
  have hsplit :
      (∑ y : (M.deleteEdge d₀).D, ω y.1) + (ω d₀ + ω (M.edgeRev d₀)) = ∑ z : M.D, ω z := by
    have hsub :
        (∑ y : (M.deleteEdge d₀).D, ω y.1) =
          ∑ z ∈ (Finset.univ \ ({d₀, M.edgeRev d₀} : Finset M.D)), ω z := by
      refine Finset.sum_bij (fun y _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
      · intro y _
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨Finset.mem_univ _, fun h ↦ h.elim y.2.1 y.2.2⟩
      · intro z hz
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        exact ⟨⟨z, hz.2.1, hz.2.2⟩, Finset.mem_univ _, rfl⟩
    have hpair : (∑ z ∈ ({d₀, M.edgeRev d₀} : Finset M.D), ω z) = ω d₀ + ω (M.edgeRev d₀) :=
      Finset.sum_pair (M.edgeRev_ne d₀).symm
    rw [hsub, ← hpair]
    exact Finset.sum_sdiff (Finset.subset_univ _)
  rw [hfilt']
  rw [htot, hsym d₀, klein4OfFin3_add_self, add_zero] at hsplit
  exact hsplit

private theorem potential_exists_of_edgeCount {m : ℕ} :
    ∀ {M : RibbonGraph.{u}}, M.edgeCount = m → M.IsPlanar →
      ∀ (ω : M.D → ZMod 2 × ZMod 2), IsEdgeSymmetric M ω → HasZeroFaceCirculation M ω →
        ∀ (r₀ : M.Vertex) (u₀ : ZMod 2 × ZMod 2),
          ∃ ψ : M.Vertex → ZMod 2 × ZMod 2,
            ψ r₀ = u₀ ∧ ∀ d : M.D, ψ (M.vertexOf (M.edgeRev d)) + ψ (M.vertexOf d) = ω d := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro M hm hplan ω hsym hcirc r₀ u₀
    have hconn : M.IsConnected := (M.isPlanar_iff.mp hplan).1
    have hχ : M.eulerChar = 2 := (M.isPlanar_iff_eulerChar_eq_two.mp hplan).2
    obtain ⟨d_any⟩ := (M.isConnected_iff.mp hconn).1
    have hm_pos : 1 ≤ m := by
      have h2 := M.two_mul_edgeCount
      have hpos : 0 < Fintype.card M.D := Fintype.card_pos_iff.mpr ⟨d_any⟩
      omega
    rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
    · -- Base case: `m = 1`, `card M.D = 2`.
      have hD2 : Fintype.card M.D = 2 := by rw [← M.two_mul_edgeCount, hm]
      have hV_pos : 1 ≤ M.vertexCount := by
        rw [M.vertexCount_def]; exact Fintype.card_pos_iff.mpr ⟨r₀⟩
      have hF_pos : 1 ≤ M.faceCount := by
        rw [M.faceCount_def]; exact Fintype.card_pos_iff.mpr ⟨M.faceOf d_any⟩
      have hV_le : M.vertexCount ≤ 2 := by
        rw [M.vertexCount_def, ← hD2]
        exact Fintype.card_le_of_surjective M.vertexOf M.vertexOf_surjective
      have hF_le : M.faceCount ≤ 2 := by
        rw [M.faceCount_def, ← hD2]
        exact Fintype.card_le_of_surjective M.faceOf M.faceOf_surjective
      rw [M.eulerChar_def, hm] at hχ
      rcases (by omega : (M.vertexCount = 1 ∧ M.faceCount = 2) ∨
          (M.vertexCount = 2 ∧ M.faceCount = 1)) with ⟨_, hF2⟩ | ⟨_, _⟩
      · -- `V = 1`, `F = 2`: both faces are singletons, so `ω ≡ 0`.
        have hall_face : ∀ d : M.D, M.faceDegree (M.faceOf d) = 1 := fun d ↦ by
          have hsum := M.sum_faceDegree_eq_two_mul_edgeCount
          rw [hm] at hsum
          have h1lt_F : 1 < Fintype.card M.Face := by rw [← M.faceCount_def, hF2]; decide
          obtain ⟨f₂, hf₂⟩ := Fintype.exists_ne_of_one_lt_card h1lt_F (M.faceOf d)
          have h1 := M.one_le_faceDegree (M.faceOf d)
          have h2 := M.one_le_faceDegree f₂
          have hle : M.faceDegree (M.faceOf d) + M.faceDegree f₂ ≤
              ∑ f : M.Face, M.faceDegree f := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (M.faceOf d))]
            have hle2 : M.faceDegree f₂ ≤
                ∑ f ∈ Finset.univ.erase (M.faceOf d), M.faceDegree f :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_erase.mpr ⟨hf₂, Finset.mem_univ _⟩)
            omega
          omega
        have hω0 : ∀ d : M.D, ω d = 0 := fun d ↦ by
          have hc := (hasZeroFaceCirculation_iff M ω).mp hcirc (M.faceOf d)
          have hfilt : Finset.univ.filter (fun x : M.D ↦ M.faceOf x = M.faceOf d) = {d} := by
            have hcard :
                (Finset.univ.filter (fun x : M.D ↦ M.faceOf x = M.faceOf d)).card = 1 := by
              rw [← M.faceDegree_def, hall_face d]
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
            have hd_mem : d ∈ ({z} : Finset M.D) := by
              rw [← hz]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            have hdz : d = z := Finset.mem_singleton.mp hd_mem
            rwa [← hdz] at hz
          rwa [hfilt, Finset.sum_singleton] at hc
        refine ⟨fun _ ↦ u₀, rfl, fun d ↦ ?_⟩
        rw [hω0 d, klein4OfFin3_add_self]
      · -- `V = 2`, `F = 1`.
        have hV_sub : ∀ d : M.D, M.vertexOf d ≠ M.vertexOf (M.edgeRev d) := fun d heq ↦ by
          have hsurj : ∀ v : M.Vertex, v = M.vertexOf d := fun v ↦ by
            obtain ⟨x, rfl⟩ := M.vertexOf_surjective v
            have hpair : ({d, M.edgeRev d} : Finset M.D) = Finset.univ :=
              Finset.eq_univ_of_card _ (by rw [Finset.card_pair (M.edgeRev_ne d).symm, hD2])
            have hx : x ∈ ({d, M.edgeRev d} : Finset M.D) := hpair ▸ Finset.mem_univ x
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · rfl
            · rw [Finset.mem_singleton.mp hx']; exact heq.symm
          have hcard1 : M.vertexCount = 1 := by
            rw [M.vertexCount_def, Fintype.card_eq_one_iff]
            exact ⟨M.vertexOf d, hsurj⟩
          omega
        obtain ⟨d_root, hd_root⟩ := M.vertexOf_surjective r₀
        refine ⟨fun v ↦ if v = r₀ then u₀ else u₀ + ω d_root, by simp, fun d ↦ ?_⟩
        have hpair : ({d_root, M.edgeRev d_root} : Finset M.D) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [Finset.card_pair (M.edgeRev_ne d_root).symm, hD2])
        have hd_mem : d ∈ ({d_root, M.edgeRev d_root} : Finset M.D) := hpair ▸ Finset.mem_univ d
        have hne_rev := hV_sub d_root
        rw [hd_root] at hne_rev
        rcases Finset.mem_insert.mp hd_mem with rfl | hd_mem'
        · dsimp only
          rw [hd_root, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_rev.symm)]
          simp only [↓reduceIte, add_right_comm, klein4OfFin3_add_self, zero_add]
        · dsimp only
          rw [Finset.mem_singleton.mp hd_mem', M.edgeRev_apply_apply, hd_root,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne_rev.symm), hsym d_root]
          simp only [↓reduceIte, ← add_assoc, klein4OfFin3_add_self, zero_add]
    · -- Inductive step `2 ≤ m`.
      by_cases hF2 : 2 ≤ M.faceCount
      · -- Case 1: there exists a non-bridge edge `M.faceOf d₀ ≠ M.faceOf (M.edgeRev d₀)`.
        obtain ⟨d₀, hface⟩ := exists_distinct_face_edge_of_two_le_faceCount hconn hF2
        have hm' : (M.deleteEdge d₀).edgeCount = m - 1 := by
          have h := M.edgeCount_deleteEdge_add_one d₀; omega
        have hplan' : (M.deleteEdge d₀).IsPlanar :=
          (hconn.isPlanar_deleteEdge_iff_of_faceOf_ne (hm ▸ hm2) hface).mpr hplan
        have hnd : M.rot d₀ ≠ d₀ := fun hd ↦ by
          have hfp : M.facePerm (M.edgeRev d₀) = d₀ := by
            rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply, M.edgeRev_apply_apply,
              Perm.inv_def, Equiv.symm_apply_eq]; exact hd.symm
          exact hface ((M.faceOf_facePerm _).symm.trans (congrArg M.faceOf hfp)).symm
        have hnd' : M.rot (M.edgeRev d₀) ≠ M.edgeRev d₀ := fun hd' ↦ by
          have hfp : M.facePerm d₀ = M.edgeRev d₀ := by
            rw [M.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply,
              Perm.inv_def, Equiv.symm_apply_eq]; exact hd'.symm
          exact hface ((M.faceOf_facePerm _).symm.trans (congrArg M.faceOf hfp))
        obtain ⟨eV, heV⟩ := vertexEquiv_deleteEdge_of_not_leaf hconn (hm ▸ hm2) hnd hnd'
        let ω' : (M.deleteEdge d₀).D → ZMod 2 × ZMod 2 := fun x ↦ ω x.1
        have hsym' : IsEdgeSymmetric (M.deleteEdge d₀) ω' := fun x ↦ by
          dsimp only [ω']; rw [M.deleteEdge_edgeRev_apply]; exact hsym x.1
        have hcirc' : HasZeroFaceCirculation (M.deleteEdge d₀) ω' :=
          sum_filter_faceOf_deleteEdge_eq_of_distinct d₀ hface ω hsym hcirc
        obtain ⟨ψ', hψ'r, hψ'c⟩ := ih (m - 1) (by omega) hm' hplan' ω' hsym' hcirc'
          (eV.symm r₀) u₀
        let ψ : M.Vertex → ZMod 2 × ZMod 2 := fun v ↦ ψ' (eV.symm v)
        have hψr : ψ r₀ = u₀ := hψ'r
        have hψ_surv : ∀ x : M.D, x ≠ d₀ → x ≠ M.edgeRev d₀ →
            ψ (M.vertexOf (M.edgeRev x)) + ψ (M.vertexOf x) = ω x := fun x h1 h2 ↦ by
          let xd : (M.deleteEdge d₀).D := ⟨x, h1, h2⟩
          have h := hψ'c xd
          have hv1 : (M.deleteEdge d₀).vertexOf ((M.deleteEdge d₀).edgeRev xd) =
              eV.symm (M.vertexOf (M.edgeRev x)) := by
            apply eV.injective
            rw [Equiv.apply_symm_apply, heV]
            exact congrArg M.vertexOf (M.deleteEdge_edgeRev_apply d₀ xd)
          have hv2 : (M.deleteEdge d₀).vertexOf xd = eV.symm (M.vertexOf x) := by
            apply eV.injective
            rw [Equiv.apply_symm_apply, heV]
          dsimp only [ψ, ω'] at h ⊢
          rw [hv1, hv2] at h
          exact h
        have hψ_d0 : ψ (M.vertexOf (M.edgeRev d₀)) + ψ (M.vertexOf d₀) = ω d₀ := by
          have htele := telescoping_faceCycle_sum d₀ ψ
          have hcirc_d0 : (∑ i : Fin (M.faceDegree (M.faceOf d₀)),
              ω (M.faceCycleEquiv d₀ i).1) = 0 := by
            rw [← sum_faceFiber_eq_sum_faceCycle d₀ ω]
            exact (hasZeroFaceCirculation_iff M ω).mp hcirc (M.faceOf d₀)
          have hsplit_tele :
              (ψ (M.vertexOf (M.edgeRev d₀)) + ψ (M.vertexOf d₀)) +
                ∑ i ∈ Finset.univ.erase (0 : Fin (M.faceDegree (M.faceOf d₀))),
                  (ψ (M.vertexOf (M.edgeRev (M.faceCycleEquiv d₀ i).1)) +
                    ψ (M.vertexOf (M.faceCycleEquiv d₀ i).1)) = 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (M.faceDegree (M.faceOf d₀))))]
              at htele
            simpa [M.faceCycleEquiv_apply_val] using htele
          have hsplit_ω :
              ω d₀ + ∑ i ∈ Finset.univ.erase (0 : Fin (M.faceDegree (M.faceOf d₀))),
                  ω (M.faceCycleEquiv d₀ i).1 = 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (M.faceDegree (M.faceOf d₀))))]
              at hcirc_d0
            simpa [M.faceCycleEquiv_apply_val] using hcirc_d0
          have hsum_eq :
              (∑ i ∈ Finset.univ.erase (0 : Fin (M.faceDegree (M.faceOf d₀))),
                  (ψ (M.vertexOf (M.edgeRev (M.faceCycleEquiv d₀ i).1)) +
                    ψ (M.vertexOf (M.faceCycleEquiv d₀ i).1))) =
                ∑ i ∈ Finset.univ.erase (0 : Fin (M.faceDegree (M.faceOf d₀))),
                  ω (M.faceCycleEquiv d₀ i).1 := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
            have hne_d0 : (M.faceCycleEquiv d₀ i).1 ≠ d₀ := fun h ↦ by
              have h0 : (M.faceCycleEquiv d₀ 0).1 = d₀ := by simp [M.faceCycleEquiv_apply_val]
              exact hi0 ((M.faceCycleEquiv d₀).injective (Subtype.ext (h.trans h0.symm)))
            have hne_d0' : (M.faceCycleEquiv d₀ i).1 ≠ M.edgeRev d₀ := fun h ↦ by
              have hf := (M.faceCycleEquiv d₀ i).2
              rw [h] at hf
              exact hface hf.symm
            exact hψ_surv _ hne_d0 hne_d0'
          rw [hsum_eq] at hsplit_tele
          have hcancel := hsplit_tele.trans hsplit_ω.symm
          exact klein4_add_right_cancel.mp hcancel
        refine ⟨ψ, hψr, fun d ↦ ?_⟩
        by_cases h1 : d = d₀
        · subst h1; exact hψ_d0
        · by_cases h2 : d = M.edgeRev d₀
          · subst h2; rw [M.edgeRev_apply_apply, add_comm, hsym d₀]; exact hψ_d0
          · exact hψ_surv d h1 h2
      · -- Case 2: `M.faceCount = 1` (bridge tree).
        have hF1 : M.faceCount = 1 := by
          have hF_pos : 1 ≤ M.faceCount := by
            rw [M.faceCount_def]; exact Fintype.card_pos_iff.mpr ⟨M.faceOf d_any⟩
          omega
        obtain ⟨v₁, hv₁_ne, hv₁_deg⟩ := leaf_vertex_exists_of_bridge_tree hplan hF1 r₀
        obtain ⟨d₀, hd₀⟩ := M.vertexOf_surjective v₁
        have hrot_d0 : M.rot d₀ = d₀ := by
          have h1 : M.vertexDegree (M.vertexOf d₀) = 1 := hd₀ ▸ hv₁_deg
          simpa [h1] using M.rot_pow_vertexDegree d₀
        obtain ⟨hnd', eV, heV⟩ := vertexEquiv_deleteEdge_of_leaf hconn (hm ▸ hm2) hrot_d0
        have hm' : (M.deleteEdge d₀).edgeCount = m - 1 := by
          have h := M.edgeCount_deleteEdge_add_one d₀; omega
        have hplan' : (M.deleteEdge d₀).IsPlanar :=
          hplan.isPlanar_deleteEdge_of_rot_eq (hm ▸ hm2) hrot_d0
        let ω' : (M.deleteEdge d₀).D → ZMod 2 × ZMod 2 := fun x ↦ ω x.1
        have hsym' : IsEdgeSymmetric (M.deleteEdge d₀) ω' := fun x ↦ by
          dsimp only [ω']; rw [M.deleteEdge_edgeRev_apply]; exact hsym x.1
        have hcirc' : HasZeroFaceCirculation (M.deleteEdge d₀) ω' :=
          sum_filter_faceOf_deleteEdge_eq_of_leaf hrot_d0 hnd' hF1 ω hsym hcirc
        let r₀' : (M.deleteEdge d₀).Vertex :=
          eV.symm ⟨r₀, fun h ↦ hv₁_ne (hd₀.symm.trans h.symm)⟩
        obtain ⟨ψ', hψ'r, hψ'c⟩ := ih (m - 1) (by omega) hm' hplan' ω' hsym' hcirc' r₀' u₀
        let ψ : M.Vertex → ZMod 2 × ZMod 2 := fun v ↦
          if hv : v = M.vertexOf d₀ then
            ψ' (eV.symm ⟨M.vertexOf (M.edgeRev d₀), fun h ↦ by
              obtain ⟨k, hk⟩ := M.vertexOf_eq_vertexOf_iff.mp h
              have hfix : ∀ n : ℤ, (M.rot ^ n) d₀ = d₀ := fun n ↦ by
                induction n using Int.induction_on with
                | zero => rfl
                | succ k ih =>
                  rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, ih, hrot_d0]
                | pred k ih =>
                  rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one,
                    Perm.mul_apply, ih, Perm.inv_def, Equiv.symm_apply_eq]
                  exact hrot_d0.symm
              have hrev_eq : M.edgeRev d₀ = (M.rot ^ (-k)) d₀ := by
                calc M.edgeRev d₀ = (M.rot ^ (-k) * M.rot ^ k) (M.edgeRev d₀) := by
                      rw [← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
                  _ = (M.rot ^ (-k)) d₀ := by rw [Perm.mul_apply, hk]
              exact M.edgeRev_ne d₀ (hrev_eq.trans (hfix (-k)))⟩) + ω d₀
          else ψ' (eV.symm ⟨v, hv⟩)
        have hψr : ψ r₀ = u₀ := by
          have hr₀_ne : r₀ ≠ M.vertexOf d₀ := fun h ↦ hv₁_ne (hd₀.symm.trans h.symm)
          dsimp only [ψ]
          rw [dite_eq_right hr₀_ne]
          exact hψ'r
        have hleaf_eq : ∀ z : M.D, M.vertexOf z = M.vertexOf d₀ → z = d₀ := fun z hz ↦ by
          obtain ⟨k, hk⟩ := M.vertexOf_eq_vertexOf_iff.mp hz.symm
          have hfix : ∀ n : ℤ, (M.rot ^ n) d₀ = d₀ := fun n ↦ by
            induction n using Int.induction_on with
            | zero => rfl
            | succ k ih =>
              rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, ih, hrot_d0]
            | pred k ih =>
              rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one, Perm.mul_apply,
                ih, Perm.inv_def, Equiv.symm_apply_eq]; exact hrot_d0.symm
          exact hk.symm.trans (hfix k)
        have hrev_ne : M.vertexOf (M.edgeRev d₀) ≠ M.vertexOf d₀ := fun h ↦
          M.edgeRev_ne d₀ (hleaf_eq (M.edgeRev d₀) h)
        refine ⟨ψ, hψr, fun d ↦ ?_⟩
        by_cases h1 : d = d₀
        · subst h1
          dsimp only [ψ]
          rw [dite_eq_right hrev_ne, dite_eq_left rfl, ← add_assoc, klein4OfFin3_add_self,
            zero_add]
        · by_cases h2 : d = M.edgeRev d₀
          · subst h2
            dsimp only [ψ]
            rw [M.edgeRev_apply_apply, dite_eq_left rfl, dite_eq_right hrev_ne, hsym d₀,
              add_right_comm, klein4OfFin3_add_self, zero_add]
          · have hvx : M.vertexOf d ≠ M.vertexOf d₀ := fun h ↦ h1 (hleaf_eq d h)
            have hvx' : M.vertexOf (M.edgeRev d) ≠ M.vertexOf d₀ := fun h ↦
              h2 ((M.edgeRev_apply_apply d).symm.trans
                (congrArg M.edgeRev (hleaf_eq (M.edgeRev d) h)))
            dsimp only [ψ]
            rw [dite_eq_right hvx', dite_eq_right hvx]
            let xd : (M.deleteEdge d₀).D := ⟨d, h1, h2⟩
            have hc := hψ'c xd
            have h1e : eV.symm ⟨M.vertexOf (M.edgeRev d), hvx'⟩ =
                (M.deleteEdge d₀).vertexOf ((M.deleteEdge d₀).edgeRev xd) := by
              apply eV.injective
              apply Subtype.ext
              rw [Equiv.apply_symm_apply, heV ((M.deleteEdge d₀).edgeRev xd),
                M.deleteEdge_edgeRev_apply]
            have h2e : eV.symm ⟨M.vertexOf d, hvx⟩ = (M.deleteEdge d₀).vertexOf xd := by
              apply eV.injective
              apply Subtype.ext
              rw [Equiv.apply_symm_apply, heV xd]
            rw [h1e, h2e]
            exact hc

/-- **Existence and uniqueness of zero-circulation `ZMod 2 × ZMod 2` potentials on planar ribbon
graphs.** On any planar ribbon graph `M`, every edge-symmetric cochain `ω : M.D → ZMod 2 × ZMod 2`
with zero face circulation admits a unique vertex potential `ψ : M.Vertex → ZMod 2 × ZMod 2` with
prescribed value `u₀` at root vertex `r₀` and coboundary `ψ(v(α d)) + ψ(v(d)) = ω(d)` on every
dart `d`. -/
theorem IsPlanar.existsUnique_potential_of_hasZeroFaceCirculation {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) {ω : M.D → ZMod 2 × ZMod 2} (hsym : IsEdgeSymmetric M ω)
    (hcirc : HasZeroFaceCirculation M ω) (r₀ : M.Vertex) (u₀ : ZMod 2 × ZMod 2) :
    ∃! ψ : M.Vertex → ZMod 2 × ZMod 2,
      ψ r₀ = u₀ ∧ ∀ d : M.D, ψ (M.vertexOf (M.edgeRev d)) + ψ (M.vertexOf d) = ω d := by
  obtain ⟨ψ, hψr, hψc⟩ := potential_exists_of_edgeCount rfl hplan ω hsym hcirc r₀ u₀
  exact ⟨ψ, ⟨hψr, hψc⟩, fun ψ' ⟨hψ'r, hψ'c⟩ ↦
    potential_unique_of_isConnected (M.isPlanar_iff.mp hplan).1 ω r₀
      (hψ'r.trans hψr.symm) hψ'c hψc⟩

end PlanarPotentials

/-! ### 3. Tait's Four-Color Equivalence on Planar Cubic Ribbon Graphs -/

section TaitEquivalence

/-- Edge `3`-coloring induced by a proper face `4`-coloring `c : M.Face → Fin 4` via differences in
`ZMod 2 × ZMod 2`. -/
def faceColoringToThreeEdgeColoring {M : RibbonGraph.{u}} (c : M.Face → Fin 4)
    (_hc : IsProperFaceKColoring M c) : M.Edge → Fin 3 :=
  Quotient.lift
    (fun d : M.D ↦ fin3OfKlein4 (klein4OfFin4 (c (M.faceOf (M.edgeRev d))) +
      klein4OfFin4 (c (M.faceOf d))))
    fun d₁ d₂ hsc ↦ by
      rcases (M.involutive_edgeRev.sameCycle_iff d₁ d₂).mp hsc with rfl | rfl
      · rfl
      · rw [M.edgeRev_apply_apply, add_comm]

@[simp, grind =]
theorem faceColoringToThreeEdgeColoring_edgeOf {M : RibbonGraph.{u}} (c : M.Face → Fin 4)
    (hc : IsProperFaceKColoring M c) (d : M.D) :
    faceColoringToThreeEdgeColoring c hc (M.edgeOf d) =
      fin3OfKlein4 (klein4OfFin4 (c (M.faceOf (M.edgeRev d))) + klein4OfFin4 (c (M.faceOf d))) := by
  dsimp only [faceColoringToThreeEdgeColoring]
  rw [M.edgeOf_def]
  rfl

/-- Compatibility with `klein4OfFin3`: `faceColoringToThreeEdgeColoring` encodes the exact
`ZMod 2 × ZMod 2` difference across every dart. -/
theorem klein4_faceColoringToThreeEdgeColoring_edgeOf {M : RibbonGraph.{u}} (c : M.Face → Fin 4)
    (hc : IsProperFaceKColoring M c) (d : M.D) :
    klein4OfFin3 (faceColoringToThreeEdgeColoring c hc (M.edgeOf d)) =
      klein4OfFin4 (c (M.faceOf (M.edgeRev d))) + klein4OfFin4 (c (M.faceOf d)) := by
  rw [faceColoringToThreeEdgeColoring_edgeOf]
  refine klein4OfFin3_fin3OfKlein4 ?_
  intro hsum
  have heq := klein4OfFin4_inj ((klein4_add_eq_zero_iff _ _).mp hsum)
  exact (isProperFaceKColoring_iff M c).mp hc d heq.symm

/-- On a cubic ribbon graph, `faceColoringToThreeEdgeColoring` converts any proper face
`4`-coloring into a proper Tait `3`-edge-coloring. -/
theorem IsProperFaceKColoring.isProperThreeEdgeColoring_faceColoringToThreeEdgeColoring
    {M : RibbonGraph.{u}} (hcub : IsCubic M) {c : M.Face → Fin 4}
    (hc : IsProperFaceKColoring M c) :
    IsProperThreeEdgeColoring M (faceColoringToThreeEdgeColoring c hc) := by
  rw [isProperThreeEdgeColoring_iff]
  have hc' := (isProperFaceKColoring_iff M c).mp hc
  intro d₁ d₂ hv hcol
  let idx := (M.vertexCycleEquiv d₁).symm ⟨d₂, hv.symm⟩
  have hpow : (M.rot ^ idx.val) d₁ = d₂ := by
    have happ := congrArg Subtype.val
      ((M.vertexCycleEquiv d₁).apply_symm_apply ⟨d₂, hv.symm⟩)
    rwa [M.vertexCycleEquiv_apply_val] at happ
  have hlt3 : idx.val < 3 := by
    simpa [(isCubic_iff M).mp hcub (M.vertexOf d₁)] using idx.isLt
  have hk := congrArg klein4OfFin3 hcol
  rw [klein4_faceColoringToThreeEdgeColoring_edgeOf,
    klein4_faceColoringToThreeEdgeColoring_edgeOf] at hk
  have hrot3 : (M.rot ^ 3) d₁ = d₁ := by
    simpa [(isCubic_iff M).mp hcub (M.vertexOf d₁)] using M.rot_pow_vertexDegree d₁
  have hface_rot3 : M.faceOf (M.edgeRev d₁) = M.faceOf (M.rot (M.rot d₁)) := by
    have hstep : M.faceOf (M.edgeRev ((M.rot ^ 3) d₁)) = M.faceOf (M.rot (M.rot d₁)) := by
      rw [show (M.rot ^ 3) d₁ = M.rot (M.rot (M.rot d₁)) from by simp [pow_succ, Perm.mul_apply]]
      exact faceOf_edgeRev_rot M (M.rot (M.rot d₁))
    rwa [hrot3] at hstep
  rcases (by omega : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2) with h0 | h1 | h2
  · rw [h0, pow_zero, Perm.one_apply] at hpow; exact hpow
  · rw [h1, pow_one] at hpow; subst hpow
    rw [faceOf_edgeRev_rot M d₁, add_comm (klein4OfFin4 (c (M.faceOf d₁)))] at hk
    have heq := klein4OfFin4_inj
      ((klein4_add_right_cancel (z := klein4OfFin4 (c (M.faceOf d₁)))).mp hk.symm)
    rw [hface_rot3, ← faceOf_edgeRev_rot M (M.rot d₁)] at heq
    exact absurd heq.symm (hc' (M.rot (M.rot d₁)))
  · rw [h2] at hpow; subst hpow
    rw [show (M.rot ^ 2) d₁ = M.rot (M.rot d₁) from by simp [pow_succ, Perm.mul_apply],
      faceOf_edgeRev_rot M (M.rot d₁), ← hface_rot3,
      add_comm (klein4OfFin4 (c (M.faceOf (M.edgeRev d₁))))] at hk
    have heq := klein4OfFin4_inj (add_right_cancel hk)
    rw [← faceOf_edgeRev_rot M d₁] at heq
    exact absurd heq.symm (hc' (M.rot d₁))

private theorem isProperThreeEdgeColoring_dual_cochain_circ {M : RibbonGraph.{u}}
    (hcub : IsCubic M) {ℓ : M.Edge → Fin 3} (hℓ : IsProperThreeEdgeColoring M ℓ) :
    let ω : M.dual.D → ZMod 2 × ZMod 2 := fun d ↦ klein4OfFin3 (ℓ (M.edgeOf d))
    IsEdgeSymmetric M.dual ω ∧ HasZeroFaceCirculation M.dual ω := by
  intro ω
  have hℓ' := (isProperThreeEdgeColoring_iff M ℓ).mp hℓ
  refine ⟨fun d ↦ ?_, fun f ↦ ?_⟩
  · let d' : M.D := d
    dsimp only [ω]
    change klein4OfFin3 (ℓ (M.edgeOf (M.edgeRev d'))) = klein4OfFin3 (ℓ (M.edgeOf d'))
    rw [M.edgeOf_edgeRev]
  let x : M.Vertex := M.dualFaceEquivVertex f
  obtain ⟨d₀, hd₀⟩ := M.vertexOf_surjective x
  let d₁ := M.rot d₀
  let d₂ := M.rot d₁
  let dr₀ : M.dual.D := M.edgeRev d₀
  let dr₁ : M.dual.D := M.edgeRev d₁
  let dr₂ : M.dual.D := M.edgeRev d₂
  have hfib : Finset.univ.filter (fun z : M.dual.D ↦ M.dual.faceOf z = f) =
      ({dr₀, dr₁, dr₂} : Finset M.dual.D) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← M.dualFaceEquivVertex.apply_eq_iff_eq,
      show M.dualFaceEquivVertex (M.dual.faceOf z) = M.vertexOf (M.edgeRev (z : M.D)) from
        M.dualFaceEquivVertex_faceOf z]
    change M.vertexOf (M.edgeRev (z : M.D)) = x ↔ _
    rw [← hd₀]
    constructor
    · intro hz
      let idx := (M.vertexCycleEquiv d₀).symm ⟨M.edgeRev (z : M.D), hz⟩
      have hpow : (M.rot ^ idx.val) d₀ = M.edgeRev (z : M.D) := by
        have happ := congrArg Subtype.val
          ((M.vertexCycleEquiv d₀).apply_symm_apply ⟨M.edgeRev (z : M.D), hz⟩)
        rwa [M.vertexCycleEquiv_apply_val] at happ
      have hlt3 : idx.val < 3 := by
        simpa [(isCubic_iff M).mp hcub (M.vertexOf d₀)] using idx.isLt
      have hz_eq : (z : M.D) = M.edgeRev ((M.rot ^ idx.val) d₀) := by
        let zd : M.D := z
        calc zd = M.edgeRev (M.edgeRev zd) := (M.edgeRev_apply_apply zd).symm
          _ = M.edgeRev ((M.rot ^ idx.val) d₀) := congrArg M.edgeRev hpow.symm
      rcases (by omega : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2) with h0 | h1 | h2
      · have hz0 : z = dr₀ := by change (z : M.D) = M.edgeRev d₀; simpa [h0] using hz_eq
        simp [hz0]
      · have hz1 : z = dr₁ := by change (z : M.D) = M.edgeRev d₁; simpa [h1, d₁] using hz_eq
        simp [hz1]
      · have hz2 : z = dr₂ := by
          change (z : M.D) = M.edgeRev d₂
          simpa [h2, d₂, d₁, pow_two, Perm.mul_apply] using hz_eq
        simp [hz2]
    · intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · change M.vertexOf (M.edgeRev (M.edgeRev d₀)) = M.vertexOf d₀
        rw [M.edgeRev_apply_apply]
      · rcases Finset.mem_insert.mp hmem' with rfl | hmem''
        · change M.vertexOf (M.edgeRev (M.edgeRev d₁)) = M.vertexOf d₀
          rw [M.edgeRev_apply_apply]; exact M.vertexOf_rot d₀
        · rw [Finset.mem_singleton.mp hmem'']
          change M.vertexOf (M.edgeRev (M.edgeRev d₂)) = M.vertexOf d₀
          rw [M.edgeRev_apply_apply]
          exact (M.vertexOf_rot d₁).trans (M.vertexOf_rot d₀)
  have h01 : d₀ ≠ d₁ := fun h ↦ by
    have hdeg1 : M.vertexDegree (M.vertexOf d₀) = 1 := by
      rw [M.vertexDegree_vertexOf_eq_minimalPeriod, Function.minimalPeriod_eq_one_iff_isFixedPt]
      exact h.symm
    have h3 := (isCubic_iff M).mp hcub (M.vertexOf d₀); omega
  have h12 : d₁ ≠ d₂ := fun h ↦ h01 (M.rot.injective h)
  have h20 : d₂ ≠ d₀ := fun h ↦ by
    have hrot2 : (M.rot ^ 2) d₀ = d₀ := by simpa [d₂, d₁, pow_two, Perm.mul_apply] using h
    have hper : Function.IsPeriodicPt M.rot 2 d₀ := hrot2
    have hdvd : Function.minimalPeriod M.rot d₀ ∣ 2 := hper.minimalPeriod_dvd
    rw [← M.vertexDegree_vertexOf_eq_minimalPeriod, (isCubic_iff M).mp hcub (M.vertexOf d₀)] at hdvd
    norm_num at hdvd
  have hp1 : dr₀ ≠ dr₁ := fun h ↦ h01 (M.edgeRev.injective h)
  have hp2 : dr₀ ≠ dr₂ := fun h ↦ h20 (M.edgeRev.injective h).symm
  have hp3 : dr₁ ≠ dr₂ := fun h ↦ h12 (M.edgeRev.injective h)
  rw [hfib, Finset.sum_insert (by simp [hp1, hp2]), Finset.sum_insert (by simp [hp3]),
    Finset.sum_singleton]
  dsimp only [ω, dr₀, dr₁, dr₂]
  change klein4OfFin3 (ℓ (M.edgeOf (M.edgeRev d₀))) +
      (klein4OfFin3 (ℓ (M.edgeOf (M.edgeRev d₁))) +
        klein4OfFin3 (ℓ (M.edgeOf (M.edgeRev d₂)))) = 0
  rw [M.edgeOf_edgeRev, M.edgeOf_edgeRev, M.edgeOf_edgeRev]
  have hc01 : ℓ (M.edgeOf d₀) ≠ ℓ (M.edgeOf d₁) := fun h ↦
    h01 (hℓ' d₀ d₁ (M.vertexOf_rot d₀).symm h)
  have hc12 : ℓ (M.edgeOf d₁) ≠ ℓ (M.edgeOf d₂) := fun h ↦
    h12 (hℓ' d₁ d₂ (M.vertexOf_rot d₁).symm h)
  have hc20 : ℓ (M.edgeOf d₂) ≠ ℓ (M.edgeOf d₀) := fun h ↦
    h20 (hℓ' d₂ d₀ ((M.vertexOf_rot d₁).trans (M.vertexOf_rot d₀)) h)
  rw [← add_assoc]
  exact klein4OfFin3_sum_eq_zero_of_pairwise_ne hc01 hc12 hc20

private noncomputable def threeEdgeColoringPotential {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hcub : IsCubic M) (ℓ : M.Edge → Fin 3)
    (hℓ : IsProperThreeEdgeColoring M ℓ) (f₀ : M.Face) (c₀ : Fin 4) :
    M.Face → ZMod 2 × ZMod 2 :=
  let h := isProperThreeEdgeColoring_dual_cochain_circ hcub hℓ
  let huniq := IsPlanar.existsUnique_potential_of_hasZeroFaceCirculation
    (M.isPlanar_dual_iff.mpr hplan) h.1 h.2 (M.dualVertexEquivFace.symm f₀) (klein4OfFin4 c₀)
  fun f ↦ Classical.choose huniq (M.dualVertexEquivFace.symm f)

private theorem threeEdgeColoringPotential_spec {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hcub : IsCubic M) (ℓ : M.Edge → Fin 3)
    (hℓ : IsProperThreeEdgeColoring M ℓ) (f₀ : M.Face) (c₀ : Fin 4) :
    threeEdgeColoringPotential hplan hcub ℓ hℓ f₀ c₀ f₀ = klein4OfFin4 c₀ ∧
      ∀ d : M.D, threeEdgeColoringPotential hplan hcub ℓ hℓ f₀ c₀ (M.faceOf (M.edgeRev d)) +
        threeEdgeColoringPotential hplan hcub ℓ hℓ f₀ c₀ (M.faceOf d) =
          klein4OfFin3 (ℓ (M.edgeOf d)) := by
  let h := isProperThreeEdgeColoring_dual_cochain_circ hcub hℓ
  let huniq := IsPlanar.existsUnique_potential_of_hasZeroFaceCirculation
    (M.isPlanar_dual_iff.mpr hplan) h.1 h.2 (M.dualVertexEquivFace.symm f₀) (klein4OfFin4 c₀)
  have hspec : (Classical.choose huniq) (M.dualVertexEquivFace.symm f₀) = klein4OfFin4 c₀ ∧
      ∀ d : M.dual.D,
        (Classical.choose huniq) (M.dual.vertexOf (M.dual.edgeRev d)) +
          (Classical.choose huniq) (M.dual.vertexOf d) = klein4OfFin3 (ℓ (M.edgeOf d)) :=
    (Classical.choose_spec huniq).1
  refine ⟨hspec.1, fun d ↦ ?_⟩
  have hd := hspec.2 d
  change Classical.choose huniq (M.dual.vertexOf (M.edgeRev d)) +
    Classical.choose huniq (M.dual.vertexOf d) = klein4OfFin3 (ℓ (M.edgeOf d)) at hd
  rw [← M.dualVertexEquivFace_symm_faceOf (M.edgeRev d),
    ← M.dualVertexEquivFace_symm_faceOf d] at hd
  exact hd

/-- Proper face `4`-coloring constructed from a Tait `3`-edge-coloring `ℓ` on a planar cubic
ribbon graph, normalized at root face `f₀` to color `c₀`. -/
noncomputable def threeEdgeColoringToFaceColoring {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hcub : IsCubic M) (ℓ : M.Edge → Fin 3)
    (hℓ : IsProperThreeEdgeColoring M ℓ) (f₀ : M.Face) (c₀ : Fin 4) :
    M.Face → Fin 4 :=
  fun f ↦ fin4OfKlein4 (threeEdgeColoringPotential hplan hcub ℓ hℓ f₀ c₀ f)

@[simp]
theorem threeEdgeColoringToFaceColoring_root {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hcub : IsCubic M) (ℓ : M.Edge → Fin 3)
    (hℓ : IsProperThreeEdgeColoring M ℓ) (f₀ : M.Face) (c₀ : Fin 4) :
    threeEdgeColoringToFaceColoring hplan hcub ℓ hℓ f₀ c₀ f₀ = c₀ := by
  dsimp only [threeEdgeColoringToFaceColoring]
  rw [(threeEdgeColoringPotential_spec hplan hcub ℓ hℓ f₀ c₀).1, fin4OfKlein4_klein4OfFin4]

theorem threeEdgeColoringToFaceColoring_coboundary {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hcub : IsCubic M) (ℓ : M.Edge → Fin 3)
    (hℓ : IsProperThreeEdgeColoring M ℓ) (f₀ : M.Face) (c₀ : Fin 4) (d : M.D) :
    klein4OfFin4
        (threeEdgeColoringToFaceColoring hplan hcub ℓ hℓ f₀ c₀ (M.faceOf (M.edgeRev d))) +
      klein4OfFin4 (threeEdgeColoringToFaceColoring hplan hcub ℓ hℓ f₀ c₀ (M.faceOf d)) =
      klein4OfFin3 (ℓ (M.edgeOf d)) := by
  dsimp only [threeEdgeColoringToFaceColoring]
  rw [klein4OfFin4_fin4OfKlein4, klein4OfFin4_fin4OfKlein4]
  exact (threeEdgeColoringPotential_spec hplan hcub ℓ hℓ f₀ c₀).2 d

/-- `threeEdgeColoringToFaceColoring` produces a proper face `4`-coloring of `M`. -/
theorem isProperFaceKColoring_threeEdgeColoringToFaceColoring {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hcub : IsCubic M) (ℓ : M.Edge → Fin 3)
    (hℓ : IsProperThreeEdgeColoring M ℓ) (f₀ : M.Face) (c₀ : Fin 4) :
    IsProperFaceKColoring M (threeEdgeColoringToFaceColoring hplan hcub ℓ hℓ f₀ c₀) := by
  rw [isProperFaceKColoring_iff]
  intro d hd
  have hcob := threeEdgeColoringToFaceColoring_coboundary hplan hcub ℓ hℓ f₀ c₀ d
  rw [hd, klein4OfFin3_add_self] at hcob
  exact klein4OfFin3_ne_zero _ hcob.symm

/-- **Root-normalized bijection between proper face `4`-colorings and Tait `3`-edge-colorings on a
planar cubic ribbon graph.** Fixing a root face `f₀` and root color `c₀ : Fin 4`, proper face
`4`-colorings `c` with `c f₀ = c₀` are in canonical bijection with Tait `3`-edge-colorings `ℓ`. -/
noncomputable def rootedFaceFourColoringEquivThreeEdgeColoring {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hcub : IsCubic M) (f₀ : M.Face) (c₀ : Fin 4) :
    {c : M.Face → Fin 4 // c f₀ = c₀ ∧ IsProperFaceKColoring M c} ≃
      {ℓ : M.Edge → Fin 3 // IsProperThreeEdgeColoring M ℓ} where
  toFun c :=
    ⟨faceColoringToThreeEdgeColoring c.1 c.2.2,
      c.2.2.isProperThreeEdgeColoring_faceColoringToThreeEdgeColoring hcub⟩
  invFun ℓ :=
    ⟨threeEdgeColoringToFaceColoring hplan hcub ℓ.1 ℓ.2 f₀ c₀,
      threeEdgeColoringToFaceColoring_root hplan hcub ℓ.1 ℓ.2 f₀ c₀,
      isProperFaceKColoring_threeEdgeColoringToFaceColoring hplan hcub ℓ.1 ℓ.2 f₀ c₀⟩
  left_inv c := by
    apply Subtype.ext
    funext f
    let ℓ := faceColoringToThreeEdgeColoring c.1 c.2.2
    let hℓ := c.2.2.isProperThreeEdgeColoring_faceColoringToThreeEdgeColoring hcub
    let h := isProperThreeEdgeColoring_dual_cochain_circ hcub hℓ
    let huniq := IsPlanar.existsUnique_potential_of_hasZeroFaceCirculation
      (M.isPlanar_dual_iff.mpr hplan) h.1 h.2 (M.dualVertexEquivFace.symm f₀) (klein4OfFin4 c₀)
    let ψ₁ : M.dual.Vertex → ZMod 2 × ZMod 2 := fun v ↦
      klein4OfFin4 (threeEdgeColoringToFaceColoring hplan hcub ℓ hℓ f₀ c₀
        (M.dualVertexEquivFace v))
    let ψ₂ : M.dual.Vertex → ZMod 2 × ZMod 2 := fun v ↦
      klein4OfFin4 (c.1 (M.dualVertexEquivFace v))
    have hψ₁ : ψ₁ (M.dualVertexEquivFace.symm f₀) = klein4OfFin4 c₀ ∧
        ∀ d : M.dual.D, ψ₁ (M.dual.vertexOf (M.dual.edgeRev d)) + ψ₁ (M.dual.vertexOf d) =
          klein4OfFin3 (ℓ (M.edgeOf d)) := by
      refine ⟨by dsimp only [ψ₁]; rw [Equiv.apply_symm_apply,
        threeEdgeColoringToFaceColoring_root], fun d ↦ ?_⟩
      dsimp only [ψ₁]
      change klein4OfFin4 (threeEdgeColoringToFaceColoring hplan hcub ℓ hℓ f₀ c₀
        (M.dualVertexEquivFace (M.dual.vertexOf (M.edgeRev d)))) +
        klein4OfFin4 (threeEdgeColoringToFaceColoring hplan hcub ℓ hℓ f₀ c₀
          (M.dualVertexEquivFace (M.dual.vertexOf d))) = _
      rw [M.dualVertexEquivFace_vertexOf (M.edgeRev d), M.dualVertexEquivFace_vertexOf d]
      exact threeEdgeColoringToFaceColoring_coboundary hplan hcub ℓ hℓ f₀ c₀ d
    have hψ₂ : ψ₂ (M.dualVertexEquivFace.symm f₀) = klein4OfFin4 c₀ ∧
        ∀ d : M.dual.D, ψ₂ (M.dual.vertexOf (M.dual.edgeRev d)) + ψ₂ (M.dual.vertexOf d) =
          klein4OfFin3 (ℓ (M.edgeOf d)) := by
      refine ⟨by dsimp only [ψ₂]; rw [Equiv.apply_symm_apply, c.2.1], fun d ↦ ?_⟩
      dsimp only [ψ₂]
      change klein4OfFin4 (c.1 (M.dualVertexEquivFace (M.dual.vertexOf (M.edgeRev d)))) +
        klein4OfFin4 (c.1 (M.dualVertexEquivFace (M.dual.vertexOf d))) = _
      rw [M.dualVertexEquivFace_vertexOf (M.edgeRev d), M.dualVertexEquivFace_vertexOf d]
      exact (klein4_faceColoringToThreeEdgeColoring_edgeOf c.1 c.2.2 d).symm
    have hψ_eq := huniq.unique hψ₁ hψ₂
    have heval := congrFun hψ_eq (M.dualVertexEquivFace.symm f)
    dsimp only [ψ₁, ψ₂] at heval
    rw [Equiv.apply_symm_apply] at heval
    exact klein4OfFin4_inj heval
  right_inv ℓ := by
    apply Subtype.ext
    funext e
    obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    apply klein4OfFin3_inj
    dsimp only
    rw [klein4_faceColoringToThreeEdgeColoring_edgeOf]
    exact threeEdgeColoringToFaceColoring_coboundary hplan hcub ℓ.1 ℓ.2 f₀ c₀ d

/-- **Tait's Four-Color Equivalence.** A planar cubic ribbon graph is `4`-face-colorable if and
only if it is Tait `3`-edge-colorable. -/
theorem IsPlanar.isFaceColorable_four_iff_isTaitColorable {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hcub : IsCubic M) :
    IsFaceColorable M 4 ↔ IsTaitColorable M := by
  obtain ⟨d₀⟩ := (M.isConnected_iff.mp (M.isPlanar_iff.mp hplan).1).1
  let f₀ := M.faceOf d₀
  rw [isFaceColorable_iff, isTaitColorable_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨faceColoringToThreeEdgeColoring c hc,
      hc.isProperThreeEdgeColoring_faceColoringToThreeEdgeColoring hcub⟩,
    fun ⟨ℓ, hℓ⟩ ↦ ⟨threeEdgeColoringToFaceColoring hplan hcub ℓ hℓ f₀ 0,
      isProperFaceKColoring_threeEdgeColoringToFaceColoring hplan hcub ℓ hℓ f₀ 0⟩⟩

/-- **Tait's Planar Bridge Theorem (under standard Lean axioms).** Every Tait `3`-edge-colorable
planar cubic ribbon graph is face-bridgeless. -/
theorem IsPlanar.isFaceBridgeless_of_isCubic_of_isTaitColorable {M : RibbonGraph.{u}}
    (hplan : M.IsPlanar) (hcub : IsCubic M) (htait : IsTaitColorable M) :
    IsFaceBridgeless M :=
  ((IsPlanar.isFaceColorable_four_iff_isTaitColorable hplan hcub).mpr htait).isFaceBridgeless

end TaitEquivalence

/-! ### 4. Base Case and Toroidal Sharpness Witness -/

section Witnesses

/-- Rooted correspondence on `tetrahedronMap` anchored at face `0` with color `0`. -/
noncomputable def rootedFaceFourColoringEquivThreeEdgeColoringTetrahedron :
    {c : tetrahedronMap.Face → Fin 4 //
      c (tetrahedronMap.faceOf (0 : Fin 12)) = 0 ∧ IsProperFaceKColoring tetrahedronMap c} ≃
      {ℓ : tetrahedronMap.Edge → Fin 3 // IsProperThreeEdgeColoring tetrahedronMap ℓ} :=
  rootedFaceFourColoringEquivThreeEdgeColoring isPlanar_tetrahedronMap isCubic_tetrahedronMap
    (tetrahedronMap.faceOf (0 : Fin 12)) 0

/-- **Toroidal theta map (`torusThetaMap`)** on `Fin 6` darts: two degree-`3` vertices joined by
`3` parallel edges with genus `1` (`V = 2`, `E = 3`, `F = 1`, `χ = 0`, `¬ IsPlanar`), witnessing
sharpness of `IsPlanar` in Tait's equivalence and Tait's planar bridge theorem. -/
@[expose] def torusThetaMap : RibbonGraph.{0} where
  D := Fin 6
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.mk (![1, 2, 0, 4, 5, 3] : Fin 6 → Fin 6) ![2, 0, 1, 5, 3, 4]
    (by decide) (by decide)
  edgeRev := Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

@[simp] theorem isConnected_torusThetaMap : torusThetaMap.IsConnected := by
  rw [torusThetaMap.isConnected_iff]
  refine ⟨⟨(0 : Fin 6)⟩, ⟨fun x y ↦ ?_⟩⟩
  let steps : Fin 6 → List Bool :=
    ![[], [true], [true, true], [false], [false, true], [false, true, true]]
  let step (d : torusThetaMap.D) (b : Bool) : torusThetaMap.D :=
    if b then torusThetaMap.rot d else torusThetaMap.edgeRev d
  let z₀ : torusThetaMap.D := (0 : Fin 6)
  have hfold : ∀ (l : List Bool) (d₀ : torusThetaMap.D),
      ∃ g : torusThetaMap.monodromyGroup,
        (g : Perm torusThetaMap.D) d₀ = l.foldl step d₀ := fun l ↦ by
    induction l with
    | nil => intro d₀; exact ⟨1, rfl⟩
    | cons b bs ih =>
      intro d₀
      obtain ⟨g, hg⟩ := ih (step d₀ b)
      let s : torusThetaMap.monodromyGroup :=
        if b then ⟨torusThetaMap.rot, torusThetaMap.rot_mem_monodromyGroup⟩
        else ⟨torusThetaMap.edgeRev, torusThetaMap.edgeRev_mem_monodromyGroup⟩
      refine ⟨g * s, ?_⟩
      change (g : Perm torusThetaMap.D) ((s : Perm torusThetaMap.D) d₀) = _
      have hs : (s : Perm torusThetaMap.D) d₀ = step d₀ b := by cases b <;> rfl
      rw [hs, hg]
      rfl
  have hsteps : ∀ z : Fin 6, (steps z).foldl step z₀ = (z : torusThetaMap.D) := by
    change ∀ z : Fin 6,
      (steps z).foldl (fun (d : Fin 6) b ↦
        if b then (torusThetaMap.rot d : Fin 6) else (torusThetaMap.edgeRev d : Fin 6))
        (0 : Fin 6) = z
    decide
  let x' : Fin 6 := x
  let y' : Fin 6 := y
  obtain ⟨gx, hgx⟩ := hfold (steps x') z₀
  obtain ⟨gy, hgy⟩ := hfold (steps y') z₀
  refine ⟨gy * gx⁻¹, ?_⟩
  change (gy : Perm torusThetaMap.D) ((gx⁻¹ : Perm torusThetaMap.D) x) = y
  have hx : (gx⁻¹ : Perm torusThetaMap.D) x = z₀ := by
    change (gx⁻¹ : Perm torusThetaMap.D) (x' : torusThetaMap.D) = z₀
    rw [← hsteps x', ← hgx]
    exact (gx : Perm torusThetaMap.D).symm_apply_apply z₀
  rw [hx, hgy, hsteps y']

@[simp] theorem vertexCount_torusThetaMap : torusThetaMap.vertexCount = 2 := by
  let reps : Fin 2 → Fin 6 := ![0, 3]
  have hbij : Function.Bijective (fun i : Fin 2 ↦ torusThetaMap.vertexOf (reps i)) :=
    ⟨by decide, fun v ↦ by
      obtain ⟨x, rfl⟩ := torusThetaMap.vertexOf_surjective v
      exact (by decide : ∀ x : Fin 6, ∃ i : Fin 2,
        torusThetaMap.vertexOf (reps i) = torusThetaMap.vertexOf x) x⟩
  simpa [torusThetaMap.vertexCount_def] using (Fintype.card_of_bijective hbij).symm

@[simp] theorem edgeCount_torusThetaMap : torusThetaMap.edgeCount = 3 := by
  have h := torusThetaMap.two_mul_edgeCount
  have hD : Fintype.card torusThetaMap.D = 6 := Fintype.card_fin 6
  omega

@[simp] theorem faceCount_torusThetaMap : torusThetaMap.faceCount = 1 := by
  let reps : Fin 1 → Fin 6 := ![0]
  have hbij : Function.Bijective (fun i : Fin 1 ↦ torusThetaMap.faceOf (reps i)) :=
    ⟨by decide, fun f ↦ by
      obtain ⟨x, rfl⟩ := torusThetaMap.faceOf_surjective f
      exact (by decide : ∀ x : Fin 6, ∃ i : Fin 1,
        torusThetaMap.faceOf (reps i) = torusThetaMap.faceOf x) x⟩
  simpa [torusThetaMap.faceCount_def] using (Fintype.card_of_bijective hbij).symm

@[simp] theorem eulerChar_torusThetaMap : torusThetaMap.eulerChar = 0 := by
  rw [torusThetaMap.eulerChar_def, vertexCount_torusThetaMap, edgeCount_torusThetaMap,
    faceCount_torusThetaMap]
  rfl

@[simp] theorem genus_torusThetaMap : torusThetaMap.genus = 1 := by
  rw [torusThetaMap.genus_def, eulerChar_torusThetaMap]
  rfl

@[simp] theorem isToroidal_torusThetaMap : torusThetaMap.IsToroidal :=
  torusThetaMap.isToroidal_iff.mpr ⟨isConnected_torusThetaMap, eulerChar_torusThetaMap⟩

theorem not_isPlanar_torusThetaMap : ¬ torusThetaMap.IsPlanar := by
  rw [torusThetaMap.isPlanar_iff, genus_torusThetaMap]
  exact fun h ↦ one_ne_zero h.2

/-- `torusThetaMap` is cubic (`3`-regular). -/
theorem isCubic_torusThetaMap : IsCubic torusThetaMap := by
  rw [isCubic_iff]
  intro v
  obtain ⟨d, rfl⟩ := torusThetaMap.vertexOf_surjective v
  exact (by decide : ∀ d : Fin 6,
    torusThetaMap.vertexDegree (torusThetaMap.vertexOf d) = 3) d

@[simp] theorem isLoopless_torusThetaMap : IsLoopless torusThetaMap := by
  rw [isLoopless_iff]; decide

/-- `torusThetaMap` is Tait `3`-edge-colorable. -/
theorem isTaitColorable_torusThetaMap : IsTaitColorable torusThetaMap :=
  (isTaitColorable_iff torusThetaMap).mpr
    ⟨fun e ↦ if e = torusThetaMap.edgeOf (0 : Fin 6) then 0
        else if e = torusThetaMap.edgeOf (1 : Fin 6) then 1 else 2,
     by rw [isProperThreeEdgeColoring_iff]; decide⟩

/-- `torusThetaMap` is not face-bridgeless (`F = 1`), showing sharpness of `IsPlanar` in
`IsPlanar.isFaceBridgeless_of_isCubic_of_isTaitColorable`. -/
theorem not_isFaceBridgeless_torusThetaMap : ¬ IsFaceBridgeless torusThetaMap := by
  rw [isFaceBridgeless_iff]; decide

/-- `torusThetaMap` admits no proper face `k`-coloring for any `k : ℕ`, showing sharpness of
`IsPlanar` in `IsPlanar.isFaceColorable_four_iff_isTaitColorable`. -/
theorem not_isFaceColorable_torusThetaMap (k : ℕ) : ¬ IsFaceColorable torusThetaMap k :=
  fun h ↦ not_isFaceBridgeless_torusThetaMap h.isFaceBridgeless

end Witnesses

end PaperLib.CubicMap
