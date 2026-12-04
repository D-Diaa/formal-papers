module

public import PaperLib.Combinatorics.RibbonGraph.MapClassification

import PaperLib.Combinatorics.RibbonGraph.CleanMap.DegreeFormula

/-!
# Universe-Independent Map Bijections and Asymmetric Face-Orbit Fiber Decomposition

This module establishes heterogeneous ribbon-graph isomorphisms, universe-independent
classification bijections for spherical and planar graphs in arbitrary universes `Type u`, and the
asymmetric face-orbit fiber decomposition of `PlanarGraphClass n` over `SphericalGraphClass n`:

1. **Heterogeneous ribbon-graph isomorphisms (`PaperLib.RibbonGraph.HeteroIso`) and universe lifting
   (`PaperLib.RibbonGraph.ulift`)**: dart-level equivalences between ribbon graphs in arbitrary
   universes `Type u` and `Type v`, preserving vertex, edge, and face counts, Euler characteristic,
   genus, and connectedness.
2. **Universe-independent classification bijections (`CombinatorialMap.SphericalGraph.equivClass`,
   `CombinatorialMap.PlanarGraph.equivClass`)**: canonical bijections from isomorphism classes of
   `n`-edge spherical and planar graphs in any universe `Type u` to the `Type 0` quotients
   `SphericalGraphClass n` and `PlanarGraphClass n` (`n ≥ 1`).
3. **Asymmetric face-orbit fiber decomposition**
   (`CombinatorialMap.SphericalGraph.faceOrbitEquivFiber`,
   `CombinatorialMap.card_planarGraphClass_eq_sum_faceOrbit`): canonical bijection between
   `S.FaceOrbit` and the fiber of `PlanarGraphClass.forgetOuterFace hn` over `[S]`, yielding the
   exact cardinality sum `Fintype.card (PlanarGraphClass n) = ∑ [S], Nat.card S.FaceOrbit`.

## Main declarations

* `PaperLib.RibbonGraph.HeteroIso`, `PaperLib.RibbonGraph.ulift`,
  `PaperLib.RibbonGraph.uliftHeteroIso`, `PaperLib.RibbonGraph.heteroIso_invariants`:
  universe-polymorphic ribbon-graph isomorphisms and universe lifting.
* `CombinatorialMap.SphericalGraph.HeteroIso`, `CombinatorialMap.PlanarGraph.HeteroIso`,
  `CombinatorialMap.SphericalGraph.equivClass`, `CombinatorialMap.PlanarGraph.equivClass`:
  universe-independent bijections onto `SphericalGraphClass n` and `PlanarGraphClass n`.
* `CombinatorialMap.SphericalGraph.faceOrbitEquivFiber`,
  `CombinatorialMap.card_planarGraphClass_eq_sum_faceOrbit`:
  asymmetric face-orbit fiber bijection and planar map count summation formula.
-/

@[expose] public section

open Equiv Equiv.Perm

universe u v w

/-! ### 1. Heterogeneous Ribbon-Graph Isomorphisms and Universe Lifting -/

namespace PaperLib.RibbonGraph
open TauCeti PaperLib

/-- Heterogeneous isomorphism between finite ribbon graphs in arbitrary universes. -/
structure HeteroIso (M : PaperLib.RibbonGraph.{u}) (N : PaperLib.RibbonGraph.{v}) :
    Type (max u v) where
  /-- Bijection on darts. -/
  dart : M.D ≃ N.D
  /-- Intertwining of vertex rotations. -/
  map_rot : Function.Semiconj dart M.rot N.rot
  /-- Intertwining of edge reversals. -/
  map_edgeRev : Function.Semiconj dart M.edgeRev N.edgeRev

namespace HeteroIso

/-- Identity heterogeneous ribbon-graph isomorphism. -/
def refl (M : PaperLib.RibbonGraph.{u}) : M.HeteroIso M where
  dart := Equiv.refl M.D
  map_rot _ := rfl
  map_edgeRev _ := rfl

/-- Inverse of a heterogeneous ribbon-graph isomorphism. -/
def symm {M : PaperLib.RibbonGraph.{u}} {N : PaperLib.RibbonGraph.{v}} (f : M.HeteroIso N) :
    N.HeteroIso M where
  dart := f.dart.symm
  map_rot d := f.dart.injective <| by
    rw [f.map_rot, f.dart.apply_symm_apply, f.dart.apply_symm_apply]
  map_edgeRev d := f.dart.injective <| by
    rw [f.map_edgeRev, f.dart.apply_symm_apply, f.dart.apply_symm_apply]

/-- Composition of two heterogeneous ribbon-graph isomorphisms. -/
def trans {M : PaperLib.RibbonGraph.{u}} {N : PaperLib.RibbonGraph.{v}} {P :
  PaperLib.RibbonGraph.{w}}
    (f : M.HeteroIso N) (g : N.HeteroIso P) : M.HeteroIso P where
  dart := f.dart.trans g.dart
  map_rot d := by rw [Equiv.trans_apply, f.map_rot, g.map_rot, Equiv.trans_apply]
  map_edgeRev d := by rw [Equiv.trans_apply, f.map_edgeRev, g.map_edgeRev, Equiv.trans_apply]

/-- Orientation-reversed heterogeneous isomorphism between mirrored ribbon graphs. -/
def mirror {M : PaperLib.RibbonGraph.{u}} {N : PaperLib.RibbonGraph.{v}} (f : M.HeteroIso N) :
    (PaperLib.RibbonGraph.mirror M).HeteroIso (PaperLib.RibbonGraph.mirror N) where
  dart := f.dart
  map_rot := f.map_rot.inverses_right M.rot.right_inv N.rot.left_inv
  map_edgeRev := f.map_edgeRev

/-- Reinterpret a heterogeneous isomorphism into `mirror N` as one from `mirror M` to `N`. -/
def ofMirrorTarget {M : PaperLib.RibbonGraph.{u}} {N : PaperLib.RibbonGraph.{v}}
    (f : M.HeteroIso (PaperLib.RibbonGraph.mirror N)) :
    (PaperLib.RibbonGraph.mirror M).HeteroIso N where
  dart := f.dart
  map_rot d := by
    let d₀ : M.D := d
    change f.dart (M.rot⁻¹ d₀) = N.rot (f.dart d₀)
    have h := f.map_rot (M.rot⁻¹ d₀)
    change f.dart (M.rot (M.rot⁻¹ d₀)) = N.rot⁻¹ (f.dart (M.rot⁻¹ d₀)) at h
    simp only [Perm.inv_def, Equiv.apply_symm_apply] at h ⊢
    exact N.rot.symm_apply_eq.mp h.symm
  map_edgeRev d := f.map_edgeRev d

/-- View a same-universe `HeteroIso` as an ordinary `PaperLib.RibbonGraph.Iso`. -/
def toIso {M N : PaperLib.RibbonGraph.{u}} (f : M.HeteroIso N) : M.Iso N where
  dart := f.dart
  map_rot := f.map_rot
  map_edgeRev := f.map_edgeRev

/-- View an ordinary `PaperLib.RibbonGraph.Iso` as a `HeteroIso`. -/
def ofIso {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N) : M.HeteroIso N where
  dart := f.dart
  map_rot := f.map_rot
  map_edgeRev := f.map_edgeRev

theorem permCongr_rot {M : PaperLib.RibbonGraph.{u}} {N : PaperLib.RibbonGraph.{v}} (f :
  M.HeteroIso N) :
    f.dart.permCongr M.rot = N.rot := by
  ext d
  rw [Equiv.permCongr_apply, f.map_rot, f.dart.apply_symm_apply]

theorem permCongr_edgeRev {M : PaperLib.RibbonGraph.{u}} {N : PaperLib.RibbonGraph.{v}} (f :
  M.HeteroIso N) :
    f.dart.permCongr M.edgeRev = N.edgeRev := by
  ext d
  rw [Equiv.permCongr_apply, f.map_edgeRev, f.dart.apply_symm_apply]

theorem map_facePerm {M : PaperLib.RibbonGraph.{u}} {N : PaperLib.RibbonGraph.{v}} (f : M.HeteroIso
  N)
    (d : M.D) : f.dart (M.facePerm d) = N.facePerm (f.dart d) := by
  rw [M.facePerm_eq_rot_inv_mul_edgeRev, N.facePerm_eq_rot_inv_mul_edgeRev,
    Perm.mul_apply, Perm.mul_apply]
  have h1 : f.dart (M.rot⁻¹ (M.edgeRev d)) = N.rot⁻¹ (f.dart (M.edgeRev d)) :=
    f.map_rot.inverses_right M.rot.right_inv N.rot.left_inv (M.edgeRev d)
  exact h1.trans (congrArg (fun x ↦ N.rot⁻¹ x) (f.map_edgeRev d))

theorem permCongr_facePerm {M : PaperLib.RibbonGraph.{u}} {N : PaperLib.RibbonGraph.{v}} (f :
  M.HeteroIso N) :
    f.dart.permCongr M.facePerm = N.facePerm := by
  ext d
  rw [Equiv.permCongr_apply, f.map_facePerm, f.dart.apply_symm_apply]

/-- Induced equivalence on face cycle quotients under a heterogeneous isomorphism. -/
def faceEquiv {M : PaperLib.RibbonGraph.{u}} {N : PaperLib.RibbonGraph.{v}} (f : M.HeteroIso N) :
    M.Face ≃ N.Face :=
  Quotient.congr f.dart fun x y ↦ by
    rw [← f.permCongr_facePerm]
    exact (Equiv.Perm.sameCycle_permCongr M.facePerm f.dart).symm

@[simp]
theorem faceEquiv_faceOf {M : PaperLib.RibbonGraph.{u}} {N : PaperLib.RibbonGraph.{v}} (f :
  M.HeteroIso N)
    (d : M.D) : f.faceEquiv (M.faceOf d) = N.faceOf (f.dart d) :=
  rfl

@[simp]
theorem faceEquiv_symm_faceOf {M : PaperLib.RibbonGraph.{u}} {N : PaperLib.RibbonGraph.{v}} (f :
  M.HeteroIso N)
    (d : N.D) : f.faceEquiv.symm (N.faceOf d) = M.faceOf (f.dart.symm d) :=
  rfl

@[simp]
theorem faceEquiv_refl (M : PaperLib.RibbonGraph.{u}) :
    (refl M).faceEquiv = Equiv.refl M.Face := by
  ext q
  induction q using Quotient.inductionOn
  rfl

@[simp]
theorem faceEquiv_symm {M : PaperLib.RibbonGraph.{u}} {N : PaperLib.RibbonGraph.{v}} (f :
  M.HeteroIso N) :
    f.symm.faceEquiv = f.faceEquiv.symm := by
  ext q
  induction q using Quotient.inductionOn
  rfl

@[simp]
theorem faceEquiv_trans {M : PaperLib.RibbonGraph.{u}} {N : PaperLib.RibbonGraph.{v}} {P :
  PaperLib.RibbonGraph.{w}}
    (f : M.HeteroIso N) (g : N.HeteroIso P) :
    (f.trans g).faceEquiv = f.faceEquiv.trans g.faceEquiv := by
  ext q
  induction q using Quotient.inductionOn
  rfl

@[simp]
theorem toIso_faceEquiv {M N : PaperLib.RibbonGraph.{u}} (f : M.HeteroIso N) :
    f.toIso.faceEquiv = f.faceEquiv := by
  ext q
  induction q using Quotient.inductionOn with
  | _ d =>
    change f.toIso.faceEquiv (M.faceOf d) = f.faceEquiv (M.faceOf d)
    rw [PaperLib.RibbonGraph.Iso.faceEquiv_faceOf, faceEquiv_faceOf]
    rfl

@[simp]
theorem ofIso_faceEquiv {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N) :
    (ofIso f).faceEquiv = f.faceEquiv := by
  ext q
  induction q using Quotient.inductionOn with
  | _ d =>
    change (ofIso f).faceEquiv (M.faceOf d) = f.faceEquiv (M.faceOf d)
    rw [faceEquiv_faceOf, PaperLib.RibbonGraph.Iso.faceEquiv_faceOf]
    rfl

end HeteroIso

/-- Universe-lifting of a `Type 0` ribbon graph to `Type u`. -/
def ulift (M : PaperLib.RibbonGraph.{0}) : PaperLib.RibbonGraph.{u} where
  D := ULift.{u, 0} M.D
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.ulift.symm.permCongr M.rot
  edgeRev := Equiv.ulift.symm.permCongr M.edgeRev
  isPerfectMatching_edgeRev :=
    PerfectMatching.isPerfectMatching_permCongr Equiv.ulift.symm M.isPerfectMatching_edgeRev

/-- Canonical heterogeneous isomorphism between `M` and its universe lift `M.ulift.{u}`. -/
def uliftHeteroIso (M : PaperLib.RibbonGraph.{0}) : M.HeteroIso M.ulift.{u} where
  dart := Equiv.ulift.symm
  map_rot d := by
    change Equiv.ulift.symm (M.rot d) = (Equiv.ulift.symm.permCongr M.rot) (Equiv.ulift.symm d)
    simp [Equiv.permCongr_apply]
  map_edgeRev d := by
    change Equiv.ulift.symm (M.edgeRev d) =
      (Equiv.ulift.symm.permCongr M.edgeRev) (Equiv.ulift.symm d)
    simp [Equiv.permCongr_apply]

lemma heteroIso_invariants {M : PaperLib.RibbonGraph.{u}} {N : PaperLib.RibbonGraph.{v}}
    (f : M.HeteroIso N) :
    M.vertexCount = N.vertexCount ∧ M.edgeCount = N.edgeCount ∧
      M.faceCount = N.faceCount ∧ M.eulerChar = N.eulerChar ∧
      M.genus = N.genus ∧ (M.IsConnected ↔ N.IsConnected) := by
  have hV : M.vertexCount = N.vertexCount := by
    rw [M.vertexCount_eq_orbitCount, N.vertexCount_eq_orbitCount, ← f.permCongr_rot]
    exact (Equiv.orbitCount_permCongr f.dart M.rot).symm
  have hE : M.edgeCount = N.edgeCount := by
    have h1 := M.two_mul_edgeCount
    have h2 := N.two_mul_edgeCount
    rw [Fintype.card_congr f.dart] at h1
    omega
  have hF : M.faceCount = N.faceCount := Fintype.card_congr f.faceEquiv
  have hχ : M.eulerChar = N.eulerChar := by
    rw [M.eulerChar_def, N.eulerChar_def, hV, hE, hF]
  have hg : M.genus = N.genus := by
    rw [M.genus_def, N.genus_def, hχ]
  have hconn : M.IsConnected ↔ N.IsConnected := by
    rw [M.isConnected_iff, N.isConnected_iff]
    refine and_congr f.dart.nonempty_congr ?_
    have hmap : Subgroup.map f.dart.permCongrHom.toMonoidHom M.monodromyGroup =
        N.monodromyGroup := by
      rw [M.monodromyGroup_def, N.monodromyGroup_def, MonoidHom.map_closure, Set.image_pair]
      change Subgroup.closure {f.dart.permCongr M.rot, f.dart.permCongr M.edgeRev} =
        Subgroup.closure {N.rot, N.edgeRev}
      rw [f.permCongr_rot, f.permCongr_edgeRev]
    constructor <;> intro hpre <;> refine ⟨fun x y ↦ ?_⟩
    · obtain ⟨g, hg⟩ := hpre.exists_smul_eq (f.dart.symm x) (f.dart.symm y)
      refine ⟨⟨f.dart.permCongr g.1, hmap ▸ Subgroup.mem_map_of_mem _ g.2⟩, ?_⟩
      change f.dart (g.1 (f.dart.symm x)) = y
      have hg' : g.1 (f.dart.symm x) = f.dart.symm y := hg
      rw [hg', f.dart.apply_symm_apply]
    · obtain ⟨g, hg⟩ := hpre.exists_smul_eq (f.dart x) (f.dart y)
      have hmap' : Subgroup.map f.dart.symm.permCongrHom.toMonoidHom N.monodromyGroup =
          M.monodromyGroup := by
        rw [N.monodromyGroup_def, M.monodromyGroup_def, MonoidHom.map_closure, Set.image_pair]
        change Subgroup.closure {f.dart.symm.permCongr N.rot, f.dart.symm.permCongr N.edgeRev} =
          Subgroup.closure {M.rot, M.edgeRev}
        rw [← f.permCongr_rot, ← f.permCongr_edgeRev, ← Equiv.permCongr_symm,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      refine ⟨⟨f.dart.symm.permCongr g.1, hmap' ▸ Subgroup.mem_map_of_mem _ g.2⟩, ?_⟩
      change f.dart.symm (g.1 (f.dart x)) = y
      have hg' : g.1 (f.dart x) = f.dart y := hg
      rw [hg', f.dart.symm_apply_apply]
  exact ⟨hV, hE, hF, hχ, hg, hconn⟩

end PaperLib.RibbonGraph

namespace CombinatorialMap

open TauCeti PaperLib.RootedMap

/-! ### 2. Universe-Independent Classification Bijections -/

/-- Unoriented heterogeneous isomorphism between spherical graphs in arbitrary universes. -/
def SphericalGraph.HeteroIso (S₁ : SphericalGraph.{u}) (S₂ : SphericalGraph.{v}) :
    Prop :=
  Nonempty (S₁.map.HeteroIso S₂.map) ∨
    Nonempty (S₁.map.HeteroIso (PaperLib.RibbonGraph.mirror S₂.map))

lemma SphericalGraph.heteroIso_iff_iso (S₁ S₂ : SphericalGraph.{u}) :
    S₁.HeteroIso S₂ ↔ S₁.Iso S₂ := by
  constructor
  · rintro (⟨⟨f⟩⟩ | ⟨⟨f⟩⟩)
    · exact Or.inl ⟨f.toIso⟩
    · exact Or.inr ⟨f.toIso⟩
  · rintro (⟨⟨f⟩⟩ | ⟨⟨f⟩⟩)
    · exact Or.inl ⟨PaperLib.RibbonGraph.HeteroIso.ofIso f⟩
    · exact Or.inr ⟨PaperLib.RibbonGraph.HeteroIso.ofIso f⟩

/-- Unoriented outer-face-preserving heterogeneous isomorphism between planar graphs in arbitrary
universes. -/
def PlanarGraph.HeteroIso (P₁ : PlanarGraph.{u}) (P₂ : PlanarGraph.{v}) : Prop :=
  (∃ f : P₁.toSpherical.map.HeteroIso P₂.toSpherical.map,
    f.faceEquiv P₁.outerFace = P₂.outerFace) ∨
  (∃ f : P₁.toSpherical.map.HeteroIso (PaperLib.RibbonGraph.mirror P₂.toSpherical.map),
    PaperLib.RibbonGraph.mirrorFaceEquiv P₂.toSpherical.map (f.faceEquiv P₁.outerFace) =
      P₂.outerFace)

lemma PlanarGraph.heteroIso_iff_iso (P₁ P₂ : PlanarGraph.{u}) :
    P₁.HeteroIso P₂ ↔ P₁.Iso P₂ := by
  constructor
  · rintro (⟨f, hf⟩ | ⟨f, hf⟩)
    · exact Or.inl ⟨f.toIso, by rw [f.toIso_faceEquiv, hf]⟩
    · exact Or.inr ⟨f.toIso, by rw [f.toIso_faceEquiv, hf]⟩
  · rintro (⟨f, hf⟩ | ⟨f, hf⟩)
    · exact Or.inl ⟨PaperLib.RibbonGraph.HeteroIso.ofIso f,
        by rw [PaperLib.RibbonGraph.HeteroIso.ofIso_faceEquiv, hf]⟩
    · exact Or.inr ⟨PaperLib.RibbonGraph.HeteroIso.ofIso f,
        by rw [PaperLib.RibbonGraph.HeteroIso.ofIso_faceEquiv, hf]⟩

/-- Heterogeneous isomorphism from an `n`-edge ribbon graph `M` onto `dartRibbonGraph n` induced by
a dart bijection `e : M.D ≃ Fin (2 * n)` conjugating `M.edgeRev` to `dartEdgeInvolution n`. -/
def heteroIsoDartRibbonGraph {n : ℕ} (M : PaperLib.RibbonGraph.{u}) (e : M.D ≃ Fin (2 * n))
    (he : e.permCongr M.edgeRev = dartEdgeInvolution n) :
    M.HeteroIso (dartRibbonGraph n (e.permCongr M.rot)) where
  dart := e
  map_rot d := by
    have h1 : (e.permCongr M.rot) (e d) = e (M.rot d) := by
      rw [Equiv.permCongr_apply, e.symm_apply_apply]
    exact h1.symm
  map_edgeRev d := by
    have h1 : (e.permCongr M.edgeRev) (e d) = dartEdgeInvolution n (e d) :=
      congrFun (congrArg DFunLike.coe he) (e d)
    rw [Equiv.permCongr_apply, e.symm_apply_apply] at h1
    exact h1

/-- Canonical `Type 0` pointed ribbon graph representative of an `n`-edge spherical graph in
universe `u`. -/
noncomputable def sphericalToZero {n : ℕ} (hn : 0 < n) (S : SphericalGraph.{u})
    (hS : S.map.edgeCount = n) :
    {P : PointedRibbonGraph.{0} //
      P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n} :=
  let d₀ := Classical.choice (S.map.isConnected_iff.mp S.isConnected).1
  let ce := PointedRibbonGraph.canonEquivOfEq (P := ⟨S.map, d₀⟩) hS
  let σ : Perm (Fin (2 * n)) := ce.1.permCongr S.map.rot
  let hinv := PointedRibbonGraph.ribbonGraph_canon_invariants hS ce.1 ce.2.2
  ⟨pointedDartRibbonGraph hn σ, hinv.1.mp S.isConnected, hinv.2.symm.trans S.genus_eq_zero,
    edgeCount_dartRibbonGraph n σ⟩

/-- Heterogeneous ribbon-graph isomorphism from `S.map` to `(sphericalToZero hn S hS).1.map`. -/
noncomputable def sphericalToZeroHeteroIso {n : ℕ} (hn : 0 < n) (S : SphericalGraph.{u})
    (hS : S.map.edgeCount = n) :
    S.map.HeteroIso (sphericalToZero hn S hS).1.map :=
  let d₀ := Classical.choice (S.map.isConnected_iff.mp S.isConnected).1
  let ce := PointedRibbonGraph.canonEquivOfEq (P := ⟨S.map, d₀⟩) hS
  heteroIsoDartRibbonGraph S.map ce.1 ce.2.2

/-- Canonical `Type 0` pointed ribbon graph representative of an `n`-edge planar graph in
universe `u`, rooted at a dart incident to `P.outerFace`. -/
noncomputable def planarToZero {n : ℕ} (hn : 0 < n) (P : PlanarGraph.{u})
    (hP : P.toSpherical.map.edgeCount = n) :
    {Q : PointedRibbonGraph.{0} //
      Q.map.IsConnected ∧ Q.map.genus = 0 ∧ Q.map.edgeCount = n} :=
  let d₀ := Classical.choose (P.toSpherical.map.faceOf_surjective P.outerFace)
  let ce := PointedRibbonGraph.canonEquivOfEq (P := ⟨P.toSpherical.map, d₀⟩) hP
  let σ : Perm (Fin (2 * n)) := ce.1.permCongr P.toSpherical.map.rot
  let hinv := PointedRibbonGraph.ribbonGraph_canon_invariants hP ce.1 ce.2.2
  ⟨pointedDartRibbonGraph hn σ, hinv.1.mp P.toSpherical.isConnected,
    hinv.2.symm.trans P.toSpherical.genus_eq_zero, edgeCount_dartRibbonGraph n σ⟩

lemma planarToZero_heteroIso {n : ℕ} (hn : 0 < n) (P : PlanarGraph.{u})
    (hP : P.toSpherical.map.edgeCount = n) :
    ∃ f : P.toSpherical.map.HeteroIso (planarToZero hn P hP).1.map,
      f.faceEquiv P.outerFace =
        (planarToZero hn P hP).1.map.faceOf (planarToZero hn P hP).1.root := by
  let hd := P.toSpherical.map.faceOf_surjective P.outerFace
  let d₀ := Classical.choose hd
  have hd₀ : P.toSpherical.map.faceOf d₀ = P.outerFace := Classical.choose_spec hd
  let ce := PointedRibbonGraph.canonEquivOfEq (P := ⟨P.toSpherical.map, d₀⟩) hP
  let f : P.toSpherical.map.HeteroIso (planarToZero hn P hP).1.map :=
    heteroIsoDartRibbonGraph P.toSpherical.map ce.1 ce.2.2
  refine ⟨f, ?_⟩
  rw [← hd₀, f.faceEquiv_faceOf]
  exact congrArg (planarToZero hn P hP).1.map.faceOf (ce.2.1 (Nat.mul_pos (by omega) hn))

/-- Setoid of spherical graph isomorphism classes in universe `u`. -/
def SphericalGraph.typeSetoid (n : ℕ) :
    Setoid {S : SphericalGraph.{u} // S.map.edgeCount = n} where
  r S₁ S₂ := S₁.1.Iso S₂.1
  iseqv := ⟨fun S ↦ SphericalGraph.Iso.refl S.1,
    fun h ↦ SphericalGraph.Iso.symm h,
    fun h₁ h₂ ↦ SphericalGraph.Iso.trans h₁ h₂⟩

/-- Setoid of planar graph isomorphism classes in universe `u`. -/
def PlanarGraph.typeSetoid (n : ℕ) :
    Setoid {P : PlanarGraph.{u} // P.toSpherical.map.edgeCount = n} where
  r P₁ P₂ := P₁.1.Iso P₂.1
  iseqv := ⟨fun P ↦ PlanarGraph.Iso.refl P.1,
    fun h ↦ PlanarGraph.Iso.symm h,
    fun h₁ h₂ ↦ PlanarGraph.Iso.trans h₁ h₂⟩

/-- Project an `n`-edge spherical graph in universe `u` to its `SphericalGraphClass n`. -/
noncomputable def sphericalToClass {n : ℕ} (hn : 0 < n) (S : SphericalGraph.{u})
    (hS : S.map.edgeCount = n) : SphericalGraphClass n :=
  Quotient.mk (sphericalClassSetoid n)
    (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
      (Quotient.mk _ (sphericalToZero hn S hS)))

/-- Project an `n`-edge planar graph in universe `u` to its `PlanarGraphClass n`. -/
noncomputable def planarToClass {n : ℕ} (hn : 0 < n) (P : PlanarGraph.{u})
    (hP : P.toSpherical.map.edgeCount = n) : PlanarGraphClass n :=
  Quotient.mk (planarClassSetoid n)
    (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
      (Quotient.mk _ (planarToZero hn P hP)))

lemma sphericalToClass_eq_iff {n : ℕ} (hn : 0 < n)
    (S₁ S₂ : {S : SphericalGraph.{u} // S.map.edgeCount = n}) :
    sphericalToClass hn S₁.1 S₁.2 = sphericalToClass hn S₂.1 S₂.2 ↔ S₁.1.Iso S₂.1 := by
  change Quotient.mk (sphericalClassSetoid n) _ = Quotient.mk (sphericalClassSetoid n) _ ↔ _
  rw [Quotient.eq, sphericalRel_iff_areUnorientedIso]
  have f₁ := sphericalToZeroHeteroIso hn S₁.1 S₁.2
  have f₂ := sphericalToZeroHeteroIso hn S₂.1 S₂.2
  rw [← SphericalGraph.heteroIso_iff_iso]
  constructor
  · rintro (⟨⟨g⟩⟩ | ⟨⟨g⟩⟩)
    · exact Or.inl ⟨(f₁.trans (PaperLib.RibbonGraph.HeteroIso.ofIso g)).trans f₂.symm⟩
    · exact Or.inr ⟨(f₁.trans (PaperLib.RibbonGraph.HeteroIso.ofIso g)).trans f₂.mirror.symm⟩
  · rintro (⟨⟨g⟩⟩ | ⟨⟨g⟩⟩)
    · exact Or.inl ⟨((f₁.symm.trans g).trans f₂).toIso⟩
    · exact Or.inr ⟨((f₁.symm.trans g).trans f₂.mirror).toIso⟩

lemma planarToClass_eq_iff {n : ℕ} (hn : 0 < n)
    (P₁ P₂ : {P : PlanarGraph.{u} // P.toSpherical.map.edgeCount = n}) :
    planarToClass hn P₁.1 P₁.2 = planarToClass hn P₂.1 P₂.2 ↔ P₁.1.Iso P₂.1 := by
  change Quotient.mk (planarClassSetoid n) _ = Quotient.mk (planarClassSetoid n) _ ↔ _
  rw [Quotient.eq, planarRel_iff_planarIso]
  obtain ⟨f₁, hf₁⟩ := planarToZero_heteroIso hn P₁.1 P₁.2
  obtain ⟨f₂, hf₂⟩ := planarToZero_heteroIso hn P₂.1 P₂.2
  constructor
  · rintro (⟨b, hb⟩ | ⟨b, hb⟩)
    · let b' : (planarToZero hn P₁.1 P₁.2).1.map.Iso (planarToZero hn P₂.1 P₂.2).1.map := b
      have hb' : b'.faceEquiv
          ((planarToZero hn P₁.1 P₁.2).1.map.faceOf (planarToZero hn P₁.1 P₁.2).1.root) =
          (planarToZero hn P₂.1 P₂.2).1.map.faceOf (planarToZero hn P₂.1 P₂.2).1.root := hb
      rw [← PlanarGraph.heteroIso_iff_iso]
      refine Or.inl ⟨(f₁.trans (PaperLib.RibbonGraph.HeteroIso.ofIso b')).trans f₂.symm, ?_⟩
      rw [PaperLib.RibbonGraph.HeteroIso.faceEquiv_trans,
        PaperLib.RibbonGraph.HeteroIso.faceEquiv_trans,
        PaperLib.RibbonGraph.HeteroIso.ofIso_faceEquiv,
          PaperLib.RibbonGraph.HeteroIso.faceEquiv_symm]
      dsimp only [Equiv.trans_apply]
      rw [hf₁, hb', ← hf₂, f₂.faceEquiv.symm_apply_apply]
    · let b' : (planarToZero hn P₁.1 P₁.2).1.map.Iso
          (PaperLib.RibbonGraph.mirror (planarToZero hn P₂.1 P₂.2).1.map) := b
      have hb' : PaperLib.RibbonGraph.mirrorFaceEquiv (planarToZero hn P₂.1 P₂.2).1.map
          (b'.faceEquiv
            ((planarToZero hn P₁.1 P₁.2).1.map.faceOf (planarToZero hn P₁.1 P₁.2).1.root)) =
          (planarToZero hn P₂.1 P₂.2).1.map.faceOf (planarToZero hn P₂.1 P₂.2).1.root := hb
      have hb'' : b'.faceEquiv
            ((planarToZero hn P₁.1 P₁.2).1.map.faceOf (planarToZero hn P₁.1 P₁.2).1.root) =
          (PaperLib.RibbonGraph.mirrorFaceEquiv (planarToZero hn P₂.1 P₂.2).1.map).symm
            ((planarToZero hn P₂.1 P₂.2).1.map.faceOf (planarToZero hn P₂.1 P₂.2).1.root) :=
        (Equiv.eq_symm_apply _).mpr hb'
      rw [← PlanarGraph.heteroIso_iff_iso]
      refine Or.inr ⟨(f₁.trans (PaperLib.RibbonGraph.HeteroIso.ofIso b')).trans f₂.mirror.symm, ?_⟩
      rw [PaperLib.RibbonGraph.HeteroIso.faceEquiv_trans,
        PaperLib.RibbonGraph.HeteroIso.faceEquiv_trans,
        PaperLib.RibbonGraph.HeteroIso.ofIso_faceEquiv,
          PaperLib.RibbonGraph.HeteroIso.faceEquiv_symm]
      dsimp only [Equiv.trans_apply]
      rw [hf₁, hb'']
      obtain ⟨d, hd⟩ := (PaperLib.RibbonGraph.mirror
          (planarToZero hn P₂.1 P₂.2).1.map).faceOf_surjective
        ((PaperLib.RibbonGraph.mirrorFaceEquiv (planarToZero hn P₂.1 P₂.2).1.map).symm
          ((planarToZero hn P₂.1 P₂.2).1.map.faceOf (planarToZero hn P₂.1 P₂.2).1.root))
      rw [← hd]
      let P2z := (planarToZero hn P₂.1 P₂.2).1.map
      let d' : P2z.D := d
      have hsym : f₂.mirror.faceEquiv.symm ((PaperLib.RibbonGraph.mirror P2z).faceOf d) =
          (PaperLib.RibbonGraph.mirror P₂.1.toSpherical.map).faceOf (f₂.dart.symm d') :=
        f₂.mirror.faceEquiv_symm_faceOf d
      rw [hsym]
      have hmir2 : PaperLib.RibbonGraph.mirrorFaceEquiv P₂.1.toSpherical.map
          ((PaperLib.RibbonGraph.mirror P₂.1.toSpherical.map).faceOf (f₂.dart.symm d')) =
          P₂.1.toSpherical.map.faceOf (P₂.1.toSpherical.map.rot⁻¹ (f₂.dart.symm d')) :=
        PaperLib.RibbonGraph.mirrorFaceEquiv_faceOf_rot_inv P₂.1.toSpherical.map (f₂.dart.symm d')
      rw [hmir2]
      have hrot : P₂.1.toSpherical.map.rot⁻¹ (f₂.dart.symm d') =
          f₂.dart.symm (P2z.rot⁻¹ d') :=
        f₂.dart.injective <| by
          rw [f₂.dart.apply_symm_apply]
          exact f₂.map_rot.inverses_right P₂.1.toSpherical.map.rot.right_inv
            P2z.rot.left_inv (f₂.dart.symm d') |>.trans
            (congrArg (fun x ↦ P2z.rot⁻¹ x) (f₂.dart.apply_symm_apply d'))
      rw [hrot]
      change f₂.faceEquiv.symm (P2z.faceOf (P2z.rot⁻¹ d')) = P₂.1.outerFace
      rw [← PaperLib.RibbonGraph.mirrorFaceEquiv_faceOf_rot_inv P2z d', hd,
        Equiv.apply_symm_apply, ← hf₂, f₂.faceEquiv.symm_apply_apply]
  · rw [← PlanarGraph.heteroIso_iff_iso]
    rintro (⟨b, hb⟩ | ⟨b, hb⟩)
    · refine Or.inl ⟨((f₁.symm.trans b).trans f₂).toIso, ?_⟩
      simp only [pointedToPlanarGraph_toSpherical_map, pointedToPlanarGraph_outerFace]
      rw [PaperLib.RibbonGraph.HeteroIso.toIso_faceEquiv]
      change f₂.faceEquiv (b.faceEquiv (f₁.symm.faceEquiv
        ((planarToZero hn P₁.1 P₁.2).1.map.faceOf (planarToZero hn P₁.1 P₁.2).1.root))) =
        (planarToZero hn P₂.1 P₂.2).1.map.faceOf (planarToZero hn P₂.1 P₂.2).1.root
      rw [PaperLib.RibbonGraph.HeteroIso.faceEquiv_symm, ← hf₁, f₁.faceEquiv.symm_apply_apply, hb,
        hf₂]
    · refine Or.inr ⟨((f₁.symm.trans b).trans f₂.mirror).toIso, ?_⟩
      simp only [pointedToPlanarGraph_toSpherical_map, pointedToPlanarGraph_outerFace]
      rw [PaperLib.RibbonGraph.HeteroIso.toIso_faceEquiv]
      change PaperLib.RibbonGraph.mirrorFaceEquiv (planarToZero hn P₂.1 P₂.2).1.map
        (f₂.mirror.faceEquiv (b.faceEquiv (f₁.symm.faceEquiv
          ((planarToZero hn P₁.1 P₁.2).1.map.faceOf (planarToZero hn P₁.1 P₁.2).1.root)))) =
        (planarToZero hn P₂.1 P₂.2).1.map.faceOf (planarToZero hn P₂.1 P₂.2).1.root
      rw [PaperLib.RibbonGraph.HeteroIso.faceEquiv_symm, ← hf₁, f₁.faceEquiv.symm_apply_apply]
      obtain ⟨d, hd⟩ := (PaperLib.RibbonGraph.mirror P₂.1.toSpherical.map).faceOf_surjective
        (b.faceEquiv P₁.1.outerFace)
      rw [← hd] at hb ⊢
      let d' : P₂.1.toSpherical.map.D := d
      have hmir1 : PaperLib.RibbonGraph.mirrorFaceEquiv P₂.1.toSpherical.map
          ((PaperLib.RibbonGraph.mirror P₂.1.toSpherical.map).faceOf d) =
          P₂.1.toSpherical.map.faceOf (P₂.1.toSpherical.map.rot⁻¹ d') :=
        PaperLib.RibbonGraph.mirrorFaceEquiv_faceOf_rot_inv P₂.1.toSpherical.map d'
      rw [hmir1] at hb
      let P2z := (planarToZero hn P₂.1 P₂.2).1.map
      have hsym :
          f₂.mirror.faceEquiv ((PaperLib.RibbonGraph.mirror P₂.1.toSpherical.map).faceOf d) =
          (PaperLib.RibbonGraph.mirror P2z).faceOf (f₂.dart d') :=
        f₂.mirror.faceEquiv_faceOf d
      rw [hsym]
      have hmir2 : PaperLib.RibbonGraph.mirrorFaceEquiv P2z
          ((PaperLib.RibbonGraph.mirror P2z).faceOf (f₂.dart d')) =
          P2z.faceOf (P2z.rot⁻¹ (f₂.dart d')) :=
        PaperLib.RibbonGraph.mirrorFaceEquiv_faceOf_rot_inv P2z (f₂.dart d')
      rw [hmir2]
      have hrot : P2z.rot⁻¹ (f₂.dart d') = f₂.dart (P₂.1.toSpherical.map.rot⁻¹ d') :=
        (f₂.map_rot.inverses_right P₂.1.toSpherical.map.rot.right_inv
          P2z.rot.left_inv d').symm
      rw [hrot]
      change f₂.faceEquiv (P₂.1.toSpherical.map.faceOf (P₂.1.toSpherical.map.rot⁻¹ d')) =
        P2z.faceOf (planarToZero hn P₂.1 P₂.2).1.root
      rw [hb, hf₂]

/-- **Universe-independent classification of spherical graphs (`n ≥ 1`).** -/
noncomputable def SphericalGraph.equivClass {n : ℕ} (hn : 0 < n) :
    Quotient (SphericalGraph.typeSetoid.{u} n) ≃ SphericalGraphClass n where
  toFun := Quotient.lift (fun S ↦ sphericalToClass hn S.1 S.2)
    fun S₁ S₂ h ↦ (sphericalToClass_eq_iff hn S₁ S₂).mpr h
  invFun := Quotient.lift
    (fun x ↦
      let P := (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn |>.symm x).out
      let M := P.1.map.ulift.{u}
      have hinv := PaperLib.RibbonGraph.heteroIso_invariants P.1.map.uliftHeteroIso.{u}
      Quotient.mk (SphericalGraph.typeSetoid.{u} n)
        ⟨⟨M, (M.isPlanar_iff).mpr ⟨hinv.2.2.2.2.2.mp P.2.1, hinv.2.2.2.2.1.symm.trans P.2.2.1⟩⟩,
         hinv.2.1.symm.trans P.2.2.2⟩)
    fun x y h ↦ by
      apply Quotient.sound
      change (sphericalClassSetoid n).r x y at h
      rw [sphericalClassSetoid_r hn] at h
      let e := PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
      have h' : (sphericalClassSetoid n).r (e (Quotient.mk _ (e.symm x).out))
          (e (Quotient.mk _ (e.symm y).out)) := by
        rw [sphericalClassSetoid_r hn, Quotient.out_eq, Quotient.out_eq,
          e.apply_symm_apply, e.apply_symm_apply]
        exact h
      rw [sphericalRel_iff_areUnorientedIso] at h'
      change SphericalGraph.Iso _ _
      rw [← SphericalGraph.heteroIso_iff_iso]
      have hx := (e.symm x).out.1.map.uliftHeteroIso.{u}
      have hy := (e.symm y).out.1.map.uliftHeteroIso.{u}
      rcases h' with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
      · exact Or.inl ⟨(hx.symm.trans (PaperLib.RibbonGraph.HeteroIso.ofIso g)).trans hy⟩
      · exact Or.inr ⟨(hx.symm.trans (PaperLib.RibbonGraph.HeteroIso.ofIso g)).trans hy.mirror⟩
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ S =>
      apply Quotient.sound
      let e := PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
      have h0 : (sphericalClassSetoid n).r
          (e (Quotient.mk _ (e.symm (e (Quotient.mk _ (sphericalToZero hn S.1 S.2)))).out))
          (e (Quotient.mk _ (sphericalToZero hn S.1 S.2))) := by
        rw [sphericalClassSetoid_r hn, Quotient.out_eq, e.apply_symm_apply]
        exact Relation.EqvGen.refl _
      rw [sphericalRel_iff_areUnorientedIso] at h0
      change SphericalGraph.Iso _ S.1
      rw [← SphericalGraph.heteroIso_iff_iso]
      have h1 :=
        (e.symm (e (Quotient.mk _ (sphericalToZero hn S.1 S.2)))).out.1.map.uliftHeteroIso.{u}
      have h2 := sphericalToZeroHeteroIso hn S.1 S.2
      rcases h0 with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
      · exact Or.inl ⟨(h1.symm.trans (PaperLib.RibbonGraph.HeteroIso.ofIso g)).trans h2.symm⟩
      · exact Or.inr ⟨(h1.symm.trans (PaperLib.RibbonGraph.HeteroIso.ofIso g)).trans h2.symm.mirror⟩
  right_inv C := by
    induction C using Quotient.inductionOn with
    | _ x =>
      let e := PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
      obtain ⟨q, rfl⟩ := e.surjective x
      induction q using Quotient.inductionOn with
      | _ P =>
        apply Quotient.sound
        dsimp only [e]
        rw [Equiv.symm_apply_apply]
        change (sphericalClassSetoid n).r _ _
        rw [sphericalRel_iff_areUnorientedIso]
        let P' := (Quotient.mk (PointedRibbonGraph.pointedTypeSetoid.{0} 0 n) P).out
        have hinv := PaperLib.RibbonGraph.heteroIso_invariants P'.1.map.uliftHeteroIso.{u}
        have h1 := sphericalToZeroHeteroIso hn
          { map := P'.1.map.ulift.{u},
            isPlanar := (P'.1.map.ulift.{u}.isPlanar_iff).mpr
              ⟨hinv.2.2.2.2.2.mp P'.2.1, hinv.2.2.2.2.1.symm.trans P'.2.2.1⟩ }
          (hinv.2.1.symm.trans P'.2.2.2)
        have h2 := P'.1.map.uliftHeteroIso.{u}
        obtain ⟨g0⟩ := Quotient.exact
          (Quotient.out_eq (Quotient.mk (PointedRibbonGraph.pointedTypeSetoid.{0} 0 n) P))
        exact Or.inl ⟨((h1.symm.trans h2.symm).toIso).trans g0.toIso⟩

/-- **Universe-independent classification of planar graphs (`n ≥ 1`).** -/
noncomputable def PlanarGraph.equivClass {n : ℕ} (hn : 0 < n) :
    Quotient (PlanarGraph.typeSetoid.{u} n) ≃ PlanarGraphClass n where
  toFun := Quotient.lift (fun P ↦ planarToClass hn P.1 P.2)
    fun P₁ P₂ h ↦ (planarToClass_eq_iff hn P₁ P₂).mpr h
  invFun := Quotient.lift
    (fun x ↦
      let P := (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn |>.symm x).out
      let M := P.1.map.ulift.{u}
      have hinv := PaperLib.RibbonGraph.heteroIso_invariants P.1.map.uliftHeteroIso.{u}
      let S : SphericalGraph.{u} :=
        ⟨M, (M.isPlanar_iff).mpr ⟨hinv.2.2.2.2.2.mp P.2.1, hinv.2.2.2.2.1.symm.trans P.2.2.1⟩⟩
      let Pl : PlanarGraph.{u} :=
        ⟨S, P.1.map.uliftHeteroIso.{u}.faceEquiv (P.1.map.faceOf P.1.root)⟩
      Quotient.mk (PlanarGraph.typeSetoid.{u} n) ⟨Pl, hinv.2.1.symm.trans P.2.2.2⟩)
    fun x y h ↦ by
      apply Quotient.sound
      change (planarClassSetoid n).r x y at h
      rw [planarClassSetoid_r hn] at h
      let e := PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
      have h' : (planarClassSetoid n).r (e (Quotient.mk _ (e.symm x).out))
          (e (Quotient.mk _ (e.symm y).out)) := by
        rw [planarClassSetoid_r hn, Quotient.out_eq, Quotient.out_eq,
          e.apply_symm_apply, e.apply_symm_apply]
        exact h
      rw [planarRel_iff_planarIso] at h'
      change PlanarGraph.Iso _ _
      rw [← PlanarGraph.heteroIso_iff_iso]
      let hx := (e.symm x).out.1.map.uliftHeteroIso.{u}
      let hy := (e.symm y).out.1.map.uliftHeteroIso.{u}
      rcases h' with ⟨g, hg⟩ | ⟨g, hg⟩
      · let g' : (e.symm x).out.1.map.Iso (e.symm y).out.1.map := g
        have hg' : g'.faceEquiv ((e.symm x).out.1.map.faceOf (e.symm x).out.1.root) =
            (e.symm y).out.1.map.faceOf (e.symm y).out.1.root := hg
        refine Or.inl ⟨(hx.symm.trans (PaperLib.RibbonGraph.HeteroIso.ofIso g')).trans hy, ?_⟩
        rw [PaperLib.RibbonGraph.HeteroIso.faceEquiv_trans,
          PaperLib.RibbonGraph.HeteroIso.faceEquiv_trans,
          PaperLib.RibbonGraph.HeteroIso.ofIso_faceEquiv,
            PaperLib.RibbonGraph.HeteroIso.faceEquiv_symm]
        dsimp only [Equiv.trans_apply]
        rw [hx.faceEquiv.symm_apply_apply, hg']
      · let g' : (e.symm x).out.1.map.Iso (PaperLib.RibbonGraph.mirror (e.symm y).out.1.map) := g
        have hg' : PaperLib.RibbonGraph.mirrorFaceEquiv (e.symm y).out.1.map
            (g'.faceEquiv ((e.symm x).out.1.map.faceOf (e.symm x).out.1.root)) =
            (e.symm y).out.1.map.faceOf (e.symm y).out.1.root := hg
        refine Or.inr ⟨(hx.symm.trans (PaperLib.RibbonGraph.HeteroIso.ofIso g')).trans hy.mirror,
          ?_⟩
        rw [PaperLib.RibbonGraph.HeteroIso.faceEquiv_trans,
          PaperLib.RibbonGraph.HeteroIso.faceEquiv_trans,
          PaperLib.RibbonGraph.HeteroIso.ofIso_faceEquiv,
            PaperLib.RibbonGraph.HeteroIso.faceEquiv_symm]
        dsimp only [Equiv.trans_apply]
        rw [hx.faceEquiv.symm_apply_apply, ← hg']
        obtain ⟨d', hd'⟩ :=
          (PaperLib.RibbonGraph.mirror (e.symm y).out.1.map).faceOf_surjective
            (g'.faceEquiv ((e.symm x).out.1.map.faceOf (e.symm x).out.1.root))
        rw [← hd']
        let My := (e.symm y).out.1.map
        let d'' : My.D := d'
        have hmir1 : PaperLib.RibbonGraph.mirrorFaceEquiv My
            ((PaperLib.RibbonGraph.mirror My).faceOf d') = My.faceOf (My.rot⁻¹ d'') :=
          PaperLib.RibbonGraph.mirrorFaceEquiv_faceOf_rot_inv My d''
        rw [hmir1]
        have hsym : hy.mirror.faceEquiv ((PaperLib.RibbonGraph.mirror My).faceOf d') =
            (PaperLib.RibbonGraph.mirror (My.ulift.{u})).faceOf (hy.dart d'') :=
          hy.mirror.faceEquiv_faceOf d'
        rw [hsym]
        have hmir2 : PaperLib.RibbonGraph.mirrorFaceEquiv (My.ulift.{u})
            ((PaperLib.RibbonGraph.mirror (My.ulift.{u})).faceOf (hy.dart d'')) =
            (My.ulift.{u}).faceOf ((My.ulift.{u}).rot⁻¹ (hy.dart d'')) :=
          PaperLib.RibbonGraph.mirrorFaceEquiv_faceOf_rot_inv (My.ulift.{u}) (hy.dart d'')
        rw [hmir2, hy.faceEquiv_faceOf]
        congr 1
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ Pl =>
      apply Quotient.sound
      let e := PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
      have h0 : (planarClassSetoid n).r
          (e (Quotient.mk _ (e.symm (e (Quotient.mk _ (planarToZero hn Pl.1 Pl.2)))).out))
          (e (Quotient.mk _ (planarToZero hn Pl.1 Pl.2))) := by
        rw [planarClassSetoid_r hn, Quotient.out_eq, e.apply_symm_apply]
        exact Relation.EqvGen.refl _
      rw [planarRel_iff_planarIso] at h0
      change PlanarGraph.Iso _ Pl.1
      rw [← PlanarGraph.heteroIso_iff_iso]
      let P := (e.symm (e (Quotient.mk _ (planarToZero hn Pl.1 Pl.2)))).out
      let h1 := P.1.map.uliftHeteroIso.{u}
      obtain ⟨h2, hh2⟩ := planarToZero_heteroIso hn Pl.1 Pl.2
      rcases h0 with ⟨g, hg⟩ | ⟨g, hg⟩
      · dsimp only [e] at hg
        let g' : P.1.map.Iso (planarToZero hn Pl.1 Pl.2).1.map := g
        have hg' : g'.faceEquiv (P.1.map.faceOf P.1.root) =
            (planarToZero hn Pl.1 Pl.2).1.map.faceOf (planarToZero hn Pl.1 Pl.2).1.root := hg
        refine Or.inl ⟨(h1.symm.trans (PaperLib.RibbonGraph.HeteroIso.ofIso g')).trans h2.symm, ?_⟩
        rw [PaperLib.RibbonGraph.HeteroIso.faceEquiv_trans,
          PaperLib.RibbonGraph.HeteroIso.faceEquiv_trans,
          PaperLib.RibbonGraph.HeteroIso.ofIso_faceEquiv,
            PaperLib.RibbonGraph.HeteroIso.faceEquiv_symm,
          PaperLib.RibbonGraph.HeteroIso.faceEquiv_symm]
        dsimp only [Equiv.trans_apply]
        rw [h1.faceEquiv.symm_apply_apply, hg', ← hh2, h2.faceEquiv.symm_apply_apply]
      · dsimp only [e] at hg
        let g' : P.1.map.Iso (PaperLib.RibbonGraph.mirror (planarToZero hn Pl.1 Pl.2).1.map) := g
        have hg' : PaperLib.RibbonGraph.mirrorFaceEquiv (planarToZero hn Pl.1 Pl.2).1.map
            (g'.faceEquiv (P.1.map.faceOf P.1.root)) =
            (planarToZero hn Pl.1 Pl.2).1.map.faceOf (planarToZero hn Pl.1 Pl.2).1.root := hg
        refine Or.inr ⟨(h1.symm.trans (PaperLib.RibbonGraph.HeteroIso.ofIso g')).trans
          h2.symm.mirror, ?_⟩
        rw [PaperLib.RibbonGraph.HeteroIso.faceEquiv_trans,
          PaperLib.RibbonGraph.HeteroIso.faceEquiv_trans,
          PaperLib.RibbonGraph.HeteroIso.ofIso_faceEquiv,
            PaperLib.RibbonGraph.HeteroIso.faceEquiv_symm]
        dsimp only [Equiv.trans_apply]
        rw [h1.faceEquiv.symm_apply_apply]
        obtain ⟨d, hd⟩ := (PaperLib.RibbonGraph.mirror
            (planarToZero hn Pl.1 Pl.2).1.map).faceOf_surjective
          (g'.faceEquiv (P.1.map.faceOf P.1.root))
        rw [← hd] at hg' ⊢
        let P2z := (planarToZero hn Pl.1 Pl.2).1.map
        let d' : P2z.D := d
        have hmir1 : PaperLib.RibbonGraph.mirrorFaceEquiv P2z
            ((PaperLib.RibbonGraph.mirror P2z).faceOf d) = P2z.faceOf (P2z.rot⁻¹ d') :=
          PaperLib.RibbonGraph.mirrorFaceEquiv_faceOf_rot_inv P2z d'
        rw [hmir1] at hg'
        have hsym : h2.symm.mirror.faceEquiv ((PaperLib.RibbonGraph.mirror P2z).faceOf d) =
            (PaperLib.RibbonGraph.mirror Pl.1.toSpherical.map).faceOf (h2.dart.symm d') :=
          h2.symm.mirror.faceEquiv_faceOf d
        rw [hsym]
        have hmir2 : PaperLib.RibbonGraph.mirrorFaceEquiv Pl.1.toSpherical.map
            ((PaperLib.RibbonGraph.mirror Pl.1.toSpherical.map).faceOf (h2.dart.symm d')) =
            Pl.1.toSpherical.map.faceOf (Pl.1.toSpherical.map.rot⁻¹ (h2.dart.symm d')) :=
          PaperLib.RibbonGraph.mirrorFaceEquiv_faceOf_rot_inv Pl.1.toSpherical.map (h2.dart.symm d')
        rw [hmir2]
        have hrot : Pl.1.toSpherical.map.rot⁻¹ (h2.dart.symm d') =
            h2.dart.symm (P2z.rot⁻¹ d') := h2.dart.injective <| by
          rw [h2.dart.apply_symm_apply]
          have h' := h2.map_rot.inverses_right Pl.1.toSpherical.map.rot.right_inv
            P2z.rot.left_inv (h2.dart.symm d')
          rw [h2.dart.apply_symm_apply] at h'
          exact h'
        rw [hrot]
        change h2.faceEquiv.symm (P2z.faceOf (P2z.rot⁻¹ d')) = Pl.1.outerFace
        rw [hg', ← hh2, h2.faceEquiv.symm_apply_apply]
  right_inv C := by
    induction C using Quotient.inductionOn with
    | _ x =>
      let e := PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
      obtain ⟨q, rfl⟩ := e.surjective x
      induction q using Quotient.inductionOn with
      | _ P =>
        apply Quotient.sound
        dsimp only [e]
        rw [Equiv.symm_apply_apply]
        change (planarClassSetoid n).r _ _
        rw [planarRel_iff_planarIso]
        let P' := (Quotient.mk (PointedRibbonGraph.pointedTypeSetoid.{0} 0 n) P).out
        have hinv := PaperLib.RibbonGraph.heteroIso_invariants P'.1.map.uliftHeteroIso.{u}
        obtain ⟨h1, hh1⟩ := planarToZero_heteroIso hn
          { toSpherical :=
              { map := P'.1.map.ulift.{u},
                isPlanar := (P'.1.map.ulift.{u}.isPlanar_iff).mpr
                  ⟨hinv.2.2.2.2.2.mp P'.2.1, hinv.2.2.2.2.1.symm.trans P'.2.2.1⟩ },
            outerFace := P'.1.map.uliftHeteroIso.{u}.faceEquiv (P'.1.map.faceOf P'.1.root) }
          (hinv.2.1.symm.trans P'.2.2.2)
        let h2 := P'.1.map.uliftHeteroIso.{u}
        obtain ⟨g0⟩ := Quotient.exact
          (Quotient.out_eq (Quotient.mk (PointedRibbonGraph.pointedTypeSetoid.{0} 0 n) P))
        refine Or.inl ⟨((h1.symm.trans h2.symm).toIso).trans g0.toIso, ?_⟩
        simp only [pointedToPlanarGraph_toSpherical_map, pointedToPlanarGraph_outerFace]
        rw [PaperLib.RibbonGraph.Iso.faceEquiv_trans,
          PaperLib.RibbonGraph.HeteroIso.toIso_faceEquiv]
        change g0.toIso.faceEquiv (h2.symm.faceEquiv (h1.symm.faceEquiv
          ((planarToZero hn _ _).1.map.faceOf (planarToZero hn _ _).1.root))) =
          P.1.map.faceOf P.1.root
        rw [PaperLib.RibbonGraph.HeteroIso.faceEquiv_symm,
          PaperLib.RibbonGraph.HeteroIso.faceEquiv_symm,
          ← hh1, h1.faceEquiv.symm_apply_apply, h2.faceEquiv.symm_apply_apply,
          g0.toIso.faceEquiv_faceOf]
        exact congrArg P.1.map.faceOf g0.map_root

/-! ### 3. Asymmetric Face-Orbit Fiber Decomposition -/

lemma faceOrbitToFun_mem {n : ℕ} (hn : 0 < n)
    (S : SphericalGraph.{u}) (hS : S.map.edgeCount = n) (f : S.map.Face) :
    (PlanarGraph.equivClass.{u} hn
      (Quotient.mk (PlanarGraph.typeSetoid.{u} n) ⟨⟨S, f⟩, hS⟩)).forgetOuterFace hn =
      SphericalGraph.equivClass.{u} hn
        (Quotient.mk (SphericalGraph.typeSetoid.{u} n) ⟨S, hS⟩) := by
  refine Quotient.sound ((sphericalRel_iff_areUnorientedIso hn _ _).mpr ?_)
  obtain ⟨h1, _⟩ := planarToZero_heteroIso hn ⟨S, f⟩ hS
  have h2 := sphericalToZeroHeteroIso hn S hS
  exact Or.inl ⟨(h1.symm.trans h2).toIso⟩

/-- Canonical equivalence between the asymmetric face orbits of a spherical graph `S` and the
fiber of `PlanarGraphClass n` over `[S]`. -/
noncomputable def SphericalGraph.faceOrbitEquivFiber {n : ℕ} (hn : 0 < n)
    (S : SphericalGraph.{u}) (hS : S.map.edgeCount = n) :
    S.FaceOrbit ≃
      {C : PlanarGraphClass n //
        C.forgetOuterFace hn =
          SphericalGraph.equivClass.{u} hn
            (Quotient.mk (SphericalGraph.typeSetoid.{u} n) ⟨S, hS⟩)} :=
  let toFun : S.FaceOrbit →
      {C : PlanarGraphClass n //
        C.forgetOuterFace hn =
          SphericalGraph.equivClass.{u} hn
            (Quotient.mk (SphericalGraph.typeSetoid.{u} n) ⟨S, hS⟩)} :=
    @Quotient.lift S.map.Face _ S.faceOrbitSetoid
      (fun f ↦ ⟨PlanarGraph.equivClass.{u} hn
          (Quotient.mk (PlanarGraph.typeSetoid.{u} n) ⟨⟨S, f⟩, hS⟩),
        faceOrbitToFun_mem hn S hS f⟩)
      fun _ _ h ↦ Subtype.ext
        (congrArg (PlanarGraph.equivClass.{u} hn)
          (Quotient.sound (s := PlanarGraph.typeSetoid.{u} n) h))
  Equiv.ofBijective toFun
    ⟨by
      intro q₁ q₂ h
      induction q₁ using Quotient.inductionOn with
      | _ f₁ =>
        induction q₂ using Quotient.inductionOn with
        | _ f₂ =>
          dsimp only [toFun] at h
          rw [Quotient.lift_mk (s := S.faceOrbitSetoid),
            Quotient.lift_mk (s := S.faceOrbitSetoid)] at h
          apply Quotient.sound
          exact Quotient.exact (s := PlanarGraph.typeSetoid.{u} n)
            ((PlanarGraph.equivClass.{u} hn).injective (Subtype.ext_iff.mp h)),
     by
      rintro ⟨C, hC⟩
      let q := (PlanarGraph.equivClass.{u} hn).symm C
      let Pl := q.out
      have hCeq : PlanarGraph.equivClass.{u} hn
          (Quotient.mk (PlanarGraph.typeSetoid.{u} n) Pl) = C := by
        rw [Quotient.out_eq, (PlanarGraph.equivClass.{u} hn).apply_symm_apply]
      have hforg : PlanarGraphClass.forgetOuterFace hn
          (PlanarGraph.equivClass.{u} hn
            (Quotient.mk (PlanarGraph.typeSetoid.{u} n) Pl)) =
          SphericalGraph.equivClass hn (Quotient.mk (SphericalGraph.typeSetoid.{u} n) ⟨S, hS⟩) := by
        rw [hCeq]
        exact hC
      change Quotient.mk (sphericalClassSetoid n) _ =
        Quotient.mk (sphericalClassSetoid n) _ at hforg
      rw [Quotient.eq, sphericalRel_iff_areUnorientedIso] at hforg
      obtain ⟨h1, _⟩ := planarToZero_heteroIso hn Pl.1 Pl.2
      have h2 := sphericalToZeroHeteroIso hn S hS
      have hiso : Pl.1.toSpherical.Iso S := by
        rw [← SphericalGraph.heteroIso_iff_iso]
        rcases hforg with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
        · exact Or.inl ⟨(h1.trans (PaperLib.RibbonGraph.HeteroIso.ofIso g)).trans h2.symm⟩
        · exact Or.inr ⟨(h1.trans (PaperLib.RibbonGraph.HeteroIso.ofIso g)).trans h2.symm.mirror⟩
      obtain ⟨f, hf⟩ : ∃ f : S.map.Face, PlanarGraph.Iso Pl.1 ⟨S, f⟩ := by
        rcases hiso with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
        · exact ⟨g.faceEquiv Pl.1.outerFace, Or.inl ⟨g, rfl⟩⟩
        · exact ⟨PaperLib.RibbonGraph.mirrorFaceEquiv S.map (g.faceEquiv Pl.1.outerFace),
            Or.inr ⟨g, rfl⟩⟩
      refine ⟨Quotient.mk S.faceOrbitSetoid f, Subtype.ext ?_⟩
      dsimp only [toFun]
      rw [Quotient.lift_mk (s := S.faceOrbitSetoid), ← hCeq]
      exact congrArg (PlanarGraph.equivClass.{u} hn)
        (Quotient.sound (s := PlanarGraph.typeSetoid.{u} n) hf.symm)⟩

/-- Exact cardinality of `PlanarGraphClass n` as the sum of asymmetric face-orbit counts over a
complete duplicate-free list of spherical graph representatives (`n ≥ 1`). -/
theorem card_planarGraphClass_eq_sum_faceOrbit {n : ℕ} (hn : 0 < n)
    [Fintype (PlanarGraphClass n)]
    (L : List (SphericalGraphClass n)) (hnodup : L.Nodup) (hmem : ∀ C, C ∈ L)
    (rep : ∀ C ∈ L, {S : SphericalGraph.{0} // S.map.edgeCount = n})
    (hrep : ∀ C (hC : C ∈ L),
      SphericalGraph.equivClass hn (Quotient.mk _ (rep C hC)) = C) :
    Fintype.card (PlanarGraphClass n) =
      (L.attach.map fun ⟨C, hC⟩ ↦ Nat.card (rep C hC).1.FaceOrbit).sum := by
  classical
  let eFib : PlanarGraphClass n ≃
      Σ x : {C : SphericalGraphClass n // C ∈ L},
        {P : PlanarGraphClass n // P.forgetOuterFace hn = x.1} :=
    { toFun := fun P ↦ ⟨⟨P.forgetOuterFace hn, hmem _⟩, ⟨P, rfl⟩⟩
      invFun := fun y ↦ y.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ ↦ rfl }
  rw [Fintype.card_congr eFib, Fintype.card_sigma]
  have hnodup' : L.attach.Nodup := List.nodup_attach.mpr hnodup
  have huniv : L.attach.toFinset = Finset.univ := by
    ext ⟨C, hC⟩
    simp
  have hsum_eq :
      (L.attach.map fun ⟨C, hC⟩ ↦ Nat.card (rep C hC).1.FaceOrbit).sum =
        ∑ x ∈ L.attach.toFinset, Nat.card (rep x.1 x.2).1.FaceOrbit :=
    (List.sum_toFinset
      (fun x : {C : SphericalGraphClass n // C ∈ L} ↦ Nat.card (rep x.1 x.2).1.FaceOrbit)
      hnodup').symm
  rw [hsum_eq, ← huniv]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases x with ⟨C, hC⟩
  have hfib_eq :
      {P : PlanarGraphClass n // P.forgetOuterFace hn = C} =
        {P : PlanarGraphClass n //
          P.forgetOuterFace hn = SphericalGraph.equivClass hn (Quotient.mk _ (rep C hC))} := by
    rw [hrep C hC]
  rw [← Nat.card_eq_fintype_card, hfib_eq]
  exact Nat.card_congr ((rep C hC).1.faceOrbitEquivFiber hn (rep C hC).2).symm

end CombinatorialMap
