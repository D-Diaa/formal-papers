module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching
public import TauCeti.Combinatorics.Graph.Serre.Basic

/-!
# Uncolored Finite Ribbon Graphs and Isomorphisms

An uncolored finite ribbon graph (combinatorial map or fatgraph) consists of a finite type `D` of
darts (half-edges), a permutation `rot` encoding the cyclic order of darts around vertices, and a
fixed-point-free involution `edgeRev` (`TauCeti.IsPerfectMatching`) pairing the two darts of each
edge. Its vertices, edges, and faces are the cycle quotients of `rot`, `edgeRev`, and
`facePerm = (edgeRev * rot)⁻¹`, respectively.

This module defines `PaperLib.RibbonGraph`, its cell quotients (`Vertex`, `Edge`, `Face`), the
underlying `SerreGraph` (`toSerreGraph`), orbit-count identities and dart-cardinality parity
(`2 * edgeCount = card D`), the monodromy group, connectedness, Euler characteristic, combinatorial
genus, planarity, and dart-level isomorphisms (`RibbonGraph.Iso`) with induced cell equivalences
and topological invariance.

## Main declarations

* `PaperLib.RibbonGraph`: uncolored finite ribbon graphs (combinatorial maps).
* `PaperLib.RibbonGraph.Vertex`, `PaperLib.RibbonGraph.vertexOf`,
  `PaperLib.RibbonGraph.vertexCount`,
  `PaperLib.RibbonGraph.Edge`, `PaperLib.RibbonGraph.edgeOf`, `PaperLib.RibbonGraph.edgeCount`,
  `PaperLib.RibbonGraph.Face`, `PaperLib.RibbonGraph.faceOf`, `PaperLib.RibbonGraph.faceCount`:
  cell quotients, incidence maps, and cell counts.
* `PaperLib.RibbonGraph.toSerreGraph`: underlying `SerreGraph` of a ribbon graph.
* `PaperLib.RibbonGraph.facePerm`, `PaperLib.RibbonGraph.monodromyGroup`,
  `PaperLib.RibbonGraph.IsConnected`, `PaperLib.RibbonGraph.eulerChar`,
  `PaperLib.RibbonGraph.genus`,
  `PaperLib.RibbonGraph.IsPlanar`: monodromy and topological invariants.
* `PaperLib.RibbonGraph.Iso`: dart-level isomorphism of ribbon graphs, with `vertexEquiv`,
  `edgeEquiv`, `faceEquiv`, `monodromyGroupEquiv`, and invariance of topological invariants.
-/

public section

namespace PaperLib

open TauCeti

universe u

/-! ### Uncolored finite ribbon graphs -/

/-- An uncolored finite ribbon graph (combinatorial map or fatgraph), encoded by a finite type `D`
of darts (half-edges), a vertex rotation permutation `rot`, and a fixed-point-free edge-reversal
involution `edgeRev`. -/
structure RibbonGraph : Type (u + 1) where
  /-- The finite type of darts (half-edges). -/
  D : Type u
  /-- Finiteness of the dart set. -/
  fintypeD : Fintype D
  /-- Decidable equality on darts. -/
  decidableEqD : DecidableEq D
  /-- The cyclic rotation of darts around vertices. -/
  rot : Equiv.Perm D
  /-- The fixed-point-free involution exchanging the two darts of each edge. -/
  edgeRev : Equiv.Perm D
  /-- Every edge pairs two distinct darts: `edgeRev` is a fixed-point-free involution. -/
  isPerfectMatching_edgeRev : IsPerfectMatching edgeRev

namespace RibbonGraph

attribute [instance] fintypeD decidableEqD

variable (M : RibbonGraph.{u})

/-- Reversing a dart twice returns the original dart. -/
@[simp, grind =]
theorem edgeRev_apply_apply (d : M.D) : M.edgeRev (M.edgeRev d) = d :=
  M.isPerfectMatching_edgeRev.apply_apply d

/-- The edge-reversal permutation of a ribbon graph is involutive. -/
theorem involutive_edgeRev : Function.Involutive M.edgeRev :=
  M.isPerfectMatching_edgeRev.involutive

/-- Every dart is distinct from its reverse dart. -/
@[simp]
theorem edgeRev_ne (d : M.D) : M.edgeRev d ≠ d :=
  M.isPerfectMatching_edgeRev.apply_ne d

/-- Squaring the edge-reversal involution gives the identity permutation. -/
theorem edgeRev_mul_self : M.edgeRev * M.edgeRev = 1 :=
  Equiv.ext M.edgeRev_apply_apply

/-- The inverse of the edge-reversal permutation is itself. -/
@[simp]
theorem edgeRev_inv : M.edgeRev⁻¹ = M.edgeRev :=
  inv_eq_iff_mul_eq_one.mpr M.edgeRev_mul_self

/-- Viewing `edgeRev` as an equivalence, its inverse is itself. -/
theorem edgeRev_symm : M.edgeRev.symm = M.edgeRev := by
  rw [← Equiv.Perm.inv_def, M.edgeRev_inv]

/-! ### Vertices, edges, underlying Serre graph, and faces -/

/-- A vertex of a ribbon graph is an orbit (cycle) of the vertex rotation `rot` on darts. -/
@[expose] def Vertex : Type u :=
  Quotient (Equiv.Perm.SameCycle.setoid M.rot)

/-- Computable finiteness of the vertex set of a ribbon graph. -/
instance instFintypeVertex : Fintype M.Vertex :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle M.rot)))

/-- Computable decidable equality on the vertices of a ribbon graph. -/
instance instDecidableEqVertex : DecidableEq M.Vertex :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle M.rot)))

/-- The vertex incident to a dart `d`, given by its `rot`-orbit. -/
@[expose] def vertexOf (d : M.D) : M.Vertex :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid M.rot) d

/-- Definitional characterization of `RibbonGraph.vertexOf`. -/
theorem vertexOf_def (d : M.D) :
    M.vertexOf d = Quotient.mk (Equiv.Perm.SameCycle.setoid M.rot) d := (rfl)

/-- Every vertex of a ribbon graph is the vertex of at least one dart. -/
theorem vertexOf_surjective : Function.Surjective M.vertexOf :=
  Quotient.mk_surjective

/-- Rotating a dart around its vertex preserves that vertex. -/
@[simp]
theorem vertexOf_rot (d : M.D) : M.vertexOf (M.rot d) = M.vertexOf d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl M.rot d))

/-- Two darts are incident to the same vertex iff they lie in the same cycle of `rot`. -/
theorem vertexOf_eq_vertexOf_iff {d d' : M.D} :
    M.vertexOf d = M.vertexOf d' ↔ M.rot.SameCycle d d' :=
  Quotient.eq

/-- The number of vertices of a ribbon graph. -/
@[expose] def vertexCount : ℕ :=
  Fintype.card M.Vertex

/-- Definitional characterization of `RibbonGraph.vertexCount`. -/
theorem vertexCount_def : M.vertexCount = Fintype.card M.Vertex := (rfl)

/-- The vertex count equals the number of orbits of the vertex rotation `rot`. -/
theorem vertexCount_eq_orbitCount : M.vertexCount = orbitCount M.rot := by
  rw [M.vertexCount_def, ← Nat.card_eq_fintype_card]
  exact (orbitCount_def M.rot).symm

/-- An unoriented edge of a ribbon graph is a pair `{d, edgeRev d}`, i.e. an orbit of `edgeRev`. -/
@[expose] def Edge : Type u :=
  Quotient (Equiv.Perm.SameCycle.setoid M.edgeRev)

/-- Computable finiteness of the edge set of a ribbon graph. -/
instance instFintypeEdge : Fintype M.Edge :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle M.edgeRev)))

/-- Computable decidable equality on the edges of a ribbon graph. -/
instance instDecidableEqEdge : DecidableEq M.Edge :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle M.edgeRev)))

/-- The unoriented edge underlying a dart `d`, given by its `edgeRev`-orbit. -/
@[expose] def edgeOf (d : M.D) : M.Edge :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid M.edgeRev) d

/-- Definitional characterization of `RibbonGraph.edgeOf`. -/
theorem edgeOf_def (d : M.D) :
    M.edgeOf d = Quotient.mk (Equiv.Perm.SameCycle.setoid M.edgeRev) d := (rfl)

/-- Every edge of a ribbon graph is represented by a dart. -/
theorem edgeOf_surjective : Function.Surjective M.edgeOf :=
  Quotient.mk_surjective

/-- A dart and its reverse determine the same unoriented edge. -/
@[simp]
theorem edgeOf_edgeRev (d : M.D) : M.edgeOf (M.edgeRev d) = M.edgeOf d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl M.edgeRev d))

/-- Two darts determine the same edge iff they are equal or mutually reverse. -/
theorem edgeOf_eq_edgeOf_iff {d d' : M.D} :
    M.edgeOf d = M.edgeOf d' ↔ d = d' ∨ d = M.edgeRev d' :=
  Quotient.eq.trans (M.involutive_edgeRev.sameCycle_iff d d')

/-- The number of unoriented edges of a ribbon graph. -/
@[expose] def edgeCount : ℕ :=
  Fintype.card M.Edge

/-- Definitional characterization of `RibbonGraph.edgeCount`. -/
theorem edgeCount_def : M.edgeCount = Fintype.card M.Edge := (rfl)

/-- The edge count equals the number of orbits of the edge-reversal involution `edgeRev`. -/
theorem edgeCount_eq_orbitCount : M.edgeCount = orbitCount M.edgeRev := by
  rw [M.edgeCount_def, ← Nat.card_eq_fintype_card]
  exact (orbitCount_def M.edgeRev).symm

/-- Twice the number of edges equals the number of darts. -/
theorem two_mul_edgeCount : 2 * M.edgeCount = Fintype.card M.D := by
  rw [M.edgeCount_eq_orbitCount, M.isPerfectMatching_edgeRev.two_mul_orbitCount,
    Nat.card_eq_fintype_card]

/-- The number of darts of any finite ribbon graph is even. -/
theorem even_card_D : Even (Fintype.card M.D) :=
  ⟨M.edgeCount, M.two_mul_edgeCount.symm.trans (two_mul M.edgeCount)⟩

/-- The underlying graph with edge reversal (`TauCeti.SerreGraph`) of a ribbon graph, forgetting
the cyclic vertex rotation while retaining vertices, darts, incidence, and `edgeRev`. -/
@[expose] def toSerreGraph : SerreGraph.{u, u} where
  V := M.Vertex
  E := M.D
  src := M.vertexOf
  rev := M.edgeRev
  rev_rev := M.edgeRev_apply_apply
  rev_ne := M.edgeRev_ne

/-- The source vertex of a dart in `M.toSerreGraph` is `M.vertexOf d`. -/
@[simp, grind =]
theorem toSerreGraph_src (d : M.D) : M.toSerreGraph.src d = M.vertexOf d := (rfl)

/-- The reverse of a dart in `M.toSerreGraph` is `M.edgeRev d`. -/
@[simp, grind =]
theorem toSerreGraph_rev (d : M.D) : M.toSerreGraph.rev d = M.edgeRev d := (rfl)

/-- The target vertex of a dart in `M.toSerreGraph` is the vertex of its reverse dart. -/
@[simp, grind =]
theorem toSerreGraph_tgt (d : M.D) : M.toSerreGraph.tgt d = M.vertexOf (M.edgeRev d) := (rfl)

/-- The face permutation `(edgeRev * rot)⁻¹` of a ribbon graph, matching the product-one convention
`facePerm * edgeRev * rot = 1` of `BipartiteRibbonGraph`. -/
@[expose] def facePerm : Equiv.Perm M.D :=
  (M.edgeRev * M.rot)⁻¹

/-- Definitional characterization of `RibbonGraph.facePerm`. -/
theorem facePerm_def : M.facePerm = (M.edgeRev * M.rot)⁻¹ := (rfl)

/-- The face permutation, edge reversal, and vertex rotation multiply to `1`. -/
@[simp]
theorem facePerm_mul_edgeRev_mul_rot : M.facePerm * M.edgeRev * M.rot = 1 := by
  rw [M.facePerm_def, mul_assoc, inv_mul_cancel]

/-- Explicit expansion `facePerm = rot⁻¹ * edgeRev` using involutivity of `edgeRev`. -/
theorem facePerm_eq_rot_inv_mul_edgeRev : M.facePerm = M.rot⁻¹ * M.edgeRev := by
  rw [M.facePerm_def, mul_inv_rev, M.edgeRev_inv]

/-- A face of a ribbon graph is an orbit of `facePerm` on darts. -/
@[expose] def Face : Type u :=
  Quotient (Equiv.Perm.SameCycle.setoid M.facePerm)

/-- Computable finiteness of the face set of a ribbon graph. -/
instance instFintypeFace : Fintype M.Face :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle M.facePerm)))

/-- Computable decidable equality on the faces of a ribbon graph. -/
instance instDecidableEqFace : DecidableEq M.Face :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle M.facePerm)))

/-- The face incident to a dart `d`, given by its `facePerm`-orbit. -/
@[expose] def faceOf (d : M.D) : M.Face :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid M.facePerm) d

/-- Definitional characterization of `RibbonGraph.faceOf`. -/
theorem faceOf_def (d : M.D) :
    M.faceOf d = Quotient.mk (Equiv.Perm.SameCycle.setoid M.facePerm) d := (rfl)

/-- Every face of a ribbon graph is represented by a dart. -/
theorem faceOf_surjective : Function.Surjective M.faceOf :=
  Quotient.mk_surjective

/-- Stepping along `facePerm` preserves the face of a dart. -/
@[simp]
theorem faceOf_facePerm (d : M.D) : M.faceOf (M.facePerm d) = M.faceOf d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl M.facePerm d))

/-- Two darts lie on the same face iff they lie in the same cycle of `facePerm`. -/
theorem faceOf_eq_faceOf_iff {d d' : M.D} :
    M.faceOf d = M.faceOf d' ↔ M.facePerm.SameCycle d d' :=
  Quotient.eq

/-- The number of faces of a ribbon graph. -/
@[expose] def faceCount : ℕ :=
  Fintype.card M.Face

/-- Definitional characterization of `RibbonGraph.faceCount`. -/
theorem faceCount_def : M.faceCount = Fintype.card M.Face := (rfl)

/-- The face count equals the number of orbits of `facePerm`. -/
theorem faceCount_eq_orbitCount : M.faceCount = orbitCount M.facePerm := by
  rw [M.faceCount_def, ← Nat.card_eq_fintype_card]
  exact (orbitCount_def M.facePerm).symm

/-- The face count equals the number of orbits of the boundary traversal `edgeRev * rot`. -/
theorem faceCount_eq_orbitCount_mul : M.faceCount = orbitCount (M.edgeRev * M.rot) := by
  rw [M.faceCount_eq_orbitCount, M.facePerm_def, Equiv.Perm.orbitCount_inv]

/-! ### Monodromy, connectedness, Euler characteristic, genus, and planarity -/

/-- The monodromy (or cartographic) group of a ribbon graph, generated by `rot` and `edgeRev`. -/
def monodromyGroup : Subgroup (Equiv.Perm M.D) :=
  Subgroup.closure {M.rot, M.edgeRev}

/-- Definitional characterization of `RibbonGraph.monodromyGroup`. -/
theorem monodromyGroup_def : M.monodromyGroup = Subgroup.closure {M.rot, M.edgeRev} := (rfl)

/-- The vertex rotation belongs to the monodromy group. -/
@[simp]
theorem rot_mem_monodromyGroup : M.rot ∈ M.monodromyGroup :=
  Subgroup.subset_closure (by simp)

/-- The edge-reversal involution belongs to the monodromy group. -/
@[simp]
theorem edgeRev_mem_monodromyGroup : M.edgeRev ∈ M.monodromyGroup :=
  Subgroup.subset_closure (by simp)

/-- The face permutation belongs to the monodromy group. -/
@[simp]
theorem facePerm_mem_monodromyGroup : M.facePerm ∈ M.monodromyGroup := by
  rw [M.facePerm_def]
  exact inv_mem (mul_mem M.edgeRev_mem_monodromyGroup M.rot_mem_monodromyGroup)

/-- A ribbon graph is connected when its dart set is nonempty and its monodromy group acts
transitively on darts. -/
def IsConnected : Prop :=
  Nonempty M.D ∧ MulAction.IsPretransitive M.monodromyGroup M.D

/-- Characterization of `RibbonGraph.IsConnected`. -/
@[grind =]
theorem isConnected_iff :
    M.IsConnected ↔ Nonempty M.D ∧ MulAction.IsPretransitive M.monodromyGroup M.D :=
  Iff.rfl

/-- The Euler characteristic `V - E + F` of the closed oriented surface determined by `M`. -/
@[expose] def eulerChar : ℤ :=
  (M.vertexCount : ℤ) - M.edgeCount + M.faceCount

/-- Definitional characterization of `RibbonGraph.eulerChar`. -/
theorem eulerChar_def : M.eulerChar = (M.vertexCount : ℤ) - M.edgeCount + M.faceCount := (rfl)

/-- The combinatorial genus `((2 - χ) / 2).toNat` of a ribbon graph; for a connected ribbon graph
this is the topological genus satisfying `2 - 2g = χ`. -/
@[expose] def genus : ℕ :=
  ((2 - M.eulerChar) / 2).toNat

/-- Definitional characterization of `RibbonGraph.genus`. -/
theorem genus_def : M.genus = ((2 - M.eulerChar) / 2).toNat := (rfl)

/-- A ribbon graph is planar (spherical) when it is connected and has combinatorial genus zero. -/
def IsPlanar : Prop :=
  M.IsConnected ∧ M.genus = 0

/-- Characterization of `RibbonGraph.IsPlanar`. -/
@[grind =]
theorem isPlanar_iff : M.IsPlanar ↔ M.IsConnected ∧ M.genus = 0 :=
  Iff.rfl

/-! ### Isomorphisms of ribbon graphs -/

/-- An isomorphism between two ribbon graphs is a dart bijection intertwining both `rot` and
`edgeRev`. -/
structure Iso (N : RibbonGraph.{u}) where
  /-- The bijection on darts. -/
  dart : M.D ≃ N.D
  /-- The vertex rotations are intertwined. -/
  map_rot : Function.Semiconj dart M.rot N.rot
  /-- The edge-reversal involutions are intertwined. -/
  map_edgeRev : Function.Semiconj dart M.edgeRev N.edgeRev

attribute [simp] Iso.map_rot Iso.map_edgeRev

namespace Iso

variable {M N P Q : RibbonGraph.{u}}

/-- Two ribbon-graph isomorphisms with the same dart equivalence are equal. -/
@[ext]
theorem ext {f g : M.Iso N} (hdart : f.dart = g.dart) : f = g := by
  cases f
  cases g
  simpa using hdart

/-- The identity isomorphism of a ribbon graph. -/
@[refl]
def refl (M : RibbonGraph.{u}) : M.Iso M where
  dart := Equiv.refl M.D
  map_rot d := congrArg M.rot (Equiv.refl_apply d)
  map_edgeRev d := congrArg M.edgeRev (Equiv.refl_apply d)

/-- The inverse of a ribbon-graph isomorphism. -/
@[symm]
def symm (f : M.Iso N) : N.Iso M where
  dart := f.dart.symm
  map_rot d := f.dart.injective <| by
    rw [f.map_rot, f.dart.apply_symm_apply, f.dart.apply_symm_apply]
  map_edgeRev d := f.dart.injective <| by
    rw [f.map_edgeRev, f.dart.apply_symm_apply, f.dart.apply_symm_apply]

/-- Composition of ribbon-graph isomorphisms. -/
@[trans]
def trans (f : M.Iso N) (g : N.Iso P) : M.Iso P where
  dart := f.dart.trans g.dart
  map_rot d := by rw [Equiv.trans_apply, f.map_rot, g.map_rot, Equiv.trans_apply]
  map_edgeRev d := by rw [Equiv.trans_apply, f.map_edgeRev, g.map_edgeRev, Equiv.trans_apply]

/-- The identity isomorphism fixes every dart. -/
@[simp]
theorem refl_dart_apply (d : M.D) : (refl M).dart d = d := (rfl)

/-- The inverse isomorphism acts on darts by the inverse equivalence. -/
@[simp]
theorem symm_dart_apply (f : M.Iso N) (d : N.D) : f.symm.dart d = f.dart.symm d := (rfl)

/-- A composite isomorphism acts on darts by composing the dart equivalences. -/
@[simp]
theorem trans_dart_apply (f : M.Iso N) (g : N.Iso P) (d : M.D) :
    (f.trans g).dart d = g.dart (f.dart d) := (rfl)

/-- Left identity law for isomorphism composition. -/
@[simp]
theorem refl_trans (f : M.Iso N) : (refl M).trans f = f := by
  ext
  rfl

/-- Right identity law for isomorphism composition. -/
@[simp]
theorem trans_refl (f : M.Iso N) : f.trans (refl N) = f := by
  ext
  rfl

/-- Left inverse law for isomorphism composition. -/
@[simp]
theorem symm_trans_self (f : M.Iso N) : f.symm.trans f = refl N := by
  ext d
  simp

/-- Right inverse law for isomorphism composition. -/
@[simp]
theorem trans_symm_self (f : M.Iso N) : f.trans f.symm = refl M := by
  ext d
  simp

/-- Associativity of isomorphism composition. -/
theorem trans_assoc (f : M.Iso N) (g : N.Iso P) (h : P.Iso Q) :
    (f.trans g).trans h = f.trans (g.trans h) := by
  ext
  rfl

/-- Conjugating the source vertex rotation along `f.dart` gives the target vertex rotation. -/
@[simp]
theorem permCongr_rot (f : M.Iso N) : f.dart.permCongr M.rot = N.rot := by
  ext d
  rw [Equiv.permCongr_apply, f.map_rot, f.dart.apply_symm_apply]

/-- Conjugating the source edge reversal along `f.dart` gives the target edge reversal. -/
@[simp]
theorem permCongr_edgeRev (f : M.Iso N) : f.dart.permCongr M.edgeRev = N.edgeRev := by
  ext d
  rw [Equiv.permCongr_apply, f.map_edgeRev, f.dart.apply_symm_apply]

/-- Conjugating the source face permutation along `f.dart` gives the target face permutation. -/
@[simp]
theorem permCongr_facePerm (f : M.Iso N) : f.dart.permCongr M.facePerm = N.facePerm := by
  rw [M.facePerm_def, N.facePerm_def]
  calc
    f.dart.permCongr (M.edgeRev * M.rot)⁻¹
      = (f.dart.permCongr (M.edgeRev * M.rot))⁻¹ := f.dart.permCongrHom.map_inv _
    _ = (N.edgeRev * N.rot)⁻¹ := by
      rw [f.dart.permCongr_mul, f.permCongr_edgeRev, f.permCongr_rot]

/-- A ribbon-graph isomorphism intertwines the face permutations. -/
@[simp]
theorem map_facePerm (f : M.Iso N) (d : M.D) :
    f.dart (M.facePerm d) = N.facePerm (f.dart d) := by
  rw [← f.permCongr_facePerm, Equiv.permCongr_apply, f.dart.symm_apply_apply]

/-- The equivalence of vertex sets induced by an isomorphism of ribbon graphs. -/
def vertexEquiv (f : M.Iso N) : M.Vertex ≃ N.Vertex :=
  Quotient.congr f.dart fun x y ↦ by
    rw [← f.permCongr_rot]
    exact (Equiv.Perm.sameCycle_permCongr M.rot f.dart).symm

/-- `vertexEquiv` sends the vertex of a dart `d` to the vertex of `f.dart d`. -/
@[simp]
theorem vertexEquiv_vertexOf (f : M.Iso N) (d : M.D) :
    f.vertexEquiv (M.vertexOf d) = N.vertexOf (f.dart d) := (rfl)

/-- The inverse of `vertexEquiv` sends the vertex of `d` to the vertex of `f.dart.symm d`. -/
@[simp]
theorem vertexEquiv_symm_vertexOf (f : M.Iso N) (d : N.D) :
    f.vertexEquiv.symm (N.vertexOf d) = M.vertexOf (f.dart.symm d) := (rfl)

/-- The identity isomorphism induces the identity equivalence on vertices. -/
@[simp]
theorem vertexEquiv_refl (M : RibbonGraph.{u}) :
    (refl M).vertexEquiv = Equiv.refl M.Vertex := by
  ext v
  induction v using Quotient.inductionOn
  rfl

/-- `vertexEquiv` respects composition of ribbon-graph isomorphisms. -/
theorem vertexEquiv_trans (f : M.Iso N) (g : N.Iso P) :
    (f.trans g).vertexEquiv = f.vertexEquiv.trans g.vertexEquiv := by
  ext v
  induction v using Quotient.inductionOn
  rfl

/-- The equivalence of edge sets induced by an isomorphism of ribbon graphs. -/
def edgeEquiv (f : M.Iso N) : M.Edge ≃ N.Edge :=
  Quotient.congr f.dart fun x y ↦ by
    rw [← f.permCongr_edgeRev]
    exact (Equiv.Perm.sameCycle_permCongr M.edgeRev f.dart).symm

/-- `edgeEquiv` sends the edge of a dart `d` to the edge of `f.dart d`. -/
@[simp]
theorem edgeEquiv_edgeOf (f : M.Iso N) (d : M.D) :
    f.edgeEquiv (M.edgeOf d) = N.edgeOf (f.dart d) := (rfl)

/-- The inverse of `edgeEquiv` sends the edge of `d` to the edge of `f.dart.symm d`. -/
@[simp]
theorem edgeEquiv_symm_edgeOf (f : M.Iso N) (d : N.D) :
    f.edgeEquiv.symm (N.edgeOf d) = M.edgeOf (f.dart.symm d) := (rfl)

/-- The identity isomorphism induces the identity equivalence on edges. -/
@[simp]
theorem edgeEquiv_refl (M : RibbonGraph.{u}) :
    (refl M).edgeEquiv = Equiv.refl M.Edge := by
  ext e
  induction e using Quotient.inductionOn
  rfl

/-- `edgeEquiv` respects composition of ribbon-graph isomorphisms. -/
theorem edgeEquiv_trans (f : M.Iso N) (g : N.Iso P) :
    (f.trans g).edgeEquiv = f.edgeEquiv.trans g.edgeEquiv := by
  ext e
  induction e using Quotient.inductionOn
  rfl

/-- The equivalence of face sets induced by an isomorphism of ribbon graphs. -/
def faceEquiv (f : M.Iso N) : M.Face ≃ N.Face :=
  Quotient.congr f.dart fun x y ↦ by
    rw [← f.permCongr_facePerm]
    exact (Equiv.Perm.sameCycle_permCongr M.facePerm f.dart).symm

/-- `faceEquiv` sends the face of a dart `d` to the face of `f.dart d`. -/
@[simp]
theorem faceEquiv_faceOf (f : M.Iso N) (d : M.D) :
    f.faceEquiv (M.faceOf d) = N.faceOf (f.dart d) := (rfl)

/-- The inverse of `faceEquiv` sends the face of `d` to the face of `f.dart.symm d`. -/
@[simp]
theorem faceEquiv_symm_faceOf (f : M.Iso N) (d : N.D) :
    f.faceEquiv.symm (N.faceOf d) = M.faceOf (f.dart.symm d) := (rfl)

/-- The identity isomorphism induces the identity equivalence on faces. -/
@[simp]
theorem faceEquiv_refl (M : RibbonGraph.{u}) :
    (refl M).faceEquiv = Equiv.refl M.Face := by
  ext q
  induction q using Quotient.inductionOn
  rfl

/-- `faceEquiv` respects composition of ribbon-graph isomorphisms. -/
theorem faceEquiv_trans (f : M.Iso N) (g : N.Iso P) :
    (f.trans g).faceEquiv = f.faceEquiv.trans g.faceEquiv := by
  ext q
  induction q using Quotient.inductionOn
  rfl

/-- Conjugation by `f.dart` maps the monodromy group of `M` onto that of `N`. -/
@[simp]
theorem map_monodromyGroup (f : M.Iso N) :
    M.monodromyGroup.map f.dart.permCongrHom = N.monodromyGroup := by
  rw [M.monodromyGroup_def, N.monodromyGroup_def, MonoidHom.map_closure]
  simp

/-- The group isomorphism between monodromy groups induced by a ribbon-graph isomorphism. -/
def monodromyGroupEquiv (f : M.Iso N) : M.monodromyGroup ≃* N.monodromyGroup :=
  (f.dart.permCongrHom.subgroupMap M.monodromyGroup).trans
    (MulEquiv.subgroupCongr f.map_monodromyGroup)

/-- `monodromyGroupEquiv` acts on permutations by conjugation along `f.dart`. -/
@[simp]
theorem coe_monodromyGroupEquiv_apply (f : M.Iso N) (g : M.monodromyGroup) :
    (f.monodromyGroupEquiv g : Equiv.Perm N.D) = f.dart.permCongr g := by
  simp only [monodromyGroupEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MulEquiv.coe_subgroupMap_apply, Equiv.permCongrHom_coe]

private theorem isPretransitive_of_iso (f : M.Iso N)
    (hM : MulAction.IsPretransitive M.monodromyGroup M.D) :
    MulAction.IsPretransitive N.monodromyGroup N.D where
  exists_smul_eq x y := by
    obtain ⟨g, hxy⟩ := hM.exists_smul_eq (f.dart.symm x) (f.dart.symm y)
    refine ⟨f.monodromyGroupEquiv g, ?_⟩
    rw [Subgroup.smul_def, Equiv.Perm.smul_def] at hxy ⊢
    rw [f.coe_monodromyGroupEquiv_apply, Equiv.permCongr_apply, hxy, f.dart.apply_symm_apply]

/-- Isomorphic ribbon graphs have the same number of darts. -/
theorem card_D_eq (f : M.Iso N) : Fintype.card M.D = Fintype.card N.D :=
  Fintype.card_congr f.dart

/-- Isomorphic ribbon graphs have the same number of vertices. -/
theorem vertexCount_eq (f : M.Iso N) : M.vertexCount = N.vertexCount :=
  Fintype.card_congr f.vertexEquiv

/-- Isomorphic ribbon graphs have the same number of edges. -/
theorem edgeCount_eq (f : M.Iso N) : M.edgeCount = N.edgeCount :=
  Fintype.card_congr f.edgeEquiv

/-- Isomorphic ribbon graphs have the same number of faces. -/
theorem faceCount_eq (f : M.Iso N) : M.faceCount = N.faceCount :=
  Fintype.card_congr f.faceEquiv

/-- Isomorphic ribbon graphs have the same Euler characteristic. -/
theorem eulerChar_eq (f : M.Iso N) : M.eulerChar = N.eulerChar := by
  rw [M.eulerChar_def, N.eulerChar_def, f.vertexCount_eq, f.edgeCount_eq, f.faceCount_eq]

/-- Isomorphic ribbon graphs have the same combinatorial genus. -/
theorem genus_eq (f : M.Iso N) : M.genus = N.genus := by
  rw [M.genus_def, N.genus_def, f.eulerChar_eq]

/-- Connectedness of ribbon graphs is invariant under isomorphism. -/
theorem isConnected_iff (f : M.Iso N) : M.IsConnected ↔ N.IsConnected := by
  rw [M.isConnected_iff, N.isConnected_iff]
  exact and_congr f.dart.nonempty_congr
    ⟨isPretransitive_of_iso f, isPretransitive_of_iso f.symm⟩

/-- Planarity of ribbon graphs is invariant under isomorphism. -/
theorem isPlanar_iff (f : M.Iso N) : M.IsPlanar ↔ N.IsPlanar := by
  rw [M.isPlanar_iff, N.isPlanar_iff, f.isConnected_iff, f.genus_eq]

end Iso

end RibbonGraph

end PaperLib
