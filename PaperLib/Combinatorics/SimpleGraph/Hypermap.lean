module

public import PaperLib.Combinatorics.Graph.Bipartite
public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
public import TauCeti.Combinatorics.Graph.Serre.Multigraph
public import TauCeti.Combinatorics.RibbonGraph.Genus

import TauCeti.GroupTheory.GroupAction.FinRotate
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Orientable Combinatorial Hypermaps

An orientable finite combinatorial hypermap consists of a finite type `D` of darts together with
permutations `σ` and `α` of `D`. The cycles of `σ` are the vertices (`Vertex`), the cycles of `α`
are the hyperedges (`Hyperedge`), and the cycles of `facePerm = α⁻¹ * σ` are the faces (`Face`),
satisfying `facePerm⁻¹ * α⁻¹ * σ = 1`. Hypermaps generalize uncolored ribbon graphs
(`PaperLib.RibbonGraph`, where `α` is a fixed-point-free involution `TauCeti.IsPerfectMatching`) and
match `BipartiteRibbonGraph` and `PermutationTriple`.

## Main declarations

* `PaperLib.Hypermap`, `PaperLib.Hypermap.facePerm`, `PaperLib.Hypermap.Vertex`,
  `PaperLib.Hypermap.vertexOf`, `PaperLib.Hypermap.vertexCount`,
  `PaperLib.Hypermap.vertexDegree`, `PaperLib.Hypermap.Hyperedge`,
  `PaperLib.Hypermap.hyperedgeOf`, `PaperLib.Hypermap.hyperedgeCount`,
  `PaperLib.Hypermap.hyperedgeDegree`, `PaperLib.Hypermap.Face`,
  `PaperLib.Hypermap.faceOf`, `PaperLib.Hypermap.faceCount`,
  `PaperLib.Hypermap.faceDegree`: carrier, cell quotients, incidence maps, counts, degrees.
* `PaperLib.Hypermap.monodromyGroup`, `PaperLib.Hypermap.IsConnected`,
  `PaperLib.Hypermap.eulerChar`, `PaperLib.Hypermap.genus`, `PaperLib.Hypermap.Iso`:
  monodromy, topological invariants, and dart-level isomorphisms.
* `PaperLib.Hypermap.toPermutationTriple`, `PaperLib.Hypermap.ofPermutationTriple`,
  `PaperLib.Hypermap.toBipartiteRibbonGraph`, `PaperLib.Hypermap.ofRibbonGraph`,
  `PaperLib.Hypermap.toRibbonGraph`: bridges to `PermutationTriple`, `BipartiteRibbonGraph`,
  and `RibbonGraph`.
* `PaperLib.Hypermap.IsEulerian`, `PaperLib.Hypermap.vertexAdjGraph`,
  `PaperLib.Hypermap.IsBipartite`, `PaperLib.Hypermap.quadHypermap`,
  `PaperLib.Hypermap.triangleHypermap`: Eulerian/bipartite predicates and nontrivial witnesses.
-/

public section

namespace PaperLib

open TauCeti

universe u

section Helpers

private theorem fiber_card_pos {α ι : Type*} [Fintype α] [DecidableEq ι] (p : α → ι)
    (hp : Function.Surjective p) (q : ι) :
    0 < (Finset.univ.filter fun d : α ↦ p d = q).card :=
  let ⟨d, hd⟩ := hp q
  Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩⟩

private theorem sum_filter_eq_card {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (p : α → ι) : ∑ i : ι, (Finset.univ.filter fun a : α ↦ p a = i).card = Fintype.card α := by
  classical
  rw [← Finset.card_biUnion]
  · convert Finset.card_univ; ext a; simp
  · exact fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private theorem card_filter_eq_minimalPeriod {α ι : Type*} [Fintype α] [DecidableEq ι]
    (p : α → ι) (π : Equiv.Perm α) (x : α) (hp : ∀ y, p y = p x ↔ π.SameCycle y x) :
    (Finset.univ.filter fun y : α ↦ p y = p x).card = Function.minimalPeriod π x := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ (hp y).trans Equiv.Perm.sameCycle_comm),
    ← Set.ncard_ofPred, π.ncard_setOf_sameCycle x]

private theorem card_filter_equiv {α β ι κ : Type*} [Fintype α] [Fintype β]
    [DecidableEq ι] [DecidableEq κ] (e : α ≃ β) (q : ι ≃ κ)
    (p : α → ι) (p' : β → κ) (hcomm : ∀ a, p' (e a) = q (p a)) (i : ι) :
    (Finset.univ.filter fun a : α ↦ p a = i).card =
      (Finset.univ.filter fun b : β ↦ p' b = q i).card := by
  refine Finset.card_bij (fun a _ ↦ e a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.injective (by
      rw [← hcomm, e.apply_symm_apply, (Finset.mem_filter.mp hb).2])⟩, e.apply_symm_apply b⟩)
  rw [Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, by rw [hcomm, ha.2]⟩

private theorem even_minimalPeriod_of_alternating {α : Type*} (π : Equiv.Perm α)
    (c : α → Bool) (hc : ∀ x : α, c (π x) ≠ c x) (x : α) :
    Even (Function.minimalPeriod π x) := by
  have hstep (y : α) : c (π y) = !c y := by
    have h := hc y; cases h1 : c (π y) <;> cases h2 : c y <;> simp_all
  have hiter (n : ℕ) : c (π^[n] x) = if n % 2 = 0 then c x else !c x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', hstep, ih]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, Nat.add_mod]
  have hceq := congrArg c (Function.iterate_minimalPeriod (f := π) (x := x))
  rw [hiter] at hceq
  by_contra hnot
  have hmod : Function.minimalPeriod π x % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hnot)
  simp [hmod] at hceq

end Helpers

/-! ### Finite orientable combinatorial hypermaps -/

/-- A finite orientable combinatorial hypermap, encoded by a finite type `D` of darts together with
a vertex rotation permutation `σ` and a hyperedge rotation permutation `α`. -/
structure Hypermap : Type (u + 1) where
  /-- The finite type of darts (half-edges / flags). -/
  D : Type u
  /-- Finiteness of the dart set. -/
  fintypeD : Fintype D
  /-- Decidable equality on darts. -/
  decidableEqD : DecidableEq D
  /-- The cyclic rotation of darts around vertices. -/
  σ : Equiv.Perm D
  /-- The cyclic rotation of darts around hyperedges. -/
  α : Equiv.Perm D

namespace Hypermap

attribute [instance] fintypeD decidableEqD

variable (H : Hypermap.{u})

/-- The face permutation `α⁻¹ * σ` of a hypermap, satisfying `facePerm⁻¹ * α⁻¹ * σ = 1`. -/
@[expose] def facePerm : Equiv.Perm H.D := H.α⁻¹ * H.σ

theorem facePerm_def : H.facePerm = H.α⁻¹ * H.σ := (rfl)

/-- The inverse face permutation, inverse hyperedge rotation, and vertex rotation multiply to `1`.
-/
theorem facePerm_inv_mul_α_inv_mul_σ : H.facePerm⁻¹ * H.α⁻¹ * H.σ = 1 := by
  rw [H.facePerm_def]; group

/-! ### Vertices, hyperedges, and faces -/

/-- A vertex of a hypermap is an orbit (cycle) of the vertex rotation `σ` on darts. -/
@[expose] def Vertex : Type u := Quotient (Equiv.Perm.SameCycle.setoid H.σ)

/-- Computable finiteness of the vertex set of a hypermap. -/
instance instFintypeVertex : Fintype H.Vertex :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle H.σ)))

/-- Computable decidable equality on the vertices of a hypermap. -/
instance instDecidableEqVertex : DecidableEq H.Vertex :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle H.σ)))

/-- The vertex incident to a dart `d`, given by its `σ`-orbit. -/
@[expose] def vertexOf (d : H.D) : H.Vertex := Quotient.mk (Equiv.Perm.SameCycle.setoid H.σ) d

theorem vertexOf_def (d : H.D) :
    H.vertexOf d = Quotient.mk (Equiv.Perm.SameCycle.setoid H.σ) d := (rfl)

/-- Every vertex of a hypermap is incident to at least one dart. -/
theorem vertexOf_surjective : Function.Surjective H.vertexOf := Quotient.mk_surjective

@[simp] theorem vertexOf_σ (d : H.D) : H.vertexOf (H.σ d) = H.vertexOf d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl H.σ d))

@[simp] theorem vertexOf_σ_symm (d : H.D) : H.vertexOf (H.σ.symm d) = H.vertexOf d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mp
    (by simpa only [Equiv.apply_symm_apply] using Equiv.Perm.SameCycle.refl H.σ d))

theorem vertexOf_eq_vertexOf_iff {d d' : H.D} :
    H.vertexOf d = H.vertexOf d' ↔ H.σ.SameCycle d d' := Quotient.eq

/-- The number of vertices of a hypermap. -/
@[expose] def vertexCount : ℕ := Fintype.card H.Vertex

theorem vertexCount_def : H.vertexCount = Fintype.card H.Vertex := (rfl)

/-- The vertex count equals the number of orbits of `σ`. -/
theorem vertexCount_eq_orbitCount : H.vertexCount = orbitCount H.σ := by
  rw [H.vertexCount_def, ← Nat.card_eq_fintype_card]; exact (orbitCount_def H.σ).symm

/-- The degree (valency) of a vertex `v` in a hypermap, counted as the number of incident darts. -/
@[expose] def vertexDegree (v : H.Vertex) : ℕ :=
  (Finset.univ.filter fun d : H.D ↦ H.vertexOf d = v).card

theorem vertexDegree_def (v : H.Vertex) :
    H.vertexDegree v = (Finset.univ.filter fun d : H.D ↦ H.vertexOf d = v).card := (rfl)

/-- Every vertex of a hypermap has positive degree. -/
theorem vertexDegree_pos (v : H.Vertex) : 0 < H.vertexDegree v :=
  fiber_card_pos H.vertexOf H.vertexOf_surjective v

/-- Every vertex has degree at most the number of darts. -/
theorem vertexDegree_le_card_D (v : H.Vertex) : H.vertexDegree v ≤ Fintype.card H.D :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])

/-- The sum of all vertex degrees equals the number of darts. -/
theorem sum_vertexDegree : ∑ v : H.Vertex, H.vertexDegree v = Fintype.card H.D :=
  sum_filter_eq_card H.vertexOf

/-- The degree of `H.vertexOf d` equals the minimal positive period of `d` under `H.σ`. -/
theorem vertexDegree_vertexOf_eq_minimalPeriod (d : H.D) :
    H.vertexDegree (H.vertexOf d) = Function.minimalPeriod H.σ d :=
  card_filter_eq_minimalPeriod H.vertexOf H.σ d fun _ ↦ H.vertexOf_eq_vertexOf_iff

/-- A hyperedge of a hypermap is an orbit (cycle) of the hyperedge rotation `α` on darts. -/
@[expose] def Hyperedge : Type u := Quotient (Equiv.Perm.SameCycle.setoid H.α)

/-- Computable finiteness of the hyperedge set of a hypermap. -/
instance instFintypeHyperedge : Fintype H.Hyperedge :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle H.α)))

/-- Computable decidable equality on the hyperedges of a hypermap. -/
instance instDecidableEqHyperedge : DecidableEq H.Hyperedge :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle H.α)))

/-- The hyperedge incident to a dart `d`, given by its `α`-orbit. -/
@[expose] def hyperedgeOf (d : H.D) : H.Hyperedge :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid H.α) d

theorem hyperedgeOf_def (d : H.D) :
    H.hyperedgeOf d = Quotient.mk (Equiv.Perm.SameCycle.setoid H.α) d := (rfl)

/-- Every hyperedge of a hypermap is incident to at least one dart. -/
theorem hyperedgeOf_surjective : Function.Surjective H.hyperedgeOf := Quotient.mk_surjective

@[simp] theorem hyperedgeOf_α (d : H.D) : H.hyperedgeOf (H.α d) = H.hyperedgeOf d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl H.α d))

@[simp] theorem hyperedgeOf_α_symm (d : H.D) : H.hyperedgeOf (H.α.symm d) = H.hyperedgeOf d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mp
    (by simpa only [Equiv.apply_symm_apply] using Equiv.Perm.SameCycle.refl H.α d))

theorem hyperedgeOf_eq_hyperedgeOf_iff {d d' : H.D} :
    H.hyperedgeOf d = H.hyperedgeOf d' ↔ H.α.SameCycle d d' := Quotient.eq

/-- The number of hyperedges of a hypermap. -/
@[expose] def hyperedgeCount : ℕ := Fintype.card H.Hyperedge

theorem hyperedgeCount_def : H.hyperedgeCount = Fintype.card H.Hyperedge := (rfl)

/-- The hyperedge count equals the number of orbits of `α`. -/
theorem hyperedgeCount_eq_orbitCount : H.hyperedgeCount = orbitCount H.α := by
  rw [H.hyperedgeCount_def, ← Nat.card_eq_fintype_card]; exact (orbitCount_def H.α).symm

/-- The degree (size) of a hyperedge `e` in a hypermap, counted as the number of incident darts. -/
@[expose] def hyperedgeDegree (e : H.Hyperedge) : ℕ :=
  (Finset.univ.filter fun d : H.D ↦ H.hyperedgeOf d = e).card

theorem hyperedgeDegree_def (e : H.Hyperedge) :
    H.hyperedgeDegree e = (Finset.univ.filter fun d : H.D ↦ H.hyperedgeOf d = e).card := (rfl)

/-- Every hyperedge of a hypermap has positive degree. -/
theorem hyperedgeDegree_pos (e : H.Hyperedge) : 0 < H.hyperedgeDegree e :=
  fiber_card_pos H.hyperedgeOf H.hyperedgeOf_surjective e

/-- Every hyperedge has degree at most the number of darts. -/
theorem hyperedgeDegree_le_card_D (e : H.Hyperedge) : H.hyperedgeDegree e ≤ Fintype.card H.D :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])

/-- The sum of all hyperedge degrees equals the number of darts. -/
theorem sum_hyperedgeDegree : ∑ e : H.Hyperedge, H.hyperedgeDegree e = Fintype.card H.D :=
  sum_filter_eq_card H.hyperedgeOf

/-- The degree of `H.hyperedgeOf d` equals the minimal positive period of `d` under `H.α`. -/
theorem hyperedgeDegree_hyperedgeOf_eq_minimalPeriod (d : H.D) :
    H.hyperedgeDegree (H.hyperedgeOf d) = Function.minimalPeriod H.α d :=
  card_filter_eq_minimalPeriod H.hyperedgeOf H.α d fun _ ↦ H.hyperedgeOf_eq_hyperedgeOf_iff

/-- A face of a hypermap is an orbit (cycle) of `facePerm` on darts. -/
@[expose] def Face : Type u := Quotient (Equiv.Perm.SameCycle.setoid H.facePerm)

/-- Computable finiteness of the face set of a hypermap. -/
instance instFintypeFace : Fintype H.Face :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle H.facePerm)))

/-- Computable decidable equality on the faces of a hypermap. -/
instance instDecidableEqFace : DecidableEq H.Face :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle H.facePerm)))

/-- The face incident to a dart `d`, given by its `facePerm`-orbit. -/
@[expose] def faceOf (d : H.D) : H.Face :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid H.facePerm) d

theorem faceOf_def (d : H.D) :
    H.faceOf d = Quotient.mk (Equiv.Perm.SameCycle.setoid H.facePerm) d := (rfl)

/-- Every face of a hypermap is incident to at least one dart. -/
theorem faceOf_surjective : Function.Surjective H.faceOf := Quotient.mk_surjective

@[simp] theorem faceOf_facePerm (d : H.D) : H.faceOf (H.facePerm d) = H.faceOf d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl H.facePerm d))

@[simp] theorem faceOf_facePerm_symm (d : H.D) : H.faceOf (H.facePerm.symm d) = H.faceOf d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mp
    (by simpa only [Equiv.apply_symm_apply] using Equiv.Perm.SameCycle.refl H.facePerm d))

theorem faceOf_eq_faceOf_iff {d d' : H.D} :
    H.faceOf d = H.faceOf d' ↔ H.facePerm.SameCycle d d' := Quotient.eq

/-- The number of faces of a hypermap. -/
@[expose] def faceCount : ℕ := Fintype.card H.Face

theorem faceCount_def : H.faceCount = Fintype.card H.Face := (rfl)

/-- The face count equals the number of orbits of `facePerm`. -/
theorem faceCount_eq_orbitCount : H.faceCount = orbitCount H.facePerm := by
  rw [H.faceCount_def, ← Nat.card_eq_fintype_card]; exact (orbitCount_def H.facePerm).symm

/-- The degree (number of boundary darts) of a face `f` in a hypermap. -/
@[expose] def faceDegree (f : H.Face) : ℕ :=
  (Finset.univ.filter fun d : H.D ↦ H.faceOf d = f).card

theorem faceDegree_def (f : H.Face) :
    H.faceDegree f = (Finset.univ.filter fun d : H.D ↦ H.faceOf d = f).card := (rfl)

/-- Every face of a hypermap has positive degree. -/
theorem faceDegree_pos (f : H.Face) : 0 < H.faceDegree f :=
  fiber_card_pos H.faceOf H.faceOf_surjective f

/-- Every face has degree at most the number of darts. -/
theorem faceDegree_le_card_D (f : H.Face) : H.faceDegree f ≤ Fintype.card H.D :=
  (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])

/-- The sum of all face degrees equals the number of darts. -/
theorem sum_faceDegree : ∑ f : H.Face, H.faceDegree f = Fintype.card H.D :=
  sum_filter_eq_card H.faceOf

/-- The degree of `H.faceOf d` equals the minimal positive period of `d` under `H.facePerm`. -/
theorem faceDegree_faceOf_eq_minimalPeriod (d : H.D) :
    H.faceDegree (H.faceOf d) = Function.minimalPeriod H.facePerm d :=
  card_filter_eq_minimalPeriod H.faceOf H.facePerm d fun _ ↦ H.faceOf_eq_faceOf_iff

/-! ### Monodromy, connectedness, Euler characteristic, and genus -/

/-- The monodromy (or cartographic) group of a hypermap, generated by `σ` and `α`. -/
def monodromyGroup : Subgroup (Equiv.Perm H.D) := Subgroup.closure {H.σ, H.α}

theorem monodromyGroup_def : H.monodromyGroup = Subgroup.closure {H.σ, H.α} := (rfl)

@[simp] theorem σ_mem_monodromyGroup : H.σ ∈ H.monodromyGroup :=
  Subgroup.subset_closure (by simp)

@[simp] theorem α_mem_monodromyGroup : H.α ∈ H.monodromyGroup :=
  Subgroup.subset_closure (by simp)

@[simp] theorem facePerm_mem_monodromyGroup : H.facePerm ∈ H.monodromyGroup := by
  rw [H.facePerm_def]; exact mul_mem (inv_mem H.α_mem_monodromyGroup) H.σ_mem_monodromyGroup

/-- A hypermap is connected when its dart set is nonempty and its monodromy group acts
transitively on darts. -/
def IsConnected : Prop := Nonempty H.D ∧ MulAction.IsPretransitive H.monodromyGroup H.D

@[grind =] theorem isConnected_iff :
    H.IsConnected ↔ Nonempty H.D ∧ MulAction.IsPretransitive H.monodromyGroup H.D := Iff.rfl

/-- The Euler characteristic `V + E + F - |D|` of the closed oriented surface determined by `H`. -/
@[expose] def eulerChar : ℤ :=
  (H.vertexCount : ℤ) + H.hyperedgeCount + H.faceCount - Fintype.card H.D

theorem eulerChar_def :
    H.eulerChar = (H.vertexCount : ℤ) + H.hyperedgeCount + H.faceCount - Fintype.card H.D :=
  (rfl)

/-- The combinatorial genus `((2 - χ) / 2).toNat` of a hypermap. For a connected hypermap this
is the surface genus satisfying `2 - 2g = χ`; for disconnected hypermaps `Int.toNat` truncates
negative values to `0`. -/
@[expose] def genus : ℕ := ((2 - H.eulerChar) / 2).toNat

theorem genus_def : H.genus = ((2 - H.eulerChar) / 2).toNat := (rfl)

/-! ### Isomorphisms of hypermaps -/

/-- An isomorphism between two hypermaps is a dart bijection intertwining both `σ` and `α`. -/
structure Iso (H' : Hypermap.{u}) where
  /-- The bijection on darts. -/
  dart : H.D ≃ H'.D
  /-- The vertex rotations are intertwined. -/
  map_σ : Function.Semiconj dart H.σ H'.σ
  /-- The hyperedge rotations are intertwined. -/
  map_α : Function.Semiconj dart H.α H'.α

namespace Iso

variable {H H' H'' H''' : Hypermap.{u}}

/-- Pointwise vertex-rotation equivariance of a hypermap isomorphism. -/
@[simp] theorem map_σ_apply (f : H.Iso H') (d : H.D) : f.dart (H.σ d) = H'.σ (f.dart d) :=
  f.map_σ d

/-- Pointwise hyperedge-rotation equivariance of a hypermap isomorphism. -/
@[simp] theorem map_α_apply (f : H.Iso H') (d : H.D) : f.dart (H.α d) = H'.α (f.dart d) :=
  f.map_α d

@[ext] theorem ext {f g : H.Iso H'} (hdart : f.dart = g.dart) : f = g := by
  cases f; cases g; simpa using hdart

/-- The identity isomorphism of a hypermap. -/
@[refl] def refl (H : Hypermap.{u}) : H.Iso H where
  dart := Equiv.refl H.D
  map_σ d := congrArg H.σ (Equiv.refl_apply d)
  map_α d := congrArg H.α (Equiv.refl_apply d)

/-- The inverse of a hypermap isomorphism. -/
@[symm] def symm (f : H.Iso H') : H'.Iso H where
  dart := f.dart.symm
  map_σ d := f.dart.injective <| by
    rw [f.map_σ, f.dart.apply_symm_apply, f.dart.apply_symm_apply]
  map_α d := f.dart.injective <| by
    rw [f.map_α, f.dart.apply_symm_apply, f.dart.apply_symm_apply]

/-- Composition of hypermap isomorphisms. -/
@[trans] def trans (f : H.Iso H') (g : H'.Iso H'') : H.Iso H'' where
  dart := f.dart.trans g.dart
  map_σ d := by rw [Equiv.trans_apply, f.map_σ, g.map_σ, Equiv.trans_apply]
  map_α d := by rw [Equiv.trans_apply, f.map_α, g.map_α, Equiv.trans_apply]

@[simp] theorem refl_dart_apply (d : H.D) : (refl H).dart d = d := (rfl)

@[simp] theorem symm_dart_apply (f : H.Iso H') (d : H'.D) : f.symm.dart d = f.dart.symm d := (rfl)

@[simp] theorem trans_dart_apply (f : H.Iso H') (g : H'.Iso H'') (d : H.D) :
    (f.trans g).dart d = g.dart (f.dart d) := (rfl)

@[simp] theorem refl_trans (f : H.Iso H') : (refl H).trans f = f := by ext; rfl

@[simp] theorem trans_refl (f : H.Iso H') : f.trans (refl H') = f := by ext; rfl

@[simp] theorem symm_trans_self (f : H.Iso H') : f.symm.trans f = refl H' := by ext d; simp

@[simp] theorem trans_symm_self (f : H.Iso H') : f.trans f.symm = refl H := by ext d; simp

theorem trans_assoc (f : H.Iso H') (g : H'.Iso H'') (h : H''.Iso H''') :
    (f.trans g).trans h = f.trans (g.trans h) := by ext; rfl

@[simp] theorem permCongr_σ (f : H.Iso H') : f.dart.permCongr H.σ = H'.σ := by
  ext d; rw [Equiv.permCongr_apply, f.map_σ, f.dart.apply_symm_apply]

@[simp] theorem permCongr_α (f : H.Iso H') : f.dart.permCongr H.α = H'.α := by
  ext d; rw [Equiv.permCongr_apply, f.map_α, f.dart.apply_symm_apply]

@[simp] theorem permCongr_facePerm (f : H.Iso H') : f.dart.permCongr H.facePerm = H'.facePerm := by
  rw [H.facePerm_def, H'.facePerm_def]
  change f.dart.permCongrHom (H.α⁻¹ * H.σ) = H'.α⁻¹ * H'.σ
  rw [map_mul, map_inv, Equiv.permCongrHom_coe, f.permCongr_α, f.permCongr_σ]

@[simp] theorem map_facePerm (f : H.Iso H') (d : H.D) :
    f.dart (H.facePerm d) = H'.facePerm (f.dart d) := by
  rw [← f.permCongr_facePerm, Equiv.permCongr_apply, f.dart.symm_apply_apply]

/-- The equivalence of vertex sets induced by an isomorphism of hypermaps. -/
def vertexEquiv (f : H.Iso H') : H.Vertex ≃ H'.Vertex :=
  Quotient.congr f.dart fun x y ↦ by
    rw [← f.permCongr_σ]; exact (Equiv.Perm.sameCycle_permCongr H.σ f.dart).symm

@[simp] theorem vertexEquiv_vertexOf (f : H.Iso H') (d : H.D) :
    f.vertexEquiv (H.vertexOf d) = H'.vertexOf (f.dart d) := (rfl)

@[simp] theorem vertexEquiv_symm_vertexOf (f : H.Iso H') (d : H'.D) :
    f.vertexEquiv.symm (H'.vertexOf d) = H.vertexOf (f.dart.symm d) := (rfl)

@[simp] theorem vertexEquiv_refl (H : Hypermap.{u}) :
    (refl H).vertexEquiv = Equiv.refl H.Vertex := Equiv.ext (Quotient.ind fun _ ↦ rfl)

theorem vertexEquiv_trans (f : H.Iso H') (g : H'.Iso H'') :
    (f.trans g).vertexEquiv = f.vertexEquiv.trans g.vertexEquiv :=
  Equiv.ext (Quotient.ind fun _ ↦ rfl)

/-- The equivalence of hyperedge sets induced by an isomorphism of hypermaps. -/
def hyperedgeEquiv (f : H.Iso H') : H.Hyperedge ≃ H'.Hyperedge :=
  Quotient.congr f.dart fun x y ↦ by
    rw [← f.permCongr_α]; exact (Equiv.Perm.sameCycle_permCongr H.α f.dart).symm

@[simp] theorem hyperedgeEquiv_hyperedgeOf (f : H.Iso H') (d : H.D) :
    f.hyperedgeEquiv (H.hyperedgeOf d) = H'.hyperedgeOf (f.dart d) := (rfl)

@[simp] theorem hyperedgeEquiv_symm_hyperedgeOf (f : H.Iso H') (d : H'.D) :
    f.hyperedgeEquiv.symm (H'.hyperedgeOf d) = H.hyperedgeOf (f.dart.symm d) := (rfl)

@[simp] theorem hyperedgeEquiv_refl (H : Hypermap.{u}) :
    (refl H).hyperedgeEquiv = Equiv.refl H.Hyperedge := Equiv.ext (Quotient.ind fun _ ↦ rfl)

theorem hyperedgeEquiv_trans (f : H.Iso H') (g : H'.Iso H'') :
    (f.trans g).hyperedgeEquiv = f.hyperedgeEquiv.trans g.hyperedgeEquiv :=
  Equiv.ext (Quotient.ind fun _ ↦ rfl)

/-- The equivalence of face sets induced by an isomorphism of hypermaps. -/
def faceEquiv (f : H.Iso H') : H.Face ≃ H'.Face :=
  Quotient.congr f.dart fun x y ↦ by
    rw [← f.permCongr_facePerm]; exact (Equiv.Perm.sameCycle_permCongr H.facePerm f.dart).symm

@[simp] theorem faceEquiv_faceOf (f : H.Iso H') (d : H.D) :
    f.faceEquiv (H.faceOf d) = H'.faceOf (f.dart d) := (rfl)

@[simp] theorem faceEquiv_symm_faceOf (f : H.Iso H') (d : H'.D) :
    f.faceEquiv.symm (H'.faceOf d) = H.faceOf (f.dart.symm d) := (rfl)

@[simp] theorem faceEquiv_refl (H : Hypermap.{u}) :
    (refl H).faceEquiv = Equiv.refl H.Face := Equiv.ext (Quotient.ind fun _ ↦ rfl)

theorem faceEquiv_trans (f : H.Iso H') (g : H'.Iso H'') :
    (f.trans g).faceEquiv = f.faceEquiv.trans g.faceEquiv := Equiv.ext (Quotient.ind fun _ ↦ rfl)

@[simp] theorem map_monodromyGroup (f : H.Iso H') :
    H.monodromyGroup.map f.dart.permCongrHom = H'.monodromyGroup := by
  rw [H.monodromyGroup_def, H'.monodromyGroup_def, MonoidHom.map_closure]; simp

/-- The group isomorphism between monodromy groups induced by a hypermap isomorphism. -/
def monodromyGroupEquiv (f : H.Iso H') : H.monodromyGroup ≃* H'.monodromyGroup :=
  (f.dart.permCongrHom.subgroupMap H.monodromyGroup).trans
    (MulEquiv.subgroupCongr f.map_monodromyGroup)

@[simp] theorem coe_monodromyGroupEquiv_apply (f : H.Iso H') (g : H.monodromyGroup) :
    (f.monodromyGroupEquiv g : Equiv.Perm H'.D) = f.dart.permCongr g := by
  simp only [monodromyGroupEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MulEquiv.coe_subgroupMap_apply, Equiv.permCongrHom_coe]

private theorem isPretransitive_of_iso (f : H.Iso H')
    (hH : MulAction.IsPretransitive H.monodromyGroup H.D) :
    MulAction.IsPretransitive H'.monodromyGroup H'.D where
  exists_smul_eq x y := by
    obtain ⟨g, hxy⟩ := hH.exists_smul_eq (f.dart.symm x) (f.dart.symm y)
    refine ⟨f.monodromyGroupEquiv g, ?_⟩
    rw [Subgroup.smul_def, Equiv.Perm.smul_def] at hxy ⊢
    rw [f.coe_monodromyGroupEquiv_apply, Equiv.permCongr_apply, hxy, f.dart.apply_symm_apply]

/-- Isomorphic hypermaps have the same number of darts. -/
theorem card_D_eq (f : H.Iso H') : Fintype.card H.D = Fintype.card H'.D :=
  Fintype.card_congr f.dart

/-- Isomorphic hypermaps have the same number of vertices. -/
theorem vertexCount_eq (f : H.Iso H') : H.vertexCount = H'.vertexCount :=
  Fintype.card_congr f.vertexEquiv

/-- Isomorphic hypermaps have the same number of hyperedges. -/
theorem hyperedgeCount_eq (f : H.Iso H') : H.hyperedgeCount = H'.hyperedgeCount :=
  Fintype.card_congr f.hyperedgeEquiv

/-- Isomorphic hypermaps have the same number of faces. -/
theorem faceCount_eq (f : H.Iso H') : H.faceCount = H'.faceCount :=
  Fintype.card_congr f.faceEquiv

@[simp] theorem vertexDegree_eq (f : H.Iso H') (v : H.Vertex) :
    H'.vertexDegree (f.vertexEquiv v) = H.vertexDegree v :=
  (card_filter_equiv f.dart f.vertexEquiv H.vertexOf H'.vertexOf
    (fun d ↦ (f.vertexEquiv_vertexOf d).symm) v).symm

@[simp] theorem hyperedgeDegree_eq (f : H.Iso H') (e : H.Hyperedge) :
    H'.hyperedgeDegree (f.hyperedgeEquiv e) = H.hyperedgeDegree e :=
  (card_filter_equiv f.dart f.hyperedgeEquiv H.hyperedgeOf H'.hyperedgeOf
    (fun d ↦ (f.hyperedgeEquiv_hyperedgeOf d).symm) e).symm

@[simp] theorem faceDegree_eq (f : H.Iso H') (q : H.Face) :
    H'.faceDegree (f.faceEquiv q) = H.faceDegree q :=
  (card_filter_equiv f.dart f.faceEquiv H.faceOf H'.faceOf
    (fun d ↦ (f.faceEquiv_faceOf d).symm) q).symm

/-- Connectedness of hypermaps is invariant under isomorphism. -/
theorem isConnected_iff (f : H.Iso H') : H.IsConnected ↔ H'.IsConnected := by
  rw [H.isConnected_iff, H'.isConnected_iff]
  exact and_congr f.dart.nonempty_congr ⟨isPretransitive_of_iso f, isPretransitive_of_iso f.symm⟩

/-- Isomorphic hypermaps have the same Euler characteristic. -/
theorem eulerChar_eq (f : H.Iso H') : H.eulerChar = H'.eulerChar := by
  rw [H.eulerChar_def, H'.eulerChar_def, f.vertexCount_eq, f.hyperedgeCount_eq,
    f.faceCount_eq, f.card_D_eq]

/-- Isomorphic hypermaps have the same combinatorial genus. -/
theorem genus_eq (f : H.Iso H') : H.genus = H'.genus := by
  rw [H.genus_def, H'.genus_def, f.eulerChar_eq]

end Iso

/-! ### Bridges to `BipartiteRibbonGraph`, `PermutationTriple`, and `RibbonGraph` -/

/-- The finite bipartite ribbon graph associated to a hypermap: its edges are the darts, its
black and white vertices are `H.Vertex` and `H.Hyperedge`, and its cyclic orders are `σ` and
`α⁻¹`. -/
@[expose] def toBipartiteRibbonGraph : BipartiteRibbonGraph.{u} where
  E := H.D
  B := H.Vertex
  W := H.Hyperedge
  fintypeE := H.fintypeD
  fintypeB := H.instFintypeVertex
  fintypeW := H.instFintypeHyperedge
  decidableEqE := H.decidableEqD
  decidableEqB := H.instDecidableEqVertex
  decidableEqW := H.instDecidableEqHyperedge
  blackEnd := H.vertexOf
  whiteEnd := H.hyperedgeOf
  rotB := H.σ
  rotW := H.α⁻¹
  blackEnd_surjective := H.vertexOf_surjective
  whiteEnd_surjective := H.hyperedgeOf_surjective
  isCycleOn_rotB := Equiv.Perm.isCycleOn_preimage_quotientMk H.σ
  isCycleOn_rotW w := (Equiv.Perm.isCycleOn_preimage_quotientMk H.α w).inv

@[simp] theorem facePerm_toBipartiteRibbonGraph :
    H.toBipartiteRibbonGraph.facePerm = H.facePerm⁻¹ := by
  rw [BipartiteRibbonGraph.facePerm_def, H.facePerm_def]; rfl

@[simp] theorem faceCount_toBipartiteRibbonGraph :
    H.toBipartiteRibbonGraph.faceCount = H.faceCount := by
  rw [BipartiteRibbonGraph.faceCount_def, ← Nat.card_eq_fintype_card, ← orbitCount_def,
    H.facePerm_toBipartiteRibbonGraph]
  change orbitCount H.facePerm⁻¹ = H.faceCount
  rw [Equiv.Perm.orbitCount_inv, ← H.faceCount_eq_orbitCount]

@[simp] theorem eulerChar_toBipartiteRibbonGraph :
    H.toBipartiteRibbonGraph.eulerChar = H.eulerChar := by
  rw [BipartiteRibbonGraph.eulerChar_def, H.eulerChar_def, H.faceCount_toBipartiteRibbonGraph,
    H.vertexCount_def, H.hyperedgeCount_def]; rfl

private theorem closure_σ_α_inv_eq_monodromyGroup :
    Subgroup.closure {H.σ, H.α⁻¹} = H.monodromyGroup := by
  rw [H.monodromyGroup_def]
  refine le_antisymm ?_ ?_ <;> rw [Subgroup.closure_le]
  · rintro g (rfl | rfl)
    exacts [Subgroup.subset_closure (by simp), inv_mem (Subgroup.subset_closure (by simp))]
  · rintro g (rfl | rfl)
    exacts [Subgroup.subset_closure (by simp),
      inv_inv H.α ▸ inv_mem (Subgroup.subset_closure (by simp))]

@[simp] theorem rotationGroup_toBipartiteRibbonGraph :
    H.toBipartiteRibbonGraph.rotationGroup = H.monodromyGroup := by
  rw [← BipartiteRibbonGraph.closure_pair_eq_rotationGroup]
  exact H.closure_σ_α_inv_eq_monodromyGroup

@[simp] theorem isConnected_toBipartiteRibbonGraph_iff :
    H.toBipartiteRibbonGraph.IsConnected ↔ H.IsConnected := by
  rw [BipartiteRibbonGraph.isConnected_def, H.isConnected_iff,
    H.rotationGroup_toBipartiteRibbonGraph]; rfl

@[simp] theorem genus_toBipartiteRibbonGraph :
    H.toBipartiteRibbonGraph.genus = H.genus := by
  rw [BipartiteRibbonGraph.genus_def, H.genus_def, H.eulerChar_toBipartiteRibbonGraph]

/-- The Euler characteristic of any finite hypermap is even. -/
theorem even_eulerChar : Even H.eulerChar := by
  rw [← H.eulerChar_toBipartiteRibbonGraph]; exact H.toBipartiteRibbonGraph.even_eulerChar

/-- Every connected hypermap has Euler characteristic at most `2`. -/
theorem IsConnected.eulerChar_le_two {H : Hypermap.{u}} (hH : H.IsConnected) :
    H.eulerChar ≤ 2 := by
  rw [← H.eulerChar_toBipartiteRibbonGraph]
  exact (H.isConnected_toBipartiteRibbonGraph_iff.mpr hH).eulerChar_le_two

/-- **Euler–Poincaré genus formula** for connected hypermaps: `2 - 2g = χ`. -/
theorem IsConnected.two_sub_two_mul_genus {H : Hypermap.{u}} (hH : H.IsConnected) :
    2 - 2 * (H.genus : ℤ) = H.eulerChar := by
  rw [← H.genus_toBipartiteRibbonGraph, ← H.eulerChar_toBipartiteRibbonGraph]
  exact (H.isConnected_toBipartiteRibbonGraph_iff.mpr hH).two_sub_two_mul_genus

/-- The permutation triple obtained by numbering the darts of a hypermap by `Fin n`. -/
@[expose] def toPermutationTriple {n : ℕ} (ν : H.D ≃ Fin n) : PermutationTriple n :=
  PermutationTriple.ofTwo (ν.permCongr H.σ) (ν.permCongr H.α⁻¹)

@[simp] theorem toPermutationTriple_σ0 {n : ℕ} (ν : H.D ≃ Fin n) :
    (H.toPermutationTriple ν).σ0 = ν.permCongr H.σ := PermutationTriple.ofTwo_σ0 _ _

@[simp] theorem toPermutationTriple_σ1 {n : ℕ} (ν : H.D ≃ Fin n) :
    (H.toPermutationTriple ν).σ1 = ν.permCongr H.α⁻¹ := PermutationTriple.ofTwo_σ1 _ _

@[simp] theorem toPermutationTriple_σinf {n : ℕ} (ν : H.D ≃ Fin n) :
    (H.toPermutationTriple ν).σinf = ν.permCongr H.facePerm⁻¹ := by
  rw [toPermutationTriple, PermutationTriple.ofTwo_σinf, H.facePerm_def]
  change (ν.permCongrHom H.α⁻¹ * ν.permCongrHom H.σ)⁻¹ = ν.permCongrHom (H.α⁻¹ * H.σ)⁻¹
  rw [← map_mul, ← map_inv]

/-- Numbering the darts of `H.toBipartiteRibbonGraph` recovers `H.toPermutationTriple ν`. -/
theorem toBipartiteRibbonGraph_toPermutationTriple {n : ℕ} (ν : H.D ≃ Fin n) :
    H.toBipartiteRibbonGraph.toPermutationTriple ν = H.toPermutationTriple ν := by
  let ν' : H.toBipartiteRibbonGraph.E ≃ Fin n := ν
  apply PermutationTriple.ext_of_two
  · rw [BipartiteRibbonGraph.toPermutationTriple_σ0 _ ν', H.toPermutationTriple_σ0]; rfl
  · rw [BipartiteRibbonGraph.toPermutationTriple_σ1 _ ν', H.toPermutationTriple_σ1]; rfl

/-- The permutation triple of a hypermap is connected iff the hypermap is connected. -/
theorem isConnected_toPermutationTriple {n : ℕ} (ν : H.D ≃ Fin n) :
    (H.toPermutationTriple ν).IsConnected ↔ H.IsConnected := by
  let ν' : H.toBipartiteRibbonGraph.E ≃ Fin n := ν
  rw [← H.toBipartiteRibbonGraph_toPermutationTriple ν,
    BipartiteRibbonGraph.isConnected_toPermutationTriple _ ν',
    H.isConnected_toBipartiteRibbonGraph_iff]

@[simp] theorem eulerChar_toPermutationTriple {n : ℕ} (ν : H.D ≃ Fin n) :
    (H.toPermutationTriple ν).eulerChar = H.eulerChar := by
  let ν' : H.toBipartiteRibbonGraph.E ≃ Fin n := ν
  rw [← H.toBipartiteRibbonGraph_toPermutationTriple ν,
    BipartiteRibbonGraph.eulerChar_toPermutationTriple _ ν', H.eulerChar_toBipartiteRibbonGraph]

@[simp] theorem genus_toPermutationTriple {n : ℕ} (ν : H.D ≃ Fin n) :
    (H.toPermutationTriple ν).genus = H.genus := by
  let ν' : H.toBipartiteRibbonGraph.E ≃ Fin n := ν
  rw [← H.toBipartiteRibbonGraph_toPermutationTriple ν,
    BipartiteRibbonGraph.genus_toPermutationTriple _ ν', H.genus_toBipartiteRibbonGraph]

/-- The hypermap associated to a degree-`n` permutation triple, with darts `Fin n`, vertex
rotation `σ0`, and hyperedge rotation `σ1⁻¹`. -/
@[expose] def ofPermutationTriple {n : ℕ} (t : PermutationTriple n) : Hypermap.{0} where
  D := Fin n
  fintypeD := inferInstance
  decidableEqD := inferInstance
  σ := t.σ0
  α := t.σ1⁻¹

@[simp] theorem toPermutationTriple_ofPermutationTriple {n : ℕ} (t : PermutationTriple n) :
    (ofPermutationTriple t).toPermutationTriple (Equiv.refl (Fin n)) = t := by
  let ι : (ofPermutationTriple t).D ≃ Fin n := Equiv.refl (Fin n)
  refine PermutationTriple.ext_of_two ?_ ?_
  · rw [toPermutationTriple_σ0 _ ι]; exact Equiv.ext fun _ ↦ rfl
  · rw [toPermutationTriple_σ1 _ ι]
    exact Equiv.ext fun i ↦ by
      change (Equiv.refl (Fin n)).permCongr (t.σ1⁻¹)⁻¹ i = t.σ1 i; simp

/-- View an uncolored ribbon graph as a hypermap with `σ = M.rot` and `α = M.edgeRev`. -/
@[expose] def ofRibbonGraph (M : RibbonGraph.{u}) : Hypermap.{u} where
  D := M.D
  fintypeD := M.fintypeD
  decidableEqD := M.decidableEqD
  σ := M.rot
  α := M.edgeRev

/-- Suppress a hypermap whose hyperedge rotation `α` is a fixed-point-free involution
(`TauCeti.IsPerfectMatching`) to an uncolored ribbon graph with `rot = H.σ` and `edgeRev = H.α`.
-/
@[expose] def toRibbonGraph (H : Hypermap.{u}) (h : IsPerfectMatching H.α) : RibbonGraph.{u} where
  D := H.D
  fintypeD := H.fintypeD
  decidableEqD := H.decidableEqD
  rot := H.σ
  edgeRev := H.α
  isPerfectMatching_edgeRev := h

@[simp] theorem toRibbonGraph_ofRibbonGraph (M : RibbonGraph.{u}) :
    (ofRibbonGraph M).toRibbonGraph M.isPerfectMatching_edgeRev = M := by cases M; rfl

@[simp] theorem ofRibbonGraph_toRibbonGraph (H : Hypermap.{u}) (h : IsPerfectMatching H.α) :
    ofRibbonGraph (H.toRibbonGraph h) = H := by cases H; rfl

/-- A hypermap arises from an uncolored ribbon graph (`IsPerfectMatching H.α`) iff every
hyperedge has degree `2`. -/
theorem isPerfectMatching_α_iff_forall_hyperedgeDegree_eq_two (H : Hypermap.{u}) :
    IsPerfectMatching H.α ↔ ∀ e : H.Hyperedge, H.hyperedgeDegree e = 2 := by
  rw [isPerfectMatching_iff]
  constructor
  · rintro ⟨hinv, hne⟩ e
    obtain ⟨d, rfl⟩ := H.hyperedgeOf_surjective e
    rw [H.hyperedgeDegree_hyperedgeOf_eq_minimalPeriod]
    have hp2 : Function.IsPeriodicPt H.α 2 d := by
      simp [Function.IsPeriodicPt, Function.IsFixedPt, hinv d]
    have hpos : 0 < Function.minimalPeriod H.α d :=
      Function.minimalPeriod_pos_of_mem_periodicPts ⟨2, by decide, hp2⟩
    have hle : Function.minimalPeriod H.α d ≤ 2 := Nat.le_of_dvd (by decide) hp2.minimalPeriod_dvd
    have hne1 : Function.minimalPeriod H.α d ≠ 1 := fun h1 ↦
      hne d (by simpa [h1] using Function.iterate_minimalPeriod (f := H.α) (x := d))
    omega
  · intro h
    have hper (x : H.D) : Function.minimalPeriod H.α x = 2 := by
      rw [← H.hyperedgeDegree_hyperedgeOf_eq_minimalPeriod]; exact h (H.hyperedgeOf x)
    refine ⟨fun x ↦ ?_, fun x hfix ↦ ?_⟩
    · have hit := Function.iterate_minimalPeriod (f := H.α) (x := x)
      rw [hper x] at hit; exact hit
    · have hdvd : Function.minimalPeriod H.α x ∣ 1 :=
        (by simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hfix :
          Function.IsPeriodicPt H.α 1 x).minimalPeriod_dvd
      rw [hper x] at hdvd; omega

/-! ### Eulerian and bipartite hypermaps -/

section EulerianAndBipartite

variable (H : Hypermap.{u})

/-- A hypermap is Eulerian when every vertex has even degree. -/
def IsEulerian : Prop := ∀ v : H.Vertex, Even (H.vertexDegree v)

theorem isEulerian_def : H.IsEulerian ↔ ∀ v : H.Vertex, Even (H.vertexDegree v) := Iff.rfl

@[grind =] theorem isEulerian_iff : H.IsEulerian ↔ ∀ v : H.Vertex, Even (H.vertexDegree v) :=
  Iff.rfl

/-- A hypermap is Eulerian iff every dart has even minimal period under `σ`. -/
theorem isEulerian_iff_forall_minimalPeriod :
    H.IsEulerian ↔ ∀ d : H.D, Even (Function.minimalPeriod H.σ d) := by
  rw [H.isEulerian_iff]
  refine ⟨fun h d ↦ ?_, fun h v ↦ ?_⟩
  · rw [← H.vertexDegree_vertexOf_eq_minimalPeriod d]; exact h (H.vertexOf d)
  · obtain ⟨d, rfl⟩ := H.vertexOf_surjective v
    rw [H.vertexDegree_vertexOf_eq_minimalPeriod]; exact h d

/-- A hypermap is Eulerian iff every part of `H.σ.partition.parts` is even. -/
theorem isEulerian_iff_forall_mem_parts_partition :
    H.IsEulerian ↔ ∀ k ∈ H.σ.partition.parts, Even k := by
  have hparts : H.σ.partition.parts = (Finset.univ : Finset H.Vertex).val.map H.vertexDegree := by
    rw [← Equiv.Perm.fullCycleType_def]
    exact Equiv.Perm.fullCycleType_eq_map_univ H.σ (Equiv.refl H.Vertex)
      H.vertexDegree_vertexOf_eq_minimalPeriod
  rw [H.isEulerian_iff, hparts]
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- The Eulerian property is preserved by hypermap isomorphisms. -/
theorem Iso.isEulerian_iff {H H' : Hypermap.{u}} (f : H.Iso H') :
    H.IsEulerian ↔ H'.IsEulerian := by
  rw [H.isEulerian_iff, H'.isEulerian_iff]
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · rw [← f.vertexEquiv.apply_symm_apply v, f.vertexDegree_eq]; exact h (f.vertexEquiv.symm v)
  · rw [← f.vertexDegree_eq]; exact h (f.vertexEquiv v)

/-- The vertex-adjacency Serre graph of a hypermap `H`: its vertices are `H.Vertex`, and each
dart `i : H.D` contributes mutually reverse darts `(i, false)` from `vertexOf i` to
`vertexOf (α i)` and `(i, true)` in the opposite direction. -/
@[expose] def vertexAdjGraph : SerreGraph.{u, u} where
  V := H.Vertex
  E := H.D × Bool
  src | (i, false) => H.vertexOf i | (i, true) => H.vertexOf (H.α i)
  rev e := (e.1, !e.2)
  rev_rev := by intro ⟨i, b⟩; cases b <;> rfl
  rev_ne := by intro ⟨i, b⟩; cases b <;> simp

@[simp] theorem vertexAdjGraph_src_false (i : H.D) :
    H.vertexAdjGraph.src (i, false) = H.vertexOf i := (rfl)

@[simp] theorem vertexAdjGraph_src_true (i : H.D) :
    H.vertexAdjGraph.src (i, true) = H.vertexOf (H.α i) := (rfl)

@[simp] theorem vertexAdjGraph_rev (i : H.D) (b : Bool) :
    H.vertexAdjGraph.rev (i, b) = (i, !b) := (rfl)

@[simp] theorem vertexAdjGraph_tgt_false (i : H.D) :
    H.vertexAdjGraph.tgt (i, false) = H.vertexOf (H.α i) :=
  (H.vertexAdjGraph.tgt_def (i, false)).trans rfl

@[simp] theorem vertexAdjGraph_tgt_true (i : H.D) :
    H.vertexAdjGraph.tgt (i, true) = H.vertexOf i :=
  (H.vertexAdjGraph.tgt_def (i, true)).trans rfl

/-- A hypermap is bipartite when its vertices admit a `2`-coloring changing color along every
step `i ↦ α i`. -/
def IsBipartite : Prop :=
  ∃ χ : H.Vertex → Bool, ∀ i : H.D, χ (H.vertexOf (H.α i)) ≠ χ (H.vertexOf i)

theorem isBipartite_def :
    H.IsBipartite ↔
      ∃ χ : H.Vertex → Bool, ∀ i : H.D, χ (H.vertexOf (H.α i)) ≠ χ (H.vertexOf i) := Iff.rfl

@[grind =] theorem isBipartite_iff :
    H.IsBipartite ↔
      ∃ χ : H.Vertex → Bool, ∀ i : H.D, χ (H.vertexOf (H.α i)) ≠ χ (H.vertexOf i) := Iff.rfl

/-- A hypermap is bipartite iff its vertex-adjacency Serre graph admits a proper `2`-coloring. -/
theorem isBipartite_iff_vertexAdjGraph :
    H.IsBipartite ↔
      ∃ χ : H.vertexAdjGraph.V → Bool,
        ∀ e : H.vertexAdjGraph.E, χ (H.vertexAdjGraph.tgt e) ≠ χ (H.vertexAdjGraph.src e) := by
  rw [H.isBipartite_iff]
  refine ⟨fun ⟨χ, hχ⟩ ↦ ⟨χ, fun ⟨i, b⟩ ↦ ?_⟩, fun ⟨χ, hχ⟩ ↦ ⟨χ, fun i ↦ ?_⟩⟩
  · cases b
    · simpa only [vertexAdjGraph_tgt_false, vertexAdjGraph_src_false] using hχ i
    · simpa only [vertexAdjGraph_tgt_true, vertexAdjGraph_src_true] using (hχ i).symm
  · simpa only [vertexAdjGraph_tgt_false, vertexAdjGraph_src_false] using hχ (i, false)

/-- A hypermap is bipartite iff the multigraph underlying `H.vertexAdjGraph` is bipartite. -/
theorem isBipartite_iff_vertexAdjGraph_toGraph :
    H.IsBipartite ↔ H.vertexAdjGraph.toGraph.IsBipartite := by
  rw [H.isBipartite_iff, Graph.isBipartite_def]
  have hedgeEnds (i : H.D) (b : Bool) :
      let e : H.vertexAdjGraph.E := (i, b)
      let u : H.vertexAdjGraph.V := H.vertexOf i
      let v : H.vertexAdjGraph.V := H.vertexOf (H.α i)
      H.vertexAdjGraph.edgeEnds (H.vertexAdjGraph.edge e) = s(u, v) := by
    intro e u v; rw [SerreGraph.edgeEnds_edge]; cases b <;> first | rfl | exact Sym2.eq_swap
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨{v : H.vertexAdjGraph.V | χ v = true},
      {v : H.vertexAdjGraph.V | χ v = false}, ?_, fun v _ ↦ ?_, fun q x y hq ↦ ?_⟩
    · rw [Set.disjoint_left]; intro v h1 h2
      simp only [Set.mem_ofPred_eq] at h1 h2; exact Bool.noConfusion (h1.symm.trans h2)
    · cases hv : χ v; exacts [Or.inr hv, Or.inl hv]
    · obtain ⟨⟨i, b⟩, rfl⟩ := H.vertexAdjGraph.edge_surjective q
      let e : H.vertexAdjGraph.E := (i, b)
      let u : H.vertexAdjGraph.V := H.vertexOf i
      let v : H.vertexAdjGraph.V := H.vertexOf (H.α i)
      have hq' : s(u, v) = s(x, y) := by
        rw [← hedgeEnds i b]
        exact (SerreGraph.toGraph_isLink H.vertexAdjGraph (H.vertexAdjGraph.edge e) x y).mp hq
      have hbool : ∀ a b : Bool, a ≠ b →
          (a = true ∧ b = false) ∨ (a = false ∧ b = true) := by decide
      rw [Sym2.eq_iff] at hq'
      rcases hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbool (χ u) (χ v) (hχ i).symm
      · exact hbool (χ v) (χ u) (hχ i)
  · rintro ⟨A, B, hAB⟩
    classical
    refine ⟨fun v ↦ decide (v ∈ A), fun i ↦ ?_⟩
    let e : H.vertexAdjGraph.E := (i, false)
    let u : H.vertexAdjGraph.V := H.vertexOf i
    let v : H.vertexAdjGraph.V := H.vertexOf (H.α i)
    have hlink : H.vertexAdjGraph.toGraph.IsLink (H.vertexAdjGraph.edge e) u v :=
      (SerreGraph.toGraph_isLink H.vertexAdjGraph (H.vertexAdjGraph.edge e) u v).mpr
        (hedgeEnds i false)
    have hflip := hAB.mem_left_iff_notMem_left_of_isLink hlink
    rw [ne_eq, decide_eq_decide]; exact fun h ↦ by tauto

/-- A hypermap is bipartite iff every cycle in the multigraph underlying `H.vertexAdjGraph` has
even length. -/
theorem isBipartite_iff_forall_cycle :
    H.IsBipartite ↔
      ∀ ⦃v : H.vertexAdjGraph.V⦄ (p : H.vertexAdjGraph.toGraph.Walk v v),
        p.IsCycle → Even p.length :=
  H.isBipartite_iff_vertexAdjGraph_toGraph.trans Graph.isBipartite_iff_forall_isCycle_even

/-- Every hyperedge of a bipartite hypermap has even degree. -/
theorem IsBipartite.even_hyperedgeDegree {H : Hypermap.{u}} (hH : H.IsBipartite)
    (e : H.Hyperedge) : Even (H.hyperedgeDegree e) := by
  obtain ⟨χ, hχ⟩ := H.isBipartite_iff.mp hH
  obtain ⟨d, rfl⟩ := H.hyperedgeOf_surjective e
  rw [H.hyperedgeDegree_hyperedgeOf_eq_minimalPeriod]
  exact even_minimalPeriod_of_alternating H.α (fun x ↦ χ (H.vertexOf x)) hχ d

/-- Bipartiteness of hypermaps is preserved by hypermap isomorphisms. -/
theorem Iso.isBipartite_iff {H H' : Hypermap.{u}} (f : H.Iso H') :
    H.IsBipartite ↔ H'.IsBipartite := by
  rw [H.isBipartite_iff, H'.isBipartite_iff]
  refine ⟨fun ⟨χ, hχ⟩ ↦ ⟨fun v ↦ χ (f.vertexEquiv.symm v), fun i ↦ ?_⟩,
    fun ⟨χ, hχ⟩ ↦ ⟨fun v ↦ χ (f.vertexEquiv v), fun i ↦ ?_⟩⟩
  · dsimp only
    rw [f.vertexEquiv_symm_vertexOf, f.vertexEquiv_symm_vertexOf,
      ← f.symm_dart_apply, ← f.symm_dart_apply, f.symm.map_α, f.symm_dart_apply]
    exact hχ (f.dart.symm i)
  · dsimp only; rw [f.vertexEquiv_vertexOf, f.vertexEquiv_vertexOf, f.map_α]; exact hχ (f.dart i)

end EulerianAndBipartite

/-! ### Nontrivial witnesses -/

section Witnesses

/-- A connected, Eulerian, bipartite hypermap on `Fin 4` with two degree-`2` vertices (`{0, 2}`
and `{1, 3}`) and a single degree-`4` hyperedge (`finRotate 4`). -/
@[expose] def quadHypermap : Hypermap.{0} where
  D := Fin 4; fintypeD := inferInstance; decidableEqD := inferInstance
  σ := Equiv.swap 0 2 * Equiv.swap 1 3; α := finRotate 4

@[simp] theorem card_D_quadHypermap : Fintype.card quadHypermap.D = 4 := Fintype.card_fin 4

@[simp] theorem isConnected_quadHypermap : quadHypermap.IsConnected := by
  rw [quadHypermap.isConnected_iff]
  exact ⟨⟨(0 : Fin 4)⟩, isPretransitive_of_finRotate_mem quadHypermap.α_mem_monodromyGroup⟩

@[simp] theorem vertexCount_quadHypermap : quadHypermap.vertexCount = 2 := by decide

@[simp] theorem hyperedgeCount_quadHypermap : quadHypermap.hyperedgeCount = 1 := by
  rw [quadHypermap.hyperedgeCount_eq_orbitCount]; exact (orbitCount_finRotate 4).trans rfl

@[simp] theorem faceCount_quadHypermap : quadHypermap.faceCount = 1 := by decide

@[simp] theorem eulerChar_quadHypermap : quadHypermap.eulerChar = 0 := by decide

@[simp] theorem genus_quadHypermap : quadHypermap.genus = 1 := by decide

@[simp] theorem isEulerian_quadHypermap : quadHypermap.IsEulerian := by
  rw [quadHypermap.isEulerian_iff]; intro v
  obtain ⟨d, rfl⟩ := quadHypermap.vertexOf_surjective v
  rw [(by decide : ∀ x : Fin 4, quadHypermap.vertexDegree (quadHypermap.vertexOf x) = 2) d]
  exact even_two

@[simp] theorem isBipartite_quadHypermap : quadHypermap.IsBipartite :=
  quadHypermap.isBipartite_iff.mpr
    ⟨fun v ↦ decide (v = quadHypermap.vertexOf (0 : Fin 4)), by decide⟩

@[simp] theorem hyperedgeDegree_quadHypermap (e : quadHypermap.Hyperedge) :
    quadHypermap.hyperedgeDegree e = 4 := by
  obtain ⟨d, rfl⟩ := quadHypermap.hyperedgeOf_surjective e
  exact (by decide : ∀ x : Fin 4, quadHypermap.hyperedgeDegree (quadHypermap.hyperedgeOf x) = 4) d

/-- `quadHypermap.α` is not a fixed-point-free involution (`hyperedgeDegree = 4 ≠ 2`). -/
theorem not_isPerfectMatching_α_quadHypermap : ¬ IsPerfectMatching quadHypermap.α := by
  rw [quadHypermap.isPerfectMatching_α_iff_forall_hyperedgeDegree_eq_two]
  intro h; have h4 := h (quadHypermap.hyperedgeOf (0 : Fin 4))
  rw [hyperedgeDegree_quadHypermap] at h4; omega

/-- A connected spherical hypermap on `Fin 3` with three degree-`1` vertices (`σ = 1`) and a
single degree-`3` hyperedge (`finRotate 3`), which is neither Eulerian nor bipartite. -/
@[expose] def triangleHypermap : Hypermap.{0} where
  D := Fin 3; fintypeD := inferInstance; decidableEqD := inferInstance
  σ := 1; α := finRotate 3

@[simp] theorem card_D_triangleHypermap : Fintype.card triangleHypermap.D = 3 := Fintype.card_fin 3

@[simp] theorem isConnected_triangleHypermap : triangleHypermap.IsConnected := by
  rw [triangleHypermap.isConnected_iff]
  exact ⟨⟨(0 : Fin 3)⟩, isPretransitive_of_finRotate_mem triangleHypermap.α_mem_monodromyGroup⟩

@[simp] theorem vertexCount_triangleHypermap : triangleHypermap.vertexCount = 3 := by decide

@[simp] theorem hyperedgeCount_triangleHypermap : triangleHypermap.hyperedgeCount = 1 := by
  rw [triangleHypermap.hyperedgeCount_eq_orbitCount]; exact (orbitCount_finRotate 3).trans rfl

@[simp] theorem faceCount_triangleHypermap : triangleHypermap.faceCount = 1 := by decide

@[simp] theorem eulerChar_triangleHypermap : triangleHypermap.eulerChar = 2 := by decide

@[simp] theorem genus_triangleHypermap : triangleHypermap.genus = 0 := by decide

/-- `triangleHypermap` is not Eulerian (every vertex has degree `1`). -/
theorem not_isEulerian_triangleHypermap : ¬ triangleHypermap.IsEulerian := by
  intro h; have hv := h (triangleHypermap.vertexOf (0 : Fin 3))
  rw [(by decide : triangleHypermap.vertexDegree (triangleHypermap.vertexOf (0 : Fin 3)) = 1)]
    at hv
  exact Nat.not_even_one hv

/-- `triangleHypermap` is not bipartite (its vertex-adjacency graph contains a `3`-cycle). -/
theorem not_isBipartite_triangleHypermap : ¬ triangleHypermap.IsBipartite := by
  rw [triangleHypermap.isBipartite_iff]
  rintro ⟨χ, hχ⟩
  have h01 : finRotate 3 (0 : Fin 3) = (1 : Fin 3) := by decide
  have h12 : finRotate 3 (1 : Fin 3) = (2 : Fin 3) := by decide
  have h20 : finRotate 3 (2 : Fin 3) = (0 : Fin 3) := by decide
  have htri : ∀ a b c : Bool, b ≠ a → c ≠ b → a ≠ c → False := by decide
  exact htri _ _ _ (h01 ▸ hχ (0 : Fin 3)) (h12 ▸ hχ (1 : Fin 3)) (h20 ▸ hχ (2 : Fin 3))

/-- Non-vacuity and separation of `IsConnected`, `IsEulerian`, `IsBipartite`, and
`¬ IsPerfectMatching α` on nontrivial hypermaps. -/
private theorem exists_nontrivial_hypermap_witnesses :
    (∃ H : Hypermap.{0},
        Nontrivial H.D ∧ H.IsConnected ∧ H.IsEulerian ∧ H.IsBipartite ∧ ¬ IsPerfectMatching H.α) ∧
      (∃ H : Hypermap.{0},
        Nontrivial H.D ∧ H.IsConnected ∧ ¬ H.IsEulerian ∧ ¬ H.IsBipartite) :=
  ⟨⟨quadHypermap, Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_D_quadHypermap]; decide),
      isConnected_quadHypermap, isEulerian_quadHypermap, isBipartite_quadHypermap,
      not_isPerfectMatching_α_quadHypermap⟩,
    ⟨triangleHypermap,
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_D_triangleHypermap]; decide),
      isConnected_triangleHypermap, not_isEulerian_triangleHypermap,
      not_isBipartite_triangleHypermap⟩⟩

end Witnesses

end Hypermap

end PaperLib
