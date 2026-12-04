/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalised Triangulations, Face Equivalence Classes, Validity, and Geometric Carriers

This module formalizes the foundational combinatorial and topological structures of generalised
$d$-dimensional triangulations in the sense of Matveev, Burton, Jaco, Rubinstein, and Spreer:

1. **Facet pairings and real boundary**: `LowDimTopology.FacetGluing` and
   `LowDimTopology.GeneralisedTriangulation` model a finite collection of $n$ abstract
   $d$-simplices whose codimension-one facets are glued in pairs via involutive fixed-point-free
   affine identifications (`symm'`, `ne_self'`), permitting self-gluings of distinct facets of the
   same simplex. `realBoundary` and `gluedFacets` partition `Fin n × Fin (d + 1)`, yielding the
   facet handshaking identity and closed-evenness parity theorem when $d$ is even.
2. **Face equivalence classes, $f$-vector, Euler characteristic, face injectivity, and
   orientability**: `OrderedFaceRel` and `FaceRel` define equivalence classes `Face T k` of
   $k$-subsimplices (`0 ≤ k ≤ d`), `faceNumber T k`, and `eulerChar T`. `IsFaceInjective`
   formalizes Regina face-injectivity (no face is identified with itself along a non-identity map),
   `IsOrientable` formalizes consistent simplex orientations, and
   `no_self_symmetry_of_localFrameCertificate` certifies face injectivity from local coordinate
   frames.
3. **Geometric and ideal carriers**: `stdSimplex d` and `GeometricCarrier T` form the compact
   quotient topological space `|T|`, `vertexPoint T` embeds `Face T 0` canonically into `|T|`, and
   `IdealCarrier T I` removes a prescribed set `I` of ideal vertices.

## Main declarations

* `LowDimTopology.FacetGluing`, `LowDimTopology.GeneralisedTriangulation`: abstract $d$-simplex
  collections with involutive fixed-point-free facet pairings.
* `LowDimTopology.GeneralisedTriangulation.realBoundary`,
  `LowDimTopology.GeneralisedTriangulation.gluedFacets`,
  `LowDimTopology.GeneralisedTriangulation.IsFacetClosed`,
  `LowDimTopology.GeneralisedTriangulation.card_gluedFacets_add_card_realBoundary`,
  `LowDimTopology.GeneralisedTriangulation.even_card_gluedFacets`,
  `LowDimTopology.GeneralisedTriangulation.even_simplices_of_isFacetClosed`: real boundary and
  facet handshaking parity.
* `LowDimTopology.OrderedSubsimplex`, `LowDimTopology.Subsimplex`,
  `LowDimTopology.GeneralisedTriangulation.OrderedFaceRel`,
  `LowDimTopology.GeneralisedTriangulation.FaceRel`,
  `LowDimTopology.GeneralisedTriangulation.Face`,
  `LowDimTopology.GeneralisedTriangulation.faceNumber`,
  `LowDimTopology.GeneralisedTriangulation.eulerChar`,
  `LowDimTopology.GeneralisedTriangulation.faceNumber_top`,
  `LowDimTopology.GeneralisedTriangulation.IsFaceInjective`,
  `LowDimTopology.GeneralisedTriangulation.IsOrientable`,
  `LowDimTopology.GeneralisedTriangulation.no_self_symmetry_of_localFrameCertificate`,
  `LowDimTopology.GeneralisedTriangulation.faceNumber_eq_of_localFrameCertificate`: face
  equivalence classes, Regina face-injectivity, orientability, and local frame certificates.
* `LowDimTopology.stdSimplex`, `LowDimTopology.GeneralisedTriangulation.GeometricCarrier`,
  `LowDimTopology.GeneralisedTriangulation.compactSpace_geometricCarrier`,
  `LowDimTopology.GeneralisedTriangulation.vertexPoint`,
  `LowDimTopology.GeneralisedTriangulation.IdealCarrier`: compact geometric and ideal carriers.
-/

@[expose] public section

open Set Topology Finset

namespace LowDimTopology

/-! ### 1. Generalised Triangulations and Facet Pairings -/

/-- Target simplex and vertex permutation identifying a codimension-one facet of a `d`-simplex. -/
@[ext]
structure FacetGluing (n d : ℕ) where
  /-- Index of the target `d`-simplex. -/
  simplex : Fin n
  /-- Bijection on vertex indices `0, ..., d` sending the glued facet index to its partner facet. -/
  perm : Equiv.Perm (Fin (d + 1))
  deriving DecidableEq

/-- A generalised `d`-dimensional triangulation on `n` abstract `d`-simplices with involutive,
fixed-point-free facet identifications. Self-gluings of distinct facets of the same `d`-simplex
are permitted. -/
@[ext]
structure GeneralisedTriangulation (n d : ℕ) where
  /-- Partial facet-gluing table on `(simplex, facet)` pairs. -/
  gluing : Fin n → Fin (d + 1) → Option (FacetGluing n d)
  /-- Involutive symmetry of facet identifications. -/
  symm' : ∀ (s₁ : Fin n) (f₁ : Fin (d + 1)) (g : FacetGluing n d),
    gluing s₁ f₁ = some g → gluing g.simplex (g.perm f₁) = some ⟨s₁, g.perm.symm⟩
  /-- No facet is identified with itself. -/
  ne_self' : ∀ (s₁ : Fin n) (f₁ : Fin (d + 1)) (g : FacetGluing n d),
    gluing s₁ f₁ = some g → (g.simplex, g.perm f₁) ≠ (s₁, f₁)

namespace GeneralisedTriangulation

section FacetPairing

variable {n d : ℕ} (T : GeneralisedTriangulation n d)

/-- The real boundary `∂_real T` consisting of all unglued facets `(s, f)`. -/
def realBoundary : Finset (Fin n × Fin (d + 1)) :=
  Finset.univ.filter fun p ↦ T.gluing p.1 p.2 = none

/-- The set of glued facets `(s, f)` of `T`. -/
def gluedFacets : Finset (Fin n × Fin (d + 1)) :=
  Finset.univ.filter fun p ↦ (T.gluing p.1 p.2).isSome

@[simp, grind =]
theorem mem_realBoundary_iff {p : Fin n × Fin (d + 1)} :
    p ∈ T.realBoundary ↔ T.gluing p.1 p.2 = none := by
  simp [realBoundary]

@[simp, grind =]
theorem mem_gluedFacets_iff {p : Fin n × Fin (d + 1)} :
    p ∈ T.gluedFacets ↔ (T.gluing p.1 p.2).isSome := by
  simp [gluedFacets]

/-- `T` has empty real boundary (is facet-closed) when every facet is glued. -/
class IsFacetClosed (T : GeneralisedTriangulation n d) : Prop where
  /-- Every `(simplex, facet)` pair has a gluing partner. -/
  realBoundary_eq_empty : T.realBoundary = ∅

@[simp, grind =]
theorem isFacetClosed_iff : T.IsFacetClosed ↔ ∀ s f, (T.gluing s f).isSome := by
  constructor
  · rintro ⟨h⟩
    simpa [realBoundary, Finset.eq_empty_iff_forall_notMem, Option.isSome_iff_ne_none] using h
  · intro h
    refine ⟨?_⟩
    simpa [realBoundary, Finset.eq_empty_iff_forall_notMem, Option.isSome_iff_ne_none] using h

/-- The glued facets and real boundary partition all `n * (d + 1)` facets of `T`. -/
theorem card_gluedFacets_add_card_realBoundary :
    T.gluedFacets.card + T.realBoundary.card = n * (d + 1) := by
  have hunion : T.gluedFacets ∪ T.realBoundary = Finset.univ := by
    ext p
    rw [Finset.mem_union, mem_gluedFacets_iff, mem_realBoundary_iff]
    cases T.gluing p.1 p.2 <;> simp
  have hdisj : Disjoint T.gluedFacets T.realBoundary := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_gluedFacets_iff] at hp1
    rw [mem_realBoundary_iff] at hp2
    simp [hp2] at hp1
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- The partner map on glued facets `(s, f) ↦ (g.simplex, g.perm f)`. -/
def facetPartner (p : Fin n × Fin (d + 1)) : Fin n × Fin (d + 1) :=
  match T.gluing p.1 p.2 with
  | none => p
  | some g => (g.simplex, g.perm p.2)

theorem facetPartner_mem_gluedFacets {p : Fin n × Fin (d + 1)} (hp : p ∈ T.gluedFacets) :
    T.facetPartner p ∈ T.gluedFacets := by
  rw [mem_gluedFacets_iff, Option.isSome_iff_exists] at hp
  obtain ⟨g, hg⟩ := hp
  have hsymm := T.symm' p.1 p.2 g hg
  simp [facetPartner, hg, hsymm]

theorem facetPartner_involutive {p : Fin n × Fin (d + 1)} (hp : p ∈ T.gluedFacets) :
    T.facetPartner (T.facetPartner p) = p := by
  rw [mem_gluedFacets_iff, Option.isSome_iff_exists] at hp
  obtain ⟨g, hg⟩ := hp
  have hsymm := T.symm' p.1 p.2 g hg
  simp [facetPartner, hg, hsymm]

theorem facetPartner_ne_self {p : Fin n × Fin (d + 1)} (hp : p ∈ T.gluedFacets) :
    T.facetPartner p ≠ p := by
  rw [mem_gluedFacets_iff, Option.isSome_iff_exists] at hp
  obtain ⟨g, hg⟩ := hp
  simpa [facetPartner, hg] using T.ne_self' p.1 p.2 g hg

private theorem even_card_of_involutive_aux {α : Type*} (f : α → α) :
    ∀ (m : ℕ) (s : Finset α), s.card = m →
      (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f (f x) = x) → (∀ x ∈ s, f x ≠ x) → Even s.card := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s hcard hmem hinv hne
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hfx_mem : f x ∈ s := hmem x hx
      have hfx_ne : f x ≠ x := hne x hx
      let s' := (s.erase x).erase (f x)
      have hs'_card : s'.card + 2 = s.card := by
        have h1 : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx_mem⟩
        have h2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one h1
        have h3 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        omega
      have hs'_mem : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        have hy1 : y ≠ f x ∧ y ∈ s.erase x := Finset.mem_erase.mp hy
        have hy2 : y ≠ x ∧ y ∈ s := Finset.mem_erase.mp hy1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hy2.2⟩⟩
        · intro hfy
          have := congrArg f hfy
          rw [hinv y hy2.2, hinv x hx] at this
          exact hy2.1 this
        · intro hfy
          have := congrArg f hfy
          rw [hinv y hy2.2] at this
          exact hy1.1 this
      have hev : Even s'.card := ih s'.card (by omega) s' rfl hs'_mem
        (fun y hy ↦ hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
        (fun y hy ↦ hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
      rw [← hs'_card]
      exact hev.add even_two

/-- Facet handshaking parity: the number of glued facets is always even. -/
theorem even_card_gluedFacets : Even T.gluedFacets.card :=
  even_card_of_involutive_aux T.facetPartner T.gluedFacets.card T.gluedFacets rfl
    (fun _ hp ↦ T.facetPartner_mem_gluedFacets hp)
    (fun _ hp ↦ T.facetPartner_involutive hp)
    (fun _ hp ↦ T.facetPartner_ne_self hp)

/-- Any facet-closed generalised triangulation in even dimension `d` has an even number of
`d`-simplices. -/
theorem even_simplices_of_isFacetClosed (hcl : T.IsFacetClosed) (hd : Even d) : Even n := by
  have htot := T.card_gluedFacets_add_card_realBoundary
  rw [hcl.realBoundary_eq_empty, Finset.card_empty, add_zero] at htot
  have heven : Even (n * (d + 1)) := htot ▸ T.even_card_gluedFacets
  rcases Nat.even_mul.mp heven with hn | hd1
  · exact hn
  · exfalso
    obtain ⟨k, rfl⟩ := hd
    exact Nat.not_even_iff.mpr (by omega) hd1

end FacetPairing

end GeneralisedTriangulation

/-! ### 2. Subsimplices, Face Equivalence Classes, Validity, and Orientability -/

/-- An ordered `k`-subsimplex `(s, ι)` of a `d`-dimensional triangulation on `n` simplices. -/
@[ext]
structure OrderedSubsimplex (n d k : ℕ) where
  /-- Ambient `d`-simplex index. -/
  simplex : Fin n
  /-- Ordered vertex injection into `0, ..., d`. -/
  vertices : Fin (k + 1) ↪ Fin (d + 1)

/-- An unordered `k`-subsimplex `(s, σ)` of a `d`-dimensional triangulation on `n` simplices. -/
@[ext]
structure Subsimplex (n d k : ℕ) where
  /-- Ambient `d`-simplex index. -/
  simplex : Fin n
  /-- Subset of `k + 1` vertices of the `d`-simplex. -/
  vertices : Finset (Fin (d + 1))
  /-- Cardinality condition ensuring `vertices` spans a `k`-face. -/
  card_eq : vertices.card = k + 1

noncomputable instance (n d k : ℕ) : Fintype (OrderedSubsimplex n d k) :=
  Fintype.ofEquiv (Fin n × (Fin (k + 1) ↪ Fin (d + 1)))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.simplex, x.vertices)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance (n d k : ℕ) : Fintype (Subsimplex n d k) :=
  Fintype.ofEquiv { p : Fin n × Finset (Fin (d + 1)) // p.2.card = k + 1 }
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun x ↦ ⟨(x.simplex, x.vertices), x.card_eq⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem Subsimplex.vertices_nonempty {n d k : ℕ} (a : Subsimplex n d k) :
    a.vertices.Nonempty := by
  have hc := a.card_eq
  exact Finset.card_pos.mp (by omega)

/-- The unique vertex of a `0`-subsimplex. -/
noncomputable def Subsimplex.uniqueVertex {n d : ℕ} (a : Subsimplex n d 0) : Fin (d + 1) :=
  Classical.choose a.vertices_nonempty

theorem Subsimplex.uniqueVertex_mem {n d : ℕ} (a : Subsimplex n d 0) :
    a.uniqueVertex ∈ a.vertices :=
  Classical.choose_spec a.vertices_nonempty

theorem Subsimplex.vertices_eq_singleton {n d : ℕ} (a : Subsimplex n d 0) :
    a.vertices = {a.uniqueVertex} := by
  have h1 : ({a.uniqueVertex} : Finset (Fin (d + 1))) ⊆ a.vertices :=
    Finset.singleton_subset_iff.mpr a.uniqueVertex_mem
  exact (Finset.eq_of_subset_of_card_le h1 (by simp [a.card_eq])).symm

namespace GeneralisedTriangulation

section FacesAndValidity

variable {n d : ℕ} (T : GeneralisedTriangulation n d)

/-- Elementary facet-gluing step between ordered `k`-subsimplices. -/
def OrderedFaceStep (k : ℕ) (a b : OrderedSubsimplex n d k) : Prop :=
  ∃ (f₁ : Fin (d + 1)) (g : FacetGluing n d),
    T.gluing a.simplex f₁ = some g ∧
    f₁ ∉ Set.range a.vertices ∧
    b = ⟨g.simplex, a.vertices.trans g.perm.toEmbedding⟩

/-- Equivalence relation generated by elementary facet gluings on ordered `k`-subsimplices. -/
def OrderedFaceRel (k : ℕ) : OrderedSubsimplex n d k → OrderedSubsimplex n d k → Prop :=
  Relation.EqvGen (T.OrderedFaceStep k)

/-- Elementary facet-gluing step between unordered `k`-subsimplices. -/
def FaceStep (k : ℕ) (a b : Subsimplex n d k) : Prop :=
  ∃ (f₁ : Fin (d + 1)) (g : FacetGluing n d),
    T.gluing a.simplex f₁ = some g ∧
    f₁ ∉ a.vertices ∧
    b = ⟨g.simplex, a.vertices.map g.perm.toEmbedding, by simp [a.card_eq]⟩

/-- Equivalence relation generated by elementary facet gluings on unordered `k`-subsimplices. -/
def FaceRel (k : ℕ) : Subsimplex n d k → Subsimplex n d k → Prop :=
  Relation.EqvGen (T.FaceStep k)

/-- Setoid of unordered `k`-subsimplices modulo facet gluings. -/
def faceSetoid (k : ℕ) : Setoid (Subsimplex n d k) where
  r := T.FaceRel k
  iseqv := Relation.EqvGen.is_equivalence _

/-- The finite type `F_k(T)` of `k`-dimensional faces of `T`. -/
def Face (k : ℕ) : Type :=
  Quotient (T.faceSetoid k)

noncomputable instance (k : ℕ) : Fintype (T.Face k) := by
  classical
  exact Quotient.fintype (T.faceSetoid k)

/-- The `k`-th face number `f_k(T) = |F_k(T)|`. -/
noncomputable def faceNumber (k : ℕ) : ℕ :=
  Fintype.card (T.Face k)

/-- The combinatorial Euler characteristic `χ(T) = ∑_{k=0}^d (-1)^k f_k(T)`. -/
noncomputable def eulerChar : ℤ :=
  ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * (T.faceNumber k : ℤ)

/-- Face injectivity (Regina validity): facet gluings never identify a face with itself along a
non-identity map. -/
class IsFaceInjective (T : GeneralisedTriangulation n d) : Prop where
  /-- Any self-identification of a `k`-face (`k ≤ d`) fixes its vertex ordering pointwise. -/
  eq_of_orderedFaceRel :
    ∀ (k : ℕ), k ≤ d → ∀ (s : Fin n) (ι₁ ι₂ : Fin (k + 1) ↪ Fin (d + 1)),
      Set.range ι₁ = Set.range ι₂ → T.OrderedFaceRel k ⟨s, ι₁⟩ ⟨s, ι₂⟩ → ι₁ = ι₂

@[simp, grind =]
theorem isFaceInjective_iff :
    T.IsFaceInjective ↔
      ∀ (k : ℕ), k ≤ d → ∀ (s : Fin n) (ι₁ ι₂ : Fin (k + 1) ↪ Fin (d + 1)),
        Set.range ι₁ = Set.range ι₂ → T.OrderedFaceRel k ⟨s, ι₁⟩ ⟨s, ι₂⟩ → ι₁ = ι₂ :=
  ⟨fun h ↦ h.eq_of_orderedFaceRel, fun h ↦ ⟨h⟩⟩

/-- Orientability of `T`: existence of simplex signs flipping according to `-sgn(π)` across
glued facets. -/
class IsOrientable (T : GeneralisedTriangulation n d) : Prop where
  /-- Consistent `±1` orientation assignment on the `n` simplices of `T`. -/
  exists_orientation :
    ∃ ε : Fin n → ℤˣ, ∀ (s₁ : Fin n) (f₁ : Fin (d + 1)) (g : FacetGluing n d),
      T.gluing s₁ f₁ = some g → ε g.simplex = -(Equiv.Perm.sign g.perm) * ε s₁

@[simp, grind =]
theorem isOrientable_iff :
    T.IsOrientable ↔
      ∃ ε : Fin n → ℤˣ, ∀ (s₁ : Fin n) (f₁ : Fin (d + 1)) (g : FacetGluing n d),
        T.gluing s₁ f₁ = some g → ε g.simplex = -(Equiv.Perm.sign g.perm) * ε s₁ :=
  ⟨fun h ↦ h.exists_orientation, fun h ↦ ⟨h⟩⟩

/-- Every top-dimensional `d`-subsimplex uses all `d + 1` vertices, so `f_d(T) = n`. -/
theorem faceNumber_top : T.faceNumber d = n := by
  have huniv : ∀ σ : Finset (Fin (d + 1)), σ.card = d + 1 → σ = Finset.univ := by
    intro σ hσ
    exact Finset.eq_univ_of_card σ (by simpa using hσ)
  have hstep : ∀ a b : Subsimplex n d d, ¬ T.FaceStep d a b := by
    rintro a b ⟨f₁, _, _, hf₁, _⟩
    have hσ := huniv a.vertices a.card_eq
    exact hf₁ (hσ ▸ Finset.mem_univ f₁)
  have hrel : ∀ a b : Subsimplex n d d, T.FaceRel d a b ↔ a = b := by
    intro a b
    constructor
    · intro h
      induction h with
      | rel x y hxy => exact absurd hxy (hstep x y)
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    · rintro rfl
      exact Relation.EqvGen.refl _
  let e : T.Face d ≃ Fin n :=
    { toFun := Quotient.lift (fun a ↦ a.simplex) (fun a b (hab : T.FaceRel d a b) ↦ by
        rw [(hrel a b).mp hab])
      invFun := fun s ↦ Quotient.mk (T.faceSetoid d) ⟨s, Finset.univ, by simp⟩
      left_inv := by
        rintro ⟨a⟩
        apply Quotient.sound
        change T.FaceRel d _ a
        rw [hrel]
        ext
        · rfl
        · simp [huniv a.vertices a.card_eq]
      right_inv := fun _ ↦ rfl }
  simpa [faceNumber] using Fintype.card_congr e

/-- Local frame certificate for `k`-faces: a gluing-invariant class assignment `c` together with
gluing-equivariant local vertex coordinate maps `φ` injective on each subsimplex's vertices
rules out non-identity self-identifications of `k`-faces. -/
theorem no_self_symmetry_of_localFrameCertificate {k : ℕ} {M : Type*}
    (c : Subsimplex n d k → M)
    (φ : Subsimplex n d k → Fin (d + 1) → Fin (k + 1))
    (hφ_inj : ∀ a : Subsimplex n d k, Set.InjOn (φ a) a.vertices)
    (hc : ∀ a b, T.FaceStep k a b → c a = c b)
    (hφ : ∀ (a : Subsimplex n d k) (f₁ : Fin (d + 1)) (g : FacetGluing n d),
      T.gluing a.simplex f₁ = some g → f₁ ∉ a.vertices →
      ∀ v ∈ a.vertices,
        φ ⟨g.simplex, a.vertices.map g.perm.toEmbedding, by simp [a.card_eq]⟩ (g.perm v) = φ a v)
    {s : Fin n} {ι₁ ι₂ : Fin (k + 1) ↪ Fin (d + 1)}
    (hrange : Set.range ι₁ = Set.range ι₂)
    (hrel : T.OrderedFaceRel k ⟨s, ι₁⟩ ⟨s, ι₂⟩) :
    ι₁ = ι₂ := by
  let subOf (x : OrderedSubsimplex n d k) : Subsimplex n d k :=
    ⟨x.simplex, Finset.univ.map x.vertices, by simp⟩
  have hmem (x : OrderedSubsimplex n d k) (j : Fin (k + 1)) :
      x.vertices j ∈ (subOf x).vertices :=
    Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hinv : ∀ x y : OrderedSubsimplex n d k, T.OrderedFaceRel k x y →
      c (subOf x) = c (subOf y) ∧
      ∀ j : Fin (k + 1), φ (subOf y) (y.vertices j) = φ (subOf x) (x.vertices j) := by
    intro x y hxy
    induction hxy with
    | rel u v huv =>
      rcases huv with ⟨f₁, g, hg, hf₁, rfl⟩
      have hf₁' : f₁ ∉ (subOf u).vertices := by
        simp only [subOf, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
        intro j hj
        exact hf₁ ⟨j, hj⟩
      have hsub_step : subOf ⟨g.simplex, u.vertices.trans g.perm.toEmbedding⟩ =
          ⟨g.simplex, (subOf u).vertices.map g.perm.toEmbedding, by simp [(subOf u).card_eq]⟩ := by
        ext <;> simp [subOf, Finset.map_map]
      have hstep : T.FaceStep k (subOf u)
          (subOf ⟨g.simplex, u.vertices.trans g.perm.toEmbedding⟩) :=
        ⟨f₁, g, hg, hf₁', hsub_step⟩
      refine ⟨hc _ _ hstep, fun j ↦ ?_⟩
      have hspec := hφ (subOf u) f₁ g hg hf₁' (u.vertices j) (hmem u j)
      simpa [hsub_step] using hspec
    | refl _ => exact ⟨rfl, fun _ ↦ rfl⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, fun j ↦ (ih.2 j).symm⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      exact ⟨ih₁.1.trans ih₂.1, fun j ↦ (ih₂.2 j).trans (ih₁.2 j)⟩
  have hsub_eq : subOf ⟨s, ι₁⟩ = subOf ⟨s, ι₂⟩ := by
    ext v
    · rfl
    · simp only [subOf, Finset.mem_map, Finset.mem_univ, true_and]
      exact Set.ext_iff.mp hrange v
  have hφ_eq := (hinv _ _ hrel).2
  ext j
  have h1 : φ (subOf ⟨s, ι₂⟩) (ι₂ j) = φ (subOf ⟨s, ι₂⟩) (ι₁ j) := by
    rw [hφ_eq j, hsub_eq]
  exact congrArg Fin.val
    (hφ_inj (subOf ⟨s, ι₂⟩) (hsub_eq ▸ hmem ⟨s, ι₁⟩ j) (hmem ⟨s, ι₂⟩ j) h1.symm)

/-- Local frame certificate for exact `k`-face counts. -/
theorem faceNumber_eq_of_localFrameCertificate {k : ℕ} {M : Type*} [Fintype M]
    (c : Subsimplex n d k → M)
    (r : M → Subsimplex n d k)
    (hc : ∀ a b, T.FaceStep k a b → c a = c b)
    (hcr : ∀ m, c (r m) = m)
    (hreach : ∀ a, T.FaceRel k a (r (c a))) :
    T.faceNumber k = Fintype.card M := by
  have hc_rel : ∀ a b, T.FaceRel k a b → c a = c b := by
    intro a b hab
    induction hab with
    | rel x y hxy => exact hc x y hxy
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let e : T.Face k ≃ M :=
    { toFun := Quotient.lift c hc_rel
      invFun := fun m ↦ Quotient.mk (T.faceSetoid k) (r m)
      left_inv := by
        rintro ⟨a⟩
        exact Quotient.sound (hreach a).symm
      right_inv := fun m ↦ hcr m }
  simpa [faceNumber] using Fintype.card_congr e

end FacesAndValidity

end GeneralisedTriangulation

/-! ### 3. Geometric Carrier and Ideal Carrier -/

/-- The standard geometric `d`-simplex `Δ^d ⊂ (Fin (d + 1) → ℝ)`. -/
def stdSimplex (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  { x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 }

theorem isCompact_stdSimplex (d : ℕ) : IsCompact (stdSimplex d) := by
  have hclosed : IsClosed (stdSimplex d) := by
    have h1 : IsClosed { x : Fin (d + 1) → ℝ | ∀ i, 0 ≤ x i } := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { x : Fin (d + 1) → ℝ | ∑ i, x i = 1 } :=
      isClosed_eq (by fun_prop) continuous_const
    exact h1.inter h2
  have hbdd : Bornology.IsBounded (stdSimplex d) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun x hx ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_of_nonneg (hx.1 i)]
    calc x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)
      _ = 1 := hx.2
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- Standard basis vertex `e_i ∈ stdSimplex d`. -/
def stdVertex (d : ℕ) (i : Fin (d + 1)) : stdSimplex d :=
  ⟨Pi.single i 1,
    ⟨fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj],
     by simp⟩⟩

namespace GeneralisedTriangulation

section Carrier

variable {n d : ℕ} (T : GeneralisedTriangulation n d)

/-- Elementary affine gluing relation on `Fin n × stdSimplex d`. -/
def GeometricStep (p q : Fin n × stdSimplex d) : Prop :=
  ∃ (f₁ : Fin (d + 1)) (g : FacetGluing n d),
    T.gluing p.1 f₁ = some g ∧
    (p.2 : Fin (d + 1) → ℝ) f₁ = 0 ∧
    q.1 = g.simplex ∧
    ∀ j, (q.2 : Fin (d + 1) → ℝ) j = (p.2 : Fin (d + 1) → ℝ) (g.perm.symm j)

/-- Setoid generating the geometric carrier `|T|`. -/
def geometricSetoid : Setoid (Fin n × stdSimplex d) where
  r := Relation.EqvGen T.GeometricStep
  iseqv := Relation.EqvGen.is_equivalence _

/-- The geometric carrier `|T|` equipped with the quotient topology. -/
def GeometricCarrier : Type :=
  Quotient T.geometricSetoid

instance : TopologicalSpace T.GeometricCarrier :=
  instTopologicalSpaceQuotient

/-- The geometric carrier `|T|` of every generalised triangulation is compact. -/
theorem compactSpace_geometricCarrier : CompactSpace T.GeometricCarrier := by
  have : CompactSpace (stdSimplex d) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex d)
  exact Quotient.compactSpace

/-- Canonical vertex point map `ν_T : F_0(T) → |T|`. -/
noncomputable def vertexPoint : T.Face 0 → T.GeometricCarrier :=
  Quotient.lift (fun a ↦ Quotient.mk T.geometricSetoid (a.simplex, stdVertex d a.uniqueVertex))
    (by
      intro a b hab
      induction hab with
      | rel x y hxy =>
        rcases hxy with ⟨f₁, g, hg, hf₁, rfl⟩
        apply Quotient.sound
        apply Relation.EqvGen.rel
        set y' : Subsimplex n d 0 :=
          ⟨g.simplex, x.vertices.map g.perm.toEmbedding, by simp [x.card_eq]⟩
        have hiy_eq : y'.uniqueVertex = g.perm x.uniqueVertex := by
          have hmem : y'.uniqueVertex ∈ x.vertices.map g.perm.toEmbedding := y'.uniqueVertex_mem
          rcases Finset.mem_map.mp hmem with ⟨z, hz, hzg⟩
          rw [x.vertices_eq_singleton, Finset.mem_singleton] at hz
          rw [← hzg, hz]
          rfl
        have hf₁_ne : f₁ ≠ x.uniqueVertex := fun h ↦ hf₁ (h ▸ x.uniqueVertex_mem)
        refine ⟨f₁, g, hg, ?_, rfl, fun j ↦ ?_⟩
        · simp [stdVertex, hf₁_ne]
        · simp only [stdVertex, Pi.single_apply, hiy_eq]
          by_cases hj : j = g.perm x.uniqueVertex
          · subst hj; simp
          · have hj' : g.perm.symm j ≠ x.uniqueVertex := fun h ↦ hj (by simp [← h])
            simp [hj, hj']
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

/-- The ideal carrier `|T| \ ν_T(I)` obtained by removing ideal vertices `I ⊆ F_0(T)`. -/
noncomputable def IdealCarrier (I : Set (T.Face 0)) : Set T.GeometricCarrier :=
  (T.vertexPoint '' I)ᶜ

end Carrier

end GeneralisedTriangulation

end LowDimTopology
