/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Coset.Card

/-!
# Graph Homomorphic Equivalence, Cores, and Retracts

This module develops the general theory of homomorphic equivalence, graph homomorphism cores,
retracts, and induced core subgraphs for simple graphs under standard Lean axioms:

1. **Homomorphic equivalence**: `SimpleGraph.HomEquivalent G H` holds when homomorphisms exist in
   both directions (`G →g H` and `H →g G`). It forms a reflexive, symmetric, and transitive
   relation invariant under graph isomorphism that preserves vertex colorability and chromatic
   number.
2. **Endomorphism automorphisms and finite rigidity**: `SimpleGraph.IsEndoIso f` characterizes
   endomorphisms `f : G →g G` induced by graph automorphisms `φ : G ≃g G`. On finite vertex sets,
   an endomorphism belongs to `SimpleGraph.IsEndoIso` if and only if it is bijective, injective,
   or surjective.
3. **Graph homomorphism cores**: `SimpleGraph.IsHomCore G` holds when every endomorphism of `G` is
   induced by an automorphism. Two cores are homomorphically equivalent if and only if they are
   isomorphic, and complete graphs on finite vertex types are cores.
4. **Retracts, induced core subgraphs, and vertex-transitive cores**: `SimpleGraph.IsGraphRetract`
   and `SimpleGraph.IsCoreSubgraph` formalize induced retracts and core subgraphs. Every induced
   core subgraph is a retract; every finite simple graph admits an induced core subgraph unique up
   to isomorphism; homomorphic equivalence of graphs with cores reduces to isomorphism of their
   cores; and for finite vertex-transitive graphs, every induced core subgraph is vertex-transitive
   with uniform homomorphism fibers whose vertex count divides the order of the ambient graph.

## Main declarations

* Homomorphic equivalence: `SimpleGraph.HomEquivalent`, `SimpleGraph.homEquivalent_def`,
  `SimpleGraph.homEquivalent_iff`, `SimpleGraph.HomEquivalent.refl`,
  `SimpleGraph.HomEquivalent.symm`, `SimpleGraph.HomEquivalent.trans`,
  `SimpleGraph.Iso.homEquivalent`, `SimpleGraph.HomEquivalent.colorable_iff`,
  `SimpleGraph.HomEquivalent.chromaticNumber_eq`.
* Endomorphism automorphisms & cores: `SimpleGraph.IsEndoIso`, `SimpleGraph.isEndoIso_def`,
  `SimpleGraph.isEndoIso_iff`, `SimpleGraph.IsEndoIso.bijective`, `SimpleGraph.isEndoIso_id`,
  `SimpleGraph.Iso.isEndoIso_toHom`, `SimpleGraph.isEndoIso_iff_bijective`,
  `SimpleGraph.isEndoIso_iff_injective`, `SimpleGraph.isEndoIso_iff_surjective`,
  `SimpleGraph.IsHomCore`, `SimpleGraph.isHomCore_def`, `SimpleGraph.isHomCore_iff`,
  `SimpleGraph.isHomCore_iff_forall_bijective`, `SimpleGraph.isHomCore_iff_forall_injective`,
  `SimpleGraph.isHomCore_iff_forall_surjective`, `SimpleGraph.Iso.isHomCore_iff`,
  `SimpleGraph.isHomCore_top`, `SimpleGraph.homEquivalent_iff_nonempty_iso_of_isHomCore`.
* Retracts, core existence/uniqueness, and vertex-transitive divisibility:
  `SimpleGraph.IsGraphRetract`, `SimpleGraph.isGraphRetract_def`,
  `SimpleGraph.isGraphRetract_iff`, `SimpleGraph.IsCoreSubgraph`,
  `SimpleGraph.isCoreSubgraph_def`, `SimpleGraph.isCoreSubgraph_iff`,
  `SimpleGraph.IsCoreSubgraph.isGraphRetract`, `SimpleGraph.exists_isCoreSubgraph`,
  `SimpleGraph.IsCoreSubgraph.nonempty_iso`, `SimpleGraph.homEquivalent_iff_nonempty_core_iso`,
  `SimpleGraph.IsCoreSubgraph.isVertexTransitive`,
  `SimpleGraph.IsCoreSubgraph.ncard_preimage_mul_eq`, `SimpleGraph.IsCoreSubgraph.ncard_dvd`,
  `SimpleGraph.isHomCore_top_fin_three`, `SimpleGraph.not_isHomCore_pathGraph_three`.
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Homomorphic Equivalence -/

section HomEquivalent

variable {V W U : Type*}

/-- Two simple graphs `G` and `H` are **homomorphically equivalent** if there exist graph
homomorphisms `G →g H` and `H →g G`. -/
def HomEquivalent (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nonempty (G →g H) ∧ Nonempty (H →g G)

/-- Definitional unfolding of `SimpleGraph.HomEquivalent`. -/
theorem homEquivalent_def (G : SimpleGraph V) (H : SimpleGraph W) :
    G.HomEquivalent H = (Nonempty (G →g H) ∧ Nonempty (H →g G)) := by rfl

/-- Characterization of `SimpleGraph.HomEquivalent`. -/
@[simp]
theorem homEquivalent_iff {G : SimpleGraph V} {H : SimpleGraph W} :
    G.HomEquivalent H ↔ Nonempty (G →g H) ∧ Nonempty (H →g G) := by rfl

/-- Every simple graph is homomorphically equivalent to itself. -/
theorem HomEquivalent.refl (G : SimpleGraph V) : G.HomEquivalent G :=
  ⟨⟨Hom.id⟩, ⟨Hom.id⟩⟩

/-- Homomorphic equivalence of simple graphs is symmetric. -/
theorem HomEquivalent.symm {G : SimpleGraph V} {H : SimpleGraph W} (h : G.HomEquivalent H) :
    H.HomEquivalent G :=
  ⟨h.2, h.1⟩

/-- Homomorphic equivalence of simple graphs is transitive. -/
theorem HomEquivalent.trans {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    (h₁ : G.HomEquivalent H) (h₂ : H.HomEquivalent K) : G.HomEquivalent K := by
  rcases h₁ with ⟨⟨f₁⟩, ⟨g₁⟩⟩
  rcases h₂ with ⟨⟨f₂⟩, ⟨g₂⟩⟩
  exact ⟨⟨f₂.comp f₁⟩, ⟨g₁.comp g₂⟩⟩

/-- Isomorphic simple graphs are homomorphically equivalent. -/
theorem Iso.homEquivalent {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HomEquivalent H :=
  ⟨⟨e.toHom⟩, ⟨e.symm.toHom⟩⟩

/-- Homomorphically equivalent simple graphs admit the same finite vertex colorabilities. -/
theorem HomEquivalent.colorable_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.HomEquivalent H) (n : ℕ) : G.Colorable n ↔ H.Colorable n := by
  rcases h with ⟨⟨f⟩, ⟨g⟩⟩
  exact ⟨fun ⟨c⟩ ↦ ⟨c.comp g⟩, fun ⟨c⟩ ↦ ⟨c.comp f⟩⟩

/-- Homomorphically equivalent simple graphs have equal chromatic numbers. -/
theorem HomEquivalent.chromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.HomEquivalent H) : G.chromaticNumber = H.chromaticNumber := by
  have heq : G.Colorable = H.Colorable := funext fun n ↦ propext (h.colorable_iff n)
  simp only [chromaticNumber, heq]

end HomEquivalent

/-! ### 2. Endomorphism Automorphisms, Finite Rigidity, and Graph Cores -/

section IsHomCore

variable {V W : Type*}

/-- A graph endomorphism `f : G →g G` is an **automorphism endomorphism** if its underlying vertex
map agrees with some graph automorphism `φ : G ≃g G`. -/
def IsEndoIso {G : SimpleGraph V} (f : G →g G) : Prop :=
  ∃ φ : G ≃g G, (φ : V → V) = f

/-- Definitional unfolding of `SimpleGraph.IsEndoIso`. -/
theorem isEndoIso_def {G : SimpleGraph V} (f : G →g G) :
    IsEndoIso f = ∃ φ : G ≃g G, (φ : V → V) = f := by rfl

/-- Characterization of `SimpleGraph.IsEndoIso`. -/
@[simp]
theorem isEndoIso_iff {G : SimpleGraph V} {f : G →g G} :
    IsEndoIso f ↔ ∃ φ : G ≃g G, (φ : V → V) = f := by rfl

/-- Every automorphism endomorphism is bijective on vertices. -/
theorem IsEndoIso.bijective {G : SimpleGraph V} {f : G →g G} (hf : IsEndoIso f) :
    Function.Bijective f := by
  rcases hf with ⟨φ, hφ⟩
  rw [← hφ]
  exact φ.bijective

/-- The identity endomorphism of any simple graph is induced by the identity automorphism. -/
theorem isEndoIso_id (G : SimpleGraph V) : IsEndoIso (Hom.id : G →g G) :=
  ⟨Iso.refl, rfl⟩

/-- The underlying homomorphism of any graph automorphism satisfies `SimpleGraph.IsEndoIso`. -/
theorem Iso.isEndoIso_toHom {G : SimpleGraph V} (φ : G ≃g G) : IsEndoIso φ.toHom :=
  ⟨φ, rfl⟩

/-- On a finite vertex type, a graph endomorphism is induced by an automorphism if and only if its
underlying vertex map is bijective. -/
theorem isEndoIso_iff_bijective [Finite V] {G : SimpleGraph V} {f : G →g G} :
    IsEndoIso f ↔ Function.Bijective f := by
  refine ⟨IsEndoIso.bijective, fun hf ↦ ?_⟩
  let eMap : G.edgeSet → G.edgeSet := fun e ↦
    ⟨Sym2.map f e.1, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y => exact f.map_adj he⟩
  have heInj : Function.Injective eMap := by
    rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ heq
    apply Subtype.ext
    exact Sym2.map.injective hf.injective (Subtype.ext_iff.mp heq)
  have heSurj : Function.Surjective eMap := Finite.surjective_of_injective heInj
  let eV : V ≃ V := Equiv.ofBijective f hf
  refine ⟨⟨eV, ?_⟩, rfl⟩
  intro u v
  refine ⟨fun huv ↦ ?_, fun huv ↦ f.map_adj huv⟩
  obtain ⟨⟨e, he⟩, hmap⟩ := heSurj ⟨s(f u, f v), huv⟩
  have he_eq : e = s(u, v) :=
    Sym2.map.injective hf.injective (Subtype.ext_iff.mp hmap)
  rwa [he_eq] at he

/-- On a finite vertex type, a graph endomorphism is induced by an automorphism if and only if it
is injective. -/
theorem isEndoIso_iff_injective [Finite V] {G : SimpleGraph V} {f : G →g G} :
    IsEndoIso f ↔ Function.Injective f :=
  isEndoIso_iff_bijective.trans
    ⟨Function.Bijective.injective, fun hinj ↦ ⟨hinj, Finite.surjective_of_injective hinj⟩⟩

/-- On a finite vertex type, a graph endomorphism is induced by an automorphism if and only if it
is surjective. -/
theorem isEndoIso_iff_surjective [Finite V] {G : SimpleGraph V} {f : G →g G} :
    IsEndoIso f ↔ Function.Surjective f := by
  rw [isEndoIso_iff_bijective]
  refine ⟨Function.Bijective.surjective, fun hsurj ↦ ?_⟩
  cases nonempty_fintype V
  exact (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, rfl⟩

/-- A simple graph `G` is a **homomorphism core** (or simply a **core**) if every graph
endomorphism `f : G →g G` is induced by a graph automorphism of `G`. -/
def IsHomCore (G : SimpleGraph V) : Prop :=
  ∀ f : G →g G, IsEndoIso f

/-- Definitional unfolding of `SimpleGraph.IsHomCore`. -/
theorem isHomCore_def (G : SimpleGraph V) :
    G.IsHomCore = ∀ f : G →g G, IsEndoIso f := by rfl

/-- Characterization of `SimpleGraph.IsHomCore`. -/
@[simp]
theorem isHomCore_iff {G : SimpleGraph V} :
    G.IsHomCore ↔ ∀ f : G →g G, IsEndoIso f := by rfl

/-- On a finite vertex type, `G` is a core if and only if every endomorphism of `G` is bijective. -/
theorem isHomCore_iff_forall_bijective [Finite V] {G : SimpleGraph V} :
    G.IsHomCore ↔ ∀ f : G →g G, Function.Bijective f :=
  forall_congr' fun _ ↦ isEndoIso_iff_bijective

/-- On a finite vertex type, `G` is a core if and only if every endomorphism of `G` is injective. -/
theorem isHomCore_iff_forall_injective [Finite V] {G : SimpleGraph V} :
    G.IsHomCore ↔ ∀ f : G →g G, Function.Injective f :=
  forall_congr' fun _ ↦ isEndoIso_iff_injective

/-- On a finite vertex type, `G` is a core if and only if every endomorphism of `G` is
surjective. -/
theorem isHomCore_iff_forall_surjective [Finite V] {G : SimpleGraph V} :
    G.IsHomCore ↔ ∀ f : G →g G, Function.Surjective f :=
  forall_congr' fun _ ↦ isEndoIso_iff_surjective

/-- Being a homomorphism core is preserved under graph isomorphism. -/
theorem Iso.isHomCore_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsHomCore ↔ H.IsHomCore := by
  constructor
  · intro hG f
    obtain ⟨φ, hφ⟩ := hG (e.symm.toHom.comp (f.comp e.toHom))
    refine ⟨(e.symm.trans φ).trans e, ?_⟩
    ext w
    have hw : φ (e.symm w) = e.symm (f (e (e.symm w))) := congrFun hφ (e.symm w)
    change e (φ (e.symm w)) = f w
    rw [hw, e.apply_symm_apply, e.apply_symm_apply]
  · intro hH f
    obtain ⟨φ, hφ⟩ := hH (e.toHom.comp (f.comp e.symm.toHom))
    refine ⟨(e.trans φ).trans e.symm, ?_⟩
    ext v
    have hv : φ (e v) = e (f (e.symm (e v))) := congrFun hφ (e v)
    change e.symm (φ (e v)) = f v
    rw [hv, e.symm_apply_apply, e.symm_apply_apply]

/-- Every complete graph on a finite vertex type is a homomorphism core. -/
theorem isHomCore_top [Finite V] : (⊤ : SimpleGraph V).IsHomCore := by
  rw [isHomCore_iff_forall_injective]
  intro f x y hxy
  by_contra hne
  exact (⊤ : SimpleGraph V).loopless.irrefl (f x) (by simpa [hxy] using f.map_adj hne)

/-- Two homomorphism cores are homomorphically equivalent if and only if they are isomorphic. -/
theorem homEquivalent_iff_nonempty_iso_of_isHomCore {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsHomCore) (hH : H.IsHomCore) :
    G.HomEquivalent H ↔ Nonempty (G ≃g H) := by
  refine ⟨fun ⟨⟨f⟩, ⟨g⟩⟩ ↦ ?_, fun ⟨e⟩ ↦ e.homEquivalent⟩
  obtain ⟨φ, hφ⟩ := hG (g.comp f)
  obtain ⟨ψ, hψ⟩ := hH (f.comp g)
  let invHom : H →g G := φ.symm.toHom.comp g
  have hLeft : ∀ x : V, invHom (f x) = x := by
    intro x
    have hx : g (f x) = φ x := (congrFun hφ x).symm
    change φ.symm (g (f x)) = x
    rw [hx, φ.symm_apply_apply]
  have hSurjF : Function.Surjective f := by
    intro y
    refine ⟨g (ψ.symm y), ?_⟩
    have hy : f (g (ψ.symm y)) = ψ (ψ.symm y) := (congrFun hψ (ψ.symm y)).symm
    rw [hy, ψ.apply_symm_apply]
  have hRight : ∀ y : W, f (invHom y) = y := by
    intro y
    obtain ⟨x, rfl⟩ := hSurjF y
    rw [hLeft x]
  refine ⟨⟨⟨f, invHom, hLeft, hRight⟩, ?_⟩⟩
  intro u v
  refine ⟨fun huv ↦ ?_, fun huv ↦ f.map_adj huv⟩
  simpa [hLeft u, hLeft v] using invHom.map_adj huv

end IsHomCore

/-! ### 3. Retracts, Induced Core Subgraphs, and Vertex-Transitive Cores -/

section CoreSubgraph

variable {V W : Type*}

/-- A subset `S : Set V` is a **graph retract** of `G` if there exists a homomorphism
`r : G →g G.induce S` fixing every vertex of `S`. -/
def IsGraphRetract (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ r : G →g G.induce S, ∀ x : S, r x.1 = x

/-- Definitional unfolding of `SimpleGraph.IsGraphRetract`. -/
theorem isGraphRetract_def (G : SimpleGraph V) (S : Set V) :
    G.IsGraphRetract S = ∃ r : G →g G.induce S, ∀ x : S, r x.1 = x := by rfl

/-- Characterization of `SimpleGraph.IsGraphRetract`. -/
@[simp]
theorem isGraphRetract_iff {G : SimpleGraph V} {S : Set V} :
    G.IsGraphRetract S ↔ ∃ r : G →g G.induce S, ∀ x : S, r x.1 = x := by rfl

/-- A subset `S : Set V` is an **induced core subgraph** of `G` if `G.induce S` is a homomorphism
core and `G` admits a homomorphism into `G.induce S`. -/
def IsCoreSubgraph (G : SimpleGraph V) (S : Set V) : Prop :=
  (G.induce S).IsHomCore ∧ Nonempty (G →g G.induce S)

/-- Definitional unfolding of `SimpleGraph.IsCoreSubgraph`. -/
theorem isCoreSubgraph_def (G : SimpleGraph V) (S : Set V) :
    G.IsCoreSubgraph S = ((G.induce S).IsHomCore ∧ Nonempty (G →g G.induce S)) := by rfl

/-- Characterization of `SimpleGraph.IsCoreSubgraph`. -/
@[simp]
theorem isCoreSubgraph_iff {G : SimpleGraph V} {S : Set V} :
    G.IsCoreSubgraph S ↔ (G.induce S).IsHomCore ∧ Nonempty (G →g G.induce S) := by rfl

/-- Every induced core subgraph of `G` is a graph retract of `G`. -/
theorem IsCoreSubgraph.isGraphRetract {G : SimpleGraph V} {S : Set V}
    (hS : G.IsCoreSubgraph S) : G.IsGraphRetract S := by
  rcases hS with ⟨hcore, ⟨f⟩⟩
  let ι : G.induce S →g G := (Embedding.induce S).toHom
  obtain ⟨φ, hφ⟩ := hcore (f.comp ι)
  refine ⟨φ.symm.toHom.comp f, fun x ↦ ?_⟩
  have hx : f x.1 = φ x := (congrFun hφ x).symm
  change φ.symm (f x.1) = x
  rw [hx, φ.symm_apply_apply]

/-- Every finite simple graph admits an induced core subgraph. -/
theorem exists_isCoreSubgraph [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, G.IsCoreSubgraph S := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ S : Set V, S.ncard = n ∧ Nonempty (G →g G.induce S)
  have hP : ∃ n, P n := by
    refine ⟨(Set.univ : Set V).ncard, Set.univ, rfl, ⟨⟨fun v ↦ ⟨v, trivial⟩, ?_⟩⟩⟩
    intro u v huv
    exact huv
  obtain ⟨S, hScard, ⟨f⟩⟩ := Nat.find_spec hP
  refine ⟨S, ?_, ⟨f⟩⟩
  rw [isHomCore_iff_forall_surjective]
  intro g
  let T : Set V := Subtype.val '' Set.range g
  have hTS : T ⊆ S := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  let hGT : G →g G.induce T :=
    { toFun := fun v ↦ ⟨(g (f v)).1, ⟨g (f v), ⟨f v, rfl⟩, rfl⟩⟩
      map_rel' := by
        intro u v huv
        exact g.map_adj (f.map_adj huv) }
  have hmin : S.ncard ≤ T.ncard := hScard ▸ Nat.find_min' hP ⟨T, rfl, ⟨hGT⟩⟩
  have hTeq : T = S := Set.eq_of_subset_of_ncard_le hTS hmin S.toFinite
  intro y
  have hyT : y.1 ∈ T := hTeq.symm ▸ y.2
  rcases hyT with ⟨z, ⟨x, rfl⟩, hzy⟩
  exact ⟨x, Subtype.ext hzy⟩

/-- Any two induced core subgraphs of `G` are isomorphic as simple graphs. -/
theorem IsCoreSubgraph.nonempty_iso {G : SimpleGraph V} {S₁ S₂ : Set V}
    (h₁ : G.IsCoreSubgraph S₁) (h₂ : G.IsCoreSubgraph S₂) :
    Nonempty (G.induce S₁ ≃g G.induce S₂) := by
  rw [← homEquivalent_iff_nonempty_iso_of_isHomCore h₁.1 h₂.1]
  rcases h₁.2 with ⟨f₁⟩
  rcases h₂.2 with ⟨f₂⟩
  exact ⟨⟨f₂.comp (Embedding.induce S₁).toHom⟩, ⟨f₁.comp (Embedding.induce S₂).toHom⟩⟩

/-- Two graphs possessing induced core subgraphs are homomorphically equivalent if and only if
their induced core subgraphs are isomorphic. -/
theorem homEquivalent_iff_nonempty_core_iso {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set V} {T : Set W} (hS : G.IsCoreSubgraph S) (hT : H.IsCoreSubgraph T) :
    G.HomEquivalent H ↔ Nonempty (G.induce S ≃g H.induce T) := by
  rw [← homEquivalent_iff_nonempty_iso_of_isHomCore hS.1 hT.1]
  rcases hS.2 with ⟨fS⟩
  rcases hT.2 with ⟨fT⟩
  have hGS : G.HomEquivalent (G.induce S) := ⟨⟨fS⟩, ⟨(Embedding.induce S).toHom⟩⟩
  have hHT : H.HomEquivalent (H.induce T) := ⟨⟨fT⟩, ⟨(Embedding.induce T).toHom⟩⟩
  exact ⟨fun h ↦ (hGS.symm.trans h).trans hHT, fun h ↦ (hGS.trans h).trans hHT.symm⟩

/-- Every induced core subgraph of a vertex-transitive graph is vertex-transitive. -/
theorem IsCoreSubgraph.isVertexTransitive {G : SimpleGraph V} {S : Set V}
    (hvt : G.IsVertexTransitive) (hS : G.IsCoreSubgraph S) :
    (G.induce S).IsVertexTransitive := by
  rw [isVertexTransitive_iff] at hvt ⊢
  obtain ⟨r, hr⟩ := hS.isGraphRetract
  intro x y
  obtain ⟨α, hα⟩ := hvt x.1 y.1
  let e : G.induce S →g G.induce S := r.comp (α.toHom.comp (Embedding.induce S).toHom)
  obtain ⟨ψ, hψ⟩ := hS.1 e
  refine ⟨ψ, ?_⟩
  have hx : ψ x = r (α x.1) := congrFun hψ x
  rw [hx, hα, hr y]

/-- In a finite vertex-transitive graph `G`, every fiber `f ⁻¹' {y}` of any homomorphism
`f : G →g G.induce S` onto an induced core subgraph satisfies
`(f ⁻¹' {y}).ncard * S.ncard = Nat.card V`. -/
theorem IsCoreSubgraph.ncard_preimage_mul_eq [Finite V] {G : SimpleGraph V} {S : Set V}
    (hvt : G.IsVertexTransitive) (hS : G.IsCoreSubgraph S)
    (f : G →g G.induce S) (y : S) :
    (f ⁻¹' {y}).ncard * S.ncard = Nat.card V := by
  classical
  cases nonempty_fintype V
  let A : Subgroup (Equiv.Perm V) :=
    { carrier := {σ : Equiv.Perm V | ∀ u v : V, G.Adj (σ u) (σ v) ↔ G.Adj u v}
      one_mem' := fun _ _ ↦ Iff.rfl
      mul_mem' := fun {σ₁ σ₂} h₁ h₂ u v ↦ (h₁ (σ₂ u) (σ₂ v)).trans (h₂ u v)
      inv_mem' := fun {σ} h u v ↦ by
        have h' := h (σ⁻¹ u) (σ⁻¹ v)
        simpa using h'.symm }
  have htrans : MulAction.IsPretransitive A V := by
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨φ, hφ⟩ := hvt u v
    exact ⟨⟨φ.toEquiv, fun a b ↦ φ.map_rel_iff⟩, hφ⟩
  let ι : G.induce S →g G := (Embedding.induce S).toHom
  have hTransversal : ∀ φ : A,
      (Finset.univ.filter fun x : S ↦ f (φ.1 x.1) = y).card = 1 := by
    intro φ
    let φIso : G ≃g G := ⟨φ.1, fun {a b} ↦ φ.2 a b⟩
    obtain ⟨ψ, hψ⟩ := hS.1 (f.comp (φIso.toHom.comp ι))
    have hbij : Function.Bijective (fun x : S ↦ f (φ.1 x.1)) := by
      have heq : (fun x : S ↦ f (φ.1 x.1)) = ψ :=
        funext fun x ↦ by simpa [ι, φIso] using (congrFun hψ x).symm
      rw [heq]
      exact ψ.bijective
    obtain ⟨x₀, hx₀, huniq⟩ := hbij.existsUnique y
    rw [Finset.card_eq_one]
    refine ⟨x₀, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hx ↦ huniq x hx, fun hx ↦ hx ▸ hx₀⟩
  have hLHS :
      (∑ φ : A, (Finset.univ.filter fun x : S ↦ f (φ.1 x.1) = y).card) = Fintype.card A := by
    simp [hTransversal]
  let F : Finset V := Finset.univ.filter fun v : V ↦ f v = y
  have hSwap :
      (∑ φ : A, (Finset.univ.filter fun x : S ↦ f (φ.1 x.1) = y).card) =
        ∑ x : S, ∑ v ∈ F, (Finset.univ.filter fun φ : A ↦ φ.1 x.1 = v).card := by
    calc
      (∑ φ : A, (Finset.univ.filter fun x : S ↦ f (φ.1 x.1) = y).card)
          = ∑ φ : A, ∑ x : S, if f (φ.1 x.1) = y then 1 else 0 := by
            refine Finset.sum_congr rfl fun φ _ ↦ ?_
            rw [Finset.card_filter]
      _ = ∑ x : S, ∑ φ : A, if f (φ.1 x.1) = y then 1 else 0 := Finset.sum_comm
      _ = ∑ x : S, ∑ v ∈ F, (Finset.univ.filter fun φ : A ↦ φ.1 x.1 = v).card := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hpart :
                (∑ v ∈ F, (Finset.univ.filter fun φ : A ↦ φ.1 x.1 = v).card) =
                  (Finset.univ.filter fun φ : A ↦ φ.1 x.1 ∈ F).card := by
              rw [← Finset.card_biUnion]
              · congr 1
                ext φ
                simp
              · intro v₁ _ v₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]
                intro φ h₁ h₂
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
                exact hne (h₁.symm.trans h₂)
            rw [hpart, Finset.card_filter]
            refine Finset.sum_congr rfl fun φ _ ↦ ?_
            simp [F]
  have hCoset : ∀ (u v : V),
      (Finset.univ.filter fun φ : A ↦ φ.1 u = v).card * Fintype.card V = Fintype.card A := by
    intro u v
    obtain ⟨φ₀, hφ₀⟩ := htrans.exists_smul_eq u v
    have hv : v = φ₀.1 u := hφ₀.symm
    rw [hv]
    have hcard_bij :
        (Finset.univ.filter fun φ : A ↦ φ.1 u = φ₀.1 u).card =
          Fintype.card (MulAction.stabilizer A u) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      refine
        { toFun := fun φ ↦ ⟨φ₀⁻¹ * φ.1, ?_⟩
          invFun := fun ψ ↦ ⟨φ₀ * ψ.1, ?_⟩
          left_inv := fun φ ↦ Subtype.ext (mul_inv_cancel_left φ₀ φ.1)
          right_inv := fun ψ ↦ Subtype.ext (inv_mul_cancel_left φ₀ ψ.1) }
      · have hφ : φ.1.1 u = φ₀.1 u := (Finset.mem_filter.mp φ.2).2
        change φ₀.1.symm (φ.1.1 u) = u
        rw [hφ, φ₀.1.symm_apply_apply]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hψ : ψ.1.1 u = u := ψ.2
        change φ₀.1 (ψ.1.1 u) = φ₀.1 u
        rw [hψ]
    rw [hcard_bij]
    have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group A u
    have horb_card : Fintype.card (MulAction.orbit A u) = Fintype.card V :=
      Fintype.card_congr
        { toFun := Subtype.val
          invFun := fun v ↦ ⟨v, htrans.exists_smul_eq u v⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [horb_card, mul_comm] at hmul
    exact hmul
  have hMul : Fintype.card A * Fintype.card V = F.card * Fintype.card S * Fintype.card A := by
    calc
      Fintype.card A * Fintype.card V
          = (∑ x : S, ∑ v ∈ F, (Finset.univ.filter fun φ : A ↦ φ.1 x.1 = v).card) *
              Fintype.card V := by
            rw [← hLHS, hSwap]
      _ = ∑ x : S, ∑ v ∈ F,
            (Finset.univ.filter fun φ : A ↦ φ.1 x.1 = v).card * Fintype.card V := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul]
      _ = ∑ _x : S, ∑ _v ∈ F, Fintype.card A := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            exact hCoset x.1 v
      _ = Fintype.card S * (F.card * Fintype.card A) := by
            simp
      _ = F.card * Fintype.card S * Fintype.card A := by
            rw [← mul_assoc, mul_comm (Fintype.card S) F.card]
  have hApos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨1⟩
  have hMul' : F.card * Fintype.card S * Fintype.card A = Fintype.card V * Fintype.card A :=
    hMul.symm.trans (mul_comm (Fintype.card A) (Fintype.card V))
  have hCancel : F.card * Fintype.card S = Fintype.card V :=
    Nat.eq_of_mul_eq_mul_right hApos hMul'
  have hFcard : (f ⁻¹' {y}).ncard = F.card := by
    have hset : f ⁻¹' {y} = (F : Set V) := by
      ext v
      simp [F]
    rw [hset, Set.ncard_coe_finset]
  have hScard : S.ncard = Fintype.card S := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rw [hFcard, hScard, Nat.card_eq_fintype_card]
  exact hCancel

/-- In a finite vertex-transitive graph `G`, the vertex count of any induced core subgraph `S`
divides `Nat.card V`. -/
theorem IsCoreSubgraph.ncard_dvd [Finite V] {G : SimpleGraph V} {S : Set V}
    (hvt : G.IsVertexTransitive) (hS : G.IsCoreSubgraph S) :
    S.ncard ∣ Nat.card V := by
  by_cases hV : Nonempty V
  · rcases hS.2 with ⟨f⟩
    obtain ⟨v₀⟩ := hV
    exact ⟨(f ⁻¹' {f v₀}).ncard,
      (hS.ncard_preimage_mul_eq hvt f (f v₀)).symm.trans (mul_comm _ S.ncard)⟩
  · have : IsEmpty V := not_nonempty_iff.mp hV
    cases nonempty_fintype V
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    exact dvd_zero S.ncard

/-! ### 4. Concrete Separating Witnesses -/

/-- The complete graph on `Fin 3` is a homomorphism core. -/
theorem isHomCore_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsHomCore :=
  isHomCore_top

/-- The 3-vertex path `pathGraph 3` is not a homomorphism core, as folding both endpoints onto `0`
yields a non-injective endomorphism. -/
theorem not_isHomCore_pathGraph_three : ¬ (pathGraph 3).IsHomCore := by
  rw [isHomCore_iff_forall_injective]
  push Not
  let fold : pathGraph 3 →g pathGraph 3 :=
    { toFun := fun i ↦ if i = 1 then 1 else 0
      map_rel' := by
        intro u v huv
        fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj] }
  refine ⟨fold, fun hinj ↦ ?_⟩
  have h02 : fold 0 = fold 2 := rfl
  exact absurd (hinj h02) (by decide)

end CoreSubgraph

end SimpleGraph
