module

public import PaperLib.Combinatorics.Hypergraph.PartBlowup
public import PaperLib.Combinatorics.Hypergraph.TuranMonotonicity

import Mathlib.Data.Fintype.Perm
import TauCeti.Data.Nat.BitIndices

/-!
# Homomorphism Closure, Hypergraph Class Lagrangians, and Finite-Order Turán Approximation

Reusable extremal hypergraph theory built over `TauCeti.UniformHypergraph`, extending
`PaperLib.Combinatorics.Hypergraph.PartBlowup` and
`PaperLib.Combinatorics.Hypergraph.TuranMonotonicity`:

1. **Monotone classes, general blowups, vertex cloning, and active cores**: `IsMonotoneClass`,
   `forbClass`, `FamilyHasNonemptyEdges`, `blowupOfClasses` (and identification with
   `TauCeti.UniformHypergraph.partBlowup`), `IsBlowupClosed`, `cloneVertexProj`, `cloneVertex`,
   `activeCoreFin`, `activeCoreFamily`, `IsHomFreeFamily`, and blowup/homomorphism-freeness
   closure (`hom_iff_embeds_partBlowup`, `isBlowupClosed_forbClass_homImagesFamily`).
2. **Normalized hypergraph and class Lagrangians**: `normLagrangian`, `classLagrangian`,
   `normClassLagrangian`, elementary symmetric polynomials `elemSymm`, ordered relation polynomials
   `relLagrangianPoly`, weighted pattern homomorphism densities `weightedPatternHomDensity`, and
   homomorphism monotonicity `lagrangian_mono_of_isHom` / `normLagrangian_mono_of_isHom`.
3. **Homomorphic closure, finite-template representation, and finite-order approximation**:
   `turanDensity_eq_sInf_finite`, `turanDensity_activeCoreFamily_eq`,
   `normClassLagrangian_forbClass_homImagesFamily_activeCore`,
   `turanDensity_eq_sSup_normLagrangian`, `piHom`, `thetaRM`, `finite_approximation_bounds`,
   and `piHom_sub_turanDensity_le`.
4. **Canonical bitset coding and finite hypergraph enumeration**: `finsetBitCode`,
   `hypergraphBitCode`, `IsCanonIsoRep`, `allHypergraphsFinset`, `allHypergraphsUpTo`, and
   `exists_canonIsoRep`.
5. **Non-vacuity and separation witnesses**: concrete 0-axiom calculations separating
   homomorphism-freeness, blowup-closure, and nonempty-edge families.

## Main declarations

- `Hypergraph.IsMonotoneClass`, `Hypergraph.forbClass`, `Hypergraph.FamilyHasNonemptyEdges`,
  `Hypergraph.blowupOfClasses`, `Hypergraph.IsBlowupClosed`, `Hypergraph.cloneVertexProj`,
  `Hypergraph.cloneVertex`, `Hypergraph.activeCoreFin`, `Hypergraph.activeCoreFamily`,
  `Hypergraph.IsHomFreeFamily`, `Hypergraph.partBlowup_eq_blowupOfClasses`,
  `Hypergraph.hom_iff_embeds_partBlowup`, `Hypergraph.isBlowupClosed_forbClass_homImagesFamily`
- `Hypergraph.normLagrangian`, `Hypergraph.classLagrangian`, `Hypergraph.normClassLagrangian`,
  `Hypergraph.elemSymm`, `Hypergraph.relLagrangianPoly`, `Hypergraph.weightedPatternHomDensity`,
  `Hypergraph.lagrangian_mono_of_isHom`, `Hypergraph.normLagrangian_mono_of_isHom`
- `Hypergraph.turanDensity_eq_sInf_finite`, `Hypergraph.isHomFreeFamily_activeCoreFamily_iff`,
  `Hypergraph.turanDensity_activeCoreFamily_eq`,
  `Hypergraph.normClassLagrangian_forbClass_homImagesFamily_activeCore`,
  `Hypergraph.turanDensity_eq_sSup_normLagrangian`, `Hypergraph.piHom`, `Hypergraph.thetaRM`,
  `Hypergraph.finite_approximation_bounds`, `Hypergraph.piHom_sub_turanDensity_le`
- `Hypergraph.finsetBitCode`, `Hypergraph.hypergraphBitCode`, `Hypergraph.IsCanonIsoRep`,
  `Hypergraph.allHypergraphsFinset`, `Hypergraph.allHypergraphsUpTo`,
  `Hypergraph.exists_canonIsoRep`
-/

public section

open Finset Filter TauCeti TauCeti.UniformHypergraph

namespace Hypergraph

/-! ### 1. Families, monotone classes, blowups, vertex cloning, and active cores -/

section FamiliesAndBlowups

/-- A class of finite `r`-uniform hypergraphs (on `Fin m`) closed under embeddings of smaller
hypergraphs. -/
def IsMonotoneClass (r : ℕ) (𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : Prop :=
  ∀ ⦃m₁ m₂ : ℕ⦄ {F : UniformHypergraph r (Fin m₁)} {G : UniformHypergraph r (Fin m₂)},
    ⟨m₂, G⟩ ∈ 𝒞 → F.Embeds G → ⟨m₁, F⟩ ∈ 𝒞

/-- Definitional unfolding of `IsMonotoneClass`. -/
lemma isMonotoneClass_def (r : ℕ) (𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    IsMonotoneClass r 𝒞 =
      ∀ ⦃m₁ m₂ : ℕ⦄ {F : UniformHypergraph r (Fin m₁)} {G : UniformHypergraph r (Fin m₂)},
        ⟨m₂, G⟩ ∈ 𝒞 → F.Embeds G → ⟨m₁, F⟩ ∈ 𝒞 := by rfl

/-- The forbidden class `Forb(ℱ)` of finite `r`-uniform hypergraphs (on `Fin m`) that are
`ℱ`-free. -/
def forbClass (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    Set (Σ m : ℕ, UniformHypergraph r (Fin m)) :=
  {G | G.2.IsFree ℱ}

/-- Definitional unfolding of `forbClass`. -/
lemma forbClass_def (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    forbClass r ℱ = {G | G.2.IsFree ℱ} := by rfl

/-- Membership characterization for `forbClass`. -/
@[simp, grind =] lemma mem_forbClass_iff {r : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {G : Σ m : ℕ, UniformHypergraph r (Fin m)} :
    G ∈ forbClass r ℱ ↔ G.2.IsFree ℱ := Iff.rfl

/-- Predicate stating that every forbidden hypergraph in `ℱ` has at least one edge. -/
def FamilyHasNonemptyEdges {r : ℕ} (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : Prop :=
  ∀ F ∈ ℱ, F.2.edges.Nonempty

/-- Definitional unfolding of `FamilyHasNonemptyEdges`. -/
lemma familyHasNonemptyEdges_def {r : ℕ} (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    FamilyHasNonemptyEdges ℱ = ∀ F ∈ ℱ, F.2.edges.Nonempty := by rfl

/-- General blowup of an `r`-uniform hypergraph `G` replacing each vertex `u : U` by a (possibly
empty) finite vertex class `V u`, carried on the disjoint union `Σ u : U, V u`. -/
def blowupOfClasses {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (G : UniformHypergraph r U) (V : U → Type*) [∀ u, Fintype (V u)] :
    UniformHypergraph r (Σ u : U, V u) where
  edges := (Finset.univ : Finset (Σ u : U, V u)).powersetCard r |>.filter
    fun e ↦ e.image Sigma.fst ∈ G.edges
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- Definitional unfolding of `blowupOfClasses`. -/
lemma blowupOfClasses_def {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (G : UniformHypergraph r U) (V : U → Type*) [∀ u, Fintype (V u)] :
    blowupOfClasses G V =
      ⟨(Finset.univ : Finset (Σ u : U, V u)).powersetCard r |>.filter
        fun e ↦ e.image Sigma.fst ∈ G.edges,
        fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization for hyperedges of `blowupOfClasses G V`. -/
@[simp, grind =] lemma mem_edges_blowupOfClasses_iff {r : ℕ} {U : Type*} [Fintype U]
    [DecidableEq U] {G : UniformHypergraph r U} {V : U → Type*} [∀ u, Fintype (V u)]
    {e : Finset (Σ u : U, V u)} :
    e ∈ (blowupOfClasses G V).edges ↔ #e = r ∧ e.image Sigma.fst ∈ G.edges := by
  rw [blowupOfClasses_def]; simp [Finset.mem_powersetCard]

/-- Canonical identification `G.partBlowup m = blowupOfClasses G (fun v ↦ Fin (m v))`. -/
theorem partBlowup_eq_blowupOfClasses {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) (m : V → ℕ) :
    G.partBlowup m = blowupOfClasses G (fun v ↦ Fin (m v)) := by
  ext e
  simp only [mem_edges_partBlowup_iff, mem_edges_blowupOfClasses_iff]
  exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, G.edge_card _ h3, h3⟩⟩

/-- Exact edge count of a general class blowup `blowupOfClasses G W`. -/
theorem card_edges_blowupOfClasses {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (G : UniformHypergraph r U) (W : U → Type*) [∀ u, Fintype (W u)] :
    #(blowupOfClasses G W).edges = ∑ e ∈ G.edges, ∏ u ∈ e, Fintype.card (W u) := by
  let w : U → ℕ := fun u ↦ Fintype.card (W u)
  let φ : (Σ u : U, W u) ≃ (Σ u : U, Fin (w u)) :=
    Equiv.sigmaCongrRight fun u ↦ Fintype.equivFin (W u)
  have hmap : (blowupOfClasses G W).mapEquiv φ = G.partBlowup w := by
    rw [partBlowup_eq_blowupOfClasses]
    ext e
    rw [mem_mapEquiv_edges_iff, mem_edges_blowupOfClasses_iff, mem_edges_blowupOfClasses_iff,
      card_map]
    have hfst : ∀ p : Σ u : U, Fin (w u), (φ.symm p).1 = p.1 := fun ⟨u, i⟩ ↦ by
      dsimp [φ]; rw [Equiv.sigmaCongrRight_symm]; rfl
    have himg : (e.map φ.symm.toEmbedding).image Sigma.fst = e.image Sigma.fst := by
      ext u
      simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨_, ⟨p, hp, rfl⟩, hpu⟩ ↦ ⟨p, hp, (hfst p).symm.trans hpu⟩,
        fun ⟨p, hp, hpu⟩ ↦ ⟨φ.symm p, ⟨p, hp, rfl⟩, (hfst p).trans hpu⟩⟩
    rw [himg]
  rw [← card_edges_mapEquiv φ (blowupOfClasses G W), hmap, G.card_edges_partBlowup w]

/-- First-coordinate projection from `blowupOfClasses G V` to `G` is a homomorphism. -/
theorem isHom_fst_blowupOfClasses {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (G : UniformHypergraph r U) (V : U → Type*) [∀ u, Fintype (V u)] :
    (blowupOfClasses G V).IsHom G Sigma.fst :=
  isHom_iff.mpr fun _ he ↦ (mem_edges_blowupOfClasses_iff.mp he).2

/-- A class `𝒞` of finite `r`-uniform hypergraphs is blowup closed if it is closed under
vertex-weighted blowups `G.partBlowup c` reindexed to `Fin`. -/
def IsBlowupClosed (r : ℕ) (𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : Prop :=
  ∀ ⦃m : ℕ⦄ (G : UniformHypergraph r (Fin m)) (c : Fin m → ℕ)
    (e : (Σ u : Fin m, Fin (c u)) ≃ Fin (Fintype.card (Σ u : Fin m, Fin (c u)))),
    ⟨m, G⟩ ∈ 𝒞 → ⟨_, (G.partBlowup c).mapEquiv e⟩ ∈ 𝒞

/-- Definitional unfolding of `IsBlowupClosed`. -/
lemma isBlowupClosed_def (r : ℕ) (𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    IsBlowupClosed r 𝒞 =
      ∀ ⦃m : ℕ⦄ (G : UniformHypergraph r (Fin m)) (c : Fin m → ℕ)
        (e : (Σ u : Fin m, Fin (c u)) ≃ Fin (Fintype.card (Σ u : Fin m, Fin (c u)))),
        ⟨m, G⟩ ∈ 𝒞 → ⟨_, (G.partBlowup c).mapEquiv e⟩ ∈ 𝒞 := by rfl

/-- Projection map `{u : U // u ≠ v} ⊕ C → U` collapsing clones `C` to vertex `v : U`. -/
def cloneVertexProj {U : Type*} (v : U) (C : Type*) : {u : U // u ≠ v} ⊕ C → U :=
  Sum.elim Subtype.val (fun _ ↦ v)

/-- Definitional unfolding of `cloneVertexProj`. -/
lemma cloneVertexProj_def {U : Type*} (v : U) (C : Type*) :
    cloneVertexProj v C = Sum.elim Subtype.val (fun _ ↦ v) := by rfl

/-- Left-summand evaluation of `cloneVertexProj`. -/
@[simp, grind =] lemma cloneVertexProj_inl {U : Type*} (v : U) (C : Type*)
    (u : {u : U // u ≠ v}) : cloneVertexProj v C (Sum.inl u) = u.1 := by rfl

/-- Right-summand evaluation of `cloneVertexProj`. -/
@[simp, grind =] lemma cloneVertexProj_inr {U : Type*} (v : U) (C : Type*) (c : C) :
    cloneVertexProj v C (Sum.inr c) = v := by rfl

/-- Single-vertex cloning of `v : U` into an arbitrary finite clone type `C`. -/
def cloneVertex {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (G : UniformHypergraph r U) (v : U) (C : Type*) [Fintype C] :
    UniformHypergraph r ({u : U // u ≠ v} ⊕ C) where
  edges := (Finset.univ : Finset ({u : U // u ≠ v} ⊕ C)).powersetCard r |>.filter
    fun e ↦ e.image (cloneVertexProj v C) ∈ G.edges
  edge_card _ he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- Definitional unfolding of `cloneVertex`. -/
lemma cloneVertex_def {r : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (G : UniformHypergraph r U) (v : U) (C : Type*) [Fintype C] :
    cloneVertex G v C =
      ⟨(Finset.univ : Finset ({u : U // u ≠ v} ⊕ C)).powersetCard r |>.filter
        fun e ↦ e.image (cloneVertexProj v C) ∈ G.edges,
        fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization for hyperedges of `cloneVertex G v C`. -/
@[simp, grind =] lemma mem_edges_cloneVertex_iff {r : ℕ} {U : Type*} [Fintype U]
    [DecidableEq U] {G : UniformHypergraph r U} {v : U} {C : Type*} [Fintype C]
    {e : Finset ({u : U // u ≠ v} ⊕ C)} :
    e ∈ (cloneVertex G v C).edges ↔ #e = r ∧ e.image (cloneVertexProj v C) ∈ G.edges := by
  rw [cloneVertex_def]; simp [Finset.mem_powersetCard]

/-- Canonical isomorphism identifying `cloneVertex G v (Fin m)` with `G.blowupVertex v m`. -/
def cloneVertexFinIsoBlowupVertex {r m : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (G : UniformHypergraph r U) (v : U) :
    (cloneVertex G v (Fin m)).Iso (G.blowupVertex v m) where
  toEquiv := Equiv.refl _
  mem_edges_iff {e} _ := by
    simp only [Equiv.refl_toEmbedding, map_refl, mem_edges_cloneVertex_iff,
      mem_edges_blowupVertex_iff, cloneVertexProj_def, blowupVertexProj_def]

/-- Underlying equivalence of `cloneVertexFinIsoBlowupVertex`. -/
@[simp, grind =] lemma cloneVertexFinIsoBlowupVertex_toEquiv {r m : ℕ} {U : Type*}
    [Fintype U] [DecidableEq U] (G : UniformHypergraph r U) (v : U) :
    (cloneVertexFinIsoBlowupVertex (m := m) G v).toEquiv = Equiv.refl _ := by
  rw [cloneVertexFinIsoBlowupVertex]

/-- Forward application of `cloneVertexFinIsoBlowupVertex`. -/
@[simp, grind =] lemma cloneVertexFinIsoBlowupVertex_apply {r m : ℕ} {U : Type*}
    [Fintype U] [DecidableEq U] (G : UniformHypergraph r U) (v : U)
    (x : {u : U // u ≠ v} ⊕ Fin m) : cloneVertexFinIsoBlowupVertex G v x = x := by
  rw [← Iso.coe_toEquiv, cloneVertexFinIsoBlowupVertex_toEquiv]; rfl

/-- Inverse application of `cloneVertexFinIsoBlowupVertex`. -/
@[simp, grind =] lemma cloneVertexFinIsoBlowupVertex_symm_apply {r m : ℕ} {U : Type*}
    [Fintype U] [DecidableEq U] (G : UniformHypergraph r U) (v : U)
    (x : {u : U // u ≠ v} ⊕ Fin m) : (cloneVertexFinIsoBlowupVertex G v).symm x = x := by
  rw [← Iso.coe_toEquiv, Iso.symm_toEquiv, cloneVertexFinIsoBlowupVertex_toEquiv]; rfl

/-- Canonical `Fin`-indexed active core of a finite `r`-uniform hypergraph `F`, obtained by
deleting isolated vertices and reindexing `F.activeVertices` canonically in order. -/
@[expose] def activeCoreFin {r m : ℕ} (F : UniformHypergraph r (Fin m)) :
    Σ k : ℕ, UniformHypergraph r (Fin k) :=
  ⟨F.activeVertices.card,
    F.activeCore.mapEquiv (F.activeVertices.orderIsoOfFin rfl).symm.toEquiv⟩

/-- Definitional unfolding of `activeCoreFin`. -/
lemma activeCoreFin_def {r m : ℕ} (F : UniformHypergraph r (Fin m)) :
    activeCoreFin F = ⟨F.activeVertices.card,
      F.activeCore.mapEquiv (F.activeVertices.orderIsoOfFin rfl).symm.toEquiv⟩ := by rfl

/-- Vertex count of `activeCoreFin F`. -/
@[simp, grind =] lemma activeCoreFin_fst {r m : ℕ} (F : UniformHypergraph r (Fin m)) :
    (activeCoreFin F).1 = F.activeVertices.card := by rfl

/-- Canonical hypergraph isomorphism between `F.activeCore` and `(activeCoreFin F).2`. -/
def activeCoreFinIso {r m : ℕ} (F : UniformHypergraph r (Fin m)) :
    F.activeCore.Iso (activeCoreFin F).2 :=
  F.activeCore.isoMapEquiv (F.activeVertices.orderIsoOfFin rfl).symm.toEquiv

/-- Underlying equivalence of `activeCoreFinIso`. -/
@[simp, grind =] lemma activeCoreFinIso_toEquiv {r m : ℕ} (F : UniformHypergraph r (Fin m)) :
    (activeCoreFinIso F).toEquiv = (F.activeVertices.orderIsoOfFin rfl).symm.toEquiv := by
  rw [activeCoreFinIso, isoMapEquiv_toEquiv]

/-- Forward application of `activeCoreFinIso`. -/
@[simp, grind =] lemma activeCoreFinIso_apply {r m : ℕ} (F : UniformHypergraph r (Fin m))
    (x : ↥F.activeVertices) :
    activeCoreFinIso F x = (F.activeVertices.orderIsoOfFin rfl).symm x := by
  rw [← Iso.coe_toEquiv, activeCoreFinIso_toEquiv]; rfl

/-- Inverse application of `activeCoreFinIso`. -/
@[simp, grind =] lemma activeCoreFinIso_symm_apply {r m : ℕ} (F : UniformHypergraph r (Fin m))
    (y : Fin F.activeVertices.card) :
    (activeCoreFinIso F).symm y = F.activeVertices.orderIsoOfFin rfl y := by
  rw [← Iso.coe_toEquiv, Iso.symm_toEquiv, activeCoreFinIso_toEquiv]; rfl

/-- Active-core family `ℱ°` formed by deleting isolated vertices from every member of `ℱ`. -/
def activeCoreFamily (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    Set (Σ m : ℕ, UniformHypergraph r (Fin m)) :=
  (fun F : Σ m : ℕ, UniformHypergraph r (Fin m) ↦ activeCoreFin F.2) '' ℱ

/-- Definitional unfolding of `activeCoreFamily`. -/
lemma activeCoreFamily_def (r : ℕ) (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    activeCoreFamily r ℱ =
      (fun F : Σ m : ℕ, UniformHypergraph r (Fin m) ↦ activeCoreFin F.2) '' ℱ := by rfl

/-- Membership characterization for `activeCoreFamily`. -/
@[simp, grind =] lemma mem_activeCoreFamily_iff {r : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {G : Σ m : ℕ, UniformHypergraph r (Fin m)} :
    G ∈ activeCoreFamily r ℱ ↔ ∃ F ∈ ℱ, activeCoreFin F.2 = G := Iff.rfl

/-- Predicate stating that `H` is `ℱ`-hom-free: no `F ∈ ℱ` admits a homomorphism into `H`. -/
def IsHomFreeFamily {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : Prop :=
  ∀ F ∈ ℱ, F.2.IsHomFree H

/-- Definitional unfolding of `IsHomFreeFamily`. -/
lemma isHomFreeFamily_def {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    IsHomFreeFamily H ℱ = ∀ F ∈ ℱ, F.2.IsHomFree H := by rfl

/-- Every forbidden class `forbClass r ℱ` is monotone under hypergraph embeddings. -/
theorem isMonotoneClass_forbClass (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    IsMonotoneClass r (forbClass r ℱ) := by
  rw [isMonotoneClass_def]
  intro m₁ m₂ F G hG hFG
  rw [mem_forbClass_iff, isFree_iff] at hG ⊢
  intro K hK hKF
  rcases embeds_iff.mp hKF with ⟨f, hf⟩
  rcases embeds_iff.mp hFG with ⟨g, hg⟩
  exact hG K hK (hg.comp hf).embeds

/-- A finite hypergraph `F` admits a homomorphism to `G` if and only if `F` embeds into some
vertex-weighted blowup `G.partBlowup c`. -/
theorem hom_iff_embeds_partBlowup {r : ℕ} {U V : Type*}
    [Finite U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {G : UniformHypergraph r V} :
    (∃ φ : U → V, F.IsHom G φ) ↔ ∃ c : V → ℕ, F.Embeds (G.partBlowup c) := by
  classical
  have : Fintype U := Fintype.ofFinite U
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun _ ↦ Fintype.card U, ?_⟩
    rcases embeds_iff.mp (embeds_uniformBlowup_of_isHom hφ) with ⟨f, hf⟩
    exact ((G.partBlowupConstIsoUniformBlowup
      (Fintype.card U)).symm.isInducedEmbed.isEmbed.comp hf).embeds
  · rintro ⟨c, hemb⟩
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rw [partBlowup_eq_blowupOfClasses] at hf
    exact ⟨Sigma.fst ∘ f,
      (isHom_fst_blowupOfClasses G (fun v ↦ Fin (c v))).comp (isEmbed_iff.mp hf).2⟩

/-- Homomorphism-freeness pulls back along hypergraph homomorphisms. -/
theorem isHomFreeFamily_of_isHom {r : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    {H₁ : UniformHypergraph r U} {H₂ : UniformHypergraph r V} {φ : U → V}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hφ : H₁.IsHom H₂ φ) (hH₂ : IsHomFreeFamily H₂ ℱ) : IsHomFreeFamily H₁ ℱ := by
  rw [isHomFreeFamily_def] at hH₂ ⊢
  intro F hF
  rw [isHomFree_iff]
  intro ψ hψ
  exact (isHomFree_iff.mp (hH₂ F hF)) (φ ∘ ψ) (hφ.comp hψ)

/-- Homomorphism-freeness is invariant under hypergraph isomorphism. -/
theorem isHomFreeFamily_congr_iso {r : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    {H₁ : UniformHypergraph r U} {H₂ : UniformHypergraph r V}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (hiso : H₁.IsIso H₂) :
    IsHomFreeFamily H₁ ℱ ↔ IsHomFreeFamily H₂ ℱ := by
  rcases isIso_iff.mp hiso with ⟨φ⟩
  exact ⟨fun h₁ ↦ isHomFreeFamily_of_isHom (isEmbed_iff.mp φ.symm.isInducedEmbed.isEmbed).2 h₁,
    fun h₂ ↦ isHomFreeFamily_of_isHom (isEmbed_iff.mp φ.isInducedEmbed.isEmbed).2 h₂⟩

/-- Every general class blowup of an `ℱ`-hom-free hypergraph is `ℱ`-free. -/
theorem blowupOfClasses_isFree_of_homFree {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph r V} {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {W : V → Type*} [∀ v, Fintype (W v)] [∀ v, DecidableEq (W v)]
    (hG : IsHomFreeFamily G ℱ) : (blowupOfClasses G W).IsFree ℱ := by
  rw [isHomFreeFamily_def] at hG
  rw [isFree_iff]
  intro F hF hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  exact (isHomFree_iff.mp (hG F hF)) (Sigma.fst ∘ f)
    ((isHom_fst_blowupOfClasses G W).comp (isEmbed_iff.mp hf).2)

/-- Every vertex-weighted blowup `G.partBlowup c` of an `ℱ`-hom-free hypergraph is `ℱ`-free. -/
theorem partBlowup_isFree_of_homFree {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph r V} {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {c : V → ℕ} (hG : IsHomFreeFamily G ℱ) : (G.partBlowup c).IsFree ℱ := by
  rw [partBlowup_eq_blowupOfClasses]
  exact blowupOfClasses_isFree_of_homFree hG

/-- Every general class blowup of a `(homImagesFamily ℱ)`-free hypergraph remains
`(homImagesFamily ℱ)`-free. -/
theorem blowupOfClasses_isFree_homImagesFamily {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph r V} {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {W : V → Type*} [∀ v, Fintype (W v)] [∀ v, DecidableEq (W v)]
    (hG : G.IsFree (homImagesFamily ℱ)) :
    (blowupOfClasses G W).IsFree (homImagesFamily ℱ) := by
  rw [isFree_homImagesFamily_iff] at hG ⊢
  intro F hF φ hφ
  exact hG F hF (Sigma.fst ∘ φ) ((isHom_fst_blowupOfClasses G W).comp hφ)

/-- Every vertex-weighted blowup `G.partBlowup c` of a `(homImagesFamily ℱ)`-free hypergraph
remains `(homImagesFamily ℱ)`-free. -/
theorem partBlowup_isFree_homImagesFamily {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph r V} {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {c : V → ℕ} (hG : G.IsFree (homImagesFamily ℱ)) :
    (G.partBlowup c).IsFree (homImagesFamily ℱ) := by
  rw [partBlowup_eq_blowupOfClasses]
  exact blowupOfClasses_isFree_homImagesFamily hG

/-- For every family `ℱ`, the forbidden class `forbClass r (homImagesFamily ℱ)` is blowup
closed. -/
theorem isBlowupClosed_forbClass_homImagesFamily (r : ℕ)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    IsBlowupClosed r (forbClass r (homImagesFamily ℱ)) := by
  rw [isBlowupClosed_def]
  intro m G c e hG
  rw [mem_forbClass_iff] at hG ⊢
  have hB : (G.partBlowup c).IsFree (homImagesFamily ℱ) :=
    partBlowup_isFree_homImagesFamily hG
  have hsymm : ((G.partBlowup c).mapEquiv e).IsHom (G.partBlowup c) e.symm :=
    isHom_iff.mpr fun f hf ↦ by
      rw [← Equiv.coe_toEmbedding e.symm, ← Finset.map_eq_image]
      exact mem_mapEquiv_edges_iff.mp hf
  rw [isFree_homImagesFamily_iff] at hB ⊢
  intro F hF φ hφ
  exact hB F hF (e.symm ∘ φ) (hsymm.comp hφ)

end FamiliesAndBlowups

/-! ### 2. Normalized hypergraph and class Lagrangians and pattern densities -/

section Lagrangians

/-- Normalized hypergraph Lagrangian `λ_r(G) = r! * G.lagrangian`. -/
noncomputable def normLagrangian {r : ℕ} {V : Type*} [Fintype V]
    (G : UniformHypergraph r V) : ℝ :=
  (r.factorial : ℝ) * G.lagrangian

/-- Definitional unfolding of `normLagrangian`. -/
lemma normLagrangian_def {r : ℕ} {V : Type*} [Fintype V]
    (G : UniformHypergraph r V) :
    normLagrangian G = (r.factorial : ℝ) * G.lagrangian := by rfl

/-- Nonnegativity of `normLagrangian G`. -/
theorem normLagrangian_nonneg {r : ℕ} {V : Type*} [Fintype V]
    (G : UniformHypergraph r V) : 0 ≤ normLagrangian G := by
  rw [normLagrangian_def]
  exact mul_nonneg (Nat.cast_nonneg _) G.lagrangian_nonneg

/-- For an empty vertex type, `normLagrangian G = 0`. -/
theorem normLagrangian_eq_zero_of_isEmpty {r : ℕ} {V : Type*} [Fintype V] [IsEmpty V]
    (G : UniformHypergraph r V) : normLagrangian G = 0 := by
  rw [normLagrangian_def, G.lagrangian_of_isEmpty, mul_zero]

/-- Normalized hypergraph Lagrangian is always at most `1`. -/
theorem normLagrangian_le_one {r : ℕ} {V : Type*} [Fintype V]
    (G : UniformHypergraph r V) : normLagrangian G ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [normLagrangian_def, Nat.factorial_zero, Nat.cast_one, one_mul]
    by_cases hV : Nonempty V
    · rcases G.exists_isOptimalWeight with ⟨x, hx⟩
      rw [← (isOptimalWeight_iff.mp hx).2, lagrangianPoly_def]
      have hsub : G.edges ⊆ ({∅} : Finset (Finset V)) := fun e he ↦
        Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (G.edge_card e he))
      calc ∑ e ∈ G.edges, ∏ v ∈ e, x v
          ≤ ∑ e ∈ ({∅} : Finset (Finset V)), ∏ v ∈ e, x v :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦
              Finset.prod_nonneg fun v _ ↦ (mem_simplexSet_iff.mp (isOptimalWeight_iff.mp hx).1).1 v
        _ = 1 := by simp
    · have : IsEmpty V := not_nonempty_iff.mp hV
      rw [G.lagrangian_of_isEmpty]; norm_num
  · rw [normLagrangian_def]
    exact G.factorial_mul_lagrangian_le_one hr

private theorem lagrangian_le_one {r : ℕ} {V : Type*} [Fintype V]
    (G : UniformHypergraph r V) : G.lagrangian ≤ 1 := by
  have h1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  calc G.lagrangian = 1 * G.lagrangian := (one_mul _).symm
    _ ≤ (r.factorial : ℝ) * G.lagrangian := mul_le_mul_of_nonneg_right h1 G.lagrangian_nonneg
    _ = normLagrangian G := (normLagrangian_def G).symm
    _ ≤ 1 := normLagrangian_le_one G

/-- Isomorphic hypergraphs have equal normalized Lagrangians. -/
theorem normLagrangian_congr_iso {r : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    {F : UniformHypergraph r U} {G : UniformHypergraph r V} (hiso : F.IsIso G) :
    normLagrangian F = normLagrangian G := by
  rw [normLagrangian_def, normLagrangian_def, hiso.lagrangian_eq]

/-- Unnormalized class Lagrangian `Λ(𝒞) = sup_{G ∈ 𝒞, |V(G)| > 0} λ(G)`. -/
noncomputable def classLagrangian {r : ℕ}
    (𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : ℝ :=
  sSup {x : ℝ | ∃ G ∈ 𝒞, 0 < G.1 ∧ x = G.2.lagrangian}

/-- Definitional unfolding of `classLagrangian`. -/
lemma classLagrangian_def {r : ℕ} (𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    classLagrangian 𝒞 =
      sSup {x : ℝ | ∃ G ∈ 𝒞, 0 < G.1 ∧ x = G.2.lagrangian} := by rfl

/-- Nonnegativity of `classLagrangian 𝒞`. -/
theorem classLagrangian_nonneg {r : ℕ}
    (𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : 0 ≤ classLagrangian 𝒞 := by
  rw [classLagrangian_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨G, _, _, rfl⟩
  exact G.2.lagrangian_nonneg

/-- Any member `G ∈ 𝒞` with `0 < G.1` satisfies `G.2.lagrangian ≤ classLagrangian 𝒞`. -/
theorem le_classLagrangian {r : ℕ} {𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {G : Σ m : ℕ, UniformHypergraph r (Fin m)} (hG : G ∈ 𝒞) (hm : 0 < G.1) :
    G.2.lagrangian ≤ classLagrangian 𝒞 := by
  rw [classLagrangian_def]
  refine le_csSup ⟨(1 : ℝ), ?_⟩ ⟨G, hG, hm, rfl⟩
  rintro _ ⟨H, _, _, rfl⟩
  exact lagrangian_le_one H.2

/-- Normalized class Lagrangian `Λ_r(𝒞) = r! * Λ(𝒞)`. -/
noncomputable def normClassLagrangian {r : ℕ}
    (𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : ℝ :=
  (r.factorial : ℝ) * classLagrangian 𝒞

/-- Definitional unfolding of `normClassLagrangian`. -/
lemma normClassLagrangian_def {r : ℕ} (𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    normClassLagrangian 𝒞 = (r.factorial : ℝ) * classLagrangian 𝒞 := by rfl

/-- Nonnegativity of `normClassLagrangian 𝒞`. -/
theorem normClassLagrangian_nonneg {r : ℕ}
    (𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) : 0 ≤ normClassLagrangian 𝒞 := by
  rw [normClassLagrangian_def]
  exact mul_nonneg (Nat.cast_nonneg _) (classLagrangian_nonneg 𝒞)

/-- Any member `G ∈ 𝒞` with `0 < G.1` satisfies
`normLagrangian G.2 ≤ normClassLagrangian 𝒞`. -/
theorem le_normClassLagrangian {r : ℕ} {𝒞 : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {G : Σ m : ℕ, UniformHypergraph r (Fin m)} (hG : G ∈ 𝒞) (hm : 0 < G.1) :
    normLagrangian G.2 ≤ normClassLagrangian 𝒞 := by
  rw [normLagrangian_def, normClassLagrangian_def]
  exact mul_le_mul_of_nonneg_left (le_classLagrangian hG hm) (Nat.cast_nonneg _)

/-- The `j`-th elementary symmetric polynomial `e_j(x) = ∑_{|A|=j} ∏_{i ∈ A} x_i`. -/
def elemSymm {ι : Type*} [Fintype ι] (x : ι → ℝ) (j : ℕ) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset ι).powersetCard j, ∏ i ∈ A, x i

/-- Definitional unfolding of `elemSymm`. -/
lemma elemSymm_def {ι : Type*} [Fintype ι] (x : ι → ℝ) (j : ℕ) :
    elemSymm x j = ∑ A ∈ (Finset.univ : Finset ι).powersetCard j, ∏ i ∈ A, x i := by rfl

/-- Ordered relation polynomial `λ_rel(ℛ; x) = ∑_{α ∈ A} ∑_{v ∈ R_α} ∏_h x_{v_h}`
with no factorial normalization. -/
def relLagrangianPoly {ℓ : ℕ} {A V : Type*} [Fintype A]
    (R : A → Finset (Fin ℓ → V)) (x : V → ℝ) : ℝ :=
  ∑ α : A, ∑ v ∈ R α, ∏ h : Fin ℓ, x (v h)

/-- Definitional unfolding of `relLagrangianPoly`. -/
lemma relLagrangianPoly_def {ℓ : ℕ} {A V : Type*} [Fintype A]
    (R : A → Finset (Fin ℓ → V)) (x : V → ℝ) :
    relLagrangianPoly R x = ∑ α : A, ∑ v ∈ R α, ∏ h : Fin ℓ, x (v h) := by rfl

/-- Weighted pattern homomorphism density
`t(F, G, x) = ∑_{φ : U → V, F →_φ G} ∏_u x_{φ(u)}`. -/
def weightedPatternHomDensity {r : ℕ} {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V]
    (F : UniformHypergraph r U) (G : UniformHypergraph r V) (x : V → ℝ) : ℝ :=
  ∑ φ : U → V, if F.IsHom G φ then ∏ u : U, x (φ u) else 0

/-- Definitional unfolding of `weightedPatternHomDensity`. -/
lemma weightedPatternHomDensity_def {r : ℕ} {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V]
    (F : UniformHypergraph r U) (G : UniformHypergraph r V) (x : V → ℝ) :
    weightedPatternHomDensity F G x =
      ∑ φ : U → V, if F.IsHom G φ then ∏ u : U, x (φ u) else 0 := by rfl

/-- **Homomorphism monotonicity of hypergraph Lagrangians**: if `F.IsHom G φ`, then
`F.lagrangian ≤ G.lagrangian`. -/
theorem lagrangian_mono_of_isHom {r : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {G : UniformHypergraph r V}
    {φ : U → V} (hφ : F.IsHom G φ) :
    F.lagrangian ≤ G.lagrangian := by
  by_cases hU : Nonempty U
  · exact (lagrangian_mono_of_embeds (embeds_uniformBlowup_of_isHom hφ)).trans_eq
      (G.lagrangian_uniformBlowup Fintype.card_pos)
  · have : IsEmpty U := not_nonempty_iff.mp hU
    rw [F.lagrangian_of_isEmpty]
    exact G.lagrangian_nonneg

/-- Normalized hypergraph Lagrangians are monotone under homomorphisms. -/
theorem normLagrangian_mono_of_isHom {r : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {G : UniformHypergraph r V}
    {φ : U → V} (hφ : F.IsHom G φ) :
    normLagrangian F ≤ normLagrangian G := by
  rw [normLagrangian_def, normLagrangian_def]
  exact mul_le_mul_of_nonneg_left (lagrangian_mono_of_isHom hφ) (Nat.cast_nonneg _)

end Lagrangians

/-! ### 3. Homomorphic closure, active-core reduction, and finite-order approximation -/

section HomClosureApproximation

private lemma finite_sigma_le_order (r m : ℕ) :
    ({G : Σ k : ℕ, UniformHypergraph r (Fin k) | G.1 ≤ m}).Finite := by
  have hsub : {G : Σ k : ℕ, UniformHypergraph r (Fin k) | G.1 ≤ m} ⊆
      ⋃ k ∈ (Finset.range (m + 1) : Set ℕ),
        Set.range (fun H : UniformHypergraph r (Fin k) ↦
          (⟨k, H⟩ : Σ j : ℕ, UniformHypergraph r (Fin j))) := by
    rintro ⟨k, H⟩ hk
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
      ⟨H, rfl⟩
  refine (Set.Finite.biUnion (Finset.finite_toSet _) fun k _ ↦ ?_).subset hsub
  have : Finite (UniformHypergraph r (Fin k)) :=
    Finite.of_injective UniformHypergraph.edges (fun _ _ h ↦ UniformHypergraph.ext h)
  exact Set.finite_range _

/-- **Finite-subfamily approximation**: the Turán density of any family `ℱ` equals the infimum
of the Turán densities of its finite subfamilies. -/
theorem turanDensity_eq_sInf_finite {r : ℕ}
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    turanDensity r ℱ = sInf {x : ℝ | ∃ ℱ' : Set (Σ m : ℕ, UniformHypergraph r (Fin m)),
      ℱ' ⊆ ℱ ∧ ℱ'.Finite ∧ x = turanDensity r ℱ'} := by
  let S : Set ℝ := {x : ℝ | ∃ ℱ' : Set (Σ m : ℕ, UniformHypergraph r (Fin m)),
    ℱ' ⊆ ℱ ∧ ℱ'.Finite ∧ x = turanDensity r ℱ'}
  have hSne : S.Nonempty := ⟨turanDensity r ∅, ∅, Set.empty_subset ℱ, Set.finite_empty, rfl⟩
  have hSbdd : BddBelow S := ⟨0, by rintro _ ⟨ℱ', _, _, rfl⟩; exact turanDensity_nonneg r ℱ'⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hSne ?_
    rintro _ ⟨ℱ', hsub, _, rfl⟩
    exact turanDensity_mono_family hsub
  · rw [← turanDensity_homImagesFamily ℱ, turanDensity_def]
    refine le_csInf ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩ ?_
    rintro _ ⟨m, hrm, rfl⟩
    let Qm : Set (Σ k : ℕ, UniformHypergraph r (Fin k)) :=
      {G | G ∈ homImagesFamily ℱ ∧ G.1 ≤ m}
    have hQm_fin : Qm.Finite := (finite_sigma_le_order r m).subset fun _ hG ↦ hG.2
    have hex_pre : ∀ G : ↥Qm, ∃ F ∈ ℱ,
        ∃ φ : Fin F.1 → Fin G.1.1, F.2.IsHom G.1.2 φ ∧ G.1.1 ≤ F.1 := fun G ↦
      mem_homImagesFamily_iff.mp G.2.1
    let pick : ↥Qm → Σ k : ℕ, UniformHypergraph r (Fin k) := fun G ↦ (hex_pre G).choose
    let ℱ'm : Set (Σ k : ℕ, UniformHypergraph r (Fin k)) := Set.range pick
    have hℱ'm_sub : ℱ'm ⊆ ℱ := by rintro _ ⟨G, rfl⟩; exact (hex_pre G).choose_spec.1
    have hℱ'm_fin : ℱ'm.Finite := by
      have : Finite ↥Qm := hQm_fin.to_subtype
      exact Set.finite_range pick
    have hfree_eq : ∀ H : UniformHypergraph r (Fin m),
        H.IsFree (homImagesFamily ℱ'm) → H.IsFree (homImagesFamily ℱ) := fun H hHfree ↦ by
      rw [isFree_iff]
      intro G hG hGemb
      rcases embeds_iff.mp hGemb with ⟨g, hg⟩
      have hGle : G.1 ≤ m := by
        simpa [Fintype.card_fin] using Fintype.card_le_of_injective g (isEmbed_iff.mp hg).1
      let G' : ↥Qm := ⟨G, hG, hGle⟩
      have hmem : G ∈ homImagesFamily ℱ'm := by
        rw [mem_homImagesFamily_iff]
        rcases (hex_pre G').choose_spec.2 with ⟨φ, hφ, hle⟩
        exact ⟨pick G', ⟨G', rfl⟩, φ, hφ, hle⟩
      exact (isFree_iff.mp hHfree) G hmem hGemb
    have htur_eq :
        turanNumber r (homImagesFamily ℱ'm) m ≤ turanNumber r (homImagesFamily ℱ) m := by
      rw [turanNumber_def, turanNumber_def]
      exact Finset.sup_mono fun H hH ↦ mem_freeHypergraphs_iff.mpr
        (hfree_eq H (mem_freeHypergraphs_iff.mp hH))
    calc sInf S
        ≤ turanDensity r ℱ'm := csInf_le hSbdd ⟨ℱ'm, hℱ'm_sub, hℱ'm_fin, rfl⟩
      _ = turanDensity r (homImagesFamily ℱ'm) := (turanDensity_homImagesFamily ℱ'm).symm
      _ ≤ (turanNumber r (homImagesFamily ℱ'm) m : ℝ) / (m.choose r : ℝ) :=
          turanDensity_le_turanNumber_div_choose (homImagesFamily ℱ'm) hrm
      _ ≤ (turanNumber r (homImagesFamily ℱ) m : ℝ) / (m.choose r : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr htur_eq) (by positivity)

/-- On a nonempty host hypergraph `H`, `activeCoreFamily r ℱ`-hom-freeness coincides with
`ℱ`-hom-freeness. -/
theorem isHomFreeFamily_activeCoreFamily_iff {r : ℕ} {V : Type*}
    [DecidableEq V] [Nonempty V] {H : UniformHypergraph r V}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} :
    IsHomFreeFamily H (activeCoreFamily r ℱ) ↔ IsHomFreeFamily H ℱ := by
  rw [isHomFreeFamily_def, isHomFreeFamily_def]
  constructor
  · intro hact F hF
    rw [isHomFree_iff]
    intro φ hφ
    have hfree := isHomFree_iff.mp (hact (activeCoreFin F.2) (mem_activeCoreFamily_iff.mpr
      ⟨F, hF, rfl⟩))
    let ψ : Fin (activeCoreFin F.2).1 → V := fun i ↦ φ ((activeCoreFinIso F.2).symm i).1
    refine hfree ψ (isHom_iff.mpr fun e he ↦ ?_)
    have heCore := (activeCoreFinIso F.2).symm.map_mem_edges_iff.mpr he
    rw [edges_activeCore] at heCore
    rcases Finset.mem_image.mp heCore with ⟨f, hf, hfe⟩
    have himg : e.image ψ = f.image φ := by
      ext w
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨i, hi, hw⟩
        have hmem : (activeCoreFinIso F.2).symm i ∈
            e.map (activeCoreFinIso F.2).symm.toEquiv.toEmbedding :=
          Finset.mem_map.mpr ⟨i, hi, rfl⟩
        rw [← hfe, Finset.mem_subtype] at hmem
        exact ⟨((activeCoreFinIso F.2).symm i).1, hmem, hw⟩
      · rintro ⟨u, hu, hw⟩
        have huA : u ∈ F.2.activeVertices := mem_activeVertices_iff.mpr ⟨f, hf, hu⟩
        have hmem : (⟨u, huA⟩ : ↥F.2.activeVertices) ∈
            e.map (activeCoreFinIso F.2).symm.toEquiv.toEmbedding := by
          rw [← hfe, Finset.mem_subtype]; exact hu
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Iso.coe_toEquiv] at hmem
        rcases hmem with ⟨i, hi, hiEq⟩
        exact ⟨i, hi, by dsimp only [ψ]; rw [hiEq]; exact hw⟩
    rw [himg]; exact hφ.image_mem hf
  · intro hℱ G hG
    rcases mem_activeCoreFamily_iff.mp hG with ⟨F, hF, rfl⟩
    rw [isHomFree_iff]
    intro ψ hψ
    let v₀ : V := Classical.arbitrary V
    let φ : Fin F.1 → V := fun u ↦
      if hu : u ∈ F.2.activeVertices then ψ (activeCoreFinIso F.2 ⟨u, hu⟩) else v₀
    refine (isHomFree_iff.mp (hℱ F hF)) φ (isHom_iff.mpr fun e he ↦ ?_)
    have he_sub : e ⊆ F.2.activeVertices := fun u hu ↦ mem_activeVertices_iff.mpr ⟨e, he, hu⟩
    have he_core : (e.subtype (· ∈ F.2.activeVertices)).map
        (activeCoreFinIso F.2).toEquiv.toEmbedding ∈ (activeCoreFin F.2).2.edges := by
      rw [(activeCoreFinIso F.2).map_mem_edges_iff, edges_activeCore]
      exact Finset.mem_image_of_mem _ he
    have himg : e.image φ = ((e.subtype (· ∈ F.2.activeVertices)).map
        (activeCoreFinIso F.2).toEquiv.toEmbedding).image ψ := by
      ext w
      simp only [Finset.mem_image, Finset.mem_map, Finset.mem_subtype, Equiv.coe_toEmbedding,
        Iso.coe_toEquiv]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨activeCoreFinIso F.2 ⟨u, he_sub hu⟩, ⟨⟨u, he_sub hu⟩, hu, rfl⟩,
          by dsimp only [φ]; rw [dite_eq_left (he_sub hu)]⟩
      · rintro ⟨j, ⟨⟨u, huS⟩, hu, hj⟩, rfl⟩
        exact ⟨u, hu, by dsimp only [φ]; rw [dite_eq_left huS, hj]⟩
    rw [himg]; exact hψ.image_mem he_core

private lemma activeCoreFin_embeds {r m : ℕ} (F : UniformHypergraph r (Fin m)) :
    (activeCoreFin F).2.Embeds F := by
  classical
  have hiso_emb := (activeCoreFinIso F).symm.isInducedEmbed.isEmbed
  rcases embeds_iff.mp F.activeCore_embeds_self with ⟨g, hg⟩
  exact (hg.comp hiso_emb).embeds

private lemma turanDensity_activeCoreFamily_eq_of_finite {r : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (hℱ : ℱ.Finite) :
    turanDensity r (activeCoreFamily r ℱ) = turanDensity r ℱ := by
  let N₀ : ℕ := max 1 (hℱ.toFinset.sup Sigma.fst)
  have h1 : Tendsto (fun n : ℕ ↦ (turanNumber r ℱ n : ℝ) / (n.choose r : ℝ))
      atTop (nhds (turanDensity r (activeCoreFamily r ℱ))) := by
    refine (tendsto_turanNumber_div_choose_turanDensity r (activeCoreFamily r ℱ)).congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hfree_eq : ∀ H : UniformHypergraph r (Fin n),
        H.IsFree (activeCoreFamily r ℱ) ↔ H.IsFree ℱ := fun H ↦ by
      rw [isFree_iff, isFree_iff]
      constructor
      · intro hact F hF hFemb
        rcases embeds_iff.mp (activeCoreFin_embeds F.2) with ⟨f₁, hf₁⟩
        rcases embeds_iff.mp hFemb with ⟨f₂, hf₂⟩
        exact hact (activeCoreFin F.2) (mem_activeCoreFamily_iff.mpr ⟨F, hF, rfl⟩)
          (hf₂.comp hf₁).embeds
      · intro hfree G hG hGemb
        rcases mem_activeCoreFamily_iff.mp hG with ⟨F, hF, rfl⟩
        have hFle : Fintype.card (Fin F.1) ≤ Fintype.card (Fin n) := by
          rw [Fintype.card_fin, Fintype.card_fin]
          exact le_trans (Finset.le_sup (hℱ.mem_toFinset.mpr hF)) (le_trans (le_max_right _ _) hn)
        have hcore_emb : F.2.activeCore.Embeds H := by
          rcases embeds_iff.mp hGemb with ⟨f₂, hf₂⟩
          exact (hf₂.comp (activeCoreFinIso F.2).isInducedEmbed.isEmbed).embeds
        exact hfree F hF ((embeds_iff_activeCore_embeds_of_card_le hFle).mpr hcore_emb)
    have hnum_eq : turanNumber r (activeCoreFamily r ℱ) n = turanNumber r ℱ n := by
      rw [turanNumber_def, turanNumber_def]
      congr 1; ext H; simp only [mem_freeHypergraphs_iff]; exact hfree_eq H
    rw [hnum_eq]
  exact tendsto_nhds_unique h1 (tendsto_turanNumber_div_choose_turanDensity r ℱ)

/-- Deleting isolated vertices from every member of an arbitrary family `ℱ` preserves its Turán
density. -/
@[simp] theorem turanDensity_activeCoreFamily_eq {r : ℕ}
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    turanDensity r (activeCoreFamily r ℱ) = turanDensity r ℱ := by
  refine le_antisymm ?_ ?_
  · rw [turanDensity_def r ℱ]
    refine le_csInf ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩ ?_
    rintro _ ⟨n, hrn, rfl⟩
    have hnum_le : turanNumber r (activeCoreFamily r ℱ) n ≤ turanNumber r ℱ n := by
      rw [turanNumber_def, turanNumber_def]
      refine Finset.sup_mono fun H hH ↦ mem_freeHypergraphs_iff.mpr ?_
      rw [mem_freeHypergraphs_iff, isFree_iff] at hH
      rw [isFree_iff]
      intro F hF hFemb
      rcases embeds_iff.mp (activeCoreFin_embeds F.2) with ⟨f₁, hf₁⟩
      rcases embeds_iff.mp hFemb with ⟨f₂, hf₂⟩
      exact hH (activeCoreFin F.2) (mem_activeCoreFamily_iff.mpr ⟨F, hF, rfl⟩)
        (hf₂.comp hf₁).embeds
    exact (turanDensity_le_turanNumber_div_choose (activeCoreFamily r ℱ) hrn).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hnum_le) (by positivity))
  · rw [turanDensity_eq_sInf_finite (activeCoreFamily r ℱ)]
    refine le_csInf ⟨turanDensity r ∅, ∅, Set.empty_subset _, Set.finite_empty, rfl⟩ ?_
    rintro _ ⟨𝒢', h𝒢'sub, h𝒢'fin, rfl⟩
    have hex_pre : ∀ G : ↥𝒢', ∃ F ∈ ℱ, activeCoreFin F.2 = G.1 := fun G ↦
      mem_activeCoreFamily_iff.mp (h𝒢'sub G.2)
    let ℱ' : Set (Σ m : ℕ, UniformHypergraph r (Fin m)) :=
      Set.range fun G : ↥𝒢' ↦ (hex_pre G).choose
    have hℱ'sub : ℱ' ⊆ ℱ := by rintro _ ⟨G, rfl⟩; exact (hex_pre G).choose_spec.1
    have hℱ'fin : ℱ'.Finite := by
      have : Finite ↥𝒢' := h𝒢'fin.to_subtype
      exact Set.finite_range _
    have h𝒢'act : 𝒢' ⊆ activeCoreFamily r ℱ' := fun G hG ↦ by
      rw [mem_activeCoreFamily_iff]
      exact ⟨(hex_pre ⟨G, hG⟩).choose, ⟨⟨G, hG⟩, rfl⟩, (hex_pre ⟨G, hG⟩).choose_spec.2⟩
    calc turanDensity r ℱ
        ≤ turanDensity r ℱ' := turanDensity_mono_family hℱ'sub
      _ = turanDensity r (activeCoreFamily r ℱ') :=
          (turanDensity_activeCoreFamily_eq_of_finite hℱ'fin).symm
      _ ≤ turanDensity r 𝒢' := turanDensity_mono_family h𝒢'act

private lemma isFree_empty_turanNumber_eq_zero {r n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (h : ¬ (empty r (Fin n)).IsFree ℱ) : turanNumber r ℱ n = 0 := by
  rw [turanNumber_def]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun G hG ↦
    absurd ((mem_freeHypergraphs_iff.mp hG).mono_edges (by simp)) h)

/-- **Normalized class Lagrangian of the active-core homomorphic closure**:
`normClassLagrangian (forbClass r (homImagesFamily (activeCoreFamily r ℱ))) = turanDensity r ℱ`. -/
theorem normClassLagrangian_forbClass_homImagesFamily_activeCore {r : ℕ}
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    normClassLagrangian (forbClass r (homImagesFamily (activeCoreFamily r ℱ))) =
      turanDensity r ℱ := by
  let ℱ' := homImagesFamily (activeCoreFamily r ℱ)
  let 𝒞 := forbClass r ℱ'
  have hden : turanDensity r ℱ' = turanDensity r ℱ := by simp [ℱ']
  refine le_antisymm ?_ ?_
  · rw [normClassLagrangian_def, classLagrangian_def]
    rw [show turanDensity r ℱ = (r.factorial : ℝ) * (turanDensity r ℱ / (r.factorial : ℝ)) by
      have hf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      field_simp]
    refine mul_le_mul_of_nonneg_left
      (Real.sSup_le ?_ (div_nonneg (turanDensity_nonneg r ℱ) (Nat.cast_nonneg _)))
      (Nat.cast_nonneg _)
    rintro _ ⟨G, hG, hGpos, rfl⟩
    have hfpos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    refine (le_div_iff₀' hfpos).mpr ?_
    have : Nonempty (Fin G.1) := Fin.pos_iff_nonempty.mp hGpos
    have hG_free : G.2.IsFree ℱ' := mem_forbClass_iff.mp hG
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · by_cases hGedges : G.2.edges = ∅
      · rw [show G.2 = empty 0 (Fin G.1) from UniformHypergraph.ext (by simp [hGedges]),
          lagrangian_empty, mul_zero]
        exact turanDensity_nonneg 0 ℱ
      · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hGedges
        have he₀_empty : e₀ = ∅ := Finset.card_eq_zero.mp (G.2.edge_card e₀ he₀)
        subst he₀_empty
        have hcomplete_free : ∀ n : ℕ, 1 ≤ n → (complete 0 (Fin n)).IsFree ℱ' := fun n hn ↦ by
          have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
          rw [isFree_homImagesFamily_iff]
          intro F hF φ hφ
          let ψ : Fin n → Fin G.1 := fun _ ↦ ⟨0, hGpos⟩
          have hψ : (complete 0 (Fin n)).IsHom G.2 ψ := isHom_iff.mpr fun e he ↦ by
            have he_empty : e = ∅ := Finset.card_eq_zero.mp ((complete 0 (Fin n)).edge_card e he)
            simpa [he_empty] using he₀
          exact isFree_homImagesFamily_iff.mp hG_free F hF (ψ ∘ φ) (hψ.comp hφ)
        have hden_one : turanDensity 0 ℱ' = 1 := by
          refine tendsto_nhds_unique (tendsto_turanNumber_div_choose_turanDensity 0 ℱ') ?_
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          have htur : turanNumber 0 ℱ' n = 1 := le_antisymm
            ((turanNumber_le_choose 0 ℱ' n).trans_eq (Nat.choose_zero_right n))
            (by have h := card_edges_le_turanNumber (hcomplete_free n hn)
                rwa [card_edges_complete, Nat.choose_zero_right] at h)
          rw [htur, Nat.choose_zero_right, Nat.cast_one, div_one]
        rw [hden] at hden_one; rw [hden_one]; exact normLagrangian_le_one G.2
    · rcases G.2.exists_isOptimalWeight with ⟨x, hx⟩
      have hx' := mem_simplexSet_iff.mp (isOptimalWeight_iff.mp hx).1
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin G.1, 0 < x v₀ := by
        by_contra hall; push Not at hall
        have h0 : ∑ v : Fin G.1, x v = 0 :=
          Finset.sum_eq_zero fun v _ ↦ le_antisymm (hall v) (hx'.1 v)
        linarith [hx'.2]
      let c : ℕ → Fin G.1 → ℕ := fun n v ↦ ⌊(n : ℝ) * x v⌋₊
      let B (n : ℕ) := G.2.partBlowup (c n)
      let V (n : ℕ) : ℕ := Fintype.card (Σ v : Fin G.1, Fin (c n v))
      have hV_top : Tendsto V atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        obtain ⟨N, hN⟩ := exists_nat_gt ((b + 1 : ℝ) / x v₀)
        refine ⟨N, fun n hn ↦ ?_⟩
        have hlt : (n : ℝ) * x v₀ < (c n v₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hbn : (b : ℝ) + 1 < (n : ℝ) * x v₀ :=
          (div_lt_iff₀ hv₀).mp (lt_of_lt_of_le hN (Nat.cast_le.mpr hn))
        have hnat : c n v₀ ≤ V n := by
          dsimp only [V]
          rw [Fintype.card_sigma]
          simpa only [Fintype.card_fin] using
            Finset.single_le_sum (f := fun v : Fin G.1 ↦ c n v)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v₀)
        have hV_ge : (c n v₀ : ℝ) ≤ (V n : ℝ) := by exact_mod_cast hnat
        exact_mod_cast (by linarith : (b : ℝ) ≤ (V n : ℝ))
      have htur_tend : Tendsto
          (fun n : ℕ ↦ (turanNumber r ℱ' (V n) : ℝ) / ((V n).choose r : ℝ))
          atTop (nhds (turanDensity r ℱ)) := by
        rw [← hden]
        exact (tendsto_turanNumber_div_choose_turanDensity r ℱ').comp hV_top
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rcases G.2.exists_nat_le_edgeDensity_partBlowup_floor hr1 hx hε with ⟨N₀, hN₀⟩
      have hle_ev : ∀ᶠ n : ℕ in atTop,
          (r.factorial : ℝ) * G.2.lagrangian - ε ≤
            (turanNumber r ℱ' (V n) : ℝ) / ((V n).choose r : ℝ) := by
        filter_upwards [eventually_ge_atTop N₀] with n hn
        have hB_le : #(B n).edges ≤ turanNumber r ℱ' (V n) :=
          card_edges_le_turanNumber_of_fintype (partBlowup_isFree_homImagesFamily hG_free)
        have hdens_le : ((B n).edgeDensity : ℝ) ≤
            (turanNumber r ℱ' (V n) : ℝ) / ((V n).choose r : ℝ) := by
          rw [edgeDensity_def]; push_cast
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hB_le) (by positivity)
        exact (hN₀ n hn).trans hdens_le
      linarith [ge_of_tendsto htur_tend hle_ev]
  · by_cases hfree : ∀ n ≥ max r 1, (empty r (Fin n)).IsFree ℱ'
    · have hle : ∀ᶠ n : ℕ in atTop,
          (r.factorial : ℝ) * (turanNumber r ℱ' n : ℝ) / (n : ℝ) ^ r ≤
            normClassLagrangian 𝒞 := by
        filter_upwards [eventually_ge_atTop (max r 1)] with n hn
        have hn0 : 0 < n := le_trans (le_max_right _ _) hn
        have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn0
        rcases exists_isFree_card_edges_eq_turanNumber (hfree n hn) with ⟨Hn, hHn_free, hHn_card⟩
        have hmem : (⟨n, Hn⟩ : Σ m : ℕ, UniformHypergraph r (Fin m)) ∈ 𝒞 :=
          mem_forbClass_iff.mpr hHn_free
        calc (r.factorial : ℝ) * (turanNumber r ℱ' n : ℝ) / (n : ℝ) ^ r
            = (r.factorial : ℝ) * (#Hn.edges : ℝ) / (n : ℝ) ^ r := by rw [hHn_card]
          _ = (r.factorial : ℝ) * ((#Hn.edges : ℝ) / (Fintype.card (Fin n) : ℝ) ^ r) := by
              rw [Fintype.card_fin, mul_div_assoc']
          _ ≤ (r.factorial : ℝ) * Hn.lagrangian :=
              mul_le_mul_of_nonneg_left Hn.card_edges_div_pow_le_lagrangian (Nat.cast_nonneg _)
          _ = normLagrangian Hn := (normLagrangian_def Hn).symm
          _ ≤ normClassLagrangian 𝒞 := le_normClassLagrangian hmem hn0
      have htend : Tendsto
          (fun n : ℕ ↦ (r.factorial : ℝ) * (turanNumber r ℱ' n : ℝ) / (n : ℝ) ^ r)
          atTop (nhds (turanDensity r ℱ)) := by
        rw [← hden]
        exact tendsto_factorial_mul_turanNumber_div_pow_turanDensity r ℱ'
      exact le_of_tendsto htend hle
    · push Not at hfree
      rcases hfree with ⟨n, hn, hnot⟩
      have hzero : turanNumber r ℱ' n = 0 := isFree_empty_turanNumber_eq_zero hnot
      have hden_le : turanDensity r ℱ ≤ 0 := by
        rw [← hden]
        calc turanDensity r ℱ'
            ≤ (turanNumber r ℱ' n : ℝ) / (n.choose r : ℝ) :=
              turanDensity_le_turanNumber_div_choose ℱ' (le_trans (le_max_left _ _) hn)
          _ = 0 := by rw [hzero, Nat.cast_zero, zero_div]
      exact hden_le.trans (normClassLagrangian_nonneg 𝒞)

/-- **Finite-template characterization**: `turanDensity r ℱ` is the supremum of normalized
Lagrangians of finite `ℱ`-hom-free `r`-uniform hypergraphs. -/
theorem turanDensity_eq_sSup_normLagrangian {r : ℕ}
    (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) :
    turanDensity r ℱ = sSup {x : ℝ | ∃ (m : ℕ) (G : UniformHypergraph r (Fin m)),
      IsHomFreeFamily G ℱ ∧ x = normLagrangian G} := by
  let S : Set ℝ := {x : ℝ | ∃ (m : ℕ) (G : UniformHypergraph r (Fin m)),
    IsHomFreeFamily G ℱ ∧ x = normLagrangian G}
  let 𝒞 := forbClass r (homImagesFamily (activeCoreFamily r ℱ))
  rw [← normClassLagrangian_forbClass_homImagesFamily_activeCore ℱ]
  refine le_antisymm ?_ ?_
  · rw [normClassLagrangian_def, classLagrangian_def]
    rw [show sSup S = (r.factorial : ℝ) * (sSup S / (r.factorial : ℝ)) by
      have hf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      field_simp]
    refine mul_le_mul_of_nonneg_left (Real.sSup_le ?_ ?_) (Nat.cast_nonneg _)
    · rintro _ ⟨G, hG, hm, rfl⟩
      have hfpos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
      refine (le_div_iff₀' hfpos).mpr ?_
      have : Nonempty (Fin G.1) := Fin.pos_iff_nonempty.mp hm
      rw [mem_forbClass_iff, isFree_homImagesFamily_iff] at hG
      have hGhom : IsHomFreeFamily G.2 ℱ := by
        rw [← isHomFreeFamily_activeCoreFamily_iff, isHomFreeFamily_def]
        exact fun F hF ↦ isHomFree_iff.mpr fun φ hφ ↦ hG F hF φ hφ
      refine le_csSup ⟨(1 : ℝ), ?_⟩ ⟨G.1, G.2, hGhom, (normLagrangian_def G.2).symm⟩
      rintro _ ⟨m, H, _, rfl⟩
      exact normLagrangian_le_one H
    · refine div_nonneg (Real.sSup_nonneg ?_) (Nat.cast_nonneg _)
      rintro _ ⟨m, H, _, rfl⟩
      exact normLagrangian_nonneg H
  · refine Real.sSup_le ?_ (normClassLagrangian_nonneg 𝒞)
    rintro _ ⟨m, G, hG, rfl⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [normLagrangian_eq_zero_of_isEmpty]; exact normClassLagrangian_nonneg 𝒞
    · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
      have hmem : (⟨m, G⟩ : Σ k : ℕ, UniformHypergraph r (Fin k)) ∈ 𝒞 := by
        rw [mem_forbClass_iff, isFree_homImagesFamily_iff]
        intro F hF φ hφ
        exact isHomFree_iff.mp (isHomFreeFamily_activeCoreFamily_iff.mpr hG F hF) φ hφ
      exact le_normClassLagrangian hmem hm

/-- Assuming every forbidden hypergraph has at least one edge (`FamilyHasNonemptyEdges ℱ`), any
threshold `a < turanDensity r ℱ` is strictly exceeded by `normLagrangian G` for some finite
`ℱ`-hom-free `r`-graph `G`. -/
theorem exists_homFree_normLagrangian_gt {r : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} (hℱ : FamilyHasNonemptyEdges ℱ)
    {a : ℝ} (ha : a < turanDensity r ℱ) :
    ∃ (m : ℕ) (G : UniformHypergraph r (Fin m)),
      IsHomFreeFamily G ℱ ∧ a < normLagrangian G := by
  let S : Set ℝ := {x : ℝ | ∃ (m : ℕ) (G : UniformHypergraph r (Fin m)),
    IsHomFreeFamily G ℱ ∧ x = normLagrangian G}
  have hEmptyFree : IsHomFreeFamily (empty r (Fin 1)) ℱ := by
    rw [isHomFreeFamily_def]
    intro F hF
    rw [isHomFree_iff]
    intro φ hφ
    rw [familyHasNonemptyEdges_def] at hℱ
    rcases hℱ F hF with ⟨e, he⟩
    have himg := hφ.image_mem he
    rw [edges_empty] at himg
    exact Finset.notMem_empty _ himg
  have hSne : S.Nonempty := ⟨normLagrangian (empty r (Fin 1)), 1, empty r (Fin 1), hEmptyFree, rfl⟩
  rw [turanDensity_eq_sSup_normLagrangian] at ha
  rcases exists_lt_of_lt_csSup hSne ha with ⟨_, ⟨m, G, hG, rfl⟩, hgt⟩
  exact ⟨m, G, hG, hgt⟩

/-- Without assuming `FamilyHasNonemptyEdges ℱ`, any nonnegative threshold
`0 ≤ a < turanDensity r ℱ` is strictly exceeded by `normLagrangian G` for some finite
`ℱ`-hom-free `r`-graph `G`. -/
theorem exists_homFree_normLagrangian_gt_of_nonneg {r : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} {a : ℝ} (ha0 : 0 ≤ a)
    (ha : a < turanDensity r ℱ) :
    ∃ (m : ℕ) (G : UniformHypergraph r (Fin m)),
      IsHomFreeFamily G ℱ ∧ a < normLagrangian G := by
  let S : Set ℝ := {x : ℝ | ∃ (m : ℕ) (G : UniformHypergraph r (Fin m)),
    IsHomFreeFamily G ℱ ∧ x = normLagrangian G}
  have hSne : S.Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty] at hEmp
    rw [turanDensity_eq_sSup_normLagrangian] at ha
    change a < sSup S at ha
    rw [hEmp, Real.sSup_empty] at ha
    linarith
  rw [turanDensity_eq_sSup_normLagrangian] at ha
  rcases exists_lt_of_lt_csSup hSne ha with ⟨_, ⟨m, G, hG, rfl⟩, hgt⟩
  exact ⟨m, G, hG, hgt⟩

/-- Homomorphism-closure finite extremal density
`π^{hom}(m, ℱ) = ex(m, homImagesFamily ℱ) / C(m, r)`. -/
noncomputable def piHom (r m : ℕ) (ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))) : ℝ :=
  (turanNumber r (homImagesFamily ℱ) m : ℝ) / (m.choose r : ℝ)

/-- Definitional unfolding of `piHom`. -/
lemma piHom_def (r m : ℕ) (ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))) :
    piHom r m ℱ = (turanNumber r (homImagesFamily ℱ) m : ℝ) / (m.choose r : ℝ) := by rfl

/-- Nonnegativity of `piHom r m ℱ`. -/
theorem piHom_nonneg (r m : ℕ) (ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))) :
    0 ≤ piHom r m ℱ := by
  rw [piHom_def]; positivity

/-- Upper bound `piHom r m ℱ ≤ 1`. -/
theorem piHom_le_one (r m : ℕ) (ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))) :
    piHom r m ℱ ≤ 1 := by
  rw [piHom_def]
  by_cases hch : m.choose r = 0
  · simp [hch]
  · have hpos : (0 : ℝ) < (m.choose r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hch
    rw [div_le_one hpos]
    exact_mod_cast turanNumber_le_choose r (homImagesFamily ℱ) m

/-- Normalization ratio `θ_{r,m} = r! * C(m, r) / m ^ r`. -/
noncomputable def thetaRM (r m : ℕ) : ℝ :=
  (r.factorial : ℝ) * (m.choose r : ℝ) / (m : ℝ) ^ r

/-- Definitional unfolding of `thetaRM`. -/
lemma thetaRM_def (r m : ℕ) :
    thetaRM r m = (r.factorial : ℝ) * (m.choose r : ℝ) / (m : ℝ) ^ r := by rfl

/-- Nonnegativity of `thetaRM r m`. -/
theorem thetaRM_nonneg (r m : ℕ) : 0 ≤ thetaRM r m := by
  rw [thetaRM_def]; positivity

/-- Upper bound `thetaRM r m ≤ 1`. -/
theorem thetaRM_le_one (r m : ℕ) : thetaRM r m ≤ 1 := by
  rw [thetaRM_def]
  by_cases hm0 : (m : ℝ) ^ r = 0
  · simp [hm0]
  · have hmpos : (0 : ℝ) < (m : ℝ) ^ r := lt_of_le_of_ne (by positivity) (Ne.symm hm0)
    rw [div_le_one hmpos]
    have hnat : r.factorial * m.choose r ≤ m ^ r := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m r
    exact_mod_cast hnat

private lemma cast_descFactorial_eq_prod_sub (m r : ℕ) (hrm : r ≤ m) :
    (m.descFactorial r : ℝ) = ∏ i ∈ Finset.range r, ((m : ℝ) - (i : ℝ)) := by
  induction r with
  | zero => simp
  | succ k ih =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega),
        Nat.cast_sub (by omega), mul_comm]

/-- Product identity for `thetaRM r m` when `r ≤ m` and `0 < m`. -/
theorem thetaRM_eq_prod {r m : ℕ} (hrm : r ≤ m) (hm : 0 < m) :
    thetaRM r m = ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (m : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [thetaRM_def]
  calc (r.factorial : ℝ) * (m.choose r : ℝ) / (m : ℝ) ^ r
      = ((r.factorial * m.choose r : ℕ) : ℝ) / (m : ℝ) ^ r := by push_cast; rfl
    _ = (m.descFactorial r : ℝ) / (m : ℝ) ^ r := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ = (∏ i ∈ Finset.range r, ((m : ℝ) - (i : ℝ))) / (∏ _i ∈ Finset.range r, (m : ℝ)) := by
        rw [cast_descFactorial_eq_prod_sub m r hrm, Finset.prod_const, Finset.card_range]
    _ = ∏ i ∈ Finset.range r, (((m : ℝ) - (i : ℝ)) / (m : ℝ)) :=
        (Finset.prod_div_distrib _ _).symm
    _ = ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (m : ℝ)) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [sub_div, div_self hm0]

/-- **Explicit finite-order approximation bounds**:
`thetaRM r m * piHom r m ℱ ≤ turanDensity r ℱ ≤ piHom r m ℱ` for `r ≤ m` and `0 < m`. -/
theorem finite_approximation_bounds {r m : ℕ} (hrm : r ≤ m) (hm : 0 < m)
    (ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))) :
    thetaRM r m * piHom r m ℱ ≤ turanDensity r ℱ ∧ turanDensity r ℱ ≤ piHom r m ℱ := by
  have hup : turanDensity r ℱ ≤ piHom r m ℱ := by
    calc turanDensity r ℱ
        = turanDensity r (homImagesFamily ℱ) := (turanDensity_homImagesFamily ℱ).symm
      _ ≤ (turanNumber r (homImagesFamily ℱ) m : ℝ) / (m.choose r : ℝ) :=
          turanDensity_le_turanNumber_div_choose (homImagesFamily ℱ) hrm
      _ = piHom r m ℱ := (piHom_def r m ℱ).symm
  refine ⟨?_, hup⟩
  by_cases hempty : (empty r (Fin m)).IsFree (homImagesFamily ℱ)
  · rcases exists_isFree_card_edges_eq_turanNumber hempty with ⟨G, hGfree, hGcard⟩
    have hGhom : IsHomFreeFamily G ℱ := by
      rw [isHomFreeFamily_def]
      exact fun F hF ↦ isHomFree_iff.mpr fun φ hφ ↦
        isFree_homImagesFamily_iff.mp hGfree F hF φ hφ
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hch0 : (m.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hrm).ne'
    have hconst : thetaRM r m * piHom r m ℱ =
        (r.factorial : ℝ) * (#G.edges : ℝ) / (m : ℝ) ^ r := by
      rw [thetaRM_def, piHom_def, hGcard]; field_simp [hm0.ne', hch0]
    have hmul_top : Tendsto (fun t : ℕ ↦ m * t) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      exact fun b ↦ ⟨b, fun t ht ↦ le_trans (by simpa using ht) (Nat.mul_le_mul_right t hm)⟩
    have htend : Tendsto
        (fun t : ℕ ↦ (r.factorial : ℝ) * (turanNumber r (homImagesFamily ℱ) (m * t) : ℝ) /
          ((m * t : ℕ) : ℝ) ^ r)
        atTop (nhds (turanDensity r ℱ)) := by
      rw [← turanDensity_homImagesFamily ℱ]
      exact (tendsto_factorial_mul_turanNumber_div_pow_turanDensity r (homImagesFamily ℱ)).comp
        hmul_top
    have hle : ∀ᶠ t : ℕ in atTop,
        thetaRM r m * piHom r m ℱ ≤
          (r.factorial : ℝ) * (turanNumber r (homImagesFamily ℱ) (m * t) : ℝ) /
            ((m * t : ℕ) : ℝ) ^ r := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
      have hBfree : (G.uniformBlowup t).IsFree (homImagesFamily ℱ) := by
        rw [isFree_homImagesFamily_iff]
        intro F hF φ hφ
        exact isHomFree_iff.mp
          (isHomFreeFamily_of_isHom (G.isHom_fst_uniformBlowup t) hGhom F hF) φ hφ
      have hB_le :
          #(G.uniformBlowup t).edges ≤ turanNumber r (homImagesFamily ℱ) (m * t) := by
        simpa [Fintype.card_prod, Fintype.card_fin] using
          card_edges_le_turanNumber_of_fintype hBfree
      rw [G.card_edges_uniformBlowup t] at hB_le
      have hcast : (#G.edges : ℝ) * (t : ℝ) ^ r ≤
          (turanNumber r (homImagesFamily ℱ) (m * t) : ℝ) := by exact_mod_cast hB_le
      calc thetaRM r m * piHom r m ℱ
          = (r.factorial : ℝ) * (#G.edges : ℝ) / (m : ℝ) ^ r := hconst
        _ = (r.factorial : ℝ) * ((#G.edges : ℝ) * (t : ℝ) ^ r) / ((m * t : ℕ) : ℝ) ^ r := by
            push_cast; rw [mul_pow]; field_simp [hm0.ne', ht0]
        _ ≤ (r.factorial : ℝ) * (turanNumber r (homImagesFamily ℱ) (m * t) : ℝ) /
              ((m * t : ℕ) : ℝ) ^ r :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg _)) (by positivity)
    exact ge_of_tendsto htend hle
  · have hzero : turanNumber r (homImagesFamily ℱ) m = 0 :=
      isFree_empty_turanNumber_eq_zero hempty
    have hpi0 : piHom r m ℱ = 0 := by rw [piHom_def, hzero, Nat.cast_zero, zero_div]
    rw [hpi0, mul_zero]
    exact turanDensity_nonneg r ℱ

private lemma one_sub_prod_one_sub_le_sum (n : ℕ) (a : ℕ → ℝ)
    (ha0 : ∀ i < n, 0 ≤ a i) (ha1 : ∀ i < n, a i ≤ 1) :
    1 - ∏ i ∈ Finset.range n, (1 - a i) ≤ ∑ i ∈ Finset.range n, a i := by
  induction n with
  | zero => simp
  | succ k ih =>
      have hk0 : ∀ i < k, 0 ≤ a i := fun i hi ↦ ha0 i (Nat.lt_succ_of_lt hi)
      have hk1 : ∀ i < k, a i ≤ 1 := fun i hi ↦ ha1 i (Nat.lt_succ_of_lt hi)
      have hP0 : 0 ≤ ∏ i ∈ Finset.range k, (1 - a i) :=
        Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hk1 i (Finset.mem_range.mp hi))
      have hP1 : ∏ i ∈ Finset.range k, (1 - a i) ≤ 1 :=
        Finset.prod_le_one₀ (fun i hi ↦ sub_nonneg.mpr (hk1 i (Finset.mem_range.mp hi)))
          (fun i hi ↦ sub_le_self 1 (hk0 i (Finset.mem_range.mp hi)))
      have hak0 : 0 ≤ a k := ha0 k (Nat.lt_succ_self k)
      have ihk := ih hk0 hk1
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      nlinarith

/-- **Explicit finite-order error estimate**:
`0 ≤ piHom r m ℱ - turanDensity r ℱ ≤ 1 - thetaRM r m ≤ (r : ℝ) * ((r : ℝ) - 1) / (2 * m)`. -/
theorem piHom_sub_turanDensity_le {r m : ℕ} (hrm : r ≤ m) (hm : 0 < m)
    (ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))) :
    0 ≤ piHom r m ℱ - turanDensity r ℱ ∧
      piHom r m ℱ - turanDensity r ℱ ≤ 1 - thetaRM r m ∧
      1 - thetaRM r m ≤ (r : ℝ) * ((r : ℝ) - 1) / (2 * (m : ℝ)) := by
  have hbounds := finite_approximation_bounds hrm hm ℱ
  refine ⟨sub_nonneg.mpr hbounds.2, ?_, ?_⟩
  · have h1 : 0 ≤ 1 - thetaRM r m := sub_nonneg.mpr (thetaRM_le_one r m)
    calc piHom r m ℱ - turanDensity r ℱ
        ≤ piHom r m ℱ - thetaRM r m * piHom r m ℱ := sub_le_sub_left hbounds.1 _
      _ = (1 - thetaRM r m) * piHom r m ℱ := by ring
      _ ≤ (1 - thetaRM r m) * 1 := mul_le_mul_of_nonneg_left (piHom_le_one r m ℱ) h1
      _ = 1 - thetaRM r m := mul_one _
  · have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [thetaRM_eq_prod hrm hm]
    have hprod : 1 - ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (m : ℝ)) ≤
        ∑ i ∈ Finset.range r, (i : ℝ) / (m : ℝ) :=
      one_sub_prod_one_sub_le_sum r (fun i ↦ (i : ℝ) / (m : ℝ))
        (fun i _ ↦ by positivity)
        (fun i hi ↦ (div_le_one hmpos).mpr (by exact_mod_cast (hi.trans_le hrm).le))
    refine hprod.trans_eq ?_
    rw [show (∑ i ∈ Finset.range r, (i : ℝ) / (m : ℝ)) =
        (∑ i ∈ Finset.range r, (i : ℝ)) / (m : ℝ) by simp [div_eq_mul_inv, Finset.sum_mul]]
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · simp
    · have hid := Finset.sum_range_id_mul_two r
      have hidR : (∑ i ∈ Finset.range r, (i : ℝ)) * 2 = ((r * (r - 1) : ℕ) : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hid
      have hcast : ((r * (r - 1) : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one]
      rw [hcast] at hidR
      have hsum : ∑ i ∈ Finset.range r, (i : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by linarith
      rw [hsum]; ring

end HomClosureApproximation

/-! ### 4. Bitset coding and canonical finite hypergraph enumeration -/

section BitsetEnumeration

/-- Binary bitset code `∑ i ∈ s, 2 ^ i.1` of a `Finset (Fin k)`. -/
def finsetBitCode {k : ℕ} (s : Finset (Fin k)) : ℕ :=
  ∑ i ∈ s, 2 ^ i.1

/-- Definitional unfolding of `finsetBitCode`. -/
lemma finsetBitCode_def {k : ℕ} (s : Finset (Fin k)) :
    finsetBitCode s = ∑ i ∈ s, 2 ^ i.1 := by rfl

/-- Bit extraction identity for `finsetBitCode`. -/
theorem testBit_finsetBitCode {k : ℕ} (s : Finset (Fin k)) (i : Fin k) :
    (finsetBitCode s).testBit i.1 = decide (i ∈ s) := by
  rw [show finsetBitCode s = ∑ j ∈ s.map Fin.valEmbedding, 2 ^ j from by
      rw [finsetBitCode_def, Finset.sum_map]; rfl,
    Nat.testBit_sum_two_pow]
  simp [Finset.mem_map, Fin.val_inj]

/-- Injectivity of `finsetBitCode` on `Finset (Fin k)`. -/
theorem finsetBitCode_injective {k : ℕ} : Function.Injective (finsetBitCode (k := k)) :=
  fun _ _ h ↦ Finset.ext fun i ↦ by simpa [testBit_finsetBitCode] using congrArg (·.testBit i.1) h

/-- Canonical natural-number key `∑ e ∈ Q.edges, 2 ^ finsetBitCode e` of a finite `r`-uniform
hypergraph on `Fin k`. -/
def hypergraphBitCode {r k : ℕ} (Q : UniformHypergraph r (Fin k)) : ℕ :=
  ∑ e ∈ Q.edges, 2 ^ finsetBitCode e

/-- Definitional unfolding of `hypergraphBitCode`. -/
lemma hypergraphBitCode_def {r k : ℕ} (Q : UniformHypergraph r (Fin k)) :
    hypergraphBitCode Q = ∑ e ∈ Q.edges, 2 ^ finsetBitCode e := by rfl

/-- Image-sum formula for `hypergraphBitCode`. -/
theorem hypergraphBitCode_eq_sum_image {r k : ℕ} (Q : UniformHypergraph r (Fin k)) :
    hypergraphBitCode Q = ∑ x ∈ Q.edges.image finsetBitCode, 2 ^ x := by
  rw [hypergraphBitCode_def, Finset.sum_image]
  exact fun _ _ _ _ h ↦ finsetBitCode_injective h

/-- Bit extraction identity for `hypergraphBitCode`. -/
theorem testBit_hypergraphBitCode {r k : ℕ} (Q : UniformHypergraph r (Fin k))
    (e : Finset (Fin k)) :
    (hypergraphBitCode Q).testBit (finsetBitCode e) = decide (e ∈ Q.edges) := by
  rw [hypergraphBitCode_eq_sum_image, Nat.testBit_sum_two_pow]
  simp [finsetBitCode_injective.eq_iff]

private lemma sum_range_two_pow_add_one (n : ℕ) :
    ∑ j ∈ Finset.range n, 2 ^ j + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- Strict upper bound `hypergraphBitCode Q < 2 ^ (2 ^ k)`. -/
theorem hypergraphBitCode_lt {r k : ℕ} (Q : UniformHypergraph r (Fin k)) :
    hypergraphBitCode Q < 2 ^ (2 ^ k) := by
  have h1 : ∀ s : Finset (Fin k), finsetBitCode s < 2 ^ k := fun s ↦ by
    have := sum_range_two_pow_add_one k
    have hle : finsetBitCode s ≤ ∑ j ∈ Finset.range k, 2 ^ j := by
      rw [finsetBitCode_def, ← Fin.sum_univ_eq_sum_range (2 ^ ·) k]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    omega
  have := sum_range_two_pow_add_one (2 ^ k)
  have hle : hypergraphBitCode Q ≤ ∑ j ∈ Finset.range (2 ^ k), 2 ^ j :=
    (hypergraphBitCode_eq_sum_image Q).symm ▸ Finset.sum_le_sum_of_subset fun x hx ↦
      let ⟨e, _, he⟩ := Finset.mem_image.mp hx
      he ▸ Finset.mem_range.mpr (h1 e)
  omega

/-- Canonical isomorphism representative predicate: `Q` minimizes `hypergraphBitCode` over all
vertex permutations `Equiv.Perm (Fin k)`. -/
def IsCanonIsoRep {r k : ℕ} (Q : UniformHypergraph r (Fin k)) : Prop :=
  ∀ σ : Equiv.Perm (Fin k), hypergraphBitCode Q ≤ hypergraphBitCode (Q.mapEquiv σ)

/-- Definitional unfolding of `IsCanonIsoRep`. -/
lemma isCanonIsoRep_def {r k : ℕ} (Q : UniformHypergraph r (Fin k)) :
    IsCanonIsoRep Q =
      ∀ σ : Equiv.Perm (Fin k), hypergraphBitCode Q ≤ hypergraphBitCode (Q.mapEquiv σ) := by rfl

/-- Finite enumeration of all `r`-uniform hypergraphs on `Fin m`. -/
def allHypergraphsFinset (r m : ℕ) : Finset (UniformHypergraph r (Fin m)) :=
  let E : Finset (Finset (Fin m)) := (univ : Finset (Fin m)).powersetCard r
  (E.powerset.attach).map
    ⟨fun s ↦ ⟨s.1, fun _ he ↦ (mem_powersetCard.mp (mem_powerset.mp s.2 he)).2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg UniformHypergraph.edges h)⟩

/-- Definitional unfolding of `allHypergraphsFinset`. -/
lemma allHypergraphsFinset_def (r m : ℕ) :
    allHypergraphsFinset r m =
      (((univ : Finset (Fin m)).powersetCard r).powerset.attach).map
        ⟨fun s ↦ ⟨s.1, fun _ he ↦ (mem_powersetCard.mp (mem_powerset.mp s.2 he)).2⟩,
          fun _ _ h ↦ Subtype.ext (congrArg UniformHypergraph.edges h)⟩ := by rfl

/-- Every `r`-uniform hypergraph on `Fin m` belongs to `allHypergraphsFinset r m`. -/
@[simp] theorem mem_allHypergraphsFinset {r m : ℕ} (G : UniformHypergraph r (Fin m)) :
    G ∈ allHypergraphsFinset r m := by
  rw [allHypergraphsFinset_def, Finset.mem_map]
  exact ⟨⟨G.edges, mem_powerset.mpr G.edges_subset_powersetCard⟩, mem_attach _ _,
    UniformHypergraph.ext rfl⟩

/-- Finite enumeration of all `r`-uniform hypergraphs on `Fin m` with `m ≤ B`. -/
def allHypergraphsUpTo (r B : ℕ) : Finset (Σ m : ℕ, UniformHypergraph r (Fin m)) :=
  (range (B + 1)).sigma (allHypergraphsFinset r)

/-- Definitional unfolding of `allHypergraphsUpTo`. -/
lemma allHypergraphsUpTo_def (r B : ℕ) :
    allHypergraphsUpTo r B = (range (B + 1)).sigma (allHypergraphsFinset r) := by rfl

/-- Membership characterization for `allHypergraphsUpTo`. -/
@[simp, grind =] theorem mem_allHypergraphsUpTo_iff {r B : ℕ}
    {Q : Σ m : ℕ, UniformHypergraph r (Fin m)} :
    Q ∈ allHypergraphsUpTo r B ↔ Q.1 ≤ B := by
  rw [allHypergraphsUpTo_def, mem_sigma, mem_range, Nat.lt_succ_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_allHypergraphsFinset Q.2⟩⟩

/-- Every finite `r`-uniform hypergraph on `Fin m` is isomorphic to a canonical isomorphism
representative via some permutation `σ : Equiv.Perm (Fin m)`. -/
theorem exists_canonIsoRep {r m : ℕ} (G : UniformHypergraph r (Fin m)) :
    ∃ σ : Equiv.Perm (Fin m), IsCanonIsoRep (G.mapEquiv σ) := by
  obtain ⟨σ₀, -, hmin⟩ := Finset.exists_min_image (univ : Finset (Equiv.Perm (Fin m)))
    (fun σ ↦ hypergraphBitCode (G.mapEquiv σ)) ⟨Equiv.refl _, mem_univ _⟩
  refine ⟨σ₀, (isCanonIsoRep_def _).mpr fun τ ↦ ?_⟩
  rw [mapEquiv_trans]
  exact hmin (σ₀.trans τ) (mem_univ _)

end BitsetEnumeration

/-! ### 5. Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive witness: `K_2 = complete 2 (Fin 2)` is `{K_3}`-hom-free and has normalized
Lagrangian `1 / 2`. -/
theorem isHomFreeFamily_complete_two_fin2_witness :
    IsHomFreeFamily (complete 2 (Fin 2)) {⟨3, complete 2 (Fin 3)⟩} ∧
      normLagrangian (complete 2 (Fin 2)) = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [isHomFreeFamily_def]
    rintro F hF
    rw [Set.mem_singleton_iff.mp hF, isHomFree_iff]
    intro φ hφ
    obtain ⟨a, b, hab, hφeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by decide :
      Fintype.card (Fin 2) < Fintype.card (Fin 3))
    have hed : ({a, b} : Finset (Fin 3)) ∈ (complete 2 (Fin 3)).edges := by
      rw [mem_edges_complete, Finset.card_pair hab]
    exact hab (hφ.injOn hed (Finset.mem_insert_self a {b})
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hφeq)
  · rw [normLagrangian_def, lagrangian_complete (by omega) le_rfl]; norm_num

/-- Separation witness for blowup-closure: `forbClass 2 (homImagesFamily {K_3})` and
`forbClass 2 {K_2}` are blowup closed, whereas the singleton class `{K_2}` is not blowup
closed. -/
theorem isBlowupClosed_forbClass_witness :
    IsBlowupClosed 2 (forbClass 2 (homImagesFamily {⟨3, complete 2 (Fin 3)⟩})) ∧
      IsBlowupClosed 2 (forbClass 2 {⟨2, complete 2 (Fin 2)⟩}) ∧
      ¬ IsBlowupClosed 2 {⟨2, complete 2 (Fin 2)⟩} := by
  refine ⟨isBlowupClosed_forbClass_homImagesFamily 2 _, ?_, ?_⟩
  · rw [isBlowupClosed_def]
    intro m G c e hG
    rw [mem_forbClass_iff, isFree_iff] at hG ⊢
    intro F hF hemb
    rw [Set.mem_singleton_iff.mp hF] at hemb
    have hG_edges : G.edges = ∅ := by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨ed, hed⟩
      rcases Finset.card_eq_two.mp (G.edge_card ed hed) with ⟨u, v, huv, rfl⟩
      let f : Fin 2 → Fin m := fun i ↦ if i = 0 then u else v
      have hfinj : Function.Injective f := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [f]
      refine hG ⟨2, complete 2 (Fin 2)⟩ rfl (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, ?_⟩⟩)
      refine isHom_iff.mpr fun e' he' ↦ ?_
      have he'u : e' = {0, 1} := (Finset.eq_univ_of_card e' (by
        simpa using mem_edges_complete.mp he')).trans (by decide)
      subst he'u; simpa [f, Finset.image_insert, Finset.image_singleton] using hed
    rcases embeds_iff.mp hemb with ⟨g, hg⟩
    have himg := (isEmbed_iff.mp hg).2.image_mem (mem_edges_complete.mpr (by decide :
      #({0, 1} : Finset (Fin 2)) = 2))
    rw [edges_mapEquiv, Finset.mem_map] at himg
    rcases himg with ⟨e', he', _⟩
    rw [mem_edges_partBlowup_iff, hG_edges] at he'
    exact Finset.notMem_empty _ he'.2.2
  · intro hclosed
    rw [isBlowupClosed_def] at hclosed
    let c : Fin 2 → ℕ := fun _ ↦ 2
    have hmem := hclosed (complete 2 (Fin 2)) c (Fintype.equivFin (Σ u : Fin 2, Fin (c u))) rfl
    have h1 := congrArg Sigma.fst (Set.mem_singleton_iff.mp hmem)
    have hcard : Fintype.card (Σ u : Fin 2, Fin (c u)) = 4 := by decide
    dsimp only at h1; omega

/-- Separation witness for `FamilyHasNonemptyEdges`: `{K_3}` has nonempty edges whereas
`{empty 2 (Fin 1)}` does not. -/
theorem familyHasNonemptyEdges_witness :
    FamilyHasNonemptyEdges {⟨3, complete 2 (Fin 3)⟩} ∧
      ¬ FamilyHasNonemptyEdges {⟨1, empty 2 (Fin 1)⟩} := by
  refine ⟨?_, ?_⟩
  · rw [familyHasNonemptyEdges_def]
    intro F hF; rw [Set.mem_singleton_iff.mp hF]
    exact ⟨{0, 1}, by rw [mem_edges_complete]; decide⟩
  · rw [familyHasNonemptyEdges_def]
    intro hne
    rcases hne ⟨1, empty 2 (Fin 1)⟩ rfl with ⟨e, he⟩
    rw [edges_empty] at he; exact Finset.notMem_empty _ he

end Witnesses

end Hypergraph
