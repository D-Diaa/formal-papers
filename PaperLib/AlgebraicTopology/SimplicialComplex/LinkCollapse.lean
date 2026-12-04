module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.Wedge
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisCollapse
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension

import PaperLib.Topology.BorsukUlam.InvarianceDomain
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map

/-!
# Welker Link Collapses, Simple Homotopy Equivalence, Poset Collapses, and Dimension Invariance

Develops open stars, face-deletion commutativity, the maximal-face cone criterion, simple homotopy
equivalence and active-vertex simplicial isomorphism of simplicial precomplexes, Welker's
link-collapse lemma, face-count parity invariance, realization homotopy equivalence, flagness of
order complexes, ordinal-sum join decompositions, poset collapses at strict upper-set minima (with
sharpness against mere minimality), and topological dimension invariance of finite simplicial
realizations.

## Main declarations

- `PreAbstractSimplicialComplex.openStar`, `faces_deletion_eq_sdiff_openStar`, `deletion_comm`,
  `isCone_iff_forall_maximal_mem`: open stars, deletion complement/commutativity, cone criterion.
- `PreAbstractSimplicialComplex.SimpleHomotopyEquiv`, `AreSimpliciallyIso`,
  `SimpleHomotopyEquivIso`, `AbstractSimplicialComplex.SimpleHomotopyEquiv`,
  `areSimpliciallyIso_iff_nonempty_simplicialEquiv`: simple homotopy equivalence and active-vertex
  simplicial isomorphism across vertex types.
- `PreAbstractSimplicialComplex.CollapsesTo.deletion_of_link_collapsesTo_point`,
  `IsCone.collapsesTo_deletion_of_link`, `CollapsesTo.ncard_faces_mod_two_eq`,
  `SimpleHomotopyEquiv.ncard_faces_mod_two_eq`, `SimpleHomotopyEquivIso.ncard_faces_mod_two_eq`,
  `SimplicialEquiv.realizationHomeomorph`, `AreSimpliciallyIso.nonempty_realizationHomeomorph`,
  `SimpleHomotopyEquiv.nonempty_realizationHomotopyEquiv`,
  `SimpleHomotopyEquivIso.nonempty_realizationHomotopyEquiv`: Welker link collapse, parity
  invariance, and geometric realization homotopy equivalence.
- `PreAbstractSimplicialComplex.orderPrecomplex_univ`, `isFlag_orderPrecomplex`,
  `orderPrecomplexLexSumEquiv`, `isCone_link_orderPrecomplex_of_isLeast`,
  `collapsesTo_orderPrecomplex_sdiff_singleton_of_isLeast`,
  `AbstractSimplicialComplex.isFlag_orderComplex`, `orderComplexDualEquiv`,
  `orderComplexLexSumEquiv`, `PosetCollapseCounterexample`,
  `not_collapsesTo_orderComplex_posetCollapseCounterexample`: order-precomplex API, flagness,
  ordinal-sum joins, poset collapses, and sharpness witness.
- `PreAbstractSimplicialComplex.isEmpty_realization_homeomorph_of_dimension_ne`,
  `AbstractSimplicialComplex.isEmpty_realization_homeomorph_of_dimension_ne`: topological dimension
  invariance of finite simplicial realizations.
-/

@[expose] public section

open Set Topology TauCeti.SetLike
open scoped BigOperators

/-! ### 1. Open Stars, Deletion Commutativity, and Maximal-Face Cone Criterion -/

namespace PreAbstractSimplicialComplex
section OpenStarAndDeletion
variable {ι : Type*}

/-- The **open star** of `σ` in `K`: the set of faces `ρ ∈ K` containing `σ` as a subset. -/
def openStar (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) : Set (Finset ι) :=
  {ρ ∈ K | σ ⊆ ρ}
lemma openStar_def (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    K.openStar σ = {ρ ∈ K | σ ⊆ ρ} := rfl
@[simp, grind =] lemma mem_openStar_iff {K : PreAbstractSimplicialComplex ι} {σ ρ : Finset ι} :
    ρ ∈ K.openStar σ ↔ ρ ∈ K ∧ σ ⊆ ρ := Iff.rfl

/-- The face set of `K.deletion σ` equals `K.faces \ K.openStar σ`. -/
theorem faces_deletion_eq_sdiff_openStar (K : PreAbstractSimplicialComplex ι) (σ : Finset ι) :
    (K.deletion σ).faces = K.faces \ K.openStar σ := by
  ext ρ; change ρ ∈ K.deletion σ ↔ ρ ∈ K ∧ ρ ∉ K.openStar σ
  simp only [mem_deletion, mem_openStar_iff, not_and]
  exact ⟨fun ⟨hK, hσ⟩ ↦ ⟨hK, fun _ ↦ hσ⟩, fun ⟨hK, h⟩ ↦ ⟨hK, h hK⟩⟩

/-- Deleting two finite vertex sets from a simplicial precomplex commutes. -/
theorem deletion_comm (K : PreAbstractSimplicialComplex ι) (σ τ : Finset ι) :
    (K.deletion σ).deletion τ = (K.deletion τ).deletion σ :=
  SetLike.ext fun _ ↦ by
    simp only [mem_deletion]
    exact ⟨fun ⟨⟨hK, hσ⟩, hτ⟩ ↦ ⟨⟨hK, hτ⟩, hσ⟩, fun ⟨⟨hK, hτ⟩, hσ⟩ ↦ ⟨⟨hK, hσ⟩, hτ⟩⟩

/-- A finite nonvoid simplicial precomplex `K` is a cone with apex `v` iff `v` belongs to every
inclusion-maximal face of `K`. -/
theorem isCone_iff_forall_maximal_mem [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {v : ι}
    (hfin : K.faces.Finite) (hne : K ≠ ⊥) :
    IsCone K v ↔ ∀ ⦃τ : Finset ι⦄, Maximal (· ∈ K) τ → v ∈ τ := by
  refine ⟨fun hc τ hτ ↦ hτ.eq_of_ge (hc.insert_mem hτ.prop) (Finset.subset_insert v τ) ▸
    Finset.mem_insert_self v τ, fun hall ↦ ?_⟩
  obtain ⟨σ₀, hσ₀, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hne)
  obtain ⟨τ₀, -, hτ₀⟩ := hfin.exists_le_maximal hσ₀
  refine ⟨singleton_mem_of_mem hτ₀.prop (hall hτ₀), fun σ hσ ↦ ?_⟩
  obtain ⟨τ, hστ, hτ⟩ := hfin.exists_le_maximal hσ
  exact (K.isRelLowerSet_faces hτ.prop).2
    (Finset.insert_subset_iff.mpr ⟨hall hτ, hστ⟩) (Finset.insert_nonempty v σ)

end OpenStarAndDeletion

/-! ### 2. Simple Homotopy Equivalence and Active-Vertex Simplicial Isomorphism -/

section SimpleHomotopyAndIso
variable {ι α β γ : Type*}

/-- Two simplicial precomplexes `K` and `L` on `ι` are **simple homotopy equivalent** if they lie
in the equivalence relation generated by `ElementaryCollapsesTo`. -/
def SimpleHomotopyEquiv (K L : PreAbstractSimplicialComplex ι) : Prop :=
  Relation.EqvGen ElementaryCollapsesTo K L
lemma simpleHomotopyEquiv_def (K L : PreAbstractSimplicialComplex ι) :
    K.SimpleHomotopyEquiv L = Relation.EqvGen ElementaryCollapsesTo K L := rfl
@[grind =] lemma simpleHomotopyEquiv_iff {K L : PreAbstractSimplicialComplex ι} :
    K.SimpleHomotopyEquiv L ↔ Relation.EqvGen ElementaryCollapsesTo K L := Iff.rfl

namespace SimpleHomotopyEquiv
variable {K L M : PreAbstractSimplicialComplex ι}

/-- Simple homotopy equivalence is reflexive. -/
@[refl, simp] theorem refl (K : PreAbstractSimplicialComplex ι) : K.SimpleHomotopyEquiv K :=
  Relation.EqvGen.refl K
/-- Simple homotopy equivalence is symmetric. -/
@[symm] theorem symm (h : K.SimpleHomotopyEquiv L) : L.SimpleHomotopyEquiv K :=
  Relation.EqvGen.symm K L h
/-- Simple homotopy equivalence is transitive. -/
@[trans] theorem trans (hKL : K.SimpleHomotopyEquiv L) (hLM : L.SimpleHomotopyEquiv M) :
    K.SimpleHomotopyEquiv M := Relation.EqvGen.trans K L M hKL hLM
/-- An elementary simplicial collapse induces a simple homotopy equivalence. -/
theorem of_elementaryCollapsesTo (h : ElementaryCollapsesTo K L) : K.SimpleHomotopyEquiv L :=
  Relation.EqvGen.rel K L h
/-- A finite sequence of elementary collapses induces a simple homotopy equivalence. -/
theorem of_collapsesTo (h : CollapsesTo K L) : K.SimpleHomotopyEquiv L :=
  h.trans_induction_on SimpleHomotopyEquiv.refl
    (fun hstep ↦ .of_elementaryCollapsesTo hstep) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

end SimpleHomotopyEquiv

section SimplicialEquivHelpers
variable {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}

/-- A simplicial equivalence preserves combinatorial dimension. -/
theorem SimplicialEquiv.dimension_eq (e : SimplicialEquiv K L) : K.dimension = L.dimension := by
  classical rw [← e.map_eq, dimension_map_of_injective e (EquivLike.injective e)]

/-- Restrict a `SimplicialEquiv K L` to the active-vertex complexes. -/
private def restrictVertexComplex [DecidableEq α] [DecidableEq β] (e : SimplicialEquiv K L) :
    SimplicialEquiv K.vertexComplex.toPreAbstractSimplicialComplex
      L.vertexComplex.toPreAbstractSimplicialComplex :=
  let eqv : K.vertices ≃ L.vertices :=
    { toFun := fun v ↦ ⟨e v.1, mem_vertices.mpr (by simpa using (e.map_mem_iff {v.1}).mpr v.2)⟩
      invFun := fun w ↦
        ⟨e.symm w.1, mem_vertices.mpr (by simpa using (e.symm.map_mem_iff {w.1}).mpr w.2)⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }
  { toEquiv := eqv
    map_mem_iff' := fun σ ↦ by
      rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
        mem_vertexComplex, mem_vertexComplex, ← e.image_mem_iff]
      have himg : (σ.map eqv.toEmbedding).image Subtype.val = (σ.image Subtype.val).image e := by
        ext y; simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨by rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v.1, ⟨v, hv, rfl⟩, rfl⟩,
          by rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨eqv v, ⟨v, hv, rfl⟩, rfl⟩⟩
      rw [himg] }

end SimplicialEquivHelpers

private lemma map_comap_subtype [DecidableEq α] {P : PreAbstractSimplicialComplex α} {U : Set α}
    (hPU : P.vertices ⊆ U) : (P.comap (Subtype.val : ↥U → α)).map Subtype.val = P := by
  classical
  refine SetLike.ext fun τ ↦ ?_; rw [mem_map_iff]
  refine ⟨fun ⟨σ, hσ, h⟩ ↦ h ▸ mem_comap.mp hσ, fun hτ ↦ ?_⟩
  have himg : (τ.subtype (· ∈ U)).image Subtype.val = τ := by
    simpa only [Finset.map_eq_image, Function.Embedding.coe_subtype] using
      Finset.subtype_map_of_mem fun _ hv ↦ hPU (mem_vertices_of_mem hτ hv)
  exact ⟨τ.subtype (· ∈ U), mem_comap.mpr (himg.symm ▸ hτ), himg⟩

/-- Pushing `K.vertexComplex` forward along `Subtype.val` recovers `K`. -/
@[simp] theorem map_subtype_val_vertexComplex [DecidableEq α]
    (K : PreAbstractSimplicialComplex α) :
    K.vertexComplex.toPreAbstractSimplicialComplex.map Subtype.val = K := by
  convert map_comap_subtype (P := K) Set.Subset.rfl; ext
  exact mem_vertexComplex.trans mem_comap.symm

/-- The active-vertex complex `K.vertexComplex` has the same dimension as `K`. -/
@[simp] theorem dimension_vertexComplex [DecidableEq α] (K : PreAbstractSimplicialComplex α) :
    K.vertexComplex.dimension = K.dimension := by
  rw [← AbstractSimplicialComplex.dimension_toPreAbstractSimplicialComplex,
    ← dimension_map_of_injective Subtype.val Subtype.val_injective, map_subtype_val_vertexComplex]

/-- Two simplicial precomplexes `K` and `L` are **simplicially isomorphic** if their active-vertex
complexes `K.vertexComplex` and `L.vertexComplex` admit a `SimplicialEquiv`. -/
def AreSimpliciallyIso (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) : Prop :=
  let _ := Classical.decEq α; let _ := Classical.decEq β
  Nonempty (SimplicialEquiv K.vertexComplex.toPreAbstractSimplicialComplex
    L.vertexComplex.toPreAbstractSimplicialComplex)
lemma areSimpliciallyIso_def (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) : K.AreSimpliciallyIso L = Nonempty (SimplicialEquiv
      (@vertexComplex α (Classical.decEq α) K).toPreAbstractSimplicialComplex
      (@vertexComplex β (Classical.decEq β) L).toPreAbstractSimplicialComplex) := rfl
@[grind =] theorem areSimpliciallyIso_iff [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} :
    K.AreSimpliciallyIso L ↔ Nonempty (SimplicialEquiv
      K.vertexComplex.toPreAbstractSimplicialComplex
      L.vertexComplex.toPreAbstractSimplicialComplex) := by
  let iα : DecidableEq α := inferInstance; let iβ : DecidableEq β := inferInstance
  change Nonempty _ ↔ Nonempty (SimplicialEquiv
    (@vertexComplex α iα K).toPreAbstractSimplicialComplex
    (@vertexComplex β iβ L).toPreAbstractSimplicialComplex)
  rw [Subsingleton.elim iα (Classical.decEq α), Subsingleton.elim iβ (Classical.decEq β)]

namespace AreSimpliciallyIso
variable {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
  {M : PreAbstractSimplicialComplex γ}

/-- Active-vertex simplicial isomorphism is reflexive. -/
@[refl, simp] theorem refl (K : PreAbstractSimplicialComplex α) : K.AreSimpliciallyIso K := by
  classical exact areSimpliciallyIso_iff.mpr ⟨SimplicialEquiv.refl _⟩
/-- Active-vertex simplicial isomorphism is symmetric. -/
@[symm] theorem symm (h : K.AreSimpliciallyIso L) : L.AreSimpliciallyIso K := by
  classical obtain ⟨e⟩ := areSimpliciallyIso_iff.mp h; exact areSimpliciallyIso_iff.mpr ⟨e.symm⟩
/-- Active-vertex simplicial isomorphism is transitive. -/
@[trans] theorem trans (hKL : K.AreSimpliciallyIso L) (hLM : L.AreSimpliciallyIso M) :
    K.AreSimpliciallyIso M := by
  classical
  obtain ⟨e₁⟩ := areSimpliciallyIso_iff.mp hKL; obtain ⟨e₂⟩ := areSimpliciallyIso_iff.mp hLM
  exact areSimpliciallyIso_iff.mpr ⟨e₁.trans e₂⟩
/-- Every ambient-vertex `SimplicialEquiv K L` induces `K.AreSimpliciallyIso L`. -/
theorem of_simplicialEquiv (e : SimplicialEquiv K L) : K.AreSimpliciallyIso L := by
  classical exact areSimpliciallyIso_iff.mpr ⟨restrictVertexComplex e⟩
/-- Simplicially isomorphic precomplexes have bijective active-vertex sets. -/
theorem nonempty_equiv_vertices (h : K.AreSimpliciallyIso L) :
    Nonempty (K.vertices ≃ L.vertices) := by
  classical obtain ⟨e⟩ := areSimpliciallyIso_iff.mp h; exact ⟨e.toEquiv⟩
/-- Simplicially isomorphic precomplexes have the same combinatorial dimension. -/
theorem dimension_eq (h : K.AreSimpliciallyIso L) : K.dimension = L.dimension := by
  classical
  obtain ⟨e⟩ := areSimpliciallyIso_iff.mp h; have hdim := SimplicialEquiv.dimension_eq e
  rwa [AbstractSimplicialComplex.dimension_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.dimension_toPreAbstractSimplicialComplex,
    dimension_vertexComplex, dimension_vertexComplex] at hdim
/-- Simplicially isomorphic precomplexes have equal active-vertex `Set.encard`. -/
theorem encard_vertices_eq (h : K.AreSimpliciallyIso L) :
    K.vertices.encard = L.vertices.encard := by
  obtain ⟨e⟩ := h.nonempty_equiv_vertices
  rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]; exact ENat.card_congr e
/-- Simplicially isomorphic precomplexes have equal `Nat.card` on active vertices. -/
theorem natCard_vertices_eq (h : K.AreSimpliciallyIso L) :
    Nat.card K.vertices = Nat.card L.vertices :=
  let ⟨e⟩ := h.nonempty_equiv_vertices; Nat.card_congr e
/-- Simplicially isomorphic precomplexes have equal active-vertex `Set.ncard`. -/
theorem ncard_vertices_eq (h : K.AreSimpliciallyIso L) :
    K.vertices.ncard = L.vertices.ncard := by rw [Set.ncard, Set.ncard, h.encard_vertices_eq]

end AreSimpliciallyIso

private lemma vertices_map {Ω₁ Ω₂ : Type*} [DecidableEq Ω₂]
    (K : PreAbstractSimplicialComplex Ω₁) (f : Ω₁ → Ω₂) :
    (K.map f).vertices = f '' K.vertices := by
  ext y; simp only [mem_vertices, mem_map_iff, Set.mem_image]
  refine ⟨fun ⟨σ, hσ, himg⟩ ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ ⟨{x}, hx, by simp [hxy]⟩⟩
  obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hσ).1
  exact ⟨x, mem_vertices_of_mem hσ hx,
    Finset.mem_singleton.mp (himg ▸ Finset.mem_image_of_mem f hx)⟩
private lemma areSimpliciallyIso_map_of_injOn {Ω₁ Ω₂ : Type*} [DecidableEq Ω₂]
    {K : PreAbstractSimplicialComplex Ω₁} {f : Ω₁ → Ω₂} (hf : Set.InjOn f K.vertices) :
    K.AreSimpliciallyIso (K.map f) := by
  classical
  let g : K.vertices → (K.map f).vertices :=
    fun v ↦ ⟨f v.1, (vertices_map K f).symm.le ⟨v.1, v.2, rfl⟩⟩
  have hg : Function.Bijective g :=
    ⟨fun u v h ↦ Subtype.ext (hf u.2 v.2 (congrArg Subtype.val h)), fun w ↦ by
      obtain ⟨x, hx, hfx⟩ := (vertices_map K f).le w.2; exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩⟩
  let eqv : K.vertices ≃ (K.map f).vertices := Equiv.ofBijective g hg
  refine areSimpliciallyIso_iff.mpr ⟨{ toEquiv := eqv, map_mem_iff' := fun σ ↦ ?_ }⟩
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_vertexComplex]
  have himg : (σ.map eqv.toEmbedding).image Subtype.val = σ.image (f ∘ Subtype.val) := by
    ext y; simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding, Function.comp_apply]
    exact ⟨by rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩,
      by rintro ⟨v, hv, rfl⟩; exact ⟨eqv v, ⟨v, hv, rfl⟩, rfl⟩⟩
  have hKmap : K.map f = K.vertexComplex.toPreAbstractSimplicialComplex.map (f ∘ Subtype.val) := by
    rw [← map_map, map_subtype_val_vertexComplex]
  rw [himg, hKmap, mem_map_iff]
  exact ⟨fun ⟨ρ, hρ, hEq⟩ ↦ Finset.image_injective hf.injective hEq ▸ hρ, fun hσ ↦ ⟨σ, hσ, rfl⟩⟩
private lemma elementaryCollapsesTo_vertices_and_map {Ω₁ : Type*}
    {A B : PreAbstractSimplicialComplex Ω₁} (h : ElementaryCollapsesTo A B) :
    ∃ τ : Finset Ω₁, A.vertices ∪ (τ : Set Ω₁) = B.vertices ∪ (τ : Set Ω₁) ∧
      ∀ {Ω₂ : Type*} [DecidableEq Ω₂] {f : Ω₁ → Ω₂} {U : Set Ω₁},
        Set.InjOn f U → A.vertices ⊆ U → ElementaryCollapsesTo (A.map f) (B.map f) := by
  classical
  obtain ⟨σ, τ, hfree, -, hB⟩ := h.exists_pair
  refine ⟨τ, Set.Subset.antisymm (fun x hx ↦ hx.elim (fun hxA ↦ by
      by_cases hxτ : x ∈ τ; · exact Or.inr hxτ
      exact Or.inl ((hB {x}).mpr ⟨hxA, fun hEq ↦ hxτ
        (hfree.lower_ssubset_upper.subset (hEq ▸ Finset.mem_singleton_self x)),
        fun hEq ↦ hxτ (hEq ▸ Finset.mem_singleton_self x)⟩)) Or.inr)
    (Set.union_subset_union_left _ (vertices_mono h.le)), fun {Ω₂} _ {f U} hf hAU ↦ ?_⟩
  have hBU : B.vertices ⊆ U := (vertices_mono h.le).trans hAU
  have hU : ElementaryCollapsesTo (A.comap (Subtype.val : ↥U → Ω₁))
      (B.comap (Subtype.val : ↥U → Ω₁)) :=
    (ElementaryCollapsesTo.map_iff_of_injective Subtype.val Subtype.val_injective).mp
      (by rwa [map_comap_subtype hAU, map_comap_subtype hBU])
  have hmap := hU.map (f ∘ Subtype.val) hf.injective
  rwa [← map_map, ← map_map, map_comap_subtype hAU, map_comap_subtype hBU] at hmap
private lemma exists_finset_of_simpleHomotopyEquiv {Ω₁ : Type*}
    {A B : PreAbstractSimplicialComplex Ω₁} (h : A.SimpleHomotopyEquiv B) :
    ∃ S : Finset Ω₁, A.vertices ∪ (S : Set Ω₁) = B.vertices ∪ (S : Set Ω₁) ∧
      ∀ {Ω₂ : Type*} [DecidableEq Ω₂] {f : Ω₁ → Ω₂},
        Set.InjOn f (A.vertices ∪ (S : Set Ω₁)) → (A.map f).SimpleHomotopyEquiv (B.map f) := by
  classical
  rw [simpleHomotopyEquiv_iff] at h; induction h with
  | rel _ _ hXY =>
    obtain ⟨τ, hv, hm⟩ := elementaryCollapsesTo_vertices_and_map hXY
    exact ⟨τ, hv, fun hf ↦ .of_elementaryCollapsesTo (hm hf Set.subset_union_left)⟩
  | refl _ => exact ⟨∅, rfl, fun _ ↦ .refl _⟩
  | symm _ _ _ ih =>
    obtain ⟨S, hv, hm⟩ := ih; exact ⟨S, hv.symm, fun hf ↦ (hm (hv.symm ▸ hf)).symm⟩
  | trans X Y Z _ _ ih₁ ih₂ =>
    obtain ⟨S₁, hv₁, hm₁⟩ := ih₁; obtain ⟨S₂, hv₂, hm₂⟩ := ih₂
    have hv : X.vertices ∪ ↑(S₁ ∪ S₂) = Z.vertices ∪ ↑(S₁ ∪ S₂) := by
      simp only [Finset.coe_union]
      calc X.vertices ∪ (↑S₁ ∪ ↑S₂) = (X.vertices ∪ ↑S₁) ∪ ↑S₂ := (Set.union_assoc _ _ _).symm
        _ = (Y.vertices ∪ ↑S₂) ∪ ↑S₁ := by rw [hv₁, Set.union_right_comm]
        _ = Z.vertices ∪ (↑S₁ ∪ ↑S₂) := by rw [hv₂, Set.union_right_comm, Set.union_assoc]
    refine ⟨S₁ ∪ S₂, hv, fun hf ↦ (hm₁ (hf.mono ?_)).trans (hm₂ (hf.mono ?_))⟩
    · simp only [Finset.coe_union, ← Set.union_assoc]; exact Set.subset_union_left
    · rw [Finset.coe_union, ← Set.union_assoc, hv₁]
      exact Set.union_subset_union_left _ Set.subset_union_left
private lemma transport_simpleHomotopyEquiv {Ω₁ Ω₂ : Type*}
    {A₁ B₁ : PreAbstractSimplicialComplex Ω₁} (h : A₁.SimpleHomotopyEquiv B₁)
    {A₂ : PreAbstractSimplicialComplex Ω₂} (hiso : A₁.AreSimpliciallyIso A₂)
    {fresh : ℕ → Ω₂} (hfresh_inj : Function.Injective fresh)
    (hfresh_disj : ∀ n, fresh n ∉ A₂.vertices) :
    ∃ (B₂ : PreAbstractSimplicialComplex Ω₂) (n : ℕ),
      A₂.SimpleHomotopyEquiv B₂ ∧ B₁.AreSimpliciallyIso B₂ ∧
        B₂.vertices ⊆ A₂.vertices ∪ fresh '' (Finset.range n : Set ℕ) := by
  classical
  obtain ⟨S, hvert, hmap⟩ := exists_finset_of_simpleHomotopyEquiv h
  obtain ⟨eSimp⟩ := areSimpliciallyIso_iff.mp hiso
  let T : Finset Ω₁ := S.filter (· ∉ A₁.vertices); let eFin : T ≃ Fin T.card := T.equivFin
  let f : Ω₁ → Ω₂ := fun x ↦
    if hx : x ∈ A₁.vertices then (eSimp ⟨x, hx⟩).1
    else if hxT : x ∈ T then fresh (eFin ⟨x, hxT⟩).1 else fresh 0
  have hT : ∀ {x : Ω₁}, x ∈ A₁.vertices ∪ (S : Set Ω₁) → x ∉ A₁.vertices → x ∈ T :=
    fun hx hnA ↦ Finset.mem_filter.mpr ⟨hx.resolve_left hnA, hnA⟩
  have hinj : Set.InjOn f (A₁.vertices ∪ (S : Set Ω₁)) := fun x hx y hy hxy ↦ by
    by_cases hxA : x ∈ A₁.vertices <;> by_cases hyA : y ∈ A₁.vertices
    · simp only [f, hxA, hyA, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (EquivLike.injective eSimp (Subtype.ext hxy))
    · simp only [f, hxA, hyA, hT hy hyA, ↓reduceDIte] at hxy
      exact (hfresh_disj _ (hxy ▸ (eSimp ⟨x, hxA⟩).2)).elim
    · simp only [f, hxA, hT hx hxA, hyA, ↓reduceDIte] at hxy
      exact (hfresh_disj _ (hxy.symm ▸ (eSimp ⟨y, hyA⟩).2)).elim
    · simp only [f, hxA, hT hx hxA, hyA, hT hy hyA, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (eFin.injective (Fin.ext (hfresh_inj hxy)))
  have hA_map : A₁.map f = A₂ := by
    calc A₁.map f
        = (A₁.vertexComplex.toPreAbstractSimplicialComplex.map Subtype.val).map f := by
            rw [map_subtype_val_vertexComplex]
      _ = A₁.vertexComplex.toPreAbstractSimplicialComplex.map (Subtype.val ∘ eSimp) := by
            rw [map_map]; congr 1; ext v; simp only [Function.comp_apply, f, v.2, ↓reduceDIte]
      _ = A₂ := by rw [← map_map, eSimp.map_eq, map_subtype_val_vertexComplex]
  refine ⟨B₁.map f, T.card, hA_map ▸ hmap hinj,
    areSimpliciallyIso_map_of_injOn (hinj.mono (hvert ▸ Set.subset_union_left)), ?_⟩
  rw [vertices_map]; rintro _ ⟨x, hxB, rfl⟩
  by_cases hxA : x ∈ A₁.vertices
  · simp only [f, hxA, ↓reduceDIte]; exact Or.inl (eSimp ⟨x, hxA⟩).2
  · simp only [f, hxA, hT (hvert.symm ▸ Or.inl hxB) hxA, ↓reduceDIte]
    exact Or.inr ⟨_, Finset.mem_coe.mpr (Finset.mem_range.mpr (eFin _).2), rfl⟩

/-- Simplicial precomplexes `K` on `α` and `L` on `β` are **simple homotopy equivalent up to
simplicial isomorphism** if `K` and `L` are simplicially isomorphic on active vertices to complexes
`K', L'` on `α ⊕ ℕ` that are simple homotopy equivalent on `α ⊕ ℕ`. -/
def SimpleHomotopyEquivIso (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) : Prop :=
  ∃ K' L' : PreAbstractSimplicialComplex (α ⊕ ℕ),
    K.AreSimpliciallyIso K' ∧ K'.SimpleHomotopyEquiv L' ∧ L'.AreSimpliciallyIso L
lemma simpleHomotopyEquivIso_def (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) :
    K.SimpleHomotopyEquivIso L =
      (∃ K' L' : PreAbstractSimplicialComplex (α ⊕ ℕ),
        K.AreSimpliciallyIso K' ∧ K'.SimpleHomotopyEquiv L' ∧ L'.AreSimpliciallyIso L) := rfl
@[grind =] lemma simpleHomotopyEquivIso_iff
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} :
    K.SimpleHomotopyEquivIso L ↔
      ∃ K' L' : PreAbstractSimplicialComplex (α ⊕ ℕ),
        K.AreSimpliciallyIso K' ∧ K'.SimpleHomotopyEquiv L' ∧ L'.AreSimpliciallyIso L := Iff.rfl

namespace SimpleHomotopyEquivIso
variable {K K' : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
  {M : PreAbstractSimplicialComplex γ}

/-- Simple homotopy equivalence up to simplicial isomorphism is reflexive. -/
@[refl, simp] theorem refl (K : PreAbstractSimplicialComplex α) : K.SimpleHomotopyEquivIso K := by
  classical
  have hinl : K.AreSimpliciallyIso (K.map (Sum.inl : α → α ⊕ ℕ)) :=
    areSimpliciallyIso_map_of_injOn Sum.inl_injective.injOn
  exact ⟨K.map Sum.inl, K.map Sum.inl, hinl, .refl _, hinl.symm⟩
/-- Simple homotopy equivalence on a common vertex type implies `SimpleHomotopyEquivIso`. -/
theorem of_simpleHomotopyEquiv (h : K.SimpleHomotopyEquiv K') : K.SimpleHomotopyEquivIso K' := by
  classical
  obtain ⟨_, _, hmap⟩ := exists_finset_of_simpleHomotopyEquiv h
  exact ⟨K.map Sum.inl, K'.map Sum.inl, areSimpliciallyIso_map_of_injOn Sum.inl_injective.injOn,
    hmap Sum.inl_injective.injOn, (areSimpliciallyIso_map_of_injOn Sum.inl_injective.injOn).symm⟩
/-- Post-composing `SimpleHomotopyEquivIso` with an active-vertex simplicial isomorphism. -/
theorem trans_areSimpliciallyIso (h₁ : K.SimpleHomotopyEquivIso L) (h₂ : L.AreSimpliciallyIso M) :
    K.SimpleHomotopyEquivIso M :=
  let ⟨K₁, L₁, hKK₁, hK₁L₁, hL₁L⟩ := h₁; ⟨K₁, L₁, hKK₁, hK₁L₁, hL₁L.trans h₂⟩
/-- Active-vertex simplicial isomorphism implies `SimpleHomotopyEquivIso`. -/
theorem of_areSimpliciallyIso (h : K.AreSimpliciallyIso L) : K.SimpleHomotopyEquivIso L :=
  (refl K).trans_areSimpliciallyIso h
/-- A collapse `CollapsesTo K K'` followed by `K'.AreSimpliciallyIso L` gives
`K.SimpleHomotopyEquivIso L`. -/
theorem of_collapsesTo_and_areSimpliciallyIso (hc : CollapsesTo K K')
    (hi : K'.AreSimpliciallyIso L) : K.SimpleHomotopyEquivIso L :=
  (of_simpleHomotopyEquiv (.of_collapsesTo hc)).trans_areSimpliciallyIso hi
/-- Simple homotopy equivalence up to simplicial isomorphism is symmetric. -/
@[symm] theorem symm (h : K.SimpleHomotopyEquivIso L) : L.SimpleHomotopyEquivIso K := by
  classical
  obtain ⟨K', L', hKK', hK'L', hL'L⟩ := h
  let L₀ : PreAbstractSimplicialComplex (β ⊕ ℕ) := L.map Sum.inl
  have hLL₀ : L.AreSimpliciallyIso L₀ := areSimpliciallyIso_map_of_injOn Sum.inl_injective.injOn
  obtain ⟨K₀, -, hL₀K₀, hK'K₀, -⟩ := transport_simpleHomotopyEquiv hK'L'.symm (hL'L.trans hLL₀)
    Sum.inr_injective (fun n hn ↦ by rw [vertices_map] at hn; rcases hn with ⟨_, _, ⟨⟩⟩)
  exact ⟨L₀, K₀, hLL₀, hL₀K₀, hK'K₀.symm.trans hKK'.symm⟩
/-- Simple homotopy equivalence up to simplicial isomorphism is transitive. -/
@[trans] theorem trans (h₁ : K.SimpleHomotopyEquivIso L) (h₂ : L.SimpleHomotopyEquivIso M) :
    K.SimpleHomotopyEquivIso M := by
  classical
  obtain ⟨K₁, L₁, hKK₁, hK₁L₁, hL₁L⟩ := h₁; obtain ⟨L₂, M₂, hLL₂, hL₂M₂, hM₂M⟩ := h₂
  let K₀ : PreAbstractSimplicialComplex (α ⊕ ℕ) := K.map Sum.inl
  have hKK₀ : K.AreSimpliciallyIso K₀ := areSimpliciallyIso_map_of_injOn Sum.inl_injective.injOn
  obtain ⟨L₀, n, hK₀L₀, hL₁L₀, hL₀v⟩ := transport_simpleHomotopyEquiv hK₁L₁ (hKK₁.symm.trans hKK₀)
    Sum.inr_injective (fun k hk ↦ by rw [vertices_map] at hk; rcases hk with ⟨_, _, ⟨⟩⟩)
  obtain ⟨M₀, -, hL₀M₀, hM₂M₀, -⟩ := transport_simpleHomotopyEquiv hL₂M₂
    (hLL₂.symm.trans (hL₁L.symm.trans hL₁L₀))
    (fresh := fun k ↦ Sum.inr (n + k)) (fun _ _ h ↦ Nat.add_left_cancel (Sum.inr.inj h))
    (fun k hk ↦ (hL₀v hk).elim (fun h ↦ by rw [vertices_map] at h; rcases h with ⟨_, _, ⟨⟩⟩)
      fun ⟨m, hm, hEq⟩ ↦ by
        have := Finset.mem_range.mp (Finset.mem_coe.mp hm); have := Sum.inr.inj hEq; omega)
  exact ⟨K₀, M₀, hKK₀, hK₀L₀.trans hL₀M₀, hM₂M₀.symm.trans hM₂M⟩

end SimpleHomotopyEquivIso
end SimpleHomotopyAndIso
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex
section SimpleHomotopyAndIso
open PreAbstractSimplicialComplex
variable {ι α β : Type*}

/-- Two abstract simplicial complexes `K` and `L` on `ι` are **simple homotopy equivalent** if
their underlying simplicial precomplexes are simple homotopy equivalent on `ι`. -/
def SimpleHomotopyEquiv (K L : AbstractSimplicialComplex ι) : Prop :=
  K.toPreAbstractSimplicialComplex.SimpleHomotopyEquiv L.toPreAbstractSimplicialComplex
lemma simpleHomotopyEquiv_def (K L : AbstractSimplicialComplex ι) :
    K.SimpleHomotopyEquiv L =
      K.toPreAbstractSimplicialComplex.SimpleHomotopyEquiv L.toPreAbstractSimplicialComplex := rfl
@[simp, grind =] theorem toPreAbstractSimplicialComplex_simpleHomotopyEquiv_iff
    {K L : AbstractSimplicialComplex ι} :
    K.toPreAbstractSimplicialComplex.SimpleHomotopyEquiv L.toPreAbstractSimplicialComplex ↔
      K.SimpleHomotopyEquiv L := Iff.rfl

namespace SimpleHomotopyEquiv
variable {K L M : AbstractSimplicialComplex ι}

/-- Simple homotopy equivalence of abstract simplicial complexes is reflexive. -/
@[refl, simp] theorem refl (K : AbstractSimplicialComplex ι) : K.SimpleHomotopyEquiv K :=
  PreAbstractSimplicialComplex.SimpleHomotopyEquiv.refl K.toPreAbstractSimplicialComplex
/-- Simple homotopy equivalence of abstract simplicial complexes is symmetric. -/
@[symm] theorem symm (h : K.SimpleHomotopyEquiv L) : L.SimpleHomotopyEquiv K :=
  PreAbstractSimplicialComplex.SimpleHomotopyEquiv.symm h
/-- Simple homotopy equivalence of abstract simplicial complexes is transitive. -/
@[trans] theorem trans (hKL : K.SimpleHomotopyEquiv L) (hLM : L.SimpleHomotopyEquiv M) :
    K.SimpleHomotopyEquiv M := PreAbstractSimplicialComplex.SimpleHomotopyEquiv.trans hKL hLM

end SimpleHomotopyEquiv

/-- Canonical `SimplicialEquiv` between `K` and `K.toPreAbstractSimplicialComplex.vertexComplex`. -/
def vertexComplexSimplicialEquiv [DecidableEq α] (K : AbstractSimplicialComplex α) :
    SimplicialEquiv K.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex.vertexComplex.toPreAbstractSimplicialComplex :=
  let eqv : α ≃ K.toPreAbstractSimplicialComplex.vertices :=
    { toFun := fun v ↦ ⟨v, mem_vertices.mpr (K.singleton_mem v)⟩
      invFun := Subtype.val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  { toEquiv := eqv
    map_mem_iff' := fun σ ↦ by
      rw [mem_toPreAbstractSimplicialComplex, mem_vertexComplex]
      have himg : (σ.map eqv.toEmbedding).image Subtype.val = σ := Finset.ext fun v ↦
        ⟨fun hv ↦ let ⟨_, hw, h⟩ := Finset.mem_image.mp hv
          let ⟨_, ha, h'⟩ := Finset.mem_map.mp hw; h ▸ h' ▸ ha,
          fun hv ↦ Finset.mem_image.mpr ⟨eqv v, Finset.mem_map_of_mem _ hv, rfl⟩⟩
      rw [himg] }
/-- For abstract simplicial complexes, active-vertex simplicial isomorphism is equivalent to
nonemptiness of `SimplicialEquiv`. -/
theorem areSimpliciallyIso_iff_nonempty_simplicialEquiv
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β} :
    K.toPreAbstractSimplicialComplex.AreSimpliciallyIso L.toPreAbstractSimplicialComplex ↔
      Nonempty (SimplicialEquiv K.toPreAbstractSimplicialComplex
        L.toPreAbstractSimplicialComplex) := by
  classical
  rw [areSimpliciallyIso_iff]; exact ⟨fun ⟨e⟩ ↦ ⟨(K.vertexComplexSimplicialEquiv.trans e).trans
    L.vertexComplexSimplicialEquiv.symm⟩, fun ⟨e⟩ ↦ ⟨restrictVertexComplex e⟩⟩
end SimpleHomotopyAndIso
end AbstractSimplicialComplex

/-! ### 3. Welker's Link-Collapse Lemma, Parity Invariance, and Realization Homotopy Equivalence -/

namespace PreAbstractSimplicialComplex
section WelkerLinkCollapse
variable {ι : Type*}

private theorem isFreePair_of_link_eq_point [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {F : Finset ι} {v : ι}
    (hF : F ∈ K) (hlink : K.link F = point v) : IsFreePair K F (insert v F) := by
  obtain ⟨-, hv_disj, hvF_mem⟩ := mem_link_nonempty.mp (hlink ▸ mem_point.mpr rfl)
  refine ⟨hF, by simpa only [Finset.singleton_union] using hvF_mem,
    Finset.ssubset_insert (Finset.disjoint_singleton_left.mp hv_disj), fun ω hω hFω ↦ ?_⟩
  rcases (ω \ F).eq_empty_or_nonempty with hsdiff | hsdiff
  · exact Or.inl (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hsdiff) hFω)
  · have h_eq_v : ω \ F = {v} := mem_point.mp <| hlink ▸ mem_link_nonempty.mpr
      ⟨hsdiff, Finset.sdiff_disjoint, by rwa [Finset.sdiff_union_of_subset hFω]⟩
    exact Or.inr (by rw [← Finset.sdiff_union_of_subset hFω, h_eq_v, Finset.singleton_union])
private theorem isFreePair_union_of_link [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {F σ τ : Finset ι}
    (hfree : IsFreePair (K.link F) σ τ) : IsFreePair K (σ ∪ F) (τ ∪ F) := by
  obtain ⟨hσne, hσdisj, hσFK⟩ := mem_link_nonempty.mp hfree.lower_mem
  obtain ⟨-, hτdisj, hτFK⟩ := mem_link_nonempty.mp hfree.upper_mem
  refine ⟨hσFK, hτFK, Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.union_subset_union hfree.lower_ssubset_upper.subset Finset.Subset.rfl, fun heq ↦ ?_⟩,
    fun ω hω hsub ↦ ?_⟩
  · obtain ⟨x, hxτ, hxσ⟩ := Finset.exists_of_ssubset hfree.lower_ssubset_upper
    exact (Finset.mem_union.mp (heq ▸ Finset.mem_union_left F hxτ)).elim hxσ
      (Finset.disjoint_left.mp hτdisj hxτ)
  · have hσ_sdiff : σ ⊆ ω \ F :=
      Finset.subset_sdiff.mpr ⟨Finset.subset_union_left.trans hsub, hσdisj⟩
    have hFω : F ⊆ ω := Finset.subset_union_right.trans hsub
    have hω_link : ω \ F ∈ K.link F := mem_link_nonempty.mpr
      ⟨hσne.mono hσ_sdiff, Finset.sdiff_disjoint, by rwa [Finset.sdiff_union_of_subset hFω]⟩
    exact (hfree.eq_lower_or_eq_upper hω_link hσ_sdiff).imp
      (fun hs ↦ by rw [← Finset.sdiff_union_of_subset hFω, hs])
      (fun ht ↦ by rw [← Finset.sdiff_union_of_subset hFω, ht])
private theorem link_deletion_union_eq [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) {F σ : Finset ι} (hσdisj : Disjoint σ F) :
    (K.deletion (σ ∪ F)).link F = (K.link F).deletion σ :=
  SetLike.ext fun ρ ↦ by
    rw [mem_link_nonempty, mem_deletion, mem_deletion, mem_link_nonempty]
    have hsub_iff : σ ∪ F ⊆ ρ ∪ F ↔ σ ⊆ ρ :=
      ⟨fun h x hx ↦ (Finset.mem_union.mp (h (Finset.mem_union_left F hx))).resolve_right
        (Finset.disjoint_left.mp hσdisj hx), fun h ↦ Finset.union_subset_union h Finset.Subset.rfl⟩
    rw [hsub_iff]; exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨⟨a, b, c⟩, d⟩, fun ⟨⟨a, b, c⟩, d⟩ ↦ ⟨a, b, c, d⟩⟩
private theorem deletion_union_deletion_right [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) (σ F : Finset ι) :
    (K.deletion (σ ∪ F)).deletion F = K.deletion F :=
  SetLike.ext fun _ ↦ by
    simp only [mem_deletion]
    exact ⟨fun ⟨⟨hω, _⟩, hF⟩ ↦ ⟨hω, hF⟩,
      fun ⟨hω, hF⟩ ↦ ⟨⟨hω, fun hsub ↦ hF (Finset.subset_union_right.trans hsub)⟩, hF⟩⟩

/-- **Welker's link-collapse lemma** (Welker, 1999): if `F ∈ K` and `K.link F` collapses to a
single-vertex precomplex `point v`, then `K` collapses onto `K.deletion F`. -/
theorem CollapsesTo.deletion_of_link_collapsesTo_point [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {F : Finset ι} {v : ι}
    (hF : F ∈ K) (h : CollapsesTo (K.link F) (point v)) : CollapsesTo K (K.deletion F) := by
  have hfin : (K.link F).faces.Finite := (collapsible_iff.mpr ⟨v, h⟩).finite_faces
  generalize hn : (K.link F).faces.ncard = n
  induction n using Nat.strong_induction_on generalizing K with
  | ind n ih =>
    rcases h.eq_or_exists_head with hpoint | ⟨P, hstep, hrest⟩
    · exact CollapsesTo.single
        (ElementaryCollapsesTo.of_isFreePair (isFreePair_of_link_eq_point hF hpoint) rfl)
    · obtain ⟨σ, _, hfree, -, hP⟩ := hstep.exists_pair
      have hP_eq : P = (K.link F).deletion σ := SetLike.ext fun ω ↦ by
        rw [hP, mem_deletion]; exact (mem_deletion_of_isFreePair (K.link F) hfree).symm
      obtain ⟨hσne, hσdisj, -⟩ := mem_link_nonempty.mp hfree.lower_mem
      let K' := K.deletion (σ ∪ F)
      have hFK' : F ∈ K' := mem_deletion.mpr ⟨hF, fun hsub ↦ by
        obtain ⟨x, hxσ⟩ := hσne
        exact Finset.disjoint_left.mp hσdisj hxσ (hsub (Finset.mem_union_left F hxσ))⟩
      have hlink_K' : K'.link F = P := (link_deletion_union_eq K hσdisj).trans hP_eq.symm
      have hcol_K' : CollapsesTo K' (K'.deletion F) :=
        ih P.faces.ncard (hn ▸ hstep.ncard_faces_lt hfin) hFK' (hlink_K'.symm ▸ hrest)
          (hlink_K'.symm ▸ hfin.subset hstep.le) (congrArg (fun M ↦ M.faces.ncard) hlink_K')
      rw [deletion_union_deletion_right] at hcol_K'
      exact CollapsesTo.head
        (ElementaryCollapsesTo.of_isFreePair (isFreePair_union_of_link hfree) rfl) hcol_K'

/-- If `F ∈ K` and `K.link F` has finitely many faces and is a cone with apex `v`, then `K`
collapses onto `K.deletion F`. -/
theorem IsCone.collapsesTo_deletion_of_link [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {F : Finset ι} {v : ι}
    (hF : F ∈ K) (hfin : (K.link F).faces.Finite) (hc : IsCone (K.link F) v) :
    CollapsesTo K (K.deletion F) :=
  CollapsesTo.deletion_of_link_collapsesTo_point hF (hc.collapsesTo_point hfin)

/-- **Face-count parity invariance**: if `K` has finitely many faces and collapses to `L`, then `K`
and `L` have the same number of faces modulo `2`. -/
theorem CollapsesTo.ncard_faces_mod_two_eq
    {K L : PreAbstractSimplicialComplex ι} (h : CollapsesTo K L) (hfin : K.faces.Finite) :
    K.faces.ncard % 2 = L.faces.ncard % 2 := (h.ncard_faces_mod_two hfin).symm

/-- Simple homotopy equivalence preserves finiteness and face-count parity on a common ambient
vertex type. -/
theorem SimpleHomotopyEquiv.ncard_faces_mod_two_eq
    {K L : PreAbstractSimplicialComplex ι} (h : K.SimpleHomotopyEquiv L) (hfin : K.faces.Finite) :
    L.faces.Finite ∧ K.faces.ncard % 2 = L.faces.ncard % 2 := by
  suffices ∀ A B, Relation.EqvGen ElementaryCollapsesTo A B →
      (A.faces.Finite ↔ B.faces.Finite) ∧
        (A.faces.Finite → A.faces.ncard % 2 = B.faces.ncard % 2) by
    have hAB := this K L (simpleHomotopyEquiv_iff.mp h); exact ⟨hAB.1.mp hfin, hAB.2 hfin⟩
  intro A B hAB; induction hAB with
  | rel _ _ hXY =>
    exact ⟨⟨fun hX ↦ hX.subset hXY.le, fun hY ↦ (CollapsesTo.single hXY).finite_faces hY⟩,
      fun hX ↦ (hXY.ncard_faces_mod_two hX).symm⟩
  | refl _ => exact ⟨Iff.rfl, fun _ ↦ rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, fun hY ↦ (ih.2 (ih.1.mpr hY)).symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, fun hX ↦ (ih₁.2 hX).trans (ih₂.2 (ih₁.1.mp hX))⟩

private lemma faces_vertexComplex_equiv {Ω : Type*} [DecidableEq Ω]
    (M : PreAbstractSimplicialComplex Ω) : Nonempty (M.vertexComplex.faces ≃ M.faces) :=
  ⟨(Equiv.Set.image _ M.vertexComplex.faces (Finset.image_injective Subtype.val_injective)).trans
    (Set.equivOfEq ((faces_map Subtype.val).symm.trans
      (congrArg PreAbstractSimplicialComplex.faces (map_subtype_val_vertexComplex M))))⟩
private lemma faces_equiv_of_areSimpliciallyIso {α β : Type*}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (h : K.AreSimpliciallyIso L) : Nonempty (K.faces ≃ L.faces) := by
  classical
  obtain ⟨e⟩ := areSimpliciallyIso_iff.mp h
  obtain ⟨eK⟩ := faces_vertexComplex_equiv K; obtain ⟨eL⟩ := faces_vertexComplex_equiv L
  exact ⟨eK.symm.trans (((Equiv.Set.image _ K.vertexComplex.faces
    (Finset.image_injective (EquivLike.injective e))).trans
    (Set.equivOfEq ((faces_map e).symm.trans
      (congrArg PreAbstractSimplicialComplex.faces e.map_eq)))).trans eL)⟩
private lemma areSimpliciallyIso_finite_and_ncard_eq {α β : Type*}
    {A : PreAbstractSimplicialComplex α} {B : PreAbstractSimplicialComplex β}
    (hAB : A.AreSimpliciallyIso B) (hA : A.faces.Finite) :
    B.faces.Finite ∧ A.faces.ncard = B.faces.ncard := by
  obtain ⟨eqv⟩ := faces_equiv_of_areSimpliciallyIso hAB
  have := hA.to_subtype; have := Finite.of_equiv _ eqv; refine ⟨Set.toFinite _, ?_⟩
  rw [Set.ncard, Set.ncard, ← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq, ENat.card_congr eqv]

/-- Simple homotopy equivalence up to simplicial isomorphism preserves finiteness and face-count
parity across arbitrary vertex types. -/
theorem SimpleHomotopyEquivIso.ncard_faces_mod_two_eq {α β : Type*}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (h : K.SimpleHomotopyEquivIso L) (hfin : K.faces.Finite) :
    L.faces.Finite ∧ K.faces.ncard % 2 = L.faces.ncard % 2 := by
  obtain ⟨K', L', hKK', hK'L', hL'L⟩ := h
  obtain ⟨hK'f, hKK'n⟩ := areSimpliciallyIso_finite_and_ncard_eq hKK' hfin
  obtain ⟨hL'f, hK'L'm⟩ := hK'L'.ncard_faces_mod_two_eq hK'f
  obtain ⟨hLf, hL'Ln⟩ := areSimpliciallyIso_finite_and_ncard_eq hL'L hL'f
  exact ⟨hLf, by rw [hKK'n, hK'L'm, hL'Ln]⟩

end WelkerLinkCollapse

section RealizationHomotopyEquiv
variable {α β : Type*}

/-- Every ambient-vertex `SimplicialEquiv K L` induces a coordinate-pushforward homeomorphism
`K.Realization ≃ₜ L.Realization`. -/
noncomputable def SimplicialEquiv.realizationHomeomorph
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (e : SimplicialEquiv K L) : K.Realization ≃ₜ L.Realization := by
  classical
  have hmap : K.map e.toEquiv.toEmbedding = L := e.map_eq
  exact (K.relabelingHomeomorph e.toEquiv.toEmbedding (le_top K)
    (by rw [hmap]; exact le_top L)).trans
    (Homeomorph.setCongr (congrArg (fun M : PreAbstractSimplicialComplex β ↦
      {y : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex β) |
        y.1.support ∈ M}) hmap))
@[simp] theorem SimplicialEquiv.realizationHomeomorph_val
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (e : SimplicialEquiv K L) (x : K.Realization) :
    (e.realizationHomeomorph x).1.1 = Finsupp.mapDomain e x.1.1 := by
  classical
  simp only [SimplicialEquiv.realizationHomeomorph, Homeomorph.trans_apply]
  exact K.relabelingHomeomorph_val e.toEquiv.toEmbedding (le_top K) _ x
/-- Canonical homeomorphism between `K.Realization` and the precomplex realization of
`K.vertexComplex`. -/
noncomputable def Realization.homeomorphVertexComplex [DecidableEq α]
    (K : PreAbstractSimplicialComplex α) :
    K.Realization ≃ₜ K.vertexComplex.toPreAbstractSimplicialComplex.Realization :=
  (AbstractSimplicialComplex.subcomplexPolyhedronHomeomorph (le_top K)).symm.trans
    (Realization.homeomorphAbstract K.vertexComplex).symm
/-- Active-vertex simplicial isomorphism induces a homeomorphism between geometric realizations. -/
theorem AreSimpliciallyIso.nonempty_realizationHomeomorph
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (h : K.AreSimpliciallyIso L) : Nonempty (K.Realization ≃ₜ L.Realization) := by
  classical
  obtain ⟨e⟩ := areSimpliciallyIso_iff.mp h
  exact ⟨(Realization.homeomorphVertexComplex K).trans
    (e.realizationHomeomorph.trans (Realization.homeomorphVertexComplex L).symm)⟩

/-- Every finite collapse sequence `CollapsesTo K L` induces a homotopy equivalence between
`K.Realization` and `L.Realization`. -/
theorem CollapsesTo.nonempty_realizationHomotopyEquiv
    {K L : PreAbstractSimplicialComplex α} (h : CollapsesTo K L) :
    Nonempty (ContinuousMap.HomotopyEquiv K.Realization L.Realization) := by
  obtain ⟨r, hr, ⟨H⟩⟩ := h.exists_strong_deformation_retraction (le_top K)
  let hAB : {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex α) |
      x.1.support ∈ L} ⊆ {x | x.1.support ∈ K} := fun _ hx ↦ h.le hx
  exact ⟨(ContinuousMap.HomotopyEquiv.ofRetraction hAB r hr H.toHomotopy.symm).symm⟩

/-- Simple homotopy equivalent simplicial precomplexes have homotopy equivalent realizations. -/
theorem SimpleHomotopyEquiv.nonempty_realizationHomotopyEquiv
    {K L : PreAbstractSimplicialComplex α} (h : K.SimpleHomotopyEquiv L) :
    Nonempty (ContinuousMap.HomotopyEquiv K.Realization L.Realization) := by
  suffices ∀ A B : PreAbstractSimplicialComplex α, Relation.EqvGen ElementaryCollapsesTo A B →
      Nonempty (ContinuousMap.HomotopyEquiv A.Realization B.Realization) from
    this K L (simpleHomotopyEquiv_iff.mp h)
  intro A B hAB; induction hAB with
  | rel _ _ hstep => exact (CollapsesTo.single hstep).nonempty_realizationHomotopyEquiv
  | refl M => exact ⟨ContinuousMap.HomotopyEquiv.refl M.Realization⟩
  | symm _ _ _ ih => let ⟨e⟩ := ih; exact ⟨e.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ => let ⟨e₁⟩ := ih₁; let ⟨e₂⟩ := ih₂; exact ⟨e₁.trans e₂⟩

/-- Simplicial precomplexes that are simple homotopy equivalent up to simplicial isomorphism have
homotopy equivalent geometric realizations. -/
theorem SimpleHomotopyEquivIso.nonempty_realizationHomotopyEquiv
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (h : K.SimpleHomotopyEquivIso L) :
    Nonempty (ContinuousMap.HomotopyEquiv K.Realization L.Realization) := by
  obtain ⟨_, _, h₁, h₂, h₃⟩ := h
  obtain ⟨e₁⟩ := h₁.nonempty_realizationHomeomorph; obtain ⟨e₃⟩ := h₃.nonempty_realizationHomeomorph
  obtain ⟨e₂⟩ := h₂.nonempty_realizationHomotopyEquiv
  exact ⟨e₁.toHomotopyEquiv.trans (e₂.trans e₃.toHomotopyEquiv)⟩

end RealizationHomotopyEquiv

/-! ### 4. Order Precomplexes, Flagness, Ordinal-Sum Joins, and Poset Collapses -/

section OrderPrecomplex
variable {P : Type*} [Preorder P]

/-- `orderPrecomplex S` agrees with restricting `orderComplex P` to `S`. -/
theorem orderPrecomplex_eq_restrict (S : Set P) :
    orderPrecomplex S =
      (TauCeti.AbstractSimplicialComplex.orderComplex P).toPreAbstractSimplicialComplex.induceOn
        S := SetLike.ext fun _ ↦ by
  simp only [mem_orderPrecomplex_iff, mem_induceOn_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff, Set.subset_def]
  exact ⟨fun ⟨a, c, b⟩ ↦ ⟨⟨a, c⟩, fun x hx ↦ b x (Finset.mem_coe.mp hx)⟩,
    fun ⟨⟨a, c⟩, b⟩ ↦ ⟨a, c, fun x hx ↦ b x (Finset.mem_coe.mpr hx)⟩⟩

variable (P) in
/-- On `Set.univ`, `orderPrecomplex` coincides with `orderComplex P`. -/
@[simp] theorem orderPrecomplex_univ :
    orderPrecomplex (Set.univ : Set P) =
      (TauCeti.AbstractSimplicialComplex.orderComplex P).toPreAbstractSimplicialComplex :=
  SetLike.ext fun _ ↦ by
    simp [mem_orderPrecomplex_iff, TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff]
/-- Monotonicity of `orderPrecomplex` with respect to subset inclusion. -/
theorem orderPrecomplex_mono {S T : Set P} (hST : S ⊆ T) :
    orderPrecomplex S ≤ orderPrecomplex T :=
  fun _ ⟨hne, hc, hS⟩ ↦ ⟨hne, hc, fun _ hx ↦ hST (hS _ hx)⟩
/-- A singleton `{x}` belongs to `orderPrecomplex S` iff `x ∈ S`. -/
theorem singleton_mem_orderPrecomplex_iff {S : Set P} {x : P} :
    ({x} : Finset P) ∈ orderPrecomplex S ↔ x ∈ S := by simp [mem_orderPrecomplex_iff]
/-- The active vertices of `orderPrecomplex S` are precisely `S`. -/
@[simp] theorem vertices_orderPrecomplex (S : Set P) : (orderPrecomplex S).vertices = S := by
  ext x; simp [mem_vertices]
/-- If `S : Set P` is finite, then `orderPrecomplex S` has finitely many faces. -/
theorem finite_faces_orderPrecomplex {S : Set P} (hfin : S.Finite) :
    (orderPrecomplex S).faces.Finite :=
  hfin.toFinset.powerset.finite_toSet.subset fun _ hσ ↦
    Finset.mem_coe.mpr <| Finset.mem_powerset.mpr fun _ hx ↦
      hfin.mem_toFinset.mpr ((mem_orderPrecomplex_iff.mp hσ).2.2 _ hx)
/-- Deleting `{x}` from `orderPrecomplex S` gives `orderPrecomplex (S \ {x})`. -/
@[simp] theorem deletion_singleton_orderPrecomplex (S : Set P) (x : P) :
    (orderPrecomplex S).deletion {x} = orderPrecomplex (S \ {x}) :=
  SetLike.ext fun _ ↦ by
    simp only [mem_deletion, mem_orderPrecomplex_iff, Finset.singleton_subset_iff]
    exact ⟨fun ⟨⟨hne, hc, hS⟩, hx⟩ ↦ ⟨hne, hc, fun y hy ↦ ⟨hS y hy, fun hyx ↦ hx (hyx ▸ hy)⟩⟩,
      fun ⟨hne, hc, hS⟩ ↦ ⟨⟨hne, hc, fun y hy ↦ (hS y hy).1⟩, fun hx ↦ (hS x hx).2 rfl⟩⟩

/-- For every `S : Set P`, `orderPrecomplex S` is simplicially isomorphic on active vertices to
`orderComplex S`. -/
theorem orderPrecomplex_areSimpliciallyIso_orderComplex (S : Set P) :
    (orderPrecomplex S).AreSimpliciallyIso
      (TauCeti.AbstractSimplicialComplex.orderComplex S).toPreAbstractSimplicialComplex := by
  classical
  have hS : (orderPrecomplex S).vertices = S := vertices_orderPrecomplex S
  let eV : (orderPrecomplex S).vertices ≃ S := Set.equivOfEq hS
  let eSimp : SimplicialEquiv (orderPrecomplex S).vertexComplex.toPreAbstractSimplicialComplex
      (TauCeti.AbstractSimplicialComplex.orderComplex S).toPreAbstractSimplicialComplex :=
    { toEquiv := eV
      map_mem_iff' := fun σ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff,
          mem_vertexComplex, mem_orderPrecomplex_iff]
        have hne : (σ.map eV.toEmbedding).Nonempty ↔ (σ.image Subtype.val).Nonempty := by simp
        have hsub : ∀ x ∈ σ.image Subtype.val, x ∈ S := fun x hx ↦ by
          obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hx; exact hS.le v.2
        have hchain : IsChain (· ≤ ·) ((σ.map eV.toEmbedding : Finset S) : Set S) ↔
            IsChain (· ≤ ·) ((σ.image Subtype.val : Finset P) : Set P) :=
          ⟨fun hc _ hx _ hy hxy ↦
            let ⟨u, hu, hux⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
            let ⟨w, hw, hwy⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
            hux ▸ hwy ▸ hc (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hu))
              (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hw))
              (fun heq ↦ hxy (hux ▸ hwy ▸ congrArg Subtype.val (eV.toEmbedding.injective heq))),
            fun hc _ hx _ hy hxy ↦
              let ⟨u, hu, hux⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
              let ⟨w, hw, hwy⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
              hux ▸ hwy ▸ hc (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hu))
                (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hw))
                (fun heq ↦ hxy (hux ▸ hwy ▸ Subtype.ext heq))⟩
        rw [hne, hchain]; exact ⟨fun ⟨a, b⟩ ↦ ⟨a, b, hsub⟩, fun ⟨a, b, _⟩ ↦ ⟨a, b⟩⟩ }
  exact areSimpliciallyIso_iff.mpr
    ⟨eSimp.trans (TauCeti.AbstractSimplicialComplex.orderComplex S).vertexComplexSimplicialEquiv⟩

/-- **Flagness of order precomplexes**: `orderPrecomplex S` is flag for every `S : Set P`. -/
theorem isFlag_orderPrecomplex (S : Set P) : (orderPrecomplex S).IsFlag := by
  classical
  rw [isFlag_iff]
  refine fun σ hσne hsub ↦ mem_orderPrecomplex_iff.mpr ⟨hσne, fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_⟩
  · have hpair := hsub (Finset.insert_nonempty x {y})
      (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩)
      (Finset.card_insert_le x {y})
    exact (mem_orderPrecomplex_iff.mp hpair).2.1 (by simp) (by simp) hxy
  · exact singleton_mem_orderPrecomplex_iff.mp <|
      hsub (Finset.singleton_nonempty x) (Finset.singleton_subset_iff.mpr hx) (by simp)
end OrderPrecomplex

section OrdinalSumJoin
variable {X Y : Type*} [Preorder X] [Preorder Y]

/-- Subset-level ordinal-sum join isomorphism on `X ⊕ₗ Y`. -/
def orderPrecomplexLexSumEquiv (S : Set X) (T : Set Y) :
    SimplicialEquiv
      (orderPrecomplex (ofLex ⁻¹' (Sum.inl '' S ∪ Sum.inr '' T) : Set (X ⊕ₗ Y)))
      ((orderPrecomplex S).join (orderPrecomplex T)) where
  toEquiv := ofLex
  map_mem_iff' σ := by
    let τ : Finset (X ⊕ Y) := σ.map ofLex.toEmbedding
    have hleft : (τ.toLeft = ∅ ∨ τ.toLeft ∈ orderPrecomplex S) ↔
        IsChain (· ≤ ·) (τ.toLeft : Set X) ∧ ∀ x ∈ τ.toLeft, x ∈ S := by
      rcases τ.toLeft.eq_empty_or_nonempty with h | h; · simp [h]
      · simp [mem_orderPrecomplex_iff, h, h.ne_empty]
    have hright : (τ.toRight = ∅ ∨ τ.toRight ∈ orderPrecomplex T) ↔
        IsChain (· ≤ ·) (τ.toRight : Set Y) ∧ ∀ y ∈ τ.toRight, y ∈ T := by
      rcases τ.toRight.eq_empty_or_nonempty with h | h; · simp [h]
      · simp [mem_orderPrecomplex_iff, h, h.ne_empty]
    have hsub : ((∀ x ∈ τ.toLeft, x ∈ S) ∧ (∀ y ∈ τ.toRight, y ∈ T)) ↔
        ∀ z ∈ σ, z ∈ (ofLex ⁻¹' (Sum.inl '' S ∪ Sum.inr '' T) : Set (X ⊕ₗ Y)) := by
      refine ⟨fun ⟨hL, hR⟩ z hz ↦ ?_, fun hST ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩⟩
      · cases hzol : ofLex z with
        | inl x =>
          exact Or.inl ⟨x, hL x (Finset.mem_toLeft.mpr (Finset.mem_map.mpr ⟨z, hz, hzol⟩)),
            hzol.symm⟩
        | inr y =>
          exact Or.inr ⟨y, hR y (Finset.mem_toRight.mpr (Finset.mem_map.mpr ⟨z, hz, hzol⟩)),
            hzol.symm⟩
      · obtain ⟨z, hz, hzol⟩ := Finset.mem_map.mp (Finset.mem_toLeft.mp hx)
        rcases hST z hz with ⟨x', hx', h_eq⟩ | ⟨_, _, h_eq⟩
        · exact Sum.inl.inj (h_eq.trans (show ofLex z = Sum.inl x from hzol)) ▸ hx'
        · cases h_eq.trans (show ofLex z = Sum.inl x from hzol)
      · obtain ⟨z, hz, hzol⟩ := Finset.mem_map.mp (Finset.mem_toRight.mp hy)
        rcases hST z hz with ⟨_, _, h_eq⟩ | ⟨y', hy', h_eq⟩
        · cases h_eq.trans (show ofLex z = Sum.inr y from hzol)
        · exact Sum.inr.inj (h_eq.trans (show ofLex z = Sum.inr y from hzol)) ▸ hy'
    have hchain : (IsChain (· ≤ ·) (τ.toLeft : Set X) ∧ IsChain (· ≤ ·) (τ.toRight : Set Y)) ↔
        IsChain (· ≤ ·) (σ : Set (X ⊕ₗ Y)) := by
      refine ⟨fun ⟨hcL, hcR⟩ u hu v hv huv ↦ ?_,
        fun hc ↦ ⟨fun x₁ hx₁ x₂ hx₂ hx ↦ ?_, fun y₁ hy₁ y₂ hy₂ hy ↦ ?_⟩⟩
      · obtain ⟨u', rfl⟩ := toLex.surjective u; obtain ⟨v', rfl⟩ := toLex.surjective v
        rcases u' with x₁ | y₁ <;> rcases v' with x₂ | y₂
        · simpa only [Sum.Lex.inl_le_inl_iff] using hcL
            (Finset.mem_toLeft.mpr (Finset.mem_map.mpr ⟨_, hu, rfl⟩))
            (Finset.mem_toLeft.mpr (Finset.mem_map.mpr ⟨_, hv, rfl⟩)) (fun h ↦ huv (by rw [h]))
        · exact Or.inl (Sum.Lex.inl_le_inr x₁ y₂)
        · exact Or.inr (Sum.Lex.inl_le_inr x₂ y₁)
        · simpa only [Sum.Lex.inr_le_inr_iff] using hcR
            (Finset.mem_toRight.mpr (Finset.mem_map.mpr ⟨_, hu, rfl⟩))
            (Finset.mem_toRight.mpr (Finset.mem_map.mpr ⟨_, hv, rfl⟩)) (fun h ↦ huv (by rw [h]))
      · obtain ⟨z₁, hz₁, h₁⟩ := Finset.mem_map.mp (Finset.mem_toLeft.mp hx₁)
        obtain ⟨z₂, hz₂, h₂⟩ := Finset.mem_map.mp (Finset.mem_toLeft.mp hx₂)
        have hm₁ : toLex (Sum.inl x₁ : X ⊕ Y) ∈ (σ : Set (X ⊕ₗ Y)) :=
          (show z₁ = toLex (Sum.inl x₁) from by rw [← h₁]; rfl) ▸ Finset.mem_coe.mpr hz₁
        have hm₂ : toLex (Sum.inl x₂ : X ⊕ Y) ∈ (σ : Set (X ⊕ₗ Y)) :=
          (show z₂ = toLex (Sum.inl x₂) from by rw [← h₂]; rfl) ▸ Finset.mem_coe.mpr hz₂
        simpa only [Sum.Lex.inl_le_inl_iff] using hc hm₁ hm₂
          (fun h ↦ hx (Sum.inl.inj (congrArg ofLex h)))
      · obtain ⟨z₁, hz₁, h₁⟩ := Finset.mem_map.mp (Finset.mem_toRight.mp hy₁)
        obtain ⟨z₂, hz₂, h₂⟩ := Finset.mem_map.mp (Finset.mem_toRight.mp hy₂)
        have hm₁ : toLex (Sum.inr y₁ : X ⊕ Y) ∈ (σ : Set (X ⊕ₗ Y)) :=
          (show z₁ = toLex (Sum.inr y₁) from by rw [← h₁]; rfl) ▸ Finset.mem_coe.mpr hz₁
        have hm₂ : toLex (Sum.inr y₂ : X ⊕ Y) ∈ (σ : Set (X ⊕ₗ Y)) :=
          (show z₂ = toLex (Sum.inr y₂) from by rw [← h₂]; rfl) ▸ Finset.mem_coe.mpr hz₂
        simpa only [Sum.Lex.inr_le_inr_iff] using hc hm₁ hm₂
          (fun h ↦ hy (Sum.inr.inj (congrArg ofLex h)))
    rw [mem_join_iff]
    change (τ.Nonempty ∧ (τ.toLeft = ∅ ∨ τ.toLeft ∈ orderPrecomplex S) ∧
        (τ.toRight = ∅ ∨ τ.toRight ∈ orderPrecomplex T)) ↔ σ ∈ orderPrecomplex _
    rw [hleft, hright, mem_orderPrecomplex_iff, Finset.map_nonempty, ← hsub, ← hchain]
    exact ⟨fun ⟨a, ⟨b, c⟩, ⟨d, e⟩⟩ ↦ ⟨a, ⟨b, d⟩, ⟨c, e⟩⟩,
      fun ⟨a, ⟨b, d⟩, ⟨c, e⟩⟩ ↦ ⟨a, ⟨b, c⟩, ⟨d, e⟩⟩⟩

@[simp, grind =] lemma orderPrecomplexLexSumEquiv_apply (S : Set X) (T : Set Y) (z : X ⊕ₗ Y) :
    orderPrecomplexLexSumEquiv S T z = ofLex z := rfl
@[simp, grind =] lemma orderPrecomplexLexSumEquiv_symm_apply (S : Set X) (T : Set Y) (z : X ⊕ Y) :
    (orderPrecomplexLexSumEquiv S T).symm z = toLex z := rfl

end OrdinalSumJoin

section PosetCollapse
variable {P : Type*} [PartialOrder P]

/-- If `x ∈ S` and `{y ∈ S | x < y}` has a least element `m`, then `m` is a cone apex of
`(orderPrecomplex S).link {x}`. -/
theorem isCone_link_orderPrecomplex_of_isLeast [DecidableEq P] {S : Set P} {x m : P}
    (hx : x ∈ S) (hm : IsLeast {y ∈ S | x < y} m) :
    IsCone ((orderPrecomplex S).link {x}) m where
  apex_mem := by
    refine mem_link_nonempty.mpr ⟨Finset.singleton_nonempty m,
      Finset.disjoint_singleton.mpr hm.1.2.ne', mem_orderPrecomplex_iff.mpr ⟨by simp, ?_, ?_⟩⟩
    · have heq : (({m} ∪ {x} : Finset P) : Set P) = {x, m} := by ext z; simp [or_comm]
      rw [heq]; exact IsChain.pair hm.1.2.le
    · intro z hz; rcases Finset.mem_union.mp hz with hzm | hzx
      · exact Finset.mem_singleton.mp hzm ▸ hm.1.1
      · exact Finset.mem_singleton.mp hzx ▸ hx
  insert_mem τ hτ := by
    obtain ⟨_, hdisj, hτx⟩ := mem_link_nonempty.mp hτ
    obtain ⟨-, hchain, hsubS⟩ := mem_orderPrecomplex_iff.mp hτx
    have hx_notMem : x ∉ τ := Finset.disjoint_singleton_right.mp hdisj
    refine mem_link_nonempty.mpr ⟨Finset.insert_nonempty m τ,
      Finset.disjoint_singleton_right.mpr (by simp [hm.1.2.ne, hx_notMem]),
      mem_orderPrecomplex_iff.mpr ⟨by simp, ?_, ?_⟩⟩
    · rw [Finset.insert_union, Finset.coe_insert]; refine hchain.insert fun y hy _ ↦ ?_
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyτ | hyx
      · have hy_ne_x : y ≠ x := fun h ↦ hx_notMem (h ▸ hyτ)
        exact (hchain (Finset.mem_coe.mpr (Finset.mem_union_right τ (by simp))) hy hy_ne_x.symm).imp
          (fun hxy ↦ hm.2 ⟨hsubS y (Finset.mem_coe.mp hy), lt_of_le_of_ne hxy hy_ne_x.symm⟩)
          (·.trans hm.1.2.le)
      · exact Or.inr ((Finset.mem_singleton.mp hyx).symm ▸ hm.1.2.le)
    · intro z hz; rw [Finset.mem_union, Finset.mem_insert] at hz
      rcases hz with (rfl | hzτ) | hzx
      · exact hm.1.1
      · exact hsubS z (Finset.mem_union_left {x} hzτ)
      · exact hsubS z (Finset.mem_union_right τ hzx)

/-- **Poset collapse at an upper-set minimum**: if `S ⊆ P` is finite, `x ∈ S`, and `{y ∈ S | x < y}`
has a least element `m`, then `orderPrecomplex S` collapses onto `orderPrecomplex (S \ {x})`. -/
theorem collapsesTo_orderPrecomplex_sdiff_singleton_of_isLeast {S : Set P} {x m : P}
    (hfin : S.Finite) (hx : x ∈ S) (hm : IsLeast {y ∈ S | x < y} m) :
    CollapsesTo (orderPrecomplex S) (orderPrecomplex (S \ {x})) := by
  classical
  rw [← deletion_singleton_orderPrecomplex S x]
  exact IsCone.collapsesTo_deletion_of_link (singleton_mem_orderPrecomplex_iff.mpr hx)
    ((finite_faces_orderPrecomplex hfin).subset link_le)
    (isCone_link_orderPrecomplex_of_isLeast hx hm)

end PosetCollapse
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex
open _root_.PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

section OrderComplexFlagAndJoin

/-- **Flagness of order complexes**: `orderComplex P` is flag for every preordered type `P`. -/
theorem isFlag_orderComplex (P : Type*) [Preorder P] : (orderComplex P).IsFlag := by
  rw [← _root_.AbstractSimplicialComplex.toPreAbstractSimplicialComplex_isFlag_iff,
    ← orderPrecomplex_univ]; exact isFlag_orderPrecomplex Set.univ

/-- Canonical `SimplicialEquiv` between `orderComplex Pᵒᵈ` and `orderComplex P`. -/
def orderComplexDualEquiv (P : Type*) [Preorder P] :
    SimplicialEquiv (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex where
  toEquiv := OrderDual.ofDual
  map_mem_iff' σ := by
    rw [_root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      _root_.AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_orderComplex_iff, mem_orderComplex_iff]
    refine and_congr Finset.map_nonempty ⟨fun hc x hx y hy hxy ↦
      (hc (Finset.mem_map_of_mem _ hx) (Finset.mem_map_of_mem _ hy)
        (OrderDual.ofDual.injective.ne hxy)).symm, fun hc x hx y hy hxy ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact (hc hu hv (fun h ↦ hxy (congrArg OrderDual.ofDual h))).symm

@[simp, grind =] lemma orderComplexDualEquiv_apply (P : Type*) [Preorder P] (x : Pᵒᵈ) :
    orderComplexDualEquiv P x = OrderDual.ofDual x := rfl
@[simp, grind =] lemma orderComplexDualEquiv_symm_apply (P : Type*) [Preorder P] (x : P) :
    (orderComplexDualEquiv P).symm x = OrderDual.toDual x := rfl

/-- **Ordinal-sum join decomposition**: `orderComplex (X ⊕ₗ Y)` is canonically `SimplicialEquiv`
to `(orderComplex X).join (orderComplex Y)`. -/
def orderComplexLexSumEquiv (X Y : Type*) [Preorder X] [Preorder Y] :
    SimplicialEquiv (orderComplex (X ⊕ₗ Y)).toPreAbstractSimplicialComplex
      ((orderComplex X).join (orderComplex Y)).toPreAbstractSimplicialComplex where
  toEquiv := ofLex
  map_mem_iff' σ := by
    have huniv : (ofLex ⁻¹' (Sum.inl '' (Set.univ : Set X) ∪ Sum.inr '' (Set.univ : Set Y)) :
        Set (X ⊕ₗ Y)) = Set.univ := by ext z; cases ofLex z <;> simp
    have hto : (orderPrecomplexLexSumEquiv (Set.univ : Set X) (Set.univ : Set Y)).toEquiv =
        ofLex := rfl
    simpa only [hto, huniv, orderPrecomplex_univ,
      _root_.AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex] using
      (orderPrecomplexLexSumEquiv (Set.univ : Set X) (Set.univ : Set Y)).map_mem_iff σ

@[simp, grind =] lemma orderComplexLexSumEquiv_apply (X Y : Type*) [Preorder X] [Preorder Y]
    (z : X ⊕ₗ Y) : orderComplexLexSumEquiv X Y z = ofLex z := rfl
@[simp, grind =] lemma orderComplexLexSumEquiv_symm_apply (X Y : Type*) [Preorder X] [Preorder Y]
    (z : X ⊕ Y) : (orderComplexLexSumEquiv X Y).symm z = toLex z := rfl

end OrderComplexFlagAndJoin

section PosetCollapseCounterexample

/-- Three-element poset `{bot, left, right}` with `bot < left`, `bot < right`, and `left`, `right`
incomparable, witnessing sharpness of least versus minimal in poset collapse. -/
inductive PosetCollapseCounterexample : Type
  | bot : PosetCollapseCounterexample
  | left : PosetCollapseCounterexample
  | right : PosetCollapseCounterexample
  deriving DecidableEq

/-- Finite enumeration of `PosetCollapseCounterexample`. -/
instance instFintypePosetCollapseCounterexample : Fintype PosetCollapseCounterexample where
  elems := {.bot, .left, .right}
  complete x := by cases x <;> simp

/-- Order-embedding coordinates of `PosetCollapseCounterexample` into `Bool × Bool`. -/
def PosetCollapseCounterexample.toBoolProd : PosetCollapseCounterexample → Bool × Bool
  | .bot => (false, false) | .left => (true, false) | .right => (false, true)

/-- Partial order on `PosetCollapseCounterexample` (`bot < left`, `bot < right`). -/
instance instPartialOrderPosetCollapseCounterexample : PartialOrder PosetCollapseCounterexample :=
  PartialOrder.lift PosetCollapseCounterexample.toBoolProd
    (by rintro (_ | _ | _) (_ | _ | _) h <;> cases h <;> rfl)
/-- Decidable `≤` relation on `PosetCollapseCounterexample`. -/
instance instDecidableLEPosetCollapseCounterexample :
    DecidableRel ((· ≤ ·) : PosetCollapseCounterexample → PosetCollapseCounterexample → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a.toBoolProd ≤ b.toBoolProd))
/-- Decidable `<` relation on `PosetCollapseCounterexample`. -/
instance instDecidableLTPosetCollapseCounterexample :
    DecidableRel ((· < ·) : PosetCollapseCounterexample → PosetCollapseCounterexample → Prop) :=
  fun a b ↦ decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

/-- In `PosetCollapseCounterexample`, `left` is minimal in `{y | bot < y}`. -/
theorem minimal_left_posetCollapseCounterexample :
    Minimal (fun y : PosetCollapseCounterexample ↦ .bot < y) .left := ⟨by decide, by decide⟩

private theorem faces_orderComplex_posetCollapseCounterexample_eq :
    (orderComplex PosetCollapseCounterexample).faces =
      (({ {.bot}, {.left}, {.right}, {.bot, .left}, {.bot, .right} } :
          Finset (Finset PosetCollapseCounterexample)) :
        Set (Finset PosetCollapseCounterexample)) := by
  ext σ; change σ ∈ orderComplex PosetCollapseCounterexample ↔ _
  rw [mem_orderComplex_iff', Finset.mem_coe]; revert σ; decide

/-- `orderComplex PosetCollapseCounterexample` has `5` faces. -/
theorem ncard_faces_orderComplex_posetCollapseCounterexample :
    (orderComplex PosetCollapseCounterexample).faces.ncard = 5 := by
  rw [faces_orderComplex_posetCollapseCounterexample_eq, Set.ncard_coe_finset]; decide

private theorem faces_orderPrecomplex_compl_bot_posetCollapseCounterexample_eq :
    (orderPrecomplex ({PosetCollapseCounterexample.bot}ᶜ :
        Set PosetCollapseCounterexample)).faces =
      (({ {.left}, {.right} } : Finset (Finset PosetCollapseCounterexample)) :
        Set (Finset PosetCollapseCounterexample)) := by
  ext σ; change σ ∈ orderPrecomplex _ ↔ _
  rw [mem_orderPrecomplex_iff, Finset.mem_coe,
    show (∀ p ∈ σ, p ∈ ({PosetCollapseCounterexample.bot}ᶜ : Set PosetCollapseCounterexample)) ↔
      ∀ p ∈ σ, p ≠ .bot by simp,
    show IsChain (· ≤ ·) (σ : Set PosetCollapseCounterexample) ↔ ∀ p ∈ σ, ∀ q ∈ σ, p ≤ q ∨ q ≤ p
      from ⟨fun hc p hp q hq ↦ hc.total (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq),
        fun h p hp q hq _ ↦ h p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq)⟩]
  revert σ; decide

/-- `orderPrecomplex ({bot}ᶜ)` on `PosetCollapseCounterexample` has `2` faces. -/
theorem ncard_faces_orderPrecomplex_compl_bot_posetCollapseCounterexample :
    (orderPrecomplex ({PosetCollapseCounterexample.bot}ᶜ :
        Set PosetCollapseCounterexample)).faces.ncard = 2 := by
  rw [faces_orderPrecomplex_compl_bot_posetCollapseCounterexample_eq, Set.ncard_coe_finset]; decide

/-- **Sharpness of least versus minimal in poset collapse**: on `PosetCollapseCounterexample`,
`orderComplex PosetCollapseCounterexample` does not collapse onto `orderPrecomplex ({bot}ᶜ)`. -/
theorem not_collapsesTo_orderComplex_posetCollapseCounterexample :
    ¬ CollapsesTo (orderComplex PosetCollapseCounterexample).toPreAbstractSimplicialComplex
      (orderPrecomplex ({PosetCollapseCounterexample.bot}ᶜ :
        Set PosetCollapseCounterexample)) := by
  intro hc; have hmod := hc.ncard_faces_mod_two_eq (Set.toFinite _)
  change (orderComplex PosetCollapseCounterexample).faces.ncard % 2 = _ at hmod
  rw [ncard_faces_orderComplex_posetCollapseCounterexample,
    ncard_faces_orderPrecomplex_compl_bot_posetCollapseCounterexample] at hmod; omega

end PosetCollapseCounterexample
end AbstractSimplicialComplex

end

/-! ### 5. Topological Dimension Invariance of Finite Simplicial Realizations -/

public section

open Set Topology TauCeti.SetLike
open scoped BigOperators

namespace PreAbstractSimplicialComplex
section DimensionInvariance

private lemma exists_nonempty_isOpen_subset_of_biUnion_isClosed
    {X γ : Type*} [TopologicalSpace X] {V : Set X} (hVo : IsOpen V) (hVne : V.Nonempty)
    (F : Finset γ) {C : γ → Set X} (hCc : ∀ i ∈ F, IsClosed (C i)) (hcov : V ⊆ ⋃ i ∈ F, C i) :
    ∃ i ∈ F, ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ W ⊆ V ∧ W ⊆ C i := by
  classical
  induction F using Finset.induction generalizing V with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.subset_empty_iff] at hcov; exact (hVne.ne_empty hcov).elim
  | @insert a F' _ ih =>
    let V' : Set X := V \ C a
    rcases V'.eq_empty_or_nonempty with hV'e | hV'ne
    · exact ⟨a, Finset.mem_insert_self a F', V, hVo, hVne, Set.Subset.rfl,
        fun x hxV ↦ by_contra fun hxCa ↦ Set.notMem_empty x (hV'e ▸ ⟨hxV, hxCa⟩)⟩
    · have hV'o : IsOpen V' := hVo.sdiff (hCc a (Finset.mem_insert_self a F'))
      have hV'cov : V' ⊆ ⋃ i ∈ F', C i := fun x ⟨hxV, hxCa⟩ ↦ by
        obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hcov hxV)
        exact (Finset.mem_insert.mp hi).elim (fun h ↦ (hxCa (h ▸ hxi)).elim)
          (fun hi' ↦ Set.mem_iUnion₂.mpr ⟨i, hi', hxi⟩)
      obtain ⟨i, hiF', W, hWo, hWne, hWV', hWCi⟩ :=
        ih hV'o hV'ne (fun j hj ↦ hCc j (Finset.mem_insert_of_mem hj)) hV'cov
      exact ⟨i, Finset.mem_insert_of_mem hiF', W, hWo, hWne, hWV'.trans Set.sdiff_subset, hWCi⟩
private lemma continuous_sum_fin {X : Type*} [TopologicalSpace X] :
    ∀ (n : ℕ) (f : Fin n → X → ℝ), (∀ i, Continuous (f i)) → Continuous (fun x ↦ ∑ i : Fin n, f i x)
  | 0, _, _ => by simpa using continuous_const
  | n + 1, f, hf => by
    simp_rw [Fin.sum_univ_castSucc]
    exact (continuous_sum_fin n (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)).add (hf (.last n))
private def openEuclideanSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {w : EuclideanSpace ℝ (Fin n) | (∀ i : Fin n, 0 < w i) ∧ ∑ i : Fin n, w i < 1}
private lemma isOpen_openEuclideanSimplex (n : ℕ) : IsOpen (openEuclideanSimplex n) := by
  rw [openEuclideanSimplex, Set.ofPred_and, Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun i : Fin n ↦
      isOpen_lt continuous_const (EuclideanSpace.proj i).continuous).inter
    (isOpen_lt (continuous_sum_fin n (fun i (w : EuclideanSpace ℝ (Fin n)) ↦ w i)
      fun i ↦ (EuclideanSpace.proj i).continuous) continuous_const)
private lemma nonempty_openEuclideanSimplex (n : ℕ) : (openEuclideanSimplex n).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ) / ((n : ℝ) + 1)), fun _ ↦ ?_, ?_⟩
  · change 0 < (1 : ℝ) / ((n : ℝ) + 1); positivity
  · change (∑ _ : Fin n, (1 : ℝ) / ((n : ℝ) + 1)) < 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div, div_lt_one (by positivity)]; linarith
private def baryWeights {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (j : Fin (n + 1)) : ℝ :=
  if h : j.1 < n then w ⟨j.1, h⟩ else 1 - ∑ i : Fin n, w i
private lemma baryWeights_pos {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ openEuclideanSimplex n) (j : Fin (n + 1)) : 0 < baryWeights w j := by
  unfold baryWeights; split_ifs with h; · exact hw.1 ⟨j.1, h⟩
  · exact sub_pos.mpr hw.2
private lemma sum_baryWeights {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
  ∑ j : Fin (n + 1), baryWeights w j = 1 := by
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin n, baryWeights w i.castSucc = w i := fun i ↦ by
    simp [baryWeights, Fin.val_castSucc, i.2]
  have hlast : baryWeights w (Fin.last n) = 1 - ∑ i : Fin n, w i := by simp [baryWeights]
  simp only [hcast, hlast, add_sub_cancel]
private lemma continuous_baryWeights {n : ℕ} (j : Fin (n + 1)) :
    Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ baryWeights w j) := by
  unfold baryWeights; split_ifs with h
  · exact (EuclideanSpace.proj (⟨j.1, h⟩ : Fin n)).continuous
  · exact continuous_const.sub (continuous_sum_fin n (fun i (w : EuclideanSpace ℝ (Fin n)) ↦ w i)
      fun i ↦ (EuclideanSpace.proj i).continuous)
private lemma continuous_realization_coord {ι : Type*} (K : PreAbstractSimplicialComplex ι)
    (v : ι) : Continuous (fun x : K.Realization ↦ x.1.1 v) :=
  (continuous_apply v).comp ((AbstractSimplicialComplex.continuous_realization_coe
    (⊤ : AbstractSimplicialComplex ι)).comp continuous_subtype_val)

section OpenSimplexChart
variable {α : Type*} {K : PreAbstractSimplicialComplex α} {σ : Finset α} {n : ℕ}

private noncomputable def openSimplexFinsupp
    (eσ : Fin (n + 1) ≃ σ) (w : ↥(openEuclideanSimplex n)) : α →₀ ℝ :=
  (Finsupp.equivFunOnFinite.symm (fun a : σ ↦ baryWeights w.1 (eσ.symm a))).mapDomain Subtype.val
private lemma openSimplexFinsupp_apply_mem
    (eσ : Fin (n + 1) ≃ σ) (w : ↥(openEuclideanSimplex n)) (a : σ) :
    openSimplexFinsupp eσ w a.1 = baryWeights w.1 (eσ.symm a) :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ a
private lemma openSimplexFinsupp_apply_notMem
    (eσ : Fin (n + 1) ≃ σ) (w : ↥(openEuclideanSimplex n)) {v : α} (hv : v ∉ σ) :
    openSimplexFinsupp eσ w v = 0 := by
  apply Finsupp.mapDomain_of_notMem_range; rintro ⟨a, rfl⟩; exact hv a.2
private lemma openSimplexFinsupp_support (eσ : Fin (n + 1) ≃ σ) (w : ↥(openEuclideanSimplex n)) :
    (openSimplexFinsupp eσ w).support = σ := by
  ext v; rw [Finsupp.mem_support_iff]; by_cases hv : v ∈ σ
  · rw [openSimplexFinsupp_apply_mem eσ w ⟨v, hv⟩]; exact iff_of_true (baryWeights_pos w.2 _).ne' hv
  · rw [openSimplexFinsupp_apply_notMem eσ w hv]; simp [hv]
private lemma openSimplexFinsupp_nonneg
    (eσ : Fin (n + 1) ≃ σ) (w : ↥(openEuclideanSimplex n)) (v : α) :
    0 ≤ openSimplexFinsupp eσ w v := by
  by_cases hv : v ∈ σ
  · rw [openSimplexFinsupp_apply_mem eσ w ⟨v, hv⟩]; exact (baryWeights_pos w.2 _).le
  · rw [openSimplexFinsupp_apply_notMem eσ w hv]
private lemma openSimplexFinsupp_sum (eσ : Fin (n + 1) ≃ σ) (w : ↥(openEuclideanSimplex n)) :
    (openSimplexFinsupp eσ w).sum (fun _ r ↦ r) = 1 := by
  rw [openSimplexFinsupp, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  change ∑ a : σ, baryWeights w.1 (eσ.symm a) = 1
  rw [Equiv.sum_comp eσ.symm]; exact sum_baryWeights w.1
private noncomputable def openSimplexParam (hσ : σ ∈ K) (eσ : Fin (n + 1) ≃ σ)
    (w : ↥(openEuclideanSimplex n)) : K.Realization :=
  ⟨⟨openSimplexFinsupp eσ w, TauCeti.mem_standardGeometricComplex_space_iff.mpr
    ⟨openSimplexFinsupp_nonneg eσ w, openSimplexFinsupp_sum eσ w,
      TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
        ((openSimplexFinsupp_support eσ w).symm ▸ (K.isRelLowerSet_faces hσ).1)⟩⟩,
    (openSimplexFinsupp_support eσ w).symm ▸ hσ⟩
private lemma continuous_openSimplexParam (hσ : σ ∈ K) (eσ : Fin (n + 1) ≃ σ) :
    Continuous (openSimplexParam hσ eσ) := by
  classical
  have htop : σ ∈ (⊤ : AbstractSimplicialComplex α) :=
    TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (K.isRelLowerSet_faces hσ).1
  let z (w : ↥(openEuclideanSimplex n)) : AbstractSimplicialComplex.StandardSimplex σ :=
    ⟨openSimplexFinsupp eσ w, by
      rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
      exact ⟨openSimplexFinsupp_nonneg eσ w, openSimplexFinsupp_sum eσ w,
        (openSimplexFinsupp_support eσ w).le⟩⟩
  have hz_cont : Continuous z := by
    refine continuous_induced_rng.mpr (continuous_pi fun v : α ↦ ?_)
    by_cases hv : v ∈ σ
    · refine ((continuous_baryWeights (eσ.symm ⟨v, hv⟩)).comp continuous_subtype_val).congr
        fun w ↦ (openSimplexFinsupp_apply_mem eσ w ⟨v, hv⟩).symm
    · exact continuous_const.congr fun w ↦ (openSimplexFinsupp_apply_notMem eσ w hv).symm
  have hmem : ∀ w, (AbstractSimplicialComplex.faceInclusion
      (⊤ : AbstractSimplicialComplex α) ⟨σ, htop⟩ (z w)).1.support ∈ K := fun w ↦ by
    rw [AbstractSimplicialComplex.faceInclusion_val]
    exact (openSimplexFinsupp_support eσ w).symm ▸ hσ
  refine (((AbstractSimplicialComplex.continuous_faceInclusion
      (⊤ : AbstractSimplicialComplex α) ⟨σ, htop⟩).comp hz_cont).subtype_mk hmem).congr fun w ↦ ?_
  exact Subtype.ext (Subtype.ext (AbstractSimplicialComplex.faceInclusion_val ⊤ ⟨σ, htop⟩ (z w)))
private lemma injective_openSimplexParam (hσ : σ ∈ K) (eσ : Fin (n + 1) ≃ σ) :
    Function.Injective (openSimplexParam hσ eσ) :=
  fun w₁ w₂ heq ↦ Subtype.ext <| PiLp.ext fun i ↦ by
    have hcoord := congrArg (fun x : K.Realization ↦ x.1.1 (eσ i.castSucc).1) heq
    change openSimplexFinsupp eσ w₁ (eσ i.castSucc).1 =
      openSimplexFinsupp eσ w₂ (eσ i.castSucc).1 at hcoord
    rw [openSimplexFinsupp_apply_mem, openSimplexFinsupp_apply_mem, Equiv.symm_apply_apply]
      at hcoord
    simpa [baryWeights, Fin.val_castSucc, i.2] using hcoord
private lemma exists_openSimplexParam_eq_of_maximal (hσ : σ ∈ K)
    (hmax : ∀ ⦃ω : Finset α⦄, ω ∈ K → σ ⊆ ω → ω = σ) (eσ : Fin (n + 1) ≃ σ)
    {x : K.Realization} (hx : ∀ v ∈ σ, 0 < x.1.1 v) :
    ∃ w : ↥(openEuclideanSimplex n), openSimplexParam hσ eσ w = x := by
  classical
  have hsupp_eq : x.1.1.support = σ := hmax x.2 fun v hv ↦ Finsupp.mem_support_iff.mpr (hx v hv).ne'
  have hsum_σ : ∑ a : σ, x.1.1 a.1 = 1 := by
    rw [Finset.sum_coe_sort σ (fun v ↦ x.1.1 v), ← hsupp_eq]
    exact AbstractSimplicialComplex.Realization.sum_eq_one (⊤ : AbstractSimplicialComplex α) x.1
  have hsum_fin : ∑ j : Fin (n + 1), x.1.1 (eσ j).1 = 1 :=
    (Equiv.sum_comp eσ (fun a : σ ↦ x.1.1 a.1)).trans hsum_σ
  rw [Fin.sum_univ_castSucc] at hsum_fin
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n ↦ x.1.1 (eσ i.castSucc).1)
  have hw_pos : ∀ i : Fin n, 0 < w i := fun i ↦ hx (eσ i.castSucc).1 (eσ i.castSucc).2
  have hlast_pos : 0 < x.1.1 (eσ (Fin.last n)).1 := hx (eσ (Fin.last n)).1 (eσ (Fin.last n)).2
  have hw_sum_eq : ∑ i : Fin n, w i = ∑ i : Fin n, x.1.1 (eσ i.castSucc).1 := rfl
  have hw_lt : ∑ i : Fin n, w i < 1 := by linarith
  refine ⟨⟨w, hw_pos, hw_lt⟩, Subtype.ext (Subtype.ext (Finsupp.ext fun v ↦ ?_))⟩
  by_cases hv : v ∈ σ
  · change openSimplexFinsupp eσ ⟨w, hw_pos, hw_lt⟩ v = x.1.1 v
    rw [openSimplexFinsupp_apply_mem eσ ⟨w, hw_pos, hw_lt⟩ ⟨v, hv⟩]
    set j := eσ.symm ⟨v, hv⟩; have hj_eq : (eσ j).1 = v := by simp [j]
    unfold baryWeights; split_ifs with hj
    · have hcast : (⟨j.1, hj⟩ : Fin n).castSucc = j := Fin.ext rfl
      change x.1.1 (eσ (⟨j.1, hj⟩ : Fin n).castSucc).1 = x.1.1 v; rw [hcast, hj_eq]
    · have hj_last : j = Fin.last n := Fin.ext (le_antisymm (Fin.le_last j) (not_lt.mp hj))
      rw [hw_sum_eq, ← hj_eq, hj_last]; linarith
  · change openSimplexFinsupp eσ ⟨w, hw_pos, hw_lt⟩ v = x.1.1 v
    rw [openSimplexFinsupp_apply_notMem eσ _ hv, Finsupp.notMem_support_iff.mp (hsupp_eq ▸ hv)]

end OpenSimplexChart

private lemma exists_continuous_injOn_closedSimplex {β : Type*}
    (L : PreAbstractSimplicialComplex β) {τ : Finset β} {n : ℕ} (hτL : τ ∈ L) (hcard : τ.card ≤ n) :
    ∃ f : L.Realization → EuclideanSpace ℝ (Fin (n - 1)),
      Continuous f ∧ Set.InjOn f {y : L.Realization | y.1.1.support ⊆ τ} := by
  classical
  obtain ⟨v₀, hv₀⟩ := (L.isRelLowerSet_faces hτL).1; let τ' : Finset β := τ.erase v₀
  have hk_le : τ'.card ≤ n - 1 := by
    have herase := Finset.card_erase_of_mem hv₀
    have hpos : 1 ≤ τ.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩; change (τ.erase v₀).card ≤ n - 1; omega
  let eτ' : Fin τ'.card ≃ τ' := τ'.equivFin.symm
  let f₀ : L.Realization → EuclideanSpace ℝ (Fin τ'.card) :=
    fun y ↦ WithLp.toLp 2 (fun j : Fin τ'.card ↦ y.1.1 (eτ' j).1)
  have hf₀_cont : Continuous f₀ := (EuclideanSpace.equiv (Fin τ'.card) ℝ).symm.continuous.comp
    (continuous_pi fun j : Fin τ'.card ↦ continuous_realization_coord L (eτ' j).1)
  refine ⟨euclideanPadZero ∘ f₀, (continuous_euclideanPadZero τ'.card (n - 1)).comp hf₀_cont,
    fun y₁ hy₁ y₂ hy₂ hfeq ↦ ?_⟩
  have hfeq₀ := injective_euclideanPadZero hk_le hfeq
  have hcoord_τ' : ∀ b ∈ τ', y₁.1.1 b = y₂.1.1 b := fun b hb ↦ by
    simpa [f₀] using congrArg (fun v : EuclideanSpace ℝ (Fin τ'.card) ↦ v (eτ'.symm ⟨b, hb⟩)) hfeq₀
  have hsum₁ : ∑ b ∈ τ, y₁.1.1 b = 1 := by
    rw [← Finsupp.sum_of_support_subset y₁.1.1 hy₁ (fun _ r ↦ r) (fun _ _ ↦ rfl)]
    exact AbstractSimplicialComplex.Realization.sum_eq_one ⊤ y₁.1
  have hsum₂ : ∑ b ∈ τ, y₂.1.1 b = 1 := by
    rw [← Finsupp.sum_of_support_subset y₂.1.1 hy₂ (fun _ r ↦ r) (fun _ _ ↦ rfl)]
    exact AbstractSimplicialComplex.Realization.sum_eq_one ⊤ y₂.1
  rw [← Finset.add_sum_erase τ _ hv₀] at hsum₁ hsum₂
  have hsum_erase : ∑ b ∈ τ', y₁.1.1 b = ∑ b ∈ τ', y₂.1.1 b := Finset.sum_congr rfl hcoord_τ'
  have hv₀_eq : y₁.1.1 v₀ = y₂.1.1 v₀ := by linarith
  refine Subtype.ext (Subtype.ext (Finsupp.ext fun b ↦ ?_))
  by_cases hbτ : b ∈ τ
  · exact if hbv : b = v₀ then hbv ▸ hv₀_eq else hcoord_τ' b (Finset.mem_erase.mpr ⟨hbv, hbτ⟩)
  · rw [Finsupp.notMem_support_iff.mp fun h ↦ hbτ (hy₁ h),
      Finsupp.notMem_support_iff.mp fun h ↦ hbτ (hy₂ h)]
private lemma not_nonempty_realization_homeomorph_of_dimension_lt {α β : Type*}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (hlt : L.dimension < K.dimension)
    (φ : K.Realization ≃ₜ L.Realization) : False := by
  classical
  have hK_lt_top : K.dimension < ⊤ :=
    dimension_lt_top_of_finite_vertices (V := hK.toFinset.biUnion id) fun σ hσ ↦
      Finset.subset_biUnion_of_mem id (hK.mem_toFinset.mpr hσ)
  have hL_lt_top : L.dimension < ⊤ := hlt.trans hK_lt_top
  have hK_ne_bot : K.dimension ≠ ⊥ := (bot_le.trans_lt hlt).ne'
  obtain ⟨dK, hdK⟩ := WithBot.ne_bot_iff_exists.mp hK_ne_bot
  have hdK_ne_top : dK ≠ ⊤ := by intro htop; rw [← hdK, htop] at hK_lt_top; simp at hK_lt_top
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hdK_ne_top
  have hK_dim : K.dimension = (n : WithBot ℕ∞) := hdK.symm
  rcases eq_or_ne L ⊥ with rfl | hL_ne_bot
  · obtain ⟨v, hv⟩ := vertices_nonempty_iff.mpr (dimension_eq_bot_iff.not.mp hK_ne_bot)
    exact (φ ⟨AbstractSimplicialComplex.vertex ⊤ v, by
      rw [AbstractSimplicialComplex.support_vertex]; exact hv⟩).2
  · obtain ⟨dL, hdL⟩ := WithBot.ne_bot_iff_exists.mp (dimension_eq_bot_iff.not.mpr hL_ne_bot)
    have hdL_ne_top : dL ≠ ⊤ := by intro htop; rw [← hdL, htop] at hL_lt_top; simp at hL_lt_top
    obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hdL_ne_top
    have hmn : m < n :=
      ENat.natCast_lt_natCast.mp (WithBot.coe_lt_coe.mp (by rwa [← hdL, ← hdK] at hlt))
    have hL_card : ∀ τ ∈ L, τ.card ≤ n := fun τ hτ ↦ by
      have hsub : τ.card - 1 ≤ m := ENat.natCast_le_natCast.mp
        (WithBot.coe_le_coe.mp (hdL.symm ▸ le_dimension hτ)); omega
    obtain ⟨σ, hσK, hσcard⟩ := exists_face_card_eq_of_dimension_eq hK_dim
    have hσmax : ∀ ⦃ω : Finset α⦄, ω ∈ K → σ ⊆ ω → ω = σ := fun ω hω hσω ↦ by
      have hsub : ω.card - 1 ≤ n := ENat.natCast_le_natCast.mp
        (WithBot.coe_le_coe.mp (hdK.symm ▸ le_dimension hω))
      exact (Finset.eq_of_subset_of_card_le hσω (by omega)).symm
    let eσ : Fin (n + 1) ≃ σ := (σ.equivFin.trans (finCongr hσcard)).symm
    let Uσ : Set K.Realization := {x : K.Realization | ∀ v ∈ σ, 0 < x.1.1 v}
    have hUσ_open : IsOpen Uσ := by
      have heq : Uσ = ⋂ v ∈ σ, {x : K.Realization | 0 < x.1.1 v} := by ext x; simp [Uσ]
      rw [heq]; exact σ.finite_toSet.isOpen_biInter fun v _ ↦
        isOpen_lt continuous_const (continuous_realization_coord K v)
    let V : Set L.Realization := φ '' Uσ
    have hV_ne : V.Nonempty := by
      obtain ⟨w₀, hw₀⟩ := nonempty_openEuclideanSimplex n
      refine ⟨φ (openSimplexParam hσK eσ ⟨w₀, hw₀⟩), openSimplexParam hσK eσ ⟨w₀, hw₀⟩,
        fun v hv ↦ ?_, rfl⟩
      change 0 < openSimplexFinsupp eσ ⟨w₀, hw₀⟩ v
      rw [openSimplexFinsupp_apply_mem eσ ⟨w₀, hw₀⟩ ⟨v, hv⟩]; exact baryWeights_pos hw₀ _
    let C : Finset β → Set L.Realization := fun τ ↦ {y : L.Realization | y.1.1.support ⊆ τ}
    have hC_closed : ∀ τ ∈ hL.toFinset, IsClosed (C τ) := fun τ _ ↦ by
      have heq : C τ = ⋂ (b : β) (_ : b ∉ τ), {y : L.Realization | y.1.1 b = 0} := by
        ext y
        simp only [C, Set.mem_ofPred_eq, Finset.subset_iff, Finsupp.mem_support_iff, Set.mem_iInter]
        exact ⟨fun h b hb ↦ by_contra fun hne ↦ hb (h hne),
          fun h b hne ↦ by_contra fun hb ↦ hne (h b hb)⟩
      rw [heq]; exact isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_realization_coord L b) continuous_const
    obtain ⟨τ, hτ_fin, W, hW_open, hW_ne, hWV, hWCτ⟩ :=
      exists_nonempty_isOpen_subset_of_biUnion_isClosed (φ.isOpenMap Uσ hUσ_open) hV_ne
        hL.toFinset hC_closed fun y _ ↦
          Set.mem_iUnion₂.mpr ⟨y.1.1.support, hL.mem_toFinset.mpr y.2, Finset.Subset.rfl⟩
    obtain ⟨fτ, hfτ_cont, hfτ_injOn⟩ :=
      exists_continuous_injOn_closedSimplex L (hL.mem_toFinset.mp hτ_fin)
        (hL_card τ (hL.mem_toFinset.mp hτ_fin))
    let ψ : ↥(openEuclideanSimplex n) → L.Realization := φ ∘ openSimplexParam hσK eσ
    have hψ_cont : Continuous ψ := φ.continuous.comp (continuous_openSimplexParam hσK eσ)
    have hψ_inj : Function.Injective ψ := φ.injective.comp (injective_openSimplexParam hσK eσ)
    let U₀ : Set ↥(openEuclideanSimplex n) := ψ ⁻¹' W
    have hU₀_ne : U₀.Nonempty := by
      obtain ⟨y₀, hy₀W⟩ := hW_ne; obtain ⟨x₀, hx₀Uσ, rfl⟩ := hWV hy₀W
      obtain ⟨w₀, rfl⟩ := exists_openSimplexParam_eq_of_maximal hσK hσmax eσ hx₀Uσ
      exact ⟨w₀, hy₀W⟩
    let U : Set (EuclideanSpace ℝ (Fin n)) := (Subtype.val : ↥(openEuclideanSimplex n) → _) '' U₀
    have hU_open : IsOpen U :=
      (isOpen_openEuclideanSimplex n).isOpenMap_subtype_val U₀ (hW_open.preimage hψ_cont)
    have hU_sub : ∀ u : ↥U, u.1 ∈ openEuclideanSimplex n := by rintro ⟨_, w, _, rfl⟩; exact w.2
    have hU_mem_Cτ : ∀ u : ↥U, ψ ⟨u.1, hU_sub u⟩ ∈ C τ := by
      rintro ⟨_, w, hwU₀, rfl⟩; exact hWCτ hwU₀
    exact ChartedSpace.not_injective_of_continuous_subtype_of_lt
      (by omega : n - 1 < n) hU_open (hU₀_ne.image Subtype.val)
      (hfτ_cont.comp (hψ_cont.comp (continuous_subtype_val.subtype_mk hU_sub)))
      fun u₁ u₂ hgeq ↦ Subtype.ext <| congrArg (Subtype.val : ↥(openEuclideanSimplex n) → _) <|
        hψ_inj (hfτ_injOn (hU_mem_Cτ u₁) (hU_mem_Cτ u₂) hgeq)

/-- **Topological dimension invariance of finite simplicial realizations**: if `K` and `L` have
finitely many faces and `K.dimension ≠ L.dimension`, then `K.Realization` and `L.Realization` are
not homeomorphic. -/
theorem isEmpty_realization_homeomorph_of_dimension_ne {α β : Type*}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (hne : K.dimension ≠ L.dimension) :
    IsEmpty (K.Realization ≃ₜ L.Realization) :=
  ⟨fun φ ↦ (lt_or_gt_of_ne hne).elim
    (fun hlt ↦ not_nonempty_realization_homeomorph_of_dimension_lt hL hK hlt φ.symm)
    (fun hgt ↦ not_nonempty_realization_homeomorph_of_dimension_lt hK hL hgt φ)⟩

/-- Homeomorphic finite simplicial precomplex realizations have equal combinatorial dimension. -/
theorem dimension_eq_of_realization_homeomorph {α β : Type*}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (φ : K.Realization ≃ₜ L.Realization) :
    K.dimension = L.dimension :=
  by_contra fun hne ↦ (isEmpty_realization_homeomorph_of_dimension_ne hK hL hne).false φ

end DimensionInvariance
end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex
section DimensionInvariance

/-- **Topological dimension invariance of finite abstract simplicial realizations**: if `K` and `L`
have finitely many faces and `K.dimension ≠ L.dimension`, then `K.Realization` and `L.Realization`
are not homeomorphic. -/
theorem isEmpty_realization_homeomorph_of_dimension_ne {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (hne : K.dimension ≠ L.dimension) :
    IsEmpty (K.Realization ≃ₜ L.Realization) :=
  ⟨fun φ ↦ (PreAbstractSimplicialComplex.isEmpty_realization_homeomorph_of_dimension_ne hK hL
    (by simpa only [dimension_toPreAbstractSimplicialComplex] using hne)).false
      ((PreAbstractSimplicialComplex.Realization.homeomorphAbstract K).trans
        (φ.trans (PreAbstractSimplicialComplex.Realization.homeomorphAbstract L).symm))⟩

/-- Homeomorphic finite abstract simplicial realizations have equal combinatorial dimension. -/
theorem dimension_eq_of_realization_homeomorph {α β : Type*}
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (φ : K.Realization ≃ₜ L.Realization) :
    K.dimension = L.dimension :=
  by_contra fun hne ↦ (isEmpty_realization_homeomorph_of_dimension_ne hK hL hne).false φ

end DimensionInvariance
end AbstractSimplicialComplex
