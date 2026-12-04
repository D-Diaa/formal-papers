module

public import PaperLib.ModelTheory.BackAndForth.Fraisse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic

/-!
# Extension Property for Partial Automorphisms (EPPA) and Coherent EPPA

This module develops the general first-order theory of the Extension Property for Partial
Automorphisms (EPPA, also known as the Hrushovski property) and coherent EPPA across arbitrary
languages and universes, together with the coherentisation criterion and constructions in Lean with
standard axioms for
finite pure sets and finite simple graphs:

1. **EPPA-Witnesses, Coherent EPPA-Witnesses, and Amalgamation**:
   - Extension of a partial automorphism `p : A ≃ₚ[L] A` along an embedding `ι : A ↪[L] B` by an
     automorphism `g : B ≃[L] B` (`FirstOrder.Language.PartialEquiv.IsExtendedBy`),
     EPPA-witnesses (`FirstOrder.Language.IsEPPAWitness`), coherent extension maps
     (`FirstOrder.Language.IsCoherentEPPAMap`), and coherent EPPA-witnesses
     (`FirstOrder.Language.IsCoherentEPPAWitness`).
   - Class-level properties `FirstOrder.Language.HasEPPA` and `FirstOrder.Language.HasCoherentEPPA`,
     isomorphism transfer along equivalences of source and target structures, and the general
     implication that joint embedding plus EPPA yields the amalgamation property
     (`FirstOrder.Language.Amalgamation.of_jointEmbedding_hasEPPA`).
2. **The Coherentisation Criterion**:
   - If `ι : A ↪[L] B` is an EPPA-witness such that the automorphism group of every substructure
     `D : L.Substructure A` extends homomorphically to `B ≃[L] B`, then `ι` is a coherent
     EPPA-witness (`FirstOrder.Language.isCoherentEPPAWitness_of_substructure_hom`).
3. **Coherent EPPA for Finite Pure Sets and Finite Simple Graphs**:
   - Every finite structure in `FirstOrder.Language.empty` is a coherent EPPA-witness for itself
     (`FirstOrder.Language.empty.isCoherentEPPAWitness_refl`), yielding
     `FirstOrder.Language.empty.hasCoherentEPPA_finite` and
     `FirstOrder.Language.empty.hasEPPA_finite`.
   - For any vertex type `V`, the Hodkinson–Otto valuation graph `SimpleGraph.valuationGraph V` on
     `V × (V → ZMod 2)` with explicit automorphism action `SimpleGraph.valuationGraphAut` yields a
     canonical coherent EPPA-witness for every finite simple graph, establishing
     `FirstOrder.Language.graph.hasCoherentEPPA_finite_simpleGraph` and
     `FirstOrder.Language.graph.hasEPPA_finite_simpleGraph`.
4. **Non-Vacuity and Negative Witness**:
   - The age of the nontrivial three-vertex path graph $P_3$ (`FirstOrder.Language.PathThreeVertex`)
     satisfies the joint embedding property but fails amalgamation, hence fails both EPPA
     (`FirstOrder.Language.not_hasEPPA_age_pathThreeVertex`) and coherent EPPA
     (`FirstOrder.Language.not_hasCoherentEPPA_age_pathThreeVertex`).

## Main declarations

- `FirstOrder.Language.PartialEquiv.IsExtendedBy`
- `FirstOrder.Language.IsEPPAWitness`
- `FirstOrder.Language.IsCoherentEPPAMap`
- `FirstOrder.Language.IsCoherentEPPAWitness`
- `FirstOrder.Language.HasEPPA`
- `FirstOrder.Language.HasCoherentEPPA`
- `FirstOrder.Language.Amalgamation.of_jointEmbedding_hasEPPA`
- `FirstOrder.Language.isCoherentEPPAWitness_of_substructure_hom`
- `FirstOrder.Language.empty.isCoherentEPPAWitness_refl`
- `FirstOrder.Language.empty.hasCoherentEPPA_finite`
- `FirstOrder.Language.empty.hasEPPA_finite`
- `SimpleGraph.valuationGraph`
- `SimpleGraph.valuationGraphAut`
- `SimpleGraph.valuationGraphAut_trans`
- `FirstOrder.Language.graph.exists_isCoherentEPPAWitness_valuationGraph`
- `FirstOrder.Language.graph.hasCoherentEPPA_finite_simpleGraph`
- `FirstOrder.Language.graph.hasEPPA_finite_simpleGraph`
- `FirstOrder.Language.not_hasEPPA_age_pathThreeVertex`
- `FirstOrder.Language.not_hasCoherentEPPA_age_pathThreeVertex`
-/

@[expose] public section

universe u v w w'

open FirstOrder CategoryTheory

namespace FirstOrder.Language

open Structure Substructure

/-! ### EPPA-Witnesses, Coherent EPPA-Witnesses, and Amalgamation -/

section CoreDefinitions

variable {L : Language.{u, v}} {A : Type w} {B : Type w'}
variable [L.Structure A] [L.Structure B]

/-- A partial automorphism `p : A ≃ₚ[L] A` is extended along an embedding `ι : A ↪[L] B` by an
automorphism `g : B ≃[L] B` if `g (ι x) = ι (p.toEquiv x)` for every `x : p.dom`. -/
def PartialEquiv.IsExtendedBy (p : A ≃ₚ[L] A) (ι : A ↪[L] B) (g : B ≃[L] B) : Prop :=
  ∀ x : p.dom, g (ι x) = ι (p.toEquiv x)

theorem PartialEquiv.isExtendedBy_def (p : A ≃ₚ[L] A) (ι : A ↪[L] B) (g : B ≃[L] B) :
    p.IsExtendedBy ι g ↔ ∀ x : p.dom, g (ι x) = ι (p.toEquiv x) :=
  Iff.rfl

@[simp, grind =]
theorem PartialEquiv.isExtendedBy_iff (p : A ≃ₚ[L] A) (ι : A ↪[L] B) (g : B ≃[L] B) :
    p.IsExtendedBy ι g ↔ ∀ x : p.dom, g (ι x) = ι (p.toEquiv x) :=
  Iff.rfl

/-- An `L`-embedding `ι : A ↪[L] B` is an EPPA-witness if every partial automorphism of `A` extends
along `ι` to an automorphism of `B`. -/
def IsEPPAWitness (ι : A ↪[L] B) : Prop :=
  ∀ p : A ≃ₚ[L] A, ∃ g : B ≃[L] B, p.IsExtendedBy ι g

theorem isEPPAWitness_def (ι : A ↪[L] B) :
    IsEPPAWitness ι ↔ ∀ p : A ≃ₚ[L] A, ∃ g : B ≃[L] B, p.IsExtendedBy ι g :=
  Iff.rfl

@[simp, grind =]
theorem isEPPAWitness_iff (ι : A ↪[L] B) :
    IsEPPAWitness ι ↔ ∀ p : A ≃ₚ[L] A, ∃ g : B ≃[L] B, p.IsExtendedBy ι g :=
  Iff.rfl

/-- A map `Φ : (A ≃ₚ[L] A) → (B ≃[L] B)` is a coherent EPPA map for `ι : A ↪[L] B` if each `Φ p`
extends `p` along `ι` and `Φ` respects composition whenever `p.cod = q.dom`. -/
def IsCoherentEPPAMap (ι : A ↪[L] B) (Φ : (A ≃ₚ[L] A) → (B ≃[L] B)) : Prop :=
  (∀ p : A ≃ₚ[L] A, p.IsExtendedBy ι (Φ p)) ∧
    ∀ (p q : A ≃ₚ[L] A) (h : p.cod = q.dom), Φ (q.comp p h.le) = (Φ q).comp (Φ p)

theorem isCoherentEPPAMap_def (ι : A ↪[L] B) (Φ : (A ≃ₚ[L] A) → (B ≃[L] B)) :
    IsCoherentEPPAMap ι Φ ↔
      (∀ p : A ≃ₚ[L] A, p.IsExtendedBy ι (Φ p)) ∧
        ∀ (p q : A ≃ₚ[L] A) (h : p.cod = q.dom), Φ (q.comp p h.le) = (Φ q).comp (Φ p) :=
  Iff.rfl

@[simp, grind =]
theorem isCoherentEPPAMap_iff (ι : A ↪[L] B) (Φ : (A ≃ₚ[L] A) → (B ≃[L] B)) :
    IsCoherentEPPAMap ι Φ ↔
      (∀ p : A ≃ₚ[L] A, p.IsExtendedBy ι (Φ p)) ∧
        ∀ (p q : A ≃ₚ[L] A) (h : p.cod = q.dom), Φ (q.comp p h.le) = (Φ q).comp (Φ p) :=
  Iff.rfl

/-- An `L`-embedding `ι : A ↪[L] B` is a coherent EPPA-witness if it admits a coherent EPPA map
`(A ≃ₚ[L] A) → (B ≃[L] B)`. -/
def IsCoherentEPPAWitness (ι : A ↪[L] B) : Prop :=
  ∃ Φ : (A ≃ₚ[L] A) → (B ≃[L] B), IsCoherentEPPAMap ι Φ

theorem isCoherentEPPAWitness_def (ι : A ↪[L] B) :
    IsCoherentEPPAWitness ι ↔ ∃ Φ : (A ≃ₚ[L] A) → (B ≃[L] B), IsCoherentEPPAMap ι Φ :=
  Iff.rfl

@[simp, grind =]
theorem isCoherentEPPAWitness_iff (ι : A ↪[L] B) :
    IsCoherentEPPAWitness ι ↔ ∃ Φ : (A ≃ₚ[L] A) → (B ≃[L] B), IsCoherentEPPAMap ι Φ :=
  Iff.rfl

/-- Every coherent EPPA-witness is an EPPA-witness. -/
theorem IsCoherentEPPAWitness.isEPPAWitness {ι : A ↪[L] B} (h : IsCoherentEPPAWitness ι) :
    IsEPPAWitness ι := by
  obtain ⟨Φ, hΦ_ext, -⟩ := h
  exact fun p ↦ ⟨Φ p, hΦ_ext p⟩

end CoreDefinitions

section ClassProperties

variable {L : Language.{u, v}}

/-- A class `K` of `L`-structures has the Extension Property for Partial Automorphisms (EPPA) if
every `A ∈ K` embeds into some `B ∈ K` via an EPPA-witness. -/
def HasEPPA (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ A ∈ K, ∃ B ∈ K, ∃ ι : A ↪[L] B, IsEPPAWitness ι

theorem hasEPPA_def (K : Set (Bundled.{w} L.Structure)) :
    HasEPPA K ↔ ∀ A ∈ K, ∃ B ∈ K, ∃ ι : A ↪[L] B, IsEPPAWitness ι :=
  Iff.rfl

@[simp, grind =]
theorem hasEPPA_iff (K : Set (Bundled.{w} L.Structure)) :
    HasEPPA K ↔ ∀ A ∈ K, ∃ B ∈ K, ∃ ι : A ↪[L] B, IsEPPAWitness ι :=
  Iff.rfl

/-- A class `K` of `L`-structures has coherent EPPA if every `A ∈ K` embeds into some `B ∈ K` via a
coherent EPPA-witness. -/
def HasCoherentEPPA (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ A ∈ K, ∃ B ∈ K, ∃ ι : A ↪[L] B, IsCoherentEPPAWitness ι

theorem hasCoherentEPPA_def (K : Set (Bundled.{w} L.Structure)) :
    HasCoherentEPPA K ↔ ∀ A ∈ K, ∃ B ∈ K, ∃ ι : A ↪[L] B, IsCoherentEPPAWitness ι :=
  Iff.rfl

@[simp, grind =]
theorem hasCoherentEPPA_iff (K : Set (Bundled.{w} L.Structure)) :
    HasCoherentEPPA K ↔ ∀ A ∈ K, ∃ B ∈ K, ∃ ι : A ↪[L] B, IsCoherentEPPAWitness ι :=
  Iff.rfl

/-- Coherent EPPA implies EPPA for any class of `L`-structures. -/
theorem HasCoherentEPPA.hasEPPA {K : Set (Bundled.{w} L.Structure)} (h : HasCoherentEPPA K) :
    HasEPPA K := by
  intro A hA
  obtain ⟨B, hB, ι, hι⟩ := h A hA
  exact ⟨B, hB, ι, hι.isEPPAWitness⟩

end ClassProperties

section EquivTransfer

variable {L : Language.{u, v}}
variable {A A' : Type w} {B B' : Type w'}
variable [L.Structure A] [L.Structure A'] [L.Structure B] [L.Structure B']

private def equivSubstructureMap (e : A' ≃[L] A) (S : L.Substructure A') :
    S ≃[L] S.map e.toHom where
  toFun x := ⟨e x, x, x.2, rfl⟩
  invFun y := ⟨e.symm y, by
    obtain ⟨x, hx, hxy⟩ := y.2
    have h1 : e.symm y = x := by
      rw [← hxy]
      exact e.symm_apply_apply x
    rwa [h1]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_fun' f xs := Subtype.ext (e.map_fun f fun i ↦ (xs i : A'))
  map_rel' r xs := e.map_rel r fun i ↦ (xs i : A')

private def partialEquivConj (e : A' ≃[L] A) (p : A' ≃ₚ[L] A') : A ≃ₚ[L] A where
  dom := p.dom.map e.toHom
  cod := p.cod.map e.toHom
  toEquiv :=
    (equivSubstructureMap e p.cod).comp (p.toEquiv.comp (equivSubstructureMap e p.dom).symm)

private lemma partialEquivConj_comp (e : A' ≃[L] A) (p q : A' ≃ₚ[L] A') (h : p.cod = q.dom) :
    partialEquivConj e (q.comp p h.le) =
      (partialEquivConj e q).comp (partialEquivConj e p)
        (show (partialEquivConj e p).cod = (partialEquivConj e q).dom by
          change p.cod.map e.toHom = q.dom.map e.toHom
          rw [h]).le := by
  have hcod_eq : (partialEquivConj e p).cod = (partialEquivConj e q).dom := by
    change p.cod.map e.toHom = q.dom.map e.toHom
    rw [h]
  have hdom : (partialEquivConj e (q.comp p h.le)).dom =
      ((partialEquivConj e q).comp (partialEquivConj e p) hcod_eq.le).dom := by
    rw [PartialEquiv.dom_comp]
    change (q.comp p h.le).dom.map e.toHom = p.dom.map e.toHom
    rw [PartialEquiv.dom_comp]
  apply PartialEquiv.ext hdom
  intro y hy
  have hy_p : y ∈ p.dom.map e.toHom := by
    have hdom' : (q.comp p h.le).dom.map e.toHom = p.dom.map e.toHom := by
      rw [PartialEquiv.dom_comp]
    exact hdom' ▸ hy
  obtain ⟨x, hx, rfl⟩ := hy_p
  change e ((q.comp p h.le).toEquiv
      ((equivSubstructureMap e (q.comp p h.le).dom).symm ⟨e.toHom x, hy⟩)) =
    (((partialEquivConj e q).comp (partialEquivConj e p) hcod_eq.le).toEquiv
      ⟨e.toHom x, hdom ▸ hy⟩ : A)
  rw [PartialEquiv.comp_apply]
  have h1 : (equivSubstructureMap e (q.comp p h.le).dom).symm ⟨e.toHom x, hy⟩ =
      ⟨x, (PartialEquiv.dom_comp q p h.le).symm ▸ hx⟩ :=
    Subtype.ext (e.symm_apply_apply x)
  rw [h1, PartialEquiv.comp_apply]
  have h2 : (Substructure.inclusion
      (PartialEquiv.dom_comp (partialEquivConj e q) (partialEquivConj e p) hcod_eq.le).le
      ⟨e.toHom x, hdom ▸ hy⟩) = ⟨e x, x, hx, rfl⟩ := rfl
  rw [h2]
  have h3 : ((partialEquivConj e p).toEquiv ⟨e x, x, hx, rfl⟩ : A) = e (p.toEquiv ⟨x, hx⟩) := by
    change e (p.toEquiv ((equivSubstructureMap e p.dom).symm ⟨e x, x, hx, rfl⟩)) = _
    have hsymm : (equivSubstructureMap e p.dom).symm ⟨e x, x, hx, rfl⟩ = ⟨x, hx⟩ :=
      Subtype.ext (e.symm_apply_apply x)
    rw [hsymm]
  change e (q.toEquiv ⟨p.toEquiv ⟨x, hx⟩, _⟩) =
    e (q.toEquiv ((equivSubstructureMap e q.dom).symm ⟨_, _⟩))
  congr 1
  refine congrArg (fun z : q.dom ↦ (q.toEquiv z : A')) (Subtype.ext ?_)
  change (p.toEquiv ⟨x, hx⟩ : A') =
    e.symm ((partialEquivConj e p).toEquiv ⟨e x, x, hx, rfl⟩)
  rw [h3, e.symm_apply_apply]

/-- Post-composing an EPPA-witness with an `L`-isomorphism on the target preserves `IsEPPAWitness`.
-/
theorem IsEPPAWitness.comp_equiv_left {ι : A ↪[L] B} (hι : IsEPPAWitness ι) (e : B ≃[L] B') :
    IsEPPAWitness (e.toEmbedding.comp ι) := by
  intro p
  obtain ⟨g, hg⟩ := hι p
  refine ⟨e.comp (g.comp e.symm), fun x ↦ ?_⟩
  simp [hg x]

/-- Pre-composing an EPPA-witness with an `L`-isomorphism on the source preserves `IsEPPAWitness`.
-/
theorem IsEPPAWitness.comp_equiv_right {ι : A ↪[L] B} (hι : IsEPPAWitness ι) (e : A' ≃[L] A) :
    IsEPPAWitness (ι.comp e.toEmbedding) := by
  intro p
  obtain ⟨g, hg⟩ := hι (partialEquivConj e p)
  refine ⟨g, fun x ↦ ?_⟩
  have hx : e x ∈ (partialEquivConj e p).dom := ⟨x, x.2, rfl⟩
  have hgx := hg ⟨e x, hx⟩
  have hsymm : (equivSubstructureMap e p.dom).symm ⟨e x, hx⟩ = x :=
    Subtype.ext (e.symm_apply_apply x)
  have hval : ((partialEquivConj e p).toEquiv ⟨e x, hx⟩ : A) = e (p.toEquiv x) := by
    change e (p.toEquiv ((equivSubstructureMap e p.dom).symm ⟨e x, hx⟩)) = e (p.toEquiv x)
    rw [hsymm]
  simpa [hval] using hgx

/-- Post-composing a coherent EPPA-witness with an `L`-isomorphism on the target preserves
`IsCoherentEPPAWitness`. -/
theorem IsCoherentEPPAWitness.comp_equiv_left {ι : A ↪[L] B} (hι : IsCoherentEPPAWitness ι)
    (e : B ≃[L] B') : IsCoherentEPPAWitness (e.toEmbedding.comp ι) := by
  obtain ⟨Φ, hΦ_ext, hΦ_comp⟩ := hι
  refine ⟨fun p ↦ e.comp ((Φ p).comp e.symm), fun p x ↦ ?_, fun p q h ↦ ?_⟩
  · simp [hΦ_ext p x]
  · ext y
    simp [hΦ_comp p q h]

/-- Pre-composing a coherent EPPA-witness with an `L`-isomorphism on the source preserves
`IsCoherentEPPAWitness`. -/
theorem IsCoherentEPPAWitness.comp_equiv_right {ι : A ↪[L] B} (hι : IsCoherentEPPAWitness ι)
    (e : A' ≃[L] A) : IsCoherentEPPAWitness (ι.comp e.toEmbedding) := by
  obtain ⟨Φ, hΦ_ext, hΦ_comp⟩ := hι
  refine ⟨fun p ↦ Φ (partialEquivConj e p), fun p x ↦ ?_, fun p q h ↦ ?_⟩
  · have hx : e x ∈ (partialEquivConj e p).dom := ⟨x, x.2, rfl⟩
    have hgx := hΦ_ext (partialEquivConj e p) ⟨e x, hx⟩
    have hsymm : (equivSubstructureMap e p.dom).symm ⟨e x, hx⟩ = x :=
      Subtype.ext (e.symm_apply_apply x)
    have hval : ((partialEquivConj e p).toEquiv ⟨e x, hx⟩ : A) = e (p.toEquiv x) := by
      change e (p.toEquiv ((equivSubstructureMap e p.dom).symm ⟨e x, hx⟩)) = e (p.toEquiv x)
      rw [hsymm]
    simpa [hval] using hgx
  · dsimp only
    rw [partialEquivConj_comp e p q h]
    exact hΦ_comp (partialEquivConj e p) (partialEquivConj e q)
      (by change p.cod.map e.toHom = q.dom.map e.toHom; rw [h])

end EquivTransfer

section AmalgamationFromEPPA

variable {L : Language.{u, v}}

/-- Any class of `L`-structures satisfying both the joint embedding property and EPPA satisfies the
amalgamation property. -/
theorem Amalgamation.of_jointEmbedding_hasEPPA {K : Set (Bundled.{w} L.Structure)}
    (hJEP : JointEmbedding K) (hEPPA : HasEPPA K) : Amalgamation K := by
  intro M N P MN MP _ hN hP
  obtain ⟨A, hA, ⟨NA⟩, ⟨PA⟩⟩ := hJEP N hN P hP
  obtain ⟨B, hB, ι, hι⟩ := hEPPA A hA
  let eN : M ↪[L] A := NA.comp MN
  let eP : M ↪[L] A := PA.comp MP
  let p : A ≃ₚ[L] A :=
    { dom := eN.toHom.range
      cod := eP.toHom.range
      toEquiv := eP.equivRange.comp eN.equivRange.symm }
  obtain ⟨g, hg⟩ := hι p
  refine ⟨B, g.toEmbedding.comp (ι.comp NA), ι.comp PA, hB, ?_⟩
  ext m
  have hm : eN m ∈ p.dom := ⟨m, rfl⟩
  have hgm : g (ι (eN m)) = ι (p.toEquiv ⟨eN m, hm⟩) := hg ⟨eN m, hm⟩
  have hsymm : eN.equivRange.symm ⟨eN m, hm⟩ = m := eN.equivRange.symm_apply_apply m
  have hval : (p.toEquiv ⟨eN m, hm⟩ : A) = eP m := by
    change (eP.equivRange (eN.equivRange.symm ⟨eN m, hm⟩) : A) = eP m
    rw [hsymm]
    rfl
  change g (ι (eN m)) = ι (eP m)
  rw [hgm, hval]

end AmalgamationFromEPPA

/-! ### The Coherentisation Criterion -/

section Coherentisation

variable {L : Language.{u, v}} {A : Type w} {B : Type w'}
variable [L.Structure A] [L.Structure B]

private def subEquivSetoid : Setoid (L.Substructure A) where
  r D E := Nonempty (D ≃[L] E)
  iseqv :=
    { refl := fun D ↦ ⟨Equiv.refl L D⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₂.comp e₁⟩ }

private lemma subEquiv_quotient_sound {D E : L.Substructure A} (e : D ≃[L] E) :
    @Quotient.mk _ (subEquivSetoid (L := L) (A := A)) D =
      @Quotient.mk _ (subEquivSetoid (L := L) (A := A)) E :=
  @Quotient.sound _ (subEquivSetoid (L := L) (A := A)) D E ⟨e⟩

/-- **Coherentisation criterion**: if `ι : A ↪[L] B` is an EPPA-witness and the automorphism group
of every substructure `D : L.Substructure A` extends homomorphically along `ι` to `B ≃[L] B`, then
`ι` is a coherent EPPA-witness. -/
theorem isCoherentEPPAWitness_of_substructure_hom {ι : A ↪[L] B} (hEPPA : IsEPPAWitness ι)
    (hHom : ∀ D : L.Substructure A,
      ∃ ρ : (D ≃[L] D) → (B ≃[L] B),
        (∀ σ τ : D ≃[L] D, ρ (σ.comp τ) = (ρ σ).comp (ρ τ)) ∧
          ∀ (σ : D ≃[L] D) (x : D), ρ σ (ι x) = ι (σ x)) :
    IsCoherentEPPAWitness ι := by
  let s : Setoid (L.Substructure A) := subEquivSetoid (L := L) (A := A)
  let Q := Quotient s
  let D₀ : Q → L.Substructure A := Quotient.out
  have hu_ex : ∀ E : L.Substructure A, Nonempty (D₀ (Quotient.mk s E) ≃[L] E) :=
    fun E ↦ Quotient.exact (Quotient.out_eq (Quotient.mk s E))
  let u : ∀ E : L.Substructure A, D₀ (Quotient.mk s E) ≃[L] E := fun E ↦ (hu_ex E).some
  let pRep : L.Substructure A → A ≃ₚ[L] A := fun E ↦ ⟨D₀ (Quotient.mk s E), E, u E⟩
  have hβ_ex : ∀ E : L.Substructure A, ∃ β : B ≃[L] B, (pRep E).IsExtendedBy ι β :=
    fun E ↦ hEPPA (pRep E)
  let β : L.Substructure A → (B ≃[L] B) := fun E ↦ (hβ_ex E).choose
  have hβ_ext : ∀ (E : L.Substructure A) (x : D₀ (Quotient.mk s E)),
      β E (ι x) = ι (u E x) := fun E ↦ (hβ_ex E).choose_spec
  let ρ : ∀ D : L.Substructure A, (D ≃[L] D) → (B ≃[L] B) := fun D ↦ (hHom D).choose
  have hρ_comp : ∀ (D : L.Substructure A) (σ τ : D ≃[L] D),
      ρ D (σ.comp τ) = (ρ D σ).comp (ρ D τ) := fun D ↦ (hHom D).choose_spec.1
  have hρ_ext : ∀ (D : L.Substructure A) (σ : D ≃[L] D) (x : D),
      ρ D σ (ι x) = ι (σ x) := fun D ↦ (hHom D).choose_spec.2
  let uAt : ∀ {c : Q} {E : L.Substructure A}, c = Quotient.mk s E → (D₀ c ≃[L] E) :=
    fun {c E} h ↦ h ▸ u E
  let Φ : (A ≃ₚ[L] A) → (B ≃[L] B) := fun p ↦
    let hcod : Quotient.mk s p.dom = Quotient.mk s p.cod := subEquiv_quotient_sound p.toEquiv
    let σ : D₀ (Quotient.mk s p.dom) ≃[L] D₀ (Quotient.mk s p.dom) :=
      (uAt hcod).symm.comp (p.toEquiv.comp (u p.dom))
    (β p.cod).comp ((ρ (D₀ (Quotient.mk s p.dom)) σ).comp (β p.dom).symm)
  have huAt_β : ∀ {c : Q} {E : L.Substructure A} (h : c = Quotient.mk s E) (z : D₀ c),
      β E (ι z) = ι (uAt h z) := by
    intro c E h z
    subst h
    exact hβ_ext E z
  refine ⟨Φ, ?_, ?_⟩
  · intro p x
    let hcod : Quotient.mk s p.dom = Quotient.mk s p.cod := subEquiv_quotient_sound p.toEquiv
    let z : D₀ (Quotient.mk s p.dom) := (u p.dom).symm x
    have hz : ι x = β p.dom (ι z) := by
      rw [hβ_ext p.dom z]
      exact congrArg (fun y : p.dom ↦ ι y) ((u p.dom).apply_symm_apply x).symm
    have h1 : (β p.dom).symm (ι x) = ι z := by
      rw [hz, Equiv.symm_apply_apply]
    let σ : D₀ (Quotient.mk s p.dom) ≃[L] D₀ (Quotient.mk s p.dom) :=
      (uAt hcod).symm.comp (p.toEquiv.comp (u p.dom))
    change β p.cod (ρ (D₀ (Quotient.mk s p.dom)) σ ((β p.dom).symm (ι x))) = ι (p.toEquiv x)
    rw [h1, hρ_ext (D₀ (Quotient.mk s p.dom)) σ z, huAt_β hcod (σ z)]
    have hσz : uAt hcod (σ z) = p.toEquiv x := by
      change uAt hcod ((uAt hcod).symm (p.toEquiv (u p.dom ((u p.dom).symm x)))) = p.toEquiv x
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hσz]
  · intro p q hpq
    let r : A ≃ₚ[L] A := q.comp p hpq.le
    have hdom_r : r.dom = p.dom := PartialEquiv.dom_comp q p hpq.le
    have hcod_r : r.cod = q.cod := PartialEquiv.cod_comp_of_eq q p hpq.le hpq
    have hcomp_inner :
        ∀ (D F : L.Substructure A) (hD : D = p.dom) (hF : F = q.cod)
          (e_r : D ≃[L] F)
          (hval : ∀ x : D,
            (e_r x : A) =
              (q.toEquiv (Substructure.inclusion hpq.le
                (p.toEquiv (Substructure.inclusion hD.le x))) : A)),
          (β F).comp ((ρ (D₀ (Quotient.mk s D))
              ((uAt (subEquiv_quotient_sound e_r)).symm.comp (e_r.comp (u D)))).comp (β D).symm) =
            (Φ q).comp (Φ p) := by
      intro D F hD hF e_r hval
      subst hD
      subst hF
      have hmain : ∀ (E : L.Substructure A) (hE : E = q.dom)
          (e_p : p.dom ≃[L] E)
          (hpe : ∀ x : p.dom,
            (e_r x : A) = (q.toEquiv (Substructure.inclusion hE.le (e_p x)) : A)),
          (β q.cod).comp ((ρ (D₀ (Quotient.mk s p.dom))
              ((uAt (subEquiv_quotient_sound e_r)).symm.comp (e_r.comp (u p.dom)))).comp
                (β p.dom).symm) =
            ((β q.cod).comp ((ρ (D₀ (Quotient.mk s q.dom))
                ((uAt (subEquiv_quotient_sound q.toEquiv)).symm.comp
                  (q.toEquiv.comp (u q.dom)))).comp (β q.dom).symm)).comp
              ((β E).comp ((ρ (D₀ (Quotient.mk s p.dom))
                ((uAt (subEquiv_quotient_sound e_p)).symm.comp (e_p.comp (u p.dom)))).comp
                  (β p.dom).symm)) := by
        intro E hE e_p hpe
        subst hE
        have he_eq : e_r = q.toEquiv.comp e_p := by
          ext x
          exact hpe x
        have hgen : ∀ (c : Q) (hc : c = Quotient.mk s q.dom)
            (hqc : c = Quotient.mk s q.cod)
            (e₁ : D₀ c ≃[L] q.dom),
            (β q.cod).comp ((ρ (D₀ c)
                ((uAt hqc).symm.comp (q.toEquiv.comp e₁))).comp (β p.dom).symm) =
              ((β q.cod).comp ((ρ (D₀ (Quotient.mk s q.dom))
                  ((uAt (subEquiv_quotient_sound q.toEquiv)).symm.comp
                    (q.toEquiv.comp (u q.dom)))).comp (β q.dom).symm)).comp
                ((β q.dom).comp ((ρ (D₀ c)
                  ((uAt hc).symm.comp e₁)).comp (β p.dom).symm)) := by
          intro c hc hqc e₁
          subst hc
          have hσ : (uAt hqc).symm.comp (q.toEquiv.comp e₁) =
              ((uAt (subEquiv_quotient_sound q.toEquiv)).symm.comp
                (q.toEquiv.comp (u q.dom))).comp ((uAt rfl).symm.comp e₁) := by
            ext z
            change ((uAt hqc).symm (q.toEquiv (e₁ z)) : A) =
              ((uAt (subEquiv_quotient_sound q.toEquiv)).symm
                (q.toEquiv (u q.dom ((u q.dom).symm (e₁ z)))) : A)
            rw [Equiv.apply_symm_apply]
          rw [hσ, hρ_comp]
          ext y
          simp
        have hres := hgen (Quotient.mk s p.dom) (subEquiv_quotient_sound e_p)
          (subEquiv_quotient_sound e_r) (e_p.comp (u p.dom))
        have hleft :
            (uAt (subEquiv_quotient_sound e_r)).symm.comp (e_r.comp (u p.dom)) =
              (uAt (subEquiv_quotient_sound e_r)).symm.comp
                (q.toEquiv.comp (e_p.comp (u p.dom))) := by
          rw [he_eq]
          ext z
          rfl
        rw [hleft]
        exact hres
      exact hmain p.cod hpq p.toEquiv hval
    exact hcomp_inner r.dom r.cod hdom_r hcod_r r.toEquiv
      (fun x ↦ PartialEquiv.comp_apply q p hpq.le x)

end Coherentisation

/-! ### Coherent EPPA for Finite Pure Sets -/

namespace empty

private def equivOfEquiv {A B : Type*} [Language.empty.Structure A] [Language.empty.Structure B]
    (e : A ≃ B) : A ≃[Language.empty] B where
  toEquiv := e
  map_fun' f := isEmptyElim f
  map_rel' r := isEmptyElim r

/-- Every finite structure in `FirstOrder.Language.empty` is a coherent EPPA-witness for itself. -/
theorem isCoherentEPPAWitness_refl (A : Type w) [Language.empty.Structure A] [Finite A] :
    IsCoherentEPPAWitness (Embedding.refl Language.empty A) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  refine isCoherentEPPAWitness_of_substructure_hom ?_ ?_
  · intro p
    have hcard : Fintype.card { x : A // x ∈ p.dom } = Fintype.card { x : A // x ∈ p.cod } :=
      Fintype.card_congr p.toEquiv.toEquiv
    have hcompl : Fintype.card { x : A // x ∉ p.dom } = Fintype.card { x : A // x ∉ p.cod } :=
      Fintype.card_compl_eq_card_compl (· ∈ p.dom) (· ∈ p.cod) hcard
    let e_compl : { x : A // x ∉ p.dom } ≃ { x : A // x ∉ p.cod } :=
      Fintype.equivOfCardEq hcompl
    refine ⟨equivOfEquiv (_root_.Equiv.subtypeCongr p.toEquiv.toEquiv e_compl), fun x ↦ ?_⟩
    change _root_.Equiv.subtypeCongr p.toEquiv.toEquiv e_compl x = p.toEquiv x
    simp only [_root_.Equiv.subtypeCongr, _root_.Equiv.trans_apply,
      _root_.Equiv.sumCompl_symm_apply_pos, _root_.Equiv.sumCongr_apply, Sum.map_inl,
      _root_.Equiv.sumCompl_apply_inl]
    rfl
  · intro D
    refine ⟨fun σ ↦ equivOfEquiv (_root_.Equiv.Perm.ofSubtype (p := (· ∈ D)) σ.toEquiv), ?_, ?_⟩
    · intro σ τ
      ext x
      change (_root_.Equiv.Perm.ofSubtype (p := (· ∈ D)) (σ.comp τ).toEquiv) x =
        (_root_.Equiv.Perm.ofSubtype (p := (· ∈ D)) σ.toEquiv)
          ((_root_.Equiv.Perm.ofSubtype (p := (· ∈ D)) τ.toEquiv) x)
      have hmul : (σ.comp τ).toEquiv = σ.toEquiv * τ.toEquiv := rfl
      rw [hmul, map_mul]
      rfl
    · intro σ x
      change (_root_.Equiv.Perm.ofSubtype (p := (· ∈ D)) σ.toEquiv) x = σ x
      exact _root_.Equiv.Perm.ofSubtype_apply_of_mem σ.toEquiv x.2

/-- The class of finite structures in `FirstOrder.Language.empty` has coherent EPPA. -/
theorem hasCoherentEPPA_finite :
    HasCoherentEPPA { S : Bundled.{w} Language.empty.Structure | Finite S } := by
  intro A hA
  have : Finite A := hA
  exact ⟨A, hA, Embedding.refl Language.empty A, isCoherentEPPAWitness_refl A⟩

/-- The class of finite structures in `FirstOrder.Language.empty` has EPPA. -/
theorem hasEPPA_finite :
    HasEPPA { S : Bundled.{w} Language.empty.Structure | Finite S } :=
  hasCoherentEPPA_finite.hasEPPA

end empty

end FirstOrder.Language

/-! ### Hodkinson–Otto Valuation Graph and Coherent EPPA for Finite Simple Graphs -/

namespace SimpleGraph

variable {V : Type w}

/-- The Hodkinson–Otto valuation graph on `V × (V → ZMod 2)`: two vertices `(x, χ)` and `(y, ξ)`
are adjacent if and only if `x ≠ y` and `χ y + ξ x = 1` in `ZMod 2`. -/
def valuationGraph (V : Type w) : SimpleGraph (V × (V → ZMod 2)) where
  Adj u v := u.1 ≠ v.1 ∧ u.2 v.1 + v.2 u.1 = 1
  symm := ⟨fun _ _ ⟨hne, hsum⟩ ↦ ⟨hne.symm, by rwa [add_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem valuationGraph_adj_def (u v : V × (V → ZMod 2)) :
    (valuationGraph V).Adj u v ↔ u.1 ≠ v.1 ∧ u.2 v.1 + v.2 u.1 = 1 :=
  Iff.rfl

@[simp, grind =]
theorem valuationGraph_adj_iff (u v : V × (V → ZMod 2)) :
    (valuationGraph V).Adj u v ↔ u.1 ≠ v.1 ∧ u.2 v.1 + v.2 u.1 = 1 :=
  Iff.rfl

/-- Explicit automorphism of `valuationGraph V` associated to a permutation `π : Equiv.Perm V` and a
symmetric shift `F : V → V → ZMod 2`, acting by
`(x, χ) ↦ (π x, fun z ↦ χ (π.symm z) + F x (π.symm z))`. -/
def valuationGraphAut (π : Equiv.Perm V) (F : V → V → ZMod 2) (hF : ∀ x y, F x y = F y x) :
    valuationGraph V ≃g valuationGraph V where
  toFun u := (π u.1, fun z ↦ u.2 (π.symm z) + F u.1 (π.symm z))
  invFun v := (π.symm v.1, fun z ↦ v.2 (π z) + F (π.symm v.1) z)
  left_inv u := by
    apply Prod.ext
    · exact π.symm_apply_apply u.1
    · funext z
      dsimp only
      rw [π.symm_apply_apply z, π.symm_apply_apply u.1, add_assoc,
        CharTwo.add_self_eq_zero (F u.1 z), add_zero]
  right_inv v := by
    apply Prod.ext
    · exact π.apply_symm_apply v.1
    · funext z
      dsimp only
      rw [π.apply_symm_apply z, add_assoc,
        CharTwo.add_self_eq_zero (F (π.symm v.1) (π.symm z)), add_zero]
  map_rel_iff' {u v} := by
    change π u.1 ≠ π v.1 ∧
        (u.2 (π.symm (π v.1)) + F u.1 (π.symm (π v.1))) +
          (v.2 (π.symm (π u.1)) + F v.1 (π.symm (π u.1))) = 1 ↔
      u.1 ≠ v.1 ∧ u.2 v.1 + v.2 u.1 = 1
    rw [π.symm_apply_apply v.1, π.symm_apply_apply u.1, ne_eq, π.apply_eq_iff_eq, ← ne_eq]
    have hsum : u.2 v.1 + F u.1 v.1 + (v.2 u.1 + F v.1 u.1) = u.2 v.1 + v.2 u.1 := by
      rw [hF v.1 u.1]
      have h2 : F u.1 v.1 + F u.1 v.1 = 0 := CharTwo.add_self_eq_zero (F u.1 v.1)
      calc
        u.2 v.1 + F u.1 v.1 + (v.2 u.1 + F u.1 v.1)
            = u.2 v.1 + v.2 u.1 + (F u.1 v.1 + F u.1 v.1) := by abel
        _ = u.2 v.1 + v.2 u.1 := by rw [h2, add_zero]
    rw [hsum]

theorem valuationGraphAut_def (π : Equiv.Perm V) (F : V → V → ZMod 2)
    (hF : ∀ x y, F x y = F y x) (u : V × (V → ZMod 2)) :
    valuationGraphAut π F hF u = (π u.1, fun z ↦ u.2 (π.symm z) + F u.1 (π.symm z)) :=
  rfl

@[simp, grind =]
theorem valuationGraphAut_apply (π : Equiv.Perm V) (F : V → V → ZMod 2)
    (hF : ∀ x y, F x y = F y x) (u : V × (V → ZMod 2)) :
    valuationGraphAut π F hF u = (π u.1, fun z ↦ u.2 (π.symm z) + F u.1 (π.symm z)) :=
  rfl

@[simp, grind =]
theorem valuationGraphAut_symm_apply (π : Equiv.Perm V) (F : V → V → ZMod 2)
    (hF : ∀ x y, F x y = F y x) (v : V × (V → ZMod 2)) :
    (valuationGraphAut π F hF).symm v = (π.symm v.1, fun z ↦ v.2 (π z) + F (π.symm v.1) z) :=
  rfl

/-- The valuation-graph automorphism associated to the identity permutation and zero shift is the
identity isomorphism. -/
@[simp]
theorem valuationGraphAut_one :
    valuationGraphAut (1 : Equiv.Perm V) (fun _ _ ↦ 0) (fun _ _ ↦ rfl) = RelIso.refl _ := by
  ext u : 1
  apply Prod.ext
  · rfl
  · funext z
    exact add_zero (u.2 z)

/-- Composition law for valuation-graph automorphisms:
`valuationGraphAut ρ K hK` after `valuationGraphAut π F hF` equals
`valuationGraphAut (ρ * π) (fun x y ↦ F x y + K (π x) (π y)) _`. -/
theorem valuationGraphAut_trans (π ρ : Equiv.Perm V) (F K : V → V → ZMod 2)
    (hF : ∀ x y, F x y = F y x) (hK : ∀ x y, K x y = K y x) :
    (valuationGraphAut π F hF).trans (valuationGraphAut ρ K hK) =
      valuationGraphAut (ρ * π) (fun x y ↦ F x y + K (π x) (π y))
        (fun x y ↦ by rw [hF x y, hK (π x) (π y)]) := by
  ext u : 1
  apply Prod.ext
  · rfl
  · funext z
    change (u.2 (π.symm (ρ.symm z)) + F u.1 (π.symm (ρ.symm z))) + K (π u.1) (ρ.symm z) =
      u.2 ((ρ * π).symm z) + (F u.1 ((ρ * π).symm z) + K (π u.1) (π ((ρ * π).symm z)))
    have hinv : (ρ * π).symm z = π.symm (ρ.symm z) := rfl
    rw [hinv, π.apply_symm_apply, add_assoc]

end SimpleGraph

namespace FirstOrder.Language.graph

open Structure Substructure

private def simpleGraphEquivToLanguage {V W : Type w} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    @FirstOrder.Language.Equiv Language.graph V W G.structure H.structure :=
  let _ : Language.graph.Structure V := G.structure
  let _ : Language.graph.Structure W := H.structure
  { toEquiv := e.toEquiv
    map_fun' := fun f ↦ isEmptyElim f
    map_rel' := fun {n} r xs ↦ by
      cases r
      exact e.map_rel_iff }

private def simpleGraphEmbToLanguage {V W : Type w} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) :
    @FirstOrder.Language.Embedding Language.graph V W G.structure H.structure :=
  let _ : Language.graph.Structure V := G.structure
  let _ : Language.graph.Structure W := H.structure
  { toEmbedding := e.toEmbedding
    map_fun' := fun f ↦ isEmptyElim f
    map_rel' := fun {n} r xs ↦ by
      cases r
      exact e.map_rel_iff }

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  rcases (by omega : a.val = 0 ∨ a.val = 1) with h0 | h1
  · exact Or.inl (ZMod.val_injective 2 (h0.trans (ZMod.val_zero (n := 2)).symm))
  · exact Or.inr (ZMod.val_injective 2 (h1.trans (rfl : (1 : ZMod 2).val = 1).symm))

private lemma zmod2_eq_of_eq_one_iff {a b : ZMod 2} (h : a = 1 ↔ b = 1) : a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl
  · rfl
  · exact (zero_ne_one (h.2 rfl)).elim
  · exact (one_ne_zero (h.1 rfl).symm).elim
  · rfl

private lemma zmod2_add_self_cancel (a b : ZMod 2) : a + (a + b) = b := by
  rw [← add_assoc, CharTwo.add_self_eq_zero a, zero_add]

private lemma zmod2_add_mid_cancel (a b c : ZMod 2) : (a + b) + (b + c) = a + c := by
  calc
    (a + b) + (b + c) = (a + c) + (b + b) := by abel
    _ = a + c := by rw [CharTwo.add_self_eq_zero b, add_zero]

private lemma zmod2_add_eq_add_iff {a b c d : ZMod 2} : a + b = c + d ↔ a + c = b + d := by
  constructor <;> intro h
  · calc
      a + c = (a + b) + (b + c) := (zmod2_add_mid_cancel a b c).symm
      _ = (c + d) + (b + c) := congrArg (· + (b + c)) h
      _ = (d + c) + (c + b) := by abel
      _ = b + d := by rw [zmod2_add_mid_cancel d c b, add_comm]
  · calc
      a + b = (a + c) + (c + b) := (zmod2_add_mid_cancel a c b).symm
      _ = (b + d) + (c + b) := congrArg (· + (c + b)) h
      _ = (d + b) + (b + c) := by abel
      _ = c + d := by rw [zmod2_add_mid_cancel d b c, add_comm]

private def graphShift {V : Type w} (P : V → Prop) [DecidablePred P]
    (χ : V → V → ZMod 2) (π : _root_.Equiv.Perm V) (x y : V) : ZMod 2 :=
  if P x then χ x y + χ (π x) (π y)
  else if P y then χ y x + χ (π y) (π x)
  else 0

private lemma graphShift_symm {V : Type w} {G : SimpleGraph V} (P : V → Prop) [DecidablePred P]
    {χ : V → V → ZMod 2} (hχ : ∀ x y, x ≠ y → (χ x y + χ y x = 1 ↔ G.Adj x y))
    (π : _root_.Equiv.Perm V) (hπ : ∀ {x y}, P x → P y → (G.Adj (π x) (π y) ↔ G.Adj x y))
    (x y : V) : graphShift P χ π x y = graphShift P χ π y x := by
  by_cases hx : P x <;> by_cases hy : P y
  · simp only [graphShift, hx, hy, ↓reduceIte]
    by_cases hxy : x = y
    · subst hxy; rfl
    · apply zmod2_add_eq_add_iff.1
      apply zmod2_eq_of_eq_one_iff
      rw [hχ x y hxy, hχ (π x) (π y) (π.injective.ne hxy), hπ hx hy]
  · simp [graphShift, hx, hy]
  · simp [graphShift, hx, hy]
  · simp [graphShift, hx, hy]

/-- Every finite simple graph `G` embeds into the finite Hodkinson–Otto valuation graph
`SimpleGraph.valuationGraph V` via a coherent EPPA-witness in `FirstOrder.Language.graph`. -/
theorem exists_isCoherentEPPAWitness_valuationGraph {V : Type w} [Finite V] (G : SimpleGraph V) :
    ∃ ι : @FirstOrder.Language.Embedding Language.graph V (V × (V → ZMod 2))
        G.structure (SimpleGraph.valuationGraph V).structure,
      @IsCoherentEPPAWitness Language.graph V (V × (V → ZMod 2))
        G.structure (SimpleGraph.valuationGraph V).structure ι := by
  classical
  let _ : Language.graph.Structure V := G.structure
  let _ : Language.graph.Structure (V × (V → ZMod 2)) := (SimpleGraph.valuationGraph V).structure
  have : Fintype V := Fintype.ofFinite V
  let idx : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let χ : V → V → ZMod 2 := fun x y ↦ if idx x < idx y ∧ G.Adj x y then 1 else 0
  have hχ_sum : ∀ x y : V, x ≠ y → (χ x y + χ y x = 1 ↔ G.Adj x y) := by
    intro x y hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (idx.injective h)) with hlt | hgt
    · have hnot : ¬ idx y < idx x := not_lt_of_gt hlt
      by_cases hadj : G.Adj x y <;> simp [χ, hlt, hnot, hadj]
    · have hnot : ¬ idx x < idx y := not_lt_of_gt hgt
      by_cases hadj : G.Adj x y
      · simp [χ, hgt, hnot, hadj, hadj.symm]
      · have hadj' : ¬ G.Adj y x := fun h ↦ hadj h.symm
        simp [χ, hgt, hnot, hadj, hadj']
  let embG : G ↪g SimpleGraph.valuationGraph V :=
    { toFun := fun x ↦ (x, χ x)
      inj' := fun _ _ h ↦ congrArg Prod.fst h
      map_rel_iff' := fun {x y} ↦ by
        simp only [SimpleGraph.valuationGraph_adj_iff]
        exact ⟨fun ⟨hne, hsum⟩ ↦ (hχ_sum x y hne).1 hsum,
          fun hadj ↦ ⟨hadj.ne, (hχ_sum x y hadj.ne).2 hadj⟩⟩ }
  let ι : V ↪[Language.graph] (V × (V → ZMod 2)) := simpleGraphEmbToLanguage embG
  refine ⟨ι, isCoherentEPPAWitness_of_substructure_hom ?_ ?_⟩
  · intro p
    have hcompl : Fintype.card { x : V // x ∉ p.dom } = Fintype.card { x : V // x ∉ p.cod } :=
      Fintype.card_compl_eq_card_compl (· ∈ p.dom) (· ∈ p.cod)
        (Fintype.card_congr p.toEquiv.toEquiv)
    let π : _root_.Equiv.Perm V :=
      _root_.Equiv.subtypeCongr p.toEquiv.toEquiv (Fintype.equivOfCardEq hcompl)
    have hπ_mem : ∀ x : p.dom, π x = p.toEquiv x := fun x ↦ by
      simp only [π, _root_.Equiv.subtypeCongr, _root_.Equiv.trans_apply,
        _root_.Equiv.sumCompl_symm_apply_pos, _root_.Equiv.sumCongr_apply, Sum.map_inl,
        _root_.Equiv.sumCompl_apply_inl]
      rfl
    have hF_symm : ∀ x y : V, graphShift (· ∈ p.dom) χ π x y = graphShift (· ∈ p.dom) χ π y x :=
      graphShift_symm (· ∈ p.dom) hχ_sum π fun {x y} hx hy ↦ by
        rw [hπ_mem ⟨x, hx⟩, hπ_mem ⟨y, hy⟩]
        exact p.toEquiv.map_rel Language.adj ![⟨x, hx⟩, ⟨y, hy⟩]
    refine ⟨simpleGraphEquivToLanguage
      (SimpleGraph.valuationGraphAut π (graphShift (· ∈ p.dom) χ π) hF_symm), fun x ↦ ?_⟩
    change SimpleGraph.valuationGraphAut π (graphShift (· ∈ p.dom) χ π) hF_symm (x.1, χ x.1) =
      ((p.toEquiv x).1, χ (p.toEquiv x).1)
    rw [SimpleGraph.valuationGraphAut_apply]
    apply Prod.ext (hπ_mem x)
    funext z
    dsimp only
    simp only [graphShift, x.2, ↓reduceIte, _root_.Equiv.apply_symm_apply, hπ_mem x]
    exact zmod2_add_self_cancel (χ x.1 (π.symm z)) (χ (p.toEquiv x).1 z)
  · intro D
    let πOf : (D ≃[Language.graph] D) → _root_.Equiv.Perm V :=
      fun σ ↦ _root_.Equiv.Perm.ofSubtype (p := (· ∈ D)) σ.toEquiv
    have hπOf_mem : ∀ (σ : D ≃[Language.graph] D) (x : D), πOf σ x = σ x :=
      fun σ x ↦ _root_.Equiv.Perm.ofSubtype_apply_of_mem σ.toEquiv x.2
    have hπOf_notMem : ∀ (σ : D ≃[Language.graph] D) {x : V}, x ∉ D → πOf σ x = x :=
      fun σ _ hx ↦ _root_.Equiv.Perm.ofSubtype_apply_of_not_mem σ.toEquiv hx
    have hπOf_mem_iff : ∀ (σ : D ≃[Language.graph] D) (x : V), πOf σ x ∈ D ↔ x ∈ D := fun σ x ↦ by
      by_cases hx : x ∈ D
      · simp [hx, hπOf_mem σ ⟨x, hx⟩]
      · simp [hx, hπOf_notMem σ hx]
    have hπOf_comp : ∀ σ τ : D ≃[Language.graph] D, πOf (σ.comp τ) = πOf σ * πOf τ := fun σ τ ↦ by
      have hmul : (σ.comp τ).toEquiv = σ.toEquiv * τ.toEquiv := rfl
      change _root_.Equiv.Perm.ofSubtype (p := (· ∈ D)) (σ.comp τ).toEquiv = _
      rw [hmul, map_mul]
    let FOf : (D ≃[Language.graph] D) → V → V → ZMod 2 :=
      fun σ ↦ graphShift (· ∈ D) χ (πOf σ)
    have hFOf_symm : ∀ (σ : D ≃[Language.graph] D) (x y : V), FOf σ x y = FOf σ y x :=
      fun σ ↦ graphShift_symm (· ∈ D) hχ_sum (πOf σ) fun {x y} hx hy ↦ by
        rw [hπOf_mem σ ⟨x, hx⟩, hπOf_mem σ ⟨y, hy⟩]
        exact σ.map_rel Language.adj ![⟨x, hx⟩, ⟨y, hy⟩]
    refine ⟨fun σ ↦ simpleGraphEquivToLanguage
      (SimpleGraph.valuationGraphAut (πOf σ) (FOf σ) (hFOf_symm σ)), ?_, ?_⟩
    · intro σ τ
      ext u : 1
      have hcocycle : ∀ x y : V,
          FOf (σ.comp τ) x y = FOf τ x y + FOf σ (πOf τ x) (πOf τ y) := by
        intro x y
        by_cases hx : x ∈ D
        · have hx' : πOf τ x ∈ D := (hπOf_mem_iff τ x).2 hx
          simp only [FOf, graphShift, hx, hx', ↓reduceIte, hπOf_comp, _root_.Equiv.Perm.coe_mul,
            Function.comp_apply]
          exact (zmod2_add_mid_cancel _ _ _).symm
        · have hx' : πOf τ x ∉ D := mt (hπOf_mem_iff τ x).1 hx
          by_cases hy : y ∈ D
          · have hy' : πOf τ y ∈ D := (hπOf_mem_iff τ y).2 hy
            simp only [FOf, graphShift, hx, hx', hy, hy', ↓reduceIte, hπOf_comp,
              _root_.Equiv.Perm.coe_mul, Function.comp_apply]
            exact (zmod2_add_mid_cancel _ _ _).symm
          · have hy' : πOf τ y ∉ D := mt (hπOf_mem_iff τ y).1 hy
            simp [FOf, graphShift, hx, hx', hy, hy']
      have htrans := SimpleGraph.valuationGraphAut_trans (πOf τ) (πOf σ)
        (FOf τ) (FOf σ) (hFOf_symm τ) (hFOf_symm σ)
      have hF_eq : FOf (σ.comp τ) = fun x y ↦ FOf τ x y + FOf σ (πOf τ x) (πOf τ y) := by
        funext x y
        exact hcocycle x y
      change SimpleGraph.valuationGraphAut (πOf (σ.comp τ)) (FOf (σ.comp τ)) (hFOf_symm _) u =
        SimpleGraph.valuationGraphAut (πOf σ) (FOf σ) (hFOf_symm σ)
          (SimpleGraph.valuationGraphAut (πOf τ) (FOf τ) (hFOf_symm τ) u)
      have hR := congrArg (fun e ↦ e u) htrans
      change _ = ((SimpleGraph.valuationGraphAut (πOf τ) (FOf τ) (hFOf_symm τ)).trans
        (SimpleGraph.valuationGraphAut (πOf σ) (FOf σ) (hFOf_symm σ))) u
      rw [hR]
      simp only [SimpleGraph.valuationGraphAut_apply, hπOf_comp, hF_eq]
    · intro σ x
      change SimpleGraph.valuationGraphAut (πOf σ) (FOf σ) (hFOf_symm σ) (x.1, χ x.1) =
        ((σ x).1, χ (σ x).1)
      rw [SimpleGraph.valuationGraphAut_apply]
      apply Prod.ext (hπOf_mem σ x)
      funext z
      dsimp only
      simp only [FOf, graphShift, x.2, ↓reduceIte, _root_.Equiv.apply_symm_apply, hπOf_mem σ x]
      exact zmod2_add_self_cancel (χ x.1 ((πOf σ).symm z)) (χ (σ x).1 z)

private def equivSimpleGraphStructure (V : Type w) [strV : Language.graph.Structure V]
    [V ⊨ Language.Theory.simpleGraph] :
    @FirstOrder.Language.Equiv Language.graph V V strV (simpleGraphOfStructure V).structure :=
  @FirstOrder.Language.Equiv.mk Language.graph V V strV (simpleGraphOfStructure V).structure
    (_root_.Equiv.refl V)
    (fun f ↦ isEmptyElim f)
    (fun {n} r xs ↦ by
      cases r
      change (simpleGraphOfStructure V).Adj (xs 0) (xs 1) ↔
        @RelMap Language.graph V strV 2 Language.adj xs
      have hxs : xs = ![xs 0, xs 1] := by
        funext i
        fin_cases i <;> rfl
      rw [hxs]
      exact Iff.rfl)

/-- The class of finite simple graphs in `FirstOrder.Language.graph` has coherent EPPA. -/
theorem hasCoherentEPPA_finite_simpleGraph :
    HasCoherentEPPA { G : Bundled.{w} Language.graph.Structure |
      Finite G ∧ G ⊨ Language.Theory.simpleGraph } := by
  intro A ⟨hFin, hMod⟩
  have : Finite A := hFin
  have : A ⊨ Language.Theory.simpleGraph := hMod
  let G : SimpleGraph A := simpleGraphOfStructure A
  obtain ⟨ι, hι⟩ := exists_isCoherentEPPAWitness_valuationGraph G
  let W : Bundled.{w} Language.graph.Structure :=
    @Bundled.of Language.graph.Structure (A × (A → ZMod 2))
      (SimpleGraph.valuationGraph A).structure
  have hW_fin : Finite W := inferInstanceAs (Finite (A × (A → ZMod 2)))
  have hW_mod : W ⊨ Language.Theory.simpleGraph :=
    simpleGraph_model (SimpleGraph.valuationGraph A)
  let eA := equivSimpleGraphStructure A
  let eA_emb : @FirstOrder.Language.Embedding Language.graph A A A.str G.structure :=
    @FirstOrder.Language.Equiv.toEmbedding Language.graph A A A.str G.structure eA
  let ι' : A ↪[Language.graph] W :=
    @FirstOrder.Language.Embedding.comp Language.graph A A A.str G.structure W W.str ι eA_emb
  have hι' : IsCoherentEPPAWitness ι' :=
    @IsCoherentEPPAWitness.comp_equiv_right Language.graph A A W G.structure A.str W.str ι hι eA
  exact ⟨W, ⟨hW_fin, hW_mod⟩, ι', hι'⟩

/-- The class of finite simple graphs in `FirstOrder.Language.graph` has EPPA. -/
theorem hasEPPA_finite_simpleGraph :
    HasEPPA { G : Bundled.{w} Language.graph.Structure |
      Finite G ∧ G ⊨ Language.Theory.simpleGraph } :=
  hasCoherentEPPA_finite_simpleGraph.hasEPPA

end FirstOrder.Language.graph

/-! ### Non-Vacuity and Negative EPPA Witness -/

namespace FirstOrder.Language

/-- The age of the three-vertex path graph $P_3$ fails EPPA (since it satisfies joint embedding
while failing amalgamation). -/
theorem not_hasEPPA_age_pathThreeVertex :
    ¬ HasEPPA (Language.graph.age PathThreeVertex) :=
  fun h ↦ not_amalgamation_age_pathThreeVertex
    (Amalgamation.of_jointEmbedding_hasEPPA jointEmbedding_age_pathThreeVertex h)

/-- The age of the three-vertex path graph $P_3$ fails coherent EPPA. -/
theorem not_hasCoherentEPPA_age_pathThreeVertex :
    ¬ HasCoherentEPPA (Language.graph.age PathThreeVertex) :=
  fun h ↦ not_hasEPPA_age_pathThreeVertex h.hasEPPA

end FirstOrder.Language
