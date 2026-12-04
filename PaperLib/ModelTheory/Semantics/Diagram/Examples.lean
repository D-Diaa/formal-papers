module

public import PaperLib.ModelTheory.Semantics.Diagram.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic

import PaperLib.ModelTheory.Semantics.Diagram.LosTarski
import Mathlib.Tactic.NormNum

/-!
# Strict Hierarchy of Diagrams and Łoś–Tarski Witness on Nontrivial Rings

This module exhibits concrete ring-theoretic separation witnesses over `FirstOrder.Language.ring`
showing the strict inclusions
$\mathrm{Diag}^+_{\mathcal{L}_{\mathrm{ring}}}(\mathbb{Z}) \subsetneq
\mathrm{Diag}_{\mathcal{L}_{\mathrm{ring}}}(\mathbb{Z}) \subsetneq
\mathrm{Diag}^{\mathrm{el}}_{\mathcal{L}_{\mathrm{ring}}}(\mathbb{Z})$ via $\mathbb{Z}/2\mathbb{Z}$
and $\mathbb{Q}$, together with a non-tautology witness for the Łoś–Tarski theorem showing that
$\exists x\, (x + x = 1)$ is not equivalent over $\emptyset$ to any universal sentence.

## Main declarations

- `FirstOrder.Language.ringHomEquiv`, `FirstOrder.Language.ringHomEquiv_def`,
  `FirstOrder.Language.ringHomEquiv_apply`, `FirstOrder.Language.ringHomEquiv_symm_apply`:
  canonical equivalence between `Language.ring`-homomorphisms and ring homomorphisms.
- `FirstOrder.Language.zmodTwo_models_positiveDiagram_int`,
  `FirstOrder.Language.zmodTwo_not_models_diagram_int`,
  `FirstOrder.Language.positiveDiagram_ssubset_diagram_int`,
  `FirstOrder.Language.rat_models_diagram_int`,
  `FirstOrder.Language.rat_not_models_elementaryDiagram_int`,
  `FirstOrder.Language.diagram_ssubset_elementaryDiagram_int`,
  `FirstOrder.Language.exists_nontrivial_models_positiveDiagram_not_diagram`,
  `FirstOrder.Language.exists_nontrivial_models_diagram_not_elementaryDiagram`,
  `FirstOrder.Language.not_exists_isUniversal_iff_double_eq_one_ring`: strict separation witnesses
  on $\mathbb{Z}$, $\mathbb{Z}/2\mathbb{Z}$, and $\mathbb{Q}$ over `Language.ring`.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder

/-! ### Strict hierarchy of diagrams on nontrivial rings -/

section RingHierarchyWitnesses

open FirstOrder.Ring

/-- Canonical equivalence between first-order homomorphisms in `Language.ring` and ring
homomorphisms between compatible rings. -/
def ringHomEquiv (R S : Type*) [NonAssocRing R] [NonAssocRing S]
    [CompatibleRing R] [CompatibleRing S] :
    (R →[Language.ring] S) ≃ (R →+* S) where
  toFun f :=
    { toFun := f
      map_one' := by simpa using f.map_fun oneFunc ![]
      map_mul' := fun x y ↦ by simpa using f.map_fun mulFunc ![x, y]
      map_zero' := by simpa using f.map_fun zeroFunc ![]
      map_add' := fun x y ↦ by simpa using f.map_fun addFunc ![x, y] }
  invFun f :=
    { toFun := f
      map_fun' := fun {n} g x ↦ by cases g <;> simp
      map_rel' := fun {_} r ↦ by cases r }
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl

/-- Underlying function of `ringHomEquiv R S f`. -/
theorem ringHomEquiv_def {R S : Type*} [NonAssocRing R] [NonAssocRing S]
    [CompatibleRing R] [CompatibleRing S] (f : R →[Language.ring] S) :
    (ringHomEquiv R S f : R → S) = f :=
  rfl

/-- Applying `ringHomEquiv` evaluates the underlying ring homomorphism. -/
@[simp, grind =]
theorem ringHomEquiv_apply {R S : Type*} [NonAssocRing R] [NonAssocRing S]
    [CompatibleRing R] [CompatibleRing S] (f : R →[Language.ring] S) (x : R) :
    ringHomEquiv R S f x = f x :=
  rfl

/-- Applying `(ringHomEquiv).symm` evaluates the underlying ring homomorphism. -/
@[simp, grind =]
theorem ringHomEquiv_symm_apply {R S : Type*} [NonAssocRing R] [NonAssocRing S]
    [CompatibleRing R] [CompatibleRing S] (f : R →+* S) (x : R) :
    (ringHomEquiv R S).symm f x = f x :=
  rfl

/-- The quotient ring homomorphism $\pi : \mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$ equips the
nontrivial ring $\mathbb{Z}/2\mathbb{Z}$ with an $\mathcal{L}_{\mathrm{ring}, \mathbb{Z}}$-expansion
modeling $\mathrm{Diag}^+_{\mathcal{L}_{\mathrm{ring}}}(\mathbb{Z})$. -/
theorem zmodTwo_models_positiveDiagram_int :
    @Theory.Model Language.ring[[ℤ]] (ZMod 2)
      (@withConstantsStructure Language.ring (ZMod 2)
        (compatibleRingOfRing (ZMod 2)).toStructure ℤ
        (constantsOn.structure (Int.castRingHom (ZMod 2))))
      (@Language.positiveDiagram Language.ring ℤ (compatibleRingOfRing ℤ).toStructure) := by
  let _ : CompatibleRing ℤ := compatibleRingOfRing ℤ
  let _ : CompatibleRing (ZMod 2) := compatibleRingOfRing (ZMod 2)
  exact ((ringHomEquiv ℤ (ZMod 2)).symm (Int.castRingHom (ZMod 2))).models_positiveDiagram

/-- The $\mathcal{L}_{\mathrm{ring}, \mathbb{Z}}$-expansion of $\mathbb{Z}/2\mathbb{Z}$ induced by
$\pi : \mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$ does not model the Robinson diagram
$\mathrm{Diag}_{\mathcal{L}_{\mathrm{ring}}}(\mathbb{Z})$, because $c_0 \ne c_2$ holds in
$\mathbb{Z}$ whereas $\pi(0) = \pi(2)$ in $\mathbb{Z}/2\mathbb{Z}$. -/
theorem zmodTwo_not_models_diagram_int :
    ¬ @Theory.Model Language.ring[[ℤ]] (ZMod 2)
        (@withConstantsStructure Language.ring (ZMod 2)
          (compatibleRingOfRing (ZMod 2)).toStructure ℤ
          (constantsOn.structure (Int.castRingHom (ZMod 2))))
        (@Language.diagram Language.ring ℤ (compatibleRingOfRing ℤ).toStructure) := by
  let _ : CompatibleRing ℤ := compatibleRingOfRing ℤ
  let _ : CompatibleRing (ZMod 2) := compatibleRingOfRing (ZMod 2)
  intro hmod
  let emb : ℤ ↪[Language.ring] ZMod 2 :=
    (Embedding.equivModelsDiagram Language.ring ℤ (ZMod 2)).symm ⟨Int.castRingHom (ZMod 2), hmod⟩
  have heq : emb (0 : ℤ) = emb (2 : ℤ) := by
    simp only [emb, Embedding.equivModelsDiagram_symm_apply]
    decide
  have h02 : (0 : ℤ) = 2 := emb.injective heq
  omega

/-- Over $\mathcal{L}_{\mathrm{ring}}$, the positive diagram of $\mathbb{Z}$ is a strict subset of
the Robinson diagram of $\mathbb{Z}$:
$\mathrm{Diag}^+_{\mathcal{L}_{\mathrm{ring}}}(\mathbb{Z}) \subsetneq
\mathrm{Diag}_{\mathcal{L}_{\mathrm{ring}}}(\mathbb{Z})$. -/
theorem positiveDiagram_ssubset_diagram_int :
    @Language.positiveDiagram Language.ring ℤ (compatibleRingOfRing ℤ).toStructure ⊂
      @Language.diagram Language.ring ℤ (compatibleRingOfRing ℤ).toStructure := by
  let _ : CompatibleRing ℤ := compatibleRingOfRing ℤ
  refine Set.ssubset_iff_subset_ne.mpr ⟨positiveDiagram_subset_diagram, fun heq ↦ ?_⟩
  apply zmodTwo_not_models_diagram_int
  rw [← heq]
  exact zmodTwo_models_positiveDiagram_int

/-- The canonical inclusion $\iota : \mathbb{Z} \hookrightarrow \mathbb{Q}$ equips the nontrivial
field $\mathbb{Q}$ with an $\mathcal{L}_{\mathrm{ring}, \mathbb{Z}}$-expansion modeling the
Robinson diagram $\mathrm{Diag}_{\mathcal{L}_{\mathrm{ring}}}(\mathbb{Z})$. -/
theorem rat_models_diagram_int :
    @Theory.Model Language.ring[[ℤ]] ℚ
      (@withConstantsStructure Language.ring ℚ (compatibleRingOfRing ℚ).toStructure ℤ
        (constantsOn.structure (Int.castRingHom ℚ)))
      (@Language.diagram Language.ring ℤ (compatibleRingOfRing ℤ).toStructure) := by
  let _ : CompatibleRing ℤ := compatibleRingOfRing ℤ
  let _ : CompatibleRing ℚ := compatibleRingOfRing ℚ
  let hom : ℤ →[Language.ring] ℚ := (ringHomEquiv ℤ ℚ).symm (Int.castRingHom ℚ)
  have hinj : Function.Injective hom := fun _ _ hab ↦ Int.cast_injective hab
  exact (Embedding.ofInjective hinj).models_diagram

/-- The $\mathcal{L}_{\mathrm{ring}, \mathbb{Z}}$-expansion of $\mathbb{Q}$ induced by
$\iota : \mathbb{Z} \hookrightarrow \mathbb{Q}$ does not model the elementary diagram
$\mathrm{Diag}^{\mathrm{el}}_{\mathcal{L}_{\mathrm{ring}}}(\mathbb{Z})$, because
$\exists x\, (x + x = c_1)$ holds in $\mathbb{Q}$ at $x = 1/2$ and fails in $\mathbb{Z}$. -/
theorem rat_not_models_elementaryDiagram_int :
    ¬ @Theory.Model Language.ring[[ℤ]] ℚ
        (@withConstantsStructure Language.ring ℚ (compatibleRingOfRing ℚ).toStructure ℤ
          (constantsOn.structure (Int.castRingHom ℚ)))
        (@Language.elementaryDiagram Language.ring ℤ (compatibleRingOfRing ℤ).toStructure) := by
  let _ : CompatibleRing ℤ := compatibleRingOfRing ℤ
  let _ : CompatibleRing ℚ := compatibleRingOfRing ℚ
  intro hmod
  let ψ : Language.ring.Formula ℤ :=
    ((Term.var (Sum.inr 0) + Term.var (Sum.inr 0) :
      Language.ring.Term (ℤ ⊕ Fin 1)).bdEqual (Term.var (Sum.inl 1))).ex.not
  let φ : Language.ring[[ℤ]].Sentence := Formula.equivSentence ψ
  have hZψ : ψ.Realize (id : ℤ → ℤ) := by
    simp only [ψ, Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_ex,
      BoundedFormula.realize_bdEqual, realize_add, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
      id_eq, not_exists]
    intro z hz
    have hz' : z + z = (1 : ℤ) := hz
    omega
  have hZφ : ℤ ⊨ φ := by
    have h := (Formula.realize_equivSentence_symm_con ℤ φ).mp hZψ
    simpa [φ] using h
  let _ : (constantsOn ℤ).Structure ℚ := constantsOn.structure (Int.castRingHom ℚ)
  have _ : ℚ ⊨ Language.ring.elementaryDiagram ℤ := hmod
  have hQφ : ℚ ⊨ φ := Theory.realize_sentence_of_mem (Language.ring.elementaryDiagram ℤ) hZφ
  have hQψ : ψ.Realize (Int.castRingHom ℚ) := by
    have h := (Formula.realize_equivSentence_symm ℚ φ (Int.castRingHom ℚ)).mpr hQφ
    simpa [φ] using h
  simp only [ψ, Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, realize_add, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
    map_one, not_exists] at hQψ
  refine hQψ (1 / 2 : ℚ) ?_
  change (1 / 2 : ℚ) + 1 / 2 = 1
  norm_num

/-- Over $\mathcal{L}_{\mathrm{ring}}$, the Robinson diagram of $\mathbb{Z}$ is a strict subset of
the elementary diagram of $\mathbb{Z}$:
$\mathrm{Diag}_{\mathcal{L}_{\mathrm{ring}}}(\mathbb{Z}) \subsetneq
\mathrm{Diag}^{\mathrm{el}}_{\mathcal{L}_{\mathrm{ring}}}(\mathbb{Z})$. -/
theorem diagram_ssubset_elementaryDiagram_int :
    @Language.diagram Language.ring ℤ (compatibleRingOfRing ℤ).toStructure ⊂
      @Language.elementaryDiagram Language.ring ℤ (compatibleRingOfRing ℤ).toStructure := by
  let _ : CompatibleRing ℤ := compatibleRingOfRing ℤ
  refine Set.ssubset_iff_subset_ne.mpr ⟨diagram_subset_elementaryDiagram, fun heq ↦ ?_⟩
  apply rat_not_models_elementaryDiagram_int
  rw [← heq]
  exact rat_models_diagram_int

/-- Unconditional `[Nontrivial]` separation witness between the positive diagram and the Robinson
diagram over `Language.ring` (witnessed by $\mathbb{Z}$ and $\mathbb{Z}/2\mathbb{Z}$). -/
theorem exists_nontrivial_models_positiveDiagram_not_diagram :
    ∃ (M N : Type) (_ : Nontrivial M) (_ : Nontrivial N)
      (_ : Language.ring.Structure M) (_ : Language.ring.Structure N) (c : M → N),
      @Theory.Model Language.ring[[M]] N
        (@withConstantsStructure Language.ring N _ M (constantsOn.structure c))
        (Language.ring.positiveDiagram M) ∧
      ¬ @Theory.Model Language.ring[[M]] N
        (@withConstantsStructure Language.ring N _ M (constantsOn.structure c))
        (Language.ring.diagram M) := by
  let _ : CompatibleRing ℤ := compatibleRingOfRing ℤ
  let _ : CompatibleRing (ZMod 2) := compatibleRingOfRing (ZMod 2)
  exact ⟨ℤ, ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance,
    Int.castRingHom (ZMod 2), zmodTwo_models_positiveDiagram_int, zmodTwo_not_models_diagram_int⟩

/-- Unconditional `[Nontrivial]` separation witness between the Robinson diagram and the elementary
diagram over `Language.ring` (witnessed by $\mathbb{Z}$ and $\mathbb{Q}$). -/
theorem exists_nontrivial_models_diagram_not_elementaryDiagram :
    ∃ (M N : Type) (_ : Nontrivial M) (_ : Nontrivial N)
      (_ : Language.ring.Structure M) (_ : Language.ring.Structure N) (c : M → N),
      @Theory.Model Language.ring[[M]] N
        (@withConstantsStructure Language.ring N _ M (constantsOn.structure c))
        (Language.ring.diagram M) ∧
      ¬ @Theory.Model Language.ring[[M]] N
        (@withConstantsStructure Language.ring N _ M (constantsOn.structure c))
        (Language.ring.elementaryDiagram M) := by
  let _ : CompatibleRing ℤ := compatibleRingOfRing ℤ
  let _ : CompatibleRing ℚ := compatibleRingOfRing ℚ
  exact ⟨ℤ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    Int.castRingHom ℚ, rat_models_diagram_int, rat_not_models_elementaryDiagram_int⟩

/-- Non-tautology witness for Łoś–Tarski over `Language.ring`: the existential sentence
$\exists x\, (x + x = 1)$ is not semantically equivalent over $\emptyset$ to any universal
`Language.ring`-sentence (witnessed by the embedding $\mathbb{Z} \hookrightarrow \mathbb{Q}$). -/
theorem not_exists_isUniversal_iff_double_eq_one_ring :
    ¬ ∃ θ : Language.ring.Sentence, θ.IsUniversal ∧
        ((((Term.var (Sum.inr 0) + Term.var (Sum.inr 0) :
            Language.ring.Term (Empty ⊕ Fin 1)).bdEqual 1).ex :
          Language.ring.Sentence) ⇔[∅] θ) := by
  rintro ⟨θ, hθU, hiff⟩
  let _ : CompatibleRing ℤ := compatibleRingOfRing ℤ
  let _ : CompatibleRing ℚ := compatibleRingOfRing ℚ
  let φ : Language.ring.Sentence :=
    ((Term.var (Sum.inr 0) + Term.var (Sum.inr 0) :
      Language.ring.Term (Empty ⊕ Fin 1)).bdEqual 1).ex
  let hom : ℤ →[Language.ring] ℚ := (ringHomEquiv ℤ ℚ).symm (Int.castRingHom ℚ)
  let emb : ℤ ↪[Language.ring] ℚ := Embedding.ofInjective (f := hom) fun _ _ h ↦
    Int.cast_injective h
  have hQ : ℚ ⊨ φ := by
    simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_bdEqual, realize_add, Term.realize_var, Sum.elim_inr, realize_one]
    refine ⟨1 / 2, ?_⟩
    change (1 / 2 : ℚ) + 1 / 2 = 1
    norm_num
  have hZ : ℤ ⊨ φ := Theory.models_of_embedding_of_iff_isUniversal hθU hiff emb hQ
  simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, realize_add, Term.realize_var, Sum.elim_inr,
    realize_one] at hZ
  obtain ⟨z, hz⟩ := hZ
  have hz' : z + z = (1 : ℤ) := hz
  omega

end RingHierarchyWitnesses

end FirstOrder.Language
