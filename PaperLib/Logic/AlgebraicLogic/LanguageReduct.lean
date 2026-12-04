module

public import PaperLib.Logic.MatrixLogic.Consequence
public import PaperLib.ModelTheory.UniversalAlgebra.Variety
public import Mathlib.ModelTheory.LanguageMap

/-!
# Bundled Language Reducts, Equational Semantic Consequence, and Leibniz Congruences

Reusable foundations for abstract algebraic logic over arbitrary first-order signatures
`L : FirstOrder.Language.{u, v}`, developing bundled language reducts along `LHom`, interaction
with the class operators `classH`, `classS`, `classP`, and `classHSP`, equation translation,
equational semantic consequence `EqSemantic`, Blok–Pigozzi defining-equation and equivalence-formula
transformers, deductive theories, Tarski congruences, and the Leibniz operator `Ω`.

## Main declarations

- `FirstOrder.Language.LHom.reductBundled`, `FirstOrder.Language.LHom.reductClass`,
  `FirstOrder.Language.LHom.reductHom`, `FirstOrder.Language.LHom.reductEmbedding`,
  `FirstOrder.Language.LHom.reductEquiv`, `FirstOrder.Language.LHom.reductClass_classHSP_subset`,
  `FirstOrder.Language.LHom.onTerm_applyUnary`, `FirstOrder.Language.LHom.onTerm_applyBin`,
  `FirstOrder.Language.LHom.onFinEquation`,
  `FirstOrder.Language.LHom.satisfies_onFinEquation_iff`: bundled reducts, class-operator
  commutation, and equation translation.
- `AlgebraicLogic.EqSemantic`, `AlgebraicLogic.eqSemantic_classS_iff`,
  `AlgebraicLogic.eqSemantic_classP_iff`, `AlgebraicLogic.eqSemantic_onTerm_iff_reductClass`:
  equational semantic consequence `Γₑ ⊨_K φₑ` and closure/reduct transport.
- `AlgebraicLogic.defEqSet`, `AlgebraicLogic.defEqsOfSet`, `AlgebraicLogic.equivFmlSet`,
  `AlgebraicLogic.equivEqsOfSet`: Blok–Pigozzi transformers.
- `AlgebraicLogic.IsTheory`, `AlgebraicLogic.HasEquivCongruence`,
  `AlgebraicLogic.tarskiCongruence`, `AlgebraicLogic.substHole`,
  `AlgebraicLogic.leibnizCongruence`, `AlgebraicLogic.IsCompatibleWith`,
  `AlgebraicLogic.leibnizCongruence_isCompatibleWith`,
  `AlgebraicLogic.le_leibnizCongruence_of_isCompatibleWith`: theories, Tarski congruences, and
  the Leibniz congruence operator `Ω`.
-/

@[expose] public section

universe u v u₁ v₁ u₂ v₂ w w'

open FirstOrder CategoryTheory

namespace FirstOrder.Language

/-! ### 1. Bundled Language Reducts and Equation Translation -/

namespace LHom

section Reducts

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}

/-- Bundled `L₁`-reduct of a `Bundled.{w} L₂.Structure` along a language map `ϕ : L₁ →ᴸ L₂`. -/
def reductBundled (ϕ : L₁ →ᴸ L₂) (M : Bundled.{w} L₂.Structure) : Bundled.{w} L₁.Structure :=
  ⟨M.α, @LHom.reduct L₁ L₂ ϕ M.α M.str⟩

/-- Definitional expansion of `LHom.reductBundled`. -/
theorem reductBundled_def (ϕ : L₁ →ᴸ L₂) (M : Bundled.{w} L₂.Structure) :
    ϕ.reductBundled M = ⟨M.α, @LHom.reduct L₁ L₂ ϕ M.α M.str⟩ := rfl

/-- The carrier type of `ϕ.reductBundled M` is canonically `M`. -/
@[simp, grind =]
theorem coe_reductBundled (ϕ : L₁ →ᴸ L₂) (M : Bundled.{w} L₂.Structure) :
    (ϕ.reductBundled M : Type w) = M.α := rfl

/-- The structure field of `ϕ.reductBundled M` is `ϕ.reduct M`. -/
@[simp]
theorem str_reductBundled (ϕ : L₁ →ᴸ L₂) (M : Bundled.{w} L₂.Structure) :
    (ϕ.reductBundled M).str = @LHom.reduct L₁ L₂ ϕ M.α M.str := rfl

/-- Image class `{ϕ.reductBundled M | M ∈ K}` of `L₁`-reducts of `L₂`-structures in `K`. -/
def reductClass (ϕ : L₁ →ᴸ L₂) (K : Set (Bundled.{w} L₂.Structure)) :
    Set (Bundled.{w} L₁.Structure) :=
  ϕ.reductBundled '' K

/-- Definitional expansion of `LHom.reductClass`. -/
theorem reductClass_def (ϕ : L₁ →ᴸ L₂) (K : Set (Bundled.{w} L₂.Structure)) :
    ϕ.reductClass K = ϕ.reductBundled '' K := rfl

/-- Membership characterization for `LHom.reductClass`. -/
@[simp, grind =]
theorem mem_reductClass_iff {ϕ : L₁ →ᴸ L₂} {K : Set (Bundled.{w} L₂.Structure)}
    {A : Bundled.{w} L₁.Structure} :
    A ∈ ϕ.reductClass K ↔ ∃ M ∈ K, ϕ.reductBundled M = A := Iff.rfl

/-- `ϕ.reductBundled M` belongs to `ϕ.reductClass K` whenever `M ∈ K`. -/
theorem mem_reductClass_of_mem (ϕ : L₁ →ᴸ L₂) {K : Set (Bundled.{w} L₂.Structure)}
    {M : Bundled.{w} L₂.Structure} (hM : M ∈ K) : ϕ.reductBundled M ∈ ϕ.reductClass K :=
  ⟨M, hM, rfl⟩

/-- `LHom.reductClass` is monotone under class inclusion. -/
theorem reductClass_mono (ϕ : L₁ →ᴸ L₂) {K₁ K₂ : Set (Bundled.{w} L₂.Structure)}
    (h : K₁ ⊆ K₂) : ϕ.reductClass K₁ ⊆ ϕ.reductClass K₂ := Set.image_mono h

/-- `LHom.reductClass` sends the empty class to the empty class. -/
@[simp]
theorem reductClass_empty (ϕ : L₁ →ᴸ L₂) :
    ϕ.reductClass (∅ : Set (Bundled.{w} L₂.Structure)) = ∅ := Set.image_empty _

/-- `classS ∘ ϕ.reductClass` is monotone under class inclusion. -/
theorem classS_reductClass_mono (ϕ : L₁ →ᴸ L₂) {K₁ K₂ : Set (Bundled.{w} L₂.Structure)}
    (h : K₁ ⊆ K₂) : classS (ϕ.reductClass K₁) ⊆ classS (ϕ.reductClass K₂) :=
  classS_mono (ϕ.reductClass_mono h)

/-- Restrict an `L₂`-homomorphism `f : A →[L₂] B` to an `L₁`-homomorphism between `ϕ`-reducts. -/
def reductHom (ϕ : L₁ →ᴸ L₂) {A B : Type*} [L₂.Structure A] [L₂.Structure B]
    (f : A →[L₂] B) : @Hom L₁ A B (ϕ.reduct A) (ϕ.reduct B) :=
  let _ := ϕ.reduct A
  let _ := ϕ.reduct B
  have _ := ϕ.isExpansionOn_reduct A
  have _ := ϕ.isExpansionOn_reduct B
  { toFun := f
    map_fun' := fun {n} fn xs ↦ by
      rw [← ϕ.map_onFunction fn, ← ϕ.map_onFunction fn]
      exact f.map_fun (ϕ.onFunction fn) xs
    map_rel' := fun {n} rn xs hxs ↦ by
      rw [← ϕ.map_onRelation rn] at hxs ⊢
      exact f.map_rel (ϕ.onRelation rn) xs hxs }

/-- Evaluation of `LHom.reductHom`. -/
@[simp, grind =]
theorem reductHom_apply (ϕ : L₁ →ᴸ L₂) {A B : Type*} [L₂.Structure A] [L₂.Structure B]
    (f : A →[L₂] B) (a : A) : ϕ.reductHom f a = f a := rfl

/-- Restrict an `L₂`-embedding `e : A ↪[L₂] B` to an `L₁`-embedding between `ϕ`-reducts. -/
def reductEmbedding (ϕ : L₁ →ᴸ L₂) {A B : Type*} [L₂.Structure A] [L₂.Structure B]
    (e : A ↪[L₂] B) : @Embedding L₁ A B (ϕ.reduct A) (ϕ.reduct B) :=
  let _ := ϕ.reduct A
  let _ := ϕ.reduct B
  have _ := ϕ.isExpansionOn_reduct A
  have _ := ϕ.isExpansionOn_reduct B
  { toFun := e
    inj' := e.injective
    map_fun' := fun {n} fn xs ↦ by
      rw [← ϕ.map_onFunction fn, ← ϕ.map_onFunction fn]
      exact e.map_fun (ϕ.onFunction fn) xs
    map_rel' := fun {n} rn xs ↦ by
      rw [← ϕ.map_onRelation rn, ← ϕ.map_onRelation rn]
      exact e.map_rel (ϕ.onRelation rn) xs }

/-- Evaluation of `LHom.reductEmbedding`. -/
@[simp, grind =]
theorem reductEmbedding_apply (ϕ : L₁ →ᴸ L₂) {A B : Type*} [L₂.Structure A] [L₂.Structure B]
    (e : A ↪[L₂] B) (a : A) : ϕ.reductEmbedding e a = e a := rfl

/-- Restrict an `L₂`-isomorphism `e : A ≃[L₂] B` to an `L₁`-isomorphism between `ϕ`-reducts. -/
def reductEquiv (ϕ : L₁ →ᴸ L₂) {A B : Type*} [L₂.Structure A] [L₂.Structure B]
    (e : A ≃[L₂] B) : @Equiv L₁ A B (ϕ.reduct A) (ϕ.reduct B) :=
  let _ := ϕ.reduct A
  let _ := ϕ.reduct B
  have _ := ϕ.isExpansionOn_reduct A
  have _ := ϕ.isExpansionOn_reduct B
  { toEquiv := e.toEquiv
    map_fun' := fun {n} fn xs ↦ by
      rw [← ϕ.map_onFunction fn, ← ϕ.map_onFunction fn]
      exact e.map_fun (ϕ.onFunction fn) xs
    map_rel' := fun {n} rn xs ↦ by
      change (ϕ.reduct B).RelMap rn (e ∘ xs) ↔ (ϕ.reduct A).RelMap rn xs
      rw [← ϕ.map_onRelation rn, ← ϕ.map_onRelation rn]
      exact e.map_rel (ϕ.onRelation rn) xs }

/-- Evaluation of `LHom.reductEquiv`. -/
@[simp, grind =]
theorem reductEquiv_apply (ϕ : L₁ →ᴸ L₂) {A B : Type*} [L₂.Structure A] [L₂.Structure B]
    (e : A ≃[L₂] B) (a : A) : ϕ.reductEquiv e a = e a := rfl

/-- `ϕ.reductClass (classH K) ⊆ classH (ϕ.reductClass K)`. -/
theorem reductClass_classH_subset (ϕ : L₁ →ᴸ L₂) (K : Set (Bundled.{w} L₂.Structure)) :
    ϕ.reductClass (classH K) ⊆ classH (ϕ.reductClass K) := by
  rintro _ ⟨B, ⟨A, hA, f, hf⟩, rfl⟩
  let _ := A.str
  let _ := B.str
  exact ⟨ϕ.reductBundled A, ϕ.mem_reductClass_of_mem hA,
    ϕ.reductHom (A := A.α) (B := B.α) f, hf⟩

/-- `ϕ.reductClass (classS K) ⊆ classS (ϕ.reductClass K)`. -/
theorem reductClass_classS_subset (ϕ : L₁ →ᴸ L₂) (K : Set (Bundled.{w} L₂.Structure)) :
    ϕ.reductClass (classS K) ⊆ classS (ϕ.reductClass K) := by
  rintro _ ⟨B, ⟨A, hA, ⟨e⟩⟩, rfl⟩
  let _ := A.str
  let _ := B.str
  exact ⟨ϕ.reductBundled A, ϕ.mem_reductClass_of_mem hA,
    ⟨ϕ.reductEmbedding (A := B.α) (B := A.α) e⟩⟩

/-- `ϕ.reductClass (classP K) ⊆ classP (ϕ.reductClass K)`. -/
theorem reductClass_classP_subset (ϕ : L₁ →ᴸ L₂) (K : Set (Bundled.{w} L₂.Structure)) :
    ϕ.reductClass (classP K) ⊆ classP (ϕ.reductClass K) := by
  rintro _ ⟨B, ⟨ι, A, hA, ⟨e⟩⟩, rfl⟩
  let fam : ι → Bundled.{w} L₁.Structure := fun i ↦ ϕ.reductBundled (A i)
  refine ⟨ι, fam, fun i ↦ ϕ.mem_reductClass_of_mem (hA i), ⟨?_⟩⟩
  let _ := B.str
  let _ := fun i ↦ (A i).str
  have hpi : @LHom.reduct L₁ L₂ ϕ (∀ i, (A i).α) inferInstance =
      @piStructure L₁ ι (fun i ↦ (A i).α) (fun i ↦ ϕ.reduct (A i).α) := rfl
  let e' : @Equiv L₁ (ϕ.reductBundled B) (∀ i, fam i) (ϕ.reductBundled B).str
      (@piStructure L₁ ι (fun i ↦ (fam i).α) fun i ↦ (fam i).str) := by
    change @Equiv L₁ B.α (∀ i, (A i).α) (ϕ.reduct B.α)
      (@piStructure L₁ ι (fun i ↦ (A i).α) fun i ↦ ϕ.reduct (A i).α)
    rw [← hpi]
    exact ϕ.reductEquiv e
  exact e'

/-- `ϕ.reductClass (classHSP K) ⊆ classHSP (ϕ.reductClass K)`. -/
theorem reductClass_classHSP_subset (ϕ : L₁ →ᴸ L₂) (K : Set (Bundled.{w} L₂.Structure)) :
    ϕ.reductClass (classHSP K) ⊆ classHSP (ϕ.reductClass K) := by
  refine (ϕ.reductClass_classH_subset _).trans ?_
  refine classH_mono ((ϕ.reductClass_classS_subset _).trans ?_)
  exact classS_mono (ϕ.reductClass_classP_subset K)

/-- `ϕ.onTerm` commutes with unary schema instantiation `Term.applyUnary`. -/
@[simp, grind =]
theorem onTerm_applyUnary (ϕ : L₁ →ᴸ L₂) {α : Type*} (θ : L₁.Term Unit) (t : L₁.Term α) :
    ϕ.onTerm (θ.applyUnary t) = (ϕ.onTerm θ).applyUnary (ϕ.onTerm t) := by
  simp only [Term.applyUnary_def, onTerm_subst]

/-- `ϕ.onTerm` commutes with binary schema instantiation `Term.applyBin`. -/
@[simp, grind =]
theorem onTerm_applyBin (ϕ : L₁ →ᴸ L₂) {α : Type*} (C : L₁.Term (Fin 2)) (s t : L₁.Term α) :
    ϕ.onTerm (C.applyBin s t) = (ϕ.onTerm C).applyBin (ϕ.onTerm s) (ϕ.onTerm t) := by
  simp only [Term.applyBin_def, onTerm_subst]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Translate a finitary `L₁`-equation along `ϕ : L₁ →ᴸ L₂` to an `L₂`-equation. -/
def onFinEquation (ϕ : L₁ →ᴸ L₂) (e : L₁.FinEquation) : L₂.FinEquation :=
  ⟨e.1, ϕ.onTerm e.2.1, ϕ.onTerm e.2.2⟩

/-- Definitional expansion of `LHom.onFinEquation`. -/
theorem onFinEquation_def (ϕ : L₁ →ᴸ L₂) (e : L₁.FinEquation) :
    ϕ.onFinEquation e = ⟨e.1, ϕ.onTerm e.2.1, ϕ.onTerm e.2.2⟩ := rfl

/-- Satisfaction of a translated `L₁`-equation in `M` coincides with satisfaction in `ϕ.reduct M`.
-/
theorem satisfies_onFinEquation_iff (ϕ : L₁ →ᴸ L₂) (M : Type*) [L₂.Structure M]
    (e : L₁.FinEquation) :
    SatisfiesEquation M (ϕ.onFinEquation e).2.1 (ϕ.onFinEquation e).2.2 ↔
      @SatisfiesEquation L₁ M (ϕ.reduct M) (Fin e.1) e.2.1 e.2.2 := by
  let _ : L₁.Structure M := ϕ.reduct M
  have _ : ϕ.IsExpansionOn M := ϕ.isExpansionOn_reduct M
  change (∀ v : Fin e.1 → M, (ϕ.onTerm e.2.1).realize v = (ϕ.onTerm e.2.2).realize v) ↔
    ∀ v : Fin e.1 → M, e.2.1.realize v = e.2.2.realize v
  simp only [LHom.realize_onTerm]

/-- If `K` models the `ϕ`-translations of `E`, then `ϕ.reductClass K` models `E`. -/
theorem reductClass_subset_modelsFinEquations (ϕ : L₁ →ᴸ L₂)
    {E : Set L₁.FinEquation} {K : Set (Bundled.{w} L₂.Structure)}
    (hK : K ⊆ modelsFinEquations (ϕ.onFinEquation '' E)) :
    ϕ.reductClass K ⊆ modelsFinEquations E := by
  rintro _ ⟨M, hM, rfl⟩ e he
  let _ := M.str
  exact (ϕ.satisfies_onFinEquation_iff M e).mp (hK hM (ϕ.onFinEquation e) ⟨e, he, rfl⟩)

/-- If `K` models the `ϕ`-translations of `E`, then `classS (ϕ.reductClass K)` models `E`. -/
theorem classS_reductClass_subset_modelsFinEquations (ϕ : L₁ →ᴸ L₂)
    {E : Set L₁.FinEquation} {K : Set (Bundled.{w} L₂.Structure)}
    (hK : K ⊆ modelsFinEquations (ϕ.onFinEquation '' E)) :
    classS (ϕ.reductClass K) ⊆ modelsFinEquations E :=
  classS_subset_modelsFinEquations (ϕ.reductClass_subset_modelsFinEquations hK)

end Reducts

end LHom

end FirstOrder.Language

/-! ### 2. Equational Semantic Consequence, Transformers, Tarski and Leibniz Congruences -/

namespace AlgebraicLogic

open FirstOrder.Language MatrixLogic

section EqSemantics

variable {L : Language.{u, v}} {P : Type w}

/-- Equational semantic consequence `Γₑ ⊨_K φₑ` over a class `K` of `L`-structures: every
valuation `v : P → A` into `A ∈ K` equating every pair in `Γₑ` also equates `φₑ`. -/
def EqSemantic (K : Set (Bundled.{w'} L.Structure)) (Γₑ : Set (L.Term P × L.Term P))
    (φₑ : L.Term P × L.Term P) : Prop :=
  ∀ A ∈ K, ∀ v : P → A, (∀ e ∈ Γₑ, e.1.realize v = e.2.realize v) →
    φₑ.1.realize v = φₑ.2.realize v

/-- Definitional expansion of `EqSemantic`. -/
theorem eqSemantic_def (K : Set (Bundled.{w'} L.Structure)) (Γₑ : Set (L.Term P × L.Term P))
    (φₑ : L.Term P × L.Term P) :
    EqSemantic K Γₑ φₑ =
      (∀ A ∈ K, ∀ v : P → A, (∀ e ∈ Γₑ, e.1.realize v = e.2.realize v) →
        φₑ.1.realize v = φₑ.2.realize v) := rfl

/-- Valuation characterization of `EqSemantic`. -/
@[simp, grind =]
theorem eqSemantic_iff {K : Set (Bundled.{w'} L.Structure)} {Γₑ : Set (L.Term P × L.Term P)}
    {φₑ : L.Term P × L.Term P} :
    EqSemantic K Γₑ φₑ ↔
      ∀ A ∈ K, ∀ v : P → A, (∀ e ∈ Γₑ, e.1.realize v = e.2.realize v) →
        φₑ.1.realize v = φₑ.2.realize v := Iff.rfl

/-- `EqSemantic` is antitone in the model class `K`. -/
theorem EqSemantic.anti {K₁ K₂ : Set (Bundled.{w'} L.Structure)} (hK : K₁ ⊆ K₂)
    {Γₑ : Set (L.Term P × L.Term P)} {φₑ : L.Term P × L.Term P}
    (h : EqSemantic K₂ Γₑ φₑ) : EqSemantic K₁ Γₑ φₑ :=
  fun A hA v hv ↦ h A (hK hA) v hv

/-- Premise reflexivity for `EqSemantic`. -/
theorem EqSemantic.refl (K : Set (Bundled.{w'} L.Structure)) {Γₑ : Set (L.Term P × L.Term P)}
    {φₑ : L.Term P × L.Term P} (h : φₑ ∈ Γₑ) : EqSemantic K Γₑ φₑ :=
  fun _ _ _ hv ↦ hv φₑ h

/-- Premise monotonicity for `EqSemantic`. -/
theorem EqSemantic.mono {K : Set (Bundled.{w'} L.Structure)} {Γₑ Δₑ : Set (L.Term P × L.Term P)}
    {φₑ : L.Term P × L.Term P} (h : EqSemantic K Γₑ φₑ) (hsub : Γₑ ⊆ Δₑ) :
    EqSemantic K Δₑ φₑ :=
  fun A hA v hv ↦ h A hA v fun e he ↦ hv e (hsub he)

/-- Cut / transitivity for `EqSemantic`. -/
theorem EqSemantic.trans {K : Set (Bundled.{w'} L.Structure)} {Γₑ Δₑ : Set (L.Term P × L.Term P)}
    {φₑ : L.Term P × L.Term P} (hΔ : EqSemantic K Δₑ φₑ)
    (hΓ : ∀ e ∈ Δₑ, EqSemantic K Γₑ e) : EqSemantic K Γₑ φₑ :=
  fun A hA v hv ↦ hΔ A hA v fun e he ↦ hΓ e he A hA v hv

/-- Substitution-invariance for `EqSemantic`. -/
theorem EqSemantic.subst {K : Set (Bundled.{w'} L.Structure)} {Γₑ : Set (L.Term P × L.Term P)}
    {φₑ : L.Term P × L.Term P} {P' : Type*} (σ : P → L.Term P')
    (h : EqSemantic K Γₑ φₑ) :
    EqSemantic K ((fun e : L.Term P × L.Term P ↦ (e.1.subst σ, e.2.subst σ)) '' Γₑ)
      (φₑ.1.subst σ, φₑ.2.subst σ) := by
  intro A hA v hv
  simp only [Term.realize_subst]
  refine h A hA (fun p ↦ (σ p).realize v) fun e he ↦ ?_
  simpa only [Term.realize_subst] using hv (e.1.subst σ, e.2.subst σ) ⟨e, he, rfl⟩

/-- Equational reflexivity `Γₑ ⊨_K (t, t)`. -/
theorem EqSemantic.refl_eq (K : Set (Bundled.{w'} L.Structure)) (Γₑ : Set (L.Term P × L.Term P))
    (t : L.Term P) : EqSemantic K Γₑ (t, t) :=
  fun _ _ _ _ ↦ rfl

/-- Equational symmetry `Γₑ ⊨_K (s, t) → Γₑ ⊨_K (t, s)`. -/
theorem EqSemantic.symm {K : Set (Bundled.{w'} L.Structure)} {Γₑ : Set (L.Term P × L.Term P)}
    {s t : L.Term P} (h : EqSemantic K Γₑ (s, t)) : EqSemantic K Γₑ (t, s) :=
  fun A hA v hv ↦ (h A hA v hv).symm

/-- Equational transitivity. -/
theorem EqSemantic.eq_trans {K : Set (Bundled.{w'} L.Structure)} {Γₑ : Set (L.Term P × L.Term P)}
    {r s t : L.Term P} (h₁ : EqSemantic K Γₑ (r, s)) (h₂ : EqSemantic K Γₑ (s, t)) :
    EqSemantic K Γₑ (r, t) :=
  fun A hA v hv ↦ (h₁ A hA v hv).trans (h₂ A hA v hv)

/-- Congruence rule for function symbols under `EqSemantic`. -/
theorem EqSemantic.func {K : Set (Bundled.{w'} L.Structure)} {Γₑ : Set (L.Term P × L.Term P)}
    {n : ℕ} (f : L.Functions n) {ts₁ ts₂ : Fin n → L.Term P}
    (h : ∀ i : Fin n, EqSemantic K Γₑ (ts₁ i, ts₂ i)) :
    EqSemantic K Γₑ (Term.func f ts₁, Term.func f ts₂) := by
  intro A hA v hv
  simp only [Term.realize_func]
  exact congrArg (Structure.funMap f) (funext fun i ↦ h i A hA v hv)

/-- Empty-premise `EqSemantic` coincides with universal `SatisfiesEquation` across `K`. -/
theorem eqSemantic_empty_iff_forall_satisfiesEquation {K : Set (Bundled.{w'} L.Structure)}
    {s t : L.Term P} : EqSemantic K ∅ (s, t) ↔ ∀ A ∈ K, SatisfiesEquation A s t := by
  simp only [eqSemantic_iff, Set.mem_empty_iff_false, false_implies, implies_true,
    forall_true_left, satisfiesEquation_iff]

/-- Equational semantic consequence is preserved and reflected by `classS`. -/
theorem eqSemantic_classS_iff {K : Set (Bundled.{w'} L.Structure)}
    {Γₑ : Set (L.Term P × L.Term P)} {φₑ : L.Term P × L.Term P} :
    EqSemantic (classS K) Γₑ φₑ ↔ EqSemantic K Γₑ φₑ := by
  refine ⟨fun h ↦ h.anti (subset_classS K), fun h B hB v hv ↦ ?_⟩
  rcases hB with ⟨A, hA, ⟨e⟩⟩
  apply e.injective
  have hv' : ∀ eq ∈ Γₑ, eq.1.realize (e ∘ v) = eq.2.realize (e ∘ v) := fun eq heq ↦ by
    rw [HomClass.realize_term, HomClass.realize_term]
    exact congrArg e (hv eq heq)
  rw [← HomClass.realize_term, ← HomClass.realize_term]
  exact h A hA (e ∘ v) hv'

/-- Equational semantic consequence is preserved and reflected by `classP`. -/
theorem eqSemantic_classP_iff {K : Set (Bundled.{w'} L.Structure)}
    {Γₑ : Set (L.Term P × L.Term P)} {φₑ : L.Term P × L.Term P} :
    EqSemantic (classP K) Γₑ φₑ ↔ EqSemantic K Γₑ φₑ := by
  refine ⟨fun h ↦ h.anti (subset_classP K), fun h B hB v hv ↦ ?_⟩
  rcases hB with ⟨ι, A, hA, ⟨e⟩⟩
  apply e.injective
  funext i
  have hpi : ∀ t : L.Term P, (e (t.realize v)) i = t.realize (fun p ↦ (e (v p)) i) := fun t ↦ by
    rw [← HomClass.realize_term e, Term.realize_pi_apply]
    rfl
  rw [hpi, hpi]
  refine h (A i) (hA i) (fun p ↦ (e (v p)) i) fun eq heq ↦ ?_
  rw [← hpi, ← hpi]
  exact congrArg (fun x : ∀ j, A j ↦ x i) (congrArg e (hv eq heq))

/-- `EqSemantic` over a language reduct coincides with `EqSemantic` on `ϕ.onTerm`-images. -/
theorem eqSemantic_onTerm_iff_reductClass {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (ϕ : L₁ →ᴸ L₂) (K : Set (Bundled.{w'} L₂.Structure)) (Γₑ : Set (L₁.Term P × L₁.Term P))
    (φₑ : L₁.Term P × L₁.Term P) :
    EqSemantic K ((fun e : L₁.Term P × L₁.Term P ↦ (ϕ.onTerm e.1, ϕ.onTerm e.2)) '' Γₑ)
      (ϕ.onTerm φₑ.1, ϕ.onTerm φₑ.2) ↔
    EqSemantic (ϕ.reductClass K) Γₑ φₑ := by
  constructor
  · rintro h _ ⟨A, hA, rfl⟩ v hv
    let _ := A.str
    let _ : L₁.Structure A.α := ϕ.reduct A.α
    have _ : ϕ.IsExpansionOn A.α := ϕ.isExpansionOn_reduct A.α
    let v' : P → A.α := v
    have hv' : ∀ e ∈ (fun e : L₁.Term P × L₁.Term P ↦ (ϕ.onTerm e.1, ϕ.onTerm e.2)) '' Γₑ,
        e.1.realize (M := A.α) v' = e.2.realize (M := A.α) v' := by
      rintro _ ⟨e, he, rfl⟩
      simp only [LHom.realize_onTerm]
      exact hv e he
    have hres : φₑ.1.realize (M := A.α) v' = φₑ.2.realize (M := A.α) v' := by
      simpa only [LHom.realize_onTerm] using h A hA v' hv'
    exact hres
  · intro h A hA v hv
    let _ := A.str
    let _ : L₁.Structure A.α := ϕ.reduct A.α
    have _ : ϕ.IsExpansionOn A.α := ϕ.isExpansionOn_reduct A.α
    have hv' : ∀ e ∈ Γₑ, e.1.realize (M := A.α) v = e.2.realize (M := A.α) v := fun e he ↦ by
      have := hv (ϕ.onTerm e.1, ϕ.onTerm e.2) ⟨e, he, rfl⟩
      simpa only [LHom.realize_onTerm] using this
    have hres : φₑ.1.realize (M := A.α) v = φₑ.2.realize (M := A.α) v :=
      h (ϕ.reductBundled A) (ϕ.mem_reductClass_of_mem hA) v hv'
    simpa only [LHom.realize_onTerm] using hres

end EqSemantics

section Transformers

variable {L : Language.{u, v}} {P : Type w}

/-- Defining equations `(δ i)(φ) ≈ (ε i)(φ)` associated to a single formula `φ`. -/
def defEqSet {m : ℕ} (δ ε : Fin m → L.Term Unit) (φ : L.Term P) : Set (L.Term P × L.Term P) :=
  {e | ∃ i : Fin m, e = ((δ i).applyUnary φ, (ε i).applyUnary φ)}

/-- Definitional expansion of `defEqSet`. -/
theorem defEqSet_def {m : ℕ} (δ ε : Fin m → L.Term Unit) (φ : L.Term P) :
    defEqSet δ ε φ = {e | ∃ i : Fin m, e = ((δ i).applyUnary φ, (ε i).applyUnary φ)} := rfl

/-- Membership characterization for `defEqSet`. -/
@[simp, grind =]
theorem mem_defEqSet_iff {m : ℕ} {δ ε : Fin m → L.Term Unit} {φ : L.Term P}
    {e : L.Term P × L.Term P} :
    e ∈ defEqSet δ ε φ ↔ ∃ i : Fin m, e = ((δ i).applyUnary φ, (ε i).applyUnary φ) := Iff.rfl

/-- Defining equations associated to a set of formulas `Γ`. -/
def defEqsOfSet {m : ℕ} (δ ε : Fin m → L.Term Unit) (Γ : Set (L.Term P)) :
    Set (L.Term P × L.Term P) :=
  ⋃ φ ∈ Γ, defEqSet δ ε φ

/-- Definitional expansion of `defEqsOfSet`. -/
theorem defEqsOfSet_def {m : ℕ} (δ ε : Fin m → L.Term Unit) (Γ : Set (L.Term P)) :
    defEqsOfSet δ ε Γ = ⋃ φ ∈ Γ, defEqSet δ ε φ := rfl

/-- Membership characterization for `defEqsOfSet`. -/
@[simp, grind =]
theorem mem_defEqsOfSet_iff {m : ℕ} {δ ε : Fin m → L.Term Unit} {Γ : Set (L.Term P)}
    {e : L.Term P × L.Term P} :
    e ∈ defEqsOfSet δ ε Γ ↔
      ∃ φ ∈ Γ, ∃ i : Fin m, e = ((δ i).applyUnary φ, (ε i).applyUnary φ) := by
  simp only [defEqsOfSet, Set.mem_iUnion, mem_defEqSet_iff, exists_prop]

/-- `defEqsOfSet` on `∅` is `∅`. -/
@[simp]
theorem defEqsOfSet_empty {m : ℕ} (δ ε : Fin m → L.Term Unit) :
    defEqsOfSet δ ε (∅ : Set (L.Term P)) = ∅ := by ext; simp

/-- `defEqsOfSet` on a singleton `{φ}` equals `defEqSet δ ε φ`. -/
@[simp]
theorem defEqsOfSet_singleton {m : ℕ} (δ ε : Fin m → L.Term Unit) (φ : L.Term P) :
    defEqsOfSet δ ε ({φ} : Set (L.Term P)) = defEqSet δ ε φ := by ext; simp

/-- `defEqsOfSet` on `insert φ Γ` equals `defEqSet δ ε φ ∪ defEqsOfSet δ ε Γ`. -/
@[simp]
theorem defEqsOfSet_insert {m : ℕ} (δ ε : Fin m → L.Term Unit) (φ : L.Term P)
    (Γ : Set (L.Term P)) :
    defEqsOfSet δ ε (insert φ Γ) = defEqSet δ ε φ ∪ defEqsOfSet δ ε Γ := by
  ext e
  simp only [mem_defEqsOfSet_iff, Set.mem_insert_iff, Set.mem_union, mem_defEqSet_iff]
  aesop

/-- `defEqsOfSet` on `Γ ∪ Δ` equals `defEqsOfSet δ ε Γ ∪ defEqsOfSet δ ε Δ`. -/
@[simp]
theorem defEqsOfSet_union {m : ℕ} (δ ε : Fin m → L.Term Unit) (Γ Δ : Set (L.Term P)) :
    defEqsOfSet δ ε (Γ ∪ Δ) = defEqsOfSet δ ε Γ ∪ defEqsOfSet δ ε Δ := by
  ext e
  simp only [mem_defEqsOfSet_iff, Set.mem_union]
  aesop

/-- `defEqsOfSet` is monotone in `Γ`. -/
theorem defEqsOfSet_mono {m : ℕ} (δ ε : Fin m → L.Term Unit) {Γ Δ : Set (L.Term P)}
    (h : Γ ⊆ Δ) : defEqsOfSet δ ε Γ ⊆ defEqsOfSet δ ε Δ := by
  intro e he
  rcases mem_defEqsOfSet_iff.mp he with ⟨φ, hφ, i, rfl⟩
  exact mem_defEqsOfSet_iff.mpr ⟨φ, h hφ, i, rfl⟩

/-- `defEqsOfSet` commutes with `LHom.onTerm`. -/
theorem defEqsOfSet_onTerm_image {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (ϕ : L₁ →ᴸ L₂) {m : ℕ} (δ ε : Fin m → L₁.Term Unit) (Γ : Set (L₁.Term P)) :
    defEqsOfSet (ϕ.onTerm ∘ δ) (ϕ.onTerm ∘ ε) (ϕ.onTerm '' Γ) =
      (fun e : L₁.Term P × L₁.Term P ↦ (ϕ.onTerm e.1, ϕ.onTerm e.2)) '' defEqsOfSet δ ε Γ := by
  ext ⟨s, t⟩
  simp only [mem_defEqsOfSet_iff, Set.mem_image, Function.comp_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨φ, hφ, rfl⟩, i, rfl, rfl⟩
    exact ⟨((δ i).applyUnary φ, (ε i).applyUnary φ), ⟨φ, hφ, i, rfl⟩,
      ⟨ϕ.onTerm_applyUnary (δ i) φ, ϕ.onTerm_applyUnary (ε i) φ⟩⟩
  · rintro ⟨⟨a, b⟩, ⟨φ, hφ, i, hEq⟩, hs, ht⟩
    cases hEq
    exact ⟨ϕ.onTerm φ, ⟨φ, hφ, rfl⟩, i, hs.symm.trans (ϕ.onTerm_applyUnary (δ i) φ),
      ht.symm.trans (ϕ.onTerm_applyUnary (ε i) φ)⟩

/-- Equivalence formulas `Δ(φ, ψ) = {(Δ j)(φ, ψ) | j}` associated to a pair `(φ, ψ)`. -/
def equivFmlSet {k : ℕ} (Δ : Fin k → L.Term (Fin 2)) (φ ψ : L.Term P) : Set (L.Term P) :=
  {χ | ∃ j : Fin k, χ = (Δ j).applyBin φ ψ}

/-- Definitional expansion of `equivFmlSet`. -/
theorem equivFmlSet_def {k : ℕ} (Δ : Fin k → L.Term (Fin 2)) (φ ψ : L.Term P) :
    equivFmlSet Δ φ ψ = {χ | ∃ j : Fin k, χ = (Δ j).applyBin φ ψ} := rfl

/-- Membership characterization for `equivFmlSet`. -/
@[simp, grind =]
theorem mem_equivFmlSet_iff {k : ℕ} {Δ : Fin k → L.Term (Fin 2)} {φ ψ χ : L.Term P} :
    χ ∈ equivFmlSet Δ φ ψ ↔ ∃ j : Fin k, χ = (Δ j).applyBin φ ψ := Iff.rfl

/-- Equivalence formulas associated to a set of equation pairs `Γₑ`. -/
def equivEqsOfSet {k : ℕ} (Δ : Fin k → L.Term (Fin 2)) (Γₑ : Set (L.Term P × L.Term P)) :
    Set (L.Term P) :=
  ⋃ e ∈ Γₑ, equivFmlSet Δ e.1 e.2

/-- Membership characterization for `equivEqsOfSet`. -/
@[simp, grind =]
theorem mem_equivEqsOfSet_iff {k : ℕ} {Δ : Fin k → L.Term (Fin 2)}
    {Γₑ : Set (L.Term P × L.Term P)} {χ : L.Term P} :
    χ ∈ equivEqsOfSet Δ Γₑ ↔ ∃ e ∈ Γₑ, ∃ j : Fin k, χ = (Δ j).applyBin e.1 e.2 := by
  simp only [equivEqsOfSet, Set.mem_iUnion, mem_equivFmlSet_iff, exists_prop]

end Transformers

section TarskiAndLeibniz

variable {L : Language.{u, v}} {P : Type w}

/-- A set of formulas `T` is a deductive theory of `R` if `R T φ → φ ∈ T` for all `φ`. -/
def IsTheory (R : SetFmlaRelation L P) (T : Set (L.Term P)) : Prop :=
  ∀ φ : L.Term P, R T φ → φ ∈ T

/-- Definitional expansion of `IsTheory`. -/
theorem isTheory_def (R : SetFmlaRelation L P) (T : Set (L.Term P)) :
    IsTheory R T = (∀ φ : L.Term P, R T φ → φ ∈ T) := rfl

/-- Membership characterization for `IsTheory`. -/
@[simp, grind =]
theorem isTheory_iff {R : SetFmlaRelation L P} {T : Set (L.Term P)} :
    IsTheory R T ↔ ∀ φ : L.Term P, R T φ → φ ∈ T := Iff.rfl

/-- `Set.univ` is always an `R`-theory. -/
theorem isTheory_univ (R : SetFmlaRelation L P) : IsTheory R Set.univ := fun _ _ ↦ trivial

/-- If `R` has no theorems (`∀ φ, ¬ R ∅ φ`), then `∅` is an `R`-theory. -/
theorem isTheory_empty_of_no_theorems {R : SetFmlaRelation L P} (h : ∀ φ : L.Term P, ¬ R ∅ φ) :
    IsTheory R ∅ := fun φ hφ ↦ absurd hφ (h φ)

/-- Congruence-system conditions on `Δ : Fin k → L.Term (Fin 2)` relative to `R`: reflexivity,
symmetry, transitivity, and compatibility with all function symbols of `L`. -/
structure HasEquivCongruence (R : SetFmlaRelation L P) {k : ℕ}
    (Δ : Fin k → L.Term (Fin 2)) : Prop where
  /-- Reflexivity: `∅ ⊢_R Δⱼ(φ, φ)`. -/
  refl : ∀ (φ : L.Term P) (j : Fin k), R ∅ ((Δ j).applyBin φ φ)
  /-- Symmetry: `Δ(φ, ψ) ⊢_R Δⱼ(ψ, φ)`. -/
  symm : ∀ (φ ψ : L.Term P) (j : Fin k), R (equivFmlSet Δ φ ψ) ((Δ j).applyBin ψ φ)
  /-- Transitivity: `Δ(φ, ψ), Δ(ψ, χ) ⊢_R Δⱼ(φ, χ)`. -/
  trans : ∀ (φ ψ χ : L.Term P) (j : Fin k),
    R (equivFmlSet Δ φ ψ ∪ equivFmlSet Δ ψ χ) ((Δ j).applyBin φ χ)
  /-- Function congruence: `⋃ i, Δ(sᵢ, tᵢ) ⊢_R Δⱼ(f s, f t)`. -/
  func : ∀ {n : ℕ} (f : L.Functions n) (ts₁ ts₂ : Fin n → L.Term P) (j : Fin k),
    R (⋃ i : Fin n, equivFmlSet Δ (ts₁ i) (ts₂ i))
      ((Δ j).applyBin (Term.func f ts₁) (Term.func f ts₂))

/-- Tarski congruence `Θ_Δ(Γ)` on `L.Term P` induced by an equivalence system `Δ` over a
`SetFmlaLogic R`. -/
def tarskiCongruence (R : SetFmlaRelation L P) [IsSetFmlaLogic R] {k : ℕ}
    (Δ : Fin k → L.Term (Fin 2)) (hΔ : HasEquivCongruence R Δ) (Γ : Set (L.Term P)) :
    L.Congruence (L.Term P) where
  r φ ψ := ∀ j : Fin k, R Γ ((Δ j).applyBin φ ψ)
  iseqv :=
    { refl := fun φ j ↦ IsSetFmlaLogic.mono (hΔ.refl φ j) (Set.empty_subset _)
      symm := fun {φ ψ} h j ↦ IsSetFmlaLogic.trans (hΔ.symm φ ψ j) fun χ hχ ↦ by
        rcases hχ with ⟨j', rfl⟩
        exact h j'
      trans := fun {φ ψ χ} h₁ h₂ j ↦ IsSetFmlaLogic.trans (hΔ.trans φ ψ χ j) fun ξ hξ ↦ by
        rcases hξ with ⟨j', rfl⟩ | ⟨j', rfl⟩
        · exact h₁ j'
        · exact h₂ j' }
  fun_equiv' := fun {n} f {ts₁ ts₂} h j ↦
    IsSetFmlaLogic.trans (hΔ.func f ts₁ ts₂ j) fun ξ hξ ↦ by
      simp only [Set.mem_iUnion, mem_equivFmlSet_iff] at hξ
      rcases hξ with ⟨i, j', rfl⟩
      exact h i j'

/-- Equivalence characterization for `tarskiCongruence`. -/
@[simp, grind =]
theorem tarskiCongruence_rel (R : SetFmlaRelation L P) [IsSetFmlaLogic R] {k : ℕ}
    (Δ : Fin k → L.Term (Fin 2)) (hΔ : HasEquivCongruence R Δ) (Γ : Set (L.Term P))
    (φ ψ : L.Term P) :
    tarskiCongruence R Δ hΔ Γ φ ψ ↔ ∀ j : Fin k, R Γ ((Δ j).applyBin φ ψ) := Iff.rfl

/-- Substitute `φ : L.Term P` into the distinguished slot `Sum.inl ()` of a term context
`c : L.Term (Unit ⊕ P)`, leaving all `Sum.inr p` variables intact. -/
def substHole (φ : L.Term P) (c : L.Term (Unit ⊕ P)) : L.Term P :=
  c.subst (Sum.elim (fun _ ↦ φ) Term.var)

/-- Definitional expansion of `substHole`. -/
theorem substHole_def (φ : L.Term P) (c : L.Term (Unit ⊕ P)) :
    substHole φ c = c.subst (Sum.elim (fun _ ↦ φ) Term.var) := rfl

@[simp] theorem substHole_var_inl (φ : L.Term P) :
    substHole φ (Term.var (Sum.inl ())) = φ := rfl

@[simp] theorem substHole_var_inr (φ : L.Term P) (p : P) :
    substHole φ (Term.var (Sum.inr p)) = Term.var p := rfl

@[simp] theorem substHole_func (φ : L.Term P) {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term (Unit ⊕ P)) :
    substHole φ (Term.func f ts) = Term.func f (fun i ↦ substHole φ (ts i)) := rfl

/-- Realization of `substHole φ c` evaluates `c` at `Sum.elim (fun _ ↦ φ.realize v) v`. -/
@[simp, grind =]
theorem realize_substHole {M : Type*} [L.Structure M] (φ : L.Term P)
    (c : L.Term (Unit ⊕ P)) (v : P → M) :
    (substHole φ c).realize v = c.realize (Sum.elim (fun _ ↦ φ.realize v) v) := by
  simp only [substHole_def, Term.realize_subst]
  congr 1
  funext x
  cases x <;> rfl

/-- Substituting `φ` into a relabeled `Sum.inr t` yields `t` back unchanged. -/
@[simp]
theorem substHole_relabel_inr (φ t : L.Term P) :
    substHole φ (t.relabel Sum.inr) = t := by
  induction t with
  | var p => rfl
  | func f ts ih =>
    change (Term.func f fun i ↦ (ts i).relabel Sum.inr).subst (Sum.elim (fun _ ↦ φ) Term.var) =
      Term.func f ts
    simp only [Term.subst]
    congr 1
    funext i
    exact ih i

private lemma substHole_step_aux (T : Set (L.Term P)) {n : ℕ} (f : L.Functions n)
    (ts₁ ts₂ : Fin n → L.Term P) (c : L.Term (Unit ⊕ P)) :
    ∀ k ≤ n,
      (∀ i : Fin n, ∀ d : L.Term (Unit ⊕ P),
        substHole (ts₁ i) d ∈ T ↔ substHole (ts₂ i) d ∈ T) →
      (substHole (Term.func f ts₁) c ∈ T ↔
        substHole (Term.func f fun i : Fin n ↦ if i.1 < k then ts₂ i else ts₁ i) c ∈ T) := by
  intro k hk hts
  induction k with
  | zero =>
    have hfun : (fun i : Fin n ↦ if i.1 < 0 then ts₂ i else ts₁ i) = ts₁ := by
      funext i
      simp only [Nat.not_lt_zero, ↓reduceIte]
    rw [hfun]
  | succ k ih =>
    have hk' : k < n := hk
    have ihk := ih (Nat.le_of_lt hk')
    let kFin : Fin n := ⟨k, hk'⟩
    let cStep : L.Term (Unit ⊕ P) :=
      c.subst (Sum.elim (fun _ ↦ Term.func f fun i : Fin n ↦
        if i.1 < k then (ts₂ i).relabel Sum.inr
        else if i = kFin then Term.var (Sum.inl ())
        else (ts₁ i).relabel Sum.inr) (fun p ↦ Term.var (Sum.inr p)))
    have eval_step : ∀ u : L.Term P,
        substHole u cStep =
          substHole (Term.func f fun i : Fin n ↦
            if i.1 < k then ts₂ i else if i = kFin then u else ts₁ i) c := by
      intro u
      simp only [substHole_def, cStep, Term.subst_subst]
      congr 1
      funext x
      cases x with
      | inl _ =>
        change (Term.func f fun i : Fin n ↦ _).subst (Sum.elim (fun _ ↦ u) Term.var) =
          Term.func f fun i : Fin n ↦
            if i.1 < k then ts₂ i else if i = kFin then u else ts₁ i
        simp only [Term.subst]
        congr 1
        funext i
        by_cases hlt : i.1 < k
        · simp only [hlt, ↓reduceIte]; exact substHole_relabel_inr u (ts₂ i)
        · simp only [hlt, ↓reduceIte]
          by_cases heq : i = kFin
          · simp only [heq, ↓reduceIte]; rfl
          · simp only [heq, ↓reduceIte]; exact substHole_relabel_inr u (ts₁ i)
      | inr p => rfl
    have hstep := hts kFin cStep
    rw [eval_step (ts₁ kFin), eval_step (ts₂ kFin)] at hstep
    have hL : (fun i : Fin n ↦ if i.1 < k then ts₂ i else if i = kFin then ts₁ kFin else ts₁ i) =
        fun i : Fin n ↦ if i.1 < k then ts₂ i else ts₁ i := by
      funext i
      by_cases hlt : i.1 < k
      · simp only [hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        split_ifs with heq
        · subst heq; rfl
        · rfl
    have hR : (fun i : Fin n ↦ if i.1 < k then ts₂ i else if i = kFin then ts₂ kFin else ts₁ i) =
        fun i : Fin n ↦ if i.1 < k + 1 then ts₂ i else ts₁ i := by
      funext i
      by_cases hlt : i.1 < k
      · simp only [hlt, ↓reduceIte, Nat.lt_succ_of_lt hlt]
      · have hlt_iff : i.1 < k + 1 ↔ i = kFin := by
          constructor
          · intro h
            exact Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp h) (Nat.not_lt.mp hlt))
          · rintro rfl; exact Nat.lt_succ_self _
        simp only [hlt, ↓reduceIte, hlt_iff]
        split_ifs with heq
        · subst heq; rfl
        · rfl
    rw [hL, hR] at hstep
    exact ihk.trans hstep

/-- The Leibniz congruence `Ω(T)` on the term algebra `L.Term P` associated to a formula set
`T : Set (L.Term P)`: the largest `L`-congruence on `L.Term P` compatible with `T`. -/
def leibnizCongruence (L : Language.{u, v}) {P : Type w} (T : Set (L.Term P)) :
    L.Congruence (L.Term P) where
  r φ ψ := ∀ c : L.Term (Unit ⊕ P), substHole φ c ∈ T ↔ substHole ψ c ∈ T
  iseqv :=
    { refl := fun _ _ ↦ Iff.rfl
      symm := fun h c ↦ (h c).symm
      trans := fun h₁ h₂ c ↦ (h₁ c).trans (h₂ c) }
  fun_equiv' := fun {n} f {ts₁ ts₂} h c ↦ by
    change substHole (Term.func f ts₁) c ∈ T ↔ substHole (Term.func f ts₂) c ∈ T
    have hfin := substHole_step_aux T f ts₁ ts₂ c n (le_refl n) h
    have heq : (fun i : Fin n ↦ if i.1 < n then ts₂ i else ts₁ i) = ts₂ := by
      funext i; simp only [i.2, ↓reduceIte]
    rwa [heq] at hfin

/-- Definitional characterization of `leibnizCongruence`. -/
@[simp, grind =]
theorem leibnizCongruence_rel (L : Language.{u, v}) {P : Type w} (T : Set (L.Term P))
    (φ ψ : L.Term P) :
    leibnizCongruence L T φ ψ ↔ ∀ c : L.Term (Unit ⊕ P), substHole φ c ∈ T ↔ substHole ψ c ∈ T :=
  Iff.rfl

/-- A congruence `θ` on `L.Term P` is compatible with `T` if `θ φ ψ → (φ ∈ T → ψ ∈ T)`. -/
def IsCompatibleWith (θ : L.Congruence (L.Term P)) (T : Set (L.Term P)) : Prop :=
  ∀ ⦃φ ψ : L.Term P⦄, θ φ ψ → φ ∈ T → ψ ∈ T

/-- Definitional expansion of `IsCompatibleWith`. -/
theorem isCompatibleWith_def (θ : L.Congruence (L.Term P)) (T : Set (L.Term P)) :
    IsCompatibleWith θ T = (∀ ⦃φ ψ : L.Term P⦄, θ φ ψ → φ ∈ T → ψ ∈ T) := rfl

/-- Membership characterization for `IsCompatibleWith`. -/
@[simp, grind =]
theorem isCompatibleWith_iff {θ : L.Congruence (L.Term P)} {T : Set (L.Term P)} :
    IsCompatibleWith θ T ↔ ∀ ⦃φ ψ : L.Term P⦄, θ φ ψ → φ ∈ T → ψ ∈ T := Iff.rfl

/-- `leibnizCongruence L T` is compatible with `T`. -/
theorem leibnizCongruence_isCompatibleWith (T : Set (L.Term P)) :
    IsCompatibleWith (leibnizCongruence L T) T := by
  intro φ ψ h hφ
  exact (h (Term.var (Sum.inl ()))).mp hφ

private lemma congruence_substHole {θ : L.Congruence (L.Term P)} {φ ψ : L.Term P}
    (h : θ φ ψ) : ∀ c : L.Term (Unit ⊕ P), θ (substHole φ c) (substHole ψ c)
  | .var (Sum.inl ()) => h
  | .var (Sum.inr p) => θ.refl (Term.var p)
  | .func f ts => θ.fun_equiv f fun i ↦ congruence_substHole h (ts i)

/-- `leibnizCongruence L T` is the largest congruence on `L.Term P` compatible with `T`. -/
theorem le_leibnizCongruence_of_isCompatibleWith {θ : L.Congruence (L.Term P)} {T : Set (L.Term P)}
    (hcompat : IsCompatibleWith θ T) : θ ≤ leibnizCongruence L T := by
  intro φ ψ hφψ c
  have hc := congruence_substHole hφψ c
  exact ⟨hcompat hc, hcompat (θ.symm hc)⟩

/-- `leibnizCongruence L Set.univ = ⊤`. -/
@[simp]
theorem leibnizCongruence_univ (L : Language.{u, v}) (P : Type w) :
    leibnizCongruence L (Set.univ : Set (L.Term P)) = ⊤ := by
  ext φ ψ; simp

/-- `leibnizCongruence L ∅ = ⊤`. -/
@[simp]
theorem leibnizCongruence_empty (L : Language.{u, v}) (P : Type w) :
    leibnizCongruence L (∅ : Set (L.Term P)) = ⊤ := by
  ext φ ψ; simp

/-- Kernel of `h : L.Term P →[L] A` is always contained in `leibnizCongruence L (h ⁻¹' D)`. -/
theorem ker_le_leibnizCongruence_preimage {A : Type*} [L.Structure A]
    (h : L.Term P →[L] A) (D : Set A) :
    Congruence.ker h ≤ leibnizCongruence L (h ⁻¹' D) := by
  refine le_leibnizCongruence_of_isCompatibleWith ?_
  intro φ ψ hker hφ
  change h ψ ∈ D
  rw [← hker]
  exact hφ

end TarskiAndLeibniz

end AlgebraicLogic
