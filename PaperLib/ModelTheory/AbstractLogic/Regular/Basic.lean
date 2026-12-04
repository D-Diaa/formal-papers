module

public import PaperLib.ModelTheory.AbstractLogic.Regular.Defs

/-!
# Derived Closure Properties, Expressive Invariance, and Formula Relativization

Derived Boolean and quantifier closure properties of abstract logics, invariance of all closure
and regularity classes under `AbstractLogic.ExpressivelyEquiv`, and recursive formula
relativizations to substructures for finitary (`BoundedFormula.relativize`) and infinitary
(`BoundedFormulaInf.relativize`) formulas.

## Main declarations

- `FirstOrder.Language.AbstractLogic.instIsDisjunctionClosedOfIsBooleanClosed`,
  `FirstOrder.Language.AbstractLogic.IsBooleanClosed.exists_imp`,
  `FirstOrder.Language.AbstractLogic.IsBooleanClosed.exists_bot`,
  `FirstOrder.Language.AbstractLogic.IsBooleanClosed.exists_finset_conj`,
  `FirstOrder.Language.AbstractLogic.IsBooleanClosed.exists_finite_conj`,
  `FirstOrder.Language.AbstractLogic.IsBooleanClosed.exists_finset_disj`,
  `FirstOrder.Language.AbstractLogic.IsBooleanClosed.exists_finite_disj`,
  `FirstOrder.Language.AbstractLogic.instIsUniversallyClosedOfIsNegationClosed`
- `FirstOrder.Language.AbstractLogic.ExpressivelyEquiv.isNegationClosed_iff`,
  `FirstOrder.Language.AbstractLogic.ExpressivelyEquiv.isConjunctionClosed_iff`,
  `FirstOrder.Language.AbstractLogic.ExpressivelyEquiv.isDisjunctionClosed_iff`,
  `FirstOrder.Language.AbstractLogic.ExpressivelyEquiv.hasTopSentence_iff`,
  `FirstOrder.Language.AbstractLogic.ExpressivelyEquiv.isBooleanClosed_iff`,
  `FirstOrder.Language.AbstractLogic.ExpressivelyEquiv.isExistentiallyClosed_iff`,
  `FirstOrder.Language.AbstractLogic.ExpressivelyEquiv.isUniversallyClosed_iff`,
  `FirstOrder.Language.AbstractLogic.ExpressivelyEquiv.hasFiniteOccurrence_iff`,
  `FirstOrder.Language.AbstractLogic.ExpressivelyEquiv.hasRelativization_iff`,
  `FirstOrder.Language.AbstractLogic.ExpressivelyEquiv.isRegular_iff`
- `FirstOrder.Language.BoundedFormula.relativize`,
  `FirstOrder.Language.BoundedFormula.realize_relativize_iff`,
  `FirstOrder.Language.Sentence.realize_relativize_iff`,
  `FirstOrder.Language.BoundedFormulaInf.relativize`,
  `FirstOrder.Language.BoundedFormulaInf.realize_relativize_iff`,
  `FirstOrder.Language.SentenceInf.realize_relativize_iff`
-/

@[expose] public section

open FirstOrder

namespace FirstOrder.Language

universe u v w s s₁ s₂ uι uα

/-! ### 1. Derived Closure Operations and Expressive Permanence -/

namespace AbstractLogic

section DerivedClosures

variable {ℒ : AbstractLogic.{u, v, w, s}} {L : Language.{u, v}}

/-- Every Boolean-closed abstract logic is disjunction-closed via De Morgan's law. -/
instance instIsDisjunctionClosedOfIsBooleanClosed [ℒ.IsBooleanClosed] :
    ℒ.IsDisjunctionClosed where
  exists_disj φ₁ φ₂ := by
    obtain ⟨nφ₁, hn₁⟩ := IsNegationClosed.exists_neg (ℒ := ℒ) φ₁
    obtain ⟨nφ₂, hn₂⟩ := IsNegationClosed.exists_neg (ℒ := ℒ) φ₂
    obtain ⟨c, hc⟩ := IsConjunctionClosed.exists_conj (ℒ := ℒ) nφ₁ nφ₂
    obtain ⟨ψ, hψ⟩ := IsNegationClosed.exists_neg (ℒ := ℒ) c
    exact ⟨ψ, fun M _ ↦ by rw [hψ M, hc M, hn₁ M, hn₂ M]; tauto⟩

/-- Every Boolean-closed abstract logic is closed under material implication. -/
theorem IsBooleanClosed.exists_imp [ℒ.IsBooleanClosed] (φ₁ φ₂ : ℒ.Sentence L) :
    ∃ χ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M],
      ℒ.Realize M χ ↔ (ℒ.Realize M φ₁ → ℒ.Realize M φ₂) := by
  obtain ⟨nφ₂, hn₂⟩ := IsNegationClosed.exists_neg (ℒ := ℒ) φ₂
  obtain ⟨c, hc⟩ := IsConjunctionClosed.exists_conj (ℒ := ℒ) φ₁ nφ₂
  obtain ⟨χ, hχ⟩ := IsNegationClosed.exists_neg (ℒ := ℒ) c
  exact ⟨χ, fun M _ ↦ by rw [hχ M, hc M, hn₂ M]; tauto⟩

/-- Every Boolean-closed abstract logic contains a falsum sentence $\bot_{\mathcal{L}}$ realized in
no `L`-structure in `Type w`. -/
theorem IsBooleanClosed.exists_bot [ℒ.IsBooleanClosed] (L : Language.{u, v}) :
    ∃ β : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M], ¬ ℒ.Realize M β := by
  obtain ⟨τ, hτ⟩ := HasTopSentence.exists_top (ℒ := ℒ) L
  obtain ⟨β, hβ⟩ := IsNegationClosed.exists_neg (ℒ := ℒ) τ
  exact ⟨β, fun M _ ↦ by rw [hβ M, not_not]; exact hτ M⟩

/-- Every Boolean-closed abstract logic is closed under `Finset`-indexed conjunctions. -/
theorem IsBooleanClosed.exists_finset_conj [ℒ.IsBooleanClosed] {ι : Type*} (s : Finset ι)
    (f : ι → ℒ.Sentence L) :
    ∃ χ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M],
      ℒ.Realize M χ ↔ ∀ i ∈ s, ℒ.Realize M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨τ, hτ⟩ := HasTopSentence.exists_top (ℒ := ℒ) L
    exact ⟨τ, fun M _ ↦ ⟨fun _ i hi ↦ (Finset.notMem_empty i hi).elim, fun _ ↦ hτ M⟩⟩
  | insert a s _ ih =>
    obtain ⟨χ₀, hχ₀⟩ := ih
    obtain ⟨χ, hχ⟩ := IsConjunctionClosed.exists_conj (ℒ := ℒ) (f a) χ₀
    exact ⟨χ, fun M _ ↦ by rw [hχ M, hχ₀ M, Finset.forall_mem_insert]⟩

/-- Every Boolean-closed abstract logic is closed under finite-set conjunctions. -/
theorem IsBooleanClosed.exists_finite_conj [ℒ.IsBooleanClosed] {s : Set (ℒ.Sentence L)}
    (hs : s.Finite) :
    ∃ χ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M],
      ℒ.Realize M χ ↔ ℒ.ModelsTheory M s := by
  obtain ⟨χ, hχ⟩ := IsBooleanClosed.exists_finset_conj (ℒ := ℒ) hs.toFinset id
  refine ⟨χ, fun M _ ↦ (hχ M).trans ?_⟩
  rw [ℒ.modelsTheory_iff]
  exact ⟨fun h φ hφ ↦ h φ (hs.mem_toFinset.mpr hφ), fun h φ hφ ↦ h φ (hs.mem_toFinset.mp hφ)⟩

/-- Every Boolean-closed abstract logic is closed under `Finset`-indexed disjunctions. -/
theorem IsBooleanClosed.exists_finset_disj [ℒ.IsBooleanClosed] {ι : Type*} (s : Finset ι)
    (f : ι → ℒ.Sentence L) :
    ∃ χ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M],
      ℒ.Realize M χ ↔ ∃ i ∈ s, ℒ.Realize M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨β, hβ⟩ := IsBooleanClosed.exists_bot (ℒ := ℒ) L
    exact ⟨β, fun M _ ↦ ⟨fun h ↦ (hβ M h).elim, fun ⟨i, hi, _⟩ ↦ (Finset.notMem_empty i hi).elim⟩⟩
  | insert a s _ ih =>
    obtain ⟨χ₀, hχ₀⟩ := ih
    obtain ⟨χ, hχ⟩ := IsDisjunctionClosed.exists_disj (ℒ := ℒ) (f a) χ₀
    exact ⟨χ, fun M _ ↦ by rw [hχ M, hχ₀ M, Finset.exists_mem_insert]⟩

/-- Every Boolean-closed abstract logic is closed under finite-set disjunctions. -/
theorem IsBooleanClosed.exists_finite_disj [ℒ.IsBooleanClosed] {s : Set (ℒ.Sentence L)}
    (hs : s.Finite) :
    ∃ χ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M],
      ℒ.Realize M χ ↔ ∃ φ ∈ s, ℒ.Realize M φ := by
  obtain ⟨χ, hχ⟩ := IsBooleanClosed.exists_finset_disj (ℒ := ℒ) hs.toFinset id
  exact ⟨χ, fun M _ ↦ (hχ M).trans ⟨fun ⟨φ, hφ, hr⟩ ↦ ⟨φ, hs.mem_toFinset.mp hφ, hr⟩,
    fun ⟨φ, hφ, hr⟩ ↦ ⟨φ, hs.mem_toFinset.mpr hφ, hr⟩⟩⟩

/-- Any negation-closed and existentially closed abstract logic is universally closed via
$\forall c\,\varphi \equiv \neg\exists c\,\neg\varphi$. -/
instance instIsUniversallyClosedOfIsNegationClosed [ℒ.IsNegationClosed]
    [ℒ.IsExistentiallyClosed] : ℒ.IsUniversallyClosed where
  exists_all φ := by
    obtain ⟨nφ, hnφ⟩ := IsNegationClosed.exists_neg (ℒ := ℒ) φ
    obtain ⟨eφ, heφ⟩ := IsExistentiallyClosed.exists_ex (ℒ := ℒ) nφ
    obtain ⟨ψ, hψ⟩ := IsNegationClosed.exists_neg (ℒ := ℒ) eφ
    refine ⟨ψ, fun M _ ↦ ?_⟩
    rw [hψ M, heφ M]; push Not
    exact forall_congr' fun a ↦ by have h := @hnφ M (singleConstExpansion M a); tauto

end DerivedClosures

section ExpressiveInvariance

variable {ℒ₁ : AbstractLogic.{u, v, w, s₁}} {ℒ₂ : AbstractLogic.{u, v, w, s₂}}

private theorem isNegationClosed_of_equiv (h : ℒ₁.ExpressivelyEquiv ℒ₂) [ℒ₁.IsNegationClosed] :
    ℒ₂.IsNegationClosed where
  exists_neg φ := by
    obtain ⟨φ₁, hφ₁⟩ := h.2 φ; obtain ⟨ψ₁, hψ₁⟩ := IsNegationClosed.exists_neg (ℒ := ℒ₁) φ₁
    obtain ⟨ψ, hψ⟩ := h.1 ψ₁
    exact ⟨ψ, fun M _ ↦ (hψ M).symm.trans ((hψ₁ M).trans (not_congr (hφ₁ M).symm))⟩

/-- Negation closure is invariant under expressive equivalence of abstract logics. -/
theorem ExpressivelyEquiv.isNegationClosed_iff (h : ℒ₁.ExpressivelyEquiv ℒ₂) :
    ℒ₁.IsNegationClosed ↔ ℒ₂.IsNegationClosed :=
  ⟨fun _ ↦ isNegationClosed_of_equiv h, fun _ ↦ isNegationClosed_of_equiv h.symm⟩

private theorem isConjunctionClosed_of_equiv (h : ℒ₁.ExpressivelyEquiv ℒ₂)
    [ℒ₁.IsConjunctionClosed] : ℒ₂.IsConjunctionClosed where
  exists_conj φ₁ φ₂ := by
    obtain ⟨θ₁, hθ₁⟩ := h.2 φ₁; obtain ⟨θ₂, hθ₂⟩ := h.2 φ₂
    obtain ⟨χ₁, hχ₁⟩ := IsConjunctionClosed.exists_conj (ℒ := ℒ₁) θ₁ θ₂; obtain ⟨χ, hχ⟩ := h.1 χ₁
    exact ⟨χ, fun M _ ↦ (hχ M).symm.trans ((hχ₁ M).trans ((hθ₁ M).symm.and (hθ₂ M).symm))⟩

/-- Conjunction closure is invariant under expressive equivalence of abstract logics. -/
theorem ExpressivelyEquiv.isConjunctionClosed_iff (h : ℒ₁.ExpressivelyEquiv ℒ₂) :
    ℒ₁.IsConjunctionClosed ↔ ℒ₂.IsConjunctionClosed :=
  ⟨fun _ ↦ isConjunctionClosed_of_equiv h, fun _ ↦ isConjunctionClosed_of_equiv h.symm⟩

private theorem isDisjunctionClosed_of_equiv (h : ℒ₁.ExpressivelyEquiv ℒ₂)
    [ℒ₁.IsDisjunctionClosed] : ℒ₂.IsDisjunctionClosed where
  exists_disj φ₁ φ₂ := by
    obtain ⟨θ₁, hθ₁⟩ := h.2 φ₁; obtain ⟨θ₂, hθ₂⟩ := h.2 φ₂
    obtain ⟨χ₁, hχ₁⟩ := IsDisjunctionClosed.exists_disj (ℒ := ℒ₁) θ₁ θ₂; obtain ⟨χ, hχ⟩ := h.1 χ₁
    exact ⟨χ, fun M _ ↦ (hχ M).symm.trans ((hχ₁ M).trans ((hθ₁ M).symm.or (hθ₂ M).symm))⟩

/-- Disjunction closure is invariant under expressive equivalence of abstract logics. -/
theorem ExpressivelyEquiv.isDisjunctionClosed_iff (h : ℒ₁.ExpressivelyEquiv ℒ₂) :
    ℒ₁.IsDisjunctionClosed ↔ ℒ₂.IsDisjunctionClosed :=
  ⟨fun _ ↦ isDisjunctionClosed_of_equiv h, fun _ ↦ isDisjunctionClosed_of_equiv h.symm⟩

private theorem hasTopSentence_of_equiv (h : ℒ₁.ExpressivelyEquiv ℒ₂) [ℒ₁.HasTopSentence] :
    ℒ₂.HasTopSentence where
  exists_top L := by
    obtain ⟨τ₁, hτ₁⟩ := HasTopSentence.exists_top (ℒ := ℒ₁) L; obtain ⟨τ, hτ⟩ := h.1 τ₁
    exact ⟨τ, fun M _ ↦ (hτ M).mp (hτ₁ M)⟩

/-- Existence of a verum sentence is invariant under expressive equivalence of abstract logics. -/
theorem ExpressivelyEquiv.hasTopSentence_iff (h : ℒ₁.ExpressivelyEquiv ℒ₂) :
    ℒ₁.HasTopSentence ↔ ℒ₂.HasTopSentence :=
  ⟨fun _ ↦ hasTopSentence_of_equiv h, fun _ ↦ hasTopSentence_of_equiv h.symm⟩

/-- Boolean closure is invariant under expressive equivalence of abstract logics. -/
theorem ExpressivelyEquiv.isBooleanClosed_iff (h : ℒ₁.ExpressivelyEquiv ℒ₂) :
    ℒ₁.IsBooleanClosed ↔ ℒ₂.IsBooleanClosed := by
  rw [AbstractLogic.isBooleanClosed_iff, AbstractLogic.isBooleanClosed_iff,
    h.isNegationClosed_iff, h.isConjunctionClosed_iff, h.hasTopSentence_iff]

private theorem isExistentiallyClosed_of_equiv (h : ℒ₁.ExpressivelyEquiv ℒ₂)
    [ℒ₁.IsExistentiallyClosed] : ℒ₂.IsExistentiallyClosed where
  exists_ex φ := by
    obtain ⟨φ₁, hφ₁⟩ := h.2 φ; obtain ⟨ψ₁, hψ₁⟩ := IsExistentiallyClosed.exists_ex (ℒ := ℒ₁) φ₁
    obtain ⟨ψ, hψ⟩ := h.1 ψ₁
    exact ⟨ψ, fun M _ ↦ (hψ M).symm.trans
      ((hψ₁ M).trans (exists_congr fun a ↦ (@hφ₁ M (singleConstExpansion M a)).symm))⟩

/-- Existential closure is invariant under expressive equivalence of abstract logics. -/
theorem ExpressivelyEquiv.isExistentiallyClosed_iff (h : ℒ₁.ExpressivelyEquiv ℒ₂) :
    ℒ₁.IsExistentiallyClosed ↔ ℒ₂.IsExistentiallyClosed :=
  ⟨fun _ ↦ isExistentiallyClosed_of_equiv h, fun _ ↦ isExistentiallyClosed_of_equiv h.symm⟩

private theorem isUniversallyClosed_of_equiv (h : ℒ₁.ExpressivelyEquiv ℒ₂)
    [ℒ₁.IsUniversallyClosed] : ℒ₂.IsUniversallyClosed where
  exists_all φ := by
    obtain ⟨φ₁, hφ₁⟩ := h.2 φ; obtain ⟨ψ₁, hψ₁⟩ := IsUniversallyClosed.exists_all (ℒ := ℒ₁) φ₁
    obtain ⟨ψ, hψ⟩ := h.1 ψ₁
    exact ⟨ψ, fun M _ ↦ (hψ M).symm.trans
      ((hψ₁ M).trans (forall_congr' fun a ↦ (@hφ₁ M (singleConstExpansion M a)).symm))⟩

/-- Universal closure is invariant under expressive equivalence of abstract logics. -/
theorem ExpressivelyEquiv.isUniversallyClosed_iff (h : ℒ₁.ExpressivelyEquiv ℒ₂) :
    ℒ₁.IsUniversallyClosed ↔ ℒ₂.IsUniversallyClosed :=
  ⟨fun _ ↦ isUniversallyClosed_of_equiv h, fun _ ↦ isUniversallyClosed_of_equiv h.symm⟩

private theorem hasFiniteOccurrence_of_equiv (h : ℒ₁.ExpressivelyEquiv ℒ₂)
    [ℒ₁.HasFiniteOccurrence] : ℒ₂.HasFiniteOccurrence where
  exists_finite_sublang φ := by
    obtain ⟨φ₁, hφ₁⟩ := h.2 φ
    obtain ⟨F, R, hF, hR, ψ₀, hψ₀⟩ := HasFiniteOccurrence.exists_finite_sublang (ℒ := ℒ₁) φ₁
    obtain ⟨φ₀, hφ₀⟩ := h.1 ψ₀
    exact ⟨F, R, hF, hR, φ₀, fun M _ ↦
      (hφ₁ M).trans ((hψ₀ M).trans (@hφ₀ M ((symbSublangIncl F R).reduct M)))⟩

/-- The finite occurrence property is invariant under expressive equivalence of abstract logics. -/
theorem ExpressivelyEquiv.hasFiniteOccurrence_iff (h : ℒ₁.ExpressivelyEquiv ℒ₂) :
    ℒ₁.HasFiniteOccurrence ↔ ℒ₂.HasFiniteOccurrence :=
  ⟨fun _ ↦ hasFiniteOccurrence_of_equiv h, fun _ ↦ hasFiniteOccurrence_of_equiv h.symm⟩

private theorem hasRelativization_of_equiv (h : ℒ₁.ExpressivelyEquiv ℒ₂)
    [ℒ₁.HasRelativization] : ℒ₂.HasRelativization where
  exists_relativize φ := by
    obtain ⟨φ₁, hφ₁⟩ := h.2 φ; obtain ⟨ψ₁, hψ₁⟩ := HasRelativization.exists_relativize (ℒ := ℒ₁) φ₁
    obtain ⟨ψ, hψ⟩ := h.1 ψ₁
    exact ⟨ψ, fun M _ A ↦
      (@hψ M (withUnaryPredStructure M (A : Set M))).symm.trans ((hψ₁ M A).trans (hφ₁ A).symm)⟩

/-- The relativization property is invariant under expressive equivalence of abstract logics. -/
theorem ExpressivelyEquiv.hasRelativization_iff (h : ℒ₁.ExpressivelyEquiv ℒ₂) :
    ℒ₁.HasRelativization ↔ ℒ₂.HasRelativization :=
  ⟨fun _ ↦ hasRelativization_of_equiv h, fun _ ↦ hasRelativization_of_equiv h.symm⟩

/-- Regularity is invariant under expressive equivalence of abstract logics. -/
theorem ExpressivelyEquiv.isRegular_iff (h : ℒ₁.ExpressivelyEquiv ℒ₂) :
    ℒ₁.IsRegular ↔ ℒ₂.IsRegular := by
  rw [AbstractLogic.isRegular_iff, AbstractLogic.isRegular_iff, h.isBooleanClosed_iff,
    h.isExistentiallyClosed_iff, h.hasRelativization_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hle ↦ hle.trans h.1, fun hle ↦ hle.trans h.2⟩

end ExpressiveInvariance

end AbstractLogic

/-! ### 2. Explicit Formula Relativizations to Substructures -/

section FormulaRelativization

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα}

private lemma subtype_realize_term_withUnaryPred {M : Type w} [L.Structure M]
    (A : L.Substructure M) (t : L.Term α) (v : α → A) :
    ((t.realize v : A) : M) =
      @Term.realize (withUnaryPred L) M (withUnaryPredStructure M (A : Set M)) α
        (fun a ↦ (v a : M)) ((lhomWithUnaryPred L).onTerm t) := by
  have h1 : ((t.realize v : A) : M) = t.realize (fun a ↦ (v a : M)) :=
    (HomClass.realize_term A.subtype).symm
  let : (withUnaryPred L).Structure M := withUnaryPredStructure M (A : Set M)
  have : (lhomWithUnaryPred L).IsExpansionOn M := instIsExpansionOnWithUnaryPredStructure M A
  rw [h1, LHom.realize_onTerm]

namespace BoundedFormula

/-- Relativizes a finitary bounded `L`-formula `φ` to `withUnaryPredSymbol L` in
`withUnaryPred L`. -/
def relativize : ∀ {n : ℕ}, L.BoundedFormula α n → (withUnaryPred L).BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal ((lhomWithUnaryPred L).onTerm t₁) ((lhomWithUnaryPred L).onTerm t₂)
  | _, .rel R ts =>
    .rel ((lhomWithUnaryPred L).onRelation R) fun i ↦ (lhomWithUnaryPred L).onTerm (ts i)
  | _, .imp φ ψ => (relativize φ).imp (relativize ψ)
  | n, .all φ =>
    (BoundedFormula.imp (BoundedFormula.rel (withUnaryPredSymbol L)
      ![Term.var (Sum.inr (Fin.last n))]) (relativize φ)).all

/-- Definitional unfolding of `BoundedFormula.relativize`. -/
theorem relativize_def {n : ℕ} (φ : L.BoundedFormula α n) :
    φ.relativize = match φ with
      | .falsum => .falsum
      | .equal t₁ t₂ =>
        .equal ((lhomWithUnaryPred L).onTerm t₁) ((lhomWithUnaryPred L).onTerm t₂)
      | .rel R ts =>
        .rel ((lhomWithUnaryPred L).onRelation R) fun i ↦ (lhomWithUnaryPred L).onTerm (ts i)
      | .imp φ₁ φ₂ => φ₁.relativize.imp φ₂.relativize
      | @BoundedFormula.all _ _ m θ =>
        (BoundedFormula.imp (BoundedFormula.rel (withUnaryPredSymbol L)
          ![Term.var (Sum.inr (Fin.last m))]) θ.relativize).all := by cases φ <;> rfl

/-- Relativization fixes `BoundedFormula.falsum`. -/
@[simp, grind =] theorem relativize_falsum {n : ℕ} :
    (falsum : L.BoundedFormula α n).relativize = falsum := rfl

/-- Relativization fixes `⊥` on `BoundedFormula`. -/
@[simp, grind =] theorem relativize_bot {n : ℕ} :
    (⊥ : L.BoundedFormula α n).relativize = ⊥ := rfl

/-- Relativization of an equality atom translates both terms along `lhomWithUnaryPred L`. -/
@[simp, grind =] theorem relativize_equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (equal t₁ t₂ : L.BoundedFormula α n).relativize =
      equal ((lhomWithUnaryPred L).onTerm t₁) ((lhomWithUnaryPred L).onTerm t₂) := rfl

/-- Relativization of a relation atom translates the relation and argument terms along
`lhomWithUnaryPred L`. -/
@[simp, grind =] theorem relativize_rel {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts : L.BoundedFormula α n).relativize =
      rel ((lhomWithUnaryPred L).onRelation R) fun i ↦ (lhomWithUnaryPred L).onTerm (ts i) := rfl

/-- Relativization distributes over `BoundedFormula.imp`. -/
@[simp, grind =] theorem relativize_imp {n : ℕ} (φ ψ : L.BoundedFormula α n) :
    (φ.imp ψ).relativize = φ.relativize.imp ψ.relativize := rfl

/-- Relativization commutes with `BoundedFormula.not`. -/
@[simp, grind =] theorem relativize_not {n : ℕ} (φ : L.BoundedFormula α n) :
    φ.not.relativize = φ.relativize.not := rfl

/-- Relativization guards universal quantification by `withUnaryPredSymbol L`. -/
@[simp, grind =] theorem relativize_all {n : ℕ} (φ : L.BoundedFormula α (n + 1)) :
    φ.all.relativize = (BoundedFormula.imp (BoundedFormula.rel (withUnaryPredSymbol L)
      ![Term.var (Sum.inr (Fin.last n))]) φ.relativize).all := rfl

/-- Realization of `φ.relativize` in `(M, A)` at coerced tuples from `A : L.Substructure M` is
equivalent to realization of `φ` in `A`. -/
theorem realize_relativize_iff {M : Type w} [L.Structure M] (A : L.Substructure M) {n : ℕ}
    (φ : L.BoundedFormula α n) (v : α → A) (xs : Fin n → A) :
    @BoundedFormula.Realize (withUnaryPred L) M (withUnaryPredStructure M (A : Set M)) α n
        φ.relativize (fun a ↦ (v a : M)) (fun i ↦ (xs i : M)) ↔
      φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    have hsum : (Sum.elim (fun a ↦ (v a : M)) (fun i ↦ (xs i : M))) =
        fun z : α ⊕ Fin _ ↦ ((Sum.elim v xs z : A) : M) := by funext z; cases z <;> rfl
    simp only [relativize_equal, BoundedFormula.Realize, hsum,
      ← subtype_realize_term_withUnaryPred A, Subtype.coe_inj]
  | rel R ts =>
    have hsum : (Sum.elim (fun a ↦ (v a : M)) (fun i ↦ (xs i : M))) =
        fun z : α ⊕ Fin _ ↦ ((Sum.elim v xs z : A) : M) := by funext z; cases z <;> rfl
    simp only [relativize_rel, BoundedFormula.Realize, hsum,
      ← subtype_realize_term_withUnaryPred A]; rfl
  | imp _ _ ihφ ihψ => exact imp_congr (ihφ xs) (ihψ xs)
  | all φ ih =>
    let : (withUnaryPred L).Structure M := withUnaryPredStructure M (A : Set M)
    have hguard (m : M) :
        (BoundedFormula.rel (withUnaryPredSymbol L) ![Term.var (Sum.inr (Fin.last _))]).Realize
          (fun a ↦ (v a : M)) (Fin.snoc (fun i ↦ (xs i : M)) m) ↔ m ∈ A := by
      change @Structure.RelMap (withUnaryPred L) M (withUnaryPredStructure M (A : Set M)) 1
        (withUnaryPredSymbol L) _ ↔ m ∈ A
      exact (withUnaryPredStructure_relMap_inr M (A : Set M) _).trans (by simp)
    simp only [relativize_all, BoundedFormula.realize_all, BoundedFormula.realize_imp, hguard]
    refine ⟨fun h a ↦ ?_, fun h m hm ↦ ?_⟩
    · exact (ih (Fin.snoc xs a)).mp
        ((congrArg (φ.relativize.Realize _) (Fin.comp_snoc Subtype.val xs a)).mpr (h (a : M) a.2))
    · exact Fin.comp_snoc Subtype.val xs ⟨m, hm⟩ ▸ (ih (Fin.snoc xs ⟨m, hm⟩)).mpr (h ⟨m, hm⟩)

end BoundedFormula

/-- Relativization equivalence for finitary sentences on any `L`-substructure `A`. -/
theorem Sentence.realize_relativize_iff {M : Type w} [L.Structure M]
    (A : L.Substructure M) (φ : L.Sentence) :
    @Sentence.Realize (withUnaryPred L) M (withUnaryPredStructure M (A : Set M)) φ.relativize ↔
      A ⊨ φ := by
  let : (withUnaryPred L).Structure M := withUnaryPredStructure M (A : Set M)
  have h := BoundedFormula.realize_relativize_iff A φ Empty.elim default
  rw [Sentence.Realize, Formula.Realize, Sentence.Realize, Formula.Realize]
  have hv1 : (default : Empty → M) = fun a ↦ ((Empty.elim a : A) : M) := Subsingleton.elim _ _
  have hxs1 : (default : Fin 0 → M) = fun i ↦ (((default : Fin 0 → A) i : A) : M) :=
    Subsingleton.elim _ _
  have hv2 : (default : Empty → A) = Empty.elim := Subsingleton.elim _ _
  rw [hv1, hxs1, hv2]; exact h

namespace BoundedFormulaInf

/-- Relativizes an infinitary bounded `L`-formula `φ` to `withUnaryPredSymbol L` in
`withUnaryPred L`. -/
def relativize : ∀ {n : ℕ}, L.BoundedFormulaInf ι α n → (withUnaryPred L).BoundedFormulaInf ι α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal ((lhomWithUnaryPred L).onTerm t₁) ((lhomWithUnaryPred L).onTerm t₂)
  | _, .rel R ts =>
    .rel ((lhomWithUnaryPred L).onRelation R) fun i ↦ (lhomWithUnaryPred L).onTerm (ts i)
  | _, .imp φ ψ => (relativize φ).imp (relativize ψ)
  | n, .all φ =>
    (BoundedFormulaInf.imp (BoundedFormulaInf.rel (ι := ι) (withUnaryPredSymbol L)
      ![Term.var (Sum.inr (Fin.last n))]) (relativize φ)).all
  | _, .iSup φs => .iSup fun i ↦ relativize (φs i)
  | _, .iInf φs => .iInf fun i ↦ relativize (φs i)

/-- Definitional unfolding of `BoundedFormulaInf.relativize`. -/
theorem relativize_def {n : ℕ} (φ : L.BoundedFormulaInf ι α n) :
    φ.relativize = match φ with
      | .falsum => .falsum
      | .equal t₁ t₂ =>
        .equal ((lhomWithUnaryPred L).onTerm t₁) ((lhomWithUnaryPred L).onTerm t₂)
      | .rel R ts =>
        .rel ((lhomWithUnaryPred L).onRelation R) fun i ↦ (lhomWithUnaryPred L).onTerm (ts i)
      | .imp φ₁ φ₂ => φ₁.relativize.imp φ₂.relativize
      | @BoundedFormulaInf.all _ _ _ m θ =>
        (BoundedFormulaInf.imp (BoundedFormulaInf.rel (ι := ι) (withUnaryPredSymbol L)
          ![Term.var (Sum.inr (Fin.last m))]) θ.relativize).all
      | .iSup φs => .iSup fun i ↦ (φs i).relativize
      | .iInf φs => .iInf fun i ↦ (φs i).relativize := by cases φ <;> rfl

/-- Relativization fixes `BoundedFormulaInf.falsum`. -/
@[simp, grind =] theorem relativize_falsum {n : ℕ} :
    (falsum : L.BoundedFormulaInf ι α n).relativize = falsum := rfl

/-- Relativization fixes `⊥` on `BoundedFormulaInf`. -/
@[simp, grind =] theorem relativize_bot {n : ℕ} :
    (⊥ : L.BoundedFormulaInf ι α n).relativize = ⊥ := rfl

/-- Relativization of an infinitary equality atom translates both terms along
`lhomWithUnaryPred L`. -/
@[simp, grind =] theorem relativize_equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    (equal t₁ t₂ : L.BoundedFormulaInf ι α n).relativize =
      equal ((lhomWithUnaryPred L).onTerm t₁) ((lhomWithUnaryPred L).onTerm t₂) := rfl

/-- Relativization of an infinitary relation atom translates the relation and argument terms along
`lhomWithUnaryPred L`. -/
@[simp, grind =] theorem relativize_rel {n l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (rel R ts : L.BoundedFormulaInf ι α n).relativize =
      rel ((lhomWithUnaryPred L).onRelation R) fun i ↦ (lhomWithUnaryPred L).onTerm (ts i) := rfl

/-- Relativization distributes over `BoundedFormulaInf.imp`. -/
@[simp, grind =] theorem relativize_imp {n : ℕ} (φ ψ : L.BoundedFormulaInf ι α n) :
    (φ.imp ψ).relativize = φ.relativize.imp ψ.relativize := rfl

/-- Relativization commutes with `BoundedFormulaInf.not`. -/
@[simp, grind =] theorem relativize_not {n : ℕ} (φ : L.BoundedFormulaInf ι α n) :
    φ.not.relativize = φ.relativize.not := rfl

/-- Relativization guards universal quantification in `BoundedFormulaInf` by
`withUnaryPredSymbol L`. -/
@[simp, grind =] theorem relativize_all {n : ℕ} (φ : L.BoundedFormulaInf ι α (n + 1)) :
    φ.all.relativize = (BoundedFormulaInf.imp (BoundedFormulaInf.rel (ι := ι)
      (withUnaryPredSymbol L) ![Term.var (Sum.inr (Fin.last n))]) φ.relativize).all := rfl

/-- Relativization distributes over `BoundedFormulaInf.iSup`. -/
@[simp, grind =] theorem relativize_iSup {n : ℕ} (φs : ι → L.BoundedFormulaInf ι α n) :
    (iSup φs).relativize = iSup fun i ↦ (φs i).relativize := rfl

/-- Relativization distributes over `BoundedFormulaInf.iInf`. -/
@[simp, grind =] theorem relativize_iInf {n : ℕ} (φs : ι → L.BoundedFormulaInf ι α n) :
    (iInf φs).relativize = iInf fun i ↦ (φs i).relativize := rfl

/-- Realization of `φ.relativize` in `(M, A)` at coerced tuples from `A : L.Substructure M` is
equivalent to realization of `φ` in `A`, for any branching carrier `ι`. -/
theorem realize_relativize_iff {M : Type w} [L.Structure M] (A : L.Substructure M) {n : ℕ}
    (φ : L.BoundedFormulaInf ι α n) (v : α → A) (xs : Fin n → A) :
    @BoundedFormulaInf.Realize (withUnaryPred L) ι α M (withUnaryPredStructure M (A : Set M)) n
        φ.relativize (fun a ↦ (v a : M)) (fun i ↦ (xs i : M)) ↔
      φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    have hsum : (Sum.elim (fun a ↦ (v a : M)) (fun i ↦ (xs i : M))) =
        fun z : α ⊕ Fin _ ↦ ((Sum.elim v xs z : A) : M) := by funext z; cases z <;> rfl
    simp only [relativize_equal, BoundedFormulaInf.Realize, hsum,
      ← subtype_realize_term_withUnaryPred A, Subtype.coe_inj]
  | rel R ts =>
    have hsum : (Sum.elim (fun a ↦ (v a : M)) (fun i ↦ (xs i : M))) =
        fun z : α ⊕ Fin _ ↦ ((Sum.elim v xs z : A) : M) := by funext z; cases z <;> rfl
    simp only [relativize_rel, BoundedFormulaInf.Realize, hsum,
      ← subtype_realize_term_withUnaryPred A]; rfl
  | imp _ _ ihφ ihψ => exact imp_congr (ihφ xs) (ihψ xs)
  | all φ ih =>
    let : (withUnaryPred L).Structure M := withUnaryPredStructure M (A : Set M)
    have hguard (m : M) :
        (BoundedFormulaInf.rel (ι := ι) (withUnaryPredSymbol L)
          ![Term.var (Sum.inr (Fin.last _))]).Realize (fun a ↦ (v a : M))
          (Fin.snoc (fun i ↦ (xs i : M)) m) ↔ m ∈ A := by
      rw [BoundedFormulaInf.realize_rel]
      exact (withUnaryPredStructure_relMap_inr M (A : Set M) _).trans (by simp)
    simp only [relativize_all, BoundedFormulaInf.realize_all, BoundedFormulaInf.realize_imp, hguard]
    refine ⟨fun h a ↦ ?_, fun h m hm ↦ ?_⟩
    · exact (ih (Fin.snoc xs a)).mp
        ((congrArg (φ.relativize.Realize _) (Fin.comp_snoc Subtype.val xs a)).mpr (h (a : M) a.2))
    · exact Fin.comp_snoc Subtype.val xs ⟨m, hm⟩ ▸ (ih (Fin.snoc xs ⟨m, hm⟩)).mpr (h ⟨m, hm⟩)
  | iSup _ ih => exact exists_congr fun i ↦ ih i xs
  | iInf _ ih => exact forall_congr' fun i ↦ ih i xs

end BoundedFormulaInf

/-- Relativization equivalence for infinitary sentences on any `L`-substructure `A`. -/
theorem SentenceInf.realize_relativize_iff {M : Type w} [L.Structure M]
    (A : L.Substructure M) (φ : L.SentenceInf ι) :
    @SentenceInf.Realize (withUnaryPred L) ι φ.relativize M
        (withUnaryPredStructure M (A : Set M)) ↔
      SentenceInf.Realize φ A := by
  let : (withUnaryPred L).Structure M := withUnaryPredStructure M (A : Set M)
  have h := BoundedFormulaInf.realize_relativize_iff A φ Empty.elim default
  rw [SentenceInf.realize_def, FormulaInf.realize_def, SentenceInf.realize_def,
    FormulaInf.realize_def]
  have hv1 : (Empty.elim : Empty → M) = fun a ↦ ((Empty.elim a : A) : M) := Subsingleton.elim _ _
  have hxs1 : (default : Fin 0 → M) = fun i ↦ (((default : Fin 0 → A) i : A) : M) :=
    Subsingleton.elim _ _
  rw [hv1, hxs1]; exact h

end FormulaRelativization

end FirstOrder.Language
