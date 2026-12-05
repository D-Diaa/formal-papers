module

public import PaperLib.ModelTheory.AbstractLogic.Regular.Defs
public import PaperLib.ModelTheory.Semantics.Preservation

import PaperLib.ModelTheory.AbstractLogic.Regular.Basic
import TauCeti.ModelTheory.Infinitary.ConstantAbstraction

/-!
# Canonical Regularity Instances and Closure Separation Witnesses

Canonical regularity and closure instances for `AbstractLogic.firstOrder`,
`AbstractLogic.infinitary`, and `AbstractLogic.omega1`, failure of finite occurrence for
`AbstractLogic.omega1` over `natUnaryLanguage` on `ULift.{w} Bool`, and the positive existential
fragment `AbstractLogic.posExistential` separating conjunction/disjunction/existential/finite-
occurrence closure from negation closure.

## Main declarations

- `FirstOrder.Language.natUnaryLanguage`, `FirstOrder.Language.natUnaryStructure`,
  `FirstOrder.Language.natUnarySymbol`
- `FirstOrder.Language.AbstractLogic.instIsRegularFirstOrder`,
  `FirstOrder.Language.AbstractLogic.instHasFiniteOccurrenceFirstOrder`,
  `FirstOrder.Language.AbstractLogic.instIsRegularInfinitary`,
  `FirstOrder.Language.AbstractLogic.instIsRegularOmega1`,
  `FirstOrder.Language.AbstractLogic.exists_countable_conj_omega1`,
  `FirstOrder.Language.AbstractLogic.exists_countable_disj_omega1`,
  `FirstOrder.Language.AbstractLogic.not_hasFiniteOccurrence_omega1`
- `FirstOrder.Language.AbstractLogic.posExistential`,
  `FirstOrder.Language.AbstractLogic.not_isNegationClosed_posExistential`,
  `FirstOrder.Language.AbstractLogic.exists_nontrivial_regular_and_closure_separations`
-/

@[expose] public section

open FirstOrder

namespace FirstOrder.Language

universe u v w uι

/-! ### 1. Countably Many Unary Predicates Signature -/

/-- Universe-polymorphic relational signature $\mathcal{L}_{\mathbb{N}}$ with countably many unary
predicate symbols `ULift.{v} ℕ`. -/
def natUnaryLanguage.{u', v'} : Language.{u', v'} where
  Functions _ := PEmpty
  Relations | 1 => ULift.{v'} ℕ | 0 => PEmpty | _ + 2 => PEmpty
deriving Language.IsRelational

/-- Function symbols of `natUnaryLanguage` are empty in every arity. -/
@[simp, grind =] theorem natUnaryLanguage_functions (n : ℕ) :
    natUnaryLanguage.{u, v}.Functions n = PEmpty.{u + 1} := rfl

/-- Unary relation symbols of `natUnaryLanguage` are `ULift.{v} ℕ`. -/
@[simp, grind =] theorem natUnaryLanguage_relations_one :
    natUnaryLanguage.{u, v}.Relations 1 = ULift.{v} ℕ := rfl

/-- `natUnaryLanguage` has countably many function symbols across all arities. -/
instance instCountableSigmaFunctionsNatUnaryLanguage :
    Countable (Σ n, natUnaryLanguage.{u, v}.Functions n) :=
  @Function.Injective.countable _ PEmpty.{u + 1} _ (fun s ↦ s.2) fun ⟨_, f⟩ _ _ ↦ f.elim

/-- `natUnaryLanguage` has countably many relation symbols across all arities. -/
instance instCountableSigmaRelationsNatUnaryLanguage :
    Countable (Σ n, natUnaryLanguage.{u, v}.Relations n) := by
  refine Function.Surjective.countable
    (f := fun k : ℕ ↦ (⟨1, ULift.up k⟩ : Σ n, natUnaryLanguage.{u, v}.Relations n)) ?_
  rintro ⟨_ | _ | n, r⟩ <;> [exact r.elim; exact ⟨r.down, rfl⟩; exact r.elim]

/-- Canonical `natUnaryLanguage`-structure on `M` interpreting predicate `k` as `S k : Set M`. -/
@[instance_reducible]
def natUnaryStructure.{u', v', w''} (M : Type w'') (S : ℕ → Set M) :
    natUnaryLanguage.{u', v'}.Structure M where
  funMap f := f.elim
  RelMap {n} r x := match n, r with | 1, ⟨k⟩ => x 0 ∈ S k | 0, r => r.elim | _ + 2, r => r.elim

/-- The `k`-th unary relation symbol of `natUnaryLanguage`. -/
abbrev natUnarySymbol.{u', v'} (k : ℕ) : natUnaryLanguage.{u', v'}.Relations 1 := ULift.up k

/-- Interpretation of the `k`-th unary relation symbol in `natUnaryStructure M S`. -/
@[simp] theorem natUnaryStructure_relMap (M : Type w) (S : ℕ → Set M) (k : ℕ) (x : Fin 1 → M) :
    @Structure.RelMap natUnaryLanguage.{u, v} M (natUnaryStructure M S) 1
      (natUnarySymbol.{u, v} k) x ↔ x 0 ∈ S k := Iff.rfl

/-! ### 2. Canonical Regularity Instances -/

private lemma realize_ex_relabel_constantsVarsEquiv {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (φ : L[[Unit]].Sentence) :
    M ⊨ ((BoundedFormula.constantsVarsEquiv φ).relabel
        (Sum.elim (fun _ : Unit ↦ Sum.inr (0 : Fin 1)) Sum.inl)).ex ↔
      ∃ a : M, @Sentence.Realize (L[[Unit]]) M (singleConstExpansion M a) φ := by
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]
  refine exists_congr fun a ↦ ?_
  let : (constantsOn Unit).Structure M := constantsOn.structure fun _ ↦ a
  rw [BoundedFormula.realize_relabel]
  have hcv := BoundedFormula.realize_constantsVarsEquiv (L := L) (M := M) (α := Unit)
    (φ := φ) (v := default) (xs := default)
  have hv : (Sum.elim (default : Empty → M) (Fin.snoc default a ∘ Fin.castAdd 0) ∘
      Sum.elim (fun _ : Unit ↦ Sum.inr (0 : Fin 1)) Sum.inl) =
      Sum.elim (fun c : Unit ↦ (L.con c : M)) (default : Empty → M) := by
    funext x; rcases x with ⟨⟩ | b <;> [rfl; exact b.elim]
  have hxs : Fin.snoc (default : Fin 0 → M) a ∘ Fin.natAdd 1 = (default : Fin 0 → M) :=
    funext finZeroElim
  rw [hv, hxs, hcv]
  rfl

private lemma realize_ex_relabel_constantsVarsEquiv_inf {L : Language.{u, v}} {ι : Type uι}
    {M : Type w} [L.Structure M] (φ : L[[Unit]].SentenceInf ι) :
    SentenceInf.Realize ((TauCeti.BoundedFormulaInf.relabel
        (Sum.elim (fun _ : Unit ↦ Sum.inr (0 : Fin 1)) Sum.inl)
        (BoundedFormulaInf.constantsVarsEquiv φ)).ex) M ↔
      ∃ a : M, @SentenceInf.Realize (L[[Unit]]) ι φ M (singleConstExpansion M a) := by
  rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_ex]
  refine exists_congr fun a ↦ ?_
  let : (constantsOn Unit).Structure M := constantsOn.structure fun _ ↦ a
  rw [TauCeti.BoundedFormulaInf.realize_relabel]
  have hcv := BoundedFormulaInf.realize_constantsVarsEquiv (L := L) (M := M) (γ := Unit)
    φ Empty.elim default
  have hv : (Sum.elim (Empty.elim : Empty → M) (Fin.snoc default a ∘ Fin.castAdd 0) ∘
      Sum.elim (fun _ : Unit ↦ Sum.inr (0 : Fin 1)) Sum.inl) =
      Sum.elim (fun c : Unit ↦ (L.con c : M)) (Empty.elim : Empty → M) := by
    funext x; rcases x with ⟨⟩ | b <;> [rfl; exact b.elim]
  have hxs : Fin.snoc (default : Fin 0 → M) a ∘ Fin.natAdd 1 = (default : Fin 0 → M) :=
    funext finZeroElim
  rw [hv, hxs, hcv, SentenceInf.realize_def, FormulaInf.realize_def]

namespace AbstractLogic

/-- Finitary first-order logic `AbstractLogic.firstOrder` is negation-closed. -/
instance instIsNegationClosedFirstOrder :
    (AbstractLogic.firstOrder.{u, v, w}).IsNegationClosed where
  exists_neg {L} φ := let φ' : L.Sentence := φ; ⟨Formula.not φ', fun M _ ↦ by
    rw [firstOrder_realize M (Formula.not φ'), firstOrder_realize M φ', Sentence.realize_not]⟩

/-- Finitary first-order logic `AbstractLogic.firstOrder` is conjunction-closed. -/
instance instIsConjunctionClosedFirstOrder :
    (AbstractLogic.firstOrder.{u, v, w}).IsConjunctionClosed where
  exists_conj {L} φ₁ φ₂ := let ψ₁ : L.Sentence := φ₁; let ψ₂ : L.Sentence := φ₂
    ⟨(ψ₁ ⊓ ψ₂ : L.Sentence), fun M _ ↦ by
      rw [firstOrder_realize M (ψ₁ ⊓ ψ₂ : L.Sentence), firstOrder_realize M ψ₁,
        firstOrder_realize M ψ₂, Sentence.realize_inf]⟩

/-- Finitary first-order logic `AbstractLogic.firstOrder` has a verum sentence over every `L`. -/
instance instHasTopSentenceFirstOrder : (AbstractLogic.firstOrder.{u, v, w}).HasTopSentence where
  exists_top L := ⟨(⊤ : L.Sentence), fun M _ ↦ by
    rw [firstOrder_realize M (⊤ : L.Sentence)]; exact Sentence.realize_top M⟩

/-- Finitary first-order logic `AbstractLogic.firstOrder` is Boolean-closed. -/
instance instIsBooleanClosedFirstOrder : (AbstractLogic.firstOrder.{u, v, w}).IsBooleanClosed where

/-- Finitary first-order logic `AbstractLogic.firstOrder` is existentially closed. -/
instance instIsExistentiallyClosedFirstOrder :
    (AbstractLogic.firstOrder.{u, v, w}).IsExistentiallyClosed where
  exists_ex {L} φ := by
    let φ' : L[[Unit]].Sentence := φ
    refine ⟨((BoundedFormula.constantsVarsEquiv φ').relabel
        (Sum.elim (fun _ : Unit ↦ Sum.inr (0 : Fin 1)) Sum.inl)).ex, fun M _ ↦ ?_⟩
    rw [firstOrder_realize M _]
    refine (realize_ex_relabel_constantsVarsEquiv (M := M) φ').trans (exists_congr fun a ↦ ?_)
    let : L[[Unit]].Structure M := singleConstExpansion M a
    exact (firstOrder_realize M φ').symm

/-- Finitary first-order logic `AbstractLogic.firstOrder` satisfies relativization. -/
instance instHasRelativizationFirstOrder :
    (AbstractLogic.firstOrder.{u, v, w}).HasRelativization where
  exists_relativize {L} φ := by
    let φ' : L.Sentence := φ; refine ⟨φ'.relativize, fun M _ A ↦ ?_⟩
    let : (withUnaryPred L).Structure M := withUnaryPredStructure M (A : Set M)
    rw [firstOrder_realize M φ'.relativize, firstOrder_realize A φ']
    exact Sentence.realize_relativize_iff A φ'

/-- Finitary first-order logic `AbstractLogic.firstOrder` is a regular abstract logic. -/
instance instIsRegularFirstOrder : (AbstractLogic.firstOrder.{u, v, w}).IsRegular where
  firstOrder_le := ExpressivelyLe.refl _

/-- Finitary first-order logic `AbstractLogic.firstOrder` has the finite occurrence property. -/
instance instHasFiniteOccurrenceFirstOrder :
    (AbstractLogic.firstOrder.{u, v, w}).HasFiniteOccurrence where
  exists_finite_sublang {L} φ := by
    let φ' : L.Sentence := φ
    refine ⟨φ'.functionsIn, φ'.relationsIn, φ'.finite_functionsIn, φ'.finite_relationsIn,
      φ'.restrictSymbols subset_rfl subset_rfl, fun M _ ↦ ?_⟩
    let := (symbSublangIncl φ'.functionsIn φ'.relationsIn).reduct M
    rw [firstOrder_realize M φ', firstOrder_realize M (φ'.restrictSymbols subset_rfl subset_rfl)]
    exact (Sentence.realize_restrictSymbols_self (M := M) φ').symm

/-- Infinitary first-order logic `AbstractLogic.infinitary ι` is negation-closed. -/
instance instIsNegationClosedInfinitary (ι : Type uι) :
    (AbstractLogic.infinitary.{u, v, w, uι} ι).IsNegationClosed where
  exists_neg {L} φ := let φ' : L.SentenceInf ι := φ; ⟨φ'.not, fun M _ ↦ by
    rw [infinitary_realize ι M φ'.not, infinitary_realize ι M φ', SentenceInf.realize_not]⟩

/-- Infinitary first-order logic `AbstractLogic.infinitary ι` is conjunction-closed. -/
instance instIsConjunctionClosedInfinitary (ι : Type uι) :
    (AbstractLogic.infinitary.{u, v, w, uι} ι).IsConjunctionClosed where
  exists_conj {L} φ₁ φ₂ := let ψ₁ : L.SentenceInf ι := φ₁; let ψ₂ : L.SentenceInf ι := φ₂
    ⟨(ψ₁ ⊓ ψ₂ : L.SentenceInf ι), fun M _ ↦ by
      rw [infinitary_realize ι M (ψ₁ ⊓ ψ₂ : L.SentenceInf ι), infinitary_realize ι M ψ₁,
        infinitary_realize ι M ψ₂, SentenceInf.realize_inf]⟩

/-- Infinitary logic `AbstractLogic.infinitary ι` has a verum sentence over every signature `L`. -/
instance instHasTopSentenceInfinitary (ι : Type uι) :
    (AbstractLogic.infinitary.{u, v, w, uι} ι).HasTopSentence where
  exists_top L := ⟨(⊤ : L.SentenceInf ι), fun M _ ↦ by
    rw [infinitary_realize ι M (⊤ : L.SentenceInf ι), SentenceInf.realize_def,
      FormulaInf.realize_def]; simp⟩

/-- Infinitary first-order logic `AbstractLogic.infinitary ι` is Boolean-closed. -/
instance instIsBooleanClosedInfinitary (ι : Type uι) :
    (AbstractLogic.infinitary.{u, v, w, uι} ι).IsBooleanClosed where

/-- Infinitary first-order logic `AbstractLogic.infinitary ι` is existentially closed. -/
instance instIsExistentiallyClosedInfinitary (ι : Type uι) :
    (AbstractLogic.infinitary.{u, v, w, uι} ι).IsExistentiallyClosed where
  exists_ex {L} φ := by
    let φ' : L[[Unit]].SentenceInf ι := φ
    refine ⟨(TauCeti.BoundedFormulaInf.relabel
        (Sum.elim (fun _ : Unit ↦ Sum.inr (0 : Fin 1)) Sum.inl)
        (BoundedFormulaInf.constantsVarsEquiv φ')).ex, fun M _ ↦ ?_⟩
    rw [infinitary_realize ι M _]
    refine (realize_ex_relabel_constantsVarsEquiv_inf (M := M) φ').trans (exists_congr fun a ↦ ?_)
    let : L[[Unit]].Structure M := singleConstExpansion M a
    exact (infinitary_realize ι M φ').symm

/-- Infinitary first-order logic `AbstractLogic.infinitary ι` satisfies relativization. -/
instance instHasRelativizationInfinitary (ι : Type uι) :
    (AbstractLogic.infinitary.{u, v, w, uι} ι).HasRelativization where
  exists_relativize {L} φ := by
    let φ' : L.SentenceInf ι := φ; refine ⟨φ'.relativize, fun M _ A ↦ ?_⟩
    let : (withUnaryPred L).Structure M := withUnaryPredStructure M (A : Set M)
    rw [infinitary_realize ι M φ'.relativize, infinitary_realize ι A φ']
    exact SentenceInf.realize_relativize_iff A φ'

/-- Infinitary first-order logic `AbstractLogic.infinitary ι` is regular for every `ι`. -/
instance instIsRegularInfinitary (ι : Type uι) :
    (AbstractLogic.infinitary.{u, v, w, uι} ι).IsRegular where
  firstOrder_le := expressivelyLe_firstOrder_infinitary ι

/-- Countably infinitary logic `AbstractLogic.omega1` is negation-closed. -/
instance instIsNegationClosedOmega1 : (AbstractLogic.omega1.{u, v, w}).IsNegationClosed :=
  omega1_def ▸ instIsNegationClosedInfinitary ℕ

/-- Countably infinitary logic `AbstractLogic.omega1` is conjunction-closed. -/
instance instIsConjunctionClosedOmega1 : (AbstractLogic.omega1.{u, v, w}).IsConjunctionClosed :=
  omega1_def ▸ instIsConjunctionClosedInfinitary ℕ

/-- Countably infinitary logic `AbstractLogic.omega1` has a verum sentence over every signature. -/
instance instHasTopSentenceOmega1 : (AbstractLogic.omega1.{u, v, w}).HasTopSentence :=
  omega1_def ▸ instHasTopSentenceInfinitary ℕ

/-- Countably infinitary logic `AbstractLogic.omega1` is Boolean-closed. -/
instance instIsBooleanClosedOmega1 : (AbstractLogic.omega1.{u, v, w}).IsBooleanClosed :=
  omega1_def ▸ instIsBooleanClosedInfinitary ℕ

/-- Countably infinitary logic `AbstractLogic.omega1` is existentially closed. -/
instance instIsExistentiallyClosedOmega1 : (AbstractLogic.omega1.{u, v, w}).IsExistentiallyClosed :=
  omega1_def ▸ instIsExistentiallyClosedInfinitary ℕ

/-- Countably infinitary logic `AbstractLogic.omega1` satisfies relativization to substructures. -/
instance instHasRelativizationOmega1 : (AbstractLogic.omega1.{u, v, w}).HasRelativization :=
  omega1_def ▸ instHasRelativizationInfinitary ℕ

/-- Countably infinitary logic `AbstractLogic.omega1` is a regular abstract logic. -/
instance instIsRegularOmega1 : (AbstractLogic.omega1.{u, v, w}).IsRegular :=
  omega1_def ▸ instIsRegularInfinitary ℕ

/-- `AbstractLogic.omega1` is closed under countable (`ℕ`-indexed) conjunctions. -/
theorem exists_countable_conj_omega1 {L : Language.{u, v}}
    (φs : ℕ → (AbstractLogic.omega1.{u, v, w}).Sentence L) :
    ∃ χ : (AbstractLogic.omega1.{u, v, w}).Sentence L,
      ∀ (M : Type w) [L.Structure M],
        (AbstractLogic.omega1.{u, v, w}).Realize M χ ↔
          ∀ n : ℕ, (AbstractLogic.omega1.{u, v, w}).Realize M (φs n) := by
  let ψs : ℕ → L.Sentenceω := φs
  exact ⟨BoundedFormulaInf.iInf ψs, fun M _ ↦ by
    rw [omega1_realize M (BoundedFormulaInf.iInf ψs), SentenceInf.realize_iInf]
    exact forall_congr' fun n ↦ (omega1_realize M (ψs n)).symm⟩

/-- `AbstractLogic.omega1` is closed under countable (`ℕ`-indexed) disjunctions. -/
theorem exists_countable_disj_omega1 {L : Language.{u, v}}
    (φs : ℕ → (AbstractLogic.omega1.{u, v, w}).Sentence L) :
    ∃ χ : (AbstractLogic.omega1.{u, v, w}).Sentence L,
      ∀ (M : Type w) [L.Structure M],
        (AbstractLogic.omega1.{u, v, w}).Realize M χ ↔
          ∃ n : ℕ, (AbstractLogic.omega1.{u, v, w}).Realize M (φs n) := by
  let ψs : ℕ → L.Sentenceω := φs
  exact ⟨BoundedFormulaInf.iSup ψs, fun M _ ↦ by
    rw [omega1_realize M (BoundedFormulaInf.iSup ψs), SentenceInf.realize_iSup]
    exact exists_congr fun n ↦ (omega1_realize M (ψs n)).symm⟩

/-- Countably infinitary logic `AbstractLogic.omega1` fails the finite occurrence property,
witnessed over `natUnaryLanguage.{u, v}` on the nontrivial carrier `ULift.{w} Bool`. -/
theorem not_hasFiniteOccurrence_omega1 :
    ¬ (AbstractLogic.omega1.{u, v, w}).HasFiniteOccurrence := by
  classical
  intro hfo
  let Φ : natUnaryLanguage.{u, v}.Sentenceω :=
    BoundedFormulaInf.iInf fun k : ℕ ↦
      (BoundedFormulaInf.rel (ι := ℕ) (α := Empty) (n := 1)
        (natUnarySymbol.{u, v} k) ![Term.var (Sum.inr 0)]).all
  obtain ⟨F, R, _, hRfin, φ₀, hφ₀⟩ :=
    HasFiniteOccurrence.exists_finite_sublang (ℒ := AbstractLogic.omega1.{u, v, w}) Φ
  let idxSet : Set ℕ :=
    {k : ℕ | (⟨1, natUnarySymbol.{u, v} k⟩ : Σ n, natUnaryLanguage.{u, v}.Relations n) ∈ R}
  have hidxFin : idxSet.Finite :=
    hRfin.preimage fun _ _ _ _ heq ↦ ULift.up.inj (eq_of_heq (Sigma.mk.inj heq).2)
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset hidxFin.toFinset
  have hmR : (⟨1, natUnarySymbol.{u, v} m⟩ : Σ n, natUnaryLanguage.{u, v}.Relations n) ∉ R := by
    simpa [idxSet] using hm
  let M₀ : Type w := ULift.{w} Bool
  let S₁ : natUnaryLanguage.{u, v}.Structure M₀ := natUnaryStructure M₀ fun _ ↦ Set.univ
  let S₂ : natUnaryLanguage.{u, v}.Structure M₀ :=
    natUnaryStructure M₀ fun k ↦ if k = m then ∅ else Set.univ
  have hred : @LHom.reduct _ _ (symbSublangIncl F R) M₀ S₁ =
      @LHom.reduct _ _ (symbSublangIncl F R) M₀ S₂ := by
    refine Structure.ext (funext fun _ ↦ funext fun f ↦ f.1.elim)
      (funext fun n ↦ funext fun r ↦ funext fun x ↦ propext ?_)
    rcases r with ⟨r, hr⟩
    rcases n with _ | _ | n <;> [exact r.elim; skip; exact r.elim]
    rcases r with ⟨k⟩
    have hkm : k ≠ m := fun h ↦ hmR (h ▸ hr)
    change @Structure.RelMap _ M₀ S₁ 1 ((symbSublangIncl F R).onRelation ⟨ULift.up k, hr⟩) x ↔
      @Structure.RelMap _ M₀ S₂ 1 ((symbSublangIncl F R).onRelation ⟨ULift.up k, hr⟩) x
    rw [symbSublangIncl_onRelation]
    exact (natUnaryStructure_relMap.{u, v, w} M₀ (fun _ ↦ Set.univ) k x).trans
      ((by simp [hkm] : x 0 ∈ (Set.univ : Set M₀) ↔
        x 0 ∈ (if k = m then (∅ : Set M₀) else Set.univ)).trans
        (natUnaryStructure_relMap.{u, v, w} M₀
          (fun k' ↦ if k' = m then ∅ else Set.univ) k x).symm)
  have hS₁ : @AbstractLogic.Realize AbstractLogic.omega1.{u, v, w} _ M₀ S₁ Φ := by
    let : natUnaryLanguage.{u, v}.Structure M₀ := S₁
    rw [omega1_realize, SentenceInf.realize_iInf]; intro k
    rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_all]; intro y
    rw [BoundedFormulaInf.realize_rel]
    exact (natUnaryStructure_relMap M₀ (fun _ ↦ Set.univ) k _).mpr (Set.mem_univ _)
  have hS₂ : ¬ @AbstractLogic.Realize AbstractLogic.omega1.{u, v, w} _ M₀ S₂ Φ := by
    let : natUnaryLanguage.{u, v}.Structure M₀ := S₂
    rw [omega1_realize, SentenceInf.realize_iInf]; intro hall
    have hm_real := hall m
    rw [SentenceInf.realize_def, FormulaInf.realize_def, BoundedFormulaInf.realize_all] at hm_real
    have hx₀ := hm_real (ULift.up false); rw [BoundedFormulaInf.realize_rel] at hx₀
    have hmem := (natUnaryStructure_relMap M₀ (fun k ↦ if k = m then ∅ else Set.univ) m _).mp hx₀
    simp at hmem
  have hiff₁ := @hφ₀ M₀ S₁; have hiff₂ := @hφ₀ M₀ S₂
  rw [hred] at hiff₁; exact hS₂ (hiff₂.mpr (hiff₁.mp hS₁))

/-! ### 3. Positive Existential Fragment and Closure Separation Witnesses -/

/-- The positive existential fragment of finitary first-order logic bundled as an abstract logic,
with sentences `{φ : L.Sentence // φ.IsPositiveExistential}`. -/
def posExistential.{u', v', w''} : AbstractLogic.{u', v', w'', max u' v'} where
  Sentence L := {φ : L.Sentence // φ.IsPositiveExistential}
  onSentence g φ := ⟨g.onSentence φ.1, φ.2.onBoundedFormula g⟩
  onSentence_id φ := Subtype.ext (congrFun LHom.id_onBoundedFormula φ.1)
  onSentence_comp h g φ := Subtype.ext (congrFun (LHom.comp_onBoundedFormula h g) φ.1)
  Realize M := fun φ ↦ M ⊨ φ.1
  realize_onSentence := fun g M _ _ _ φ ↦ LHom.realize_onSentence M g φ.1
  realize_equiv := fun ⟨e⟩ φ ↦ StrongHomClass.realize_sentence e φ.1

/-- Sentences of `AbstractLogic.posExistential` over `L` are positive existential `L`-sentences. -/
@[simp, grind =] theorem posExistential_sentence (L : Language.{u, v}) :
    (AbstractLogic.posExistential.{u, v, w}).Sentence L =
      {φ : L.Sentence // φ.IsPositiveExistential} := rfl

/-- Underlying sentence of `posExistential.onSentence g φ` is `g.onSentence φ.1`. -/
@[simp, grind =] theorem posExistential_onSentence_coe {L L' : Language.{u, v}} (g : L →ᴸ L')
    (φ : (AbstractLogic.posExistential.{u, v, w}).Sentence L) :
    ((AbstractLogic.posExistential.{u, v, w}).onSentence g φ).1 = g.onSentence φ.1 := rfl

/-- Satisfaction in `AbstractLogic.posExistential` coincides with `M ⊨ φ.1`. -/
@[simp, grind =] theorem posExistential_realize {L : Language.{u, v}} (M : Type w)
    [L.Structure M] (φ : (AbstractLogic.posExistential.{u, v, w}).Sentence L) :
    (AbstractLogic.posExistential.{u, v, w}).Realize M φ ↔ M ⊨ φ.1 := Iff.rfl

/-- `AbstractLogic.posExistential` is expressively reducible to `AbstractLogic.firstOrder`. -/
theorem expressivelyLe_posExistential_firstOrder :
    (AbstractLogic.posExistential.{u, v, w}).ExpressivelyLe AbstractLogic.firstOrder.{u, v, w} :=
  fun φ ↦ ⟨φ.1, fun _ _ ↦ Iff.rfl⟩

/-- `AbstractLogic.posExistential` has a verum sentence over every signature. -/
instance instHasTopSentencePosExistential :
    (AbstractLogic.posExistential.{u, v, w}).HasTopSentence where
  exists_top L := let τ : (AbstractLogic.posExistential.{u, v, w}).Sentence L := ⟨⊤, .top⟩
    ⟨τ, fun M _ ↦ by rw [posExistential_realize M τ]; exact Sentence.realize_top M⟩

/-- `AbstractLogic.posExistential` is conjunction-closed. -/
instance instIsConjunctionClosedPosExistential :
    (AbstractLogic.posExistential.{u, v, w}).IsConjunctionClosed where
  exists_conj {L} φ₁ φ₂ :=
    let χ : (AbstractLogic.posExistential.{u, v, w}).Sentence L := ⟨φ₁.1 ⊓ φ₂.1, φ₁.2.inf φ₂.2⟩
    ⟨χ, fun M _ ↦ by
      rw [posExistential_realize M χ, posExistential_realize M φ₁, posExistential_realize M φ₂]
      exact Sentence.realize_inf M⟩

/-- `AbstractLogic.posExistential` is disjunction-closed. -/
instance instIsDisjunctionClosedPosExistential :
    (AbstractLogic.posExistential.{u, v, w}).IsDisjunctionClosed where
  exists_disj {L} φ₁ φ₂ :=
    let χ : (AbstractLogic.posExistential.{u, v, w}).Sentence L := ⟨φ₁.1 ⊔ φ₂.1, φ₁.2.sup φ₂.2⟩
    ⟨χ, fun M _ ↦ by
      rw [posExistential_realize M χ, posExistential_realize M φ₁, posExistential_realize M φ₂]
      exact Sentence.realize_sup M⟩

private lemma isPositiveExistential_constantsVarsEquiv {L : Language.{u, v}} {α γ : Type*} :
    ∀ {n : ℕ} {θ : L[[γ]].BoundedFormula α n},
      θ.IsPositiveExistential → (BoundedFormula.constantsVarsEquiv θ).IsPositiveExistential := by
  intro n θ hθ; induction hθ with
  | bot => exact .bot
  | top =>
    change (BoundedFormula.constantsVarsEquiv
      (⊥ : L[[γ]].BoundedFormula α _).not).IsPositiveExistential
    simp only [BoundedFormula.not, BoundedFormula.constantsVarsEquiv_imp]; exact .top
  | of_isAtomic ha =>
    cases ha with
    | equal _ _ => exact .of_isAtomic (.equal _ _)
    | rel _ _ => exact .of_isAtomic (.rel _ _)
  | inf _ _ ih₁ ih₂ =>
    change (BoundedFormula.constantsVarsEquiv ((_ : L[[γ]].BoundedFormula α _).imp
      (_ : L[[γ]].BoundedFormula α _).not).not).IsPositiveExistential
    simp only [BoundedFormula.not, BoundedFormula.constantsVarsEquiv_imp]; exact ih₁.inf ih₂
  | sup _ _ ih₁ ih₂ =>
    change (BoundedFormula.constantsVarsEquiv ((_ : L[[γ]].BoundedFormula α _).not.imp
      (_ : L[[γ]].BoundedFormula α _))).IsPositiveExistential
    simp only [BoundedFormula.not, BoundedFormula.constantsVarsEquiv_imp]; exact ih₁.sup ih₂
  | ex _ ih =>
    change (BoundedFormula.constantsVarsEquiv
      (_ : L[[γ]].BoundedFormula α _).not.all.not).IsPositiveExistential
    simp only [BoundedFormula.not, BoundedFormula.constantsVarsEquiv_imp,
      BoundedFormula.constantsVarsEquiv_all]; exact ih.ex

/-- `AbstractLogic.posExistential` is existentially closed. -/
instance instIsExistentiallyClosedPosExistential :
    (AbstractLogic.posExistential.{u, v, w}).IsExistentiallyClosed where
  exists_ex {L} φ :=
    let ψ : (AbstractLogic.posExistential.{u, v, w}).Sentence L :=
      ⟨((BoundedFormula.constantsVarsEquiv φ.1).relabel
          (Sum.elim (fun _ : Unit ↦ Sum.inr (0 : Fin 1)) Sum.inl)).ex,
        ((isPositiveExistential_constantsVarsEquiv φ.2).relabel _).ex⟩
    ⟨ψ, fun M _ ↦ by
      rw [posExistential_realize M ψ]
      refine (realize_ex_relabel_constantsVarsEquiv (M := M) φ.1).trans (exists_congr fun a ↦ ?_)
      let : L[[Unit]].Structure M := singleConstExpansion M a
      exact (posExistential_realize M φ).symm⟩

private lemma isPositiveExistential_restrictSymbols {L : Language.{u, v}}
    {F : Set (Σ k, L.Functions k)} {R : Set (Σ k, L.Relations k)} {α : Type*} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsPositiveExistential →
      ∀ (hF : φ.functionsIn ⊆ F) (hR : φ.relationsIn ⊆ R),
        (φ.restrictSymbols hF hR).IsPositiveExistential := by
  intro n φ hφ; induction hφ with
  | bot => intros; exact .bot
  | top => intros; exact .top
  | of_isAtomic ha =>
    intro hF hR; cases ha with
    | equal _ _ => exact .of_isAtomic (.equal _ _)
    | rel _ _ => exact .of_isAtomic (.rel _ _)
  | @inf m φ₁ φ₂ _ _ ih₁ ih₂ =>
    intro hF hR
    have hF' : φ₁.functionsIn ∪ φ₂.functionsIn ⊆ F := by simpa using hF
    have hR' : φ₁.relationsIn ∪ φ₂.relationsIn ⊆ R := by simpa using hR
    have heq : (φ₁ ⊓ φ₂).restrictSymbols hF hR =
        φ₁.restrictSymbols (Set.subset_union_left.trans hF') (Set.subset_union_left.trans hR') ⊓
        φ₂.restrictSymbols (Set.subset_union_right.trans hF') (Set.subset_union_right.trans hR') :=
      rfl
    rw [heq]; exact (ih₁ _ _).inf (ih₂ _ _)
  | @sup m φ₁ φ₂ _ _ ih₁ ih₂ =>
    intro hF hR
    have hF' : φ₁.functionsIn ∪ φ₂.functionsIn ⊆ F := by simpa using hF
    have hR' : φ₁.relationsIn ∪ φ₂.relationsIn ⊆ R := by simpa using hR
    have heq : (φ₁ ⊔ φ₂).restrictSymbols hF hR =
        φ₁.restrictSymbols (Set.subset_union_left.trans hF') (Set.subset_union_left.trans hR') ⊔
        φ₂.restrictSymbols (Set.subset_union_right.trans hF') (Set.subset_union_right.trans hR') :=
      rfl
    rw [heq]; exact (ih₁ _ _).sup (ih₂ _ _)
  | @ex m θ _ ih =>
    intro hF hR
    have heq : θ.ex.restrictSymbols hF hR =
        (θ.restrictSymbols (by simpa using hF) (by simpa using hR)).ex := rfl
    rw [heq]; exact (ih _ _).ex

/-- `AbstractLogic.posExistential` satisfies the finite occurrence property. -/
instance instHasFiniteOccurrencePosExistential :
    (AbstractLogic.posExistential.{u, v, w}).HasFiniteOccurrence where
  exists_finite_sublang {L} φ :=
    let φ₀ : (AbstractLogic.posExistential.{u, v, w}).Sentence
        (symbSublang φ.1.functionsIn φ.1.relationsIn) :=
      ⟨φ.1.restrictSymbols subset_rfl subset_rfl,
        isPositiveExistential_restrictSymbols φ.2 subset_rfl subset_rfl⟩
    ⟨φ.1.functionsIn, φ.1.relationsIn, φ.1.finite_functionsIn, φ.1.finite_relationsIn, φ₀,
      fun M _ ↦ by
        let := (symbSublangIncl φ.1.functionsIn φ.1.relationsIn).reduct M
        rw [posExistential_realize M φ, posExistential_realize M φ₀]
        exact (Sentence.realize_restrictSymbols_self (M := M) φ.1).symm⟩

/-- `AbstractLogic.posExistential` is not negation-closed, witnessed over `unaryPredLanguage.{u, v}`
on the nontrivial carrier `ULift.{w} Bool` via forward homomorphism preservation. -/
theorem not_isNegationClosed_posExistential :
    ¬ (AbstractLogic.posExistential.{u, v, w}).IsNegationClosed := by
  intro hneg
  let φ : (AbstractLogic.posExistential.{u, v, w}).Sentence unaryPredLanguage.{u, v} :=
    ⟨(BoundedFormula.rel (L := unaryPredLanguage.{u, v}) (α := Empty) (n := 1) (l := 1)
        PUnit.unit ![Term.var (Sum.inr 0)]).ex,
      (BoundedFormula.IsAtomic.rel _ _).isPositiveExistential.ex⟩
  obtain ⟨ψ, hψ⟩ := IsNegationClosed.exists_neg (ℒ := AbstractLogic.posExistential.{u, v, w}) φ
  let M₀ : Type w := ULift.{w} Bool
  let S₀ : unaryPredLanguage.{u, v}.Structure M₀ := unaryPredStructure M₀ ∅
  let S₁ : unaryPredLanguage.{u, v}.Structure M₀ := unaryPredStructure M₀ Set.univ
  let idHom : @Hom unaryPredLanguage.{u, v} M₀ M₀ S₀ S₁ :=
    @Hom.mk unaryPredLanguage.{u, v} M₀ M₀ S₀ S₁ id (fun f _ ↦ f.elim)
      fun {n} r _ _ ↦ match n, r with
        | 1, PUnit.unit => Set.mem_univ _ | 0, r => r.elim | _ + 2, r => r.elim
  have hφ₀ : ¬ @Sentence.Realize unaryPredLanguage.{u, v} M₀ S₀ φ.1 := by
    let : unaryPredLanguage.{u, v}.Structure M₀ := S₀
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]
    rintro ⟨a, ha⟩; simp [S₀, BoundedFormula.Realize] at ha
  have hφ₁ : @Sentence.Realize unaryPredLanguage.{u, v} M₀ S₁ φ.1 := by
    let : unaryPredLanguage.{u, v}.Structure M₀ := S₁
    rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex]
    exact ⟨ULift.up false, by simp [S₁, BoundedFormula.Realize]⟩
  have hψ₁ : @Sentence.Realize unaryPredLanguage.{u, v} M₀ S₁ ψ.1 :=
    @Sentence.realize_hom_of_isPositiveExistential unaryPredLanguage.{u, v} M₀ M₀ S₀ S₁ _ _ _
      idHom ψ.1 ψ.2 ((@hψ M₀ S₀).mpr hφ₀)
  exact ((@hψ M₀ S₁).mp hψ₁) hφ₁

/-- `AbstractLogic.posExistential` is not Boolean-closed. -/
theorem not_isBooleanClosed_posExistential :
    ¬ (AbstractLogic.posExistential.{u, v, w}).IsBooleanClosed :=
  fun h ↦ not_isNegationClosed_posExistential h.toIsNegationClosed

/-- `AbstractLogic.posExistential` is not a regular abstract logic. -/
theorem not_isRegular_posExistential :
    ¬ (AbstractLogic.posExistential.{u, v, w}).IsRegular :=
  fun h ↦ not_isBooleanClosed_posExistential h.toIsBooleanClosed

/-- `AbstractLogic.firstOrder` is not expressively reducible to `AbstractLogic.posExistential`. -/
theorem not_expressivelyLe_firstOrder_posExistential :
    ¬ (AbstractLogic.firstOrder.{u, v, w}).ExpressivelyLe
        AbstractLogic.posExistential.{u, v, w} := by
  intro hle
  have heq : (AbstractLogic.firstOrder.{u, v, w}).ExpressivelyEquiv
      AbstractLogic.posExistential.{u, v, w} :=
    (expressivelyEquiv_iff (ℒ₁ := AbstractLogic.firstOrder.{u, v, w})
      (ℒ₂ := AbstractLogic.posExistential.{u, v, w})).mpr
      ⟨hle, expressivelyLe_posExistential_firstOrder⟩
  exact not_isNegationClosed_posExistential (heq.isNegationClosed_iff.mp inferInstance)

/-- Summary witness on the nontrivial carrier `ULift.{w} Bool`: `AbstractLogic.firstOrder` is a
regular logic with finite occurrence, `AbstractLogic.omega1` is a regular logic failing finite
occurrence, and `AbstractLogic.posExistential` satisfies conjunction, disjunction, existential, and
finite-occurrence closure while failing negation closure. -/
theorem exists_nontrivial_regular_and_closure_separations :
    Nontrivial (ULift.{w} Bool) ∧
      (AbstractLogic.firstOrder.{u, v, w}).IsRegular ∧
      (AbstractLogic.firstOrder.{u, v, w}).HasFiniteOccurrence ∧
      (AbstractLogic.omega1.{u, v, w}).IsRegular ∧
      ¬ (AbstractLogic.omega1.{u, v, w}).HasFiniteOccurrence ∧
      (AbstractLogic.posExistential.{u, v, w}).IsConjunctionClosed ∧
      (AbstractLogic.posExistential.{u, v, w}).IsDisjunctionClosed ∧
      (AbstractLogic.posExistential.{u, v, w}).IsExistentiallyClosed ∧
      (AbstractLogic.posExistential.{u, v, w}).HasFiniteOccurrence ∧
      ¬ (AbstractLogic.posExistential.{u, v, w}).IsNegationClosed :=
  ⟨⟨ULift.up false, ULift.up true, fun h ↦ by cases ULift.up.inj h⟩,
    inferInstance, inferInstance, inferInstance, not_hasFiniteOccurrence_omega1,
    inferInstance, inferInstance, inferInstance, inferInstance,
    not_isNegationClosed_posExistential⟩

end AbstractLogic

end FirstOrder.Language
