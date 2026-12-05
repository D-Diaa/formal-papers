module

public import PaperLib.GroupTheory.Torsion.DivisibleStructure
public import PaperLib.ModelTheory.Algebra.ModelCompleteness
public import PaperLib.ModelTheory.Stability.Categoricity.Basic
public import PaperLib.ModelTheory.Stability.DefinableClosure
public import TauCeti.ModelTheory.Algebra.Group.Basic

import Mathlib.Data.Rat.Denumerable

import all TauCeti.ModelTheory.Algebra.Group.Basic

/-!
# First-Order Model Theory of Torsion-Free Divisible Abelian Groups
This module formalizes the first-order theories of abelian groups
(`FirstOrder.Language.Theory.commGroup`) and nontrivial torsion-free divisible abelian groups
(`FirstOrder.Language.Theory.torsionFreeDivisibleGroup`) in `FirstOrder.Language.group`.

## Main declarations
- `FirstOrder.Language.group.Term.npow`, `FirstOrder.Language.group.Term.zpow`,
  `FirstOrder.Language.group.realize_npow`, `FirstOrder.Language.group.realize_zpow`:
  natural and integer power operations on `Language.group.Term α`.
- `FirstOrder.Language.group.mulCommSentence`, `FirstOrder.Language.Theory.commGroup`,
  `FirstOrder.Language.group.nontrivialSentence`, `FirstOrder.Language.group.torsionFreeSentence`,
  `FirstOrder.Language.group.divisibleSentence`,
  `FirstOrder.Language.Theory.torsionFreeDivisibleGroup`:
  axioms and theories of abelian and nontrivial torsion-free divisible abelian groups.
- `FirstOrder.Language.group.groupLanguageEquiv`, `FirstOrder.Language.group.models_commGroup_iff`,
  `FirstOrder.Language.group.commGroupOfModelCommGroup`,
  `FirstOrder.Language.group.models_torsionFreeDivisibleGroup_iff`,
  `FirstOrder.Language.group.ratModuleAdditiveOfModel`:
  semantic characterizations, isomorphism equivalence, and algebraic extraction.
- `FirstOrder.Language.group.splitLastTerm`, `FirstOrder.Language.group.normalizeAtom`,
  `FirstOrder.Language.Theory.hasQuantifierElimination_torsionFreeDivisibleGroup`,
  `FirstOrder.Language.Theory.isSubstructureComplete_torsionFreeDivisibleGroup`,
  `FirstOrder.Language.Theory.isModelComplete_torsionFreeDivisibleGroup`:
  word-equation normalization modulo `Theory.commGroup`, quantifier elimination, substructure
  completeness, and model completeness.
- `FirstOrder.Language.Theory.categorical_torsionFreeDivisibleGroup`,
  `FirstOrder.Language.Theory.isComplete_torsionFreeDivisibleGroup`,
  `FirstOrder.Language.group.elementarilyEquivalent_of_model_torsionFreeDivisibleGroup`,
  `FirstOrder.Language.Theory.not_aleph0_categorical_torsionFreeDivisibleGroup`,
  `FirstOrder.Language.group.isStronglyMinimal_of_model_torsionFreeDivisibleGroup`,
  `FirstOrder.Language.group.not_models_torsionFreeDivisibleGroup_multiplicative_int`,
  `FirstOrder.Language.group.not_hasQuantifierElimination_multiplicative_int`,
  `FirstOrder.Language.group.not_isMinimal_multiplicative_int`:
  uncountable categoricity, completeness, strong minimality, and failure witnesses on `ℤ`.
-/

@[expose] public section

open PaperLib.AddCommGroup PaperLib.AddSubgroup
universe w w₁ w₂
namespace FirstOrder.Language.group
open FirstOrder FirstOrder.Language BoundedFormula Cardinal TauCeti

/-! ### 1. Group-Language Symbol Cardinality, Term Powers, and Isomorphism Equivalence -/

/-- Explicit bijection between the symbols of `FirstOrder.Language.group` and `Fin 3`. -/
def symbolsEquivFinThree : Language.group.Symbols ≃ Fin 3 where
  toFun | .inl ⟨_, .one⟩ => 0 | .inl ⟨_, .inv⟩ => 1 | .inl ⟨_, .mul⟩ => 2 | .inr ⟨_, r⟩ => nomatch r
  invFun | 0 => .inl ⟨0, .one⟩ | 1 => .inl ⟨1, .inv⟩ | 2 => .inl ⟨2, .mul⟩
  left_inv
    | .inl ⟨_, .one⟩ => rfl | .inl ⟨_, .inv⟩ => rfl | .inl ⟨_, .mul⟩ => rfl
    | .inr ⟨_, r⟩ => nomatch r
  right_inv | 0 => rfl | 1 => rfl | 2 => rfl

/-- Finite symbol-type instance for `FirstOrder.Language.group`. -/
instance instFintypeSymbols : Fintype Language.group.Symbols :=
  Fintype.ofEquiv (Fin 3) symbolsEquivFinThree.symm

/-- The language `FirstOrder.Language.group` has cardinality `3`. -/
@[simp, grind =] theorem card_group : Language.group.card = 3 := by
  rw [Language.card, Cardinal.mk_congr symbolsEquivFinThree, Cardinal.mk_fin]; rfl

/-- Right-associated $n$-fold product $1 \cdot t \cdots t$ of a group-language term `t`. -/
def Term.npow {α : Type*} (t : Language.group.Term α) : ℕ → Language.group.Term α
  | 0 => 1
  | n + 1 => Term.npow t n * t

/-- Natural-number power instance on `Language.group.Term α` backed by `Term.npow`. -/
instance instPowTermNat {α : Type*} : Pow (Language.group.Term α) ℕ := ⟨Term.npow⟩

/-- Definitional equation linking `t ^ n` on `Language.group.Term α` to `Term.npow t n`. -/
theorem Term.npow_def {α : Type*} (t : Language.group.Term α) (n : ℕ) : t ^ n = Term.npow t n := rfl

/-- The zeroth power `Term.npow t 0` is the constant term `1`. -/
@[simp, grind =]
theorem Term.npow_zero {α : Type*} (t : Language.group.Term α) : Term.npow t 0 = 1 := rfl

/-- Successor recurrence `Term.npow t (n + 1) = Term.npow t n * t`. -/
@[simp, grind =] theorem Term.npow_succ {α : Type*} (t : Language.group.Term α) (n : ℕ) :
    Term.npow t (n + 1) = Term.npow t n * t := rfl

/-- Integer power $t^z$ of a group-language term `t`. -/
def Term.zpow {α : Type*} (t : Language.group.Term α) : ℤ → Language.group.Term α
  | .ofNat n => Term.npow t n
  | .negSucc n => (Term.npow t (n + 1))⁻¹

/-- Integer power instance on `Language.group.Term α` backed by `Term.zpow`. -/
instance instPowTermInt {α : Type*} : Pow (Language.group.Term α) ℤ := ⟨Term.zpow⟩

/-- Definitional equation linking `t ^ z` on `Language.group.Term α` to `Term.zpow t z`. -/
theorem Term.zpow_def {α : Type*} (t : Language.group.Term α) (z : ℤ) : t ^ z = Term.zpow t z := rfl

/-- On nonnegative integers, `Term.zpow t (n : ℤ)` reduces to `Term.npow t n`. -/
@[simp, grind =] theorem Term.zpow_natCast {α : Type*} (t : Language.group.Term α) (n : ℕ) :
    Term.zpow t (n : ℤ) = Term.npow t n := rfl

/-- On negative integers, `Term.zpow t (.negSucc n)` is the inverse of `Term.npow t (n + 1)`. -/
@[simp, grind =] theorem Term.zpow_negSucc {α : Type*} (t : Language.group.Term α) (n : ℕ) :
    Term.zpow t (.negSucc n) = (Term.npow t (n + 1))⁻¹ := rfl
section InGroup
variable {G H : Type*} [Group G] [Group H]
attribute [local instance] TauCeti.Group.structureOfGroup
/-- Realization of `Term.npow t n` in a group `G` equals `(t.realize v) ^ n`. -/
@[simp, grind =]
theorem realize_term_npow {α : Type*} (v : α → G) (t : Language.group.Term α) (n : ℕ) :
    (Term.npow t n).realize v = (t.realize v) ^ n := by
  induction n with
  | zero => rw [Term.npow_zero, TauCeti.Group.realize_one, pow_zero]
  | succ n ih => rw [Term.npow_succ, TauCeti.Group.realize_mul, ih, pow_succ]

/-- Realization of the term power `t ^ n` (`n : ℕ`) in a group `G` equals `(t.realize v) ^ n`. -/
@[simp, grind =] theorem realize_npow {α : Type*} (v : α → G) (t : Language.group.Term α) (n : ℕ) :
    (t ^ n).realize v = (t.realize v) ^ n := realize_term_npow v t n

/-- Realization of `Term.zpow t z` in a group `G` equals `(t.realize v) ^ z`. -/
@[simp, grind =]
theorem realize_term_zpow {α : Type*} (v : α → G) (t : Language.group.Term α) (z : ℤ) :
    (Term.zpow t z).realize v = (t.realize v) ^ z := by
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, Term.zpow_natCast, zpow_natCast, realize_term_npow]
  | negSucc n => rw [Term.zpow_negSucc, TauCeti.Group.realize_inv, zpow_negSucc, realize_term_npow]

/-- Realization of the term power `t ^ z` (`z : ℤ`) in a group `G` equals `(t.realize v) ^ z`. -/
@[simp, grind =] theorem realize_zpow {α : Type*} (v : α → G) (t : Language.group.Term α) (z : ℤ) :
    (t ^ z).realize v = (t.realize v) ^ z := realize_term_zpow v t z

/-- Equivalence between `Language.group`-isomorphisms and multiplicative group isomorphisms. -/
def groupLanguageEquiv : (G ≃[Language.group] H) ≃ (G ≃* H) where
  toFun e :=
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv
      map_mul' := fun x y ↦ by simpa using e.map_fun TauCeti.Group.mulFunc ![x, y] }
  invFun e :=
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv
      map_fun' := fun {_} f _ ↦ by cases f <;> simp
      map_rel' := fun {_} r _ ↦ nomatch r }
  left_inv _ := by ext x; rfl
  right_inv _ := by ext x; rfl

/-- Underlying function of `groupLanguageEquiv e` agrees with `e`. -/
theorem groupLanguageEquiv_def (e : G ≃[Language.group] H) :
    (groupLanguageEquiv e : G → H) = e := rfl

/-- Evaluation of `groupLanguageEquiv e` at `x` equals `e x`. -/
@[simp, grind =] theorem groupLanguageEquiv_apply (e : G ≃[Language.group] H) (x : G) :
    groupLanguageEquiv e x = e x := rfl

/-- Evaluation of `groupLanguageEquiv.symm e` at `x` equals `e x`. -/
@[simp, grind =] theorem groupLanguageEquiv_symm_apply (e : G ≃* H) (x : G) :
    groupLanguageEquiv.symm e x = e x := rfl
end InGroup

/-! ### 2. First-Order Sentences and Theories of Abelian and Divisible Abelian Groups -/

/-- The commutativity sentence `∀ x ∀ y, x * y = y * x` in `FirstOrder.Language.group`. -/
def mulCommSentence : Language.group.Sentence :=
  ∀' ∀' (((&0 : Language.group.Term (Empty ⊕ Fin 2)) * &1) =' (&1 * &0))

/-- Definitional equation for `mulCommSentence`. -/
theorem mulCommSentence_def :
    mulCommSentence = ∀' ∀' (((&0 : Language.group.Term (Empty ⊕ Fin 2)) * &1) =' (&1 * &0)) := rfl

/-- The nontriviality sentence `∃ x, ¬ (x = 1)` in `FirstOrder.Language.group`. -/
def nontrivialSentence : Language.group.Sentence :=
  ∃' (∼((&0 : Language.group.Term (Empty ⊕ Fin 1)) =' 1))

/-- Definitional equation for `nontrivialSentence`. -/
theorem nontrivialSentence_def :
    nontrivialSentence = ∃' (∼((&0 : Language.group.Term (Empty ⊕ Fin 1)) =' 1)) := rfl

/-- The $n$-torsion-freeness sentence `∀ x, x ^ n = 1 ⟹ x = 1` in `FirstOrder.Language.group`. -/
def torsionFreeSentence (n : ℕ) : Language.group.Sentence :=
  ∀' ((((&0 : Language.group.Term (Empty ⊕ Fin 1)) ^ n) =' 1) ⟹ ((&0) =' 1))

/-- Definitional equation for `torsionFreeSentence`. -/
theorem torsionFreeSentence_def (n : ℕ) :
    torsionFreeSentence n =
      ∀' ((((&0 : Language.group.Term (Empty ⊕ Fin 1)) ^ n) =' 1) ⟹ ((&0) =' 1)) := rfl

/-- The $n$-divisibility sentence `∀ x ∃ y, y ^ n = x` in `FirstOrder.Language.group`. -/
def divisibleSentence (n : ℕ) : Language.group.Sentence :=
  ∀' ∃' ((((&1 : Language.group.Term (Empty ⊕ Fin 2)) ^ n) =' &0))

/-- Definitional equation for `divisibleSentence`. -/
theorem divisibleSentence_def (n : ℕ) :
    divisibleSentence n = ∀' ∃' ((((&1 : Language.group.Term (Empty ⊕ Fin 2)) ^ n) =' &0)) := rfl
end FirstOrder.Language.group
namespace FirstOrder.Language.Theory
/-- The first-order theory of abelian (commutative) groups in `FirstOrder.Language.group`. -/
def commGroup : Language.group.Theory := Theory.group ∪ {Language.group.mulCommSentence}

/-- Definitional equation for `Theory.commGroup`. -/
theorem commGroup_def : Theory.commGroup = Theory.group ∪ {Language.group.mulCommSentence} := rfl

/-- The first-order theory of nontrivial torsion-free divisible abelian groups. -/
def torsionFreeDivisibleGroup : Language.group.Theory :=
  Theory.commGroup ∪ {Language.group.nontrivialSentence} ∪
    (Language.group.torsionFreeSentence '' {n : ℕ | 0 < n}) ∪
    (Language.group.divisibleSentence '' {n : ℕ | 0 < n})

/-- Definitional equation for `Theory.torsionFreeDivisibleGroup`. -/
theorem torsionFreeDivisibleGroup_def :
    Theory.torsionFreeDivisibleGroup =
      Theory.commGroup ∪ {Language.group.nontrivialSentence} ∪
        (Language.group.torsionFreeSentence '' {n : ℕ | 0 < n}) ∪
        (Language.group.divisibleSentence '' {n : ℕ | 0 < n}) := rfl
end FirstOrder.Language.Theory
namespace FirstOrder.Language.group
open FirstOrder FirstOrder.Language BoundedFormula Cardinal TauCeti

/-! ### 3. Semantic Model Characterizations and Algebraic Structure Extraction -/

section SemanticCharacterization
variable {G : Type*} [Group G]
attribute [local instance] TauCeti.Group.structureOfGroup
/-- `mulCommSentence` holds in a group `G` iff `G` is commutative. -/
@[simp, grind =]
theorem realize_mulCommSentence_iff : G ⊨ mulCommSentence ↔ ∀ x y : G, x * y = y * x := by
  simp [mulCommSentence_def, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- `nontrivialSentence` holds in a group `G` iff `G` is nontrivial. -/
@[simp, grind =]
theorem realize_nontrivialSentence_iff : G ⊨ nontrivialSentence ↔ Nontrivial G := by
  simp [nontrivialSentence_def, Sentence.Realize, Formula.Realize, Fin.snoc,
    nontrivial_iff_exists_ne (1 : G)]

/-- `torsionFreeSentence n` holds in a group `G` iff `x ^ n = 1` implies `x = 1` for all `x`. -/
@[simp, grind =] theorem realize_torsionFreeSentence_iff (n : ℕ) :
    G ⊨ torsionFreeSentence n ↔ ∀ x : G, x ^ n = 1 → x = 1 := by
  simp [torsionFreeSentence_def, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- `divisibleSentence n` holds in a group `G` iff every element of `G` has an $n$-th root. -/
@[simp, grind =] theorem realize_divisibleSentence_iff (n : ℕ) :
    G ⊨ divisibleSentence n ↔ ∀ x : G, ∃ y : G, y ^ n = x := by
  simp [divisibleSentence_def, Sentence.Realize, Formula.Realize, Fin.snoc]

/-- A group `G` models `Theory.commGroup` if and only if its multiplication is commutative. -/
@[simp, grind =]
theorem models_commGroup_iff : G ⊨ Theory.commGroup ↔ ∀ x y : G, x * y = y * x := by
  rw [Theory.commGroup_def, Theory.model_union_iff, Theory.model_singleton_iff,
    realize_mulCommSentence_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

/-- Semantic characterization of `Theory.torsionFreeDivisibleGroup` on a group `G`. -/
@[simp, grind =] theorem models_torsionFreeDivisibleGroup_iff :
    G ⊨ Theory.torsionFreeDivisibleGroup ↔
      (∀ x y : G, x * y = y * x) ∧ Nontrivial G ∧
        (∀ n > 0, ∀ x : G, x ^ n = 1 → x = 1) ∧ (∀ n > 0, ∀ x : G, ∃ y : G, y ^ n = x) := by
  rw [Theory.torsionFreeDivisibleGroup_def, Theory.model_union_iff, Theory.model_union_iff,
    Theory.model_union_iff, models_commGroup_iff, Theory.model_singleton_iff,
    realize_nontrivialSentence_iff]
  simp only [Theory.model_iff, Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, realize_torsionFreeSentence_iff, realize_divisibleSentence_iff]
  tauto

/-- Every commutative group with its canonical structure models `Theory.commGroup`. -/
instance instModelCommGroup {C : Type*} [CommGroup C] : C ⊨ Theory.commGroup :=
  models_commGroup_iff.mpr mul_comm

/-- For any nontrivial `ℚ`-vector space `V`, `Multiplicative V` models
`Theory.torsionFreeDivisibleGroup`. -/
theorem models_torsionFreeDivisibleGroup_multiplicative_of_ratModule
    (V : Type*) [AddCommGroup V] [Module ℚ V] [Nontrivial V] :
    Multiplicative V ⊨ Theory.torsionFreeDivisibleGroup := by
  rw [models_torsionFreeDivisibleGroup_iff]
  refine ⟨mul_comm, inferInstance, fun n hn x hx ↦ Multiplicative.toAdd.injective ?_, fun n hn x ↦
    ⟨Multiplicative.ofAdd (((n : ℚ)⁻¹) • Multiplicative.toAdd x),
      Multiplicative.toAdd.injective ?_⟩⟩
  · have hsmul : ((n : ℚ) • Multiplicative.toAdd x) = 0 := by
      rw [Nat.cast_smul_eq_nsmul, ← toAdd_pow, hx, toAdd_one]
    exact (smul_eq_zero.mp hsmul).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  · rw [toAdd_pow, toAdd_ofAdd, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]

/-- `Multiplicative ℚ` models `Theory.torsionFreeDivisibleGroup`. -/
theorem models_torsionFreeDivisibleGroup_multiplicative_rat :
    Multiplicative ℚ ⊨ Theory.torsionFreeDivisibleGroup :=
  models_torsionFreeDivisibleGroup_multiplicative_of_ratModule ℚ

/-- `Multiplicative ℝ` models `Theory.torsionFreeDivisibleGroup`. -/
theorem models_torsionFreeDivisibleGroup_multiplicative_real :
    Multiplicative ℝ ⊨ Theory.torsionFreeDivisibleGroup :=
  models_torsionFreeDivisibleGroup_multiplicative_of_ratModule ℝ

/-- The infinite cyclic group `Multiplicative ℤ` fails divisibility ($n = 2$ at generator $1$),
hence does not model `Theory.torsionFreeDivisibleGroup`. -/
theorem not_models_torsionFreeDivisibleGroup_multiplicative_int :
    ¬ Multiplicative ℤ ⊨ Theory.torsionFreeDivisibleGroup := by
  rw [models_torsionFreeDivisibleGroup_iff]; rintro ⟨_, _, _, hdiv⟩
  obtain ⟨y, hy⟩ := hdiv 2 Nat.two_pos (Multiplicative.ofAdd 1)
  have hadd := congrArg Multiplicative.toAdd hy
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hadd; omega
end SemanticCharacterization
section ModelExtraction
/-- Every model of `Theory.commGroup` is a model of `Theory.group`. -/
instance instModelGroupOfModelCommGroup (G : Type*) [Language.group.Structure G]
    [h : G ⊨ Theory.commGroup] : G ⊨ Theory.group := h.mono Set.subset_union_left

/-- Every model of `Theory.torsionFreeDivisibleGroup` is a model of `Theory.commGroup`. -/
instance instModelCommGroupOfModelDAG (G : Type*) [Language.group.Structure G]
    [h : G ⊨ Theory.torsionFreeDivisibleGroup] : G ⊨ Theory.commGroup :=
  h.mono ((Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left)

/-- Canonical `CommGroup` structure extracted from any model of `Theory.commGroup`. -/
@[instance_reducible] def commGroupOfModelCommGroup (G : Type*) [Language.group.Structure G]
    [G ⊨ Theory.commGroup] : CommGroup G :=
  { TauCeti.Group.groupOfModel G with
    mul_comm := by
      have hreal : G ⊨ mulCommSentence :=
        Theory.realize_sentence_of_mem Theory.commGroup (Set.mem_union_right _ rfl)
      rw [← TauCeti.Group.structureOfGroup_ofStructure G] at hreal
      exact (@realize_mulCommSentence_iff G (TauCeti.Group.groupOfModel G)).mp hreal }

/-- Interpreting the operations of `commGroupOfModelCommGroup G` recovers the ambient
`Language.group.Structure G`. -/
theorem structureOfGroup_commGroupOfModelCommGroup (G : Type*) [Language.group.Structure G]
    [G ⊨ Theory.commGroup] :
    @TauCeti.Group.structureOfGroup G (commGroupOfModelCommGroup G).toOne
      (commGroupOfModelCommGroup G).toInv (commGroupOfModelCommGroup G).toMul =
      ‹Language.group.Structure G› :=
  TauCeti.Group.structureOfGroup_ofStructure G
section DAGModelProperties
variable (G : Type*) [Language.group.Structure G] [G ⊨ Theory.torsionFreeDivisibleGroup]
private lemma unpacked_dag_axioms :
    let _ : CommGroup G := commGroupOfModelCommGroup G
    Nontrivial G ∧ (∀ n > 0, ∀ x : G, x ^ n = 1 → x = 1) ∧
      (∀ n > 0, ∀ x : G, ∃ y : G, y ^ n = x) := by
  let cG : CommGroup G := commGroupOfModelCommGroup G
  change Nontrivial G ∧ (∀ n > 0, ∀ x : G, x ^ n = 1 → x = 1) ∧
    (∀ n > 0, ∀ x : G, ∃ y : G, y ^ n = x)
  have hS : @Theory.Model Language.group G (TauCeti.Group.structureOfGroup G)
      Theory.torsionFreeDivisibleGroup := by rwa [structureOfGroup_commGroupOfModelCommGroup G]
  have h := (@models_torsionFreeDivisibleGroup_iff G cG.toGroup).mp hS
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Every model of `Theory.torsionFreeDivisibleGroup` is nontrivial (`Nontrivial G`). -/
theorem nontrivial_of_model_torsionFreeDivisibleGroup : Nontrivial G := (unpacked_dag_axioms G).1

/-- Every model of `Theory.torsionFreeDivisibleGroup` is torsion-free (`IsMulTorsionFree G`). -/
theorem isMulTorsionFree_of_model_torsionFreeDivisibleGroup :
    @IsMulTorsionFree G (commGroupOfModelCommGroup G).toMonoid := by
  let _ : CommGroup G := commGroupOfModelCommGroup G
  rw [isMulTorsionFree_iff_not_isOfFinOrder]
  intro x hx hfin
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  exact hx ((unpacked_dag_axioms G).2.1 n hn x hxn)

/-- In any model of `Theory.torsionFreeDivisibleGroup`, `x ↦ x ^ n` ($n \ne 0$) is injective. -/
theorem pow_left_injective_of_model_torsionFreeDivisibleGroup {n : ℕ} (hn : n ≠ 0) :
    let _ : CommGroup G := commGroupOfModelCommGroup G
    Function.Injective (fun x : G ↦ x ^ n) := by
  let cG : CommGroup G := commGroupOfModelCommGroup G
  have _ : IsMulTorsionFree G := isMulTorsionFree_of_model_torsionFreeDivisibleGroup G
  change Function.Injective (fun x : G ↦ x ^ n)
  exact fun x y hxy ↦ eq_of_pow_eq_pow_of_commute hn (@Commute.all G cG.toCommMagma x y) hxy

/-- Every element in a model of `Theory.torsionFreeDivisibleGroup` has an $n$-th root ($n > 0$). -/
theorem exists_pow_eq_of_model_torsionFreeDivisibleGroup {n : ℕ} (hn : 0 < n) (x : G) :
    let _ : CommGroup G := commGroupOfModelCommGroup G
    ∃ y : G, y ^ n = x := (unpacked_dag_axioms G).2.2 n hn x

/-- Every model of `Theory.torsionFreeDivisibleGroup` is infinite (`Infinite G`). -/
theorem infinite_of_model_torsionFreeDivisibleGroup : Infinite G := by
  let _ : CommGroup G := commGroupOfModelCommGroup G
  have _ : Nontrivial G := nontrivial_of_model_torsionFreeDivisibleGroup G
  have _ : IsMulTorsionFree G := isMulTorsionFree_of_model_torsionFreeDivisibleGroup G
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hnotfin : ¬ IsOfFinOrder g := (isMulTorsionFree_iff_not_isOfFinOrder.mp ‹_›) hg
  have hstep : ∀ {i j : ℕ}, i < j → g ^ i ≠ g ^ j := fun {i j} hlt hij ↦
    hnotfin (isOfFinOrder_iff_pow_eq_one.mpr ⟨j - i, Nat.sub_pos_of_lt hlt,
      mul_left_cancel (a := g ^ i) (by rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hij])⟩)
  refine Infinite.of_injective (fun k : ℕ ↦ g ^ k) fun i j hij ↦ ?_
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (hstep hlt hij).elim
  · rfl
  · exact (hstep hgt hij.symm).elim

/-- Canonical `Module ℚ (Additive G)` structure extracted from a model of
`Theory.torsionFreeDivisibleGroup`. -/
@[instance_reducible] noncomputable def ratModuleAdditiveOfModel :
    let _ : CommGroup G := commGroupOfModelCommGroup G
    Module ℚ (Additive G) := by
  let _ : CommGroup G := commGroupOfModelCommGroup G
  have _ : IsMulTorsionFree G := isMulTorsionFree_of_model_torsionFreeDivisibleGroup G
  have _ : PaperLib.AddCommGroup.IsDivisible (Additive G) := ⟨fun x n hn ↦ by
    obtain ⟨y, hy⟩ := exists_pow_eq_of_model_torsionFreeDivisibleGroup G hn (Additive.toMul x)
    exact ⟨Additive.ofMul y, Additive.toMul.injective (by rwa [toMul_nsmul, toMul_ofMul])⟩⟩
  exact AddCommGroup.ratModuleOfIsDivisibleTorsionFree (Additive G)
end DAGModelProperties
end ModelExtraction

/-! ### 4. Fourier–Motzkin Word Normalization and Quantifier Elimination -/

section QuantifierElimination
/-- Decomposes `t : Language.group.Term (α ⊕ Fin (n + 1))` into its `Fin.last n` exponent and a
residual term over `α ⊕ Fin n`. -/
def splitLastTerm {α : Type*} {n : ℕ} :
    Language.group.Term (α ⊕ Fin (n + 1)) → ℤ × Language.group.Term (α ⊕ Fin n)
  | .var (.inl a) => (0, .var (.inl a))
  | .var (.inr i) => if h : i = Fin.last n then (1, 1) else (0, .var (.inr (i.castPred h)))
  | .func .one _ => (0, 1)
  | .func .inv ts => let p := splitLastTerm (ts 0); (-p.1, p.2⁻¹)
  | .func .mul ts =>
    let p₁ := splitLastTerm (ts 0); let p₂ := splitLastTerm (ts 1); (p₁.1 + p₂.1, p₁.2 * p₂.2)

/-- Normalizes an atomic equality `t₁ = t₂` over `(α, n + 1)` into `(m, w)` with `m : ℕ` and
`w : Language.group.Term (α ⊕ Fin n)` representing `y ^ m = w`. -/
def normalizeAtom {α : Type*} {n : ℕ} (t₁ t₂ : Language.group.Term (α ⊕ Fin (n + 1))) :
    ℕ × Language.group.Term (α ⊕ Fin n) :=
  let p₁ := splitLastTerm t₁; let p₂ := splitLastTerm t₂
  let d : ℤ := p₁.1 - p₂.1; let u := p₂.2 * p₁.2⁻¹
  if 0 ≤ d then (d.toNat, u) else ((-d).toNat, u⁻¹)
section InCommGroup
variable {G : Type*} [CommGroup G]
attribute [local instance] TauCeti.Group.structureOfGroup
/-- In a commutative group `G`, realizing `t` on `Sum.elim v (Fin.snoc xs y)` factors as
`y ^ (splitLastTerm t).1 * ((splitLastTerm t).2).realize (Sum.elim v xs)`. -/
@[simp, grind =] theorem realize_splitLastTerm {α : Type*} {n : ℕ}
    (t : Language.group.Term (α ⊕ Fin (n + 1))) (v : α → G) (xs : Fin n → G) (y : G) :
    t.realize (Sum.elim v (Fin.snoc xs y)) =
      y ^ (splitLastTerm t).1 * ((splitLastTerm t).2).realize (Sum.elim v xs) := by
  induction t with
  | var w =>
    rcases w with a | i
    · simp [splitLastTerm]
    · dsimp only [splitLastTerm]; split_ifs with h
      · subst h; simp
      · simp only [Term.realize_var, Sum.elim_inr, zpow_zero, one_mul]
        conv_lhs => rw [← Fin.castSucc_castPred i h]
        exact Fin.snoc_castSucc (α := fun _ ↦ G) y xs (i.castPred h)
  | func f ts ih =>
    cases f with
    | one => simp [splitLastTerm, Term.realize]
    | inv =>
      simp only [splitLastTerm, Term.realize, TauCeti.Group.funMap_inv, TauCeti.Group.realize_inv]
      rw [ih 0, mul_inv, zpow_neg]
    | mul =>
      simp only [splitLastTerm, Term.realize, TauCeti.Group.funMap_mul, TauCeti.Group.realize_mul]
      rw [ih 0, ih 1, zpow_add]; ac_rfl

/-- Semantic equivalence of an atomic equality `t₁ = t₂` with its normalized form `y ^ m = w`. -/
theorem realize_normalizeAtom {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.group.Term (α ⊕ Fin (n + 1))) (v : α → G) (xs : Fin n → G) (y : G) :
    (t₁.realize (Sum.elim v (Fin.snoc xs y)) = t₂.realize (Sum.elim v (Fin.snoc xs y))) ↔
      y ^ (normalizeAtom t₁ t₂).1 = ((normalizeAtom t₁ t₂).2).realize (Sum.elim v xs) := by
  rw [realize_splitLastTerm t₁, realize_splitLastTerm t₂]
  set z₁ := (splitLastTerm t₁).1; set u₁ := ((splitLastTerm t₁).2).realize (Sum.elim v xs)
  set z₂ := (splitLastTerm t₂).1; set u₂ := ((splitLastTerm t₂).2).realize (Sum.elim v xs)
  have h1 : y ^ z₁ * u₁ = y ^ z₂ * u₂ ↔ y ^ (z₁ - z₂) = u₂ * u₁⁻¹ := by
    rw [zpow_sub]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc y ^ z₁ * (y ^ z₂)⁻¹ = (y ^ z₁ * u₁) * u₁⁻¹ * (y ^ z₂)⁻¹ := by group
        _ = (y ^ z₂ * u₂) * u₁⁻¹ * (y ^ z₂)⁻¹ := by rw [h]
        _ = (y ^ z₂ * (y ^ z₂)⁻¹) * (u₂ * u₁⁻¹) := by ac_rfl
        _ = u₂ * u₁⁻¹ := by rw [mul_inv_cancel, one_mul]
    · calc y ^ z₁ * u₁ = (y ^ z₁ * (y ^ z₂)⁻¹) * y ^ z₂ * u₁ := by group
        _ = (u₂ * u₁⁻¹) * y ^ z₂ * u₁ := by rw [h]
        _ = y ^ z₂ * u₂ * (u₁⁻¹ * u₁) := by ac_rfl
        _ = y ^ z₂ * u₂ := by rw [inv_mul_cancel, mul_one]
  rw [h1]; dsimp only [normalizeAtom]; split_ifs with hd
  · simp only [TauCeti.Group.realize_mul, TauCeti.Group.realize_inv]
    rw [← zpow_natCast, Int.toNat_of_nonneg hd]
  · simp only [TauCeti.Group.realize_inv, TauCeti.Group.realize_mul]
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -(z₁ - z₂)), zpow_neg, inv_inj]
end InCommGroup
private lemma realize_commGroup_model_eq {C : Type*} [S : Language.group.Structure C]
    [C ⊨ Theory.commGroup] {α : Type*} {k : ℕ}
    (φ : Language.group.BoundedFormula α k) (v : α → C) (xs : Fin k → C) :
    @BoundedFormula.Realize Language.group C S α k φ v xs ↔
      @BoundedFormula.Realize Language.group C
        (@TauCeti.Group.structureOfGroup C (commGroupOfModelCommGroup C).toOne
          (commGroupOfModelCommGroup C).toInv (commGroupOfModelCommGroup C).toMul) α k φ v xs :=
  Eq.to_iff (congrArg (fun S' ↦ @BoundedFormula.Realize Language.group C S' α k φ v xs)
    (structureOfGroup_commGroupOfModelCommGroup C).symm)

/-- Modulo `Theory.commGroup`, every term `t` in `(α, n + 1)` equals
`y ^ z * u.relabel (Sum.map id Fin.castSucc)` for `z = (splitLastTerm t).1` and
`u = (splitLastTerm t).2`. -/
theorem splitLastTerm_iff_commGroup {α : Type*} {n : ℕ}
    (t : Language.group.Term (α ⊕ Fin (n + 1))) :
    Theory.commGroup ⊨ᵇ
      (t =' ((Term.var (Sum.inr (Fin.last n))) ^ (splitLastTerm t).1 *
        ((splitLastTerm t).2).relabel (Sum.map id Fin.castSucc))) := by
  intro M v xs; rw [realize_commGroup_model_eq]
  let _ : CommGroup M := commGroupOfModelCommGroup M
  let _ : Language.group.Structure M := TauCeti.Group.structureOfGroup M
  simp only [realize_bdEqual, TauCeti.Group.realize_mul, realize_zpow, Term.realize_var,
    Sum.elim_inr, Term.realize_relabel]
  have hcomp : Sum.elim v xs ∘ Sum.map id Fin.castSucc = Sum.elim v (xs ∘ Fin.castSucc) := by
    ext (_ | _) <;> rfl
  rw [hcomp]; conv_lhs => rw [← Fin.snoc_init_self xs]
  exact realize_splitLastTerm t v (xs ∘ Fin.castSucc) (xs (Fin.last n))

/-- Modulo `Theory.commGroup`, every atomic formula `t₁ =' t₂` over `(α, n + 1)` is equivalent to
`y ^ m =' w.relabel (Sum.map id Fin.castSucc)` where `(m, w) = normalizeAtom t₁ t₂`. -/
theorem normalizeAtom_iff_commGroup {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.group.Term (α ⊕ Fin (n + 1))) :
    (t₁ =' t₂) ⇔[Theory.commGroup]
      (((Term.var (Sum.inr (Fin.last n))) ^ (normalizeAtom t₁ t₂).1) ='
        ((normalizeAtom t₁ t₂).2).relabel (Sum.map id Fin.castSucc)) := by
  intro M v xs; rw [realize_commGroup_model_eq]
  let _ : CommGroup M := commGroupOfModelCommGroup M
  let _ : Language.group.Structure M := TauCeti.Group.structureOfGroup M
  rw [BoundedFormula.realize_iff, realize_bdEqual, realize_bdEqual, realize_npow,
    Term.realize_var, Sum.elim_inr, Term.realize_relabel]
  have hcomp : Sum.elim v xs ∘ Sum.map id Fin.castSucc = Sum.elim v (xs ∘ Fin.castSucc) := by
    ext (_ | _) <;> rfl
  rw [hcomp]; conv_lhs => rw [← Fin.snoc_init_self xs]
  exact realize_normalizeAtom t₁ t₂ v (xs ∘ Fin.castSucc) (xs (Fin.last n))

private abbrev NormLit (α : Type*) (n : ℕ) := Bool × ℕ × Language.group.Term (α ⊕ Fin n)

private def evalNormLit {G : Type*} [Group G] {α : Type*} {n : ℕ}
    (v : α → G) (xs : Fin n → G) (y : G) (lit : NormLit α n) : Prop :=
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  if lit.1 then y ^ lit.2.1 = lit.2.2.realize (Sum.elim v xs)
  else y ^ lit.2.1 ≠ lit.2.2.realize (Sum.elim v xs)

private lemma exists_normLit_of_isLiteral {α : Type*} {n : ℕ}
    {δ : Language.group.BoundedFormula α (n + 1)} (hδ : δ.IsLiteral) :
    ∃ lit : NormLit α n, ∀ {G : Type*} [CommGroup G] (v : α → G) (xs : Fin n → G) (y : G),
      @BoundedFormula.Realize Language.group G (TauCeti.Group.structureOfGroup G) _ _
        δ v (Fin.snoc xs y) ↔ evalNormLit v xs y lit := by
  rcases hδ with hA | ⟨φ, hA, rfl⟩
  · cases hA with
    | equal t₁ t₂ =>
      refine ⟨(true, normalizeAtom t₁ t₂), fun {G} _ v xs y ↦ ?_⟩
      let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
      simpa only [realize_bdEqual, evalNormLit, ↓reduceIte] using realize_normalizeAtom t₁ t₂ v xs y
    | rel r _ => exact nomatch r
  · cases hA with
    | equal t₁ t₂ =>
      refine ⟨(false, normalizeAtom t₁ t₂), fun {G} _ v xs y ↦ ?_⟩
      let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
      simpa only [realize_not, realize_bdEqual, evalNormLit, Bool.false_eq_true, ↓reduceIte] using
        not_congr (realize_normalizeAtom t₁ t₂ v xs y)
    | rel r _ => exact nomatch r

private lemma exists_normLit_list {α : Type*} {n : ℕ}
    {l : List (Language.group.BoundedFormula α (n + 1))} (hl : ∀ δ ∈ l, δ.IsLiteral) :
    ∃ L : List (NormLit α n), ∀ {G : Type*} [CommGroup G] (v : α → G) (xs : Fin n → G) (y : G),
      @BoundedFormula.Realize Language.group G (TauCeti.Group.structureOfGroup G) _ _
        (listInf l) v (Fin.snoc xs y) ↔ ∀ lit ∈ L, evalNormLit v xs y lit := by
  induction l with
  | nil => exact ⟨[], fun {_} _ _ _ _ ↦ by simp⟩
  | cons δ ls ih =>
    obtain ⟨lit, hlit⟩ := exists_normLit_of_isLiteral (hl δ List.mem_cons_self)
    obtain ⟨L, hL⟩ := ih (fun θ hθ ↦ hl θ (List.mem_cons_of_mem δ hθ))
    refine ⟨lit :: L, fun {G} _ v xs y ↦ ?_⟩
    let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
    rw [listInf_cons, realize_inf, hlit v xs y, hL v xs y, List.forall_mem_cons]

private def signedEqual {α : Type*} {n : ℕ} (pos : Bool)
    (t₁ t₂ : Language.group.Term (α ⊕ Fin n)) : Language.group.BoundedFormula α n :=
  if pos then t₁ =' t₂ else ∼(t₁ =' t₂)

private lemma isQF_signedEqual {α : Type*} {n : ℕ} (pos : Bool)
    (t₁ t₂ : Language.group.Term (α ⊕ Fin n)) : (signedEqual pos t₁ t₂).IsQF := by
  dsimp only [signedEqual]; split_ifs
  · exact (IsAtomic.equal _ _).isQF
  · exact (IsAtomic.equal _ _).isQF.not

private def zeroLitFormula {α : Type*} {n : ℕ} (lit : NormLit α n) :
    Language.group.BoundedFormula α n := signedEqual lit.1 1 lit.2.2

private lemma realize_zeroLitFormula {G : Type*} [Group G] {α : Type*} {n : ℕ}
    (v : α → G) (xs : Fin n → G) (y : G) (lit : NormLit α n) (hm : lit.2.1 = 0) :
    @BoundedFormula.Realize Language.group G (TauCeti.Group.structureOfGroup G) _ _
      (zeroLitFormula lit) v xs ↔ evalNormLit v xs y lit := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  rcases lit with ⟨b, m, w⟩; dsimp only at hm; subst hm
  cases b <;> simp [zeroLitFormula, signedEqual, evalNormLit]

private def substPosRootFormula {α : Type*} {n : ℕ} (m₀ : ℕ)
    (w₀ : Language.group.Term (α ⊕ Fin n)) (lit : NormLit α n) :
    Language.group.BoundedFormula α n := signedEqual lit.1 (w₀ ^ lit.2.1) (lit.2.2 ^ m₀)

private lemma realize_substPosRootFormula {G : Type*} [CommGroup G] [IsMulTorsionFree G]
    {α : Type*} {n : ℕ} (v : α → G) (xs : Fin n → G) {m₀ : ℕ} (hm₀ : 0 < m₀)
    {w₀ : Language.group.Term (α ⊕ Fin n)}
    {y : G} (hy : y ^ m₀ = @Term.realize Language.group G (TauCeti.Group.structureOfGroup G) _
      (Sum.elim v xs) w₀) (lit : NormLit α n) :
    @BoundedFormula.Realize Language.group G (TauCeti.Group.structureOfGroup G) _ _
      (substPosRootFormula m₀ w₀ lit) v xs ↔ evalNormLit v xs y lit := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  rcases lit with ⟨b, m, w⟩
  have hinj : ∀ a₁ a₂ : G, a₁ ^ m₀ = a₂ ^ m₀ ↔ a₁ = a₂ := fun a₁ a₂ ↦
    ⟨fun h ↦ eq_of_pow_eq_pow_of_commute hm₀.ne' (Commute.all a₁ a₂) h, congrArg (· ^ m₀)⟩
  have heq : w₀.realize (Sum.elim v xs) ^ m = w.realize (Sum.elim v xs) ^ m₀ ↔
      y ^ m = w.realize (Sum.elim v xs) := by rw [← hy, ← pow_mul, mul_comm m₀ m, pow_mul, hinj]
  cases b
  · simpa only [substPosRootFormula, signedEqual, Bool.false_eq_true, ↓reduceIte, realize_not,
      realize_bdEqual, realize_npow, evalNormLit] using not_congr heq
  · simpa only [substPosRootFormula, signedEqual, ↓reduceIte, realize_bdEqual, realize_npow,
      evalNormLit] using heq

private lemma exists_avoiding_pos_ineqs {G : Type*} [CommGroup G] [IsMulTorsionFree G] [Infinite G]
    (bad : List (ℕ × G)) (hbad : ∀ p ∈ bad, 0 < p.1) : ∃ y : G, ∀ p ∈ bad, y ^ p.1 ≠ p.2 := by
  have hfin : (⋃ p ∈ bad, {y : G | y ^ p.1 = p.2}).Finite :=
    (List.finite_toSet bad).biUnion fun p hp ↦ Set.Subsingleton.finite fun y₁ hy₁ y₂ hy₂ ↦
      eq_of_pow_eq_pow_of_commute (hbad p hp).ne' (Commute.all y₁ y₂) (hy₁.trans hy₂.symm)
  obtain ⟨y, -, hy⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  exact ⟨y, fun p hp heq ↦ hy (Set.mem_iUnion₂.mpr ⟨p, hp, heq⟩)⟩

private def elimNormLitList {α : Type*} {n : ℕ} (L : List (NormLit α n)) :
    Language.group.BoundedFormula α n :=
  let L₀ := L.filter (fun lit ↦ lit.2.1 == 0)
  let Lpos := L.filter (fun lit ↦ lit.2.1 != 0)
  let zeroPart := listInf (L₀.map zeroLitFormula)
  match Lpos.find? (fun lit ↦ lit.1) with
  | some ⟨_, m₀, w₀⟩ => zeroPart ⊓ listInf (Lpos.map (substPosRootFormula m₀ w₀))
  | none => zeroPart

private lemma isQF_elimNormLitList {α : Type*} {n : ℕ} (L : List (NormLit α n)) :
    (elimNormLitList L).IsQF := by
  dsimp only [elimNormLitList]
  have hz : (listInf ((L.filter (fun lit ↦ lit.2.1 == 0)).map zeroLitFormula)).IsQF := by
    refine IsQF.listInf ?_; simp only [List.mem_map]
    rintro _ ⟨lit, _, rfl⟩; exact isQF_signedEqual _ _ _
  split
  · refine hz.inf (IsQF.listInf ?_)
    simp only [List.mem_map]; rintro _ ⟨lit, _, rfl⟩; exact isQF_signedEqual _ _ _
  · exact hz

private lemma realize_elimNormLitList_group {G : Type*} [CommGroup G] [IsMulTorsionFree G]
    [Infinite G] (hdiv : ∀ m > 0, ∀ x : G, ∃ y : G, y ^ m = x)
    {α : Type*} {n : ℕ} (L : List (NormLit α n)) (v : α → G) (xs : Fin n → G) :
    @BoundedFormula.Realize Language.group G (TauCeti.Group.structureOfGroup G) _ _
      (elimNormLitList L) v xs ↔ ∃ y : G, ∀ lit ∈ L, evalNormLit v xs y lit := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  let L₀ := L.filter (fun lit ↦ lit.2.1 == 0)
  let Lpos := L.filter (fun lit ↦ lit.2.1 != 0)
  have hpart : ∀ y : G, (∀ lit ∈ L, evalNormLit v xs y lit) ↔
      (∀ lit ∈ L₀, evalNormLit v xs y lit) ∧ (∀ lit ∈ Lpos, evalNormLit v xs y lit) := fun y ↦ by
    refine ⟨fun h ↦ ⟨fun lit hlit ↦ h lit (List.mem_of_mem_filter hlit),
      fun lit hlit ↦ h lit (List.mem_of_mem_filter hlit)⟩, fun ⟨h₀, hp⟩ lit hlit ↦ ?_⟩
    by_cases hm : lit.2.1 = 0
    · exact h₀ lit (List.mem_filter.mpr ⟨hlit, by simp [hm]⟩)
    · exact hp lit (List.mem_filter.mpr ⟨hlit, by simp [hm]⟩)
  have hzero_iff : ∀ y : G, (listInf (L₀.map zeroLitFormula)).Realize v xs ↔
      ∀ lit ∈ L₀, evalNormLit v xs y lit := fun y ↦ by
    simp only [realize_listInf, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact forall_congr' fun lit ↦ imp_congr_right fun hlit ↦
      realize_zeroLitFormula v xs y lit (by simpa using (List.mem_filter.mp hlit).2)
  dsimp only [elimNormLitList]
  cases hfind : (L.filter (fun lit ↦ lit.2.1 != 0)).find? (fun lit ↦ lit.1) with
  | some lit₀ =>
    rcases lit₀ with ⟨b₀, m₀, w₀⟩
    have hmem₀ : (b₀, m₀, w₀) ∈ Lpos := List.mem_of_find?_eq_some hfind
    have hb₀ : b₀ = true := List.find?_some hfind; subst hb₀
    have hm₀ : 0 < m₀ := Nat.pos_of_ne_zero (by simpa [Lpos] using (List.mem_filter.mp hmem₀).2)
    obtain ⟨y₀, hy₀⟩ := hdiv m₀ hm₀ (w₀.realize (Sum.elim v xs))
    rw [realize_inf, hzero_iff y₀]
    simp only [realize_listInf, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine ⟨fun ⟨hz, hp⟩ ↦ ⟨y₀, (hpart y₀).mpr ⟨hz, fun lit hlit ↦
      (realize_substPosRootFormula v xs hm₀ hy₀ lit).mp (hp lit hlit)⟩⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨hz, hp⟩ := (hpart y).mp hy
    have hyy₀ : y = y₀ := eq_of_pow_eq_pow_of_commute hm₀.ne' (Commute.all y y₀)
      ((hp (true, m₀, w₀) hmem₀).trans hy₀.symm)
    subst hyy₀
    exact ⟨hz, fun lit hlit ↦ (realize_substPosRootFormula v xs hm₀ hy₀ lit).mpr (hp lit hlit)⟩
  | none =>
    have hnone : ∀ lit ∈ Lpos, lit.1 = false := fun lit hlit ↦ by
      have hf := List.find?_eq_none.mp hfind lit hlit; cases h1 : lit.1 <;> simp_all
    refine ⟨fun hz ↦ ?_, fun ⟨y, hy⟩ ↦ (hzero_iff y).mpr ((hpart y).mp hy).1⟩
    let bad : List (ℕ × G) := Lpos.map fun lit ↦ (lit.2.1, lit.2.2.realize (Sum.elim v xs))
    obtain ⟨y, hy⟩ := exists_avoiding_pos_ineqs bad (by
      simp only [bad, List.mem_map]; rintro _ ⟨lit, hlit, rfl⟩
      exact Nat.pos_of_ne_zero (by simpa [Lpos] using (List.mem_filter.mp hlit).2))
    refine ⟨y, (hpart y).mpr ⟨(hzero_iff y).mp hz, fun lit hlit ↦ ?_⟩⟩
    simpa [evalNormLit, hnone lit hlit] using hy _ (List.mem_map.mpr ⟨lit, hlit, rfl⟩)
end QuantifierElimination
end FirstOrder.Language.group
namespace FirstOrder.Language.Theory
open FirstOrder FirstOrder.Language FirstOrder.Language.group BoundedFormula TauCeti
/-- **Quantifier Elimination for $\mathrm{Th}_{\mathrm{DAG}}$**: the theory
`Theory.torsionFreeDivisibleGroup` of nontrivial torsion-free divisible abelian groups admits
quantifier elimination in `FirstOrder.Language.group`. -/
theorem hasQuantifierElimination_torsionFreeDivisibleGroup :
    Theory.torsionFreeDivisibleGroup.HasQuantifierElimination := by
  rw [Theory.hasQuantifierElimination_iff_ex_listInf_isLiteral]
  intro α n l hl
  obtain ⟨L, hL⟩ := Language.group.exists_normLit_list hl
  refine ⟨Language.group.elimNormLitList L, Language.group.isQF_elimNormLitList L, fun M v xs ↦ ?_⟩
  rw [BoundedFormula.realize_iff,
    Language.group.realize_commGroup_model_eq ((listInf l).ex),
    Language.group.realize_commGroup_model_eq (Language.group.elimNormLitList L)]
  let cM : CommGroup M := commGroupOfModelCommGroup M
  have htf := isMulTorsionFree_of_model_torsionFreeDivisibleGroup M
  have hinf := infinite_of_model_torsionFreeDivisibleGroup M
  have hdiv := fun m (hm : m > 0) (x : M) ↦
    exists_pow_eq_of_model_torsionFreeDivisibleGroup M hm x
  exact ((@BoundedFormula.realize_ex Language.group M
    (@TauCeti.Group.structureOfGroup M cM.toOne cM.toInv cM.toMul) α n (listInf l) v xs).trans
    (exists_congr fun y ↦ @hL M cM v xs y)).trans
    (@Language.group.realize_elimNormLitList_group M cM htf hinf hdiv α n L v xs).symm

/-- `Theory.torsionFreeDivisibleGroup` is substructure-complete. -/
theorem isSubstructureComplete_torsionFreeDivisibleGroup :
    Theory.torsionFreeDivisibleGroup.IsSubstructureComplete :=
  hasQuantifierElimination_iff_isSubstructureComplete.mp
    hasQuantifierElimination_torsionFreeDivisibleGroup

/-- `Theory.torsionFreeDivisibleGroup` is model-complete. -/
theorem isModelComplete_torsionFreeDivisibleGroup :
    Theory.torsionFreeDivisibleGroup.IsModelComplete :=
  hasQuantifierElimination_torsionFreeDivisibleGroup.isModelComplete
end FirstOrder.Language.Theory
namespace FirstOrder.Language
open FirstOrder FirstOrder.Language FirstOrder.Language.group BoundedFormula Cardinal TauCeti

/-! ### 5. Uncountable Categoricity, Completeness, Non-$\aleph_0$-Categoricity, and Minimality -/

section CategoricityAndCompleteness
private lemma nonempty_addEquiv_of_ratModule_card_eq {V W : Type w}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) (hV : #V = κ) (hW : #W = κ) : Nonempty (V ≃+ W) := by
  have hrank : Module.rank ℚ V = Module.rank ℚ W := by
    rw [Module.Free.rank_eq_mk_of_infinite_lt ℚ V (by simpa [mk_denumerable, hV] using hκ), hV,
      Module.Free.rank_eq_mk_of_infinite_lt ℚ W (by simpa [mk_denumerable, hW] using hκ), hW]
  obtain ⟨eLin⟩ := nonempty_linearEquiv_of_rank_eq (R := ℚ) (M := V) (M₁ := W) hrank
  exact ⟨eLin.toAddEquiv⟩

/-- **Uncountable Categoricity of $\mathrm{Th}_{\mathrm{DAG}}$**: for every uncountable cardinal
$\kappa > \aleph_0$, `Theory.torsionFreeDivisibleGroup` is $\kappa$-categorical. -/
theorem Theory.categorical_torsionFreeDivisibleGroup {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) :
    κ.Categorical Theory.torsionFreeDivisibleGroup := by
  intro M N hM hN
  let cM : CommGroup M := commGroupOfModelCommGroup M
  let cN : CommGroup N := commGroupOfModelCommGroup N
  let mM : Module ℚ (Additive M) := ratModuleAdditiveOfModel M
  let mN : Module ℚ (Additive N) := ratModuleAdditiveOfModel N
  obtain ⟨eAdd⟩ := @nonempty_addEquiv_of_ratModule_card_eq (Additive M) (Additive N)
    _ mM _ mN κ hκ hM hN
  let eLang : @Language.Equiv Language.group M N
      (@TauCeti.Group.structureOfGroup M cM.toOne cM.toInv cM.toMul)
      (@TauCeti.Group.structureOfGroup N cN.toOne cN.toInv cN.toMul) :=
    (@groupLanguageEquiv M N cM.toGroup cN.toGroup).symm (AddEquiv.toMultiplicative eAdd)
  exact ⟨structureOfGroup_commGroupOfModelCommGroup M ▸
    structureOfGroup_commGroupOfModelCommGroup N ▸ eLang⟩

/-- `Theory.torsionFreeDivisibleGroup` is satisfiable (modeled by `Multiplicative ℚ`). -/
theorem Theory.isSatisfiable_torsionFreeDivisibleGroup :
    Theory.torsionFreeDivisibleGroup.IsSatisfiable := by
  let _ : Language.group.Structure (Multiplicative ℚ) :=
    TauCeti.Group.structureOfGroup (Multiplicative ℚ)
  have _ := models_torsionFreeDivisibleGroup_multiplicative_rat
  exact Theory.Model.isSatisfiable (Multiplicative ℚ)

private lemma lift_card_group_le_succ_aleph0 :
    Cardinal.lift.{0} Language.group.card ≤ Cardinal.lift.{0} (Order.succ (ℵ₀ : Cardinal.{0})) := by
  simp only [card_group, lift_id]
  exact (natCast_lt_aleph0 (n := 3)).le.trans (Order.le_succ ℵ₀)

/-- `Theory.torsionFreeDivisibleGroup` is a complete first-order theory. -/
theorem Theory.isComplete_torsionFreeDivisibleGroup :
    Theory.torsionFreeDivisibleGroup.IsComplete :=
  PaperLib.Cardinal.Categorical.isComplete_of_infinite_models
    (Theory.categorical_torsionFreeDivisibleGroup.{0}
      (κ := Order.succ ℵ₀) (Order.lt_succ ℵ₀))
    (Order.le_succ ℵ₀) lift_card_group_le_succ_aleph0
    Theory.isSatisfiable_torsionFreeDivisibleGroup
    (fun M _ _ _ ↦ infinite_of_model_torsionFreeDivisibleGroup M)

/-- Any two models `G` and `H` of `Theory.torsionFreeDivisibleGroup` in arbitrary independent
universes are elementarily equivalent (`G ≅[Language.group] H`). -/
theorem group.elementarilyEquivalent_of_model_torsionFreeDivisibleGroup
    (G : Type w₁) (H : Type w₂) [Language.group.Structure G] [Language.group.Structure H]
    [G ⊨ Theory.torsionFreeDivisibleGroup] [H ⊨ Theory.torsionFreeDivisibleGroup] :
    G ≅[Language.group] H := by
  have _ : Infinite G := infinite_of_model_torsionFreeDivisibleGroup G
  have _ : Infinite H := infinite_of_model_torsionFreeDivisibleGroup H
  exact PaperLib.Cardinal.Categorical.elementarilyEquivalent_of_infinite
    (Theory.categorical_torsionFreeDivisibleGroup.{0}
      (κ := Order.succ ℵ₀) (Order.lt_succ ℵ₀))
    (Order.le_succ ℵ₀) lift_card_group_le_succ_aleph0 G H
section MultiplicativeRatModules
attribute [local instance] TauCeti.Group.structureOfGroup
/-- Any two nontrivial torsion-free divisible abelian groups (`Multiplicative V` and
`Multiplicative W` for nontrivial $\mathbb{Q}$-vector spaces `V` and `W` in arbitrary universes)
are elementarily equivalent in `FirstOrder.Language.group`. -/
theorem group.elementarilyEquivalent_multiplicative_of_ratModule
    (V : Type w₁) (W : Type w₂) [AddCommGroup V] [Module ℚ V] [Nontrivial V]
    [AddCommGroup W] [Module ℚ W] [Nontrivial W] :
    Multiplicative V ≅[Language.group] Multiplicative W := by
  have _ := models_torsionFreeDivisibleGroup_multiplicative_of_ratModule V
  have _ := models_torsionFreeDivisibleGroup_multiplicative_of_ratModule W
  exact elementarilyEquivalent_of_model_torsionFreeDivisibleGroup
    (Multiplicative V) (Multiplicative W)

/-- Any two nontrivial torsion-free divisible additive commutative groups `A` and `B` (in
arbitrary independent universes) have elementarily equivalent multiplicative groups in
`FirstOrder.Language.group`. -/
theorem group.elementarilyEquivalent_multiplicative_of_isDivisible
    (A : Type w₁) (B : Type w₂) [AddCommGroup A] [IsAddTorsionFree A]
      [PaperLib.AddCommGroup.IsDivisible A]
    [Nontrivial A] [AddCommGroup B] [IsAddTorsionFree B] [PaperLib.AddCommGroup.IsDivisible B]
    [Nontrivial B] :
    Multiplicative A ≅[Language.group] Multiplicative B := by
  let _ : Module ℚ A := AddCommGroup.ratModuleOfIsDivisibleTorsionFree A
  let _ : Module ℚ B := AddCommGroup.ratModuleOfIsDivisibleTorsionFree B
  exact elementarilyEquivalent_multiplicative_of_ratModule A B

/-- Concrete cross-cardinality elementary equivalence: `Multiplicative ℚ` and `Multiplicative ℝ`
are elementarily equivalent in `FirstOrder.Language.group`. -/
theorem group.elementarilyEquivalent_multiplicative_rat_real :
    Multiplicative ℚ ≅[Language.group] Multiplicative ℝ :=
  elementarilyEquivalent_multiplicative_of_ratModule ℚ ℝ
end MultiplicativeRatModules
/-- **Failure of $\aleph_0$-Categoricity of $\mathrm{Th}_{\mathrm{DAG}}$**: `Multiplicative ℚ`
(rational rank $1$) and `Multiplicative (ℚ × ℚ)` (rational rank $2$) are non-isomorphic countable
models of `Theory.torsionFreeDivisibleGroup`. -/
theorem Theory.not_aleph0_categorical_torsionFreeDivisibleGroup :
    ¬ (ℵ₀ : Cardinal.{0}).Categorical Theory.torsionFreeDivisibleGroup := by
  intro hcat
  let _ : Language.group.Structure (Multiplicative ℚ) :=
    TauCeti.Group.structureOfGroup (Multiplicative ℚ)
  let _ : Language.group.Structure (Multiplicative (ℚ × ℚ)) :=
    TauCeti.Group.structureOfGroup (Multiplicative (ℚ × ℚ))
  have _ := models_torsionFreeDivisibleGroup_multiplicative_of_ratModule ℚ
  have _ := models_torsionFreeDivisibleGroup_multiplicative_of_ratModule (ℚ × ℚ)
  have hcard1 : #(Multiplicative ℚ) = ℵ₀ :=
    Multiplicative.toAdd.cardinal_eq.trans (mk_denumerable ℚ)
  have hcard2 : #(Multiplicative (ℚ × ℚ)) = ℵ₀ := by
    rw [Multiplicative.toAdd.cardinal_eq, mk_prod, mk_denumerable ℚ, lift_id, mul_aleph0_eq le_rfl]
  obtain ⟨eL⟩ := PaperLib.Cardinal.Categorical.nonempty_equiv hcat
    (Multiplicative ℚ) (Multiplicative (ℚ × ℚ)) hcard1 hcard2
  let eMul : Multiplicative ℚ ≃* Multiplicative (ℚ × ℚ) := groupLanguageEquiv eL
  let q₁ : ℚ := Multiplicative.toAdd (eMul.symm (Multiplicative.ofAdd (1, 0)))
  let q₂ : ℚ := Multiplicative.toAdd (eMul.symm (Multiplicative.ofAdd (0, 1)))
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ by
    have h1 : eMul.symm (Multiplicative.ofAdd (1, 0)) = 1 := Multiplicative.toAdd.injective h0
    have h10 : Multiplicative.ofAdd ((1 : ℚ), (0 : ℚ)) = 1 := by
      rw [← eMul.apply_symm_apply (Multiplicative.ofAdd (1, 0)), h1, map_one]
    exact one_ne_zero (congrArg Prod.fst (Multiplicative.ofAdd.injective h10))
  have hrel_add : (q₂.num * (q₁.den : ℤ)) • q₁ = (q₁.num * (q₂.den : ℤ)) • q₂ := by
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    calc ((q₂.num : ℚ) * q₁.den) * q₁ = (q₂.num : ℚ) * ((q₁.den : ℚ) * q₁) := by ring
      _ = (q₂.num : ℚ) * q₁.num := by rw [Rat.den_mul_eq_num q₁]
      _ = (q₁.num : ℚ) * ((q₂.den : ℚ) * q₂) := by rw [Rat.den_mul_eq_num q₂]; ring
      _ = ((q₁.num : ℚ) * q₂.den) * q₂ := by ring
  have hrel_mul :
      (eMul.symm (Multiplicative.ofAdd (1, 0))) ^ (q₂.num * (q₁.den : ℤ)) =
        (eMul.symm (Multiplicative.ofAdd (0, 1))) ^ (q₁.num * (q₂.den : ℤ)) :=
    Multiplicative.toAdd.injective (by simpa only [toAdd_zpow] using hrel_add)
  have himg := congrArg (Multiplicative.toAdd ∘ eMul) hrel_mul
  simp only [Function.comp_apply, map_zpow, eMul.apply_symm_apply, toAdd_zpow, toAdd_ofAdd] at himg
  have hsnd := congrArg Prod.snd himg
  simp only [Prod.smul_snd, smul_zero, zsmul_one] at hsnd
  have hnum0 : q₁.num = 0 := (mul_eq_zero.mp (Int.cast_eq_zero.mp hsnd.symm)).resolve_right
    (Int.natCast_ne_zero.mpr q₂.den_nz)
  exact hq₁_ne (Rat.num_eq_zero.mp hnum0)
end CategoricityAndCompleteness

/-! ### 6. Strong Minimality and Failure Witnesses on Integers -/

section StrongMinimalityAndIntFailure
private def qfAtomBound {α : Type*} : ∀ {m : ℕ}, Language.group.BoundedFormula α m → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 1
  | _, .rel r _ => nomatch r
  | _, .imp φ₁ φ₂ => qfAtomBound φ₁ + qfAtomBound φ₂
  | _, .all _ => 0

private lemma encard_fiber_le_qfAtomBound {G : Type*} [CommGroup G] [IsMulTorsionFree G]
    {α : Type*} {n : ℕ} {ψ : Language.group.BoundedFormula α (n + 1)} (hψ : ψ.IsQF)
    (v : α → G) (xs : Fin n → G) :
    {y : G | @BoundedFormula.Realize Language.group G (TauCeti.Group.structureOfGroup G) _ _
      ψ v (Fin.snoc xs y)}.encard ≤ qfAtomBound ψ ∨
      {y : G | ¬ @BoundedFormula.Realize Language.group G (TauCeti.Group.structureOfGroup G) _ _
        ψ v (Fin.snoc xs y)}.encard ≤ qfAtomBound ψ := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  induction hψ with
  | falsum =>
    left
    have hempty : {y : G | (⊥ : Language.group.BoundedFormula α (n + 1)).Realize v
        (Fin.snoc xs y)} = ∅ := by ext y; exact ⟨False.elim, False.elim⟩
    change {y : G | (⊥ : Language.group.BoundedFormula α (n + 1)).Realize v
      (Fin.snoc xs y)}.encard ≤ _
    rw [hempty, Set.encard_empty]; exact bot_le
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ =>
      have hbound : qfAtomBound (t₁ =' t₂) = 1 := by dsimp only [Term.bdEqual, qfAtomBound]
      rw [hbound, Nat.cast_one]
      have hnorm : ∀ y : G, (t₁ =' t₂).Realize v (Fin.snoc xs y) ↔
          y ^ (normalizeAtom t₁ t₂).1 = ((normalizeAtom t₁ t₂).2).realize (Sum.elim v xs) :=
        fun y ↦ realize_normalizeAtom t₁ t₂ v xs y
      by_cases hm : (normalizeAtom t₁ t₂).1 = 0
      · by_cases hw : (1 : G) = ((normalizeAtom t₁ t₂).2).realize (Sum.elim v xs)
        · right
          have hempty : {y : G | ¬ (t₁ =' t₂).Realize v (Fin.snoc xs y)} = ∅ := by
            ext y; rw [Set.mem_ofPred_eq, hnorm y, hm, pow_zero]; exact ⟨fun h ↦ h hw, False.elim⟩
          rw [hempty, Set.encard_empty]; exact bot_le
        · left
          have hempty : {y : G | (t₁ =' t₂).Realize v (Fin.snoc xs y)} = ∅ := by
            ext y; rw [Set.mem_ofPred_eq, hnorm y, hm, pow_zero]; exact ⟨hw, False.elim⟩
          rw [hempty, Set.encard_empty]; exact bot_le
      · left
        exact Set.encard_le_one_iff.mpr fun y₁ y₂ hy₁ hy₂ ↦
          eq_of_pow_eq_pow_of_commute hm (Commute.all y₁ y₂)
            (((hnorm y₁).mp hy₁).trans ((hnorm y₂).mp hy₂).symm)
    | rel r _ => exact nomatch r
  | @imp φ₁ φ₂ _ _ ih₁ ih₂ =>
    simp only [qfAtomBound, Nat.cast_add, realize_imp]
    let P₁ : Set G := {y : G | φ₁.Realize v (Fin.snoc xs y)}
    let P₂ : Set G := {y : G | φ₂.Realize v (Fin.snoc xs y)}
    have hpos : {y : G | φ₁.Realize v (Fin.snoc xs y) → φ₂.Realize v (Fin.snoc xs y)} =
        P₁ᶜ ∪ P₂ := by ext y; simp [P₁, P₂, imp_iff_not_or]
    have hneg : {y : G | ¬ (φ₁.Realize v (Fin.snoc xs y) → φ₂.Realize v (Fin.snoc xs y))} =
        P₁ ∩ P₂ᶜ := by ext y; simp [P₁, P₂, not_imp]
    rw [hpos, hneg]
    rcases ih₁ with h₁ | h₁c
    · exact Or.inr ((Set.encard_le_encard Set.inter_subset_left).trans (h₁.trans le_self_add))
    · rcases ih₂ with h₂ | h₂c
      · exact Or.inl ((Set.encard_union_le _ _).trans (add_le_add h₁c h₂))
      · exact Or.inr ((Set.encard_le_encard Set.inter_subset_right).trans (h₂c.trans le_add_self))

private lemma isStronglyMinimal_of_dag_group {G : Type w} [CommGroup G] [IsMulTorsionFree G]
    [Infinite G] :
    let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
    [G ⊨ Theory.torsionFreeDivisibleGroup] → Language.group.IsStronglyMinimal G := by
  let _ : Language.group.Structure G := TauCeti.Group.structureOfGroup G
  intro _
  rw [isStronglyMinimal_iff]; refine ⟨‹Infinite G›, fun m φ ↦ ?_⟩
  have hQE_G : Structure.HasQuantifierElimination Language.group G :=
    Theory.hasQuantifierElimination_torsionFreeDivisibleGroup.structure_of_model G
  obtain ⟨ψ, hψQF, hψIff⟩ := hQE_G (Fin m) 1 (BoundedFormula.unshiftFormula φ)
  refine ⟨qfAtomBound ψ, fun u ↦ ?_⟩
  have hrel : ∀ y : G, φ.Realize (Sum.elim u (fun _ ↦ y)) ↔ ψ.Realize u (Fin.snoc ![] y) := by
    intro y; rw [← hψIff u (Fin.snoc ![] y), BoundedFormula.realize_unshiftFormula]
    have hsnoc : (Fin.snoc ![] y : Fin 1 → G) = fun _ ↦ y :=
      funext fun i ↦ by simp [Fin.eq_zero i]
    rw [hsnoc]
  have hset1 : {y : G | φ.Realize (Sum.elim u (fun _ ↦ y))} =
      {y : G | ψ.Realize u (Fin.snoc ![] y)} := Set.ext hrel
  have hset2 : {y : G | ¬ φ.Realize (Sum.elim u (fun _ ↦ y))} =
      {y : G | ¬ ψ.Realize u (Fin.snoc ![] y)} := Set.ext fun y ↦ not_congr (hrel y)
  rw [hset1, hset2]; exact encard_fiber_le_qfAtomBound hψQF u ![]

/-- **Strong Minimality of $\mathrm{Th}_{\mathrm{DAG}}$**: every model `G` of
`Theory.torsionFreeDivisibleGroup` is strongly minimal in `FirstOrder.Language.group`. -/
theorem group.isStronglyMinimal_of_model_torsionFreeDivisibleGroup
    (G : Type w) [Language.group.Structure G] [hM : G ⊨ Theory.torsionFreeDivisibleGroup] :
    Language.group.IsStronglyMinimal G := by
  let cG : CommGroup G := commGroupOfModelCommGroup G
  have htf := isMulTorsionFree_of_model_torsionFreeDivisibleGroup G
  have hinf := infinite_of_model_torsionFreeDivisibleGroup G
  have hS := structureOfGroup_commGroupOfModelCommGroup G
  exact hS ▸ @isStronglyMinimal_of_dag_group G cG htf hinf (hS.symm ▸ hM)

/-- The subset of squares `{x | ∃ y, y * y = x}` in `Multiplicative ℤ`. -/
def group.multiplicativeIntSquares : Set (Multiplicative ℤ) :=
  {x : Multiplicative ℤ | ∃ y : Multiplicative ℤ, y * y = x}

/-- Definitional equation for `group.multiplicativeIntSquares`. -/
theorem group.multiplicativeIntSquares_def :
    multiplicativeIntSquares = {x : Multiplicative ℤ | ∃ y : Multiplicative ℤ, y * y = x} := rfl

/-- Membership characterization for `group.multiplicativeIntSquares`. -/
@[simp, grind =] theorem group.mem_multiplicativeIntSquares_iff (x : Multiplicative ℤ) :
    x ∈ multiplicativeIntSquares ↔ ∃ y : Multiplicative ℤ, y * y = x := Iff.rfl
section MultiplicativeIntWitnesses
attribute [local instance] TauCeti.Group.structureOfGroup
/-- `multiplicativeIntSquares` is `∅`-definable in `Multiplicative ℤ` over `Language.group`. -/
theorem group.definable_multiplicativeIntSquares :
    (∅ : Set (Multiplicative ℤ)).Definable₁ Language.group multiplicativeIntSquares := by
  rw [Set.Definable₁, Set.empty_definable_iff]
  refine ⟨∃' (((&0 : Language.group.Term (Fin 1 ⊕ Fin 1)) * &0) =' Term.var (Sum.inl 0)), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.Realize, realize_ex, realize_bdEqual,
    TauCeti.Group.realize_mul, Term.realize_var, Sum.elim_inl]
  exact Iff.rfl

private lemma infinite_multiplicativeIntSquares : multiplicativeIntSquares.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ Multiplicative.ofAdd (2 * (k : ℤ))) (fun i j hij ↦ ?_) (fun k ↦ ?_)
  · have h := congrArg Multiplicative.toAdd hij; simp only [toAdd_ofAdd] at h; omega
  · exact ⟨Multiplicative.ofAdd k, by ext; change (k : ℤ) + k = 2 * k; omega⟩

private lemma infinite_compl_multiplicativeIntSquares : multiplicativeIntSquaresᶜ.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ Multiplicative.ofAdd (2 * (k : ℤ) + 1)) (fun i j hij ↦ ?_) (fun k ↦ ?_)
  · have h := congrArg Multiplicative.toAdd hij; simp only [toAdd_ofAdd] at h; omega
  · rintro ⟨y, hy⟩
    have h := congrArg Multiplicative.toAdd hy
    change Multiplicative.toAdd y + Multiplicative.toAdd y = 2 * (k : ℤ) + 1 at h; omega

/-- **Non-Minimality of `Multiplicative ℤ`**: equipped with `TauCeti.Group.structureOfGroup`,
`Multiplicative ℤ` is not minimal in `FirstOrder.Language.group` (witnessed by the infinite
coinfinite $\emptyset$-definable subgroup of squares). -/
theorem group.not_isMinimal_multiplicative_int :
    ¬ Language.group.IsMinimal (Multiplicative ℤ) := by
  rw [isMinimal_iff]; rintro ⟨_, hmin⟩
  rcases hmin multiplicativeIntSquares
      (definable_multiplicativeIntSquares.mono (Set.empty_subset _)) with hfin | hcfin
  · exact infinite_multiplicativeIntSquares hfin
  · exact infinite_compl_multiplicativeIntSquares hcfin

/-- **Failure of Quantifier Elimination on `Multiplicative ℤ`**: equipped with
`TauCeti.Group.structureOfGroup`, `Multiplicative ℤ` does not admit quantifier elimination in
`FirstOrder.Language.group` (witnessed by the doubling group embedding $z \mapsto 2z$, which
preserves quantifier-free formulas but does not reflect squares). -/
theorem group.not_hasQuantifierElimination_multiplicative_int :
    ¬ Structure.HasQuantifierElimination Language.group (Multiplicative ℤ) := by
  intro hQE
  let S : Set (Fin 1 → Multiplicative ℤ) := {v | v 0 ∈ multiplicativeIntSquares}
  have hQFDef : (∅ : Set (Multiplicative ℤ)).IsQFDefinable Language.group S :=
    (Set.empty_definable_iff_isQFDefinable hQE).mp definable_multiplicativeIntSquares
  let emb : Multiplicative ℤ ↪[(Language.group)[[(∅ : Set (Multiplicative ℤ))]]]
      (Multiplicative ℤ) :=
    { toFun := fun x ↦ x * x
      inj' := fun x y hxy ↦ by
        have h := congrArg Multiplicative.toAdd hxy
        change Multiplicative.toAdd x + Multiplicative.toAdd x =
          Multiplicative.toAdd y + Multiplicative.toAdd y at h
        exact Multiplicative.toAdd.injective (by omega)
      map_fun' := fun {k} f xs ↦ by
        rcases f with f | c
        · rw [Language.withConstants_funMap_sumInl, Language.withConstants_funMap_sumInl]
          cases f
          · simp
          · simp
          · simp only [TauCeti.Group.funMap_mul, Function.comp_apply]; ac_rfl
        · cases k <;> exact isEmptyElim c
      map_rel' := fun {_} r _ ↦ by
        rcases r with r | r
        · exact nomatch r
        · exact isEmptyElim r }
  let v₁ : Fin 1 → Multiplicative ℤ := fun _ ↦ Multiplicative.ofAdd 1
  have hv_emb : (emb ∘ v₁) ∈ S := ⟨Multiplicative.ofAdd 1, rfl⟩
  have hv₁_not : v₁ ∉ S := fun ⟨y, hy⟩ ↦ by
    have h := congrArg Multiplicative.toAdd hy
    change Multiplicative.toAdd y + Multiplicative.toAdd y = 1 at h; omega
  exact hv₁_not ((hQFDef.mem_comp_embedding_iff emb v₁).mp hv_emb)
end MultiplicativeIntWitnesses
end StrongMinimalityAndIntFailure
end FirstOrder.Language
