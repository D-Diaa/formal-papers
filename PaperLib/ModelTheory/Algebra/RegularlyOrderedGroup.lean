module

public import PaperLib.ModelTheory.Decidability.EffectiveProof
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.Quotient
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.ModelTheory.Order
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.ModelTheory.Algebra.Group.Basic

import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Regularly Ordered Abelian Groups: Axiomatization and Congruence Lifting

Foundation of the Robinson--Zakon (1960) theory of regularly ordered abelian groups in
`FirstOrder.Language.orderedGroupLanguage := Language.group.sum Language.order` under standard
Lean axioms (with the saturation-based elementary equivalence theorem and rational-subgroup
witnesses established in `PaperLib.ModelTheory.Algebra.RegularlyOrderedEquivalence`):

- **Language and terms**: `orderedGroupLanguage`, `orderedGroupStructure`, `orderedGroupTerm`,
  and `termCoeff`.
- **Index invariants and regularity**: `GpIndex`, `IsDiscretelyOrdered`, `IsRegularlyDiscrete`,
  `IsRegularlyDense`, and `IsRegularlyOrdered`.
- **Axiomatization and RE**: `orderedAbelianGroupTheory`, `robinsonZakonTheory`,
  `models_robinsonZakonTheory_iff`, and `isRE_robinsonZakonTheory`.
- **Prime-power and CRT lifting**: `exists_congruent_mod_N` for extending finite tuples with
  matching `n`-divisibility modulo any positive integer `N`.

## Main declarations

- `FirstOrder.Language.orderedGroupLanguage`, `FirstOrder.Language.orderedGroupStructure`,
  `FirstOrder.Language.GpIndex`, `FirstOrder.Language.IsDiscretelyOrdered`,
  `FirstOrder.Language.IsRegularlyDiscrete`, `FirstOrder.Language.IsRegularlyDense`,
  `FirstOrder.Language.IsRegularlyOrdered`, `FirstOrder.Language.robinsonZakonTheory`,
  `FirstOrder.Language.models_robinsonZakonTheory_iff`,
  `FirstOrder.Language.isRE_robinsonZakonTheory`,
  `FirstOrder.Language.exists_congruent_mod_N`

`\label{sec:mt-alg-regularly-ordered-group}`, `\label{def:mt-alg-reg-language}`,
`\label{def:mt-alg-reg-classes}`, `\label{thm:mt-alg-reg-arithmetic}`,
`\label{def:mt-alg-reg-theory}`, `\label{thm:mt-alg-reg-re}`, `\label{thm:mt-alg-reg-crt}`,
following Robinson--Zakon (1960), *Elementary properties of ordered abelian groups*,
Trans. Amer. Math. Soc. **96**, 222--236.
-/

@[expose] public section

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. Language, Canonical Structure, and Term Combinators -/

section LanguageAndTerms

/-- First-order language of ordered groups `(0, -, +, ≤)`. -/
def orderedGroupLanguage : Language.{0, 0} := Language.group.sum Language.order

/-- Definitional equation unfolding `orderedGroupLanguage`. -/
lemma orderedGroupLanguage_def : orderedGroupLanguage = Language.group.sum Language.order := rfl

/-- `orderedGroupLanguage` inherits the binary relation symbol `≤` from `Language.order`. -/
instance instIsOrderedOrderedGroup : orderedGroupLanguage.IsOrdered :=
  ⟨Sum.inr Language.IsOrdered.leSymb⟩

/-- `orderedGroupLanguage` is a computable first-order language. -/
instance instComputableLanguageOrderedGroup : ComputableLanguage orderedGroupLanguage :=
  instComputableLanguageSum Language.group Language.order

/-- Explicit equivalence between the symbols of `orderedGroupLanguage` and `Fin 4`. -/
def orderedGroupSymbolsEquiv : orderedGroupLanguage.Symbols ≃ Fin 4 where
  toFun
    | .inl ⟨0, .inl .one⟩ => 0 | .inl ⟨1, .inl .inv⟩ => 1
    | .inl ⟨2, .inl .mul⟩ => 2 | .inr ⟨2, .inr .le⟩ => 3
    | .inl ⟨_, .inr f⟩ => f.elim | .inr ⟨_, .inl r⟩ => r.elim
  invFun
    | 0 => .inl ⟨0, .inl TauCeti.groupFunc.one⟩ | 1 => .inl ⟨1, .inl TauCeti.groupFunc.inv⟩
    | 2 => .inl ⟨2, .inl TauCeti.groupFunc.mul⟩ | 3 => .inr ⟨2, .inr orderRel.le⟩
  left_inv
    | .inl ⟨0, .inl .one⟩ | .inl ⟨1, .inl .inv⟩ | .inl ⟨2, .inl .mul⟩
    | .inr ⟨2, .inr .le⟩ => rfl
    | .inl ⟨_, .inr f⟩ => f.elim | .inr ⟨_, .inl r⟩ => r.elim
  right_inv | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

/-- Finite enumeration of `orderedGroupLanguage.Symbols`. -/
instance instFintypeOrderedGroupSymbols : Fintype orderedGroupLanguage.Symbols :=
  Fintype.ofEquiv (Fin 4) orderedGroupSymbolsEquiv.symm

/-- `orderedGroupLanguage` has 4 symbols. -/
@[simp, grind =] theorem fintypeCard_orderedGroup_symbols :
    Fintype.card orderedGroupLanguage.Symbols = 4 := by
  rw [Fintype.card_congr orderedGroupSymbolsEquiv, Fintype.card_fin]

/-- The cardinality of `orderedGroupLanguage` is `4`. -/
@[simp, grind =] theorem card_orderedGroup : orderedGroupLanguage.card = 4 := by
  simp [Language.card]

/-- Canonical additive-order `orderedGroupLanguage.Structure` on `[Zero G] [Neg G] [Add G] [LE G]`.
-/
@[instance_reducible]
def orderedGroupStructure (G : Type*) [Zero G] [Neg G] [Add G] [LE G] :
    orderedGroupLanguage.Structure G where
  funMap {_}
    | .inl .one => fun _ ↦ 0 | .inl .inv => fun x ↦ -x 0
    | .inl .mul => fun x ↦ x 0 + x 1 | .inr f => f.elim
  RelMap {_} | .inl r => r.elim | .inr .le => fun x ↦ x 0 ≤ x 1

/-- `orderedGroupStructure G` is an `OrderedStructure`. -/
theorem orderedStructure_orderedGroupStructure (G : Type*) [Zero G] [Neg G] [Add G] [LE G] :
    @OrderedStructure orderedGroupLanguage G _ _ (orderedGroupStructure G) :=
  @OrderedStructure.mk orderedGroupLanguage G _ _ (orderedGroupStructure G) fun _ ↦ Iff.rfl

section StructureSimp
variable {G : Type*} [Zero G] [Neg G] [Add G] [LE G]
attribute [local instance] orderedGroupStructure

/-- Evaluation of `0` in `orderedGroupStructure G`. -/
@[simp] theorem funMap_orderedGroup_zero (xs : Fin 0 → G) :
    Structure.funMap (L := orderedGroupLanguage) (Sum.inl TauCeti.Group.oneFunc) xs = 0 := rfl

/-- Evaluation of `-` in `orderedGroupStructure G`. -/
@[simp] theorem funMap_orderedGroup_neg (xs : Fin 1 → G) :
    Structure.funMap (L := orderedGroupLanguage) (Sum.inl TauCeti.Group.invFunc) xs = -xs 0 := rfl

/-- Evaluation of `+` in `orderedGroupStructure G`. -/
@[simp] theorem funMap_orderedGroup_add (xs : Fin 2 → G) :
    Structure.funMap (L := orderedGroupLanguage) (Sum.inl TauCeti.Group.mulFunc) xs =
      xs 0 + xs 1 := rfl

/-- Evaluation of `≤` in `orderedGroupStructure G`. -/
@[simp] theorem relMap_orderedGroup_le (xs : Fin 2 → G) :
    Structure.RelMap (L := orderedGroupLanguage) leSymb xs ↔ xs 0 ≤ xs 1 := Iff.rfl
end StructureSimp

namespace orderedGroupTerm
variable {α : Type*}

/-- Zero constant term in `orderedGroupLanguage`. -/
def zero : orderedGroupLanguage.Term α := Constants.term (Sum.inl TauCeti.Group.oneFunc)

/-- Unary negation term in `orderedGroupLanguage`. -/
def neg (t : orderedGroupLanguage.Term α) : orderedGroupLanguage.Term α :=
  Functions.apply₁ (Sum.inl TauCeti.Group.invFunc : orderedGroupLanguage.Functions 1) t

/-- Binary addition term in `orderedGroupLanguage`. -/
def add (t₁ t₂ : orderedGroupLanguage.Term α) : orderedGroupLanguage.Term α :=
  Functions.apply₂ (Sum.inl TauCeti.Group.mulFunc : orderedGroupLanguage.Functions 2) t₁ t₂

/-- Subtraction term `t₁ - t₂` in `orderedGroupLanguage`. -/
def sub (t₁ t₂ : orderedGroupLanguage.Term α) : orderedGroupLanguage.Term α := add t₁ (neg t₂)

/-- Natural scalar multiplication term `n • t` in `orderedGroupLanguage`. -/
def nsmul : ℕ → orderedGroupLanguage.Term α → orderedGroupLanguage.Term α
  | 0, _ => zero | n + 1, t => add (nsmul n t) t

/-- Integer scalar multiplication term `z • t` in `orderedGroupLanguage`. -/
def zsmul : ℤ → orderedGroupLanguage.Term α → orderedGroupLanguage.Term α
  | Int.ofNat n, t => nsmul n t | Int.negSucc n, t => neg (nsmul (n + 1) t)

/-- Finite sum of `Fin k`-indexed terms in `orderedGroupLanguage`. -/
def sumFin : ∀ {k : ℕ}, (Fin k → orderedGroupLanguage.Term α) → orderedGroupLanguage.Term α
  | 0, _ => zero | _ + 1, ts => add (ts 0) (sumFin (Fin.tail ts))

/-- Formal `ℤ`-linear combination term `∑ i, c i • ts i` in `orderedGroupLanguage`. -/
def linComb {k : ℕ} (c : Fin k → ℤ) (ts : Fin k → orderedGroupLanguage.Term α) :
    orderedGroupLanguage.Term α := sumFin fun i ↦ zsmul (c i) (ts i)

/-- Definitional equation for `orderedGroupTerm.zero`. -/
lemma zero_def : (zero : orderedGroupLanguage.Term α) =
    Constants.term (Sum.inl TauCeti.Group.oneFunc) := rfl

/-- Definitional equation for `orderedGroupTerm.neg`. -/
lemma neg_def (t : orderedGroupLanguage.Term α) :
    neg t = Functions.apply₁ (Sum.inl TauCeti.Group.invFunc) t := rfl

/-- Definitional equation for `orderedGroupTerm.add`. -/
lemma add_def (t₁ t₂ : orderedGroupLanguage.Term α) :
    add t₁ t₂ = Functions.apply₂ (Sum.inl TauCeti.Group.mulFunc) t₁ t₂ := rfl

/-- Definitional equation for `orderedGroupTerm.sub`. -/
lemma sub_def (t₁ t₂ : orderedGroupLanguage.Term α) : sub t₁ t₂ = add t₁ (neg t₂) := rfl

/-- Definitional equation for `orderedGroupTerm.linComb`. -/
lemma linComb_def {k : ℕ} (c : Fin k → ℤ) (ts : Fin k → orderedGroupLanguage.Term α) :
    linComb c ts = sumFin (fun i ↦ zsmul (c i) (ts i)) := rfl

section Realize
variable {G : Type*}
attribute [local instance] orderedGroupStructure

/-- Realization of `orderedGroupTerm.zero` is `0`. -/
@[simp] theorem realize_zero [Zero G] [Neg G] [Add G] [LE G] (v : α → G) :
    Term.realize v (zero : orderedGroupLanguage.Term α) = 0 := rfl

/-- Realization of `orderedGroupTerm.neg` is negation. -/
@[simp] theorem realize_neg [Zero G] [Neg G] [Add G] [LE G] (v : α → G)
    (t : orderedGroupLanguage.Term α) : Term.realize v (neg t) = -Term.realize v t := rfl

/-- Realization of `orderedGroupTerm.add` is addition. -/
@[simp] theorem realize_add [Zero G] [Neg G] [Add G] [LE G] (v : α → G)
    (t₁ t₂ : orderedGroupLanguage.Term α) :
    Term.realize v (add t₁ t₂) = Term.realize v t₁ + Term.realize v t₂ := rfl

/-- Realization of `orderedGroupTerm.sub` is subtraction. -/
@[simp] theorem realize_sub [AddGroup G] [LE G] (v : α → G) (t₁ t₂ : orderedGroupLanguage.Term α) :
    Term.realize v (sub t₁ t₂) = Term.realize v t₁ - Term.realize v t₂ := by
  simp [sub, sub_eq_add_neg]

/-- Realization of `orderedGroupTerm.nsmul` is `n • ·`. -/
@[simp] theorem realize_nsmul [AddMonoid G] [Neg G] [LE G] (v : α → G) (n : ℕ)
    (t : orderedGroupLanguage.Term α) : Term.realize v (nsmul n t) = n • Term.realize v t := by
  induction n with | zero => simp [nsmul] | succ n ih => simp [nsmul, ih, succ_nsmul]

/-- Realization of `orderedGroupTerm.zsmul` is `z • ·`. -/
@[simp] theorem realize_zsmul [AddGroup G] [LE G] (v : α → G) (z : ℤ)
    (t : orderedGroupLanguage.Term α) : Term.realize v (zsmul z t) = z • Term.realize v t := by
  cases z with | ofNat n => simp [zsmul] | negSucc n => simp [zsmul, negSucc_zsmul]

/-- Realization of `orderedGroupTerm.sumFin` is `∑ i, Term.realize v (ts i)`. -/
@[simp] theorem realize_sumFin [AddCommMonoid G] [Neg G] [LE G] (v : α → G) :
    ∀ {k : ℕ} (ts : Fin k → orderedGroupLanguage.Term α),
      Term.realize v (sumFin ts) = ∑ i : Fin k, Term.realize v (ts i)
  | 0, _ => by simp [sumFin]
  | _ + 1, ts => by simp only [sumFin, realize_add, realize_sumFin, Fin.sum_univ_succ]; rfl

/-- Realization of `orderedGroupTerm.linComb` is `∑ i, c i • Term.realize v (ts i)`. -/
@[simp] theorem realize_linComb [AddCommGroup G] [LE G] (v : α → G) {k : ℕ} (c : Fin k → ℤ)
    (ts : Fin k → orderedGroupLanguage.Term α) :
    Term.realize v (linComb c ts) = ∑ i : Fin k, c i • Term.realize v (ts i) := by simp [linComb]
end Realize
end orderedGroupTerm

/-- Compile a term over `Empty ⊕ Fin k` in `orderedGroupLanguage` to its `ℤ`-coefficient vector. -/
def termCoeff {k : ℕ} : orderedGroupLanguage.Term (Empty ⊕ Fin k) → (Fin k → ℤ)
  | .var (.inl e) => e.elim | .var (.inr i) => Pi.single i 1
  | .func (.inl .one) _ => 0 | .func (.inl .inv) ts => -termCoeff (ts 0)
  | .func (.inl .mul) ts => termCoeff (ts 0) + termCoeff (ts 1) | .func (.inr f) _ => f.elim

section TermCoeff
attribute [local instance] orderedGroupStructure

/-- Every `orderedGroupLanguage`-term in `Fin k` variables realizes as its `termCoeff` sum. -/
theorem realize_eq_sum_termCoeff {G : Type*} [AddCommGroup G] [LE G] {k : ℕ}
    (t : orderedGroupLanguage.Term (Empty ⊕ Fin k)) (a : Fin k → G) :
    t.realize (Sum.elim Empty.elim a) = ∑ i : Fin k, termCoeff t i • a i := by
  induction t with
  | var x => cases x with | inl e => exact e.elim | inr i => simp [termCoeff, Pi.single_apply]
  | func f ts ih =>
    rcases f with f | f
    · cases f with
      | one => change (0 : G) = ∑ i, (0 : ℤ) • a i; simp
      | inv => change -(ts 0).realize _ = ∑ i, (-termCoeff (ts 0) i) • a i
               rw [ih 0]; simp [Finset.sum_neg_distrib]
      | mul => change (ts 0).realize _ + (ts 1).realize _ =
                 ∑ i, (termCoeff (ts 0) i + termCoeff (ts 1) i) • a i
               rw [ih 0, ih 1]; simp [add_zsmul, Finset.sum_add_distrib]
    · exact f.elim
end TermCoeff

end LanguageAndTerms

/-! ### 2. Index Invariants and Regularity Classes -/

section InvariantsAndRegularity

/-- The index `[G : pG]` in `ℕ∞` for an additive commutative group `G` and `p : ℕ`. -/
noncomputable def GpIndex (G : Type*) [AddCommGroup G] (p : ℕ) : ℕ∞ :=
  ENat.card (G ⧸ (nsmulAddMonoidHom (α := G) p).range)

/-- Definitional equation unfolding `GpIndex`. -/
lemma gpIndex_def (G : Type*) [AddCommGroup G] (p : ℕ) :
    GpIndex G p = ENat.card (G ⧸ (nsmulAddMonoidHom (α := G) p).range) := rfl

/-- `GpIndex G p` is always positive. -/
theorem gpIndex_pos (G : Type*) [AddCommGroup G] (p : ℕ) : 0 < GpIndex G p := ENat.card_pos

/-- `GpIndex G p = 1` iff `G` is `p`-divisible. -/
theorem gpIndex_eq_one_iff_divisible (G : Type*) [AddCommGroup G] (p : ℕ) :
    GpIndex G p = 1 ↔ ∀ x : G, ∃ y : G, p • y = x := by
  rw [gpIndex_def, le_antisymm_iff, ENat.card_le_one_iff_subsingleton,
    ENat.one_le_card_iff_nonempty]
  refine ⟨fun ⟨hs, _⟩ x ↦ AddMonoidHom.mem_range.1 ((QuotientAddGroup.eq_zero_iff x).1
      (@Subsingleton.elim _ hs _ 0)), fun hdiv ↦ ⟨⟨fun a b ↦ ?_⟩, inferInstance⟩⟩
  induction a using QuotientAddGroup.induction_on with | H a =>
  induction b using QuotientAddGroup.induction_on with | H b =>
  rw [QuotientAddGroup.eq, AddMonoidHom.mem_range]; exact hdiv (-a + b)

/-- `GpIndex G p ≤ k` iff among any `k + 1` elements of `G`, two differ by a `p`-multiple. -/
theorem gpIndex_le_iff_forall_exists_congr (G : Type*) [AddCommGroup G] (p k : ℕ) :
    GpIndex G p ≤ k ↔
      ∀ f : Fin (k + 1) → G, ∃ i j : Fin (k + 1), i ≠ j ∧ ∃ z : G, f i - f j = p • z := by
  let Q := G ⧸ (nsmulAddMonoidHom (α := G) p).range
  have hQ : ENat.card Q ≤ k ↔ ∀ g : Fin (k + 1) → Q, ¬ Function.Injective g := by
    refine ⟨fun hle g hg ↦ absurd ((by simpa using ENat.card_le_card_of_injective hg :
        (k + 1 : ℕ∞) ≤ ENat.card Q).trans hle) (by norm_cast; omega), fun hnot ↦ ?_⟩
    by_contra! hgt
    rcases finite_or_infinite Q with _ | _
    · have := Fintype.ofFinite Q
      have hk : k + 1 ≤ Fintype.card Q :=
        Nat.succ_le_of_lt (Nat.cast_lt.mp (by simpa using hgt : (k : ℕ∞) < Fintype.card Q))
      exact hnot (fun i ↦ (Fintype.equivFin Q).symm ⟨i.1, i.2.trans_le hk⟩) fun _ _ h ↦
        Fin.ext (Fin.mk.inj ((Fintype.equivFin Q).symm.injective h))
    · exact hnot (fun i ↦ Infinite.natEmbedding Q i.1) fun _ _ h ↦
        Fin.ext ((Infinite.natEmbedding Q).injective h)
  rw [gpIndex_def, hQ]
  refine ⟨fun hnot f ↦ ?_, fun hforall g hg ↦ ?_⟩
  · have hni := hnot fun i ↦ QuotientAddGroup.mk (f i)
    simp only [Function.Injective, not_forall] at hni; obtain ⟨i, j, hij, hne⟩ := hni
    obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.1 ((QuotientAddGroup.eq).1 hij.symm)
    exact ⟨i, j, hne, z, by rw [sub_eq_add_neg, add_comm]; exact hz.symm⟩
  · obtain ⟨i, j, hne, z, hz⟩ := hforall fun i ↦ Quotient.out (g i)
    apply hne (hg ?_)
    rw [← QuotientAddGroup.out_eq' (g i), ← QuotientAddGroup.out_eq' (g j), eq_comm]
    change (QuotientAddGroup.mk (Quotient.out (g j)) : Q) = QuotientAddGroup.mk _
    rw [QuotientAddGroup.eq, AddMonoidHom.mem_range]
    exact ⟨z, by rw [add_comm, ← sub_eq_add_neg]; exact hz.symm⟩

/-- Isomorphic additive commutative groups have identical `GpIndex p`. -/
theorem gpIndex_congr {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (p : ℕ) :
    GpIndex G p = GpIndex H p := by
  have hmap : (nsmulAddMonoidHom (α := G) p).range.map e.toAddMonoidHom =
      (nsmulAddMonoidHom (α := H) p).range := by
    ext y; simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, AddEquiv.coe_toAddMonoidHom]
    exact ⟨fun ⟨_, ⟨z, hz⟩, hy⟩ ↦ ⟨e z, by rw [← hy, ← hz]; exact (map_nsmul e p z).symm⟩,
      fun ⟨w, hw⟩ ↦ ⟨p • e.symm w, ⟨e.symm w, rfl⟩,
        by rw [← hw, map_nsmul, e.apply_symm_apply]; rfl⟩⟩
  exact ENat.card_congr (((QuotientAddGroup.congr _ _ e rfl).trans
    (QuotientAddGroup.quotientAddEquivOfEq hmap)).toEquiv)

/-- An ordered abelian group is *discretely ordered* if it has a least positive element. -/
def IsDiscretelyOrdered (G : Type*) [AddCommGroup G] [LinearOrder G] : Prop :=
  ∃ e : G, 0 < e ∧ ∀ x : G, 0 < x → e ≤ x

/-- Definitional equation unfolding `IsDiscretelyOrdered`. -/
lemma isDiscretelyOrdered_def (G : Type*) [AddCommGroup G] [LinearOrder G] :
    IsDiscretelyOrdered G = (∃ e : G, 0 < e ∧ ∀ x : G, 0 < x → e ≤ x) := rfl

/-- Characterization of `IsDiscretelyOrdered`. -/
@[simp, grind =] theorem isDiscretelyOrdered_iff (G : Type*) [AddCommGroup G] [LinearOrder G] :
    IsDiscretelyOrdered G ↔ ∃ e : G, 0 < e ∧ ∀ x : G, 0 < x → e ≤ x := Iff.rfl

/-- An ordered abelian group is *regularly discrete* if discretely ordered and `GpIndex G p = p`
for every prime `p`. -/
def IsRegularlyDiscrete (G : Type*) [AddCommGroup G] [LinearOrder G] : Prop :=
  IsDiscretelyOrdered G ∧ ∀ p : ℕ, p.Prime → GpIndex G p = p

/-- Definitional equation unfolding `IsRegularlyDiscrete`. -/
lemma isRegularlyDiscrete_def (G : Type*) [AddCommGroup G] [LinearOrder G] :
    IsRegularlyDiscrete G = (IsDiscretelyOrdered G ∧ ∀ p : ℕ, p.Prime → GpIndex G p = p) := rfl

/-- Characterization of `IsRegularlyDiscrete`. -/
@[simp, grind =] theorem isRegularlyDiscrete_iff (G : Type*) [AddCommGroup G] [LinearOrder G] :
    IsRegularlyDiscrete G ↔ IsDiscretelyOrdered G ∧ ∀ p : ℕ, p.Prime → GpIndex G p = p := Iff.rfl

/-- An ordered abelian group is *regularly dense* if every nonempty open interval contains an
`n`-multiple for every `n > 0`. -/
def IsRegularlyDense (G : Type*) [AddCommGroup G] [LinearOrder G] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ a b : G, a < b → ∃ x : G, a < x ∧ x < b ∧ ∃ y : G, n • y = x

/-- Definitional equation unfolding `IsRegularlyDense`. -/
lemma isRegularlyDense_def (G : Type*) [AddCommGroup G] [LinearOrder G] :
    IsRegularlyDense G =
      (∀ n : ℕ, 0 < n → ∀ a b : G, a < b → ∃ x : G, a < x ∧ x < b ∧ ∃ y : G, n • y = x) := rfl

/-- Characterization of `IsRegularlyDense`. -/
@[simp, grind =] theorem isRegularlyDense_iff (G : Type*) [AddCommGroup G] [LinearOrder G] :
    IsRegularlyDense G ↔
      ∀ n : ℕ, 0 < n → ∀ a b : G, a < b → ∃ x : G, a < x ∧ x < b ∧ ∃ y : G, n • y = x := Iff.rfl

/-- An ordered abelian group is *regularly ordered* if regularly discrete or regularly dense. -/
def IsRegularlyOrdered (G : Type*) [AddCommGroup G] [LinearOrder G] : Prop :=
  IsRegularlyDiscrete G ∨ IsRegularlyDense G

/-- Definitional equation unfolding `IsRegularlyOrdered`. -/
lemma isRegularlyOrdered_def (G : Type*) [AddCommGroup G] [LinearOrder G] :
    IsRegularlyOrdered G = (IsRegularlyDiscrete G ∨ IsRegularlyDense G) := rfl

/-- Characterization of `IsRegularlyOrdered`. -/
@[simp, grind =] theorem isRegularlyOrdered_iff (G : Type*) [AddCommGroup G] [LinearOrder G] :
    IsRegularlyOrdered G ↔ IsRegularlyDiscrete G ∨ IsRegularlyDense G := Iff.rfl

/-- Uniqueness of the least positive element in a discretely ordered abelian group. -/
theorem IsDiscretelyOrdered.unique_least_pos {G : Type*} [AddCommGroup G] [LinearOrder G]
    {e₁ e₂ : G} (he₁ : 0 < e₁ ∧ ∀ x : G, 0 < x → e₁ ≤ x)
    (he₂ : 0 < e₂ ∧ ∀ x : G, 0 < x → e₂ ≤ x) : e₁ = e₂ :=
  le_antisymm (he₁.2 e₂ he₂.1) (he₂.2 e₁ he₁.1)

/-- Every discretely ordered abelian group is nontrivial. -/
theorem IsDiscretelyOrdered.nontrivial {G : Type*} [AddCommGroup G] [LinearOrder G]
    (h : IsDiscretelyOrdered G) : Nontrivial G := let ⟨e, he, _⟩ := h; ⟨⟨e, 0, he.ne'⟩⟩

/-- No discretely ordered abelian group is regularly dense. -/
theorem IsDiscretelyOrdered.not_isRegularlyDense {G : Type*} [AddCommGroup G] [LinearOrder G]
    (h : IsDiscretelyOrdered G) : ¬ IsRegularlyDense G := fun hd ↦ by
  obtain ⟨e, he0, hemin⟩ := h; obtain ⟨x, hx0, hxe, _⟩ := hd 1 Nat.one_pos 0 e he0
  exact not_lt_of_ge (hemin x hx0) hxe

/-- In a `Subsingleton` ordered abelian group, `IsRegularlyDense` holds vacuously. -/
theorem isRegularlyDense_of_subsingleton (G : Type*) [AddCommGroup G] [LinearOrder G]
    [Subsingleton G] : IsRegularlyDense G :=
  fun _ _ a b hab ↦ False.elim (hab.ne (Subsingleton.elim a b))

/-- Every `Subsingleton` ordered abelian group is regularly ordered. -/
theorem isRegularlyOrdered_of_subsingleton (G : Type*) [AddCommGroup G] [LinearOrder G]
    [Subsingleton G] : IsRegularlyOrdered G := Or.inr (isRegularlyDense_of_subsingleton G)

/-- Ordered abelian groups are torsion-free over `ℤ`. -/
theorem isTorsionFree_of_isOrderedAddMonoid (G : Type*)
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] : Module.IsTorsionFree ℤ G :=
  Module.IsTorsionFree.of_smul_eq_zero fun n x hnx ↦ by
    by_cases hn0 : n = 0; · exact Or.inl hn0
    refine Or.inr ?_
    have hnat : n.natAbs • x = 0 := by
      rcases Int.natAbs_eq n with h1 | h1
      · rwa [← natCast_zsmul, ← h1]
      · have h2 := congrArg Neg.neg hnx; rw [neg_zero, ← neg_zsmul] at h2
        rwa [← natCast_zsmul, (by omega : (n.natAbs : ℤ) = -n)]
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact absurd hnat (nsmul_neg hlt (Int.natAbs_pos.mpr hn0).ne').ne
    · rfl
    · exact absurd hnat (nsmul_pos hgt (Int.natAbs_pos.mpr hn0).ne').ne'

section OrderedGroupArithmetic
variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

private lemma nsmul_pos_iff {n : ℕ} (hn : 0 < n) {x : G} : 0 < n • x ↔ 0 < x :=
  ⟨fun h ↦ lt_of_not_ge fun hx ↦ not_lt_of_ge (nsmul_nonpos hx n) h, fun h ↦ nsmul_pos h hn.ne'⟩

/-- In a discretely ordered abelian group with least positive element `e`, `0, e, ..., (n-1) • e`
lie in pairwise distinct cosets of `nG`. -/
theorem IsDiscretelyOrdered.nsmul_leastPos_incongr {e : G}
    (he : 0 < e ∧ ∀ x : G, 0 < x → e ≤ x) {n r₁ r₂ : ℕ}
    (hr₁ : r₁ < n) (hr₂ : r₂ < n) (hcongr : ∃ z : G, (r₁ : ℤ) • e - (r₂ : ℤ) • e = n • z) :
    r₁ = r₂ := by
  wlog hle : r₂ ≤ r₁ generalizing r₁ r₂
  · obtain ⟨z, hz⟩ := hcongr
    exact (this hr₂ hr₁ ⟨-z, by rw [smul_neg, ← hz, neg_sub]⟩ (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt; · rfl
  exfalso; obtain ⟨z, hz⟩ := hcongr
  have hz_eq : (r₁ - r₂ : ℕ) • e = n • z :=
    (eq_sub_of_add_eq (by rw [← add_nsmul, Nat.sub_add_cancel hle])).trans
      (by simpa only [natCast_zsmul] using hz)
  have hpos_z : 0 < z := by
    rw [← nsmul_pos_iff (G := G) (lt_of_le_of_lt (Nat.zero_le r₁) hr₁), ← hz_eq]
    exact nsmul_pos he.1 (Nat.sub_pos_of_lt hlt).ne'
  have hle_n : n • e ≤ (r₁ - r₂) • e := hz_eq ▸ nsmul_le_nsmul_right (he.2 z hpos_z) n
  have hsub : (n - (r₁ - r₂)) • e + (r₁ - r₂) • e = n • e := by
    rw [← add_nsmul, Nat.sub_add_cancel (by omega)]
  exact not_lt_of_ge hle_n
    (by rw [← sub_pos, ← eq_sub_of_add_eq hsub]; exact nsmul_pos he.1 (by omega))

/-- In any discretely ordered abelian group, `n ≤ GpIndex G n` for every positive `n`. -/
theorem IsDiscretelyOrdered.le_gpIndex (h : IsDiscretelyOrdered G) {n : ℕ} (_hn : 0 < n) :
    (n : ℕ∞) ≤ GpIndex G n := by
  obtain ⟨e, he0, hemin⟩ := h
  have hinj : Function.Injective (fun i : Fin n ↦
      (QuotientAddGroup.mk (i.val • e) : G ⧸ (nsmulAddMonoidHom (α := G) n).range)) :=
    fun i j hij ↦ by
      obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.1 ((QuotientAddGroup.eq).1 hij)
      refine Fin.ext (IsDiscretelyOrdered.nsmul_leastPos_incongr ⟨he0, hemin⟩ i.isLt j.isLt
        ⟨-z, ?_⟩)
      rw [smul_neg, show n • z = -(i.val • e) + j.val • e from hz, neg_add_rev, neg_neg,
        natCast_zsmul, natCast_zsmul, sub_eq_add_neg, add_comm]
  simpa [GpIndex] using ENat.card_le_card_of_injective hinj

/-- In a discretely ordered abelian group, `GpIndex G n ≤ n` forces `GpIndex G n = n`. -/
theorem IsDiscretelyOrdered.gpIndex_eq_of_le (h : IsDiscretelyOrdered G) {n : ℕ} (hn : 0 < n)
    (hle : GpIndex G n ≤ n) : GpIndex G n = n := le_antisymm hle (h.le_gpIndex hn)

/-- Euclidean division by `n` in a discretely ordered abelian group with `GpIndex G n ≤ n`. -/
theorem IsDiscretelyOrdered.euclidean_div_of_le {e : G}
    (he : 0 < e ∧ ∀ x : G, 0 < x → e ≤ x) {n : ℕ} (_hn : 0 < n) (hle : GpIndex G n ≤ n)
    (x : G) : ∃ (q : G) (r : ℕ), r < n ∧ x = n • q + r • e := by
  obtain ⟨i, j, hij, z, hz⟩ := (gpIndex_le_iff_forall_exists_congr G n n).1 hle
    (Fin.snoc (fun i : Fin n ↦ i.val • e) x)
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · exact absurd rfl hij
  · next j' => simp only [Fin.snoc_last, Fin.snoc_castSucc] at hz
               exact ⟨z, j'.val, j'.isLt, by rw [← hz, sub_add_cancel]⟩
  · next i' => simp only [Fin.snoc_last, Fin.snoc_castSucc] at hz
               exact ⟨-z, i'.val, i'.isLt,
                 by rw [show x = i'.val • e - n • z by rw [← hz]; abel, smul_neg]; abel⟩
  · next i' j' =>
      exfalso; apply hij; simp only [Fin.snoc_castSucc] at hz
      exact congrArg Fin.castSucc (Fin.ext (IsDiscretelyOrdered.nsmul_leastPos_incongr he
        i'.isLt j'.isLt ⟨z, by simpa only [natCast_zsmul] using hz⟩))

/-- Euclidean division by any `n > 0` in a regularly discrete ordered abelian group. -/
theorem IsRegularlyDiscrete.euclidean_div (h : IsRegularlyDiscrete G) {e : G}
    (he : 0 < e ∧ ∀ x : G, 0 < x → e ≤ x) :
    ∀ {n : ℕ}, 0 < n → ∀ x : G, ∃ (q : G) (r : ℕ), r < n ∧ x = n • q + r • e := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro hn x; rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hgt
  · exact ⟨x, 0, Nat.one_pos, by simp⟩
  · have hp : n.minFac.Prime := Nat.minFac_prime hgt.ne'
    let p := n.minFac; let m := n / p
    have hm_pos : 0 < m := Nat.div_pos (Nat.minFac_le hn) hp.pos
    have hpm : p * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    obtain ⟨q₁, r₁, hr₁, hx₁⟩ :=
      IsDiscretelyOrdered.euclidean_div_of_le he hp.pos (le_of_eq (h.2 p hp)) x
    obtain ⟨q₂, r₂, hr₂, hq₁⟩ := ih m (Nat.div_lt_self hn hp.one_lt) hm_pos q₁
    refine ⟨q₂, p * r₂ + r₁, by nlinarith, ?_⟩
    rw [hx₁, hq₁, smul_add, add_assoc]; dsimp only [p]
    rw [← mul_nsmul', hpm, add_nsmul, mul_nsmul']

/-- In a regularly discrete ordered abelian group, `GpIndex G n = n` for all positive `n`. -/
theorem IsRegularlyDiscrete.gpIndex_eq_of_pos (h : IsRegularlyDiscrete G) {n : ℕ} (hn : 0 < n) :
    GpIndex G n = n := by
  obtain ⟨e, he⟩ := h.1; refine le_antisymm ?_ (h.1.le_gpIndex hn)
  rw [gpIndex_le_iff_forall_exists_congr]; intro f
  choose q r hr_lt hfq using fun i ↦ h.euclidean_div he hn (f i)
  have hnot : ¬ Function.Injective (fun i : Fin (n + 1) ↦ (⟨r i, hr_lt i⟩ : Fin n)) := fun h ↦ by
    have := Fintype.card_le_of_injective _ h; simp at this
  simp only [Function.Injective, not_forall] at hnot; obtain ⟨i, j, hij, hne⟩ := hnot
  exact ⟨i, j, hne, q i - q j,
    by rw [hfq i, hfq j, Fin.mk.inj hij, add_sub_add_right_eq_sub, ← nsmul_sub]⟩

end OrderedGroupArithmetic

end InvariantsAndRegularity

/-! ### 3. First-Order Axiomatization and Effective Enumerability -/

section Axiomatization

/-- Finite first-order theory of linearly ordered abelian groups in `orderedGroupLanguage`. -/
def orderedAbelianGroupTheory : orderedGroupLanguage.Theory :=
  { ∀' ∀' ∀' (orderedGroupTerm.add (orderedGroupTerm.add &0 &1) &2 ='
      orderedGroupTerm.add &0 (orderedGroupTerm.add &1 &2)),
    ∀' (orderedGroupTerm.add orderedGroupTerm.zero &0 =' &0),
    ∀' (orderedGroupTerm.add (orderedGroupTerm.neg &0) &0 =' orderedGroupTerm.zero),
    ∀' ∀' (orderedGroupTerm.add &0 &1 =' orderedGroupTerm.add &1 &0),
    ∀' ∀' ∀' ((&0 : orderedGroupLanguage.Term _).le &1 ⟹
      (orderedGroupTerm.add &2 &0).le (orderedGroupTerm.add &2 &1)) } ∪
  orderedGroupLanguage.linearOrderTheory

/-- `orderedAbelianGroupTheory` is a finite theory. -/
theorem finite_orderedAbelianGroupTheory : orderedAbelianGroupTheory.Finite :=
  Set.Finite.union ((((Set.finite_singleton _).insert _).insert _).insert _ |>.insert _)
    ((((Set.finite_singleton _).insert _).insert _).insert _)

section ModelsOrderedAbelianGroup
attribute [local instance] orderedGroupStructure

/-- Every linearly ordered abelian group with `orderedGroupStructure` models
`orderedAbelianGroupTheory`. -/
theorem model_orderedAbelianGroupTheory (G : Type*)
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] : G ⊨ orderedAbelianGroupTheory := by
  have : orderedGroupLanguage.OrderedStructure G := orderedStructure_orderedGroupStructure G
  rw [orderedAbelianGroupTheory, Theory.model_union_iff]
  refine ⟨?_, Language.model_linearOrder⟩
  simp only [Theory.model_insert_iff, Theory.model_singleton_iff, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
    Term.realize_le, orderedGroupTerm.realize_add, orderedGroupTerm.realize_zero,
    orderedGroupTerm.realize_neg]
  exact ⟨add_assoc, zero_add, neg_add_cancel, add_comm, fun _ _ _ h ↦ add_le_add_right h _⟩
end ModelsOrderedAbelianGroup

section Extractors
variable (M : Type*) [orderedGroupLanguage.Structure M]

/-- Extract `Zero M` from an abstract `orderedGroupLanguage.Structure M`. -/
@[instance_reducible] def zeroOfStructure : Zero M :=
  ⟨Structure.funMap (L := orderedGroupLanguage) (Sum.inl TauCeti.Group.oneFunc) ![]⟩

/-- Extract `Neg M` from an abstract `orderedGroupLanguage.Structure M`. -/
@[instance_reducible] def negOfStructure : Neg M :=
  ⟨fun x ↦ Structure.funMap (L := orderedGroupLanguage) (Sum.inl TauCeti.Group.invFunc) ![x]⟩

/-- Extract `Add M` from an abstract `orderedGroupLanguage.Structure M`. -/
@[instance_reducible] def addOfStructure : Add M :=
  ⟨fun x y ↦ Structure.funMap (L := orderedGroupLanguage) (Sum.inl TauCeti.Group.mulFunc) ![x, y]⟩

/-- Extract `LE M` from an abstract `orderedGroupLanguage.Structure M`. -/
@[instance_reducible] def orderedGroupLeOfStructure : LE M :=
  Language.leOfStructure orderedGroupLanguage M

attribute [local instance] zeroOfStructure negOfStructure addOfStructure orderedGroupLeOfStructure

/-- The canonical `orderedGroupStructure` from extracted operations equals the original structure.
-/
theorem orderedGroupStructure_ofStructure :
    orderedGroupStructure M = ‹orderedGroupLanguage.Structure M› := by
  apply Language.Structure.ext <;> funext n s xs
  · cases s with | inr f => exact f.elim | inl f => cases f with
      | one => exact congrArg (Structure.funMap (L := orderedGroupLanguage) (M := M)
          (Sum.inl TauCeti.groupFunc.one)) (Subsingleton.elim ![] xs)
      | inv => exact congrArg (Structure.funMap (L := orderedGroupLanguage) (M := M)
          (Sum.inl TauCeti.groupFunc.inv)) (funext fun i ↦ by fin_cases i; rfl)
      | mul => exact congrArg (Structure.funMap (L := orderedGroupLanguage) (M := M)
          (Sum.inl TauCeti.groupFunc.mul)) (funext fun i ↦ by fin_cases i <;> rfl)
  · cases s with
    | inl r => exact r.elim
    | inr r =>
      cases r
      exact congrArg (Structure.RelMap (L := orderedGroupLanguage) (M := M) leSymb)
        (funext fun i ↦ by fin_cases i <;> rfl)

/-- Extract an `AddCommGroup M` from any model of `orderedAbelianGroupTheory`. -/
@[instance_reducible]
def addCommGroupOfModel [hM : M ⊨ orderedAbelianGroupTheory] : AddCommGroup M := by
  simp only [orderedAbelianGroupTheory, Theory.model_union_iff, Theory.model_insert_iff,
    Theory.model_singleton_iff] at hM
  obtain ⟨⟨h1, h2, h3, h4, _⟩, _⟩ := hM
  rw [← orderedGroupStructure_ofStructure M] at h1 h2 h3 h4
  let : orderedGroupLanguage.Structure M := orderedGroupStructure M
  refine { AddGroup.ofLeftAxioms (fun a b c ↦ ?_) (fun a ↦ ?_) (fun a ↦ ?_) with
    add_comm := fun a b ↦ ?_ }
  · have h := h1 a b c
    simp only [BoundedFormula.realize_bdEqual, orderedGroupTerm.realize_add] at h; exact h
  · have h := h2 a; simp only [BoundedFormula.realize_bdEqual, orderedGroupTerm.realize_add,
      orderedGroupTerm.realize_zero] at h; exact h
  · have h := h3 a; simp only [BoundedFormula.realize_bdEqual, orderedGroupTerm.realize_add,
      orderedGroupTerm.realize_neg, orderedGroupTerm.realize_zero] at h; exact h
  · have h := h4 a b; simp only [BoundedFormula.realize_bdEqual, orderedGroupTerm.realize_add] at h
    exact h

/-- Extract a `LinearOrder M` from any model of `orderedAbelianGroupTheory`. -/
@[instance_reducible]
noncomputable def linearOrderOfModel [hM : M ⊨ orderedAbelianGroupTheory] : LinearOrder M := by
  have : M ⊨ orderedGroupLanguage.linearOrderTheory := hM.mono Set.subset_union_right
  let : DecidableRel (fun a b : M ↦
      Structure.RelMap (leSymb : orderedGroupLanguage.Relations 2) ![a, b]) :=
    Classical.decRel _
  exact orderedGroupLanguage.linearOrderOfModels M

/-- The `orderedGroupStructure` built from extracted model operations equals the original
structure. -/
theorem orderedGroupStructure_eq_ofModel [hM : M ⊨ orderedAbelianGroupTheory] :
    @orderedGroupStructure M (addCommGroupOfModel M).toZero (addCommGroupOfModel M).toNeg
      (addCommGroupOfModel M).toAdd (linearOrderOfModel M).toLE =
      ‹orderedGroupLanguage.Structure M› := by
  refine Eq.trans ?_ (orderedGroupStructure_ofStructure M)
  apply Language.Structure.ext <;> funext n s xs
  · cases s with | inl f => cases f <;> rfl | inr f => exact f.elim
  · cases s with | inl r => exact r.elim | inr r => cases r; rfl

/-- The extracted `AddCommGroup` and `LinearOrder` on a model form an `IsOrderedAddMonoid`. -/
theorem isOrderedAddMonoidOfModel [hM : M ⊨ orderedAbelianGroupTheory] :
    @IsOrderedAddMonoid M (addCommGroupOfModel M).toAddCommMonoid
      (linearOrderOfModel M).toPreorder := by
  let _ : AddCommGroup M := addCommGroupOfModel M; let _ : LinearOrder M := linearOrderOfModel M
  simp only [orderedAbelianGroupTheory, Theory.model_union_iff, Theory.model_insert_iff,
    Theory.model_singleton_iff] at hM
  obtain ⟨⟨_, _, _, _, hmono⟩, _⟩ := hM
  rw [← orderedGroupStructure_eq_ofModel M] at hmono
  let : orderedGroupLanguage.Structure M := orderedGroupStructure M
  have : orderedGroupLanguage.OrderedStructure M := orderedStructure_orderedGroupStructure M
  have hL : ∀ a b : M, a ≤ b → ∀ c : M, c + a ≤ c + b := fun a b hab c ↦ by
    have h := hmono a b c hab; simp only [Term.realize_le, orderedGroupTerm.realize_add] at h
    exact h
  exact IsOrderedAddMonoid.mk
    (fun a b hab c ↦ by rw [add_comm a c, add_comm b c]; exact hL a b hab c) hL
end Extractors

/-- Formula expressing that among `k + 1` elements, two differ by a `p`-multiple. -/
def gpIndexLeBody (p k : ℕ) : orderedGroupLanguage.BoundedFormula Empty (k + 1) :=
  ((List.finRange (k + 1)).flatMap fun i ↦ (List.finRange (k + 1)).filterMap fun j ↦
    if i.val < j.val then
      some (∃' (orderedGroupTerm.sub (&(i.castSucc)) (&(j.castSucc)) ='
        orderedGroupTerm.nsmul p (&(Fin.last (k + 1)))))
    else none).foldr (· ⊔ ·) ⊥

/-- First-order sentence expressing `GpIndex G p ≤ k`. -/
def gpIndexLeSentence (p k : ℕ) : orderedGroupLanguage.Sentence := (gpIndexLeBody p k).alls

/-- First-order sentence expressing `IsDiscretelyOrdered G`. -/
def discretelyOrderedSentence : orderedGroupLanguage.Sentence :=
  ∃' (orderedGroupTerm.zero.lt &0 ⊓ ∀' (orderedGroupTerm.zero.lt &1 ⟹ (&0).le &1))

/-- First-order sentence expressing density of `n`-multiples in nonempty open intervals. -/
def regularlyDenseSentence (n : ℕ) : orderedGroupLanguage.Sentence :=
  ∀' ∀' ((&0).lt &1 ⟹
    ∃' ((&0).lt &2 ⊓ (&2).lt &1 ⊓ ∃' (orderedGroupTerm.nsmul n &3 =' &2)))

/-- Robinson--Zakon axiom asserting discrete regularity at prime `p` or `(q + 1)`-density. -/
def regularlyOrderedAxiom (p q : ℕ) : orderedGroupLanguage.Sentence :=
  (if p.Prime then
    discretelyOrderedSentence ⊓ ∼(gpIndexLeSentence p (p - 1)) ⊓ gpIndexLeSentence p p
  else discretelyOrderedSentence) ⊔ regularlyDenseSentence (q + 1)

/-- The Robinson--Zakon recursively enumerable theory of regularly ordered abelian groups. -/
def robinsonZakonTheory : orderedGroupLanguage.Theory :=
  orderedAbelianGroupTheory ∪ { σ | ∃ p : ℕ, p.Prime ∧ σ = gpIndexLeSentence p p } ∪
    { σ | ∃ p q : ℕ, σ = regularlyOrderedAxiom p q }

section SentenceSemantics
attribute [local instance] orderedGroupStructure

/-- Realization of `gpIndexLeSentence p k` is equivalent to `GpIndex G p ≤ k`. -/
theorem realize_gpIndexLeSentence_iff (G : Type*) [AddCommGroup G] [LE G] (p k : ℕ) :
    G ⊨ gpIndexLeSentence p k ↔ GpIndex G p ≤ k := by
  rw [gpIndex_le_iff_forall_exists_congr, Sentence.Realize, gpIndexLeSentence,
    BoundedFormula.realize_alls]
  refine forall_congr' fun f ↦ ?_
  rw [gpIndexLeBody, BoundedFormula.realize_foldr_sup]
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq]
  refine ⟨fun ⟨_, ⟨i, j, hlt, rfl⟩, h⟩ ↦ ?_, fun ⟨i, j, hne, z, hz⟩ ↦ ?_⟩
  · obtain ⟨z, hz⟩ := BoundedFormula.realize_ex.1 h
    exact ⟨i, j, Fin.ne_of_val_ne hlt.ne, z, by simpa using hz⟩
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨_, ⟨i, j, hlt, rfl⟩, BoundedFormula.realize_ex.2 ⟨z, by simpa using hz⟩⟩
    · exact ⟨_, ⟨j, i, hgt, rfl⟩,
        BoundedFormula.realize_ex.2 ⟨-z, by simp [smul_neg, ← hz, neg_sub]⟩⟩

/-- Elementary equivalence preserves `GpIndex G p ≤ k` for every `k : ℕ`. -/
theorem gpIndex_le_of_elementarilyEquivalent {G H : Type*} [AddCommGroup G] [LE G]
    [AddCommGroup H] [LE H] (hGH : G ≅[orderedGroupLanguage] H) (p k : ℕ) :
    GpIndex G p ≤ k ↔ GpIndex H p ≤ k := by
  rw [← realize_gpIndexLeSentence_iff G p k, ← realize_gpIndexLeSentence_iff H p k]
  exact hGH.realize_sentence (gpIndexLeSentence p k)

private lemma gpIndex_le_of_elementarilyEquivalent_aux {A B : Type*} [AddCommGroup A] [LE A]
    [AddCommGroup B] [LE B] (hAB : A ≅[orderedGroupLanguage] B) (p : ℕ) :
    GpIndex A p ≤ GpIndex B p := by
  by_contra! hlt
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hlt.ne_top
  rw [← hk] at hlt
  exact not_lt_of_ge ((gpIndex_le_of_elementarilyEquivalent hAB p k).2 hk.symm.le) hlt

/-- Elementary equivalence preserves `GpIndex G p` identically (including `⊤`). -/
theorem gpIndex_eq_of_elementarilyEquivalent {G H : Type*} [AddCommGroup G] [LE G]
    [AddCommGroup H] [LE H] (hGH : G ≅[orderedGroupLanguage] H) (p : ℕ) :
    GpIndex G p = GpIndex H p :=
  le_antisymm (gpIndex_le_of_elementarilyEquivalent_aux hGH p)
    (gpIndex_le_of_elementarilyEquivalent_aux hGH.symm p)

/-- Realization of `discretelyOrderedSentence` is equivalent to `IsDiscretelyOrdered G`. -/
theorem realize_discretelyOrderedSentence_iff (G : Type*) [AddCommGroup G] [LinearOrder G] :
    G ⊨ discretelyOrderedSentence ↔ IsDiscretelyOrdered G := by
  have : orderedGroupLanguage.OrderedStructure G := orderedStructure_orderedGroupStructure G
  simp only [discretelyOrderedSentence, IsDiscretelyOrdered, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, Term.realize_lt, Term.realize_le, orderedGroupTerm.realize_zero]
  rfl

/-- Realization of `regularlyDenseSentence n` expresses density of `n`-multiples. -/
theorem realize_regularlyDenseSentence_iff (G : Type*) [AddCommGroup G] [LinearOrder G] (n : ℕ) :
    G ⊨ regularlyDenseSentence n ↔
      ∀ a b : G, a < b → ∃ x : G, a < x ∧ x < b ∧ ∃ y : G, n • y = x := by
  have : orderedGroupLanguage.OrderedStructure G := orderedStructure_orderedGroupStructure G
  simp only [regularlyDenseSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, Term.realize_lt, orderedGroupTerm.realize_nsmul]
  exact forall₃_congr fun _ _ _ ↦ ⟨fun ⟨x, ⟨h1, h2⟩, y, hy⟩ ↦ ⟨x, h1, h2, y, hy⟩,
    fun ⟨x, h1, h2, y, hy⟩ ↦ ⟨x, ⟨h1, h2⟩, y, hy⟩⟩

/-- Characterization of models of `robinsonZakonTheory`. -/
theorem models_robinsonZakonTheory_iff (G : Type*)
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] :
    G ⊨ robinsonZakonTheory ↔
      (∀ p : ℕ, p.Prime → GpIndex G p ≤ p) ∧ IsRegularlyOrdered G := by
  refine ⟨fun hG ↦ ?_, fun ⟨hgp, hreg⟩ ↦ ?_⟩
  · have hgp : ∀ p : ℕ, p.Prime → GpIndex G p ≤ p := fun p hp ↦
      (realize_gpIndexLeSentence_iff G p p).1 (Theory.realize_sentence_of_mem robinsonZakonTheory
        (Set.mem_union_left _ (Set.mem_union_right _ ⟨p, hp, rfl⟩)))
    refine ⟨hgp, ?_⟩
    by_cases hdisc : IsDiscretelyOrdered G
    · exact Or.inl ⟨hdisc, fun p hp ↦ hdisc.gpIndex_eq_of_le hp.pos (hgp p hp)⟩
    · refine Or.inr fun n hn ↦ ?_; rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨q, rfl⟩
      have hax : G ⊨ regularlyOrderedAxiom 0 q :=
        Theory.realize_sentence_of_mem robinsonZakonTheory (Set.mem_union_right _ ⟨0, q, rfl⟩)
      simp only [regularlyOrderedAxiom, Nat.not_prime_zero, ↓reduceIte, Sentence.realize_sup,
        realize_discretelyOrderedSentence_iff, hdisc, false_or] at hax
      exact (realize_regularlyDenseSentence_iff G (q + 1)).1 hax
  · rw [robinsonZakonTheory, Theory.model_union_iff, Theory.model_union_iff]
    refine ⟨⟨model_orderedAbelianGroupTheory G, ?_⟩, ?_⟩
    · rw [Theory.model_iff]; rintro _ ⟨p, hp, rfl⟩
      exact (realize_gpIndexLeSentence_iff G p p).2 (hgp p hp)
    · rw [Theory.model_iff]; rintro _ ⟨p, q, rfl⟩
      rw [regularlyOrderedAxiom, Sentence.realize_sup]
      rcases hreg with hdisc | hdense
      · refine Or.inl ?_; split_ifs with hp
        · simp only [Sentence.realize_inf, Sentence.realize_not,
            realize_discretelyOrderedSentence_iff, realize_gpIndexLeSentence_iff, hdisc.1,
            hdisc.2 p hp, le_rfl, and_true, true_and]
          exact_mod_cast (show ¬ p ≤ p - 1 by have := hp.two_le; omega)
        · exact (realize_discretelyOrderedSentence_iff G).2 hdisc.1
      · exact Or.inr ((realize_regularlyDenseSentence_iff G (q + 1)).2 (hdense (q + 1) (by omega)))
end SentenceSemantics

section EffectiveEnumerability

private lemma encodeBoundedFormula_alls {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Encodable α] : ∀ {n : ℕ} (φ : L.BoundedFormula α n),
    encodeBoundedFormula φ.alls = allCode^[n] (encodeBoundedFormula φ)
  | 0, _ => rfl
  | _ + 1, φ => by rw [BoundedFormula.alls, encodeBoundedFormula_alls φ.all,
      encodeBoundedFormula_all, Function.iterate_succ_apply]

private lemma primrec₂_list2 : Primrec₂ fun a b : ℕ ↦ Encodable.encode [a, b] :=
  (Primrec.encode.comp (Primrec.list_cons.comp Primrec.fst
    (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List ℕ))))).to₂

private abbrev ogOneC : ℕ :=
  ComputableLanguage.encodeFunc (L := orderedGroupLanguage) (Sum.inl TauCeti.Group.oneFunc)

private abbrev ogInvC : ℕ :=
  ComputableLanguage.encodeFunc (L := orderedGroupLanguage) (Sum.inl TauCeti.Group.invFunc)

private abbrev ogMulC : ℕ :=
  ComputableLanguage.encodeFunc (L := orderedGroupLanguage) (Sum.inl TauCeti.Group.mulFunc)

private def nsmulTermCode (n c : ℕ) : ℕ :=
  Nat.rec (funcCode 0 ogOneC (Encodable.encode ([] : List ℕ)))
    (fun _ acc ↦ funcCode 2 ogMulC (Encodable.encode [acc, c])) n

private lemma primrec₂_nsmulTermCode : Primrec₂ nsmulTermCode :=
  ((Primrec.nat_rec (Primrec.const _) (primrec_funcCode.comp ((Primrec.const (2, ogMulC)).pair
    (primrec₂_list2.comp (Primrec.snd.comp Primrec.snd) Primrec.fst))).to₂).of_eq
    fun _ _ ↦ rfl).swap

private lemma encodeTerm_orderedNsmul {α : Type*} [Encodable α] (n : ℕ)
    (t : orderedGroupLanguage.Term α) :
    encodeTerm (orderedGroupTerm.nsmul n t) = nsmulTermCode n (encodeTerm t) := by
  induction n with
  | zero =>
    let f₀ : orderedGroupLanguage.Functions 0 := Sum.inl TauCeti.Group.oneFunc
    change encodeTerm (Term.func f₀ ![]) = _; rw [encodeTerm_func]; rfl
  | succ n ih =>
    let f₂ : orderedGroupLanguage.Functions 2 := Sum.inl TauCeti.Group.mulFunc
    change encodeTerm (Term.func f₂ ![orderedGroupTerm.nsmul n t, t]) = _
    rw [encodeTerm_func]
    change funcCode 2 ogMulC (Encodable.encode [encodeTerm (orderedGroupTerm.nsmul n t),
      encodeTerm t]) = _; rw [ih]; rfl

private lemma encodeTerm_orderedSub {α : Type*} [Encodable α]
    (t₁ t₂ : orderedGroupLanguage.Term α) : encodeTerm (orderedGroupTerm.sub t₁ t₂) =
    funcCode 2 ogMulC (Encodable.encode [encodeTerm t₁,
      funcCode 1 ogInvC (Encodable.encode [encodeTerm t₂])]) := by
  let f₁ : orderedGroupLanguage.Functions 1 := Sum.inl TauCeti.Group.invFunc
  let f₂ : orderedGroupLanguage.Functions 2 := Sum.inl TauCeti.Group.mulFunc
  change encodeTerm (Term.func f₂ ![t₁, Term.func f₁ ![t₂] ]) = _
  rw [encodeTerm_func]
  change funcCode 2 ogMulC (Encodable.encode [encodeTerm t₁,
    encodeTerm (Term.func f₁ ![t₂])]) = _; rw [encodeTerm_func]; rfl

private lemma primrec₂_encodeSentence_gpIndexLeSentence :
    Primrec₂ fun p k ↦ encodeSentence (gpIndexLeSentence p k) := by
  let varOdd : ℕ → ℕ := fun i ↦ varCode (2 * i + 1)
  let clause : ℕ × ℕ → ℕ × ℕ → ℕ := fun q ij ↦
    exCode (equalCode (funcCode 2 ogMulC (Encodable.encode [varOdd ij.1,
      funcCode 1 ogInvC (Encodable.encode [varOdd ij.2])])) (nsmulTermCode q.1 (varOdd (q.2 + 1))))
  have heq : ∀ p k, encodeSentence (gpIndexLeSentence p k) =
      allCode^[k + 1] (((List.range (k + 1)).flatMap fun i ↦
        (List.range (k + 1)).filterMap fun j ↦
          if i < j then some (clause (p, k) (i, j)) else none).foldr orCode falsumCode) := by
    intro p k; change encodeBoundedFormula (gpIndexLeBody p k).alls = _
    rw [encodeBoundedFormula_alls]; congr 1
    have hfold : ∀ l : List (orderedGroupLanguage.BoundedFormula Empty (k + 1)),
        encodeBoundedFormula (l.foldr (· ⊔ ·) ⊥) =
          (l.map encodeBoundedFormula).foldr orCode falsumCode :=
      fun l ↦ by induction l with | nil => rfl | cons _ _ ih => simp [ih]
    have hfinRange : (List.finRange (k + 1)).map Fin.val = List.range (k + 1) :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    rw [gpIndexLeBody, hfold, ← hfinRange, List.flatMap_map, List.map_flatMap]
    congr 1; refine congrArg (fun f ↦ List.flatMap f (List.finRange (k + 1))) (funext fun i ↦ ?_)
    rw [List.filterMap_map, List.map_filterMap]
    refine congrArg (fun f ↦ List.filterMap f (List.finRange (k + 1))) (funext fun j ↦ ?_)
    change Option.map encodeBoundedFormula (if i.val < j.val then some _ else none) =
      if i.val < j.val then some _ else none
    split_ifs
    · simp [encodeBoundedFormula_ex, encodeBoundedFormula_bdEqual, encodeTerm_orderedNsmul,
        encodeTerm_orderedSub, clause, varOdd, encodeTerm_var]; rfl
    · rfl
  have hvar : Primrec varOdd :=
    primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))
  have hneg : Primrec fun c ↦ funcCode 1 ogInvC (Encodable.encode [c]) := primrec_funcCode.comp
    ((Primrec.const (1, ogInvC)).pair
      (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const ([] : List ℕ)))))
  have hadd : Primrec₂ fun c₁ c₂ ↦ funcCode 2 ogMulC (Encodable.encode [c₁, c₂]) :=
    (primrec_funcCode.comp ((Primrec.const (2, ogMulC)).pair
      (primrec₂_list2.comp Primrec.fst Primrec.snd))).to₂
  have hclause : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ clause x.1 x.2 :=
    primrec_exCode.comp (primrec₂_equalCode.comp
      (hadd.comp (hvar.comp (Primrec.fst.comp Primrec.snd))
        (hneg.comp (hvar.comp (Primrec.snd.comp Primrec.snd))))
      (primrec₂_nsmulTermCode.comp (Primrec.fst.comp Primrec.fst)
        (hvar.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))))
  have hcond : Primrec fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
      if x.2.1 < x.2.2 then some (clause x.1 x.2) else none :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.option_some.comp hclause) (Primrec.const none)
  have hinner := Primrec.listFilterMap
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
    (hcond.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂
  have hfold := Primrec.list_foldr
    (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) hinner.to₂)
    (Primrec.const falsumCode)
    (primrec₂_orCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.nat_iterate (Primrec.succ.comp Primrec.snd) hfold
    (primrec_allCode.comp Primrec.snd).to₂).to₂.of_eq fun p k ↦ (heq p k).symm

private lemma primrec_encodeSentence_regularlyDenseSentence :
    Primrec fun n ↦ encodeSentence (regularlyDenseSentence n) := by
  have heq : ∀ n, encodeSentence (regularlyDenseSentence n) =
      allCode (allCode (impCode (encodeBoundedFormula ((&0 : orderedGroupLanguage.Term
          (Empty ⊕ Fin 2)).lt &1))
        (exCode (andCode (andCode (encodeBoundedFormula ((&0 : orderedGroupLanguage.Term
            (Empty ⊕ Fin 3)).lt &2))
          (encodeBoundedFormula ((&2 : orderedGroupLanguage.Term (Empty ⊕ Fin 3)).lt &1)))
          (exCode (equalCode (nsmulTermCode n (varCode (2 * 3 + 1))) (varCode (2 * 2 + 1)))))))) :=
    fun n ↦ by simp only [encodeSentence_def, encodeFormula_def, regularlyDenseSentence,
      encodeBoundedFormula_all, encodeBoundedFormula_imp, encodeBoundedFormula_ex,
      encodeBoundedFormula_inf, encodeBoundedFormula_bdEqual, encodeTerm_orderedNsmul]; rfl
  exact (primrec_allCode.comp (primrec_allCode.comp (primrec₂_impCode.comp (Primrec.const _)
    (primrec_exCode.comp (primrec₂_andCode.comp (Primrec.const _) (primrec_exCode.comp
      (primrec₂_equalCode.comp (primrec₂_nsmulTermCode.comp Primrec.id
        (Primrec.const _)) (Primrec.const _)))))))).of_eq fun n ↦ (heq n).symm

private lemma isRE_prime_sentences (f : ℕ → orderedGroupLanguage.Sentence)
    (hf : Primrec fun p ↦ encodeSentence (f p)) :
    Theory.IsRE { σ | ∃ p : ℕ, p.Prime ∧ σ = f p } := by
  let g : ℕ → orderedGroupLanguage.Sentence := fun p ↦ if p.Prime then f p else f 2
  have hrange : Set.range g = { σ | ∃ p : ℕ, p.Prime ∧ σ = f p } := by
    ext σ; simp only [Set.mem_range, Set.mem_ofPred_eq, g]
    exact ⟨fun ⟨p, hp⟩ ↦ by by_cases h : p.Prime <;> [exact ⟨p, h, by simp [h, ← hp]⟩;
        exact ⟨2, Nat.prime_two, by simp [h, ← hp]⟩],
      fun ⟨p, hp, hσ⟩ ↦ ⟨p, by simp [hp, hσ]⟩⟩
  rw [← hrange]
  exact Theory.IsRE.of_computable_range ((Primrec.ite Primrec.nat_prime hf
    (Primrec.const (encodeSentence (f 2)))).to_comp.of_eq fun p ↦ by
      dsimp [g]; split_ifs <;> rfl)

/-- `robinsonZakonTheory` is recursively enumerable (`Theory.IsRE`). -/
theorem isRE_robinsonZakonTheory : robinsonZakonTheory.IsRE := by
  have h1 := Theory.IsRE.of_finite finite_orderedAbelianGroupTheory
  have h2 := isRE_prime_sentences (fun p ↦ gpIndexLeSentence p p)
    (primrec₂_encodeSentence_gpIndexLeSentence.comp Primrec.id Primrec.id)
  have hRegRange : Set.range (fun n : ℕ ↦ regularlyOrderedAxiom n.unpair.1 n.unpair.2) =
      { σ | ∃ p q : ℕ, σ = regularlyOrderedAxiom p q } := by
    ext σ; simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n.unpair.1, n.unpair.2, hn.symm⟩,
      fun ⟨p, q, hpq⟩ ↦ ⟨Nat.pair p q, by simp [hpq]⟩⟩
  have hdiscr : Primrec fun p : ℕ ↦ encodeSentence (if p.Prime then
      discretelyOrderedSentence ⊓ ∼(gpIndexLeSentence p (p - 1)) ⊓ gpIndexLeSentence p p
    else discretelyOrderedSentence) :=
    (Primrec.ite Primrec.nat_prime
      (primrec₂_andCode.comp (primrec₂_andCode.comp (Primrec.const _)
        (primrec_negCode.comp (primrec₂_encodeSentence_gpIndexLeSentence.comp Primrec.id
          Primrec.pred)))
        (primrec₂_encodeSentence_gpIndexLeSentence.comp Primrec.id Primrec.id))
      (Primrec.const _)).of_eq fun p ↦ by split_ifs <;> rfl
  have h3 : Theory.IsRE { σ | ∃ p q : ℕ, σ = regularlyOrderedAxiom p q } := by
    rw [← hRegRange]
    exact Theory.IsRE.of_computable_range ((primrec₂_orCode.comp
      (hdiscr.comp (Primrec.fst.comp Primrec.unpair))
      (primrec_encodeSentence_regularlyDenseSentence.comp
        (Primrec.succ.comp (Primrec.snd.comp Primrec.unpair)))).of_eq fun n ↦ by
          simp only [regularlyOrderedAxiom, encodeSentence_def, encodeFormula_def,
            encodeBoundedFormula_sup]).to_comp
  exact (h1.union h2).union h3

end EffectiveEnumerability

end Axiomatization

/-! ### 4. Prime-Power Height Extension and Chinese Remainder Lifting -/

section HeightExtensionAndCRT

private abbrev ModPow (G : Type*) [AddCommGroup G] (m : ℕ) : Type _ :=
  G ⧸ (nsmulAddMonoidHom (α := G) m).range

private lemma nsmul_inj_of_tf {G : Type*} [AddCommGroup G] [Module.IsTorsionFree ℤ G]
    {n : ℕ} (hn : 0 < n) {x y : G} (h : n • x = n • y) : x = y :=
  (Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance).nsmul_right_injective hn.ne' h

private lemma bezout_int {a b : ℕ} (h : Nat.Coprime a b) :
    (1 : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := by
  have hg := Nat.gcd_eq_gcd_ab a b; rw [h] at hg; exact_mod_cast hg

private lemma mem_range_nsmul_pow_iff {G : Type*} [AddCommGroup G] {p j R : ℕ} (hjR : j ≤ R)
    (x : G) :
    x ∈ (nsmulAddMonoidHom (α := G) (p ^ j)).range ↔
      (QuotientAddGroup.mk x : ModPow G (p ^ R)) ∈
        (nsmulAddMonoidHom (α := ModPow G (p ^ R)) (p ^ j)).range := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨QuotientAddGroup.mk u, by
      rw [nsmulAddMonoidHom_apply, ← QuotientAddGroup.mk_nsmul, ← hu]; rfl⟩,
    fun ⟨q, hq⟩ ↦ ?_⟩
  induction q using QuotientAddGroup.induction_on with | H u =>
  obtain ⟨w, hw⟩ := (QuotientAddGroup.eq).1 hq
  refine ⟨u + p ^ (R - j) • w, ?_⟩
  have hx : x = p ^ j • u + p ^ R • w :=
    eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using hw.symm)
  rw [nsmulAddMonoidHom_apply, smul_add, ← mul_nsmul', ← pow_add, Nat.add_sub_cancel' hjR, ← hx]

private noncomputable def rangeEquivOfKerEq {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (f₁ : A →+ B) (f₂ : A →+ C) (hker : f₁.ker = f₂.ker) :
    f₁.range ≃+ f₂.range :=
  (QuotientAddGroup.quotientKerEquivOfSurjective f₁.rangeRestrict
    f₁.rangeRestrict_surjective).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq
        (by rw [AddMonoidHom.ker_rangeRestrict, AddMonoidHom.ker_rangeRestrict, hker])).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f₂.rangeRestrict
        f₂.rangeRestrict_surjective))

private lemma rangeEquivOfKerEq_apply {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (f₁ : A →+ B) (f₂ : A →+ C) (hker : f₁.ker = f₂.ker) (a : A) :
    rangeEquivOfKerEq f₁ f₂ hker ⟨f₁ a, ⟨a, rfl⟩⟩ = ⟨f₂ a, ⟨a, rfl⟩⟩ := Subtype.ext (by
  have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective f₁.rangeRestrict
      f₁.rangeRestrict_surjective) (QuotientAddGroup.mk a) = ⟨f₁ a, ⟨a, rfl⟩⟩ := rfl
  rw [← h1]; simp only [rangeEquivOfKerEq, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]; rfl)

private lemma pTorsion_equiv {G : Type*} [AddCommGroup G] [Module.IsTorsionFree ℤ G] {p R : ℕ}
    (hp : p.Prime) (hR : 1 ≤ R) :
    Nonempty ((G ⧸ (nsmulAddMonoidHom (α := G) p).range) ≃+
      (nsmulAddMonoidHom (α := ModPow G (p ^ R)) p).ker) := by
  let Q := ModPow G (p ^ R); let K := (nsmulAddMonoidHom (α := Q) p).ker
  have hpow : p ^ R = p ^ (R - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hR]
  let ψ : G →+ K :=
    { toFun := fun g ↦ ⟨QuotientAddGroup.mk (p ^ (R - 1) • g), by
        rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← QuotientAddGroup.mk_nsmul,
          ← mul_nsmul', mul_comm p, ← hpow, QuotientAddGroup.eq_zero_iff]; exact ⟨g, rfl⟩⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp [smul_add]) }
  have hker : ψ.ker = (nsmulAddMonoidHom (α := G) p).range := by
    ext g; rw [AddMonoidHom.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero]
    change (QuotientAddGroup.mk (p ^ (R - 1) • g) : Q) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, nsmul_inj_of_tf (n := p ^ (R - 1)) (pow_pos hp.pos _) ?_⟩,
      fun ⟨w, hw⟩ ↦ ⟨w, ?_⟩⟩
    · change p ^ (R - 1) • (p • w) = p ^ (R - 1) • g; rwa [← mul_nsmul', ← hpow]
    · change p ^ R • w = p ^ (R - 1) • g; rw [← hw, nsmulAddMonoidHom_apply, ← mul_nsmul', ← hpow]
  have hsurj : Function.Surjective ψ := fun ⟨q, hq⟩ ↦ by
    induction q using QuotientAddGroup.induction_on with | H x =>
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff] at hq
    obtain ⟨w, hw⟩ := hq
    have hx : x = p ^ (R - 1) • w :=
      nsmul_inj_of_tf hp.pos (by rw [← mul_nsmul', mul_comm p, ← hpow]; exact hw.symm)
    exact ⟨w, Subtype.ext (by simp [ψ, hx])⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)⟩

private def IsHeightPreserving {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [AddCommGroup Q₂] (p R : ℕ)
    {S₁ : AddSubgroup Q₁} {S₂ : AddSubgroup Q₂} (φ : S₁ ≃+ S₂) : Prop :=
  ∀ j ≤ R, ∀ s : S₁, s.1 ∈ (nsmulAddMonoidHom (α := Q₁) (p ^ j)).range ↔
    (φ s).1 ∈ (nsmulAddMonoidHom (α := Q₂) (p ^ j)).range

private lemma step_ker_dvd {Q : Type*} [AddCommGroup Q] {p : ℕ} (hp : p.Prime)
    {S : AddSubgroup Q} {z : Q} (hz_not : z ∉ S) (hpz : p • z ∈ S) (s : S) (t : ℤ)
    (ht : s.1 + t • z = 0) : (p : ℤ) ∣ t := by
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  let r : ℕ := (t % (p : ℤ)).toNat
  have hr_eq : (r : ℤ) = t % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t hp_pos.ne')
  have hr_lt : r < p := by exact_mod_cast (hr_eq ▸ Int.emod_lt_of_pos t hp_pos)
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · exact Int.dvd_of_emod_eq_zero (by rw [← hr_eq, hr0]; rfl)
  · exfalso
    have hrz : r • z = -(s.1 + (t / p) • (p • z)) := by
      have ht_eq : t = (p : ℤ) * (t / p) + r := by rw [hr_eq, Int.mul_ediv_add_emod]
      rw [ht_eq, add_zsmul, mul_comm (p : ℤ), mul_zsmul, natCast_zsmul, natCast_zsmul] at ht
      exact eq_neg_of_add_eq_zero_right (by rw [← ht]; module)
    have hcop : Nat.Coprime r p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hrpos hr_lt)).symm
    have hz1 : z = Nat.gcdA r p • (r • z) + Nat.gcdB r p • (p • z) := by
      conv_lhs => rw [← one_zsmul z, bezout_int hcop]
      simp only [← natCast_zsmul]; module
    exact hz_not (hz1 ▸ S.add_mem (S.zsmul_mem (hrz ▸ S.neg_mem (S.add_mem s.2
      (S.zsmul_mem hpz _))) _) (S.zsmul_mem hpz _))

private lemma extend_iso_one {Q₁ Q₂ : Type*} [AddCommGroup Q₁] [AddCommGroup Q₂] (p : ℕ)
    (hp : p.Prime) {S₁ : AddSubgroup Q₁} {S₂ : AddSubgroup Q₂} [Finite S₁]
    (φ : S₁ ≃+ S₂) {x₀ : Q₁} (hx_not : x₀ ∉ S₁) (hpx : p • x₀ ∈ S₁)
    {y₀ : Q₂} (hy_not : y₀ ∉ S₂) (hpy : p • y₀ = (φ ⟨p • x₀, hpx⟩).1) :
    ∃ (S₁' : AddSubgroup Q₁) (S₂' : AddSubgroup Q₂) (ψ : S₁' ≃+ S₂')
      (hle₁ : S₁ ≤ S₁') (_ : S₂ ≤ S₂') (hx₁ : x₀ ∈ S₁'), Finite S₁' ∧ Finite S₂' ∧
        y₀ ∈ S₂' ∧ (∀ z : S₁', ∃ (s : S₁) (r : Fin p),
          z.1 = s.1 + r.1 • x₀ ∧ (ψ z).1 = (φ s).1 + r.1 • y₀) ∧
        (∀ s : S₁, (ψ ⟨s.1, hle₁ s.2⟩).1 = (φ s).1) ∧ (ψ ⟨x₀, hx₁⟩).1 = y₀ := by
  let f₁ : S₁ × ℤ →+ Q₁ :=
    { toFun := fun st ↦ st.1.1 + st.2 • x₀, map_zero' := by simp
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, AddSubgroup.coe_add, Prod.snd_add]; module }
  let f₂ : S₁ × ℤ →+ Q₂ :=
    { toFun := fun st ↦ (φ st.1).1 + st.2 • y₀, map_zero' := by simp
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, map_add, AddSubgroup.coe_add, Prod.snd_add]; module }
  have hker : f₁.ker = f₂.ker := by
    ext ⟨s, t⟩; simp only [AddMonoidHom.mem_ker]
    have hm₁ : ∀ q : ℤ, ((p : ℤ) * q) • x₀ = (q • ⟨p • x₀, hpx⟩ : S₁).1 := fun q ↦ by
      rw [mul_comm, mul_zsmul, natCast_zsmul]; rfl
    have hm₂ : ∀ q : ℤ, ((p : ℤ) * q) • y₀ = (φ (q • ⟨p • x₀, hpx⟩)).1 := fun q ↦ by
      rw [mul_comm, mul_zsmul, natCast_zsmul, hpy, map_zsmul]; rfl
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · obtain ⟨q, rfl⟩ := step_ker_dvd hp hx_not hpx s t h1
      have h0 : s + q • ⟨p • x₀, hpx⟩ = 0 := Subtype.ext (by simpa [f₁, hm₁ q] using h1)
      simpa [f₂, hm₂ q] using congrArg (fun u : S₁ ↦ (φ u).1) h0
    · obtain ⟨q, rfl⟩ := step_ker_dvd hp hy_not (hpy ▸ (φ ⟨p • x₀, hpx⟩).2) (φ s) t h2
      have h0 : φ (s + q • ⟨p • x₀, hpx⟩) = 0 := Subtype.ext (by simpa [f₂, hm₂ q] using h2)
      simpa [f₁, hm₁ q] using congrArg (Subtype.val : S₁ → Q₁)
        (φ.injective (h0.trans (AddEquiv.map_zero φ).symm))
  let ψ := rangeEquivOfKerEq f₁ f₂ hker
  have hrep : ∀ z : f₁.range, ∃ (s : S₁) (r : Fin p),
      z.1 = s.1 + r.1 • x₀ ∧ (ψ z).1 = (φ s).1 + r.1 • y₀ := by
    rintro ⟨_, ⟨⟨s, t⟩, rfl⟩⟩
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    let r : ℕ := (t % (p : ℤ)).toNat
    have hr_eq : (r : ℤ) = t % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t hp_pos.ne')
    have hr_lt : r < p := by exact_mod_cast (hr_eq ▸ Int.emod_lt_of_pos t hp_pos)
    let s' : S₁ := s + (t / p) • ⟨p • x₀, hpx⟩
    have ht_eq : t = (p : ℤ) * (t / p) + r := by rw [hr_eq, Int.mul_ediv_add_emod]
    have h1 : f₁ (s, t) = f₁ (s', r) := by
      change s.1 + t • x₀ = (s.1 + (t / p) • (p • x₀)) + (r : ℤ) • x₀
      conv_lhs => rw [ht_eq, add_zsmul, mul_comm (p : ℤ), mul_zsmul, natCast_zsmul]
      module
    refine ⟨s', ⟨r, hr_lt⟩, by simpa [f₁] using h1, ?_⟩
    rw [show (⟨f₁ (s, t), ⟨(s, t), rfl⟩⟩ : f₁.range) = ⟨f₁ (s', r), ⟨(s', r), rfl⟩⟩ from
      Subtype.ext h1, rangeEquivOfKerEq_apply]; simp [f₂]
  have hfin₁ : Finite f₁.range := Finite.of_surjective
    (fun sr : S₁ × Fin p ↦ (⟨f₁ (sr.1, sr.2.1), ⟨_, rfl⟩⟩ : f₁.range)) fun z ↦ by
      obtain ⟨s, r, hz, _⟩ := hrep z; exact ⟨(s, r), Subtype.ext (by simpa [f₁] using hz.symm)⟩
  refine ⟨f₁.range, f₂.range, ψ, fun x hx ↦ ⟨(⟨x, hx⟩, 0), by simp [f₁]⟩,
    fun y hy ↦ ⟨(φ.symm ⟨y, hy⟩, 0), by simp [f₂]⟩, ⟨(0, 1), by simp [f₁]⟩, hfin₁,
    Finite.of_equiv _ ψ.toEquiv, ⟨(0, 1), by simp [f₂]⟩, hrep, fun s ↦ ?_, ?_⟩
  · simpa [f₁, f₂] using congrArg Subtype.val (rangeEquivOfKerEq_apply f₁ f₂ hker (s, 0))
  · simpa [f₁, f₂] using congrArg Subtype.val (rangeEquivOfKerEq_apply f₁ f₂ hker (0, 1))

private lemma bezout_cancel {Q : Type*} [AddCommGroup Q] {p r : ℕ} (hcop : Nat.Coprime r p)
    (s x₀ px₀ : Q) (hpx : p • x₀ = px₀) :
    x₀ + (Nat.gcdA r p • s - Nat.gcdB r p • px₀) = Nat.gcdA r p • (s + r • x₀) := by
  have hx : x₀ = ((r : ℤ) * Nat.gcdA r p + (p : ℤ) * Nat.gcdB r p) • x₀ := by
    rw [← bezout_int hcop, one_zsmul]
  subst hpx; conv_lhs => arg 1; rw [hx]
  simp only [← natCast_zsmul]; module

private lemma modPow_nsmul_eq_zero {K : Type*} [AddCommGroup K] (m : ℕ) (z : ModPow K m) :
    m • z = 0 := by
  induction z using QuotientAddGroup.induction_on with | H u =>
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]; exact ⟨u, rfl⟩

private lemma extend_primePower_one {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Module.IsTorsionFree ℤ G] [Module.IsTorsionFree ℤ H] {p R : ℕ} (hp : p.Prime) (hR : 1 ≤ R)
    (hGp : GpIndex G p = GpIndex H p) {S_G : AddSubgroup (ModPow G (p ^ R))}
    {S_H : AddSubgroup (ModPow H (p ^ R))} [Finite S_G] [Finite S_H] (φ : S_G ≃+ S_H)
    (hφ : IsHeightPreserving p R φ) (x : ModPow G (p ^ R)) (hx_not : x ∉ S_G)
    (hpx : p • x ∈ S_G) :
    ∃ (y : ModPow H (p ^ R)) (S_G' : AddSubgroup (ModPow G (p ^ R)))
      (S_H' : AddSubgroup (ModPow H (p ^ R))) (ψ : S_G' ≃+ S_H') (hleG : S_G ≤ S_G')
      (_ : S_H ≤ S_H'), Finite S_G' ∧ Finite S_H' ∧ ∃ (hxG : x ∈ S_G'), y ∈ S_H' ∧
        IsHeightPreserving p R ψ ∧ (∀ s : S_G, (ψ ⟨s.1, hleG s.2⟩).1 = (φ s).1) ∧
        (ψ ⟨x, hxG⟩).1 = y := by
  classical
  let Q_G := ModPow G (p ^ R); let Q_H := ModPow H (p ^ R)
  let P : ℕ → Prop := fun j ↦ ∃ s : S_G, x + s.1 ∈ (nsmulAddMonoidHom (α := Q_G) (p ^ j)).range
  have hlast : ¬ P ((R - 1) + 1) := fun ⟨s, z, hz⟩ ↦ by
    rw [Nat.sub_add_cancel hR, nsmulAddMonoidHom_apply, modPow_nsmul_eq_zero] at hz
    exact hx_not (by simp [eq_neg_of_add_eq_zero_left hz.symm])
  have hEx : ∃ k, ¬ P (k + 1) := ⟨R - 1, hlast⟩
  let m₀ := Nat.find hEx
  have hm₀_lt : m₀ < R := lt_of_le_of_lt (Nat.find_min' hEx hlast) (Nat.sub_lt hR Nat.one_pos)
  have hm₀_yes : P m₀ := by
    rcases Nat.eq_zero_or_pos m₀ with h0 | hpos
    · exact h0 ▸ ⟨0, ⟨x, by simp⟩⟩
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have := Nat.find_min hEx (by omega : k < m₀); push Not at this; rwa [hk]
  obtain ⟨s₀, x', hx'⟩ := hm₀_yes
  let x₀ : Q_G := x + s₀.1
  have hx₀_eq : x₀ = p ^ m₀ • x' := hx'.symm
  have hx₀_not : x₀ ∉ S_G := fun h ↦ hx_not (by simpa [x₀] using S_G.sub_mem h s₀.2)
  have hpx₀ : p • x₀ ∈ S_G :=
    (by simp [x₀, smul_add] : p • x₀ = p • x + p • s₀.1) ▸ S_G.add_mem hpx (S_G.nsmul_mem s₀.2 p)
  have hx₀_max : ∀ s : S_G, x₀ + s.1 ∉ (nsmulAddMonoidHom (α := Q_G) (p ^ (m₀ + 1))).range :=
    fun s hm ↦ Nat.find_spec hEx ⟨s₀ + s, by simpa [x₀, add_assoc] using hm⟩
  have hstep : ∃ y₀ : Q_H, y₀ ∉ S_H ∧ p • y₀ = (φ ⟨p • x₀, hpx₀⟩).1 ∧
      (∃ y' : Q_H, y₀ = p ^ m₀ • y') ∧
      (∀ s : S_G, y₀ + (φ s).1 ∉ (nsmulAddMonoidHom (α := Q_H) (p ^ (m₀ + 1))).range) := by
    rcases eq_or_lt_of_le (show m₀ + 1 ≤ R from hm₀_lt) with hmR | hmR
    · have hpx₀_zero : p • x₀ = 0 := by
        rw [hx₀_eq, ← mul_nsmul', ← pow_succ', hmR]; exact modPow_nsmul_eq_zero _ _
      let K_G := (nsmulAddMonoidHom (α := Q_G) p).ker
      let K_H := (nsmulAddMonoidHom (α := Q_H) p).ker
      obtain ⟨eG⟩ := pTorsion_equiv (G := G) hp hR; obtain ⟨eH⟩ := pTorsion_equiv (G := H) hp hR
      have hcardK : ENat.card K_G = ENat.card K_H := by
        rw [← ENat.card_congr eG.toEquiv, ← ENat.card_congr eH.toEquiv]; exact hGp
      have hx₀K : x₀ ∈ K_G := by rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, hpx₀_zero]
      have hnot_sub : ∃ y₀ ∈ K_H, y₀ ∉ S_H := by
        by_contra hnone; push Not at hnone
        let f : Option K_H → K_G := fun
          | none => ⟨x₀, hx₀K⟩
          | some y => ⟨(φ.symm ⟨y.1, hnone y.1 y.2⟩).1, by
              rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← AddSubgroup.coe_nsmul,
                ← map_nsmul, (Subtype.ext y.2 : p • (⟨y.1, hnone y.1 y.2⟩ : S_H) = 0), map_zero,
                ZeroMemClass.coe_zero]⟩
        have hfinj : Function.Injective f := fun a b hab ↦ by
          rcases a with _ | a <;> rcases b with _ | b
          · rfl
          · have hv : (φ.symm ⟨b.1, hnone b.1 b.2⟩).1 = x₀ :=
              (congrArg (Subtype.val : K_G → Q_G) hab).symm
            exact False.elim (hx₀_not (hv ▸ (φ.symm ⟨b.1, hnone b.1 b.2⟩).2))
          · have hv : (φ.symm ⟨a.1, hnone a.1 a.2⟩).1 = x₀ :=
              congrArg (Subtype.val : K_G → Q_G) hab
            exact False.elim (hx₀_not (hv ▸ (φ.symm ⟨a.1, hnone a.1 a.2⟩).2))
          · exact congrArg some (Subtype.ext (congrArg (Subtype.val : S_H → Q_H)
              (φ.symm.injective (Subtype.ext (congrArg (Subtype.val : K_G → Q_G) hab)))))
        have : Finite K_H := Finite.of_injective (fun y : K_H ↦ (⟨y.1, hnone y.1 y.2⟩ : S_H))
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : S_H → Q_H) h)
        have := Fintype.ofFinite K_H
        have hlt : ENat.card K_H < ENat.card (Option K_H) := by
          rw [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card, Fintype.card_option]
          exact_mod_cast Nat.lt_succ_self (Fintype.card K_H)
        exact absurd (hcardK ▸ ENat.card_le_card_of_injective hfinj) (not_le_of_gt hlt)
      obtain ⟨y₀, hy₀K, hy₀_not⟩ := hnot_sub
      have hsurj_H : ∃ y' : Q_H, y₀ = p ^ m₀ • y' := by
        induction y₀ using QuotientAddGroup.induction_on with | H u =>
        rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← QuotientAddGroup.mk_nsmul,
          QuotientAddGroup.eq_zero_iff] at hy₀K
        obtain ⟨w, hw⟩ := hy₀K
        have huw : u = p ^ m₀ • w :=
          nsmul_inj_of_tf hp.pos (by rw [← mul_nsmul', ← pow_succ', hmR]; exact hw.symm)
        exact ⟨QuotientAddGroup.mk w, by rw [huw, QuotientAddGroup.mk_nsmul]⟩
      refine ⟨y₀, hy₀_not, ?_, hsurj_H, fun s ⟨z, hz⟩ ↦ ?_⟩
      · rw [(Subtype.ext hpx₀_zero : (⟨p • x₀, hpx₀⟩ : S_G) = 0), map_zero, ZeroMemClass.coe_zero]
        exact hy₀K
      · rw [nsmulAddMonoidHom_apply, hmR, modPow_nsmul_eq_zero] at hz
        exact hy₀_not (by simp [eq_neg_of_add_eq_zero_left hz.symm])
    · have hx₀p : p ^ (m₀ + 1) • x' = p • x₀ := by rw [pow_succ', mul_nsmul', ← hx₀_eq]
      obtain ⟨y', hy'⟩ := (hφ (m₀ + 1) hmR.le ⟨p • x₀, hpx₀⟩).1 ⟨x', hx₀p⟩
      let y₀ : Q_H := p ^ m₀ • y'
      have hpy₀ : p • y₀ = (φ ⟨p • x₀, hpx₀⟩).1 := by rw [← mul_nsmul', ← pow_succ']; exact hy'
      have hy₀_max : ∀ s : S_G,
          y₀ + (φ s).1 ∉ (nsmulAddMonoidHom (α := Q_H) (p ^ (m₀ + 1))).range := fun s ⟨z, hz⟩ ↦ by
        have hp_mem : (φ (⟨p • x₀, hpx₀⟩ + p • s)).1 ∈
            (nsmulAddMonoidHom (α := Q_H) (p ^ (m₀ + 2))).range := ⟨z, by
          rw [nsmulAddMonoidHom_apply, map_add, AddSubgroup.coe_add, ← hpy₀, map_nsmul,
            AddSubgroup.coe_nsmul, ← smul_add, ← hz, nsmulAddMonoidHom_apply, ← mul_nsmul',
            ← pow_succ']⟩
        obtain ⟨v_G, hv_G⟩ := (hφ (m₀ + 2) hmR (⟨p • x₀, hpx₀⟩ + p • s)).2 hp_mem
        induction hv_G_eq : x₀ + s.1 using QuotientAddGroup.induction_on with | H u =>
        obtain ⟨w, hw⟩ := (mem_range_nsmul_pow_iff (G := G) (R := R) hmR (p • u)).2
          ⟨v_G, by rw [QuotientAddGroup.mk_nsmul, ← hv_G_eq, smul_add]; exact hv_G⟩
        have huw : u = p ^ (m₀ + 1) • w :=
          nsmul_inj_of_tf hp.pos (by rw [← mul_nsmul', ← pow_succ']; exact hw.symm)
        exact hx₀_max s ⟨QuotientAddGroup.mk w,
          by rw [nsmulAddMonoidHom_apply, ← QuotientAddGroup.mk_nsmul, ← huw, ← hv_G_eq]⟩
      refine ⟨y₀, fun hyS ↦ ?_, hpy₀, ⟨y', rfl⟩, hy₀_max⟩
      obtain ⟨s, hs⟩ := φ.surjective ⟨-y₀, S_H.neg_mem hyS⟩; exact hy₀_max s ⟨0, by simp [hs]⟩
  obtain ⟨y₀, hy₀_not, hpy₀, ⟨y', hy'⟩, hy₀_max⟩ := hstep
  obtain ⟨S_G', S_H', ψ, hleG, hleH, hx₀mem, hfinG', hfinH', hy₀mem, hψrep, hψS, hψx₀⟩ :=
    extend_iso_one p hp φ hx₀_not hpx₀ hy₀_not hpy₀
  have hpres : IsHeightPreserving p R ψ := fun j hj s' ↦ by
    obtain ⟨s, r, hsG, hsH⟩ := hψrep s'; rw [hsH, hsG]
    rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
    · simpa [hr0] using hφ j hj s
    · rcases le_or_gt j m₀ with hjm | hmj
      · have hx₀d : p ^ j • p ^ (m₀ - j) • x' = x₀ := by
          rw [← mul_nsmul', ← pow_add, Nat.add_sub_cancel' hjm, ← hx₀_eq]
        have hy₀d : p ^ j • p ^ (m₀ - j) • y' = y₀ := by
          rw [← mul_nsmul', ← pow_add, Nat.add_sub_cancel' hjm, ← hy']
        have hx₀_div : r.1 • x₀ ∈ (nsmulAddMonoidHom (α := Q_G) (p ^ j)).range :=
          ⟨r.1 • p ^ (m₀ - j) • x', by rw [nsmulAddMonoidHom_apply, smul_comm, hx₀d]⟩
        have hy₀_div : r.1 • y₀ ∈ (nsmulAddMonoidHom (α := Q_H) (p ^ j)).range :=
          ⟨r.1 • p ^ (m₀ - j) • y', by rw [nsmulAddMonoidHom_apply, smul_comm, hy₀d]⟩
        rw [AddSubgroup.add_mem_cancel_right _ hx₀_div, AddSubgroup.add_mem_cancel_right _ hy₀_div]
        exact hφ j hj s
      · have hcop := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hrpos r.isLt)).symm
        obtain ⟨k, hk⟩ := Nat.pow_dvd_pow p hmj
        let t : S_G := Nat.gcdA r.1 p • s - Nat.gcdB r.1 p • ⟨p • x₀, hpx₀⟩
        constructor <;> rintro ⟨w, hw⟩ <;> exfalso
        · rw [nsmulAddMonoidHom_apply] at hw
          refine hx₀_max t ⟨Nat.gcdA r.1 p • (k • w), ?_⟩
          rw [nsmulAddMonoidHom_apply, smul_comm (p ^ (m₀ + 1) : ℕ), ← mul_nsmul', ← hk, hw]
          exact (bezout_cancel hcop s.1 x₀ _ rfl).symm
        · have hφt : (φ t).1 = Nat.gcdA r.1 p • (φ s).1 - Nat.gcdB r.1 p • (p • y₀) := by
            simp only [t, map_sub, map_zsmul, AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, hpy₀]
          rw [nsmulAddMonoidHom_apply] at hw
          refine hy₀_max t ⟨Nat.gcdA r.1 p • (k • w), ?_⟩
          rw [nsmulAddMonoidHom_apply, smul_comm (p ^ (m₀ + 1) : ℕ), ← mul_nsmul', ← hk, hw, hφt]
          exact (bezout_cancel hcop (φ s).1 y₀ _ rfl).symm
  have hx_mem : x ∈ S_G' := (by simp [x₀] : x = x₀ - s₀.1) ▸ S_G'.sub_mem hx₀mem (hleG s₀.2)
  exact ⟨y₀ - (φ s₀).1, S_G', S_H', ψ, hleG, hleH, hfinG', hfinH', hx_mem,
    S_H'.sub_mem hy₀mem (hleH (φ s₀).2), hpres, hψS, by
      have h1 : (⟨x, hx_mem⟩ : S_G') = ⟨x₀, hx₀mem⟩ - ⟨s₀.1, hleG s₀.2⟩ :=
        Subtype.ext (by simp [x₀])
      rw [h1, map_sub, AddSubgroup.coe_sub, hψx₀, hψS s₀]⟩

private lemma extend_primePower {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Module.IsTorsionFree ℤ G] [Module.IsTorsionFree ℤ H] {p R : ℕ} (hp : p.Prime) (hR : 1 ≤ R)
    (hGp : GpIndex G p = GpIndex H p) :
    ∀ (t : ℕ) {S_G : AddSubgroup (ModPow G (p ^ R))} {S_H : AddSubgroup (ModPow H (p ^ R))}
      [Finite S_G] [Finite S_H] (φ : S_G ≃+ S_H), IsHeightPreserving p R φ →
      ∀ (x : ModPow G (p ^ R)), p ^ t • x ∈ S_G →
      ∃ (y : ModPow H (p ^ R)) (S_G' : AddSubgroup (ModPow G (p ^ R)))
        (S_H' : AddSubgroup (ModPow H (p ^ R))) (ψ : S_G' ≃+ S_H') (hleG : S_G ≤ S_G')
        (_ : S_H ≤ S_H'), Finite S_G' ∧ Finite S_H' ∧ ∃ (hxG : x ∈ S_G'), y ∈ S_H' ∧
          IsHeightPreserving p R ψ ∧ (∀ s : S_G, (ψ ⟨s.1, hleG s.2⟩).1 = (φ s).1) ∧
          (ψ ⟨x, hxG⟩).1 = y
  | 0, S_G, S_H, _, _, φ, hφ, x, hx =>
    ⟨(φ ⟨x, by simpa using hx⟩).1, S_G, S_H, φ, le_rfl, le_rfl, inferInstance, inferInstance,
      by simpa using hx, (φ ⟨x, by simpa using hx⟩).2, hφ, fun _ ↦ rfl, rfl⟩
  | t + 1, S_G, S_H, _, _, φ, hφ, x, hx => by
    by_cases hxt : p ^ t • x ∈ S_G
    · exact extend_primePower hp hR hGp t φ hφ x hxt
    · obtain ⟨_, _, _, ψ₁, hleG1, hleH1, _, _, hx1, _, hψ1, hψ1S, _⟩ :=
        extend_primePower_one hp hR hGp φ hφ (p ^ t • x) hxt (by rwa [← mul_nsmul', ← pow_succ'])
      obtain ⟨y, S_G', S_H', ψ, hleG2, hleH2, hfinG', hfinH', hxmem, hymem, hψ, hψS, hψx⟩ :=
        extend_primePower hp hR hGp t ψ₁ hψ1 x hx1
      exact ⟨y, S_G', S_H', ψ, hleG1.trans hleG2, hleH1.trans hleH2, hfinG', hfinH',
        hxmem, hymem, hψ, fun s ↦ by rw [← hψ1S s]; exact hψS ⟨s.1, hleG1 s.2⟩, hψx⟩

private def evalModPow (M : Type*) [AddCommGroup M] {k : ℕ} (m : ℕ) (v : Fin k → M) :
    (Fin k → ℤ) →+ ModPow M m where
  toFun c := QuotientAddGroup.mk (∑ i, c i • v i)
  map_zero' := by simp
  map_add' _ _ := by simp [add_zsmul, Finset.sum_add_distrib]

private lemma fin_eval_range {M : Type*} [AddCommGroup M] {k p R : ℕ} (hp : p.Prime)
    (v : Fin k → M) : Finite (evalModPow M (p ^ R) v).range := by
  let g : (Fin k → Fin (p ^ R)) → (evalModPow M (p ^ R) v).range :=
    fun r ↦ ⟨evalModPow M (p ^ R) v (fun i ↦ (r i).1), ⟨_, rfl⟩⟩
  refine Finite.of_surjective g fun ⟨z, c, hc⟩ ↦ ?_
  have hpow_pos : 0 < (p ^ R : ℤ) := by exact_mod_cast pow_pos hp.pos R
  refine ⟨fun i ↦ ⟨(c i % (p ^ R : ℤ)).toNat, by
      have hnn := Int.toNat_of_nonneg (Int.emod_nonneg (c i) hpow_pos.ne')
      exact_mod_cast (hnn ▸ Int.emod_lt_of_pos (c i) hpow_pos)⟩, Subtype.ext ?_⟩
  change QuotientAddGroup.mk (∑ i, ((c i % (p ^ R : ℤ)).toNat : ℤ) • v i) = z
  rw [← hc]; change _ = QuotientAddGroup.mk (∑ i, c i • v i)
  rw [QuotientAddGroup.eq, AddMonoidHom.mem_range]
  refine ⟨∑ i, (c i / (p ^ R : ℤ)) • v i, ?_⟩
  rw [nsmulAddMonoidHom_apply, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmod : c i = (p ^ R : ℤ) * (c i / (p ^ R : ℤ)) + ((c i % (p ^ R : ℤ)).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg (c i) hpow_pos.ne'), Int.mul_ediv_add_emod]
  have heq : (p : ℤ) ^ R * (c i / (p ^ R : ℤ)) = -((c i % (p ^ R : ℤ)).toNat : ℤ) + c i := by
    linarith
  rw [← natCast_zsmul, ← mul_zsmul, Nat.cast_pow, heq, add_zsmul, neg_zsmul]

private lemma extend_primePower_tuple {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Module.IsTorsionFree ℤ G] [Module.IsTorsionFree ℤ H]
    (hGp : ∀ p : ℕ, p.Prime → GpIndex G p = GpIndex H p) {k : ℕ} (a : Fin k → G) (b : Fin k → H)
    (hdiv : ∀ n : ℕ, 0 < n → ∀ c : Fin k → ℤ,
      (∃ u : G, n • u = ∑ i, c i • a i) ↔ (∃ v : H, n • v = ∑ i, c i • b i))
    {p R : ℕ} (hp : p.Prime) (x : G) :
    ∃ y_p : H, ∀ j ≤ R, ∀ (d : ℤ) (c : Fin k → ℤ),
      (∃ u : G, p ^ j • u = d • x + ∑ i, c i • a i) ↔
        (∃ v : H, p ^ j • v = d • y_p + ∑ i, c i • b i) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · refine ⟨0, fun j hj d c ↦ ?_⟩; obtain rfl : j = 0 := Nat.le_zero.mp hj
    exact ⟨fun _ ↦ ⟨d • 0 + ∑ i, c i • b i, by simp⟩,
      fun _ ↦ ⟨d • x + ∑ i, c i • a i, by simp⟩⟩
  let evalG := evalModPow G (p ^ R) a; let evalH := evalModPow H (p ^ R) b
  have : Finite evalG.range := fin_eval_range hp a; have : Finite evalH.range := fin_eval_range hp b
  have hker : evalG.ker = evalH.ker := by
    ext c; change (QuotientAddGroup.mk (∑ i, c i • a i) : ModPow G (p ^ R)) = 0 ↔
      (QuotientAddGroup.mk (∑ i, c i • b i) : ModPow H (p ^ R)) = 0
    rw [QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff]
    exact hdiv (p ^ R) (pow_pos hp.pos R) c
  let φ := rangeEquivOfKerEq evalG evalH hker
  have hφ_pres : IsHeightPreserving p R φ := fun j hj ⟨_, c, hc⟩ ↦ by
    rw [show (⟨_, ⟨c, hc⟩⟩ : evalG.range) = ⟨evalG c, ⟨c, rfl⟩⟩ from Subtype.ext hc.symm,
      rangeEquivOfKerEq_apply]
    dsimp [evalG, evalH, evalModPow]
    rw [← mem_range_nsmul_pow_iff hj, ← mem_range_nsmul_pow_iff hj]
    exact hdiv (p ^ j) (pow_pos hp.pos j) c
  have hpow_x : p ^ R • (QuotientAddGroup.mk x : ModPow G (p ^ R)) ∈ evalG.range :=
    (modPow_nsmul_eq_zero (p ^ R) (QuotientAddGroup.mk x)).symm ▸ evalG.range.zero_mem
  obtain ⟨ybar, S_G', S_H', ψ, hleG, hleH, _, _, hxmem, _, hψ_pres, hψS, hψx⟩ :=
    extend_primePower hp hR (hGp p hp) R φ hφ_pres (QuotientAddGroup.mk x) hpow_x
  induction ybar using QuotientAddGroup.induction_on with | H y_p =>
  refine ⟨y_p, fun j hj d c ↦ ?_⟩
  have hGmem : (QuotientAddGroup.mk (d • x + ∑ i, c i • a i) : ModPow G (p ^ R)) ∈ S_G' := by
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul]
    exact S_G'.add_mem (S_G'.zsmul_mem hxmem d) (hleG ⟨c, rfl⟩)
  have hHmem : (ψ ⟨QuotientAddGroup.mk (d • x + ∑ i, c i • a i), hGmem⟩).1 =
      (QuotientAddGroup.mk (d • y_p + ∑ i, c i • b i) : ModPow H (p ^ R)) := by
    have h1 : (⟨QuotientAddGroup.mk (d • x + ∑ i, c i • a i), hGmem⟩ : S_G') =
        d • ⟨QuotientAddGroup.mk x, hxmem⟩ + ⟨evalG c, hleG ⟨c, rfl⟩⟩ := Subtype.ext (by
      rw [AddSubgroup.coe_add, AddSubgroup.coe_zsmul]
      change (QuotientAddGroup.mk (d • x + ∑ i, c i • a i) : ModPow G (p ^ R)) = _
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul]; rfl)
    rw [h1, map_add, map_zsmul, AddSubgroup.coe_add, AddSubgroup.coe_zsmul, hψx,
      hψS ⟨evalG c, ⟨c, rfl⟩⟩, rangeEquivOfKerEq_apply, QuotientAddGroup.mk_add,
      QuotientAddGroup.mk_zsmul]; rfl
  have h1 := mem_range_nsmul_pow_iff (G := G) (p := p) hj (d • x + ∑ i, c i • a i)
  have h2 := hψ_pres j hj ⟨QuotientAddGroup.mk (d • x + ∑ i, c i • a i), hGmem⟩
  have h3 := mem_range_nsmul_pow_iff (G := H) (p := p) hj (d • y_p + ∑ i, c i • b i)
  rw [hHmem] at h2
  simpa only [AddMonoidHom.mem_range, nsmulAddMonoidHom_apply] using h1.trans (h2.trans h3.symm)

private lemma dvd_iff_dvd_coprime {K : Type*} [AddCommGroup K] {g₁ g₂ : ℕ}
    (hcop : Nat.Coprime g₁ g₂) (z : K) :
    (∃ w : K, (g₁ * g₂) • w = z) ↔ (∃ w₁ : K, g₁ • w₁ = z) ∧ (∃ w₂ : K, g₂ • w₂ = z) := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨⟨g₂ • w, hw ▸ (mul_nsmul' w g₁ g₂).symm⟩,
      ⟨g₁ • w, hw ▸ (mul_comm g₁ g₂ ▸ (mul_nsmul' w g₂ g₁).symm)⟩⟩,
    fun ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩ ↦ ⟨Nat.gcdA g₁ g₂ • w₂ + Nat.gcdB g₁ g₂ • w₁, ?_⟩⟩
  calc (g₁ * g₂) • (Nat.gcdA g₁ g₂ • w₂ + Nat.gcdB g₁ g₂ • w₁)
      = ((g₁ : ℤ) * Nat.gcdA g₁ g₂) • (g₂ • w₂) + ((g₂ : ℤ) * Nat.gcdB g₁ g₂) • (g₁ • w₁) := by
          simp only [← natCast_zsmul, Nat.cast_mul]; module
    _ = z := by rw [hw₁, hw₂, ← add_zsmul, ← bezout_int hcop, one_zsmul]

private lemma crt_sub_mem {H : Type*} [AddCommGroup H] {a b : ℕ} (hcop : Nat.Coprime a b)
    (yₐ y_b : H) :
    (∃ z : H, ((b * Nat.gcdB a b) • yₐ + (a * Nat.gcdA a b) • y_b) - yₐ = a • z) ∧
      (∃ z : H, ((b * Nat.gcdB a b) • yₐ + (a * Nat.gcdA a b) • y_b) - y_b = b • z) := by
  have hy1 : yₐ = (a * Nat.gcdA a b + b * Nat.gcdB a b) • yₐ := by
    rw [← bezout_int hcop, one_zsmul]
  have hy2 : y_b = (a * Nat.gcdA a b + b * Nat.gcdB a b) • y_b := by
    rw [← bezout_int hcop, one_zsmul]
  refine ⟨⟨Nat.gcdA a b • (y_b - yₐ), ?_⟩, ⟨Nat.gcdB a b • (yₐ - y_b), ?_⟩⟩
  · conv_lhs => rhs; rw [hy1]
    simp only [← natCast_zsmul]; module
  · conv_lhs => rhs; rw [hy2]
    simp only [← natCast_zsmul]; module

private lemma shift_div_iff {H : Type*} [AddCommGroup H] {n m : ℕ} (hdvd : n ∣ m) (d : ℤ)
    {y₁ y₀ s : H} (hdiff : ∃ z : H, y₀ - y₁ = m • z) :
    (∃ w : H, n • w = d • y₁ + s) ↔ (∃ w : H, n • w = d • y₀ + s) := by
  obtain ⟨t, rfl⟩ := hdvd; obtain ⟨z, hz⟩ := hdiff
  have heq : d • y₀ + s - (d • y₁ + s) = n • ((d * (t : ℤ)) • z) := by
    have h1 : d • (y₀ - y₁) = d • ((n * t) • z) := congrArg (d • ·) hz
    rw [smul_sub] at h1
    calc d • y₀ + s - (d • y₁ + s) = d • y₀ - d • y₁ := by module
      _ = d • ((n * t) • z) := h1
      _ = n • ((d * (t : ℤ)) • z) := by simp only [← natCast_zsmul, Nat.cast_mul]; module
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w + (d * t) • z, by rw [smul_add, hw, ← heq, add_sub_cancel]⟩,
    fun ⟨w, hw⟩ ↦ ⟨w - (d * t) • z, by rw [smul_sub, hw, ← heq]; module⟩⟩

/-- **Congruence Lifting Lemma**: given tuples `a : Fin k → G` and `b : Fin k → H` with matching
`n`-divisibility on all `ℤ`-linear combinations and matching prime-index invariants, any element
`x : G` admits a lift `y₀ : H` matching `n`-divisibility for all `d • x + ∑ c_i a_i` across all
divisors `n ∣ N` of any positive integer `N`. -/
theorem exists_congruent_mod_N {G : Type*} {H : Type*}
    [AddCommGroup G] [AddCommGroup H] [Module.IsTorsionFree ℤ G] [Module.IsTorsionFree ℤ H]
    (hGp : ∀ p : ℕ, p.Prime → GpIndex G p = GpIndex H p)
    {k : ℕ} (a : Fin k → G) (b : Fin k → H)
    (hdiv : ∀ n : ℕ, 0 < n → ∀ c : Fin k → ℤ,
      (∃ u : G, n • u = ∑ i, c i • a i) ↔ (∃ v : H, n • v = ∑ i, c i • b i))
    (x : G) : ∀ N : ℕ, 0 < N → ∃ y₀ : H, ∀ n : ℕ, 0 < n → n ∣ N → ∀ (d : ℤ) (c : Fin k → ℤ),
      (∃ u : G, n • u = d • x + ∑ i, c i • a i) ↔
        (∃ v : H, n • v = d • y₀ + ∑ i, c i • b i) := by
  intro N; induction N using Nat.strong_induction_on with | ind N ih =>
  intro hN
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with rfl | hN_gt
  · refine ⟨0, fun n _ hdvd d c ↦ ?_⟩; obtain rfl : n = 1 := Nat.eq_one_of_dvd_one hdvd
    exact ⟨fun _ ↦ ⟨d • 0 + ∑ i, c i • b i, by simp⟩,
      fun _ ↦ ⟨d • x + ∑ i, c i • a i, by simp⟩⟩
  · have hp : N.minFac.Prime := Nat.minFac_prime hN_gt.ne'
    let p := N.minFac; let R := N.factorization p; let M := ordCompl[p] N
    have hNM : p ^ R * M = N := Nat.ordProj_mul_ordCompl_eq_self N p
    have hMpos : 0 < M := Nat.ordCompl_pos p hN.ne'
    have hpM : ¬ p ∣ M := Nat.not_dvd_ordCompl hp hN.ne'
    have hRpos : 0 < R := Nat.pos_of_ne_zero fun hR0 ↦ by
      have hd : p ∣ N := Nat.minFac_dvd N; rw [← hNM, hR0, pow_zero, one_mul] at hd; exact hpM hd
    have hMLt : M < N := hNM ▸ lt_mul_of_one_lt_left hMpos (one_lt_pow₀ hp.one_lt hRpos.ne')
    obtain ⟨y_P, hy_P⟩ := extend_primePower_tuple hGp a b hdiv hp (R := R) x
    obtain ⟨y_M, hy_M⟩ := ih M hMLt hMpos
    have hcop : Nat.Coprime (p ^ R) M := (hp.coprime_iff_not_dvd.mpr hpM).pow_left R
    let y₀ : H := (M * Nat.gcdB (p ^ R) M) • y_P + ((p ^ R : ℕ) * Nat.gcdA (p ^ R) M) • y_M
    obtain ⟨hy₀P, hy₀M⟩ := crt_sub_mem hcop y_P y_M
    refine ⟨y₀, fun n hn hnN d c ↦ ?_⟩
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := dvd_mul.mp (hNM.symm ▸ hnN)
    have hd₂_pos : 0 < d₂ := Nat.pos_of_mul_pos_left hn
    have hcop_d : Nat.Coprime d₁ d₂ := (hcop.coprime_dvd_left hd₁).coprime_dvd_right hd₂
    rw [dvd_iff_dvd_coprime hcop_d, dvd_iff_dvd_coprime hcop_d]
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd₁
    exact and_congr
      (by rw [hy_P j hj d c]; exact shift_div_iff (Nat.pow_dvd_pow p hj) d hy₀P)
      (by rw [hy_M d₂ hd₂_pos hd₂ d c]; exact shift_div_iff hd₂ d hy₀M)

end HeightExtensionAndCRT

end FirstOrder.Language
