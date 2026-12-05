module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
public import Mathlib.ModelTheory.Order

/-!
# First-Order Languages of Semirings and Ordered Arithmetic

This module defines the purely algebraic first-order language of semirings
`FirstOrder.Language.semiring` (`(0, 1, +, *)`) and its relational expansion
`FirstOrder.Language.arithmetic` (`(0, 1, +, *, ≤)`), together with commuting symbol-injective
language homomorphisms, multivariate polynomial compilation of terms over `ℕ`, compatible
structures and extractors, and bundled first-order isomorphism equivalences.

## Main declarations

- `FirstOrder.semiringFunc`, `FirstOrder.Language.semiring`, `FirstOrder.Language.arithmetic`:
  semiring function symbols `(0, 1, +, *)`, the algebraic semiring language, and the ordered
  arithmetic language `Language.semiring.sum Language.order`.
- `FirstOrder.Language.card_semiring`, `FirstOrder.Language.card_arithmetic`,
  `FirstOrder.Language.presburgerToSemiringLHom`, `FirstOrder.Language.semiringToRingLHom`,
  `FirstOrder.Language.semiringToArithmeticLHom`, `FirstOrder.Language.presburgerToArithmeticLHom`,
  `FirstOrder.Language.arithmeticToOrderedRingLHom`: symbol cardinalities (`4` and `5`) and
  commuting symbol-injective language homomorphisms.
- `FirstOrder.Semiring.toMvPolynomial`, `FirstOrder.Semiring.ofMvPolynomial`,
  `FirstOrder.Arithmetic.toMvPolynomial`, `FirstOrder.Arithmetic.ofMvPolynomial`: right-invertible
  compilation `Term α → MvPolynomial α ℕ` and `Term.realize = MvPolynomial.aeval` evaluation.
- `FirstOrder.Semiring.CompatibleSemiring`, `FirstOrder.Arithmetic.CompatibleArithmetic`,
  `FirstOrder.Semiring.languageEquivEquivRingEquiv`,
  `FirstOrder.Arithmetic.languageEquivEquivOrderRingIso`,
  `FirstOrder.Arithmetic.embeddingOfOrderRingHom`: compatible structure classes, extractors,
  isomorphism bijections `(R ≃[L] S) ≃ (R ≃+* S)` / `(R ≃+*o S)`, and embeddings.
-/

@[expose] public section

namespace FirstOrder

/-- The family of function symbols for the first-order language of semirings `(0, 1, +, *)`. -/
inductive semiringFunc : ℕ → Type
  /-- The nullary constant symbol `0`. -/
  | zero : semiringFunc 0
  /-- The nullary constant symbol `1`. -/
  | one : semiringFunc 0
  /-- The binary addition symbol `+`. -/
  | add : semiringFunc 2
  /-- The binary multiplication symbol `*`. -/
  | mul : semiringFunc 2
  deriving DecidableEq

namespace Language

/-- The purely algebraic first-order language of semirings `(0, 1, +, *)`. -/
def semiring : Language := { Functions := semiringFunc, Relations := fun _ ↦ Empty }

/-- Definitional equation unfolding `Language.semiring`. -/
lemma semiring_def :
    Language.semiring = { Functions := semiringFunc, Relations := fun _ ↦ Empty } := rfl

/-- `Language.semiring` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicSemiring : Language.semiring.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- The first-order language of ordered arithmetic `(0, 1, +, *, ≤)`, defined as the disjoint sum
of `Language.semiring` and `Language.order`. -/
def arithmetic : Language := Language.semiring.sum Language.order

/-- Definitional equation unfolding `Language.arithmetic`. -/
lemma arithmetic_def : Language.arithmetic = Language.semiring.sum Language.order := rfl

/-- `Language.arithmetic` carries the distinguished binary relation symbol `≤` inherited from its
right `Language.order` summand. -/
instance instIsOrderedArithmetic : Language.arithmetic.IsOrdered :=
  ⟨Sum.inr Language.IsOrdered.leSymb⟩

/-- Identification of the distinguished order symbol `leSymb` in `Language.arithmetic`. -/
theorem arithmetic_leSymb_eq :
    (leSymb : Language.arithmetic.Relations 2) = Sum.inr Language.orderRel.le := rfl

/-- Explicit bijection between the symbols of `Language.semiring` and `Fin 4`. -/
def semiringSymbolsEquiv : Language.semiring.Symbols ≃ Fin 4 where
  toFun
    | .inl ⟨0, .zero⟩ => 0 | .inl ⟨0, .one⟩ => 1
    | .inl ⟨2, .add⟩ => 2 | .inl ⟨2, .mul⟩ => 3 | .inr ⟨_, r⟩ => r.elim
  invFun
    | 0 => .inl ⟨0, semiringFunc.zero⟩ | 1 => .inl ⟨0, semiringFunc.one⟩
    | 2 => .inl ⟨2, semiringFunc.add⟩ | 3 => .inl ⟨2, semiringFunc.mul⟩
  left_inv
    | .inl ⟨0, .zero⟩ => rfl | .inl ⟨0, .one⟩ => rfl
    | .inl ⟨2, .add⟩ => rfl | .inl ⟨2, .mul⟩ => rfl | .inr ⟨_, r⟩ => r.elim
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

/-- Evaluation of `semiringSymbolsEquiv` on function symbols of `Language.semiring`. -/
@[simp, grind =] theorem semiringSymbolsEquiv_apply_inl {n : ℕ} (f : semiringFunc n) :
    semiringSymbolsEquiv (.inl ⟨n, f⟩) =
      match n, f with | 0, .zero => 0 | 0, .one => 1 | 2, .add => 2 | 2, .mul => 3 := by
  cases f <;> rfl

/-- Finite enumeration of the symbol set of `Language.semiring`. -/
instance instFintypeSemiringSymbols : Fintype Language.semiring.Symbols :=
  Fintype.ofEquiv (Fin 4) semiringSymbolsEquiv.symm

/-- The `Fintype.card` of `Language.semiring.Symbols` is `4`. -/
@[simp, grind =] theorem fintypeCard_semiring_symbols :
    Fintype.card Language.semiring.Symbols = 4 := by
  rw [Fintype.card_congr semiringSymbolsEquiv, Fintype.card_fin]

/-- The symbol cardinality of `Language.semiring` is `4`. -/
@[simp, grind =] theorem card_semiring : Language.semiring.card = 4 := by
  simp [Language.card, fintypeCard_semiring_symbols]

/-- Explicit bijection between the symbols of `Language.arithmetic` and `Fin 5`. -/
def arithmeticSymbolsEquiv : Language.arithmetic.Symbols ≃ Fin 5 where
  toFun
    | .inl ⟨0, .inl .zero⟩ => 0 | .inl ⟨0, .inl .one⟩ => 1
    | .inl ⟨2, .inl .add⟩ => 2 | .inl ⟨2, .inl .mul⟩ => 3
    | .inl ⟨_, .inr f⟩ => f.elim | .inr ⟨_, .inl r⟩ => r.elim | .inr ⟨2, .inr .le⟩ => 4
  invFun
    | 0 => .inl ⟨0, .inl semiringFunc.zero⟩ | 1 => .inl ⟨0, .inl semiringFunc.one⟩
    | 2 => .inl ⟨2, .inl semiringFunc.add⟩ | 3 => .inl ⟨2, .inl semiringFunc.mul⟩
    | 4 => .inr ⟨2, .inr Language.orderRel.le⟩
  left_inv
    | .inl ⟨0, .inl .zero⟩ => rfl | .inl ⟨0, .inl .one⟩ => rfl
    | .inl ⟨2, .inl .add⟩ => rfl | .inl ⟨2, .inl .mul⟩ => rfl
    | .inl ⟨_, .inr f⟩ => f.elim | .inr ⟨_, .inl r⟩ => r.elim | .inr ⟨2, .inr .le⟩ => rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl

/-- `arithmeticSymbolsEquiv` maps the binary order relation symbol `≤` to `4 : Fin 5`. -/
@[simp, grind =] theorem arithmeticSymbolsEquiv_le :
    arithmeticSymbolsEquiv (.inr ⟨2, .inr Language.orderRel.le⟩) = 4 := rfl

/-- Finite enumeration of the symbol set of `Language.arithmetic`. -/
instance instFintypeArithmeticSymbols : Fintype Language.arithmetic.Symbols :=
  Fintype.ofEquiv (Fin 5) arithmeticSymbolsEquiv.symm

/-- The `Fintype.card` of `Language.arithmetic.Symbols` is `5`. -/
@[simp, grind =] theorem fintypeCard_arithmetic_symbols :
    Fintype.card Language.arithmetic.Symbols = 5 := by
  rw [Fintype.card_congr arithmeticSymbolsEquiv, Fintype.card_fin]

/-- The symbol cardinality of `Language.arithmetic` is `5`. -/
@[simp, grind =] theorem card_arithmetic : Language.arithmetic.card = 5 := by
  simp [Language.card, fintypeCard_arithmetic_symbols]

/-- Canonical language homomorphism from Presburger arithmetic `(0, 1, +)` into the language of
semirings `(0, 1, +, *)`. -/
def presburgerToSemiringLHom : Language.presburger →ᴸ Language.semiring where
  onFunction {_} | .zero => semiringFunc.zero | .one => semiringFunc.one | .add => semiringFunc.add
  onRelation {_} r := r.elim

/-- Definitional equation unfolding `presburgerToSemiringLHom`. -/
lemma presburgerToSemiringLHom_def : presburgerToSemiringLHom =
    { onFunction := fun {_} f ↦ match f with
        | .zero => semiringFunc.zero | .one => semiringFunc.one | .add => semiringFunc.add
      onRelation := fun {_} r ↦ r.elim } := rfl

/-- Action of `presburgerToSemiringLHom` on the constant symbol `0`. -/
@[simp, grind =] theorem presburgerToSemiringLHom_onFunction_zero :
    presburgerToSemiringLHom.onFunction presburgerFunc.zero = semiringFunc.zero := rfl

/-- Action of `presburgerToSemiringLHom` on the constant symbol `1`. -/
@[simp, grind =] theorem presburgerToSemiringLHom_onFunction_one :
    presburgerToSemiringLHom.onFunction presburgerFunc.one = semiringFunc.one := rfl

/-- Action of `presburgerToSemiringLHom` on the binary addition symbol `+`. -/
@[simp, grind =] theorem presburgerToSemiringLHom_onFunction_add :
    presburgerToSemiringLHom.onFunction presburgerFunc.add = semiringFunc.add := rfl

/-- `presburgerToSemiringLHom` is injective on function and relation symbols. -/
theorem presburgerToSemiringLHom_injective : presburgerToSemiringLHom.Injective where
  onFunction {_} f₁ f₂ h := by cases f₁ <;> cases f₂ <;> cases h <;> rfl
  onRelation {_} r₁ := r₁.elim

/-- Canonical language homomorphism from the language of semirings `(0, 1, +, *)` into the
language of rings `(+, *, -, 0, 1)`. -/
def semiringToRingLHom : Language.semiring →ᴸ Language.ring where
  onFunction {_}
    | .zero => ringFunc.zero | .one => ringFunc.one | .add => ringFunc.add | .mul => ringFunc.mul
  onRelation {_} r := r.elim

/-- Definitional equation unfolding `semiringToRingLHom`. -/
lemma semiringToRingLHom_def : semiringToRingLHom =
    { onFunction := fun {_} f ↦ match f with
        | .zero => ringFunc.zero | .one => ringFunc.one
        | .add => ringFunc.add | .mul => ringFunc.mul
      onRelation := fun {_} r ↦ r.elim } := rfl

/-- Action of `semiringToRingLHom` on the constant symbol `0`. -/
@[simp, grind =] theorem semiringToRingLHom_onFunction_zero :
    semiringToRingLHom.onFunction semiringFunc.zero = ringFunc.zero := rfl

/-- Action of `semiringToRingLHom` on the constant symbol `1`. -/
@[simp, grind =] theorem semiringToRingLHom_onFunction_one :
    semiringToRingLHom.onFunction semiringFunc.one = ringFunc.one := rfl

/-- Action of `semiringToRingLHom` on the binary addition symbol `+`. -/
@[simp, grind =] theorem semiringToRingLHom_onFunction_add :
    semiringToRingLHom.onFunction semiringFunc.add = ringFunc.add := rfl

/-- Action of `semiringToRingLHom` on the binary multiplication symbol `*`. -/
@[simp, grind =] theorem semiringToRingLHom_onFunction_mul :
    semiringToRingLHom.onFunction semiringFunc.mul = ringFunc.mul := rfl

/-- `semiringToRingLHom` is injective on function and relation symbols. -/
theorem semiringToRingLHom_injective : semiringToRingLHom.Injective where
  onFunction {_} f₁ f₂ h := by cases f₁ <;> cases f₂ <;> cases h <;> rfl
  onRelation {_} r₁ := r₁.elim

/-- Canonical language homomorphism embedding `Language.semiring` into `Language.arithmetic` as the
left summand. -/
def semiringToArithmeticLHom : Language.semiring →ᴸ Language.arithmetic := LHom.sumInl

/-- Definitional equation unfolding `semiringToArithmeticLHom`. -/
lemma semiringToArithmeticLHom_def :
    semiringToArithmeticLHom = (LHom.sumInl : Language.semiring →ᴸ Language.arithmetic) := rfl

/-- Action of `semiringToArithmeticLHom` on function symbols of `Language.semiring`. -/
@[simp, grind =] theorem semiringToArithmeticLHom_onFunction {n : ℕ}
    (f : Language.semiring.Functions n) : semiringToArithmeticLHom.onFunction f = Sum.inl f := rfl

/-- Action of `semiringToArithmeticLHom` on relation symbols of `Language.semiring`. -/
@[simp, grind =] theorem semiringToArithmeticLHom_onRelation {n : ℕ}
    (r : Language.semiring.Relations n) : semiringToArithmeticLHom.onRelation r = Sum.inl r := rfl

/-- `semiringToArithmeticLHom` is injective on function and relation symbols. -/
theorem semiringToArithmeticLHom_injective : semiringToArithmeticLHom.Injective :=
  LHom.sumInl_injective

/-- Canonical language homomorphism from Presburger arithmetic `(0, 1, +)` into ordered arithmetic
`(0, 1, +, *, ≤)`. -/
def presburgerToArithmeticLHom : Language.presburger →ᴸ Language.arithmetic :=
  semiringToArithmeticLHom.comp presburgerToSemiringLHom

/-- Definitional equation unfolding `presburgerToArithmeticLHom`. -/
lemma presburgerToArithmeticLHom_def :
    presburgerToArithmeticLHom = semiringToArithmeticLHom.comp presburgerToSemiringLHom := rfl

/-- `presburgerToArithmeticLHom` factors through `presburgerToSemiringLHom` and
`semiringToArithmeticLHom`. -/
@[simp, grind =] theorem semiringToArithmeticLHom_comp_presburgerToSemiringLHom :
    semiringToArithmeticLHom.comp presburgerToSemiringLHom = presburgerToArithmeticLHom := rfl

/-- Action of `presburgerToArithmeticLHom` on the constant symbol `0`. -/
@[simp, grind =] theorem presburgerToArithmeticLHom_onFunction_zero :
    presburgerToArithmeticLHom.onFunction presburgerFunc.zero = Sum.inl semiringFunc.zero := rfl

/-- Action of `presburgerToArithmeticLHom` on the constant symbol `1`. -/
@[simp, grind =] theorem presburgerToArithmeticLHom_onFunction_one :
    presburgerToArithmeticLHom.onFunction presburgerFunc.one = Sum.inl semiringFunc.one := rfl

/-- Action of `presburgerToArithmeticLHom` on the binary addition symbol `+`. -/
@[simp, grind =] theorem presburgerToArithmeticLHom_onFunction_add :
    presburgerToArithmeticLHom.onFunction presburgerFunc.add = Sum.inl semiringFunc.add := rfl

/-- `presburgerToArithmeticLHom` is injective on function and relation symbols. -/
theorem presburgerToArithmeticLHom_injective : presburgerToArithmeticLHom.Injective where
  onFunction {_} _ _ h := presburgerToSemiringLHom_injective.onFunction (Sum.inl_injective h)
  onRelation {_} r₁ := r₁.elim

/-- Canonical language homomorphism from ordered arithmetic `(0, 1, +, *, ≤)` into the language of
ordered rings `Language.ring.sum Language.order`. -/
def arithmeticToOrderedRingLHom : Language.arithmetic →ᴸ Language.ring.sum Language.order :=
  semiringToRingLHom.sumMap (LHom.id Language.order)

/-- Definitional equation unfolding `arithmeticToOrderedRingLHom`. -/
lemma arithmeticToOrderedRingLHom_def :
    arithmeticToOrderedRingLHom = semiringToRingLHom.sumMap (LHom.id Language.order) := rfl

/-- Action of `arithmeticToOrderedRingLHom` on left-summand semiring function symbols. -/
@[simp, grind =] theorem arithmeticToOrderedRingLHom_onFunction_inl {n : ℕ}
    (f : Language.semiring.Functions n) : arithmeticToOrderedRingLHom.onFunction (Sum.inl f) =
      Sum.inl (semiringToRingLHom.onFunction f) := rfl

/-- Action of `arithmeticToOrderedRingLHom` on right-summand order relation symbols. -/
@[simp, grind =] theorem arithmeticToOrderedRingLHom_onRelation_inr {n : ℕ}
    (r : Language.order.Relations n) :
    arithmeticToOrderedRingLHom.onRelation (Sum.inr r) = Sum.inr r := rfl

/-- `arithmeticToOrderedRingLHom` maps `leSymb` of `Language.arithmetic` to `leSymb` of
`Language.ring.sum Language.order`. -/
@[simp, grind =] theorem arithmeticToOrderedRingLHom_onRelation_leSymb :
    arithmeticToOrderedRingLHom.onRelation (leSymb : Language.arithmetic.Relations 2) =
      (leSymb : (Language.ring.sum Language.order).Relations 2) := rfl

/-- Composing `semiringToArithmeticLHom` with `arithmeticToOrderedRingLHom` equals composing
`semiringToRingLHom` with the left inclusion into `Language.ring.sum Language.order`. -/
@[simp, grind =] theorem arithmeticToOrderedRingLHom_comp_semiringToArithmeticLHom :
    arithmeticToOrderedRingLHom.comp semiringToArithmeticLHom =
      (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).comp semiringToRingLHom :=
  LHom.sumMap_comp_inl _ _

/-- Composing the canonical order inclusion `orderLHom Language.arithmetic` with
`arithmeticToOrderedRingLHom` yields `orderLHom (Language.ring.sum Language.order)`. -/
@[simp, grind =] theorem arithmeticToOrderedRingLHom_comp_orderLHom :
    arithmeticToOrderedRingLHom.comp (orderLHom Language.arithmetic) =
      orderLHom (Language.ring.sum Language.order) := by
  ext _ x; · exact x.elim
  · cases x; rfl

/-- `arithmeticToOrderedRingLHom` is injective on function and relation symbols. -/
theorem arithmeticToOrderedRingLHom_injective : arithmeticToOrderedRingLHom.Injective where
  onFunction {_} f₁ f₂ h := by
    rcases f₁ with f₁ | f₁
    · rcases f₂ with f₂ | f₂
      · exact congrArg Sum.inl (semiringToRingLHom_injective.onFunction (Sum.inl_injective h))
      · exact f₂.elim
    · exact f₁.elim
  onRelation {_} r₁ r₂ h := by
    rcases r₁ with r₁ | r₁; · exact r₁.elim
    · rcases r₂ with r₂ | r₂; · exact r₂.elim
      · exact congrArg Sum.inr (Sum.inr_injective h)

end Language

export Language (card_semiring card_arithmetic)

namespace Semiring

open semiringFunc Language Language.Structure

/-- `semiringFunc.zero` typed in `Language.semiring.Functions 0`. -/
abbrev zeroFunc : Language.semiring.Functions 0 := zero

/-- `semiringFunc.one` typed in `Language.semiring.Functions 0`. -/
abbrev oneFunc : Language.semiring.Functions 0 := one

/-- `semiringFunc.add` typed in `Language.semiring.Functions 2`. -/
abbrev addFunc : Language.semiring.Functions 2 := add

/-- `semiringFunc.mul` typed in `Language.semiring.Functions 2`. -/
abbrev mulFunc : Language.semiring.Functions 2 := mul

section TermAlgebra
variable {α β : Type*}

/-- Canonical `0` term in `Language.semiring.Term α`. -/
instance instZeroTerm : Zero (Language.semiring.Term α) := ⟨Constants.term zeroFunc⟩

/-- Definitional equation for the zero term in `Language.semiring.Term α`. -/
theorem zero_def : (0 : Language.semiring.Term α) = Constants.term zeroFunc := rfl

/-- Canonical `1` term in `Language.semiring.Term α`. -/
instance instOneTerm : One (Language.semiring.Term α) := ⟨Constants.term oneFunc⟩

/-- Definitional equation for the unit term in `Language.semiring.Term α`. -/
theorem one_def : (1 : Language.semiring.Term α) = Constants.term oneFunc := rfl

/-- Canonical addition of terms in `Language.semiring.Term α`. -/
instance instAddTerm : Add (Language.semiring.Term α) := ⟨addFunc.apply₂⟩

/-- Definitional equation for addition of `Language.semiring`-terms. -/
theorem add_def (t₁ t₂ : Language.semiring.Term α) : t₁ + t₂ = addFunc.apply₂ t₁ t₂ := rfl

/-- Canonical multiplication of terms in `Language.semiring.Term α`. -/
instance instMulTerm : Mul (Language.semiring.Term α) := ⟨mulFunc.apply₂⟩

/-- Definitional equation for multiplication of `Language.semiring`-terms. -/
theorem mul_def (t₁ t₂ : Language.semiring.Term α) : t₁ * t₂ = mulFunc.apply₂ t₁ t₂ := rfl

/-- Canonical unary numeral cast `ℕ → Language.semiring.Term α`. -/
instance instNatCastTerm : NatCast (Language.semiring.Term α) := ⟨Nat.unaryCast⟩

/-- Definitional equation for natural-number numeral casts in `Language.semiring.Term α`. -/
theorem natCast_def (n : ℕ) : (n : Language.semiring.Term α) = Nat.unaryCast n := rfl

/-- The numeral cast of `0` in `Language.semiring.Term α` is `0`. -/
@[simp, norm_cast, grind =] theorem natCast_zero : ((0 : ℕ) : Language.semiring.Term α) = 0 := rfl

/-- The numeral cast of `n + 1` in `Language.semiring.Term α` is `(n : Term α) + 1`. -/
@[simp, norm_cast, grind =] theorem natCast_succ (n : ℕ) :
    ((n + 1 : ℕ) : Language.semiring.Term α) = (n : Language.semiring.Term α) + 1 := rfl

/-- Canonical natural-number power operation on `Language.semiring.Term α`. -/
instance instPowTerm : Pow (Language.semiring.Term α) ℕ := ⟨fun t n ↦ npowRec n t⟩

/-- Definitional equation for natural-number powers of `Language.semiring`-terms. -/
theorem pow_def (t : Language.semiring.Term α) (n : ℕ) : t ^ n = npowRec n t := rfl

/-- Raising a `Language.semiring`-term to the power `0` yields `1`. -/
@[simp, grind =] theorem pow_zero (t : Language.semiring.Term α) : t ^ (0 : ℕ) = 1 := rfl

/-- Recursive step for natural-number powers of `Language.semiring`-terms. -/
@[simp, grind =] theorem pow_succ (t : Language.semiring.Term α) (n : ℕ) :
    t ^ (n + 1) = t ^ n * t := rfl

/-- Summation of a family of `Language.semiring`-terms over a finite set `s`. -/
noncomputable def sum (s : Finset β) (f : β → Language.semiring.Term α) :
    Language.semiring.Term α := (s.toList.map f).sum

/-- Definitional equation unfolding `Semiring.sum`. -/
lemma sum_def (s : Finset β) (f : β → Language.semiring.Term α) :
    sum s f = (s.toList.map f).sum := rfl

/-- The empty finite sum of `Language.semiring`-terms is `0`. -/
@[simp, grind =] theorem sum_empty (f : β → Language.semiring.Term α) :
    sum (∅ : Finset β) f = 0 := by simp [sum]

/-- Product of a family of `Language.semiring`-terms over a finite set `s`. -/
noncomputable def prod (s : Finset β) (f : β → Language.semiring.Term α) :
    Language.semiring.Term α := (s.toList.map f).prod

/-- Definitional equation unfolding `Semiring.prod`. -/
lemma prod_def (s : Finset β) (f : β → Language.semiring.Term α) :
    prod s f = (s.toList.map f).prod := rfl

/-- The empty finite product of `Language.semiring`-terms is `1`. -/
@[simp, grind =] theorem prod_empty (f : β → Language.semiring.Term α) :
    prod (∅ : Finset β) f = 1 := by simp [prod]

/-- Recursive compilation of a `Language.semiring`-term in variables `α` into a multivariate
polynomial over `ℕ`. -/
noncomputable def toMvPolynomial : Language.semiring.Term α → MvPolynomial α ℕ
  | .var a => MvPolynomial.X a | .func .zero _ => 0 | .func .one _ => 1
  | .func .add ts => toMvPolynomial (ts 0) + toMvPolynomial (ts 1)
  | .func .mul ts => toMvPolynomial (ts 0) * toMvPolynomial (ts 1)

/-- `toMvPolynomial` maps a variable term `a` to the indeterminate `MvPolynomial.X a`. -/
@[simp, grind =] theorem toMvPolynomial_var (a : α) :
    toMvPolynomial (.var a : Language.semiring.Term α) = MvPolynomial.X a := rfl

/-- `toMvPolynomial` maps the nullary `.zero` function term to `0`. -/
@[simp, grind =] theorem toMvPolynomial_func_zero (ts : Fin 0 → Language.semiring.Term α) :
    toMvPolynomial (.func .zero ts) = 0 := rfl

/-- `toMvPolynomial` maps the nullary `.one` function term to `1`. -/
@[simp, grind =] theorem toMvPolynomial_func_one (ts : Fin 0 → Language.semiring.Term α) :
    toMvPolynomial (.func .one ts) = 1 := rfl

/-- `toMvPolynomial` maps a binary `.add` function term to the sum of compiled arguments. -/
@[simp, grind =] theorem toMvPolynomial_func_add (ts : Fin 2 → Language.semiring.Term α) :
    toMvPolynomial (.func .add ts) = toMvPolynomial (ts 0) + toMvPolynomial (ts 1) := rfl

/-- `toMvPolynomial` maps a binary `.mul` function term to the product of compiled arguments. -/
@[simp, grind =] theorem toMvPolynomial_func_mul (ts : Fin 2 → Language.semiring.Term α) :
    toMvPolynomial (.func .mul ts) = toMvPolynomial (ts 0) * toMvPolynomial (ts 1) := rfl

/-- `toMvPolynomial` sends the zero term `0` to `0`. -/
@[simp, grind =] theorem toMvPolynomial_zero :
    toMvPolynomial (0 : Language.semiring.Term α) = 0 := rfl

/-- `toMvPolynomial` sends the unit term `1` to `1`. -/
@[simp, grind =] theorem toMvPolynomial_one :
    toMvPolynomial (1 : Language.semiring.Term α) = 1 := rfl

/-- `toMvPolynomial` preserves addition of terms. -/
@[simp, grind =] theorem toMvPolynomial_add (t₁ t₂ : Language.semiring.Term α) :
    toMvPolynomial (t₁ + t₂) = toMvPolynomial t₁ + toMvPolynomial t₂ := rfl

/-- `toMvPolynomial` preserves multiplication of terms. -/
@[simp, grind =] theorem toMvPolynomial_mul (t₁ t₂ : Language.semiring.Term α) :
    toMvPolynomial (t₁ * t₂) = toMvPolynomial t₁ * toMvPolynomial t₂ := rfl

/-- `toMvPolynomial` preserves natural-number numeral casts. -/
@[simp, grind =] theorem toMvPolynomial_natCast (n : ℕ) :
    toMvPolynomial (n : Language.semiring.Term α) = (n : MvPolynomial α ℕ) := by
  induction n with | zero => simp | succ n ih => simp [ih]

/-- `toMvPolynomial` preserves natural-number powers of terms. -/
@[simp, grind =] theorem toMvPolynomial_pow (t : Language.semiring.Term α) (n : ℕ) :
    toMvPolynomial (t ^ n) = toMvPolynomial t ^ n := by
  induction n with | zero => simp | succ n ih => simp [ih, _root_.pow_succ]

/-- `toMvPolynomial` maps finite term sums `Semiring.sum` to `Finset.sum`. -/
@[simp, grind =] theorem toMvPolynomial_sum (s : Finset β) (f : β → Language.semiring.Term α) :
    toMvPolynomial (sum s f) = ∑ i ∈ s, toMvPolynomial (f i) := by
  classical
  simp only [sum]; conv => rhs; rw [← s.toList_toFinset, List.sum_toFinset _ s.nodup_toList]
  generalize s.toList = l; induction l with | nil => rfl | cons _ _ ih => simp [ih]

/-- `toMvPolynomial` maps finite term products `Semiring.prod` to `Finset.prod`. -/
@[simp, grind =] theorem toMvPolynomial_prod (s : Finset β) (f : β → Language.semiring.Term α) :
    toMvPolynomial (prod s f) = ∏ i ∈ s, toMvPolynomial (f i) := by
  classical
  simp only [prod]; conv => rhs; rw [← s.toList_toFinset, List.prod_toFinset _ s.nodup_toList]
  generalize s.toList = l; induction l with | nil => rfl | cons _ _ ih => simp [ih]

/-- Compiling a relabeled `Language.semiring`-term agrees with `MvPolynomial.rename`. -/
theorem toMvPolynomial_relabel (t : Language.semiring.Term α) (g : α → β) :
    toMvPolynomial (t.relabel g) = MvPolynomial.rename g (toMvPolynomial t) := by
  induction t with
  | var a => simp [Term.relabel]
  | func f _ ih => cases f <;> simp [Term.relabel, ih]

/-- Explicit right-inverse lifting of a multivariate polynomial `p : MvPolynomial α ℕ` to a
`Language.semiring`-term by summing monomial products over `p.support`. -/
noncomputable def ofMvPolynomial (p : MvPolynomial α ℕ) : Language.semiring.Term α :=
  sum p.support fun m ↦
    (p.coeff m : Language.semiring.Term α) * prod m.support fun a ↦ (Term.var a) ^ (m a)

/-- Definitional equation unfolding `Semiring.ofMvPolynomial`. -/
lemma ofMvPolynomial_def (p : MvPolynomial α ℕ) :
    ofMvPolynomial p = sum p.support fun m ↦
      (p.coeff m : Language.semiring.Term α) * prod m.support fun a ↦ (Term.var a) ^ (m a) := rfl

/-- Compiling `ofMvPolynomial p` recovers `p` identically. -/
@[simp, grind =] theorem toMvPolynomial_ofMvPolynomial (p : MvPolynomial α ℕ) :
    toMvPolynomial (ofMvPolynomial p) = p := by
  simp only [ofMvPolynomial, toMvPolynomial_sum, toMvPolynomial_mul, toMvPolynomial_natCast,
    toMvPolynomial_prod, toMvPolynomial_pow, toMvPolynomial_var]
  conv_rhs => rw [MvPolynomial.as_sum p]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.monomial_eq, ← MvPolynomial.C_eq_natCast, Nat.cast_id, Finsupp.prod]

/-- Every multivariate polynomial over `ℕ` is compiled from a `Language.semiring`-term. -/
theorem toMvPolynomial_surjective :
    Function.Surjective (toMvPolynomial : Language.semiring.Term α → MvPolynomial α ℕ) :=
  fun p ↦ ⟨ofMvPolynomial p, toMvPolynomial_ofMvPolynomial p⟩
end TermAlgebra

/-- A type `R` equipped with `(0, 1, +, *)` is a `CompatibleSemiring` when its
`Language.semiring.Structure` interprets the four function symbols as `(0, 1, +, *)`. -/
class CompatibleSemiring (R : Type*) [Zero R] [One R] [Add R] [Mul R]
    extends Language.semiring.Structure R where
  /-- Interpretation of `zeroFunc` agrees with `0`. -/
  funMap_zero : ∀ x, funMap (zeroFunc : Language.semiring.Constants) x = 0
  /-- Interpretation of `oneFunc` agrees with `1`. -/
  funMap_one : ∀ x, funMap (oneFunc : Language.semiring.Constants) x = 1
  /-- Interpretation of `addFunc` agrees with `+`. -/
  funMap_add : ∀ x, funMap addFunc x = x 0 + x 1
  /-- Interpretation of `mulFunc` agrees with `*`. -/
  funMap_mul : ∀ x, funMap mulFunc x = x 0 * x 1

export CompatibleSemiring (funMap_zero funMap_one funMap_add funMap_mul)
attribute [simp] funMap_zero funMap_one funMap_add funMap_mul

/-- Canonical `CompatibleSemiring` structure induced by ambient `(0, 1, +, *)` instances on `R`. -/
@[instance_reducible]
def compatibleSemiringOfSemiring (R : Type*) [Zero R] [One R] [Add R] [Mul R] :
    CompatibleSemiring R where
  funMap {_}
    | .zero => fun _ ↦ 0 | .one => fun _ ↦ 1
    | .add => fun x ↦ x 0 + x 1 | .mul => fun x ↦ x 0 * x 1
  funMap_zero _ := rfl; funMap_one _ := rfl; funMap_add _ := rfl; funMap_mul _ := rfl

/-- The natural numbers `ℕ` carry the canonical `CompatibleSemiring` instance. -/
instance instCompatibleSemiringNat : CompatibleSemiring ℕ := compatibleSemiringOfSemiring ℕ

section Extractors
variable (M : Type*) [Language.semiring.Structure M]
/-- Extracts a `Zero` instance from an abstract `Language.semiring.Structure`. -/
@[instance_reducible] def zeroOfStructure : Zero M := ⟨funMap zeroFunc ![]⟩

/-- Extracts a `One` instance from an abstract `Language.semiring.Structure`. -/
@[instance_reducible] def oneOfStructure : One M := ⟨funMap oneFunc ![]⟩

/-- Extracts an `Add` instance from an abstract `Language.semiring.Structure`. -/
@[instance_reducible] def addOfStructure : Add M := ⟨fun x y ↦ funMap addFunc ![x, y]⟩

/-- Extracts a `Mul` instance from an abstract `Language.semiring.Structure`. -/
@[instance_reducible] def mulOfStructure : Mul M := ⟨fun x y ↦ funMap mulFunc ![x, y]⟩

/-- Definitional characterization of `0` in `zeroOfStructure M`. -/
theorem zeroOfStructure_zero : @Zero.zero M (zeroOfStructure M) = funMap zeroFunc ![] := rfl

/-- Definitional characterization of `1` in `oneOfStructure M`. -/
theorem oneOfStructure_one : @One.one M (oneOfStructure M) = funMap oneFunc ![] := rfl

/-- Definitional characterization of `+` in `addOfStructure M`. -/
theorem addOfStructure_add (x y : M) : @Add.add M (addOfStructure M) x y =
    funMap addFunc ![x, y] := rfl

/-- Definitional characterization of `*` in `mulOfStructure M`. -/
theorem mulOfStructure_mul (x y : M) : @Mul.mul M (mulOfStructure M) x y =
    funMap mulFunc ![x, y] := rfl

attribute [local instance] zeroOfStructure oneOfStructure addOfStructure mulOfStructure in
/-- Equips an abstract `Language.semiring.Structure` with `CompatibleSemiring` relative to its
extracted `(0, 1, +, *)` operations. -/
@[instance_reducible]
def compatibleSemiringOfStructure : CompatibleSemiring M where
  funMap_zero := by simp only [Fin.forall_fin_zero_pi]; rfl
  funMap_one := by simp only [Fin.forall_fin_zero_pi]; rfl
  funMap_add := by
    simp only [Fin.forall_fin_succ_pi, Fin.cons_zero, Fin.forall_fin_zero_pi]; intros; rfl
  funMap_mul := by
    simp only [Fin.forall_fin_succ_pi, Fin.cons_zero, Fin.forall_fin_zero_pi]; intros; rfl
end Extractors

section Realize
variable {α β R : Type*}
section Operations
variable [Zero R] [One R] [Add R] [Mul R] [CompatibleSemiring R]
/-- Realization of the zero term `0` in a compatible semiring structure. -/
@[simp, grind =] theorem realize_zero (v : α → R) :
    Term.realize v (0 : Language.semiring.Term α) = 0 := by simp [zero_def, constantMap]

/-- Realization of the unit term `1` in a compatible semiring structure. -/
@[simp, grind =] theorem realize_one (v : α → R) :
    Term.realize v (1 : Language.semiring.Term α) = 1 := by simp [one_def, constantMap]

/-- Realization of a sum of `Language.semiring`-terms in a compatible semiring structure. -/
@[simp, grind =] theorem realize_add (t₁ t₂ : Language.semiring.Term α) (v : α → R) :
    Term.realize v (t₁ + t₂) = Term.realize v t₁ + Term.realize v t₂ := by simp [add_def]

/-- Realization of a product of `Language.semiring`-terms in a compatible semiring structure. -/
@[simp, grind =] theorem realize_mul (t₁ t₂ : Language.semiring.Term α) (v : α → R) :
    Term.realize v (t₁ * t₂) = Term.realize v t₁ * Term.realize v t₂ := by simp [mul_def]
end Operations
/-- Realization of a natural-number numeral term in a compatible `AddMonoidWithOne` structure. -/
@[simp, grind =] theorem realize_natCast [AddMonoidWithOne R] [Mul R] [CompatibleSemiring R]
    (n : ℕ) (v : α → R) : Term.realize v (n : Language.semiring.Term α) = (n : R) := by
  induction n with | zero => simp | succ n ih => simp [ih]

/-- Realization of a natural-number power of a `Language.semiring`-term in a compatible semiring. -/
@[simp, grind =] theorem realize_pow [Semiring R] [CompatibleSemiring R]
    (t : Language.semiring.Term α) (n : ℕ) (v : α → R) :
    Term.realize v (t ^ n) = Term.realize v t ^ n := by
  induction n with | zero => simp | succ n ih => simp [ih, _root_.pow_succ]

/-- Realization of a finite sum `Semiring.sum` of terms in a compatible `AddCommMonoid`. -/
@[simp, grind =] theorem realize_sum [AddCommMonoid R] [One R] [Mul R] [CompatibleSemiring R]
    (s : Finset β) (f : β → Language.semiring.Term α) (v : α → R) :
    Term.realize v (sum s f) = ∑ i ∈ s, Term.realize v (f i) := by
  classical
  simp only [sum]; conv => rhs; rw [← s.toList_toFinset, List.sum_toFinset _ s.nodup_toList]
  generalize s.toList = l; induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Realization of a finite product `Semiring.prod` of terms in a compatible `CommMonoid`. -/
@[simp, grind =] theorem realize_prod [Zero R] [Add R] [CommMonoid R] [CompatibleSemiring R]
    (s : Finset β) (f : β → Language.semiring.Term α) (v : α → R) :
    Term.realize v (prod s f) = ∏ i ∈ s, Term.realize v (f i) := by
  classical
  simp only [prod]; conv => rhs; rw [← s.toList_toFinset, List.prod_toFinset _ s.nodup_toList]
  generalize s.toList = l; induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- In any compatible commutative semiring `R`, realizing a `Language.semiring`-term agrees with
evaluating its compiled polynomial `toMvPolynomial` via `MvPolynomial.aeval`. -/
@[simp, grind =] theorem realize_eq_aeval_toMvPolynomial [CommSemiring R] [CompatibleSemiring R]
    (t : Language.semiring.Term α) (v : α → R) :
    Term.realize v t = MvPolynomial.aeval v (toMvPolynomial t) := by
  induction t with
  | var a => simp
  | func f ts ih =>
    rw [Term.realize_func]
    cases f with
    | zero => simp [funMap_zero (R := R)] | one => simp [funMap_one (R := R)]
    | add => simp [funMap_add (R := R), ih] | mul => simp [funMap_mul (R := R), ih]
end Realize

/-- First-order `Language.semiring`-isomorphisms between compatible non-associative semirings
correspond bijectively to semiring isomorphisms `R ≃+* S`. -/
def languageEquivEquivRingEquiv {R S : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [CompatibleSemiring R] [CompatibleSemiring S] :
    (R ≃[Language.semiring] S) ≃ (R ≃+* S) where
  toFun f :=
    { f with
      map_mul' := fun x y ↦ by simpa using! f.map_fun mulFunc ![x, y]
      map_add' := fun x y ↦ by simpa using! f.map_fun addFunc ![x, y] }
  invFun f :=
    { f with
      map_fun' := fun {_} fn _ ↦ by cases fn <;> simp
      map_rel' := fun {_} r ↦ r.elim }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Evaluation of `languageEquivEquivRingEquiv e` agrees pointwise with `e`. -/
@[simp, grind =] theorem languageEquivEquivRingEquiv_apply {R S : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [CompatibleSemiring R] [CompatibleSemiring S]
    (e : R ≃[Language.semiring] S) (x : R) : languageEquivEquivRingEquiv e x = e x := rfl

/-- Evaluation of `languageEquivEquivRingEquiv.symm e` agrees pointwise with `e`. -/
@[simp, grind =] theorem languageEquivEquivRingEquiv_symm_apply {R S : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [CompatibleSemiring R] [CompatibleSemiring S]
    (e : R ≃+* S) (x : R) : languageEquivEquivRingEquiv.symm e x = e x := rfl

@[instance_reducible]
private def shiftedZeroSemiringStructure (R : Type*) [One R] [Add R] [Mul R] :
    Language.semiring.Structure R where
  funMap {_}
    | .zero => fun _ ↦ 1 | .one => fun _ ↦ 1
    | .add => fun x ↦ x 0 + x 1 | .mul => fun x ↦ x 0 * x 1

/-- `ℕ` is nontrivial and admits a compatible `Language.semiring.Structure`. -/
theorem exists_compatibleSemiring_nat :
    Nontrivial ℕ ∧ ∃ S : Language.semiring.Structure ℕ,
      ∃ h : CompatibleSemiring ℕ, h.toStructure = S :=
  ⟨inferInstance, (compatibleSemiringOfSemiring ℕ).toStructure,
    compatibleSemiringOfSemiring ℕ, rfl⟩

/-- `ℕ` is nontrivial and admits a `Language.semiring.Structure` that is not compatible with its
standard algebraic operations. -/
theorem exists_not_compatibleSemiring_nat :
    Nontrivial ℕ ∧ ∃ S : Language.semiring.Structure ℕ,
      ¬ ∃ h : CompatibleSemiring ℕ, h.toStructure = S := by
  refine ⟨inferInstance, shiftedZeroSemiringStructure ℕ, ?_⟩
  rintro ⟨h, hS⟩; have hzero := h.funMap_zero ![]; rw [hS] at hzero; exact one_ne_zero hzero

/-- `ℤ` is nontrivial and admits a compatible `Language.semiring.Structure`. -/
theorem exists_compatibleSemiring_int :
    Nontrivial ℤ ∧ ∃ S : Language.semiring.Structure ℤ,
      ∃ h : CompatibleSemiring ℤ, h.toStructure = S :=
  ⟨inferInstance, (compatibleSemiringOfSemiring ℤ).toStructure,
    compatibleSemiringOfSemiring ℤ, rfl⟩

/-- `ℤ` is nontrivial and admits a `Language.semiring.Structure` that is not compatible with its
standard algebraic operations. -/
theorem exists_not_compatibleSemiring_int :
    Nontrivial ℤ ∧ ∃ S : Language.semiring.Structure ℤ,
      ¬ ∃ h : CompatibleSemiring ℤ, h.toStructure = S := by
  refine ⟨inferInstance, shiftedZeroSemiringStructure ℤ, ?_⟩
  rintro ⟨h, hS⟩; have hzero := h.funMap_zero ![]; rw [hS] at hzero; exact one_ne_zero hzero

end Semiring
namespace Arithmetic

open semiringFunc Language Language.Structure

/-- `semiringFunc.zero` viewed as a constant symbol of `Language.arithmetic`. -/
abbrev zeroFunc : Language.arithmetic.Functions 0 := Sum.inl zero

/-- `semiringFunc.one` viewed as a constant symbol of `Language.arithmetic`. -/
abbrev oneFunc : Language.arithmetic.Functions 0 := Sum.inl one

/-- `semiringFunc.add` viewed as a binary function symbol of `Language.arithmetic`. -/
abbrev addFunc : Language.arithmetic.Functions 2 := Sum.inl add

/-- `semiringFunc.mul` viewed as a binary function symbol of `Language.arithmetic`. -/
abbrev mulFunc : Language.arithmetic.Functions 2 := Sum.inl mul

section TermAlgebra
variable {α β : Type*}

/-- Canonical `0` term in `Language.arithmetic.Term α`. -/
instance instZeroTerm : Zero (Language.arithmetic.Term α) := ⟨Constants.term zeroFunc⟩

/-- Definitional equation for the zero term in `Language.arithmetic.Term α`. -/
theorem zero_def : (0 : Language.arithmetic.Term α) = Constants.term zeroFunc := rfl

/-- Canonical `1` term in `Language.arithmetic.Term α`. -/
instance instOneTerm : One (Language.arithmetic.Term α) := ⟨Constants.term oneFunc⟩

/-- Definitional equation for the unit term in `Language.arithmetic.Term α`. -/
theorem one_def : (1 : Language.arithmetic.Term α) = Constants.term oneFunc := rfl

/-- Canonical addition of terms in `Language.arithmetic.Term α`. -/
instance instAddTerm : Add (Language.arithmetic.Term α) := ⟨addFunc.apply₂⟩

/-- Definitional equation for addition of `Language.arithmetic`-terms. -/
theorem add_def (t₁ t₂ : Language.arithmetic.Term α) : t₁ + t₂ = addFunc.apply₂ t₁ t₂ := rfl

/-- Canonical multiplication of terms in `Language.arithmetic.Term α`. -/
instance instMulTerm : Mul (Language.arithmetic.Term α) := ⟨mulFunc.apply₂⟩

/-- Definitional equation for multiplication of `Language.arithmetic`-terms. -/
theorem mul_def (t₁ t₂ : Language.arithmetic.Term α) : t₁ * t₂ = mulFunc.apply₂ t₁ t₂ := rfl

/-- Canonical unary numeral cast `ℕ → Language.arithmetic.Term α`. -/
instance instNatCastTerm : NatCast (Language.arithmetic.Term α) := ⟨Nat.unaryCast⟩

/-- Definitional equation for natural-number numeral casts in `Language.arithmetic.Term α`. -/
theorem natCast_def (n : ℕ) : (n : Language.arithmetic.Term α) = Nat.unaryCast n := rfl

/-- The numeral cast of `0` in `Language.arithmetic.Term α` is `0`. -/
@[simp, norm_cast, grind =] theorem natCast_zero :
    ((0 : ℕ) : Language.arithmetic.Term α) = 0 := rfl

/-- The numeral cast of `n + 1` in `Language.arithmetic.Term α` is `(n : Term α) + 1`. -/
@[simp, norm_cast, grind =] theorem natCast_succ (n : ℕ) :
    ((n + 1 : ℕ) : Language.arithmetic.Term α) = (n : Language.arithmetic.Term α) + 1 := rfl

/-- Canonical natural-number power operation on `Language.arithmetic.Term α`. -/
instance instPowTerm : Pow (Language.arithmetic.Term α) ℕ := ⟨fun t n ↦ npowRec n t⟩

/-- Definitional equation for natural-number powers of `Language.arithmetic`-terms. -/
theorem pow_def (t : Language.arithmetic.Term α) (n : ℕ) : t ^ n = npowRec n t := rfl

/-- Raising a `Language.arithmetic`-term to the power `0` yields `1`. -/
@[simp, grind =] theorem pow_zero (t : Language.arithmetic.Term α) : t ^ (0 : ℕ) = 1 := rfl

/-- Recursive step for natural-number powers of `Language.arithmetic`-terms. -/
@[simp, grind =] theorem pow_succ (t : Language.arithmetic.Term α) (n : ℕ) :
    t ^ (n + 1) = t ^ n * t := rfl

/-- Summation of a family of `Language.arithmetic`-terms over a finite set `s`. -/
noncomputable def sum (s : Finset β) (f : β → Language.arithmetic.Term α) :
    Language.arithmetic.Term α := (s.toList.map f).sum

/-- Definitional equation unfolding `Arithmetic.sum`. -/
lemma sum_def (s : Finset β) (f : β → Language.arithmetic.Term α) :
    sum s f = (s.toList.map f).sum := rfl

/-- The empty finite sum of `Language.arithmetic`-terms is `0`. -/
@[simp, grind =] theorem sum_empty (f : β → Language.arithmetic.Term α) :
    sum (∅ : Finset β) f = 0 := by simp [sum]

/-- Product of a family of `Language.arithmetic`-terms over a finite set `s`. -/
noncomputable def prod (s : Finset β) (f : β → Language.arithmetic.Term α) :
    Language.arithmetic.Term α := (s.toList.map f).prod

/-- Definitional equation unfolding `Arithmetic.prod`. -/
lemma prod_def (s : Finset β) (f : β → Language.arithmetic.Term α) :
    prod s f = (s.toList.map f).prod := rfl

/-- The empty finite product of `Language.arithmetic`-terms is `1`. -/
@[simp, grind =] theorem prod_empty (f : β → Language.arithmetic.Term α) :
    prod (∅ : Finset β) f = 1 := by simp [prod]

/-- `semiringToArithmeticLHom.onTerm` fixes variable terms. -/
@[simp, grind =] theorem semiringToArithmeticLHom_onTerm_var (a : α) :
    semiringToArithmeticLHom.onTerm (.var a : Language.semiring.Term α) = .var a := rfl

/-- `semiringToArithmeticLHom.onTerm` preserves the zero term `0`. -/
@[simp, grind =] theorem semiringToArithmeticLHom_onTerm_zero :
    semiringToArithmeticLHom.onTerm (0 : Language.semiring.Term α) = 0 := by
  simp only [Semiring.zero_def, zero_def, Constants.term, LHom.onTerm,
    semiringToArithmeticLHom_onFunction]
  congr 1; ext i; exact i.elim0

/-- `semiringToArithmeticLHom.onTerm` preserves the unit term `1`. -/
@[simp, grind =] theorem semiringToArithmeticLHom_onTerm_one :
    semiringToArithmeticLHom.onTerm (1 : Language.semiring.Term α) = 1 := by
  simp only [Semiring.one_def, one_def, Constants.term, LHom.onTerm,
    semiringToArithmeticLHom_onFunction]
  congr 1; ext i; exact i.elim0

/-- `semiringToArithmeticLHom.onTerm` preserves term addition `+`. -/
@[simp, grind =] theorem semiringToArithmeticLHom_onTerm_add (t₁ t₂ : Language.semiring.Term α) :
    semiringToArithmeticLHom.onTerm (t₁ + t₂) =
      semiringToArithmeticLHom.onTerm t₁ + semiringToArithmeticLHom.onTerm t₂ := by
  simp only [Semiring.add_def, add_def, Functions.apply₂, LHom.onTerm,
    semiringToArithmeticLHom_onFunction]
  congr 1; ext i; fin_cases i <;> rfl

/-- `semiringToArithmeticLHom.onTerm` preserves term multiplication `*`. -/
@[simp, grind =] theorem semiringToArithmeticLHom_onTerm_mul (t₁ t₂ : Language.semiring.Term α) :
    semiringToArithmeticLHom.onTerm (t₁ * t₂) =
      semiringToArithmeticLHom.onTerm t₁ * semiringToArithmeticLHom.onTerm t₂ := by
  simp only [Semiring.mul_def, mul_def, Functions.apply₂, LHom.onTerm,
    semiringToArithmeticLHom_onFunction]
  congr 1; ext i; fin_cases i <;> rfl

/-- `semiringToArithmeticLHom.onTerm` preserves natural-number numeral casts. -/
@[simp, grind =] theorem semiringToArithmeticLHom_onTerm_natCast (n : ℕ) :
    semiringToArithmeticLHom.onTerm (n : Language.semiring.Term α) = n := by
  induction n with | zero => simp | succ n ih => simp [ih]

/-- `semiringToArithmeticLHom.onTerm` preserves natural-number powers of terms. -/
@[simp, grind =] theorem semiringToArithmeticLHom_onTerm_pow
    (t : Language.semiring.Term α) (n : ℕ) :
    semiringToArithmeticLHom.onTerm (t ^ n) = semiringToArithmeticLHom.onTerm t ^ n := by
  induction n with | zero => simp | succ n ih => simp [ih]

/-- `semiringToArithmeticLHom.onTerm` distributes over finite term sums `Semiring.sum`. -/
@[simp, grind =] theorem semiringToArithmeticLHom_onTerm_sum
    (s : Finset β) (f : β → Language.semiring.Term α) :
    semiringToArithmeticLHom.onTerm (Semiring.sum s f) =
      sum s (fun i ↦ semiringToArithmeticLHom.onTerm (f i)) := by
  simp only [Semiring.sum, sum]; generalize s.toList = l
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- `semiringToArithmeticLHom.onTerm` distributes over finite term products `Semiring.prod`. -/
@[simp, grind =] theorem semiringToArithmeticLHom_onTerm_prod
    (s : Finset β) (f : β → Language.semiring.Term α) :
    semiringToArithmeticLHom.onTerm (Semiring.prod s f) =
      prod s (fun i ↦ semiringToArithmeticLHom.onTerm (f i)) := by
  simp only [Semiring.prod, prod]; generalize s.toList = l
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Recursive compilation of a `Language.arithmetic`-term in variables `α` into a multivariate
polynomial over `ℕ`. -/
noncomputable def toMvPolynomial : Language.arithmetic.Term α → MvPolynomial α ℕ
  | .var a => MvPolynomial.X a | .func (.inl .zero) _ => 0 | .func (.inl .one) _ => 1
  | .func (.inl .add) ts => toMvPolynomial (ts 0) + toMvPolynomial (ts 1)
  | .func (.inl .mul) ts => toMvPolynomial (ts 0) * toMvPolynomial (ts 1)
  | .func (.inr f) _ => f.elim

/-- `toMvPolynomial` maps a variable term `a` to the indeterminate `MvPolynomial.X a`. -/
@[simp, grind =] theorem toMvPolynomial_var (a : α) :
    toMvPolynomial (.var a : Language.arithmetic.Term α) = MvPolynomial.X a := rfl

/-- `toMvPolynomial` maps the nullary `.zero` function term to `0`. -/
@[simp, grind =] theorem toMvPolynomial_func_zero (ts : Fin 0 → Language.arithmetic.Term α) :
    toMvPolynomial (.func (.inl .zero) ts) = 0 := rfl

/-- `toMvPolynomial` maps the nullary `.one` function term to `1`. -/
@[simp, grind =] theorem toMvPolynomial_func_one (ts : Fin 0 → Language.arithmetic.Term α) :
    toMvPolynomial (.func (.inl .one) ts) = 1 := rfl

/-- `toMvPolynomial` maps a binary `.add` function term to the sum of compiled arguments. -/
@[simp, grind =] theorem toMvPolynomial_func_add (ts : Fin 2 → Language.arithmetic.Term α) :
    toMvPolynomial (.func (.inl .add) ts) = toMvPolynomial (ts 0) + toMvPolynomial (ts 1) := rfl

/-- `toMvPolynomial` maps a binary `.mul` function term to the product of compiled arguments. -/
@[simp, grind =] theorem toMvPolynomial_func_mul (ts : Fin 2 → Language.arithmetic.Term α) :
    toMvPolynomial (.func (.inl .mul) ts) = toMvPolynomial (ts 0) * toMvPolynomial (ts 1) := rfl

/-- `toMvPolynomial` sends the zero term `0` to `0`. -/
@[simp, grind =] theorem toMvPolynomial_zero :
    toMvPolynomial (0 : Language.arithmetic.Term α) = 0 := rfl

/-- `toMvPolynomial` sends the unit term `1` to `1`. -/
@[simp, grind =] theorem toMvPolynomial_one :
    toMvPolynomial (1 : Language.arithmetic.Term α) = 1 := rfl

/-- `toMvPolynomial` preserves addition of terms. -/
@[simp, grind =] theorem toMvPolynomial_add (t₁ t₂ : Language.arithmetic.Term α) :
    toMvPolynomial (t₁ + t₂) = toMvPolynomial t₁ + toMvPolynomial t₂ := rfl

/-- `toMvPolynomial` preserves multiplication of terms. -/
@[simp, grind =] theorem toMvPolynomial_mul (t₁ t₂ : Language.arithmetic.Term α) :
    toMvPolynomial (t₁ * t₂) = toMvPolynomial t₁ * toMvPolynomial t₂ := rfl

/-- `toMvPolynomial` preserves natural-number numeral casts. -/
@[simp, grind =] theorem toMvPolynomial_natCast (n : ℕ) :
    toMvPolynomial (n : Language.arithmetic.Term α) = (n : MvPolynomial α ℕ) := by
  induction n with | zero => simp | succ n ih => simp [ih]

/-- `toMvPolynomial` preserves natural-number powers of terms. -/
@[simp, grind =] theorem toMvPolynomial_pow (t : Language.arithmetic.Term α) (n : ℕ) :
    toMvPolynomial (t ^ n) = toMvPolynomial t ^ n := by
  induction n with | zero => simp | succ n ih => simp [ih, _root_.pow_succ]

/-- `toMvPolynomial` maps finite term sums `Arithmetic.sum` to `Finset.sum`. -/
@[simp, grind =] theorem toMvPolynomial_sum (s : Finset β) (f : β → Language.arithmetic.Term α) :
    toMvPolynomial (sum s f) = ∑ i ∈ s, toMvPolynomial (f i) := by
  classical
  simp only [sum]; conv => rhs; rw [← s.toList_toFinset, List.sum_toFinset _ s.nodup_toList]
  generalize s.toList = l; induction l with | nil => rfl | cons _ _ ih => simp [ih]

/-- `toMvPolynomial` maps finite term products `Arithmetic.prod` to `Finset.prod`. -/
@[simp, grind =] theorem toMvPolynomial_prod (s : Finset β) (f : β → Language.arithmetic.Term α) :
    toMvPolynomial (prod s f) = ∏ i ∈ s, toMvPolynomial (f i) := by
  classical
  simp only [prod]; conv => rhs; rw [← s.toList_toFinset, List.prod_toFinset _ s.nodup_toList]
  generalize s.toList = l; induction l with | nil => rfl | cons _ _ ih => simp [ih]

/-- Compiling a `Language.semiring`-term embedded via `semiringToArithmeticLHom` coincides with
`Semiring.toMvPolynomial`. -/
@[simp, grind =] theorem toMvPolynomial_semiringToArithmeticLHom (t : Language.semiring.Term α) :
    toMvPolynomial (semiringToArithmeticLHom.onTerm t) = Semiring.toMvPolynomial t := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    cases f with
    | zero => rfl | one => rfl
    | add =>
      change toMvPolynomial (semiringToArithmeticLHom.onTerm (ts 0)) +
        toMvPolynomial (semiringToArithmeticLHom.onTerm (ts 1)) = _
      rw [ih 0, ih 1]; rfl
    | mul =>
      change toMvPolynomial (semiringToArithmeticLHom.onTerm (ts 0)) *
        toMvPolynomial (semiringToArithmeticLHom.onTerm (ts 1)) = _
      rw [ih 0, ih 1]; rfl

/-- Compiling a relabeled `Language.arithmetic`-term agrees with `MvPolynomial.rename`. -/
theorem toMvPolynomial_relabel (t : Language.arithmetic.Term α) (g : α → β) :
    toMvPolynomial (t.relabel g) = MvPolynomial.rename g (toMvPolynomial t) := by
  induction t with
  | var a => simp [Term.relabel]
  | func f _ ih =>
    rcases f with f | f; · cases f <;> simp [Term.relabel, ih]
    · exact f.elim

/-- Explicit right-inverse lifting of a multivariate polynomial `p : MvPolynomial α ℕ` to a
`Language.arithmetic`-term by summing monomial products over `p.support`. -/
noncomputable def ofMvPolynomial (p : MvPolynomial α ℕ) : Language.arithmetic.Term α :=
  sum p.support fun m ↦
    (p.coeff m : Language.arithmetic.Term α) * prod m.support fun a ↦ (Term.var a) ^ (m a)

/-- Definitional equation unfolding `Arithmetic.ofMvPolynomial`. -/
lemma ofMvPolynomial_def (p : MvPolynomial α ℕ) :
    ofMvPolynomial p = sum p.support fun m ↦
      (p.coeff m : Language.arithmetic.Term α) * prod m.support fun a ↦ (Term.var a) ^ (m a) := rfl

/-- Embedding `Semiring.ofMvPolynomial p` into `Language.arithmetic` yields `ofMvPolynomial p`. -/
@[simp, grind =] theorem semiringToArithmeticLHom_onTerm_ofMvPolynomial (p : MvPolynomial α ℕ) :
    semiringToArithmeticLHom.onTerm (Semiring.ofMvPolynomial p) = ofMvPolynomial p := by
  simp [Semiring.ofMvPolynomial, ofMvPolynomial]

/-- Compiling `ofMvPolynomial p` recovers `p` identically. -/
@[simp, grind =] theorem toMvPolynomial_ofMvPolynomial (p : MvPolynomial α ℕ) :
    toMvPolynomial (ofMvPolynomial p) = p := by
  rw [← semiringToArithmeticLHom_onTerm_ofMvPolynomial, toMvPolynomial_semiringToArithmeticLHom,
    Semiring.toMvPolynomial_ofMvPolynomial]

/-- Every multivariate polynomial over `ℕ` is compiled from a `Language.arithmetic`-term. -/
theorem toMvPolynomial_surjective :
    Function.Surjective (toMvPolynomial : Language.arithmetic.Term α → MvPolynomial α ℕ) :=
  fun p ↦ ⟨ofMvPolynomial p, toMvPolynomial_ofMvPolynomial p⟩
end TermAlgebra

/-- A type `R` equipped with `(0, 1, +, *, ≤)` is a `CompatibleArithmetic` structure when its
`Language.arithmetic.Structure` interprets the four function symbols as `(0, 1, +, *)` and its
distinguished relation symbol `leSymb` as `≤`. -/
class CompatibleArithmetic (R : Type*) [Zero R] [One R] [Add R] [Mul R] [LE R]
    extends Language.arithmetic.Structure R where
  /-- Interpretation of `zeroFunc` agrees with `0`. -/
  funMap_zero : ∀ x, funMap (zeroFunc : Language.arithmetic.Constants) x = 0
  /-- Interpretation of `oneFunc` agrees with `1`. -/
  funMap_one : ∀ x, funMap (oneFunc : Language.arithmetic.Constants) x = 1
  /-- Interpretation of `addFunc` agrees with `+`. -/
  funMap_add : ∀ x, funMap addFunc x = x 0 + x 1
  /-- Interpretation of `mulFunc` agrees with `*`. -/
  funMap_mul : ∀ x, funMap mulFunc x = x 0 * x 1
  /-- Interpretation of `leSymb` agrees with `≤`. -/
  relMap_le : ∀ x, RelMap (leSymb : Language.arithmetic.Relations 2) x ↔ x 0 ≤ x 1

export CompatibleArithmetic (funMap_zero funMap_one funMap_add funMap_mul relMap_le)
attribute [simp] funMap_zero funMap_one funMap_add funMap_mul

/-- Every `CompatibleArithmetic` structure is canonically a `Language.arithmetic.OrderedStructure`
(so `relMap_leSymb` simplifies `RelMap leSymb x` to `x 0 ≤ x 1`). -/
instance instOrderedStructureOfCompatibleArithmetic (R : Type*)
    [Zero R] [One R] [Add R] [Mul R] [LE R] [CompatibleArithmetic R] :
    Language.arithmetic.OrderedStructure R where
  relMap_leSymb := CompatibleArithmetic.relMap_le

/-- Canonical `CompatibleArithmetic` structure induced by ambient `(0, 1, +, *, ≤)` instances on
`R`. -/
@[instance_reducible]
def compatibleArithmeticOf (R : Type*) [Zero R] [One R] [Add R] [Mul R] [LE R] :
    CompatibleArithmetic R where
  funMap {_}
    | .inl .zero => fun _ ↦ 0 | .inl .one => fun _ ↦ 1
    | .inl .add => fun x ↦ x 0 + x 1 | .inl .mul => fun x ↦ x 0 * x 1 | .inr f => f.elim
  RelMap {_} | .inl r => r.elim | .inr .le => fun x ↦ x 0 ≤ x 1
  funMap_zero _ := rfl; funMap_one _ := rfl
  funMap_add _ := rfl; funMap_mul _ := rfl; relMap_le _ := Iff.rfl

/-- The natural numbers `ℕ` carry the canonical `CompatibleArithmetic` instance. -/
instance instCompatibleArithmeticNat : CompatibleArithmetic ℕ := compatibleArithmeticOf ℕ

section Extractors
variable (M : Type*) [Language.arithmetic.Structure M]
/-- Extracts a `Zero` instance from an abstract `Language.arithmetic.Structure`. -/
@[instance_reducible] def zeroOfStructure : Zero M := ⟨funMap zeroFunc ![]⟩

/-- Extracts a `One` instance from an abstract `Language.arithmetic.Structure`. -/
@[instance_reducible] def oneOfStructure : One M := ⟨funMap oneFunc ![]⟩

/-- Extracts an `Add` instance from an abstract `Language.arithmetic.Structure`. -/
@[instance_reducible] def addOfStructure : Add M := ⟨fun x y ↦ funMap addFunc ![x, y]⟩

/-- Extracts a `Mul` instance from an abstract `Language.arithmetic.Structure`. -/
@[instance_reducible] def mulOfStructure : Mul M := ⟨fun x y ↦ funMap mulFunc ![x, y]⟩

/-- Extracts an `LE` instance from an abstract `Language.arithmetic.Structure`. -/
@[instance_reducible] def leOfStructure : LE M := Language.leOfStructure Language.arithmetic M

/-- Equivalence between `@LE.le M (leOfStructure M)` and `RelMap leSymb`. -/
theorem leOfStructure_le_iff (x y : M) : @LE.le M (leOfStructure M) x y ↔
    RelMap (leSymb : Language.arithmetic.Relations 2) ![x, y] := Iff.rfl

attribute [local instance] zeroOfStructure oneOfStructure addOfStructure mulOfStructure
  leOfStructure in
/-- Equips an abstract `Language.arithmetic.Structure` with `CompatibleArithmetic` relative to its
extracted `(0, 1, +, *, ≤)` operations. -/
@[instance_reducible]
def compatibleArithmeticOfStructure : CompatibleArithmetic M where
  funMap_zero := by simp only [Fin.forall_fin_zero_pi]; rfl
  funMap_one := by simp only [Fin.forall_fin_zero_pi]; rfl
  funMap_add := by
    simp only [Fin.forall_fin_succ_pi, Fin.cons_zero, Fin.forall_fin_zero_pi]; intros; rfl
  funMap_mul := by
    simp only [Fin.forall_fin_succ_pi, Fin.cons_zero, Fin.forall_fin_zero_pi]; intros; rfl
  relMap_le := by
    simp only [Fin.forall_fin_succ_pi, Fin.cons_zero, Fin.forall_fin_zero_pi]; intros; rfl
end Extractors

section Realize
variable {α β R : Type*}
section Operations
variable [Zero R] [One R] [Add R] [Mul R] [LE R] [CompatibleArithmetic R]
/-- Realization of the zero term `0` in a compatible arithmetic structure. -/
@[simp, grind =] theorem realize_zero (v : α → R) :
    Term.realize v (0 : Language.arithmetic.Term α) = 0 := by simp [zero_def, constantMap]

/-- Realization of the unit term `1` in a compatible arithmetic structure. -/
@[simp, grind =] theorem realize_one (v : α → R) :
    Term.realize v (1 : Language.arithmetic.Term α) = 1 := by simp [one_def, constantMap]

/-- Realization of a sum of `Language.arithmetic`-terms in a compatible arithmetic structure. -/
@[simp, grind =] theorem realize_add (t₁ t₂ : Language.arithmetic.Term α) (v : α → R) :
    Term.realize v (t₁ + t₂) = Term.realize v t₁ + Term.realize v t₂ := by simp [add_def]

/-- Realization of a product of `Language.arithmetic`-terms in a compatible arithmetic structure. -/
@[simp, grind =] theorem realize_mul (t₁ t₂ : Language.arithmetic.Term α) (v : α → R) :
    Term.realize v (t₁ * t₂) = Term.realize v t₁ * Term.realize v t₂ := by simp [mul_def]
end Operations
/-- Realization of a natural-number numeral term in a compatible `AddMonoidWithOne` structure. -/
@[simp, grind =] theorem realize_natCast [AddMonoidWithOne R] [Mul R] [LE R]
    [CompatibleArithmetic R] (n : ℕ) (v : α → R) :
    Term.realize v (n : Language.arithmetic.Term α) = (n : R) := by
  induction n with | zero => simp | succ n ih => simp [ih]

/-- Realization of a natural-number power of a `Language.arithmetic`-term in a compatible
semiring. -/
@[simp, grind =] theorem realize_pow [Semiring R] [LE R] [CompatibleArithmetic R]
    (t : Language.arithmetic.Term α) (n : ℕ) (v : α → R) :
    Term.realize v (t ^ n) = Term.realize v t ^ n := by
  induction n with | zero => simp | succ n ih => simp [ih, _root_.pow_succ]

/-- Realization of a finite sum `Arithmetic.sum` of terms in a compatible `AddCommMonoid`. -/
@[simp, grind =] theorem realize_sum [AddCommMonoid R] [One R] [Mul R] [LE R]
    [CompatibleArithmetic R] (s : Finset β) (f : β → Language.arithmetic.Term α) (v : α → R) :
    Term.realize v (sum s f) = ∑ i ∈ s, Term.realize v (f i) := by
  classical
  simp only [sum]; conv => rhs; rw [← s.toList_toFinset, List.sum_toFinset _ s.nodup_toList]
  generalize s.toList = l; induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Realization of a finite product `Arithmetic.prod` of terms in a compatible `CommMonoid`. -/
@[simp, grind =] theorem realize_prod [Zero R] [Add R] [CommMonoid R] [LE R]
    [CompatibleArithmetic R] (s : Finset β) (f : β → Language.arithmetic.Term α) (v : α → R) :
    Term.realize v (prod s f) = ∏ i ∈ s, Term.realize v (f i) := by
  classical
  simp only [prod]; conv => rhs; rw [← s.toList_toFinset, List.prod_toFinset _ s.nodup_toList]
  generalize s.toList = l; induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- In any compatible commutative semiring `R` with a relation `≤`, realizing a
`Language.arithmetic`-term agrees with evaluating its compiled polynomial `toMvPolynomial` via
`MvPolynomial.aeval`. -/
@[simp, grind =] theorem realize_eq_aeval_toMvPolynomial [CommSemiring R] [LE R]
    [CompatibleArithmetic R] (t : Language.arithmetic.Term α) (v : α → R) :
    Term.realize v t = MvPolynomial.aeval v (toMvPolynomial t) := by
  induction t with
  | var a => simp
  | func f ts ih =>
    rw [Term.realize_func]
    rcases f with f | f
    · cases f with
      | zero => simp [funMap_zero (R := R)] | one => simp [funMap_one (R := R)]
      | add => simp [funMap_add (R := R), ih] | mul => simp [funMap_mul (R := R), ih]
    · exact f.elim
end Realize

/-- First-order `Language.arithmetic`-isomorphisms between compatible non-associative semirings
equipped with `≤` correspond bijectively to order-preserving semiring isomorphisms `R ≃+*o S`. -/
def languageEquivEquivOrderRingIso {R S : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [LE R] [LE S]
    [CompatibleArithmetic R] [CompatibleArithmetic S] :
    (R ≃[Language.arithmetic] S) ≃ (R ≃+*o S) where
  toFun f :=
    { toRingEquiv :=
        { f with
          map_mul' := fun x y ↦ by simpa using! f.map_fun mulFunc ![x, y]
          map_add' := fun x y ↦ by simpa using! f.map_fun addFunc ![x, y] }
      map_le_map_iff' := fun {a b} ↦ by
        have h := f.map_rel (leSymb : Language.arithmetic.Relations 2) ![a, b]
        simp only [relMap_leSymb, Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h
        exact h }
  invFun f :=
    { f.toRingEquiv with
      map_fun' := fun {_} fn _ ↦ by
        rcases fn with fn | fn; · cases fn <;> simp
        · exact fn.elim
      map_rel' := fun {_} r x ↦ by
        rcases r with r | r; · exact r.elim
        · cases r
          change RelMap (leSymb : Language.arithmetic.Relations 2) (f ∘ x) ↔
            RelMap (leSymb : Language.arithmetic.Relations 2) x
          simp [map_le_map_iff f] }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Evaluation of `languageEquivEquivOrderRingIso e` agrees pointwise with `e`. -/
@[simp, grind =] theorem languageEquivEquivOrderRingIso_apply {R S : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [LE R] [LE S]
    [CompatibleArithmetic R] [CompatibleArithmetic S]
    (e : R ≃[Language.arithmetic] S) (x : R) : languageEquivEquivOrderRingIso e x = e x := rfl

/-- Evaluation of `languageEquivEquivOrderRingIso.symm e` agrees pointwise with `e`. -/
@[simp, grind =] theorem languageEquivEquivOrderRingIso_symm_apply {R S : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [LE R] [LE S]
    [CompatibleArithmetic R] [CompatibleArithmetic S]
    (e : R ≃+*o S) (x : R) : languageEquivEquivOrderRingIso.symm e x = e x := rfl

/-- Any injective, order-reflecting (`f a ≤ f b ↔ a ≤ b`) semiring homomorphism `f : R →+* S`
between compatible arithmetic structures induces a first-order `Language.arithmetic`-embedding
`R ↪[Language.arithmetic] S`. -/
def embeddingOfOrderRingHom {R S : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [LE R] [LE S]
    [CompatibleArithmetic R] [CompatibleArithmetic S]
    (f : R →+* S) (hf : Function.Injective f) (hle : ∀ a b : R, f a ≤ f b ↔ a ≤ b) :
    R ↪[Language.arithmetic] S where
  toFun := f
  inj' := hf
  map_fun' {_} fn _ := by
    rcases fn with fn | fn; · cases fn <;> simp
    · exact fn.elim
  map_rel' {_} r x := by
    rcases r with r | r; · exact r.elim
    · cases r
      change RelMap (leSymb : Language.arithmetic.Relations 2) (f ∘ x) ↔
        RelMap (leSymb : Language.arithmetic.Relations 2) x
      simp [hle]

/-- Evaluation of `embeddingOfOrderRingHom f hf hle` agrees pointwise with `f`. -/
@[simp, grind =] theorem embeddingOfOrderRingHom_apply {R S : Type*}
    [NonAssocSemiring R] [NonAssocSemiring S] [LE R] [LE S]
    [CompatibleArithmetic R] [CompatibleArithmetic S]
    (f : R →+* S) (hf : Function.Injective f) (hle : ∀ a b : R, f a ≤ f b ↔ a ≤ b) (x : R) :
    embeddingOfOrderRingHom f hf hle x = f x := rfl

@[instance_reducible]
private def shiftedZeroArithmeticStructure (R : Type*) [One R] [Add R] [Mul R] [LE R] :
    Language.arithmetic.Structure R where
  funMap {_}
    | .inl .zero => fun _ ↦ 1 | .inl .one => fun _ ↦ 1
    | .inl .add => fun x ↦ x 0 + x 1 | .inl .mul => fun x ↦ x 0 * x 1 | .inr f => f.elim
  RelMap {_} | .inl r => r.elim | .inr .le => fun x ↦ x 0 ≤ x 1

/-- `ℕ` is nontrivial and admits a compatible `Language.arithmetic.Structure`. -/
theorem exists_compatibleArithmetic_nat :
    Nontrivial ℕ ∧ ∃ S : Language.arithmetic.Structure ℕ,
      ∃ h : CompatibleArithmetic ℕ, h.toStructure = S :=
  ⟨inferInstance, (compatibleArithmeticOf ℕ).toStructure,
    compatibleArithmeticOf ℕ, rfl⟩

/-- `ℕ` is nontrivial and admits a `Language.arithmetic.Structure` that is not compatible with its
standard algebraic and order operations. -/
theorem exists_not_compatibleArithmetic_nat :
    Nontrivial ℕ ∧ ∃ S : Language.arithmetic.Structure ℕ,
      ¬ ∃ h : CompatibleArithmetic ℕ, h.toStructure = S := by
  refine ⟨inferInstance, shiftedZeroArithmeticStructure ℕ, ?_⟩
  rintro ⟨h, hS⟩; have hzero := h.funMap_zero ![]; rw [hS] at hzero; exact one_ne_zero hzero

/-- `ℤ` is nontrivial and admits a compatible `Language.arithmetic.Structure`. -/
theorem exists_compatibleArithmetic_int :
    Nontrivial ℤ ∧ ∃ S : Language.arithmetic.Structure ℤ,
      ∃ h : CompatibleArithmetic ℤ, h.toStructure = S :=
  ⟨inferInstance, (compatibleArithmeticOf ℤ).toStructure,
    compatibleArithmeticOf ℤ, rfl⟩

/-- `ℤ` is nontrivial and admits a `Language.arithmetic.Structure` that is not compatible with its
standard algebraic and order operations. -/
theorem exists_not_compatibleArithmetic_int :
    Nontrivial ℤ ∧ ∃ S : Language.arithmetic.Structure ℤ,
      ¬ ∃ h : CompatibleArithmetic ℤ, h.toStructure = S := by
  refine ⟨inferInstance, shiftedZeroArithmeticStructure ℤ, ?_⟩
  rintro ⟨h, hS⟩; have hzero := h.funMap_zero ![]; rw [hS] at hzero; exact one_ne_zero hzero

end Arithmetic
end FirstOrder
