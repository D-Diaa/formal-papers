module

public import PaperLib.ModelTheory.Stability.DefinableClosure
public import PaperLib.ModelTheory.Stability.Spectrum
public import PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitar
public import PaperLib.NumberTheory.ArithmeticInterpretability.FinitelyGenerated
public import PaperLib.NumberTheory.ArithmeticInterpretability.InjectiveInterpretation
public import PaperLib.NumberTheory.ArithmeticInterpretability.RingGroupInterpretability
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Complex.Basic

import PaperLib.ModelTheory.Algebra.DivisibleGroup
import PaperLib.ModelTheory.Algebra.IsAlgClosed
import PaperLib.NumberTheory.ArithmeticInterpretability.FreeIntRing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.NumberTheory.SumFourSquares

/-!
# Fraction-Field Interpretations, Base Cases, and Sharpness Counterexamples

standard Lean axioms-provable companion results for the arithmetic interpretability theorems of
Julia
Robinson, Poonen–Pop–Scanlon, Aschenbrenner–Khélif–Naziazeno–Scanlon (AKNS), and Noskov:
1. **Parameter-Free Fraction-Field Interpretation**: explicit $2$-dimensional $\emptyset$-
   interpretation of `FractionRing R` in any commutative integral domain $R$, specializing to
   `IsFractionRing R K`, `ℚ` in `ℤ`, `RatFunc F` in `Polynomial F`, and every number field `K` in
   `NumberField.RingOfIntegers K` and in `ℤ`.
2. **Base-Case (under standard Lean axioms) Witnesses**: degree-$1$ number-field witnesses,
   finite-variable polynomial
   domains `MvPolynomial (Fin n) ℤ`, characteristic-$0$ and odd-characteristic Scanlon witnesses
   (`ℚ` and `RatFunc (ZMod 3)`), and concrete Baumslag–Solitar witnesses `BS(1, 2)` and `BS(1, 3)`.
3. **Order-Property / Strong-Minimality Obstruction and Sharpness Counterexamples**: Lagrange's
   four-square ordering formula on `ℤ`, backward transfer of `Formula.HasOrderPropertyIn` along
   interpretations, $\omega$-stability and non-interpretability of `ℤ` in strongly minimal
   structures over countable languages, and sharpness counterexamples (`ℂ`, `AlgebraicClosure ℚ`,
   `ZMod p`, `Multiplicative ℚ`, `Equiv.Perm (Fin 3)`, `Multiplicative (ZMod 2)`).

## Main declarations

- `FirstOrder.Ring.fractionDomainFormula`, `FirstOrder.Ring.fractionEquivFormula`,
  `FirstOrder.Ring.fractionFunFormula`, `FirstOrder.Ring.fractionRingEmptyInterpretation`,
  `FirstOrder.Ring.emptyInterpretable_fractionRing`,
  `FirstOrder.Ring.emptyInterpretable_of_isFractionRing`,
  `FirstOrder.Ring.emptyInterpretable_rat_int`,
  `FirstOrder.Ring.emptyInterpretable_ratFunc_polynomial`,
  `NumberField.emptyInterpretable_in_ringOfIntegers`, `NumberField.emptyInterpretable_in_int`.
- `injectiveEmptyInterpretable_int_ringOfIntegers_of_finrank_eq_one`,
  `injectiveEmptyInterpretable_ringOfIntegers_in_ringOfIntegers_rat`,
  `injectiveEmptyInterpretable_ringOfIntegers_iff_int_rat_of_finrank_eq_one`,
  `FirstOrder.Ring.isFinitelyGeneratedRing_mvPolynomial_fin`,
  `FirstOrder.Ring.interpretable_int_mvPolynomial_int`,
  `FirstOrder.Ring.unconditional_mvPolynomial_two_int_interpretability`,
  `exists_infinite_fg_field_char_ne_two_rat`,
  `exists_infinite_fg_field_char_ne_two_ratFunc_zmod_three`,
  `BaumslagSolitarOne.unconditional_noskov_base_two`,
  `BaumslagSolitarOne.unconditional_noskov_base_three`.
- `FirstOrder.Ring.intLeFormula`, `FirstOrder.Ring.realize_intLeFormula`,
  `FirstOrder.Ring.hasOrderPropertyIn_intLeFormula`,
  `FirstOrder.Language.Interpretation.exists_hasOrderProperty_of_hasOrderPropertyIn`,
  `FirstOrder.Language.IsStronglyMinimal.isOmegaStable`,
  `FirstOrder.Language.IsStronglyMinimal.not_interpretable_int_ring`.
- `FirstOrder.Ring.not_interpretable_int_of_isAlgClosed`,
  `FirstOrder.Ring.not_interpretable_int_complex`,
  `FirstOrder.Ring.not_interpretable_int_algebraicClosure_rat`,
  `FirstOrder.Ring.not_interpretable_int_zmod`,
  `FirstOrder.Ring.not_interpretable_int_group_multiplicative_rat`,
  `FirstOrder.Ring.not_interpretable_int_group_perm_fin_three`,
  `FirstOrder.Ring.not_interpretable_int_group_multiplicative_zmod_two`, and the seven
  `not_forall_*_interpretable_int` sharpness refutations.
-/

@[expose] public section

/-! ### 1. Fraction-Field Parameter-Free Interpretation -/

section FractionFieldInterpretation

open FirstOrder FirstOrder.Language

namespace FirstOrder.Ring

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Domain formula `¬ (x₁ = 0)` on `Fin 2 → R` for interpreting `FractionRing R` in an integral
domain `R` without parameters. -/
noncomputable def fractionDomainFormula (R : Type*) :
    Language.ring[[(∅ : Set R)]].Formula (Fin 2) :=
  (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
    (Term.equal (Term.var (1 : Fin 2)) 0).not

/-- Definitional characterization of `FirstOrder.Ring.fractionDomainFormula`. -/
lemma fractionDomainFormula_def (R : Type*) :
    fractionDomainFormula R =
      (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
        (Term.equal (Term.var (1 : Fin 2)) 0).not := rfl

/-- `fractionDomainFormula R` holds at `v : Fin 2 → R` iff the denominator `v 1` is nonzero. -/
@[simp, grind =] theorem realize_fractionDomainFormula {R : Type*} [CommRing R] (v : Fin 2 → R) :
    (fractionDomainFormula R).Realize v ↔ v 1 ≠ 0 := by simp [fractionDomainFormula_def]

/-- Equivalence formula `x₀ * y₁ = y₀ * x₁` for interpreting `FractionRing R` in `R`. -/
noncomputable def fractionEquivFormula (R : Type*) :
    Language.ring[[(∅ : Set R)]].Formula (Fin 2 ⊕ Fin 2) :=
  (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
    (Term.equal (Term.var (Sum.inl (0 : Fin 2)) * Term.var (Sum.inr (1 : Fin 2)))
      (Term.var (Sum.inr (0 : Fin 2)) * Term.var (Sum.inl (1 : Fin 2))))

/-- Definitional characterization of `FirstOrder.Ring.fractionEquivFormula`. -/
lemma fractionEquivFormula_def (R : Type*) :
    fractionEquivFormula R =
      (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
        (Term.equal (Term.var (Sum.inl (0 : Fin 2)) * Term.var (Sum.inr (1 : Fin 2)))
          (Term.var (Sum.inr (0 : Fin 2)) * Term.var (Sum.inl (1 : Fin 2)))) := rfl

/-- `fractionEquivFormula R` realizes cross-multiplication equality `x 0 * y 1 = y 0 * x 1`. -/
@[simp, grind =] theorem realize_fractionEquivFormula {R : Type*} [CommRing R] (x y : Fin 2 → R) :
    (fractionEquivFormula R).Realize (Sum.elim x y) ↔ x 0 * y 1 = y 0 * x 1 := by
  simp [fractionEquivFormula_def]

/-- Atomic function-graph formulas for interpreting `FractionRing R` in an integral domain `R`. -/
noncomputable def fractionFunFormula (R : Type*) :
    ∀ {l : ℕ}, Language.ring.Functions l →
      Language.ring[[(∅ : Set R)]].Formula ((Fin l × Fin 2) ⊕ Fin 2)
  | _, .add => (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal
        ((Term.var (Sum.inl (0, 0)) * Term.var (Sum.inl (1, 1)) +
          Term.var (Sum.inl (1, 0)) * Term.var (Sum.inl (0, 1))) * Term.var (Sum.inr 1))
        (Term.var (Sum.inr 0) * (Term.var (Sum.inl (0, 1)) * Term.var (Sum.inl (1, 1)))))
  | _, .mul => (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal ((Term.var (Sum.inl (0, 0)) * Term.var (Sum.inl (1, 0))) * Term.var (Sum.inr 1))
        (Term.var (Sum.inr 0) * (Term.var (Sum.inl (0, 1)) * Term.var (Sum.inl (1, 1)))))
  | _, .neg => (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal ((-Term.var (Sum.inl (0, 0))) * Term.var (Sum.inr 1))
        (Term.var (Sum.inr 0) * Term.var (Sum.inl (0, 1))))
  | _, .zero => (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal 0 (Term.var (Sum.inr 0)))
  | _, .one => (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0)))

/-- Graph formula of `fractionFunFormula R` for ring addition. -/
@[simp, grind =] lemma fractionFunFormula_add (R : Type*) :
    fractionFunFormula R ringFunc.add = (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal
        ((Term.var (Sum.inl (0, 0)) * Term.var (Sum.inl (1, 1)) +
          Term.var (Sum.inl (1, 0)) * Term.var (Sum.inl (0, 1))) * Term.var (Sum.inr 1))
        (Term.var (Sum.inr 0) * (Term.var (Sum.inl (0, 1)) * Term.var (Sum.inl (1, 1))))) := rfl

/-- Graph formula of `fractionFunFormula R` for ring multiplication. -/
@[simp, grind =] lemma fractionFunFormula_mul (R : Type*) :
    fractionFunFormula R ringFunc.mul = (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal ((Term.var (Sum.inl (0, 0)) * Term.var (Sum.inl (1, 0))) * Term.var (Sum.inr 1))
        (Term.var (Sum.inr 0) * (Term.var (Sum.inl (0, 1)) * Term.var (Sum.inl (1, 1))))) := rfl

/-- Graph formula of `fractionFunFormula R` for additive negation. -/
@[simp, grind =] lemma fractionFunFormula_neg (R : Type*) :
    fractionFunFormula R ringFunc.neg = (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal ((-Term.var (Sum.inl (0, 0))) * Term.var (Sum.inr 1))
        (Term.var (Sum.inr 0) * Term.var (Sum.inl (0, 1)))) := rfl

/-- Graph formula of `fractionFunFormula R` for the zero constant. -/
@[simp, grind =] lemma fractionFunFormula_zero (R : Type*) :
    fractionFunFormula R ringFunc.zero = (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal 0 (Term.var (Sum.inr 0))) := rfl

/-- Graph formula of `fractionFunFormula R` for the unit constant. -/
@[simp, grind =] lemma fractionFunFormula_one (R : Type*) :
    fractionFunFormula R ringFunc.one = (Language.ring.lhomWithConstants (∅ : Set R)).onFormula
      (Term.equal (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0))) := rfl

private lemma fraction_div_eq_div_iff {R : Type*} [CommRing R] [IsDomain R]
    {a b c d : R} (hb : b ≠ 0) (hd : d ≠ 0) :
    algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b =
        algebraMap R (FractionRing R) c / algebraMap R (FractionRing R) d ↔ a * d = c * b := by
  have hinj : Function.Injective (algebraMap R (FractionRing R)) :=
    IsFractionRing.injective R (FractionRing R)
  rw [div_eq_div_iff ((map_ne_zero_iff _ hinj).mpr hb) ((map_ne_zero_iff _ hinj).mpr hd),
    ← map_mul, ← map_mul, hinj.eq_iff]

/-- Realization of `fractionFunFormula R f` agrees with the ring operation `f` on `FractionRing R`
along `(a, b) ↦ algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b`. -/
theorem realize_fractionFunFormula_iff {R : Type*} [CommRing R] [IsDomain R]
    {l : ℕ} (f : Language.ring.Functions l)
    (x : Fin l → {v : Fin 2 → R // (fractionDomainFormula R).Realize v})
    (y : {v : Fin 2 → R // (fractionDomainFormula R).Realize v}) :
    (fractionFunFormula R f).Realize (Sum.elim (fun p : Fin l × Fin 2 ↦ (x p.1).1 p.2) y.1) ↔
      Structure.funMap f (fun i ↦ algebraMap R (FractionRing R) ((x i).1 0) /
          algebraMap R (FractionRing R) ((x i).1 1)) =
        algebraMap R (FractionRing R) (y.1 0) / algebraMap R (FractionRing R) (y.1 1) := by
  have hinj : Function.Injective (algebraMap R (FractionRing R)) :=
    IsFractionRing.injective R (FractionRing R)
  have hdom (z : {v : Fin 2 → R // (fractionDomainFormula R).Realize v}) : z.1 1 ≠ 0 :=
    (realize_fractionDomainFormula z.1).mp z.2
  have hdom' (z : {v : Fin 2 → R // (fractionDomainFormula R).Realize v}) :
      algebraMap R (FractionRing R) (z.1 1) ≠ 0 := (map_ne_zero_iff _ hinj).mpr (hdom z)
  cases f with
  | add =>
    rw [fractionFunFormula_add, LHom.realize_onFormula, CompatibleRing.funMap_add,
      div_add_div _ _ (hdom' (x 0)) (hdom' (x 1)), ← map_mul, ← map_mul, ← map_add, ← map_mul,
      fraction_div_eq_div_iff (mul_ne_zero (hdom (x 0)) (hdom (x 1))) (hdom y)]
    simp [mul_comm ((x 0).1 1) ((x 1).1 0)]
  | mul =>
    rw [fractionFunFormula_mul, LHom.realize_onFormula, CompatibleRing.funMap_mul,
      div_mul_div_comm, ← map_mul, ← map_mul,
      fraction_div_eq_div_iff (mul_ne_zero (hdom (x 0)) (hdom (x 1))) (hdom y)]
    simp
  | neg =>
    rw [fractionFunFormula_neg, LHom.realize_onFormula, CompatibleRing.funMap_neg,
      ← neg_div, ← map_neg, fraction_div_eq_div_iff (hdom (x 0)) (hdom y)]
    simp
  | zero =>
    rw [fractionFunFormula_zero, LHom.realize_onFormula, CompatibleRing.funMap_zero,
      eq_comm, div_eq_zero_iff]
    simp [hdom' y, map_eq_zero_iff _ hinj, eq_comm]
  | one =>
    rw [fractionFunFormula_one, LHom.realize_onFormula, CompatibleRing.funMap_one,
      eq_comm, div_eq_one_iff_eq (hdom' y), hinj.eq_iff, eq_comm]
    simp

/-- On domain tuples `x, y`, `fractionEquivFormula R` holds iff their fraction coordinates in
`FractionRing R` are equal. -/
theorem realize_fractionEquivFormula_iff {R : Type*} [CommRing R] [IsDomain R]
    (x y : {v : Fin 2 → R // (fractionDomainFormula R).Realize v}) :
    (fractionEquivFormula R).Realize (Sum.elim x.1 y.1) ↔
      algebraMap R (FractionRing R) (x.1 0) / algebraMap R (FractionRing R) (x.1 1) =
        algebraMap R (FractionRing R) (y.1 0) / algebraMap R (FractionRing R) (y.1 1) :=
  (realize_fractionEquivFormula x.1 y.1).trans
    (fraction_div_eq_div_iff ((realize_fractionDomainFormula x.1).mp x.2)
      ((realize_fractionDomainFormula y.1).mp y.2)).symm

/-- Canonical $2$-dimensional parameter-free interpretation of `FractionRing R` in any commutative
integral domain `R`. -/
noncomputable def fractionRingEmptyInterpretation (R : Type*) [CommRing R] [IsDomain R] :
    Interpretation Language.ring (FractionRing R) Language.ring R (∅ : Set R) :=
  Interpretation.ofAtomic 2 (fractionDomainFormula R) (fractionEquivFormula R)
    (fun x ↦ algebraMap R (FractionRing R) (x.1 0) / algebraMap R (FractionRing R) (x.1 1))
    (fun z ↦ by
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
      exact ⟨⟨![a, b], (realize_fractionDomainFormula ![a, b]).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hb)⟩, rfl⟩)
    (fun x y ↦ realize_fractionEquivFormula_iff x y)
    (fractionFunFormula R) (fun f x y ↦ realize_fractionFunFormula_iff f x y)
    (fun r ↦ Empty.elim r) (fun r ↦ Empty.elim r)

/-- Definitional characterization of `FirstOrder.Ring.fractionRingEmptyInterpretation`. -/
lemma fractionRingEmptyInterpretation_def (R : Type*) [CommRing R] [IsDomain R] :
    fractionRingEmptyInterpretation R =
      Interpretation.ofAtomic 2 (fractionDomainFormula R) (fractionEquivFormula R)
        (fun x ↦ algebraMap R (FractionRing R) (x.1 0) / algebraMap R (FractionRing R) (x.1 1))
        (fractionRingEmptyInterpretation R).surjective_coord
        (fractionRingEmptyInterpretation R).realize_equivFormula_iff
        (fractionFunFormula R) (fun f x y ↦ realize_fractionFunFormula_iff f x y)
        (fun r ↦ Empty.elim r) (fun r ↦ Empty.elim r) := rfl

/-- The interpretation `fractionRingEmptyInterpretation R` has dimension `2`. -/
@[simp, grind =] lemma fractionRingEmptyInterpretation_dim (R : Type*) [CommRing R] [IsDomain R] :
    (fractionRingEmptyInterpretation R).dim = 2 := rfl

/-- The domain formula of `fractionRingEmptyInterpretation R` is `fractionDomainFormula R`. -/
@[simp, grind =] lemma fractionRingEmptyInterpretation_domainFormula (R : Type*) [CommRing R]
    [IsDomain R] : (fractionRingEmptyInterpretation R).domainFormula = fractionDomainFormula R :=
  rfl

/-- The equivalence formula of `fractionRingEmptyInterpretation R` is `fractionEquivFormula R`. -/
@[simp, grind =] lemma fractionRingEmptyInterpretation_equivFormula (R : Type*) [CommRing R]
    [IsDomain R] : (fractionRingEmptyInterpretation R).equivFormula = fractionEquivFormula R := rfl

/-- The coordinate map of `fractionRingEmptyInterpretation R` sends `(a, b)` to `a / b` in
`FractionRing R`. -/
@[simp, grind =] lemma fractionRingEmptyInterpretation_coord (R : Type*) [CommRing R] [IsDomain R]
    (x : {v : Fin 2 → R // (fractionRingEmptyInterpretation R).domainFormula.Realize v}) :
    (fractionRingEmptyInterpretation R).coord x =
      algebraMap R (FractionRing R) (x.1 0) / algebraMap R (FractionRing R) (x.1 1) := rfl

/-- The fraction field `FractionRing R` of any commutative integral domain `R` is
$\emptyset$-interpretable in `R` in `Language.ring`. -/
theorem emptyInterpretable_fractionRing (R : Type*) [CommRing R] [IsDomain R] :
    EmptyInterpretable Language.ring (FractionRing R) Language.ring R :=
  ⟨fractionRingEmptyInterpretation R⟩

/-- Any field of fractions `K` (`[IsFractionRing R K]`) of a commutative integral domain `R` is
$\emptyset$-interpretable in `R` in `Language.ring`. -/
theorem emptyInterpretable_of_isFractionRing (R K : Type*) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    EmptyInterpretable Language.ring K Language.ring R :=
  (EmptyInterpretable.congr
    (languageEquivEquivRingEquiv.symm
      (Localization.algEquiv (nonZeroDivisors R) K).toRingEquiv)
    (Language.Equiv.refl Language.ring R)).mp (emptyInterpretable_fractionRing R)

/-- The rational field `ℚ` is $\emptyset$-interpretable in `ℤ` in `Language.ring`. -/
theorem emptyInterpretable_rat_int : EmptyInterpretable Language.ring ℚ Language.ring ℤ :=
  emptyInterpretable_of_isFractionRing ℤ ℚ

/-- Over any field `F`, the rational function field `RatFunc F` is $\emptyset$-interpretable in
`Polynomial F` in `Language.ring`. -/
theorem emptyInterpretable_ratFunc_polynomial (F : Type*) [Field F] :
    EmptyInterpretable Language.ring (RatFunc F) Language.ring (Polynomial F) :=
  emptyInterpretable_of_isFractionRing (Polynomial F) (RatFunc F)

end FirstOrder.Ring

namespace NumberField

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Every algebraic number field `K` is $\emptyset$-interpretable in its ring of algebraic integers
`NumberField.RingOfIntegers K` in `Language.ring`. -/
theorem emptyInterpretable_in_ringOfIntegers (K : Type*) [Field K] [NumberField K] :
    EmptyInterpretable Language.ring K Language.ring (NumberField.RingOfIntegers K) :=
  FirstOrder.Ring.emptyInterpretable_of_isFractionRing (NumberField.RingOfIntegers K) K

/-- Every algebraic number field `K` is $\emptyset$-interpretable in `ℤ` in `Language.ring`. -/
theorem emptyInterpretable_in_int (K : Type*) [Field K] [NumberField K] :
    EmptyInterpretable Language.ring K Language.ring ℤ :=
  (emptyInterpretable_in_ringOfIntegers K).trans
    (NumberField.RingOfIntegers.injectiveEmptyInterpretable_in_int K).emptyInterpretable

end NumberField

end FractionFieldInterpretation

/-! ### 2. Base-Case (under standard Lean axioms) Witnesses -/

section BaseCaseWitnesses

open FirstOrder FirstOrder.Language
open scoped PaperLib.NumberTheory.ArithmeticInterpretability

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private noncomputable def ringEquivRatOfFinrankEqOne (K : Type*) [Field K] [NumberField K]
    (h : Module.finrank ℚ K = 1) : ℚ ≃+* K := by
  have hfin : Module.finrank ℚ ℚ = Module.finrank ℚ K := by rw [Module.finrank_self, h]
  have hinj : Function.Injective (Algebra.linearMap ℚ K) := (algebraMap ℚ K).injective
  exact RingEquiv.ofBijective (algebraMap ℚ K)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Degree-$1$ base case of Julia Robinson's ring-of-integers principle: if `Module.finrank ℚ K = 1`
then `ℤ` is injectively $\emptyset$-interpretable in `NumberField.RingOfIntegers K`. -/
theorem injectiveEmptyInterpretable_int_ringOfIntegers_of_finrank_eq_one
    (K : Type*) [Field K] [NumberField K] (h : Module.finrank ℚ K = 1) :
    InjectiveEmptyInterpretable Language.ring ℤ Language.ring (NumberField.RingOfIntegers K) :=
  open PaperLib.NumberTheory.ArithmeticInterpretability
    (injectiveEmptyInterpretable_int_ringOfIntegers_rat) in
  (FirstOrder.Ring.injectiveEmptyInterpretable_congr (RingEquiv.refl ℤ)
    (NumberField.RingOfIntegers.mapRingEquiv (ringEquivRatOfFinrankEqOne K h))).mp
    injectiveEmptyInterpretable_int_ringOfIntegers_rat

/-- Unconditional mutual interpretability into `𝒪_ℚ`: for every algebraic number field `K`,
`NumberField.RingOfIntegers K` is injectively $\emptyset$-interpretable in
`NumberField.RingOfIntegers ℚ`. -/
theorem injectiveEmptyInterpretable_ringOfIntegers_in_ringOfIntegers_rat
    (K : Type*) [Field K] [NumberField K] :
    InjectiveEmptyInterpretable Language.ring (NumberField.RingOfIntegers K)
      Language.ring (NumberField.RingOfIntegers ℚ) :=
  open PaperLib.NumberTheory.ArithmeticInterpretability
    (injectiveEmptyInterpretable_int_ringOfIntegers_rat) in
  (NumberField.RingOfIntegers.injectiveEmptyInterpretable_in_int K).trans
    injectiveEmptyInterpretable_int_ringOfIntegers_rat

/-- For any degree-$1$ algebraic number field `K`, injective $\emptyset$-interpretability of
`NumberField.RingOfIntegers K` in `K` is equivalent to injective $\emptyset$-interpretability of
`ℤ` in `ℚ`. -/
theorem injectiveEmptyInterpretable_ringOfIntegers_iff_int_rat_of_finrank_eq_one
    (K : Type*) [Field K] [NumberField K] (h : Module.finrank ℚ K = 1) :
    InjectiveEmptyInterpretable Language.ring (NumberField.RingOfIntegers K) Language.ring K ↔
      InjectiveEmptyInterpretable Language.ring ℤ Language.ring ℚ := by
  let eK : ℚ ≃+* K := ringEquivRatOfFinrankEqOne K h
  let eO : ℤ ≃+* NumberField.RingOfIntegers K :=
    Rat.ringOfIntegersEquiv.symm.trans (NumberField.RingOfIntegers.mapRingEquiv eK)
  exact (FirstOrder.Ring.injectiveEmptyInterpretable_congr eO eK).symm

namespace FirstOrder.Ring

/-- For every `n : ℕ`, the multivariate polynomial ring `MvPolynomial (Fin n) ℤ` is finitely
generated as a ring (`IsFinitelyGeneratedRing`). -/
theorem isFinitelyGeneratedRing_mvPolynomial_fin (n : ℕ) :
    IsFinitelyGeneratedRing (MvPolynomial (Fin n) ℤ) := by
  induction n with
  | zero =>
    exact (MvPolynomial.isEmptyRingEquiv ℤ (Fin 0)).isFinitelyGeneratedRing_iff.mpr
      isFinitelyGeneratedRing_int
  | succ n ih =>
    exact ((MvPolynomial.finSuccEquiv ℤ n).toRingEquiv).isFinitelyGeneratedRing_iff.mpr
      ih.polynomial

/-- For every `n : ℕ`, the ring `ℤ` is interpretable with parameters in `MvPolynomial (Fin n) ℤ`
in `Language.ring`. -/
theorem interpretable_int_mvPolynomial_int (n : ℕ) :
    Interpretable Language.ring ℤ Language.ring (MvPolynomial (Fin n) ℤ) := by
  induction n with
  | zero =>
    exact (FirstOrder.Ring.interpretable_congr (RingEquiv.refl ℤ)
      (MvPolynomial.isEmptyRingEquiv ℤ (Fin 0)).symm).mp (Interpretable.refl Language.ring ℤ)
  | succ n ih =>
    exact (FirstOrder.Ring.interpretable_congr (RingEquiv.refl ℤ)
      (MvPolynomial.finSuccEquiv ℤ n).toRingEquiv.symm).mp
      (ih.trans (interpretable_ring_polynomial (MvPolynomial (Fin n) ℤ)))

/-- Unconditional $2$-variable AKNS base case: `MvPolynomial (Fin 2) ℤ` is infinite and finitely
generated as a ring, and interprets `ℤ` with parameters in `Language.ring`. -/
theorem unconditional_mvPolynomial_two_int_interpretability :
    Infinite (MvPolynomial (Fin 2) ℤ) ∧ IsFinitelyGeneratedRing (MvPolynomial (Fin 2) ℤ) ∧
      Interpretable Language.ring ℤ Language.ring (MvPolynomial (Fin 2) ℤ) :=
  ⟨Infinite.of_injective (Nat.cast : ℕ → MvPolynomial (Fin 2) ℤ) Nat.cast_injective,
    isFinitelyGeneratedRing_mvPolynomial_fin 2, interpretable_int_mvPolynomial_int 2⟩

end FirstOrder.Ring

/-- Characteristic-$0$ joint satisfiability witness for Scanlon's finitely generated field
interpretability hypotheses on `ℚ`. -/
theorem exists_infinite_fg_field_char_ne_two_rat : Infinite ℚ ∧ Field.FG ℚ ∧ ringChar ℚ ≠ 2 :=
  ⟨inferInstance, inferInstance, by simp [ringChar.eq_zero]⟩

/-- Odd positive-characteristic joint satisfiability witness for Scanlon's finitely generated field
interpretability hypotheses on `RatFunc (ZMod 3)`. -/
theorem exists_infinite_fg_field_char_ne_two_ratFunc_zmod_three :
    Infinite (RatFunc (ZMod 3)) ∧ Field.FG (RatFunc (ZMod 3)) ∧
      ringChar (RatFunc (ZMod 3)) ≠ 2 := by
  have : Field.FG (ZMod 3) := Field.FG.of_finite (ZMod 3)
  refine ⟨infinite_ratFunc (ZMod 3), field_fg_ratFunc (ZMod 3), ?_⟩
  rw [ringChar_ratFunc (ZMod 3), ZMod.ringChar_zmod_n 3]; decide

/-- Concrete Noskov base case on `BaumslagSolitarOne 2`: finitely generated, solvable, not virtually
abelian, and injectively interprets `ℤ` with parameters. -/
theorem BaumslagSolitarOne.unconditional_noskov_base_two :
    Group.FG (BaumslagSolitarOne 2) ∧ Group.IsSolvable (BaumslagSolitarOne 2) ∧
      ¬ Group.IsVirtuallyAbelian (BaumslagSolitarOne 2) ∧
      InjectiveInterpretable Language.ring ℤ Language.group (BaumslagSolitarOne 2) :=
  ⟨inferInstance, inferInstance, BaumslagSolitarOne.not_isVirtuallyAbelian (by decide),
    open PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitarOne
      (injectiveInterpretable_int_bs1) in
    injectiveInterpretable_int_bs1 (by decide)⟩

/-- Concrete Noskov base case on `BaumslagSolitarOne 3`: finitely generated, solvable, not virtually
abelian, and injectively interprets `ℤ` with parameters. -/
theorem BaumslagSolitarOne.unconditional_noskov_base_three :
    Group.FG (BaumslagSolitarOne 3) ∧ Group.IsSolvable (BaumslagSolitarOne 3) ∧
      ¬ Group.IsVirtuallyAbelian (BaumslagSolitarOne 3) ∧
      InjectiveInterpretable Language.ring ℤ Language.group (BaumslagSolitarOne 3) :=
  ⟨inferInstance, inferInstance, BaumslagSolitarOne.not_isVirtuallyAbelian (by decide),
    open PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitarOne
      (injectiveInterpretable_int_bs1) in
    injectiveInterpretable_int_bs1 (by decide)⟩

end BaseCaseWitnesses

/-! ### 3. Order-Property Obstruction, Strong Minimality, and Sharpness Counterexamples -/

section OrderPropertyAndStrongMinimality

open Cardinal FirstOrder FirstOrder.Language

namespace FirstOrder.Ring

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Lagrange's four-square ordering formula `∃ a b c d, y = x + a*a + b*b + c*c + d*d` in
`Language.ring`. -/
def intLeFormula : Language.ring.Formula (Fin 1 ⊕ Fin 1) :=
  BoundedFormula.exs
    (Term.bdEqual (Term.var (Sum.inl (Sum.inr (0 : Fin 1))))
      (Term.var (Sum.inl (Sum.inl (0 : Fin 1))) +
        Term.var (Sum.inr (0 : Fin 4)) * Term.var (Sum.inr (0 : Fin 4)) +
        Term.var (Sum.inr (1 : Fin 4)) * Term.var (Sum.inr (1 : Fin 4)) +
        Term.var (Sum.inr (2 : Fin 4)) * Term.var (Sum.inr (2 : Fin 4)) +
        Term.var (Sum.inr (3 : Fin 4)) * Term.var (Sum.inr (3 : Fin 4))))

/-- Definitional characterization of `FirstOrder.Ring.intLeFormula`. -/
lemma intLeFormula_def :
    intLeFormula = BoundedFormula.exs
      (Term.bdEqual (Term.var (Sum.inl (Sum.inr (0 : Fin 1))))
        (Term.var (Sum.inl (Sum.inl (0 : Fin 1))) +
          Term.var (Sum.inr (0 : Fin 4)) * Term.var (Sum.inr (0 : Fin 4)) +
          Term.var (Sum.inr (1 : Fin 4)) * Term.var (Sum.inr (1 : Fin 4)) +
          Term.var (Sum.inr (2 : Fin 4)) * Term.var (Sum.inr (2 : Fin 4)) +
          Term.var (Sum.inr (3 : Fin 4)) * Term.var (Sum.inr (3 : Fin 4)))) := rfl

/-- Over `ℤ`, `intLeFormula` defines the standard linear order `x 0 ≤ y 0` via Lagrange's
four-square theorem. -/
@[simp, grind =] theorem realize_intLeFormula (x y : Fin 1 → ℤ) :
    intLeFormula.Realize (Sum.elim x y) ↔ x 0 ≤ y 0 := by
  rw [intLeFormula_def, BoundedFormula.realize_exs]
  simp only [BoundedFormula.realize_bdEqual, realize_add, realize_mul, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun ⟨xs, hxs⟩ ↦ by
      linarith [mul_self_nonneg (xs 0), mul_self_nonneg (xs 1),
        mul_self_nonneg (xs 2), mul_self_nonneg (xs 3)],
    fun hle ↦ ?_⟩
  obtain ⟨a, b, c, d, hsq⟩ := Nat.sum_four_squares (y 0 - x 0).toNat
  refine ⟨![(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)], ?_⟩
  have hcast : ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℤ) =
      (((y 0 - x 0).toNat : ℕ) : ℤ) := congrArg Nat.cast hsq
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr hle)] at hcast
  push_cast at hcast
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq (a : ℤ), sq (b : ℤ), sq (c : ℤ), sq (d : ℤ)]

/-- `intLeFormula` has the infinite order property in the ring of integers `ℤ`. -/
theorem hasOrderPropertyIn_intLeFormula : intLeFormula.HasOrderPropertyIn ℤ := by
  refine ⟨fun i _ ↦ (i : ℤ), fun j _ ↦ (j : ℤ) - 1, fun i j ↦ ?_⟩
  rw [realize_intLeFormula]; dsimp only; omega

end FirstOrder.Ring

namespace FirstOrder.Language

section OrderPropertyTransfer

/- Allow source and target languages and structure carriers to inhabit independent universes. -/
universe u₁ v₁ u₂ v₂ w₁ w₂

/-- Backward transfer of the order property along any first-order interpretation: if `φ` has the
infinite order property in `N` and `I` interprets `N` in `M` over `A`, then `L₂.completeTheory M`
gives some parameter-free partitioned `L₂`-formula `ψ` the order property. -/
theorem Interpretation.exists_hasOrderProperty_of_hasOrderPropertyIn
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {N : Type w₁} {M : Type w₂} [L₁.Structure N] [L₂.Structure M] {A : Set M}
    (I : Interpretation L₁ N L₂ M A) {m k : ℕ} {φ : L₁.Formula (Fin m ⊕ Fin k)}
    (hOP : φ.HasOrderPropertyIn N) :
    ∃ (α β : Type) (ψ : L₂.Formula (α ⊕ β)), (L₂.completeTheory M).HasOrderProperty ψ := by
  obtain ⟨a, b, hab⟩ := hOP
  have : Nonempty M := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hsub : Subsingleton N := ⟨fun x y ↦ by
      obtain ⟨u, rfl⟩ := I.surjective_coord x
      obtain ⟨v, rfl⟩ := I.surjective_coord y
      exact congrArg I.coord (Subtype.ext (funext fun i ↦ isEmptyElim (u.1 i)))⟩
    have heq : Sum.elim (a 0) (b 0) = Sum.elim (a 0) (b 1) :=
      funext fun _ ↦ Subsingleton.elim _ _
    exact Nat.lt_irrefl 0 ((hab 0 0).mp (heq ▸ (hab 0 1).mpr Nat.zero_lt_one))
  let ψ₀ : L₂[[A]].Formula ((Fin m × Fin I.dim) ⊕ (Fin k × Fin I.dim)) := I.translateFormula φ
  let r : ℕ := elimConstantsArity ψ₀
  let ψ : L₂.Formula ((Fin m × Fin I.dim) ⊕ ((Fin k × Fin I.dim) ⊕ Fin r)) :=
    (elimConstantsFormula ψ₀).relabel (_root_.Equiv.sumAssoc _ _ _)
  choose ua hua using fun (i : ℕ) (p : Fin m) ↦ I.surjective_coord (a i p)
  choose ub hub using fun (j : ℕ) (q : Fin k) ↦ I.surjective_coord (b j q)
  refine ⟨Fin m × Fin I.dim, (Fin k × Fin I.dim) ⊕ Fin r, ψ,
    Theory.HasOrderProperty.of_model (T := L₂.completeTheory M)
      ⟨fun i p ↦ (ua i p.1).1 p.2,
       fun j ↦ Sum.elim (fun q ↦ (ub j q.1).1 q.2) (fun s ↦ (elimConstantsParam ψ₀ s : M)),
       fun i j ↦ ?_⟩⟩
  rw [Formula.realize_relabel]
  have hcomp :
      Sum.elim (fun p : Fin m × Fin I.dim ↦ (ua i p.1).1 p.2)
          (Sum.elim (fun q : Fin k × Fin I.dim ↦ (ub j q.1).1 q.2)
            (fun s : Fin r ↦ (elimConstantsParam ψ₀ s : M))) ∘
        _root_.Equiv.sumAssoc (Fin m × Fin I.dim) (Fin k × Fin I.dim) (Fin r) =
      Sum.elim
        (Sum.elim (fun p : Fin m × Fin I.dim ↦ (ua i p.1).1 p.2)
          (fun q : Fin k × Fin I.dim ↦ (ub j q.1).1 q.2))
        (fun s : Fin r ↦ (elimConstantsParam ψ₀ s : M)) := by ext ((_ | _) | _) <;> rfl
  rw [hcomp, realize_elimConstantsFormula_iff ψ₀, I.realize_translateFormula_iff φ (ua i) (ub j)]
  have hcoord : Sum.elim (fun p : Fin m ↦ I.coord (ua i p)) (fun q : Fin k ↦ I.coord (ub j q)) =
      Sum.elim (a i) (b j) := by ext (p | q); exacts [hua i p, hub j q]
  rw [hcoord, hab i j]

end OrderPropertyTransfer

section StronglyMinimalOmegaStable

private lemma exists_realize_of_finset_subset_completeType {L : Language} {M : Type*}
    [L.Structure M] {α : Type*} [Finite α]
    (p : (L.completeTheory M).CompleteType α) (F : Finset (L.Formula α))
    (hF : ∀ ψ ∈ F, Formula.equivSentence ψ ∈ p) :
    ∃ v : α → M, ∀ ψ ∈ F, ψ.Realize v := by
  let σ : L.Sentence := Formula.iExs α ((Formula.iInf (fun θ : F ↦ θ.1)).relabel Sum.inr)
  by_contra hno
  have hMnot : M ⊨ σ.not := (Sentence.realize_not M).mpr fun h ↦ by
    rcases Formula.realize_iExs.mp h with ⟨v, hv⟩
    rw [Formula.realize_relabel, Formula.realize_iInf] at hv
    exact hno ⟨v, fun θ hθ ↦ by simpa using hv ⟨θ, hθ⟩⟩
  obtain ⟨N⟩ := p.isMaximal.1
  let _ : L.Structure N := (L.lhomWithConstants α).reduct N
  have _ : (L.lhomWithConstants α).IsExpansionOn N :=
    (L.lhomWithConstants α).isExpansionOn_reduct N
  have _ : (N : Type _) ⊨ L.completeTheory M :=
    (LHom.onTheory_model (L.lhomWithConstants α) _).mp (Theory.Model.mono N.is_model p.subset)
  have hNnot := (Sentence.realize_not (N : Type _)).mp
    ((L.realize_iff_of_model_completeTheory M N σ.not).mpr hMnot)
  refine hNnot (Formula.realize_iExs.mpr ⟨fun a ↦ (L.con a : N), ?_⟩)
  rw [Formula.realize_relabel, Formula.realize_iInf]
  intro ⟨θ, hθ⟩
  simpa using (Formula.realize_equivSentence _ _).mp (N.is_model.realize_of_mem _ (hF θ hθ))

private lemma card_formula_fin_one_le_aleph0 {L : Language.{0, 0}} [Countable L.Symbols]
    {M : Type} (A : Set M) (hA : #A ≤ ℵ₀) : #(L[[A]].Formula (Fin 1)) ≤ ℵ₀ := by
  have hinj : Function.Injective (fun φ : L[[A]].Formula (Fin 1) ↦
      (⟨0, φ⟩ : (n : ℕ) × L[[A]].BoundedFormula (Fin 1) n)) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  refine (Cardinal.mk_le_of_injective hinj).trans (BoundedFormula.card_le.trans ?_)
  simp only [Cardinal.mk_fin, Nat.cast_one, Cardinal.lift_uzero, Language.card_withConstants,
    max_le_iff]
  have hL : L.card ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hLA : L.card + #A ≤ ℵ₀ :=
    (add_le_add hL hA).trans (Cardinal.add_eq_left le_rfl le_rfl).le
  exact ⟨le_rfl, (add_le_add Cardinal.one_lt_aleph0.le hLA).trans
    (Cardinal.add_eq_left le_rfl le_rfl).le⟩

/-- Every strongly minimal structure in a countable language `L : Language.{0, 0}` is
$\omega$-stable (`FirstOrder.Language.IsOmegaStable`). -/
theorem IsStronglyMinimal.isOmegaStable {L : Language.{0, 0}} [Countable L.Symbols]
    {M₀ : Type*} [L.Structure M₀] (hSM : L.IsStronglyMinimal M₀) :
    L.IsOmegaStable M₀ := by
  classical
  intro M _ _ _ A hA
  have hEE : M₀ ≅[L] M := elementarilyEquivalent_iff.mpr fun σ ↦
    (L.realize_iff_of_model_completeTheory M₀ M σ).symm
  have hMin : L.IsMinimal M := (hEE.isStronglyMinimal_iff.mp hSM).isMinimal
  let T₀ : L[[A]].Theory := L[[A]].completeTheory M
  let S (φ : L[[A]].Formula (Fin 1)) : Set M := {x : M | φ.Realize ![x]}
  have hfin_or_cfin : ∀ φ : L[[A]].Formula (Fin 1), (S φ).Finite ∨ (S φ)ᶜ.Finite := fun φ ↦ by
    refine hMin.2 (S φ) (Set.Definable.mono (A := A) (B := Set.univ) ?_ (Set.subset_univ A))
    refine ⟨φ, Set.ext fun v ↦ ?_⟩
    have hv : ![v 0] = v := funext fun i ↦ by simp [Fin.eq_zero i]
    simp [S, hv]
  let Alg := Σ (φ : {φ : L[[A]].Formula (Fin 1) // (S φ).Finite}), S φ.1
  let Gen := {p : T₀.CompleteType (Fin 1) //
    ∀ φ : L[[A]].Formula (Fin 1), Formula.equivSentence φ ∈ p → ¬ (S φ).Finite}
  have hGen_imp : ∀ p₁ p₂ : Gen, ∀ φ : L[[A]].Formula (Fin 1),
      Formula.equivSentence φ ∈ p₁.1 → Formula.equivSentence φ ∈ p₂.1 := fun p₁ p₂ φ h1 ↦ by
    by_contra h2
    have h2' : Formula.equivSentence φ.not ∈ p₂.1 := by
      rw [Formula.equivSentence_not]; exact (p₂.1.not_mem_iff _).mpr h2
    have hcomp : S φ.not = (S φ)ᶜ := by ext x; simp [S]
    rcases hfin_or_cfin φ with hf | hcf
    · exact p₁.2 φ h1 hf
    · exact p₂.2 φ.not h2' (hcomp.symm ▸ hcf)
  have hGen : #Gen ≤ 1 := Cardinal.le_one_iff_subsingleton.mpr
    ⟨fun p₁ p₂ ↦ Subtype.ext (SetLike.ext fun σ ↦ by
      obtain ⟨φ, rfl⟩ := Formula.equivSentence.surjective σ
      exact ⟨hGen_imp p₁ p₂ φ, hGen_imp p₂ p₁ φ⟩)⟩
  have hsurj : Function.Surjective (Sum.elim
      (fun u : Alg ↦ T₀.typeOf (![u.2.1] : Fin 1 → M))
      (Subtype.val : Gen → T₀.CompleteType (Fin 1))) := fun p ↦ by
    by_cases hgen : ∀ φ : L[[A]].Formula (Fin 1), Formula.equivSentence φ ∈ p → ¬ (S φ).Finite
    · exact ⟨Sum.inr ⟨p, hgen⟩, rfl⟩
    · push Not at hgen
      obtain ⟨φ, hφp, hφfin⟩ := hgen
      suffices ∃ x ∈ S φ, T₀.typeOf (![x] : Fin 1 → M) = p by
        obtain ⟨x, hx, hxp⟩ := this
        exact ⟨Sum.inl ⟨⟨φ, hφfin⟩, ⟨x, hx⟩⟩, hxp⟩
      by_contra hno
      push Not at hno
      have hsep : ∀ x : hφfin.toFinset,
          ∃ ψ : L[[A]].Formula (Fin 1), Formula.equivSentence ψ ∈ p ∧ ¬ ψ.Realize ![x.1] := by
        intro x
        have hnot : ¬ ∀ θ, θ ∈ T₀.typeOf (![x.1] : Fin 1 → M) ↔ θ ∈ p :=
          fun h ↦ hno x.1 (hφfin.mem_toFinset.mp x.2) (SetLike.ext h)
        push Not at hnot
        obtain ⟨θ, hθ⟩ := hnot
        obtain ⟨ψ, rfl⟩ := Formula.equivSentence.surjective θ
        rw [Theory.CompleteType.formula_mem_typeOf] at hθ
        rcases hθ with ⟨hx, hnp⟩ | ⟨hnx, hp⟩
        · refine ⟨ψ.not, ?_, by simpa using hx⟩
          rw [Formula.equivSentence_not]; exact (p.not_mem_iff _).mpr hnp
        · exact ⟨ψ, hp, hnx⟩
      choose ψ hψp hψx using hsep
      let F : Finset (L[[A]].Formula (Fin 1)) := insert φ (Finset.univ.image ψ)
      have hFp : ∀ θ ∈ F, Formula.equivSentence θ ∈ p := fun θ hθ ↦ by
        rcases Finset.mem_insert.mp hθ with rfl | hθ'
        · exact hφp
        · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hθ'; exact hψp x
      obtain ⟨v, hv⟩ := exists_realize_of_finset_subset_completeType p F hFp
      have hv_eq : ![v 0] = v := funext fun i ↦ by simp [Fin.eq_zero i]
      have hvφ : v 0 ∈ S φ := by simpa [S, hv_eq] using hv φ (Finset.mem_insert_self _ _)
      let x₀ : hφfin.toFinset := ⟨v 0, hφfin.mem_toFinset.mpr hvφ⟩
      refine hψx x₀ ?_
      simpa [x₀, hv_eq] using
        hv (ψ x₀) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ψ (Finset.mem_univ x₀)))
  have hAlg : #Alg ≤ ℵ₀ := by
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_mk_mul_iSup _).trans ?_
    have hbase : #{φ : L[[A]].Formula (Fin 1) // (S φ).Finite} ≤ ℵ₀ :=
      (Cardinal.mk_subtype_le _).trans (card_formula_fin_one_le_aleph0 A hA)
    have hfib : (⨆ φ : {φ : L[[A]].Formula (Fin 1) // (S φ).Finite}, #(S φ.1)) ≤ ℵ₀ :=
      ciSup_le' fun φ ↦ by
        have : Finite (S φ.1) := φ.2.to_subtype
        exact (Cardinal.lt_aleph0_of_finite _).le
    exact (mul_le_mul' hbase hfib).trans (Cardinal.mul_eq_self le_rfl).le
  refine (Cardinal.mk_le_of_surjective hsurj).trans ?_
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact (add_le_add hAlg (hGen.trans Cardinal.one_lt_aleph0.le)).trans
    (Cardinal.add_eq_left le_rfl le_rfl).le

section StronglyMinimalNotInt

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- **Strong-Minimality Obstruction**: no strongly minimal structure `M` in a countable language
`L₂ : Language.{0, 0}` can interpret the ring of integers `ℤ` (even with arbitrary parameters). -/
theorem IsStronglyMinimal.not_interpretable_int_ring {L₂ : Language.{0, 0}}
    [Countable L₂.Symbols] {M : Type*} [L₂.Structure M] (hSM : L₂.IsStronglyMinimal M) :
    ¬ Interpretable Language.ring ℤ L₂ M := by
  rintro ⟨A, ⟨I⟩⟩
  obtain ⟨α, β, ψ, hOP⟩ :=
    I.exists_hasOrderProperty_of_hasOrderPropertyIn FirstOrder.Ring.hasOrderPropertyIn_intLeFormula
  exact hOP.not_isOmegaStable hSM.isOmegaStable

end StronglyMinimalNotInt

end StronglyMinimalOmegaStable

end FirstOrder.Language

section SharpnessCounterexamples

open FirstOrder FirstOrder.Language
open scoped PaperLib.NumberTheory.ArithmeticInterpretability

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private def ringSymbolsEquivFinFive : Language.ring.Symbols ≃ Fin 5 where
  toFun
    | .inl ⟨_, .add⟩ => 0 | .inl ⟨_, .mul⟩ => 1 | .inl ⟨_, .neg⟩ => 2
    | .inl ⟨_, .zero⟩ => 3 | .inl ⟨_, .one⟩ => 4 | .inr ⟨_, r⟩ => nomatch r
  invFun
    | 0 => .inl ⟨2, .add⟩ | 1 => .inl ⟨2, .mul⟩ | 2 => .inl ⟨1, .neg⟩
    | 3 => .inl ⟨0, .zero⟩ | 4 => .inl ⟨0, .one⟩
  left_inv
    | .inl ⟨_, .add⟩ => rfl | .inl ⟨_, .mul⟩ => rfl | .inl ⟨_, .neg⟩ => rfl
    | .inl ⟨_, .zero⟩ => rfl | .inl ⟨_, .one⟩ => rfl | .inr ⟨_, r⟩ => nomatch r
  right_inv | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl

private lemma countable_ring_symbols : Countable Language.ring.Symbols :=
  ringSymbolsEquivFinFive.injective.countable

namespace FirstOrder.Ring

/-- No algebraically closed field `K` interprets the ring `ℤ` (even with arbitrary parameters). -/
theorem not_interpretable_int_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] :
    ¬ Interpretable Language.ring ℤ Language.ring K := by
  have : Countable Language.ring.Symbols := countable_ring_symbols
  exact (FirstOrder.Field.isStronglyMinimal_of_isAlgClosed K).not_interpretable_int_ring

/-- The complex field `ℂ` does not interpret the ring `ℤ`. -/
theorem not_interpretable_int_complex : ¬ Interpretable Language.ring ℤ Language.ring ℂ :=
  not_interpretable_int_of_isAlgClosed ℂ

/-- The algebraic closure `AlgebraicClosure ℚ` does not interpret the ring `ℤ`. -/
theorem not_interpretable_int_algebraicClosure_rat :
    ¬ Interpretable Language.ring ℤ Language.ring (AlgebraicClosure ℚ) :=
  not_interpretable_int_of_isAlgClosed (AlgebraicClosure ℚ)

/-- No finite quotient ring `ZMod p` (`[NeZero p]`) interprets the ring `ℤ`. -/
theorem not_interpretable_int_zmod (p : ℕ) [NeZero p] :
    ¬ Interpretable Language.ring ℤ Language.ring (ZMod p) :=
  not_interpretable_of_finite_of_infinite

/-- The torsion-free divisible abelian group `Multiplicative ℚ` does not interpret the ring `ℤ`
in `Language.group`. -/
theorem not_interpretable_int_group_multiplicative_rat :
    ¬ Interpretable Language.ring ℤ Language.group (Multiplicative ℚ) := by
  have : Multiplicative ℚ ⊨ Theory.torsionFreeDivisibleGroup :=
    FirstOrder.Language.group.models_torsionFreeDivisibleGroup_multiplicative_rat
  exact (FirstOrder.Language.group.isStronglyMinimal_of_model_torsionFreeDivisibleGroup
    (Multiplicative ℚ)).not_interpretable_int_ring

/-- The finite symmetric group `Equiv.Perm (Fin 3)` does not interpret the ring `ℤ` in
`Language.group`. -/
theorem not_interpretable_int_group_perm_fin_three :
    ¬ Interpretable Language.ring ℤ Language.group (Equiv.Perm (Fin 3)) :=
  not_interpretable_of_finite_of_infinite

/-- The cyclic group `Multiplicative (ZMod 2)` of order $2$ does not interpret the ring `ℤ` in
`Language.group`. -/
theorem not_interpretable_int_group_multiplicative_zmod_two :
    ¬ Interpretable Language.ring ℤ Language.group (Multiplicative (ZMod 2)) :=
  not_interpretable_of_finite_of_infinite

end FirstOrder.Ring

/-- Sharpness of Julia Robinson's number-field hypothesis: `CharZero` alone does not force a field
to interpret `ℤ` (refuted by `ℂ`). -/
theorem not_forall_field_charZero_interpretable_int :
    ¬ ∀ (K : Type) [Field K] [CharZero K], Interpretable Language.ring ℤ Language.ring K :=
  fun h ↦ FirstOrder.Ring.not_interpretable_int_complex (h ℂ)

/-- Sharpness of Scanlon's infiniteness hypothesis: finite finitely generated fields of
characteristic `≠ 2` do not interpret `ℤ` (refuted by `ZMod 3`). -/
theorem not_forall_fg_field_char_ne_two_interpretable_int :
    ¬ ∀ (F : Type) [Field F] [Field.FG F],
        ringChar F ≠ 2 → Interpretable Language.ring ℤ Language.ring F := fun h ↦ by
  have : Field.FG (ZMod 3) := Field.FG.of_finite (ZMod 3)
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n 3]; decide
  exact FirstOrder.Ring.not_interpretable_int_zmod 3 (h (ZMod 3) hchar)

/-- Sharpness of Scanlon's finite-generation hypothesis: infinite fields of characteristic `≠ 2`
need not interpret `ℤ` (refuted by `ℂ`). -/
theorem not_forall_infinite_field_char_ne_two_interpretable_int :
    ¬ ∀ (F : Type) [Field F] [Infinite F],
        ringChar F ≠ 2 → Interpretable Language.ring ℤ Language.ring F := fun h ↦
  FirstOrder.Ring.not_interpretable_int_complex (h ℂ (by simp [ringChar.eq_zero]))

/-- Sharpness of AKNS's infiniteness hypothesis: finite finitely generated integral domains do not
interpret `ℤ` (refuted by `ZMod 2`). -/
theorem not_forall_fg_domain_interpretable_int :
    ¬ ∀ (R : Type) [CommRing R] [IsDomain R],
        IsFinitelyGeneratedRing R → Interpretable Language.ring ℤ Language.ring R := fun h ↦ by
  have hfg : IsFinitelyGeneratedRing (ZMod 2) :=
    ⟨Finset.univ, top_unique fun x _ ↦
      Subring.subset_closure (Finset.mem_coe.mpr (Finset.mem_univ x))⟩
  exact FirstOrder.Ring.not_interpretable_int_zmod 2 (h (ZMod 2) hfg)

/-- Sharpness of AKNS's finite-generation hypothesis: infinite integral domains need not interpret
`ℤ` (refuted by `ℂ`). -/
theorem not_forall_infinite_domain_interpretable_int :
    ¬ ∀ (R : Type) [CommRing R] [IsDomain R] [Infinite R],
        Interpretable Language.ring ℤ Language.ring R :=
  fun h ↦ FirstOrder.Ring.not_interpretable_int_complex (h ℂ)

/-- Sharpness of Noskov's non-virtually-abelian hypothesis: finitely generated solvable non-abelian
groups need not interpret `ℤ` (refuted by `Equiv.Perm (Fin 3)`). -/
theorem not_forall_fg_solvable_nonabelian_interpretable_int :
    ¬ ∀ (G : Type) [Group G] [Group.FG G] [Group.IsSolvable G],
        ¬ IsMulCommutative G → Interpretable Language.ring ℤ Language.group G := fun h ↦ by
  have : Group.FG (Equiv.Perm (Fin 3)) := ⟨Finset.univ, by simp⟩
  have : Group.IsSolvable (Equiv.Perm (Fin 3)) := Equiv.Perm.isSolvable (by simp)
  have hnc : ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := fun hc ↦ by
    have hEq := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0)
      (hc.is_comm.comm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2))
    revert hEq; decide
  exact FirstOrder.Ring.not_interpretable_int_group_perm_fin_three (h (Equiv.Perm (Fin 3)) hnc)

/-- Sharpness of Noskov's finite-generation and non-virtually-abelian hypotheses: infinite solvable
groups need not interpret `ℤ` (refuted by `Multiplicative ℚ`). -/
theorem not_forall_infinite_solvable_group_interpretable_int :
    ¬ ∀ (G : Type) [Group G] [Infinite G] [Group.IsSolvable G],
        Interpretable Language.ring ℤ Language.group G :=
  fun h ↦ FirstOrder.Ring.not_interpretable_int_group_multiplicative_rat (h (Multiplicative ℚ))

end SharpnessCounterexamples

end OrderPropertyAndStrongMinimality
