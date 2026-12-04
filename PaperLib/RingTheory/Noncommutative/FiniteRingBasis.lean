module

public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases

/-!
# Equational Language and Zero-Multiplication Finite Bases for Non-Unital Rings

This module introduces the first-order algebraic language `FirstOrder.Language.nonUnitalRing` of
non-unital associative rings (signature `{+, *, -, 0}`), its compatibility interface
`FirstOrder.NonUnitalRingLang.CompatibleNonUnitalRing`, and finite basability results for
subsingleton non-unital rings, arbitrary-cardinality zero-multiplication non-unital rings of prime
exponent, and the finite zero-multiplication rings `ZeroMulZMod p`.

## Main declarations

- `FirstOrder.nonUnitalRingFunc`, `FirstOrder.Language.nonUnitalRing`,
  `FirstOrder.Language.instIsAlgebraicNonUnitalRing`: first-order algebraic language of non-unital
  rings.
- `FirstOrder.NonUnitalRingLang.nurAddFunc`, `FirstOrder.NonUnitalRingLang.nurMulFunc`,
  `FirstOrder.NonUnitalRingLang.nurNegFunc`, `FirstOrder.NonUnitalRingLang.nurZeroFunc`,
  `FirstOrder.NonUnitalRingLang.nurAddTerm`, `FirstOrder.NonUnitalRingLang.nurMulTerm`,
  `FirstOrder.NonUnitalRingLang.nurNegTerm`, `FirstOrder.NonUnitalRingLang.nurZeroTerm`,
  `FirstOrder.NonUnitalRingLang.natSmulTerm`: function symbols and term constructors.
- `FirstOrder.NonUnitalRingLang.CompatibleNonUnitalRing`,
  `FirstOrder.NonUnitalRingLang.toNurStructure`,
  `FirstOrder.NonUnitalRingLang.compatibleOfNonUnitalRing`,
  `FirstOrder.NonUnitalRingLang.Equiv.ofCompatibleNonUnitalRing`,
  `FirstOrder.NonUnitalRingLang.isFinitelyBased_iff_of_compatibleNonUnitalRing`: canonical
  structure interpretation and compatibility transport.
- `NonUnitalRing.isFinitelyBased_of_subsingleton`: every subsingleton non-unital ring is finitely
  based.
- `NonUnitalRing.zeroMulPrimeBasis`,
  `NonUnitalRing.isBasisFor_zeroMulPrimeBasis_of_mul_eq_zero_prime_exponent`,
  `NonUnitalRing.isFinitelyBased_of_mul_eq_zero_prime_exponent`: explicit six-identity finite
  equational basis for every nontrivial zero-multiplication non-unital ring of prime exponent.
- `NonUnitalRing.ZeroMulZMod`, `NonUnitalRing.isBasisFor_zeroMulPrimeBasis_zeroMulZMod`,
  `NonUnitalRing.isFinitelyBased_zeroMulZMod`: finite prime-exponent zero-multiplication rings and
  their explicit finite equational bases.
-/

public section

universe u

/-! ### First-Order Language of Non-Unital Rings -/

namespace FirstOrder

/-- Function symbols of the first-order algebraic language of non-unital rings: binary addition
`+`, binary multiplication `*`, unary negation `-`, and nullary constant `0`. -/
inductive nonUnitalRingFunc : ℕ → Type
  | add : nonUnitalRingFunc 2
  | mul : nonUnitalRingFunc 2
  | neg : nonUnitalRingFunc 1
  | zero : nonUnitalRingFunc 0
  deriving DecidableEq

/-- The algebraic first-order language `{+, *, -, 0}` of non-unital rings. -/
@[expose] def Language.nonUnitalRing : Language.{0, 0} :=
  ⟨nonUnitalRingFunc, fun _ ↦ Empty⟩

/-- Definitional equality for `FirstOrder.Language.nonUnitalRing`. -/
theorem Language.nonUnitalRing_def :
    Language.nonUnitalRing = ⟨nonUnitalRingFunc, fun _ ↦ Empty⟩ := rfl

/-- `FirstOrder.Language.nonUnitalRing` has no relation symbols and is therefore algebraic. -/
instance Language.instIsAlgebraicNonUnitalRing : Language.nonUnitalRing.IsAlgebraic :=
  fun _ ↦ (inferInstance : IsEmpty Empty)

namespace NonUnitalRingLang

/-- Binary addition symbol in `FirstOrder.Language.nonUnitalRing`. -/
abbrev nurAddFunc : Language.nonUnitalRing.Functions 2 := nonUnitalRingFunc.add

/-- Binary multiplication symbol in `FirstOrder.Language.nonUnitalRing`. -/
abbrev nurMulFunc : Language.nonUnitalRing.Functions 2 := nonUnitalRingFunc.mul

/-- Unary negation symbol in `FirstOrder.Language.nonUnitalRing`. -/
abbrev nurNegFunc : Language.nonUnitalRing.Functions 1 := nonUnitalRingFunc.neg

/-- Nullary zero symbol in `FirstOrder.Language.nonUnitalRing`. -/
abbrev nurZeroFunc : Language.nonUnitalRing.Functions 0 := nonUnitalRingFunc.zero

/-- Syntactic addition term `s + t` in `FirstOrder.Language.nonUnitalRing`. -/
def nurAddTerm {α : Type*} (s t : Language.nonUnitalRing.Term α) :
    Language.nonUnitalRing.Term α :=
  Language.Term.func nurAddFunc ![s, t]

/-- Definitional equality for `nurAddTerm`. -/
theorem nurAddTerm_def {α : Type*} (s t : Language.nonUnitalRing.Term α) :
    nurAddTerm s t = Language.Term.func nurAddFunc ![s, t] := by
  rfl

/-- Syntactic multiplication term `s * t` in `FirstOrder.Language.nonUnitalRing`. -/
def nurMulTerm {α : Type*} (s t : Language.nonUnitalRing.Term α) :
    Language.nonUnitalRing.Term α :=
  Language.Term.func nurMulFunc ![s, t]

/-- Definitional equality for `nurMulTerm`. -/
theorem nurMulTerm_def {α : Type*} (s t : Language.nonUnitalRing.Term α) :
    nurMulTerm s t = Language.Term.func nurMulFunc ![s, t] := by
  rfl

/-- Syntactic negation term `-t` in `FirstOrder.Language.nonUnitalRing`. -/
def nurNegTerm {α : Type*} (t : Language.nonUnitalRing.Term α) :
    Language.nonUnitalRing.Term α :=
  Language.Term.func nurNegFunc ![t]

/-- Definitional equality for `nurNegTerm`. -/
theorem nurNegTerm_def {α : Type*} (t : Language.nonUnitalRing.Term α) :
    nurNegTerm t = Language.Term.func nurNegFunc ![t] := by
  rfl

/-- Syntactic nullary zero term `0` in `FirstOrder.Language.nonUnitalRing`. -/
def nurZeroTerm (α : Type*) : Language.nonUnitalRing.Term α :=
  Language.Term.func nurZeroFunc Fin.elim0

/-- Definitional equality for `nurZeroTerm`. -/
theorem nurZeroTerm_def (α : Type*) :
    nurZeroTerm α = Language.Term.func nurZeroFunc Fin.elim0 := by
  rfl

/-- Syntactic iterated addition `n • t` in `FirstOrder.Language.nonUnitalRing`. -/
def natSmulTerm {α : Type*} : ℕ → Language.nonUnitalRing.Term α → Language.nonUnitalRing.Term α
  | 0, _ => nurZeroTerm α
  | n + 1, t => nurAddTerm (natSmulTerm n t) t

/-- Zero multiple `0 • t` is `nurZeroTerm`. -/
@[simp] theorem natSmulTerm_zero {α : Type*} (t : Language.nonUnitalRing.Term α) :
    natSmulTerm 0 t = nurZeroTerm α := by
  rfl

/-- Successor multiple `(n + 1) • t` is `nurAddTerm (natSmulTerm n t) t`. -/
@[simp] theorem natSmulTerm_succ {α : Type*} (n : ℕ) (t : Language.nonUnitalRing.Term α) :
    natSmulTerm (n + 1) t = nurAddTerm (natSmulTerm n t) t := by
  rfl

/-- Compatibility class asserting that a `Language.nonUnitalRing.Structure` on `R` interprets
`nurAddFunc`, `nurMulFunc`, `nurNegFunc`, and `nurZeroFunc` as `+`, `*`, `-`, `0`. -/
class CompatibleNonUnitalRing (R : Type*) [Add R] [Mul R] [Neg R] [Zero R] extends
    Language.nonUnitalRing.Structure R where
  /-- Interpretation of `nurAddFunc` as `+`. -/
  funMap_add : ∀ x : Fin 2 → R, Language.Structure.funMap nurAddFunc x = x 0 + x 1
  /-- Interpretation of `nurMulFunc` as `*`. -/
  funMap_mul : ∀ x : Fin 2 → R, Language.Structure.funMap nurMulFunc x = x 0 * x 1
  /-- Interpretation of `nurNegFunc` as `-`. -/
  funMap_neg : ∀ x : Fin 1 → R, Language.Structure.funMap nurNegFunc x = -x 0
  /-- Interpretation of `nurZeroFunc` as `0`. -/
  funMap_zero : ∀ x : Fin 0 → R, Language.Structure.funMap nurZeroFunc x = 0

attribute [simp] CompatibleNonUnitalRing.funMap_add CompatibleNonUnitalRing.funMap_mul
  CompatibleNonUnitalRing.funMap_neg CompatibleNonUnitalRing.funMap_zero

/-- Realization of `nurAddTerm s t` in a compatible non-unital ring structure. -/
@[simp] theorem realize_nurAddTerm {R : Type*} [Add R] [Mul R] [Neg R] [Zero R]
    [CompatibleNonUnitalRing R] {α : Type*} (v : α → R)
    (s t : Language.nonUnitalRing.Term α) :
    (nurAddTerm s t).realize v = s.realize v + t.realize v := by
  simp [nurAddTerm, Language.Term.realize_func]

/-- Realization of `nurMulTerm s t` in a compatible non-unital ring structure. -/
@[simp] theorem realize_nurMulTerm {R : Type*} [Add R] [Mul R] [Neg R] [Zero R]
    [CompatibleNonUnitalRing R] {α : Type*} (v : α → R)
    (s t : Language.nonUnitalRing.Term α) :
    (nurMulTerm s t).realize v = s.realize v * t.realize v := by
  simp [nurMulTerm, Language.Term.realize_func]

/-- Realization of `nurNegTerm t` in a compatible non-unital ring structure. -/
@[simp] theorem realize_nurNegTerm {R : Type*} [Add R] [Mul R] [Neg R] [Zero R]
    [CompatibleNonUnitalRing R] {α : Type*} (v : α → R)
    (t : Language.nonUnitalRing.Term α) :
    (nurNegTerm t).realize v = -t.realize v := by
  simp [nurNegTerm, Language.Term.realize_func]

/-- Realization of `nurZeroTerm α` in a compatible non-unital ring structure. -/
@[simp] theorem realize_nurZeroTerm {R : Type*} [Add R] [Mul R] [Neg R] [Zero R]
    [CompatibleNonUnitalRing R] {α : Type*} (v : α → R) :
    (nurZeroTerm α).realize v = (0 : R) := by
  simp [nurZeroTerm, Language.Term.realize_func]

/-- Realization of `natSmulTerm n t` in a compatible additive-monoid structure. -/
@[simp] theorem realize_natSmulTerm {R : Type*} [AddMonoid R] [Mul R] [Neg R]
    [CompatibleNonUnitalRing R] {α : Type*} (v : α → R) (n : ℕ)
    (t : Language.nonUnitalRing.Term α) :
    (natSmulTerm n t).realize v = n • t.realize v := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, succ_nsmul]

/-- Canonical `Language.nonUnitalRing.Structure` on a type with `+`, `*`, `-`, and `0`. -/
@[expose, instance_reducible]
def toNurStructure (R : Type*) [Add R] [Mul R] [Neg R] [Zero R] :
    Language.nonUnitalRing.Structure R where
  funMap
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
    | .neg, x => -x 0
    | .zero, _ => 0
  RelMap r := Empty.elim r

/-- Canonical `CompatibleNonUnitalRing` instance backed by `toNurStructure R`. -/
@[expose, instance_reducible]
def compatibleOfNonUnitalRing (R : Type*) [Add R] [Mul R] [Neg R] [Zero R] :
    CompatibleNonUnitalRing R where
  toStructure := toNurStructure R
  funMap_add _ := rfl
  funMap_mul _ := rfl
  funMap_neg _ := rfl
  funMap_zero _ := rfl

/-- Canonical `Language.nonUnitalRing`-isomorphism between any compatible structure on `R` and the
canonical structure `toNurStructure R`. -/
def Equiv.ofCompatibleNonUnitalRing (R : Type*) [Add R] [Mul R] [Neg R] [Zero R]
    [s : CompatibleNonUnitalRing R] :
    @Language.Equiv Language.nonUnitalRing R R s.toStructure (toNurStructure R) :=
  @Language.Equiv.mk Language.nonUnitalRing R R s.toStructure (toNurStructure R)
    (_root_.Equiv.refl R)
    (fun {n} f x ↦ by
      cases f with
      | add => exact s.funMap_add x
      | mul => exact s.funMap_mul x
      | neg => exact s.funMap_neg x
      | zero => exact s.funMap_zero x)
    (fun r _ ↦ Empty.elim r)

/-- Evaluation of `Equiv.ofCompatibleNonUnitalRing` is the identity map. -/
@[simp] theorem Equiv.ofCompatibleNonUnitalRing_apply (R : Type*) [Add R] [Mul R] [Neg R] [Zero R]
    [s : CompatibleNonUnitalRing R] (x : R) :
    Equiv.ofCompatibleNonUnitalRing R x = x := by
  rfl

/-- Inverse evaluation of `Equiv.ofCompatibleNonUnitalRing` is the identity map. -/
@[simp] theorem Equiv.ofCompatibleNonUnitalRing_symm_apply (R : Type*) [Add R] [Mul R] [Neg R]
    [Zero R] [s : CompatibleNonUnitalRing R] (x : R) :
    (@Language.Equiv.symm Language.nonUnitalRing R R s.toStructure (toNurStructure R)
      (Equiv.ofCompatibleNonUnitalRing R)) x = x := by
  rfl

/-- Finite basability in any compatible `Language.nonUnitalRing`-structure on `R` is equivalent to
finite basability in `toNurStructure R`. -/
theorem isFinitelyBased_iff_of_compatibleNonUnitalRing (R : Type*) [Add R] [Mul R] [Neg R] [Zero R]
    [s : CompatibleNonUnitalRing R] :
    Language.IsFinitelyBased Language.nonUnitalRing R ↔
      @Language.IsFinitelyBased Language.nonUnitalRing R (toNurStructure R) :=
  @Language.Equiv.isFinitelyBased_iff Language.nonUnitalRing R R s.toStructure (toNurStructure R)
    (Equiv.ofCompatibleNonUnitalRing R)

end NonUnitalRingLang

end FirstOrder

/-! ### Finite Bases for Subsingleton and Zero-Multiplication Rings -/

namespace NonUnitalRing

open FirstOrder FirstOrder.Language FirstOrder.NonUnitalRingLang

/-- Every subsingleton non-unital ring is finitely based in `Language.nonUnitalRing`. -/
theorem isFinitelyBased_of_subsingleton {R : Type u} [NonUnitalRing R] [Subsingleton R] :
    @IsFinitelyBased Language.nonUnitalRing R (toNurStructure R) := by
  let _ : Language.nonUnitalRing.Structure R := toNurStructure R
  rw [isFinitelyBased_iff]
  have htheory : finEqTheory Language.nonUnitalRing R = Set.univ := by
    ext e
    simp only [mem_finEqTheory_iff, Set.mem_univ, iff_true, satisfiesEquation_iff]
    intro v
    exact Subsingleton.elim _ _
  rw [htheory]
  exact isFinitelyBasedTheory_univ

/-! #### Explicit Finite Basis for Prime-Exponent Zero-Multiplication Rings -/

section ZeroMulPrime

private abbrev eqAddAssoc : Language.nonUnitalRing.FinEquation :=
  ⟨3, nurAddTerm (nurAddTerm (Term.var 0) (Term.var 1)) (Term.var 2),
      nurAddTerm (Term.var 0) (nurAddTerm (Term.var 1) (Term.var 2))⟩

private abbrev eqAddComm : Language.nonUnitalRing.FinEquation :=
  ⟨2, nurAddTerm (Term.var 0) (Term.var 1), nurAddTerm (Term.var 1) (Term.var 0)⟩

private abbrev eqAddZero : Language.nonUnitalRing.FinEquation :=
  ⟨1, nurAddTerm (Term.var 0) (nurZeroTerm (Fin 1)), Term.var 0⟩

private abbrev eqAddNeg : Language.nonUnitalRing.FinEquation :=
  ⟨1, nurAddTerm (Term.var 0) (nurNegTerm (Term.var 0)), nurZeroTerm (Fin 1)⟩

private abbrev eqMulZero : Language.nonUnitalRing.FinEquation :=
  ⟨2, nurMulTerm (Term.var 0) (Term.var 1), nurZeroTerm (Fin 2)⟩

private abbrev eqPSmulZero (p : ℕ) : Language.nonUnitalRing.FinEquation :=
  ⟨1, natSmulTerm p (Term.var 0), nurZeroTerm (Fin 1)⟩

private def zeroMulPrimeAxiom (p : ℕ) : Fin 6 → Language.nonUnitalRing.FinEquation
  | ⟨0, _⟩ => eqAddAssoc
  | ⟨1, _⟩ => eqAddComm
  | ⟨2, _⟩ => eqAddZero
  | ⟨3, _⟩ => eqAddNeg
  | ⟨4, _⟩ => eqMulZero
  | ⟨5, _⟩ => eqPSmulZero p

private lemma zeroMulPrimeAxiom_injective (p : ℕ) : Function.Injective (zeroMulPrimeAxiom p) := by
  have hne35 : eqAddNeg ≠ eqPSmulZero p := by
    intro h
    simp only [eqAddNeg, eqPSmulZero, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h
    have h1 := h.1
    cases p with
    | zero => simp [nurAddTerm, nurZeroTerm] at h1
    | succ k =>
      simp only [natSmulTerm_succ, nurAddTerm, Language.Term.func.injEq, heq_eq_eq, true_and] at h1
      have harg := congrFun h1 1
      simp [nurNegTerm] at harg
  intro i j h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    first
    | exact (hne35 h).elim
    | exact (hne35 h.symm).elim
    | simp [zeroMulPrimeAxiom, eqAddAssoc, eqAddComm, eqAddZero, eqAddNeg, eqMulZero, eqPSmulZero,
        nurAddTerm, nurMulTerm, nurNegTerm, nurZeroTerm] at h

/-- Explicit six-identity finite equational basis for nontrivial zero-multiplication non-unital
rings of exponent `p`: addition associativity, addition commutativity, right additive identity,
right additive inverse, zero multiplication `x * y ≈ 0`, and exponent identity `p • x ≈ 0`. -/
def zeroMulPrimeBasis (p : ℕ) : Finset Language.nonUnitalRing.FinEquation :=
  Finset.univ.map ⟨zeroMulPrimeAxiom p, zeroMulPrimeAxiom_injective p⟩

/-- Membership characterization for `zeroMulPrimeBasis`. -/
@[simp] theorem mem_zeroMulPrimeBasis_iff {p : ℕ} {e : Language.nonUnitalRing.FinEquation} :
    e ∈ zeroMulPrimeBasis p ↔
      e = ⟨3, nurAddTerm (nurAddTerm (Term.var 0) (Term.var 1)) (Term.var 2),
            nurAddTerm (Term.var 0) (nurAddTerm (Term.var 1) (Term.var 2))⟩ ∨
      e = ⟨2, nurAddTerm (Term.var 0) (Term.var 1), nurAddTerm (Term.var 1) (Term.var 0)⟩ ∨
      e = ⟨1, nurAddTerm (Term.var 0) (nurZeroTerm (Fin 1)), Term.var 0⟩ ∨
      e = ⟨1, nurAddTerm (Term.var 0) (nurNegTerm (Term.var 0)), nurZeroTerm (Fin 1)⟩ ∨
      e = ⟨2, nurMulTerm (Term.var 0) (Term.var 1), nurZeroTerm (Fin 2)⟩ ∨
      e = ⟨1, natSmulTerm p (Term.var 0), nurZeroTerm (Fin 1)⟩ := by
  simp only [zeroMulPrimeBasis, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [zeroMulPrimeAxiom]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩

/-- `zeroMulPrimeBasis p` has cardinality `6` for every `p : ℕ`. -/
@[simp] theorem card_zeroMulPrimeBasis (p : ℕ) : (zeroMulPrimeBasis p).card = 6 := by
  simp [zeroMulPrimeBasis]

private def termCoeff {n : ℕ} : Language.nonUnitalRing.Term (Fin n) → (Fin n → ℤ)
  | .var i => Pi.single i 1
  | .func .add ts => termCoeff (ts 0) + termCoeff (ts 1)
  | .func .mul _ => 0
  | .func .neg ts => -termCoeff (ts 0)
  | .func .zero _ => 0

private lemma realize_eq_sum_termCoeff {M : Type*} [AddCommGroup M] [Mul M]
    [CompatibleNonUnitalRing M] (hmul : ∀ x y : M, x * y = 0) {n : ℕ}
    (t : Language.nonUnitalRing.Term (Fin n)) (v : Fin n → M) :
    t.realize v = ∑ i : Fin n, termCoeff t i • v i := by
  induction t with
  | var i =>
    simp only [Term.realize_var, termCoeff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  | func f ts ih =>
    rw [Term.realize_func]
    cases f with
    | add =>
      rw [CompatibleNonUnitalRing.funMap_add, ih 0, ih 1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [termCoeff, add_zsmul]
    | mul =>
      rw [CompatibleNonUnitalRing.funMap_mul, hmul]
      simp [termCoeff]
    | neg =>
      rw [CompatibleNonUnitalRing.funMap_neg, ih 0, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [termCoeff]
    | zero =>
      rw [CompatibleNonUnitalRing.funMap_zero]
      simp [termCoeff]

private lemma zeroMulPrimeBasis_subset_finEqTheory {R : Type u} [NonUnitalRing R]
    (hmul : ∀ x y : R, x * y = 0) {p : ℕ} (hexp : ∀ x : R, p • x = 0) :
    (zeroMulPrimeBasis p : Set Language.nonUnitalRing.FinEquation) ⊆
      @finEqTheory Language.nonUnitalRing R (toNurStructure R) := by
  let _ : CompatibleNonUnitalRing R := compatibleOfNonUnitalRing R
  intro e he
  simp only [Finset.mem_coe, mem_zeroMulPrimeBasis_iff] at he
  rw [mem_finEqTheory_iff, satisfiesEquation_iff]
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> intro v <;>
    simp [add_assoc, add_comm, hmul, hexp]

private lemma prime_dvd_of_zsmul_eq_zero {R : Type u} [AddCommGroup R]
    {p : ℕ} (hp : p.Prime) (hexp : ∀ x : R, p • x = 0)
    {a : R} (ha : a ≠ 0) {d : ℤ} (hd : d • a = 0) : (p : ℤ) ∣ d := by
  by_contra hndvd
  have hndvd_nat : ¬ p ∣ d.natAbs := fun h ↦ hndvd (Int.natCast_dvd.mpr h)
  have hcop : Nat.Coprime p d.natAbs := hp.coprime_iff_not_dvd.mpr hndvd_nat
  have hgcd : (Int.gcd d (p : ℤ) : ℤ) = 1 := by
    have hnat : Int.gcd d (p : ℤ) = 1 := by
      rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
      exact hcop
    exact_mod_cast hnat
  have hbez : d * Int.gcdA d (p : ℤ) + (p : ℤ) * Int.gcdB d (p : ℤ) = 1 := by
    rw [← Int.gcd_eq_gcd_ab, hgcd]
  have ha0 : a = 0 := by
    calc a = (1 : ℤ) • a := (one_zsmul a).symm
      _ = (Int.gcdA d (p : ℤ) * d + Int.gcdB d (p : ℤ) * (p : ℤ)) • a := by
            rw [mul_comm (Int.gcdA _ _), mul_comm (Int.gcdB _ _), hbez]
      _ = Int.gcdA d (p : ℤ) • (d • a) + Int.gcdB d (p : ℤ) • ((p : ℤ) • a) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = Int.gcdA d (p : ℤ) • 0 + Int.gcdB d (p : ℤ) • (p • a) := by rw [hd, natCast_zsmul]
      _ = 0 := by rw [hexp a, smul_zero, smul_zero, add_zero]
  exact ha ha0

private lemma model_satisfies_of_dvd_termCoeff {A : Type} [hA : Language.nonUnitalRing.Structure A]
    {p : ℕ}
    (hmod : ∀ e ∈ (zeroMulPrimeBasis p : Set Language.nonUnitalRing.FinEquation),
      SatisfiesEquation A e.2.1 e.2.2)
    {n : ℕ} {t₁ t₂ : Language.nonUnitalRing.Term (Fin n)}
    (hdvd : ∀ i : Fin n, (p : ℤ) ∣ termCoeff t₁ i - termCoeff t₂ i) :
    SatisfiesEquation A t₁ t₂ := by
  let _ : Add A := ⟨fun x y ↦ Structure.funMap nurAddFunc ![x, y]⟩
  let _ : Mul A := ⟨fun x y ↦ Structure.funMap nurMulFunc ![x, y]⟩
  let _ : Neg A := ⟨fun x ↦ Structure.funMap nurNegFunc ![x]⟩
  let _ : Zero A := ⟨Structure.funMap nurZeroFunc Fin.elim0⟩
  let _ : CompatibleNonUnitalRing A :=
    { toStructure := hA
      funMap_add := fun x ↦ by
        have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
        rw [hx]; rfl
      funMap_mul := fun x ↦ by
        have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
        rw [hx]; rfl
      funMap_neg := fun x ↦ by
        have hx : x = ![x 0] := by ext i; fin_cases i; rfl
        rw [hx]; rfl
      funMap_zero := fun x ↦ by
        have hx : x = Fin.elim0 := Subsingleton.elim _ _
        rw [hx]; rfl }
  have hmem (e : Language.nonUnitalRing.FinEquation) (he : e ∈ zeroMulPrimeBasis p) :
      SatisfiesEquation A e.2.1 e.2.2 := hmod e (Finset.mem_coe.mpr he)
  have hadd_assoc : ∀ a b c : A, a + b + c = a + (b + c) := fun a b c ↦ by
    have h := satisfiesEquation_iff.mp (hmem eqAddAssoc (by simp)) ![a, b, c]
    simpa only [realize_nurAddTerm, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
  have hadd_comm : ∀ a b : A, a + b = b + a := fun a b ↦ by
    have h := satisfiesEquation_iff.mp (hmem eqAddComm (by simp)) ![a, b]
    simpa only [realize_nurAddTerm, Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] using h
  have hadd_zero : ∀ a : A, a + 0 = a := fun a ↦ by
    have h := satisfiesEquation_iff.mp (hmem eqAddZero (by simp)) ![a]
    simpa only [realize_nurAddTerm, realize_nurZeroTerm, Term.realize_var,
      Matrix.cons_val_zero] using h
  have hadd_neg : ∀ a : A, a + -a = 0 := fun a ↦ by
    have h := satisfiesEquation_iff.mp (hmem eqAddNeg (by simp)) ![a]
    simpa only [realize_nurAddTerm, realize_nurNegTerm, realize_nurZeroTerm, Term.realize_var,
      Matrix.cons_val_zero] using h
  have hmul_zero : ∀ a b : A, a * b = 0 := fun a b ↦ by
    have h := satisfiesEquation_iff.mp (hmem eqMulZero (by simp)) ![a, b]
    simpa only [realize_nurMulTerm, realize_nurZeroTerm, Term.realize_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons] using h
  let _ : AddCommGroup A :=
    { add := (· + ·)
      zero := 0
      neg := (-·)
      add_assoc := hadd_assoc
      zero_add := fun a ↦ (hadd_comm 0 a).trans (hadd_zero a)
      add_zero := hadd_zero
      nsmul := nsmulRec
      zsmul := zsmulRec
      neg_add_cancel := fun a ↦ (hadd_comm (-a) a).trans (hadd_neg a)
      add_comm := hadd_comm }
  have hexpA : ∀ a : A, p • a = 0 := fun a ↦ by
    have h := satisfiesEquation_iff.mp (hmem (eqPSmulZero p) (by simp)) ![a]
    simpa only [realize_natSmulTerm, realize_nurZeroTerm, Term.realize_var, Matrix.cons_val_zero]
      using h
  rw [satisfiesEquation_iff]
  intro w
  rw [realize_eq_sum_termCoeff hmul_zero t₁ w, realize_eq_sum_termCoeff hmul_zero t₂ w]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases hdvd i with ⟨k, hk⟩
  rw [sub_eq_add_neg, ← sub_zsmul, hk, mul_comm, mul_zsmul, natCast_zsmul, hexpA (w i), smul_zero]

/-- For every nontrivial non-unital ring `R` with zero multiplication `x * y = 0` and prime
exponent `p`, the six-element set `zeroMulPrimeBasis p` is an equational basis for
`finEqTheory Language.nonUnitalRing R`. -/
theorem isBasisFor_zeroMulPrimeBasis_of_mul_eq_zero_prime_exponent
    {R : Type u} [NonUnitalRing R] [Nontrivial R]
    (hmul : ∀ x y : R, x * y = 0) {p : ℕ} (hp : p.Prime) (hexp : ∀ x : R, p • x = 0) :
    IsBasisFor (zeroMulPrimeBasis p : Set Language.nonUnitalRing.FinEquation)
      (@finEqTheory Language.nonUnitalRing R (toNurStructure R)) := by
  let _ : CompatibleNonUnitalRing R := compatibleOfNonUnitalRing R
  rw [isBasisFor_iff]
  refine ⟨zeroMulPrimeBasis_subset_finEqTheory hmul hexp, fun e he ↦ ?_⟩
  rcases e with ⟨n, t₁, t₂⟩
  rw [mem_finEqTheory_iff] at he
  rw [derives_fin_iff_forall_modelsFinEquations_zero.{0}]
  intro A hA
  have hdvd : ∀ i : Fin n, (p : ℤ) ∣ termCoeff t₁ i - termCoeff t₂ i := by
    intro i
    obtain ⟨a, ha⟩ := exists_ne (0 : R)
    have hval := satisfiesEquation_iff.mp he (Pi.single i a)
    rw [realize_eq_sum_termCoeff hmul t₁, realize_eq_sum_termCoeff hmul t₂] at hval
    have hsum (t : Language.nonUnitalRing.Term (Fin n)) :
        ∑ j : Fin n, termCoeff t j • (Pi.single i a : Fin n → R) j = termCoeff t i • a := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hsum t₁, hsum t₂] at hval
    have hdiff : (termCoeff t₁ i - termCoeff t₂ i) • a = 0 := by
      rw [sub_zsmul, hval, add_neg_cancel]
    exact prime_dvd_of_zsmul_eq_zero hp hexp ha hdiff
  exact @model_satisfies_of_dvd_termCoeff A A.str p (mem_modelsFinEquations_iff.mp hA) n t₁ t₂ hdvd

/-- Every nontrivial non-unital ring of prime exponent `p` with identically zero multiplication is
finitely based in `Language.nonUnitalRing`. -/
theorem isFinitelyBased_of_mul_eq_zero_prime_exponent
    {R : Type u} [NonUnitalRing R] [Nontrivial R]
    (hmul : ∀ x y : R, x * y = 0) {p : ℕ} (hp : p.Prime) (hexp : ∀ x : R, p • x = 0) :
    @IsFinitelyBased Language.nonUnitalRing R (toNurStructure R) := by
  let _ : Language.nonUnitalRing.Structure R := toNurStructure R
  rw [isFinitelyBased_iff, isFinitelyBasedTheory_iff]
  exact ⟨zeroMulPrimeBasis p,
    isBasisFor_zeroMulPrimeBasis_of_mul_eq_zero_prime_exponent hmul hp hexp⟩

end ZeroMulPrime

/-! #### The Finite Zero-Multiplication Ring `ZeroMulZMod p` -/

/-- The additive group `ZMod p` equipped with zero multiplication, forming a non-unital ring of
exponent `p`. -/
@[ext]
structure ZeroMulZMod (p : ℕ) where
  /-- Underlying element of `ZMod p`. -/
  val : ZMod p
  deriving DecidableEq

namespace ZeroMulZMod

/-- Canonical `NonUnitalRing` structure on `ZeroMulZMod p` with inherited addition and zero
multiplication. -/
instance instNonUnitalRing (p : ℕ) : NonUnitalRing (ZeroMulZMod p) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := by ext; exact add_assoc x.val y.val z.val
  zero := ⟨0⟩
  zero_add x := by ext; exact zero_add x.val
  add_zero x := by ext; exact add_zero x.val
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := by ext; exact zero_nsmul x.val
  nsmul_succ n x := by ext; exact succ_nsmul x.val n
  neg x := ⟨-x.val⟩
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := by ext; exact zero_zsmul x.val
  zsmul_succ' n x := by
    ext
    change ((n + 1 : ℕ) : ℤ) • x.val = ((n : ℕ) : ℤ) • x.val + x.val
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul]
  zsmul_neg' n x := by
    ext
    change Int.negSucc n • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel x := by ext; exact neg_add_cancel x.val
  add_comm x y := by ext; exact add_comm x.val y.val
  mul _ _ := ⟨0⟩
  mul_assoc _ _ _ := rfl
  left_distrib _ _ _ := by ext; exact (add_zero (0 : ZMod p)).symm
  right_distrib _ _ _ := by ext; exact (add_zero (0 : ZMod p)).symm
  zero_mul _ := rfl
  mul_zero _ := rfl

/-- `ZeroMulZMod p` is finite whenever `p ≠ 0`. -/
instance instFinite (p : ℕ) [NeZero p] : Finite (ZeroMulZMod p) :=
  Finite.of_injective ZeroMulZMod.val fun _ _ h ↦ ZeroMulZMod.ext h

/-- Addition in `ZeroMulZMod p` acts on `.val`. -/
@[simp] theorem zmodZero_val_add {p : ℕ} (x y : ZeroMulZMod p) : (x + y).val = x.val + y.val := rfl

/-- Multiplication in `ZeroMulZMod p` has underlying value `0`. -/
@[simp] theorem zmodZero_val_mul {p : ℕ} (x y : ZeroMulZMod p) : (x * y).val = 0 := rfl

/-- Negation in `ZeroMulZMod p` acts on `.val`. -/
@[simp] theorem zmodZero_val_neg {p : ℕ} (x : ZeroMulZMod p) : (-x).val = -x.val := rfl

/-- Zero in `ZeroMulZMod p` has underlying value `0`. -/
@[simp] theorem zmodZero_val_zero (p : ℕ) : (0 : ZeroMulZMod p).val = 0 := rfl

/-- Natural scalar multiplication in `ZeroMulZMod p` acts on `.val`. -/
@[simp] theorem zmodZero_val_nsmul {p : ℕ} (n : ℕ) (x : ZeroMulZMod p) :
    (n • x).val = n • x.val := rfl

/-- Multiplication in `ZeroMulZMod p` is identically zero. -/
@[simp] theorem zmodZero_mul_eq_zero {p : ℕ} (x y : ZeroMulZMod p) : x * y = 0 := rfl

/-- Every element of `ZeroMulZMod p` satisfies `p • x = 0`. -/
@[simp] theorem char_nsmul_eq_zero {p : ℕ} (x : ZeroMulZMod p) : p • x = 0 := by
  ext
  rw [zmodZero_val_nsmul, zmodZero_val_zero, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end ZeroMulZMod

/-- For every prime `p`, `zeroMulPrimeBasis p` is an equational basis for `ZeroMulZMod p`. -/
theorem isBasisFor_zeroMulPrimeBasis_zeroMulZMod {p : ℕ} (hp : p.Prime) :
    IsBasisFor (zeroMulPrimeBasis p : Set Language.nonUnitalRing.FinEquation)
      (@finEqTheory Language.nonUnitalRing (ZeroMulZMod p) (toNurStructure (ZeroMulZMod p))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hnt : Nontrivial (ZeroMulZMod p) :=
    ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg ZeroMulZMod.val h)⟩⟩
  exact isBasisFor_zeroMulPrimeBasis_of_mul_eq_zero_prime_exponent
    ZeroMulZMod.zmodZero_mul_eq_zero hp ZeroMulZMod.char_nsmul_eq_zero

/-- For every prime `p`, the finite non-unital ring `ZeroMulZMod p` is finitely based in
`Language.nonUnitalRing`. -/
theorem isFinitelyBased_zeroMulZMod {p : ℕ} (hp : p.Prime) :
    @IsFinitelyBased Language.nonUnitalRing (ZeroMulZMod p) (toNurStructure (ZeroMulZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hnt : Nontrivial (ZeroMulZMod p) :=
    ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg ZeroMulZMod.val h)⟩⟩
  exact isFinitelyBased_of_mul_eq_zero_prime_exponent
    ZeroMulZMod.zmodZero_mul_eq_zero hp ZeroMulZMod.char_nsmul_eq_zero

end NonUnitalRing
