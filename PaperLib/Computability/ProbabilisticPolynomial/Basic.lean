module

public import PaperLib.Computability.Circuit.Monotone
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic Polynomials over Commutative Rings, Multilinearization, and Exact Degree Bounds

Develops the foundational algebraic and probabilistic theory of probabilistic polynomials
representing Boolean functions $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ over arbitrary
commutative semirings and commutative rings:

- **Boolean hypercube evaluation**: `Computability.boolBit`, `Computability.boolPoint`,
  `Computability.evalCube`, coordinate pullback via `MvPolynomial.rename`, ring homomorphism
  transfer via `MvPolynomial.map`, and Hamming-weight summation on $\{0, 1\}^\iota$.
- **Multilinear reduction and sparse multilinear polynomials**:
  `Computability.HasMultilinearSupport`, `Computability.multilinExp`, `Computability.multilinPoly`,
  hypercube evaluation invariance, total-degree non-increase, binomial monomial-count upper bound
  $\sum_{k=0}^d \binom{|\iota|}{k}$, constructive sparse multilinear representation
  `Computability.setMonomial` / `Computability.sparseToMvPoly` / `Computability.mulSparse`, and
  explicit monomial-operation bounds.
- **Probabilistic polynomials**: `Computability.IsProbabilisticPoly` over Mathlib's `PMF`,
  uniform finite-sample-space constructors `Computability.uniformPMF` and
  `Computability.uniformSamplePMF`, monotonicity, multilinearization, base-change along arbitrary
  ring homomorphisms $\varphi : R \to+* S$ (in particular $\mathbb{Z} \to+* R$, transferring
  integer probabilistic polynomials to every commutative ring and every field), Boolean negation,
  conjunction, zero-error characterization, and constant degree-$0$ coin-flip polynomials for
  $\varepsilon \ge 1 / 2$.
- **Exact cube interpolation and zero-error degree bounds**: exact indicator polynomials
  `Computability.cubeIndicatorPoly`, exact representation `Computability.exactCubePoly`,
  the coordinate-flip alternating hypercube identity, exact degree $|\iota|$ lower bound for
  Boolean conjunction over every nontrivial commutative ring, exact degree $2k + 1$ for odd
  majority over characteristic-zero commutative rings, and the sharp characteristic-$2$ separation
  showing three-variable majority over $\mathbb{Z}/2\mathbb{Z}$ has degree $2 < 3$.

## Main declarations

- `Computability.boolBit`, `Computability.boolPoint`, `Computability.evalCube`
- `Computability.HasMultilinearSupport`, `Computability.multilinPoly`,
  `Computability.card_support_le_sum_choose_of_hasMultilinearSupport`
- `Computability.setMonomial`, `Computability.sparseToMvPoly`, `Computability.mulSparse`
- `Computability.uniformPMF`, `Computability.uniformSamplePMF`,
  `Computability.IsProbabilisticPoly`
- `Computability.IsProbabilisticPoly.mapRingHom`, `Computability.IsProbabilisticPoly.ofInt`,
  `Computability.IsProbabilisticPoly.multilin`, `Computability.IsProbabilisticPoly.compl`,
  `Computability.IsProbabilisticPoly.and_mul`, `Computability.isProbabilisticPoly_coinFlip`
- `Computability.exactCubePoly`, `Computability.isProbabilisticPoly_exactCubePoly`,
  `Computability.totalDegree_ge_card_of_evalCube_boolAll`,
  `Computability.totalDegree_ge_odd_of_evalCube_majority_charZero`,
  `Computability.majorityThreeZModTwoPoly`
-/

public section

namespace Computability

open scoped BigOperators ENNReal

section BoolBitAndHypercube

/-- Embeds a Boolean value into a `{0, 1}` carrier, sending `false` to `0` and `true` to `1`. -/
def boolBit (R : Type*) [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

/-- Definitional unfolding of `Computability.boolBit`. -/
lemma boolBit_def (R : Type*) [Zero R] [One R] (b : Bool) :
    boolBit R b = if b then 1 else 0 := by rfl

/-- `boolBit` sends `false` to `0`. -/
@[simp, grind =]
lemma boolBit_false (R : Type*) [Zero R] [One R] : boolBit R false = 0 := by rfl

/-- `boolBit` sends `true` to `1`. -/
@[simp, grind =]
lemma boolBit_true (R : Type*) [Zero R] [One R] : boolBit R true = 1 := by rfl

/-- Over a nontrivial semiring, `boolBit` is injective. -/
lemma boolBit_injective (R : Type*) [Semiring R] [Nontrivial R] :
    Function.Injective (boolBit R) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact absurd h zero_ne_one
  · exact absurd h.symm zero_ne_one
  · rfl

/-- Any ring homomorphism preserves `boolBit`. -/
@[simp, grind =]
lemma map_boolBit {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (φ : R →+* S) (b : Bool) : φ (boolBit R b) = boolBit S b := by cases b <;> simp

/-- `boolBit` converts Boolean conjunction into multiplication. -/
@[simp, grind =]
lemma boolBit_and (R : Type*) [MulZeroOneClass R] (a b : Bool) :
    boolBit R (a && b) = boolBit R a * boolBit R b := by cases a <;> cases b <;> simp

/-- `boolBit` converts Boolean negation into `1 - x` in any ring. -/
lemma boolBit_not (R : Type*) [Ring R] (b : Bool) :
    boolBit R (!b) = 1 - boolBit R b := by cases b <;> simp

/-- Every positive power of `boolBit R b` equals `boolBit R b`. -/
lemma boolBit_pow (R : Type*) [Semiring R] (b : Bool) {k : ℕ} (hk : 0 < k) :
    boolBit R b ^ k = boolBit R b := by
  cases b
  · simp [zero_pow (Nat.ne_of_gt hk)]
  · simp

/-- Over any characteristic-$2$ semiring, `boolBit` converts `bne` into ring addition. -/
lemma boolBit_bne_of_charTwo (R : Type*) [Semiring R] [CharP R 2] (a b : Bool) :
    boolBit R (bne a b) = boolBit R a + boolBit R b := by
  cases a <;> cases b
  · simp
  · simp
  · simp
  · simp only [bne_self_eq_false, boolBit_false, boolBit_true]
    exact_mod_cast (CharP.cast_eq_zero R 2).symm

/-- Embeds a Boolean assignment `x : ι → Bool` as the `{0, 1}`-valued vector in `ι → R`. -/
def boolPoint (R : Type*) [Zero R] [One R] {ι : Type*} (x : ι → Bool) : ι → R :=
  fun i ↦ boolBit R (x i)

/-- Definitional unfolding of `Computability.boolPoint`. -/
lemma boolPoint_def (R : Type*) [Zero R] [One R] {ι : Type*} (x : ι → Bool) :
    boolPoint R x = fun i ↦ boolBit R (x i) := by rfl

/-- Coordinatewise evaluation of `boolPoint`. -/
@[simp, grind =]
lemma boolPoint_apply (R : Type*) [Zero R] [One R] {ι : Type*} (x : ι → Bool) (i : ι) :
    boolPoint R x i = boolBit R (x i) := by rfl

/-- Precomposing a Boolean assignment with `π` commutes with `boolPoint`. -/
@[simp, grind =]
lemma boolPoint_comp (R : Type*) [Zero R] [One R] {ι κ : Type*} (x : ι → Bool) (π : κ → ι) :
    boolPoint R (x ∘ π) = boolPoint R x ∘ π := by rfl

/-- Summing `boolPoint R x` over a finite index type gives
`(BooleanCircuit.hammingWeight x : R)`. -/
lemma sum_boolPoint_eq_hammingWeight (R : Type*) [AddCommMonoidWithOne R] {ι : Type*} [Fintype ι]
    (x : ι → Bool) :
    ∑ i : ι, boolPoint R x i = (BooleanCircuit.hammingWeight x : R) := by
  rw [BooleanCircuit.hammingWeight_def]
  simp only [boolPoint_apply, boolBit_def, Finset.sum_boole]

/-- Evaluates `p : MvPolynomial ι R` at the `{0, 1}`-point attached to `x : ι → Bool`. -/
def evalCube {R : Type*} [CommSemiring R] {ι : Type*} (p : MvPolynomial ι R) (x : ι → Bool) : R :=
  MvPolynomial.eval (boolPoint R x) p

/-- Definitional unfolding of `Computability.evalCube`. -/
lemma evalCube_def {R : Type*} [CommSemiring R] {ι : Type*} (p : MvPolynomial ι R)
    (x : ι → Bool) : evalCube p x = MvPolynomial.eval (boolPoint R x) p := by rfl

/-- `evalCube` on a constant polynomial `C c`. -/
@[simp, grind =]
lemma evalCube_C {R : Type*} [CommSemiring R] {ι : Type*} (c : R) (x : ι → Bool) :
    evalCube (MvPolynomial.C c) x = c := by simp [evalCube]

/-- `evalCube` on a coordinate variable `X i`. -/
@[simp, grind =]
lemma evalCube_X {R : Type*} [CommSemiring R] {ι : Type*} (i : ι) (x : ι → Bool) :
    evalCube (MvPolynomial.X i : MvPolynomial ι R) x = boolBit R (x i) := by simp [evalCube]

/-- `evalCube` on `0`. -/
@[simp, grind =]
lemma evalCube_zero {R : Type*} [CommSemiring R] {ι : Type*} (x : ι → Bool) :
    evalCube (0 : MvPolynomial ι R) x = 0 := by simp [evalCube]

/-- `evalCube` on `1`. -/
@[simp, grind =]
lemma evalCube_one {R : Type*} [CommSemiring R] {ι : Type*} (x : ι → Bool) :
    evalCube (1 : MvPolynomial ι R) x = 1 := by simp [evalCube]

/-- `evalCube` preserves addition. -/
@[simp, grind =]
lemma evalCube_add {R : Type*} [CommSemiring R] {ι : Type*} (p q : MvPolynomial ι R)
    (x : ι → Bool) : evalCube (p + q) x = evalCube p x + evalCube q x := by simp [evalCube]

/-- `evalCube` preserves multiplication. -/
@[simp, grind =]
lemma evalCube_mul {R : Type*} [CommSemiring R] {ι : Type*} (p q : MvPolynomial ι R)
    (x : ι → Bool) : evalCube (p * q) x = evalCube p x * evalCube q x := by simp [evalCube]

/-- `evalCube` preserves negation over a commutative ring. -/
@[simp, grind =]
lemma evalCube_neg {R : Type*} [CommRing R] {ι : Type*} (p : MvPolynomial ι R) (x : ι → Bool) :
    evalCube (-p) x = -evalCube p x := by simp [evalCube]

/-- `evalCube` preserves subtraction over a commutative ring. -/
@[simp, grind =]
lemma evalCube_sub {R : Type*} [CommRing R] {ι : Type*} (p q : MvPolynomial ι R)
    (x : ι → Bool) : evalCube (p - q) x = evalCube p x - evalCube q x := by simp [evalCube]

/-- `evalCube` preserves powers. -/
@[simp, grind =]
lemma evalCube_pow {R : Type*} [CommSemiring R] {ι : Type*} (p : MvPolynomial ι R) (k : ℕ)
    (x : ι → Bool) : evalCube (p ^ k) x = evalCube p x ^ k := by simp [evalCube]

/-- `evalCube` commutes with finite sums. -/
lemma evalCube_finset_sum {R : Type*} [CommSemiring R] {ι α : Type*} (s : Finset α)
    (f : α → MvPolynomial ι R) (x : ι → Bool) :
    evalCube (∑ a ∈ s, f a) x = ∑ a ∈ s, evalCube (f a) x := by simp [evalCube, map_sum]

/-- `evalCube` commutes with finite products. -/
lemma evalCube_finset_prod {R : Type*} [CommSemiring R] {ι α : Type*} (s : Finset α)
    (f : α → MvPolynomial ι R) (x : ι → Bool) :
    evalCube (∏ a ∈ s, f a) x = ∏ a ∈ s, evalCube (f a) x := by simp [evalCube, map_prod]

/-- Renaming variables via `π : κ → ι` pulls back hypercube evaluation along `x ↦ x ∘ π`. -/
@[simp, grind =]
lemma evalCube_rename {R : Type*} [CommSemiring R] {ι κ : Type*} (π : κ → ι)
    (p : MvPolynomial κ R) (x : ι → Bool) :
    evalCube (MvPolynomial.rename π p) x = evalCube p (x ∘ π) := by
  rw [evalCube, evalCube, MvPolynomial.eval_rename, boolPoint_comp]

/-- Evaluating a single monomial `monomial m c` on `{0, 1}^ι`. -/
lemma evalCube_monomial {R : Type*} [CommSemiring R] {ι : Type*} (m : ι →₀ ℕ) (c : R)
    (x : ι → Bool) :
    evalCube (MvPolynomial.monomial m c) x =
      if ∀ i ∈ m.support, x i = true then c else 0 := by
  rw [evalCube, MvPolynomial.eval_monomial]
  by_cases h : ∀ i ∈ m.support, x i = true
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]
    have hprod : m.prod (fun i k ↦ boolPoint R x i ^ k) = 1 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hx : x i = true := h i hi
      simp [hx]
    rw [hprod, mul_one]
  · rw [ite_eq_right_iff.mpr fun hyes ↦ absurd hyes h]
    push Not at h
    rcases h with ⟨i₀, hi₀, hx₀⟩
    have hxfalse : x i₀ = false := Bool.eq_false_iff.mpr hx₀
    have hk₀ : 0 < m i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)
    rw [Finsupp.prod]
    have hzero : ∏ i ∈ m.support, boolPoint R x i ^ m i = 0 :=
      Finset.prod_eq_zero hi₀ (by simp [hxfalse, zero_pow (Nat.ne_of_gt hk₀)])
    rw [hzero, mul_zero]

/-- Mapping coefficients along a ring homomorphism `φ : R →+* S` commutes with `evalCube`. -/
@[simp, grind =]
lemma evalCube_map {R S : Type*} [CommSemiring R] [CommSemiring S] {ι : Type*}
    (φ : R →+* S) (p : MvPolynomial ι R) (x : ι → Bool) :
    evalCube (MvPolynomial.map φ p) x = φ (evalCube p x) := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, evalCube_finset_sum, evalCube_finset_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.map_monomial, evalCube_monomial, evalCube_monomial]
  by_cases h : ∀ i ∈ m.support, x i = true
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot,
      ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]
  · rw [ite_eq_right_iff.mpr fun hyes ↦ absurd hyes h,
      ite_eq_right_iff.mpr fun hyes ↦ absurd hyes h, map_zero]

/-- Mapping coefficients along `φ : R →+* S` never increases `MvPolynomial.totalDegree`. -/
lemma totalDegree_map_ringHom_le {R S : Type*} [CommSemiring R] [CommSemiring S] {ι : Type*}
    (φ : R →+* S) (p : MvPolynomial ι R) :
    (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [MvPolynomial.map_monomial]
  exact (MvPolynomial.totalDegree_monomial_le m (φ (p.coeff m))).trans
    (MvPolynomial.le_totalDegree hm)

end BoolBitAndHypercube

section MultilinearAndSparse

private lemma finsupp_finset_sum_apply {α M γ : Type*} [AddCommMonoid M]
    (s : Finset γ) (g : γ → α →₀ M) (a : α) :
    (∑ c ∈ s, g c) a = ∑ c ∈ s, g c a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert c₀ s hc₀ ih =>
    rw [Finset.sum_insert hc₀, Finset.sum_insert hc₀, Finsupp.coe_add, Pi.add_apply, ih]

/-- Every nonzero monomial has exponents in `{0, 1}`. -/
def HasMultilinearSupport {R : Type*} [CommSemiring R] {ι : Type*}
    (p : MvPolynomial ι R) : Prop :=
  ∀ m ∈ p.support, ∀ i : ι, m i ≤ 1

/-- Definitional unfolding of `Computability.HasMultilinearSupport`. -/
lemma hasMultilinearSupport_def {R : Type*} [CommSemiring R] {ι : Type*}
    (p : MvPolynomial ι R) :
    HasMultilinearSupport p = ∀ m ∈ p.support, ∀ i : ι, m i ≤ 1 := by rfl

/-- Compresses an exponent multi-index `m : ι →₀ ℕ` to `{0, 1}` coordinates via `k ↦ min k 1`. -/
noncomputable def multilinExp {ι : Type*} (m : ι →₀ ℕ) : ι →₀ ℕ :=
  m.mapRange (fun k ↦ min k 1) rfl

/-- Definitional unfolding of `Computability.multilinExp`. -/
lemma multilinExp_def {ι : Type*} (m : ι →₀ ℕ) :
    multilinExp m = m.mapRange (fun k ↦ min k 1) rfl := by rfl

/-- Coordinatewise value of `multilinExp`. -/
@[simp, grind =]
lemma multilinExp_apply {ι : Type*} (m : ι →₀ ℕ) (i : ι) :
    multilinExp m i = min (m i) 1 := by rfl

/-- `multilinExp` preserves coordinate support. -/
@[simp, grind =]
lemma support_multilinExp {ι : Type*} (m : ι →₀ ℕ) :
    (multilinExp m).support = m.support := by
  ext i; simp only [Finsupp.mem_support_iff, multilinExp_apply]; omega

/-- Every coordinate of `multilinExp m` is at most `1`. -/
lemma multilinExp_le_one {ι : Type*} (m : ι →₀ ℕ) (i : ι) :
    multilinExp m i ≤ 1 := Nat.min_le_right _ _

/-- The weight `(multilinExp m).sum (fun _ ↦ id)` is at most `m.sum (fun _ k ↦ k)`. -/
lemma sum_multilinExp_le {ι : Type*} (m : ι →₀ ℕ) :
    (multilinExp m).sum (fun _ ↦ id) ≤ m.sum (fun _ k ↦ k) := by
  classical
  simp only [Finsupp.sum, support_multilinExp, multilinExp_apply, id_eq]
  exact Finset.sum_le_sum fun i _ ↦ Nat.min_le_left _ _

/-- Multilinearizes `p : MvPolynomial ι R` by replacing positive exponents $x_i^k$ with $x_i^1$. -/
noncomputable def multilinPoly {R : Type*} [CommSemiring R] {ι : Type*}
    (p : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ m ∈ p.support, MvPolynomial.monomial (multilinExp m) (p.coeff m)

/-- Definitional unfolding of `Computability.multilinPoly`. -/
lemma multilinPoly_def {R : Type*} [CommSemiring R] {ι : Type*} (p : MvPolynomial ι R) :
    multilinPoly p = ∑ m ∈ p.support, MvPolynomial.monomial (multilinExp m) (p.coeff m) := by rfl

/-- Multilinearization preserves hypercube evaluation at every point of `{0, 1}^ι`. -/
@[simp, grind =]
lemma evalCube_multilinPoly {R : Type*} [CommSemiring R] {ι : Type*}
    (p : MvPolynomial ι R) (x : ι → Bool) :
    evalCube (multilinPoly p) x = evalCube p x := by
  classical
  rw [multilinPoly_def, evalCube_finset_sum]
  conv_rhs => rw [p.as_sum, evalCube_finset_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [evalCube_monomial, evalCube_monomial, support_multilinExp]

/-- Multilinearization never increases total degree. -/
lemma totalDegree_multilinPoly_le {R : Type*} [CommSemiring R] {ι : Type*}
    (p : MvPolynomial ι R) : (multilinPoly p).totalDegree ≤ p.totalDegree := by
  classical
  rw [multilinPoly_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  exact (MvPolynomial.totalDegree_monomial_le (multilinExp m) (p.coeff m)).trans
    ((sum_multilinExp_le m).trans (MvPolynomial.le_totalDegree hm))

/-- Every multilinearized polynomial has multilinear support. -/
lemma hasMultilinearSupport_multilinPoly {R : Type*} [CommSemiring R] {ι : Type*}
    (p : MvPolynomial ι R) : HasMultilinearSupport (multilinPoly p) := by
  classical
  intro m hm i
  rw [multilinPoly_def] at hm
  have hmem : ∃ m₀ ∈ p.support,
      m ∈ (MvPolynomial.monomial (multilinExp m₀) (p.coeff m₀)).support := by
    by_contra hno
    push Not at hno
    have hzero :
        (∑ m₀ ∈ p.support, MvPolynomial.monomial (multilinExp m₀) (p.coeff m₀)).coeff m = 0 := by
      rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun m₀ hm₀ ↦ MvPolynomial.notMem_support_iff.mp (hno m₀ hm₀)
    exact MvPolynomial.mem_support_iff.mp hm hzero
  rcases hmem with ⟨m₀, _, hm₀⟩
  have hc := MvPolynomial.mem_support_iff.mp hm₀
  rw [MvPolynomial.coeff_monomial] at hc
  split_ifs at hc with hmeq
  · subst hmeq; exact multilinExp_le_one m₀ i
  · exact absurd rfl hc

/-- A multilinear polynomial of total degree at most `d` over `ι` has at most
`∑ k ∈ range (d + 1), (Fintype.card ι).choose k` nonzero monomials. -/
theorem card_support_le_sum_choose_of_hasMultilinearSupport {R : Type*} [CommSemiring R]
    {ι : Type*} [Fintype ι] {p : MvPolynomial ι R} {d : ℕ}
    (hmult : HasMultilinearSupport p) (hdeg : p.totalDegree ≤ d) :
    p.support.card ≤ ∑ k ∈ Finset.range (d + 1), (Fintype.card ι).choose k := by
  classical
  let target : Finset (Finset ι) :=
    (Finset.univ : Finset ι).powerset.filter fun S ↦ S.card ≤ d
  have hinj : ∀ m₁ ∈ p.support, ∀ m₂ ∈ p.support, m₁.support = m₂.support → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ hsupp; ext i
    by_cases hi : i ∈ m₁.support
    · have hi₂ : i ∈ m₂.support := hsupp ▸ hi
      have h1pos : 0 < m₁ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have h2pos : 0 < m₂ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₂)
      have h1le := hmult m₁ hm₁ i
      have h2le := hmult m₂ hm₂ i
      omega
    · have hi₂ : i ∉ m₂.support := fun h2 ↦ hi (hsupp.symm ▸ h2)
      rw [Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hi₂]
  have hmaps : ∀ m ∈ p.support, m.support ∈ target := by
    intro m hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    have hcard_le : m.support.card ≤ m.sum (fun _ k ↦ k) := by
      rw [Finsupp.sum]
      calc m.support.card = ∑ _i ∈ m.support, 1 := by simp
        _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi ↦
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    exact hcard_le.trans ((MvPolynomial.le_totalDegree hm).trans hdeg)
  have hle_target : p.support.card ≤ target.card :=
    Finset.card_le_card_of_injOn (fun m ↦ m.support) hmaps hinj
  have htarget_eq : target = (Finset.range (d + 1)).biUnion
      (fun k ↦ (Finset.univ : Finset ι).powersetCard k) := by
    ext S
    simp only [target, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun h ↦ ⟨S.card, Nat.lt_succ_of_le h, rfl⟩, fun ⟨k, hk, hS⟩ ↦ by omega⟩
  have hdisj : (Finset.range (d + 1) : Set ℕ).PairwiseDisjoint
      (fun k ↦ (Finset.univ : Finset ι).powersetCard k) := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ hne ?_
    rw [← (Finset.mem_powersetCard.mp hS₁).2, (Finset.mem_powersetCard.mp hS₂).2]
  rw [htarget_eq, Finset.card_biUnion hdisj] at hle_target
  refine hle_target.trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
  simp [Finset.card_powersetCard]

/-- Characteristic `{0, 1}` exponent multi-index attached to `S : Finset ι`. -/
noncomputable def setMonomial {ι : Type*} (S : Finset ι) : ι →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

/-- Definitional unfolding of `Computability.setMonomial`. -/
lemma setMonomial_def {ι : Type*} (S : Finset ι) :
    setMonomial S = ∑ i ∈ S, Finsupp.single i 1 := by rfl

/-- Coordinatewise value of `setMonomial S`. -/
lemma setMonomial_apply {ι : Type*} [DecidableEq ι] (S : Finset ι) (i : ι) :
    setMonomial S i = if i ∈ S then 1 else 0 := by
  rw [setMonomial_def, finsupp_finset_sum_apply]
  simp [Finsupp.single_apply]

/-- The support of `setMonomial S` is `S`. -/
@[simp, grind =]
lemma support_setMonomial {ι : Type*} (S : Finset ι) :
    (setMonomial S).support = S := by
  classical
  ext i; rw [Finsupp.mem_support_iff, setMonomial_apply]; split_ifs with hi <;> simp [hi]

/-- The exponent sum of `setMonomial S` equals `S.card`. -/
lemma sum_setMonomial {ι : Type*} (S : Finset ι) :
    (setMonomial S).sum (fun _ ↦ id) = S.card := by
  classical
  rw [Finsupp.sum, support_setMonomial]
  have h1 : ∀ i ∈ S, id (setMonomial S i) = 1 := fun i hi ↦ by simp [setMonomial_apply, hi]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

/-- Converts a sparse multilinear table `s : Finset ι →₀ R` into `MvPolynomial ι R`. -/
noncomputable def sparseToMvPoly {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι →₀ R) : MvPolynomial ι R :=
  s.sum fun S c ↦ MvPolynomial.monomial (setMonomial S) c

/-- Definitional unfolding of `Computability.sparseToMvPoly`. -/
lemma sparseToMvPoly_def {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι →₀ R) :
    sparseToMvPoly s = s.sum fun S c ↦ MvPolynomial.monomial (setMonomial S) c := by rfl

/-- Evaluating `sparseToMvPoly s` on `{0, 1}^ι` sums coefficients of subsets satisfied by `x`. -/
lemma evalCube_sparseToMvPoly {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι →₀ R) (x : ι → Bool) :
    evalCube (sparseToMvPoly s) x =
      s.sum fun S c ↦ if ∀ i ∈ S, x i = true then c else 0 := by
  rw [sparseToMvPoly_def, Finsupp.sum, evalCube_finset_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [evalCube_monomial, support_setMonomial]

/-- Total degree upper bound for `sparseToMvPoly s` from subset cardinalities. -/
lemma totalDegree_sparseToMvPoly_le {R : Type*} [CommSemiring R] {ι : Type*}
    {s : Finset ι →₀ R} {d : ℕ} (hs : ∀ S ∈ s.support, S.card ≤ d) :
    (sparseToMvPoly s).totalDegree ≤ d := by
  rw [sparseToMvPoly_def, Finsupp.sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun S hS ↦ ?_
  refine (MvPolynomial.totalDegree_monomial_le (setMonomial S) (s S)).trans ?_
  rw [sum_setMonomial]; exact hs S hS

/-- Every polynomial produced by `sparseToMvPoly` has multilinear support. -/
lemma hasMultilinearSupport_sparseToMvPoly {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι →₀ R) : HasMultilinearSupport (sparseToMvPoly s) := by
  classical
  intro m hm i
  rw [sparseToMvPoly_def, Finsupp.sum] at hm
  have hmem : ∃ S ∈ s.support, m ∈ (MvPolynomial.monomial (setMonomial S) (s S)).support := by
    by_contra hno
    push Not at hno
    have hzero :
        (∑ S ∈ s.support, MvPolynomial.monomial (setMonomial S) (s S)).coeff m = 0 := by
      rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun S hS ↦ MvPolynomial.notMem_support_iff.mp (hno S hS)
    exact MvPolynomial.mem_support_iff.mp hm hzero
  rcases hmem with ⟨S, _, hmS⟩
  have hc := MvPolynomial.mem_support_iff.mp hmS
  rw [MvPolynomial.coeff_monomial] at hc
  split_ifs at hc with hmeq
  · subst hmeq; rw [setMonomial_apply]; split_ifs <;> omega
  · exact absurd rfl hc

/-- Sparse multilinear multiplication on `{0, 1}^ι`, combining pairs `(S₁, S₂)` via `S₁ ∪ S₂`. -/
noncomputable def mulSparse {R : Type*} [CommSemiring R] {ι : Type*} [DecidableEq ι]
    (s₁ s₂ : Finset ι →₀ R) : Finset ι →₀ R :=
  s₁.sum fun S₁ c₁ ↦ s₂.sum fun S₂ c₂ ↦ Finsupp.single (S₁ ∪ S₂) (c₁ * c₂)

/-- Definitional unfolding of `Computability.mulSparse`. -/
lemma mulSparse_def {R : Type*} [CommSemiring R] {ι : Type*} [DecidableEq ι]
    (s₁ s₂ : Finset ι →₀ R) :
    mulSparse s₁ s₂ =
      s₁.sum fun S₁ c₁ ↦ s₂.sum fun S₂ c₂ ↦ Finsupp.single (S₁ ∪ S₂) (c₁ * c₂) := by rfl

/-- `mulSparse` implements multiplication of `sparseToMvPoly` on every point of `{0, 1}^ι`. -/
lemma evalCube_sparseToMvPoly_mulSparse {R : Type*} [CommSemiring R] {ι : Type*} [DecidableEq ι]
    (s₁ s₂ : Finset ι →₀ R) (x : ι → Bool) :
    evalCube (sparseToMvPoly (mulSparse s₁ s₂)) x =
      evalCube (sparseToMvPoly s₁) x * evalCube (sparseToMvPoly s₂) x := by
  classical
  have hlin : ∀ t : Finset ι →₀ R,
      evalCube (sparseToMvPoly t) x =
        t.sum fun S c ↦ c * if ∀ i ∈ S, x i = true then (1 : R) else 0 := by
    intro t; rw [evalCube_sparseToMvPoly]
    refine Finsupp.sum_congr fun S _ ↦ ?_
    split_ifs <;> simp
  rw [hlin, hlin, hlin, mulSparse_def]
  have hadd : ∀ (S : Finset ι) (a b : R),
      (a + b) * (if ∀ i ∈ S, x i = true then (1 : R) else 0) =
        a * (if ∀ i ∈ S, x i = true then (1 : R) else 0) +
          b * (if ∀ i ∈ S, x i = true then (1 : R) else 0) := fun _ _ _ ↦ add_mul _ _ _
  have hzero : ∀ S : Finset ι,
      (0 : R) * (if ∀ i ∈ S, x i = true then (1 : R) else 0) = 0 := fun _ ↦ zero_mul _
  rw [Finsupp.sum_sum_index hzero hadd]
  conv_rhs => rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
  rw [Finsupp.sum_sum_index hzero hadd, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S₂ _ ↦ ?_
  rw [Finsupp.sum_single_index (hzero _)]
  have hunion : (∀ i ∈ S₁ ∪ S₂, x i = true) ↔
      (∀ i ∈ S₁, x i = true) ∧ (∀ i ∈ S₂, x i = true) :=
    ⟨fun h ↦ ⟨fun i hi ↦ h i (Finset.mem_union_left _ hi),
      fun i hi ↦ h i (Finset.mem_union_right _ hi)⟩,
      fun ⟨h₁, h₂⟩ i hi ↦ (Finset.mem_union.mp hi).elim (h₁ i) (h₂ i)⟩
  by_cases h₁ : ∀ i ∈ S₁, x i = true <;> by_cases h₂ : ∀ i ∈ S₂, x i = true
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd (hunion.mpr ⟨h₁, h₂⟩) hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd h₁ hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd h₂ hn]; ring
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd (hunion.mp hy).2 h₂,
      ite_eq_left_iff.mpr fun hn ↦ absurd h₁ hn,
      ite_eq_right_iff.mpr fun hy ↦ absurd hy h₂]; ring
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd (hunion.mp hy).1 h₁,
      ite_eq_right_iff.mpr fun hy ↦ absurd hy h₁]; ring
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd (hunion.mp hy).1 h₁,
      ite_eq_right_iff.mpr fun hy ↦ absurd hy h₁]; ring

/-- Support size of `mulSparse s₁ s₂` is at most `s₁.support.card * s₂.support.card`. -/
lemma card_support_mulSparse_le {R : Type*} [CommSemiring R] {ι : Type*} [DecidableEq ι]
    (s₁ s₂ : Finset ι →₀ R) :
    (mulSparse s₁ s₂).support.card ≤ s₁.support.card * s₂.support.card := by
  classical
  rw [mulSparse_def, Finsupp.sum]
  have hsub : (∑ S₁ ∈ s₁.support, s₂.sum fun S₂ c₂ ↦
      Finsupp.single (S₁ ∪ S₂) (s₁ S₁ * c₂)).support ⊆
      s₁.support.biUnion fun S₁ ↦ s₂.support.image fun S₂ ↦ S₁ ∪ S₂ := by
    intro S hS
    rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hS
    have hex₁ : ∃ S₁ ∈ s₁.support,
        (s₂.sum fun S₂ c₂ ↦ Finsupp.single (S₁ ∪ S₂) (s₁ S₁ * c₂)) S ≠ 0 := by
      by_contra hno; push Not at hno; exact hS (Finset.sum_eq_zero hno)
    rcases hex₁ with ⟨S₁, hS₁, hne₁⟩
    rw [Finsupp.sum, finsupp_finset_sum_apply] at hne₁
    have hex₂ : ∃ S₂ ∈ s₂.support, (Finsupp.single (S₁ ∪ S₂) (s₁ S₁ * s₂ S₂)) S ≠ 0 := by
      by_contra hno; push Not at hno; exact hne₁ (Finset.sum_eq_zero hno)
    rcases hex₂ with ⟨S₂, hS₂, hne₂⟩
    rw [Finsupp.single_apply] at hne₂
    split_ifs at hne₂ with heq
    · exact Finset.mem_biUnion.mpr ⟨S₁, hS₁, Finset.mem_image.mpr ⟨S₂, hS₂, heq⟩⟩
    · exact absurd rfl hne₂
  calc _ ≤ (s₁.support.biUnion fun S₁ ↦ s₂.support.image fun S₂ ↦ S₁ ∪ S₂).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ S₁ ∈ s₁.support, (s₂.support.image fun S₂ ↦ S₁ ∪ S₂).card := Finset.card_biUnion_le
    _ ≤ ∑ _S₁ ∈ s₁.support, s₂.support.card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = s₁.support.card * s₂.support.card := by simp

/-- Subset-cardinality bound for `mulSparse s₁ s₂`. -/
lemma card_mem_support_mulSparse_le {R : Type*} [CommSemiring R] {ι : Type*} [DecidableEq ι]
    {s₁ s₂ : Finset ι →₀ R} {d₁ d₂ : ℕ}
    (h₁ : ∀ S ∈ s₁.support, S.card ≤ d₁) (h₂ : ∀ S ∈ s₂.support, S.card ≤ d₂) :
    ∀ S ∈ (mulSparse s₁ s₂).support, S.card ≤ d₁ + d₂ := by
  classical
  intro S hS
  rw [mulSparse_def, Finsupp.sum, Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hS
  have hex₁ : ∃ S₁ ∈ s₁.support,
      (s₂.sum fun S₂ c₂ ↦ Finsupp.single (S₁ ∪ S₂) (s₁ S₁ * c₂)) S ≠ 0 := by
    by_contra hno; push Not at hno; exact hS (Finset.sum_eq_zero hno)
  rcases hex₁ with ⟨S₁, hS₁, hne₁⟩
  rw [Finsupp.sum, finsupp_finset_sum_apply] at hne₁
  have hex₂ : ∃ S₂ ∈ s₂.support, (Finsupp.single (S₁ ∪ S₂) (s₁ S₁ * s₂ S₂)) S ≠ 0 := by
    by_contra hno; push Not at hno; exact hne₁ (Finset.sum_eq_zero hno)
  rcases hex₂ with ⟨S₂, hS₂, hne₂⟩
  rw [Finsupp.single_apply] at hne₂
  split_ifs at hne₂ with heq
  · rw [← heq]
    exact (Finset.card_union_le S₁ S₂).trans (Nat.add_le_add (h₁ S₁ hS₁) (h₂ S₂ hS₂))
  · exact absurd rfl hne₂

end MultilinearAndSparse

section ProbabilisticPolynomials

/-- Uniform probability mass function on a nonempty finite type `Ω`. -/
noncomputable def uniformPMF (Ω : Type*) [Fintype Ω] [Nonempty Ω] : PMF Ω :=
  PMF.ofFintype (fun _ : Ω ↦ (Fintype.card Ω : ℝ≥0∞)⁻¹) (by
    simp [ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)])

/-- Definitional unfolding of `Computability.uniformPMF`. -/
lemma uniformPMF_apply (Ω : Type*) [Fintype Ω] [Nonempty Ω] (ω : Ω) :
    uniformPMF Ω ω = (Fintype.card Ω : ℝ≥0∞)⁻¹ := by rfl

/-- The support of `uniformPMF Ω` is `Set.univ`. -/
@[simp, grind =]
lemma support_uniformPMF (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    (uniformPMF Ω).support = Set.univ := by
  ext ω; simp [uniformPMF, ENNReal.inv_eq_zero, ENNReal.natCast_ne_top]

/-- Uniformly samples `P ω` for `ω` drawn uniformly from a nonempty finite type `Ω`. -/
noncomputable def uniformSamplePMF {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → α) : PMF α := (uniformPMF Ω).map P

/-- Definitional unfolding of `Computability.uniformSamplePMF`. -/
lemma uniformSamplePMF_def {Ω α : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → α) :
    uniformSamplePMF P = (uniformPMF Ω).map P := by rfl

/-- Membership in `(uniformSamplePMF P).support` is equivalent to lying in `Set.range P`. -/
lemma mem_support_uniformSamplePMF_iff {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    {P : Ω → α} {a : α} :
    a ∈ (uniformSamplePMF P).support ↔ ∃ ω : Ω, P ω = a := by simp [uniformSamplePMF]

/-- Real outer-measure probability under `uniformSamplePMF P` equals the fraction of `ω : Ω`
mapping into `S`. -/
lemma toReal_toOuterMeasure_uniformSamplePMF {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → α) (S : Set α) [DecidablePred (fun ω : Ω ↦ P ω ∈ S)] :
    ((uniformSamplePMF P).toOuterMeasure S).toReal =
      ((Finset.univ.filter (fun ω : Ω ↦ P ω ∈ S)).card : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [uniformSamplePMF_def, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype]
  have hsum : (∑ ω : Ω, (P ⁻¹' S).indicator (uniformPMF Ω) ω) =
      ((Finset.univ.filter (fun ω : Ω ↦ P ω ∈ S)).card : ℝ≥0∞) *
        (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
    calc (∑ ω : Ω, (P ⁻¹' S).indicator (uniformPMF Ω) ω)
        = ∑ ω : Ω, if P ω ∈ S then (Fintype.card Ω : ℝ≥0∞)⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases h : P ω ∈ S <;> simp [Set.indicator, h, uniformPMF_apply]
      _ = ∑ _ω ∈ Finset.univ.filter (fun ω : Ω ↦ P ω ∈ S), (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
          rw [← Finset.sum_filter]
      _ = ((Finset.univ.filter (fun ω : Ω ↦ P ω ∈ S)).card : ℝ≥0∞) *
            (Fintype.card Ω : ℝ≥0∞)⁻¹ := by simp
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

private lemma toOuterMeasure_le_one {α : Type*} (D : PMF α) (S : Set α) :
    D.toOuterMeasure S ≤ 1 :=
  (D.toOuterMeasure.mono (Set.subset_univ S)).trans_eq
    ((PMF.toOuterMeasure_apply_eq_one_iff D Set.univ).mpr (Set.subset_univ _))

private lemma toOuterMeasure_ne_top {α : Type*} (D : PMF α) (S : Set α) :
    D.toOuterMeasure S ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one D S)

/-- `D : PMF (MvPolynomial ι R)` is a probabilistic polynomial for `f` of degree at most `d` and
error at most `ε` if `D` is supported on degree-`≤ d` polynomials and fails at `x` with
probability at most `ε` for every `x : ι → Bool`. -/
def IsProbabilisticPoly {ι R : Type*} [CommSemiring R]
    (D : PMF (MvPolynomial ι R)) (f : (ι → Bool) → Bool) (d : ℕ) (ε : ℝ) : Prop :=
  (∀ p ∈ D.support, p.totalDegree ≤ d) ∧
    ∀ x : ι → Bool,
      (D.toOuterMeasure {p | evalCube p x ≠ boolBit R (f x)}).toReal ≤ ε

/-- Definitional unfolding of `Computability.IsProbabilisticPoly`. -/
lemma isProbabilisticPoly_def {ι R : Type*} [CommSemiring R]
    (D : PMF (MvPolynomial ι R)) (f : (ι → Bool) → Bool) (d : ℕ) (ε : ℝ) :
    IsProbabilisticPoly D f d ε =
      ((∀ p ∈ D.support, p.totalDegree ≤ d) ∧
        ∀ x : ι → Bool,
          (D.toOuterMeasure {p | evalCube p x ≠ boolBit R (f x)}).toReal ≤ ε) := by rfl

/-- No distribution is a probabilistic polynomial with strictly negative error bound `ε < 0`. -/
lemma not_isProbabilisticPoly_of_neg {ι R : Type*} [CommSemiring R]
    (D : PMF (MvPolynomial ι R)) (f : (ι → Bool) → Bool) (d : ℕ) {ε : ℝ} (hε : ε < 0) :
    ¬ IsProbabilisticPoly D f d ε := by
  rintro ⟨_, herr⟩
  linarith [herr (fun _ ↦ false),
    (ENNReal.toReal_nonneg : 0 ≤ (D.toOuterMeasure {p | evalCube p (fun _ ↦ false) ≠
      boolBit R (f (fun _ ↦ false))}).toReal)]

/-- For `0 ≤ ε`, `IsProbabilisticPoly` is equivalent to an `ℝ≥0∞` outer-measure bound. -/
lemma isProbabilisticPoly_iff_toOuterMeasure_le_ofReal {ι R : Type*} [CommSemiring R]
    {D : PMF (MvPolynomial ι R)} {f : (ι → Bool) → Bool} {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    IsProbabilisticPoly D f d ε ↔
      (∀ p ∈ D.support, p.totalDegree ≤ d) ∧
        ∀ x : ι → Bool,
          D.toOuterMeasure {p | evalCube p x ≠ boolBit R (f x)} ≤ ENNReal.ofReal ε := by
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  constructor
  · intro hle
    rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top D _)]
    exact ENNReal.ofReal_le_ofReal hle
  · exact ENNReal.toReal_le_of_le_ofReal hε

/-- Zero-error characterization of `IsProbabilisticPoly D f d 0`. -/
lemma isProbabilisticPoly_zero_iff {ι R : Type*} [CommSemiring R]
    {D : PMF (MvPolynomial ι R)} {f : (ι → Bool) → Bool} {d : ℕ} :
    IsProbabilisticPoly D f d 0 ↔
      (∀ p ∈ D.support, p.totalDegree ≤ d) ∧
        ∀ p ∈ D.support, ∀ x : ι → Bool, evalCube p x = boolBit R (f x) := by
  rw [isProbabilisticPoly_iff_toOuterMeasure_le_ofReal le_rfl, ENNReal.ofReal_zero]
  refine and_congr_right fun _ ↦ ⟨fun h p hp x ↦ ?_, fun h x ↦ ?_⟩
  · have hdisj := (PMF.toOuterMeasure_apply_eq_zero_iff D _).mp (le_antisymm (h x) bot_le)
    by_contra hne; exact Set.disjoint_left.mp hdisj hp hne
  · exact le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff D _).mpr
      (Set.disjoint_left.mpr fun p hp hne ↦ hne (h p hp x)))

/-- Finite uniform-sample criterion for `IsProbabilisticPoly (uniformSamplePMF P) f d ε`. -/
lemma isProbabilisticPoly_uniformSamplePMF_iff {Ω ι R : Type*} [Fintype Ω] [Nonempty Ω]
    [CommSemiring R] [DecidableEq R] (P : Ω → MvPolynomial ι R)
    (f : (ι → Bool) → Bool) (d : ℕ) (ε : ℝ) :
    IsProbabilisticPoly (uniformSamplePMF P) f d ε ↔
      (∀ ω : Ω, (P ω).totalDegree ≤ d) ∧
        ∀ x : ι → Bool,
          ((Finset.univ.filter (fun ω : Ω ↦ evalCube (P ω) x ≠ boolBit R (f x))).card : ℝ) ≤
            ε * (Fintype.card Ω : ℝ) := by
  classical
  have hpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  refine and_congr ?_ (forall_congr' fun x ↦ ?_)
  · exact ⟨fun h ω ↦ h (P ω) (mem_support_uniformSamplePMF_iff.mpr ⟨ω, rfl⟩),
      fun h p hp ↦ by rcases mem_support_uniformSamplePMF_iff.mp hp with ⟨ω, rfl⟩; exact h ω⟩
  · rw [toReal_toOuterMeasure_uniformSamplePMF]
    have hcongr : Finset.univ.filter
        (fun ω : Ω ↦ P ω ∈ {p | evalCube p x ≠ boolBit R (f x)}) =
        Finset.univ.filter (fun ω : Ω ↦ evalCube (P ω) x ≠ boolBit R (f x)) := by ext ω; simp
    rw [hcongr, div_le_iff₀ hpos]

/-- Monotonicity of `IsProbabilisticPoly` in degree and error bounds. -/
lemma IsProbabilisticPoly.mono {ι R : Type*} [CommSemiring R]
    {D : PMF (MvPolynomial ι R)} {f : (ι → Bool) → Bool} {d₁ d₂ : ℕ} {ε₁ ε₂ : ℝ}
    (h : IsProbabilisticPoly D f d₁ ε₁) (hd : d₁ ≤ d₂) (hε : ε₁ ≤ ε₂) :
    IsProbabilisticPoly D f d₂ ε₂ :=
  ⟨fun p hp ↦ (h.1 p hp).trans hd, fun x ↦ (h.2 x).trans hε⟩

/-- Multilinearizing a probabilistic polynomial preserves degree and error bounds while
restricting support to multilinear polynomials. -/
lemma IsProbabilisticPoly.multilin {ι R : Type*} [CommSemiring R]
    {D : PMF (MvPolynomial ι R)} {f : (ι → Bool) → Bool} {d : ℕ} {ε : ℝ}
    (h : IsProbabilisticPoly D f d ε) :
    IsProbabilisticPoly (D.map multilinPoly) f d ε ∧
      ∀ q ∈ (D.map multilinPoly).support, HasMultilinearSupport q := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro q hq
    rcases (PMF.mem_support_map_iff _ _ _).mp hq with ⟨p, hp, rfl⟩
    exact (totalDegree_multilinPoly_le p).trans (h.1 p hp)
  · intro x
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : multilinPoly ⁻¹' {q : MvPolynomial ι R | evalCube q x ≠ boolBit R (f x)} =
        {p : MvPolynomial ι R | evalCube p x ≠ boolBit R (f x)} := by
      ext p; simp [evalCube_multilinPoly]
    rw [hpre]; exact h.2 x
  · intro q hq
    rcases (PMF.mem_support_map_iff _ _ _).mp hq with ⟨p, _, rfl⟩
    exact hasMultilinearSupport_multilinPoly p

/-- Pushing a probabilistic polynomial forward along ANY ring homomorphism `φ : R →+* S`
preserves the degree bound `d` and error bound `ε`. -/
theorem IsProbabilisticPoly.mapRingHom {ι R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {D : PMF (MvPolynomial ι R)} {f : (ι → Bool) → Bool} {d : ℕ} {ε : ℝ}
    (h : IsProbabilisticPoly D f d ε) :
    IsProbabilisticPoly (D.map (MvPolynomial.map φ)) f d ε := by
  refine ⟨?_, ?_⟩
  · intro q hq
    rcases (PMF.mem_support_map_iff _ _ _).mp hq with ⟨p, hp, rfl⟩
    exact (totalDegree_map_ringHom_le φ p).trans (h.1 p hp)
  · intro x
    rw [PMF.toOuterMeasure_map_apply]
    have hsub : (MvPolynomial.map φ) ⁻¹' {q : MvPolynomial ι S | evalCube q x ≠ boolBit S (f x)} ⊆
        {p : MvPolynomial ι R | evalCube p x ≠ boolBit R (f x)} :=
      fun p hp heq ↦ hp (by rw [evalCube_map, heq, map_boolBit])
    exact (ENNReal.toReal_mono (toOuterMeasure_ne_top D _) (D.toOuterMeasure.mono hsub)).trans
      (h.2 x)

/-- Base-change from `ℤ` to an arbitrary commutative ring `R`. -/
theorem IsProbabilisticPoly.ofInt (R : Type*) [CommRing R] {ι : Type*}
    {D : PMF (MvPolynomial ι ℤ)} {f : (ι → Bool) → Bool} {d : ℕ} {ε : ℝ}
    (h : IsProbabilisticPoly D f d ε) :
    IsProbabilisticPoly (D.map (MvPolynomial.map (Int.castRingHom R))) f d ε :=
  h.mapRingHom (Int.castRingHom R)

/-- Boolean complementation via `p ↦ 1 - p` over a commutative ring. -/
theorem IsProbabilisticPoly.compl {ι R : Type*} [CommRing R]
    {D : PMF (MvPolynomial ι R)} {f : (ι → Bool) → Bool} {d : ℕ} {ε : ℝ}
    (h : IsProbabilisticPoly D f d ε) :
    IsProbabilisticPoly (D.map (fun p ↦ 1 - p)) (fun x ↦ !(f x)) d ε := by
  refine ⟨?_, ?_⟩
  · intro q hq
    rcases (PMF.mem_support_map_iff _ _ _).mp hq with ⟨p, hp, rfl⟩
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add 1 (-p)).trans (max_le (by simp) ?_)
    exact (by simp : (-p).totalDegree ≤ p.totalDegree).trans (h.1 p hp)
  · intro x
    rw [PMF.toOuterMeasure_map_apply]
    have hsub : (fun p : MvPolynomial ι R ↦ 1 - p) ⁻¹'
        {q | evalCube q x ≠ boolBit R (!(f x))} ⊆
        {p | evalCube p x ≠ boolBit R (f x)} :=
      fun p hp heq ↦ hp (by rw [evalCube_sub, evalCube_one, heq, boolBit_not])
    exact (ENNReal.toReal_mono (toOuterMeasure_ne_top D _) (D.toOuterMeasure.mono hsub)).trans
      (h.2 x)

/-- Independent multiplication of two probabilistic polynomials computes Boolean conjunction with
additive degree `d₁ + d₂` and union-bound error `ε₁ + ε₂`. -/
theorem IsProbabilisticPoly.and_mul {ι R : Type*} [CommSemiring R]
    {D₁ D₂ : PMF (MvPolynomial ι R)} {f₁ f₂ : (ι → Bool) → Bool} {d₁ d₂ : ℕ} {ε₁ ε₂ : ℝ}
    (h₁ : IsProbabilisticPoly D₁ f₁ d₁ ε₁) (h₂ : IsProbabilisticPoly D₂ f₂ d₂ ε₂) :
    IsProbabilisticPoly (D₁.bind fun p₁ ↦ D₂.map fun p₂ ↦ p₁ * p₂)
      (fun x ↦ f₁ x && f₂ x) (d₁ + d₂) (ε₁ + ε₂) := by
  refine ⟨?_, ?_⟩
  · intro q hq
    rcases (PMF.mem_support_bind_iff _ _ _).mp hq with ⟨p₁, hp₁, hq₂⟩
    rcases (PMF.mem_support_map_iff _ _ _).mp hq₂ with ⟨p₂, hp₂, rfl⟩
    exact (MvPolynomial.totalDegree_mul p₁ p₂).trans (Nat.add_le_add (h₁.1 p₁ hp₁) (h₂.1 p₂ hp₂))
  · intro x
    let E : Set (MvPolynomial ι R) := {q | evalCube q x ≠ boolBit R (f₁ x && f₂ x)}
    let E₁ : Set (MvPolynomial ι R) := {p₁ | evalCube p₁ x ≠ boolBit R (f₁ x)}
    let E₂ : Set (MvPolynomial ι R) := {p₂ | evalCube p₂ x ≠ boolBit R (f₂ x)}
    have hpt : ∀ p₁ : MvPolynomial ι R,
        D₁ p₁ * (D₂.map fun p₂ ↦ p₁ * p₂).toOuterMeasure E ≤
          E₁.indicator D₁ p₁ + D₁ p₁ * D₂.toOuterMeasure E₂ := by
      intro p₁
      by_cases hp₁ : p₁ ∈ E₁
      · rw [Set.indicator_of_mem hp₁]
        calc D₁ p₁ * (D₂.map fun p₂ ↦ p₁ * p₂).toOuterMeasure E
            ≤ D₁ p₁ * 1 := mul_le_mul_of_nonneg_left (toOuterMeasure_le_one _ _) bot_le
          _ = D₁ p₁ := mul_one _
          _ ≤ D₁ p₁ + D₁ p₁ * D₂.toOuterMeasure E₂ := le_self_add
      · rw [Set.indicator_of_notMem hp₁, zero_add]
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        rw [PMF.toOuterMeasure_map_apply]
        refine D₂.toOuterMeasure.mono fun p₂ hp₂ heq₂ ↦ hp₂ ?_
        have heq₁ : evalCube p₁ x = boolBit R (f₁ x) := not_not.mp hp₁
        rw [evalCube_mul, heq₁, heq₂, boolBit_and]
    have hbound : (D₁.bind fun p₁ ↦ D₂.map fun p₂ ↦ p₁ * p₂).toOuterMeasure E ≤
        D₁.toOuterMeasure E₁ + D₂.toOuterMeasure E₂ := by
      rw [PMF.toOuterMeasure_bind_apply]
      calc (∑' p₁, D₁ p₁ * (D₂.map fun p₂ ↦ p₁ * p₂).toOuterMeasure E)
          ≤ ∑' p₁, (E₁.indicator D₁ p₁ + D₁ p₁ * D₂.toOuterMeasure E₂) := by
            gcongr with p₁; exact hpt p₁
        _ = (∑' p₁, E₁.indicator D₁ p₁) + ∑' p₁, D₁ p₁ * D₂.toOuterMeasure E₂ :=
            Summable.tsum_add CompleteLattice.summable CompleteLattice.summable
        _ = D₁.toOuterMeasure E₁ + (∑' p₁, D₁ p₁) * D₂.toOuterMeasure E₂ := by
            rw [← PMF.toOuterMeasure_apply D₁ E₁, ENNReal.tsum_mul_right]
        _ = D₁.toOuterMeasure E₁ + D₂.toOuterMeasure E₂ := by
            rw [D₁.tsum_coe, one_mul]
    have hne_top : D₁.toOuterMeasure E₁ + D₂.toOuterMeasure E₂ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top D₁ E₁, toOuterMeasure_ne_top D₂ E₂⟩
    calc ((D₁.bind fun p₁ ↦ D₂.map fun p₂ ↦ p₁ * p₂).toOuterMeasure E).toReal
        ≤ (D₁.toOuterMeasure E₁ + D₂.toOuterMeasure E₂).toReal :=
          ENNReal.toReal_mono hne_top hbound
      _ = (D₁.toOuterMeasure E₁).toReal + (D₂.toOuterMeasure E₂).toReal :=
          ENNReal.toReal_add (toOuterMeasure_ne_top D₁ E₁) (toOuterMeasure_ne_top D₂ E₂)
      _ ≤ ε₁ + ε₂ := add_le_add (h₁.2 x) (h₂.2 x)

/-- Uniform coin-flip polynomial distribution over `{0, 1}` for `1 / 2 ≤ ε`. -/
theorem isProbabilisticPoly_coinFlip {ι R : Type*} [CommSemiring R]
    (f : (ι → Bool) → Bool) {ε : ℝ} (hε : 1 / 2 ≤ ε) :
    IsProbabilisticPoly
      (uniformSamplePMF (fun b : Bool ↦ MvPolynomial.C (boolBit R b))) f 0 ε := by
  classical
  rw [isProbabilisticPoly_uniformSamplePMF_iff]
  refine ⟨fun b ↦ by cases b <;> simp, fun x ↦ ?_⟩
  have hsub : Finset.univ.filter
      (fun b : Bool ↦ evalCube (MvPolynomial.C (boolBit R b) : MvPolynomial ι R) x ≠
        boolBit R (f x)) ⊆ {!f x} := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, evalCube_C] at hb
    rw [Finset.mem_singleton]
    cases b <;> cases hfx : f x <;> simp_all
  have hcard : (Finset.univ.filter
      (fun b : Bool ↦ evalCube (MvPolynomial.C (boolBit R b) : MvPolynomial ι R) x ≠
        boolBit R (f x))).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  have hcardR : ((Finset.univ.filter
      (fun b : Bool ↦ evalCube (MvPolynomial.C (boolBit R b) : MvPolynomial ι R) x ≠
        boolBit R (f x))).card : ℝ) ≤ 1 := by exact_mod_cast hcard
  have htwo : (Fintype.card Bool : ℝ) = 2 := by norm_num
  rw [htwo]; linarith

end ProbabilisticPolynomials

section ExactInterpolationAndLowerBounds

/-- Exact multilinear indicator polynomial of `y : ι → Bool`. -/
noncomputable def cubeIndicatorPoly (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    (y : ι → Bool) : MvPolynomial ι R :=
  ∏ i : ι, if y i then MvPolynomial.X i else 1 - MvPolynomial.X i

/-- Definitional unfolding of `Computability.cubeIndicatorPoly`. -/
lemma cubeIndicatorPoly_def (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    (y : ι → Bool) :
    cubeIndicatorPoly R y =
      ∏ i : ι, if y i then MvPolynomial.X i else 1 - MvPolynomial.X i := by rfl

/-- `cubeIndicatorPoly R y` evaluates to `1` at `x = y` and `0` at all `x ≠ y`. -/
lemma evalCube_cubeIndicatorPoly (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    (y x : ι → Bool) :
    evalCube (cubeIndicatorPoly R y) x = if x = y then 1 else 0 := by
  classical
  rw [cubeIndicatorPoly_def, evalCube_finset_prod]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    cases hxi : x i <;> simp [hxi]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : ι, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    cases hxi : x i₀ <;> cases hyi : y i₀ <;> simp_all

/-- `cubeIndicatorPoly R y` has total degree at most `Fintype.card ι`. -/
lemma totalDegree_cubeIndicatorPoly_le (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    (y : ι → Bool) :
    (cubeIndicatorPoly R y).totalDegree ≤ Fintype.card ι := by
  calc (cubeIndicatorPoly R y).totalDegree
      ≤ ∑ i : ι, (if y i then (MvPolynomial.X i : MvPolynomial ι R)
          else 1 - MvPolynomial.X i).totalDegree :=
        MvPolynomial.totalDegree_finsetProd Finset.univ _
    _ ≤ ∑ _i : ι, 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hy : y i = true
        · simp only [hy, ↓reduceIte]
          by_cases hnt : Nontrivial R
          · exact le_of_eq (MvPolynomial.totalDegree_X i)
          · rw [not_nontrivial_iff_subsingleton] at hnt
            rw [Subsingleton.elim (MvPolynomial.X i : MvPolynomial ι R) 0]; simp
        · simp only [Bool.not_eq_true] at hy
          simp only [hy, Bool.false_eq_true, ↓reduceIte, sub_eq_add_neg]
          refine (MvPolynomial.totalDegree_add 1 (-MvPolynomial.X i)).trans (max_le (by simp) ?_)
          refine (by simp : (-MvPolynomial.X i : MvPolynomial ι R).totalDegree ≤
            (MvPolynomial.X i : MvPolynomial ι R).totalDegree).trans ?_
          by_cases hnt : Nontrivial R
          · exact le_of_eq (MvPolynomial.totalDegree_X i)
          · rw [not_nontrivial_iff_subsingleton] at hnt
            rw [Subsingleton.elim (MvPolynomial.X i : MvPolynomial ι R) 0]; simp
    _ = Fintype.card ι := by simp

/-- Exact multilinear interpolating polynomial representing `f : (ι → Bool) → Bool` over `R`. -/
noncomputable def exactCubePoly (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : MvPolynomial ι R :=
  ∑ y : (ι → Bool), if f y then cubeIndicatorPoly R y else 0

/-- Definitional unfolding of `Computability.exactCubePoly`. -/
lemma exactCubePoly_def (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    exactCubePoly R f = ∑ y : (ι → Bool), if f y then cubeIndicatorPoly R y else 0 := by rfl

/-- `exactCubePoly R f` evaluates to `boolBit R (f x)` at every `x : ι → Bool`. -/
@[simp, grind =]
lemma evalCube_exactCubePoly (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (x : ι → Bool) :
    evalCube (exactCubePoly R f) x = boolBit R (f x) := by
  classical
  rw [exactCubePoly_def, evalCube_finset_sum]
  have hterm : ∀ y : (ι → Bool),
      evalCube (if f y then cubeIndicatorPoly R y else 0) x =
        if y = x then boolBit R (f x) else 0 := by
    intro y
    by_cases hfy : f y = true
    · simp only [hfy, ↓reduceIte, evalCube_cubeIndicatorPoly]
      by_cases hyx : y = x
      · subst hyx; simp [hfy]
      · simp [hyx, Ne.symm hyx]
    · simp only [Bool.not_eq_true] at hfy
      simp only [hfy, Bool.false_eq_true, ↓reduceIte, evalCube_zero]
      by_cases hyx : y = x
      · subst hyx; simp [hfy]
      · simp [hyx]
  simp [hterm]

/-- `exactCubePoly R f` has total degree at most `Fintype.card ι`. -/
lemma totalDegree_exactCubePoly_le (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → Bool) → Bool) :
    (exactCubePoly R f).totalDegree ≤ Fintype.card ι := by
  rw [exactCubePoly_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun y _ ↦ ?_
  split_ifs
  · exact totalDegree_cubeIndicatorPoly_le R y
  · simp

/-- Deterministic point-mass `PMF.pure (exactCubePoly R f)` is a zero-error probabilistic
polynomial of degree at most `Fintype.card ι` for every `f : (ι → Bool) → Bool`. -/
theorem isProbabilisticPoly_exactCubePoly (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → Bool) → Bool) :
    IsProbabilisticPoly (PMF.pure (exactCubePoly R f)) f (Fintype.card ι) 0 := by
  rw [isProbabilisticPoly_zero_iff]
  refine ⟨fun p hp ↦ ?_, fun p hp x ↦ ?_⟩
  · have heq : p = exactCubePoly R f := by
      simpa only [PMF.support_pure, Set.mem_singleton_iff] using hp
    rw [heq]; exact totalDegree_exactCubePoly_le R f
  · have heq : p = exactCubePoly R f := by
      simpa only [PMF.support_pure, Set.mem_singleton_iff] using hp
    rw [heq, evalCube_exactCubePoly]

/-- Alternating hypercube vanishing lemma: for every `p : MvPolynomial ι R` of total degree
strictly less than `Fintype.card ι`, the signed hypercube sum vanishes. -/
theorem alternating_evalCube_sum_eq_zero_of_totalDegree_lt {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {p : MvPolynomial ι R}
    (hdeg : p.totalDegree < Fintype.card ι) :
    ∑ x : (ι → Bool),
      (-1 : R) ^ (Fintype.card ι - BooleanCircuit.hammingWeight x) * evalCube p x = 0 := by
  classical
  rw [p.as_sum]
  simp only [evalCube_finset_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hsupp_lt : m.support.card < Fintype.card ι := by
    have hle : m.support.card ≤ m.sum (fun _ k ↦ k) := by
      rw [Finsupp.sum]
      calc m.support.card = ∑ _i ∈ m.support, 1 := by simp
        _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi ↦
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    exact lt_of_le_of_lt (hle.trans (MvPolynomial.le_totalDegree hm)) hdeg
  have hex : ∃ i₀ : ι, i₀ ∉ m.support := by
    by_contra hall; push Not at hall
    have heq : m.support = Finset.univ := Finset.eq_univ_of_forall hall
    rw [heq, Finset.card_univ] at hsupp_lt; exact lt_irrefl _ hsupp_lt
  rcases hex with ⟨i₀, hi₀⟩
  let flip : (ι → Bool) → (ι → Bool) := fun x ↦ Function.update x i₀ (!(x i₀))
  have hflip_inv : ∀ x : (ι → Bool), flip (flip x) = x := by
    intro x; ext j; by_cases hj : j = i₀ <;> [subst hj; skip] <;> simp [flip, *]
  have heval_flip : ∀ x : (ι → Bool),
      evalCube (MvPolynomial.monomial m (p.coeff m)) (flip x) =
        evalCube (MvPolynomial.monomial m (p.coeff m)) x := by
    intro x; rw [evalCube_monomial, evalCube_monomial]; congr 1
    exact propext ⟨fun h i hi ↦ by
        have hne : i ≠ i₀ := fun heq ↦ hi₀ (heq ▸ hi)
        simpa [flip, hne] using h i hi,
      fun h i hi ↦ by
        have hne : i ≠ i₀ := fun heq ↦ hi₀ (heq ▸ hi)
        simpa [flip, hne] using h i hi⟩
  have hsign_flip : ∀ x : (ι → Bool),
      (-1 : R) ^ (Fintype.card ι - BooleanCircuit.hammingWeight (flip x)) =
        -((-1 : R) ^ (Fintype.card ι - BooleanCircuit.hammingWeight x)) := by
    intro x
    have hw_bound := BooleanCircuit.hammingWeight_le_card x
    by_cases hxi : x i₀ = true
    · have hmem : i₀ ∈ Finset.univ.filter (fun i ↦ x i = true) := by simp [hxi]
      have hfilt : Finset.univ.filter (fun i ↦ flip x i = true) =
          (Finset.univ.filter (fun i ↦ x i = true)).erase i₀ := by
        ext j; by_cases hj : j = i₀ <;> [subst hj; skip] <;> simp [flip, *]
      have hw_pos : 1 ≤ BooleanCircuit.hammingWeight x := Finset.card_pos.mpr ⟨i₀, hmem⟩
      have hw_flip : BooleanCircuit.hammingWeight (flip x) =
          BooleanCircuit.hammingWeight x - 1 := by
        rw [BooleanCircuit.hammingWeight_def, BooleanCircuit.hammingWeight_def, hfilt,
          Finset.card_erase_of_mem hmem]
      rw [show Fintype.card ι - BooleanCircuit.hammingWeight (flip x) =
          (Fintype.card ι - BooleanCircuit.hammingWeight x) + 1 by omega, pow_succ]
      ring
    · simp only [Bool.not_eq_true] at hxi
      have hnotmem : i₀ ∉ Finset.univ.filter (fun i ↦ x i = true) := by simp [hxi]
      have hfilt : Finset.univ.filter (fun i ↦ flip x i = true) =
          insert i₀ (Finset.univ.filter (fun i ↦ x i = true)) := by
        ext j; by_cases hj : j = i₀ <;> [subst hj; skip] <;> simp [flip, *]
      have hw_flip : BooleanCircuit.hammingWeight (flip x) =
          BooleanCircuit.hammingWeight x + 1 := by
        rw [BooleanCircuit.hammingWeight_def, BooleanCircuit.hammingWeight_def, hfilt,
          Finset.card_insert_of_notMem hnotmem]
      have hw_lt : BooleanCircuit.hammingWeight x < Fintype.card ι := by
        have hle := Finset.card_le_card (Finset.subset_univ
          (insert i₀ (Finset.univ.filter (fun i ↦ x i = true))))
        rw [Finset.card_insert_of_notMem hnotmem, Finset.card_univ,
          ← BooleanCircuit.hammingWeight_def] at hle
        omega
      rw [show Fintype.card ι - BooleanCircuit.hammingWeight x =
          (Fintype.card ι - BooleanCircuit.hammingWeight (flip x)) + 1 by omega, pow_succ]
      ring
  let term : (ι → Bool) → R := fun x ↦
    (-1 : R) ^ (Fintype.card ι - BooleanCircuit.hammingWeight x) *
      evalCube (MvPolynomial.monomial m (p.coeff m)) x
  have hsplit : ∑ x : (ι → Bool), term x =
      ∑ x ∈ Finset.univ.filter (fun x : ι → Bool ↦ x i₀ = true), (term x + term (flip x)) := by
    rw [Finset.sum_add_distrib]
    have hbij : ∑ x ∈ Finset.univ.filter (fun x : ι → Bool ↦ x i₀ = true), term (flip x) =
        ∑ y ∈ Finset.univ.filter (fun y : ι → Bool ↦ y i₀ = false), term y :=
      Finset.sum_bij (fun x _ ↦ flip x)
        (fun x hx ↦ by simp [flip, (Finset.mem_filter.mp hx).2])
        (fun x₁ _ x₂ _ heq ↦ by rw [← hflip_inv x₁, heq, hflip_inv x₂])
        (fun y hy ↦ ⟨flip y, by simp [flip, (Finset.mem_filter.mp hy).2], hflip_inv y⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    have hunion : (Finset.univ : Finset (ι → Bool)) =
        Finset.univ.filter (fun x : ι → Bool ↦ x i₀ = true) ∪
          Finset.univ.filter (fun y : ι → Bool ↦ y i₀ = false) := by
      ext x; cases x i₀ <;> simp
    have hdisj : Disjoint (Finset.univ.filter (fun x : ι → Bool ↦ x i₀ = true))
        (Finset.univ.filter (fun y : ι → Bool ↦ y i₀ = false)) :=
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        simp [h1] at h2
    conv_lhs => rw [hunion, Finset.sum_union hdisj]
  rw [hsplit]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  dsimp [term]; rw [heval_flip, hsign_flip]; ring

/-- Boolean conjunction `⋀ i : ι, x i` on `ι → Bool`. -/
def boolAll {ι : Type*} [Fintype ι] (x : ι → Bool) : Bool := decide (∀ i : ι, x i = true)

/-- Definitional unfolding of `Computability.boolAll`. -/
lemma boolAll_def {ι : Type*} [Fintype ι] (x : ι → Bool) :
    boolAll x = decide (∀ i : ι, x i = true) := by rfl

/-- Over every nontrivial commutative ring `R`, any polynomial `p : MvPolynomial ι R` that
computes `boolAll` on `{0, 1}^ι` has total degree at least `Fintype.card ι`. -/
theorem totalDegree_ge_card_of_evalCube_boolAll {R : Type*} [CommRing R] [Nontrivial R]
    {ι : Type*} [Fintype ι] {p : MvPolynomial ι R}
    (hp : ∀ x : ι → Bool, evalCube p x = boolBit R (boolAll x)) :
    Fintype.card ι ≤ p.totalDegree := by
  classical
  by_contra hlt; push Not at hlt
  have hzero := alternating_evalCube_sum_eq_zero_of_totalDegree_lt hlt
  have hone : ∑ x : (ι → Bool),
      (-1 : R) ^ (Fintype.card ι - BooleanCircuit.hammingWeight x) * evalCube p x = 1 := by
    have hterm : ∀ x : (ι → Bool),
        (-1 : R) ^ (Fintype.card ι - BooleanCircuit.hammingWeight x) * evalCube p x =
          if x = (fun _ ↦ true) then 1 else 0 := by
      intro x; rw [hp x]
      by_cases hx : x = fun _ ↦ true
      · subst hx; simp [boolAll_def, BooleanCircuit.hammingWeight_const_true]
      · have hbf : boolAll x = false := decide_eq_false (fun hall ↦ hx (funext hall))
        simp [hx, hbf]
    simp [hterm]
  rw [hone] at hzero; exact one_ne_zero hzero

/-- Pascal's alternating tail identity for odd binomial coefficients. -/
private lemma alternating_upper_half_choose_odd (k : ℕ) :
    ∑ j ∈ Finset.Icc (k + 1) (2 * k + 1),
      (-1 : ℤ) ^ (2 * k + 1 - j) * ((2 * k + 1).choose j : ℤ) =
      (-1 : ℤ) ^ k * ((2 * k).choose k : ℤ) := by
  let f : ℕ → ℤ := fun j ↦ (-1 : ℤ) ^ (2 * k + 1 - j) * ((2 * k).choose j : ℤ)
  have hbij : ∑ j ∈ Finset.Icc (k + 1) (2 * k + 1),
      (-1 : ℤ) ^ (2 * k + 1 - j) * ((2 * k + 1).choose j : ℤ) =
      ∑ i ∈ Finset.range (k + 1), (f (k + (i + 1)) - f (k + i)) := by
    refine Finset.sum_bij (fun j _ ↦ j - (k + 1))
      (fun j hj ↦ Finset.mem_range.mpr (by
        rcases Finset.mem_Icc.mp hj with ⟨_, _⟩; omega))
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have h1 := (Finset.mem_Icc.mp hj₁).1
        have h2 := (Finset.mem_Icc.mp hj₂).1
        omega)
      (fun i hi ↦ by
        have hik := Finset.mem_range.mp hi
        exact ⟨k + 1 + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj ↦ ?_)
    rcases Finset.mem_Icc.mp hj with ⟨hjk, hj2⟩
    let m := k + (j - (k + 1))
    have hj_eq : j = m + 1 := by omega
    have hpasc : ((2 * k + 1).choose (m + 1) : ℤ) =
        ((2 * k).choose m : ℤ) + ((2 * k).choose (m + 1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ (2 * k) m
    change (-1 : ℤ) ^ (2 * k + 1 - j) * ((2 * k + 1).choose j : ℤ) = f (m + 1) - f m
    rw [hj_eq]; dsimp [f]
    rw [hpasc, show 2 * k + 1 - m = (2 * k + 1 - (m + 1)) + 1 by omega, pow_succ]; ring
  rw [hbij, Finset.sum_range_sub (fun i ↦ f (k + i)) (k + 1)]
  have htop : f (k + (k + 1)) = 0 := by
    dsimp [f]
    rw [show k + (k + 1) = 2 * k + 1 by omega,
      Nat.choose_eq_zero_of_lt (by omega : 2 * k < 2 * k + 1)]; simp
  have hbot : -f (k + 0) = (-1 : ℤ) ^ k * ((2 * k).choose k : ℤ) := by
    dsimp [f]; rw [Nat.add_zero, show 2 * k + 1 - k = k + 1 by omega, pow_succ]; ring
  rw [htop, zero_sub, hbot]

/-- Over every characteristic-zero commutative ring `R`, any polynomial `p` on `2 * k + 1`
variables computing `BooleanCircuit.thresholdFunc (k + 1)` on `{0, 1}^{2k+1}` has total degree at
least `2 * k + 1`. -/
theorem totalDegree_ge_odd_of_evalCube_majority_charZero {R : Type*} [CommRing R] [CharZero R]
    (k : ℕ) {p : MvPolynomial (Fin (2 * k + 1)) R}
    (hp : ∀ x : Fin (2 * k + 1) → Bool,
      evalCube p x = boolBit R (BooleanCircuit.thresholdFunc (k + 1) x)) :
    2 * k + 1 ≤ p.totalDegree := by
  classical
  by_contra hlt; push Not at hlt
  have hlt_card : p.totalDegree < Fintype.card (Fin (2 * k + 1)) := by
    simpa only [Fintype.card_fin] using hlt
  have hzero := alternating_evalCube_sum_eq_zero_of_totalDegree_lt hlt_card
  let n := 2 * k + 1
  have hsum_layers : ∑ x : (Fin n → Bool),
      (-1 : R) ^ (n - BooleanCircuit.hammingWeight x) * evalCube p x =
      (((-1 : ℤ) ^ k * ((2 * k).choose k : ℤ) : ℤ) : R) := by
    have hrew : ∀ x : (Fin n → Bool),
        (-1 : R) ^ (n - BooleanCircuit.hammingWeight x) * evalCube p x =
          if k + 1 ≤ BooleanCircuit.hammingWeight x then
            (-1 : R) ^ (n - BooleanCircuit.hammingWeight x) else 0 := fun x ↦ by
      rw [hp x, BooleanCircuit.thresholdFunc_def]
      by_cases hkx : k + 1 ≤ BooleanCircuit.hammingWeight x <;> simp [hkx]
    simp_rw [hrew]
    have hpart : (Finset.univ : Finset (Fin n → Bool)) =
        (Finset.range (n + 1)).biUnion (fun j ↦
          Finset.univ.filter (fun x : Fin n → Bool ↦ BooleanCircuit.hammingWeight x = j)) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        true_and, true_iff]
      exact ⟨BooleanCircuit.hammingWeight x,
        Nat.lt_succ_of_le (by simpa [n] using BooleanCircuit.hammingWeight_le_card x), rfl⟩
    have hdisj : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint (fun j ↦
        Finset.univ.filter (fun x : Fin n → Bool ↦ BooleanCircuit.hammingWeight x = j)) :=
      fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    rw [hpart, Finset.sum_biUnion hdisj]
    have hcard_layer : ∀ j ≤ n,
        (Finset.univ.filter (fun x : Fin n → Bool ↦ BooleanCircuit.hammingWeight x = j)).card =
          n.choose j := by
      intro j _
      have hpow := Finset.card_powersetCard j (Finset.univ : Finset (Fin n))
      simp only [Finset.card_univ, Fintype.card_fin] at hpow
      rw [← hpow]
      refine Finset.card_bij
        (fun x _ ↦ Finset.univ.filter (fun i ↦ x i = true))
        (fun x hx ↦ Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun x₁ _ x₂ _ heq ↦ by
          ext i; have hiff := Finset.ext_iff.mp heq i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiff
          exact Bool.eq_iff_iff.mpr hiff)
        (fun S hS ↦ ⟨fun i ↦ decide (i ∈ S),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [BooleanCircuit.hammingWeight_def]
            have hSF : Finset.univ.filter (fun i : Fin n ↦ decide (i ∈ S) = true) = S := by
              ext i; simp
            rw [hSF, (Finset.mem_powersetCard.mp hS).2]⟩,
          by ext i; simp⟩)
    have hlayer_val : ∀ j ∈ Finset.range (n + 1),
        (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ BooleanCircuit.hammingWeight x = j),
          if k + 1 ≤ BooleanCircuit.hammingWeight x then
            (-1 : R) ^ (n - BooleanCircuit.hammingWeight x) else 0) =
          if k + 1 ≤ j then ((n.choose j : ℕ) : R) * (-1 : R) ^ (n - j) else 0 := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcongr : ∀ x ∈ Finset.univ.filter
          (fun x : Fin n → Bool ↦ BooleanCircuit.hammingWeight x = j),
          (if k + 1 ≤ BooleanCircuit.hammingWeight x then
            (-1 : R) ^ (n - BooleanCircuit.hammingWeight x) else 0) =
            if k + 1 ≤ j then (-1 : R) ^ (n - j) else 0 :=
        fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hcongr]
      by_cases hkj : k + 1 ≤ j <;> simp [hkj, hcard_layer j hjn]
    rw [Finset.sum_congr rfl hlayer_val]
    have hrange_split : ∑ j ∈ Finset.range (n + 1),
        (if k + 1 ≤ j then ((n.choose j : ℕ) : R) * (-1 : R) ^ (n - j) else 0) =
        ∑ j ∈ Finset.Icc (k + 1) n, (-1 : R) ^ (n - j) * (n.choose j : R) := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (n + 1)).filter (fun j ↦ k + 1 ≤ j) = Finset.Icc (k + 1) n := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hfilt]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hrange_split]
    have hint := alternating_upper_half_choose_odd k
    dsimp [n]; push_cast [← hint]; rfl
  have hcast_zero : (((-1 : ℤ) ^ k * ((2 * k).choose k : ℤ) : ℤ) : R) = 0 := by
    rw [Fintype.card_fin] at hzero; exact hsum_layers.symm.trans hzero
  have hint_zero : (-1 : ℤ) ^ k * ((2 * k).choose k : ℤ) = 0 := Int.cast_eq_zero.mp hcast_zero
  have hpos : (0 : ℤ) < ((2 * k).choose k : ℤ) := Int.natCast_pos.mpr (Nat.choose_pos (by omega))
  rcases mul_eq_zero.mp hint_zero with hpow | hchoose
  · exact pow_ne_zero k (by norm_num : (-1 : ℤ) ≠ 0) hpow
  · linarith

/-- Quadratic polynomial `X 0 * X 1 + X 0 * X 2 + X 1 * X 2` over `ZMod 2`, witnessing that in
characteristic `2` three-variable majority has exact representation degree `2 < 3`. -/
noncomputable def majorityThreeZModTwoPoly : MvPolynomial (Fin 3) (ZMod 2) :=
  MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.X 1 * MvPolynomial.X 2

/-- `majorityThreeZModTwoPoly` has total degree at most `2` and computes three-variable majority
exactly on all `8` points of `Fin 3 → Bool` over `ZMod 2`. -/
theorem evalCube_majorityThreeZModTwoPoly_and_totalDegree :
    majorityThreeZModTwoPoly.totalDegree ≤ 2 ∧
      ∀ x : Fin 3 → Bool,
        evalCube majorityThreeZModTwoPoly x =
          boolBit (ZMod 2) (BooleanCircuit.thresholdFunc 2 x) := by
  refine ⟨?_, ?_⟩
  · unfold majorityThreeZModTwoPoly
    have hpair : ∀ i j : Fin 3,
        (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 3) (ZMod 2)).totalDegree ≤ 2 := by
      intro i j
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le (hpair 0 1) (hpair 0 2)))
        (hpair 1 2))
  · intro x
    have h11 : (1 : ZMod 2) + 1 = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff 2 2).mpr (dvd_refl 2)
    have hw : BooleanCircuit.hammingWeight x =
        boolBit ℕ (x 0) + boolBit ℕ (x 1) + boolBit ℕ (x 2) := by
      have hsum := sum_boolPoint_eq_hammingWeight ℕ x
      rw [Fin.sum_univ_three] at hsum
      simpa only [Nat.cast_id, boolPoint_apply] using hsum.symm
    unfold majorityThreeZModTwoPoly
    rw [BooleanCircuit.thresholdFunc_def, hw]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2
    · simp [hx0, hx1, hx2]
    · simp [hx0, hx1, hx2]
    · simp [hx0, hx1, hx2]
    · simp [hx0, hx1, hx2]
    · simp [hx0, hx1, hx2]
    · simp [hx0, hx1, hx2]
    · simp [hx0, hx1, hx2]
    · simp [hx0, hx1, hx2, h11]

/-- Non-vacuity separation witness for `IsProbabilisticPoly` on two Boolean variables over `ℤ`. -/
theorem exists_isProbabilisticPoly_and_not_isProbabilisticPoly :
    (∃ D : PMF (MvPolynomial (Fin 2) ℤ), IsProbabilisticPoly D boolAll 2 0) ∧
      (∃ D : PMF (MvPolynomial (Fin 2) ℤ), IsProbabilisticPoly D boolAll 0 (1 / 2)) ∧
      ¬ ∃ D : PMF (MvPolynomial (Fin 2) ℤ), IsProbabilisticPoly D boolAll 1 0 := by
  refine ⟨⟨PMF.pure (exactCubePoly ℤ boolAll), isProbabilisticPoly_exactCubePoly ℤ boolAll⟩,
    ⟨_, isProbabilisticPoly_coinFlip boolAll le_rfl⟩, ?_⟩
  rintro ⟨D, hD⟩
  rw [isProbabilisticPoly_zero_iff] at hD
  rcases D.support_nonempty with ⟨p, hp⟩
  have hge := totalDegree_ge_card_of_evalCube_boolAll (hD.2 p hp)
  have hle := hD.1 p hp
  rw [Fintype.card_fin] at hge
  omega

end ExactInterpolationAndLowerBounds

end Computability
