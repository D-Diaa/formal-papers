module

public import PaperLib.RingTheory.Groebner.BorderOrderIdeal
public import PaperLib.RingTheory.Groebner.Colex
public import TauCeti.Data.Finsupp.MonomialOrder.DegRevLex

import PaperLib.Data.Finset.CountingToolbox.FilterIntervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Relation
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Interoperability Bridge: Graded Reverse Lexicographic Order, Colex, and Border Order Ideals

This module bridges three components of commutative algebra and enumerative combinatorics:
the graded reverse lexicographic monomial order `TauCeti.MonomialOrder.degRevLex`, the ascending
lexicographic (colexicographic) monomial order `PaperLib.MonomialOrder.colex`, and the border /
border-index structure of monomial order ideals `LowerSet (σ →₀ ℕ)` from
`PaperLib.RingTheory.Groebner.BorderOrderIdeal`, together with stars-and-bars counting of
homogeneous degree slices via `PaperLib.Data.Finset.CountingToolbox.FilterIntervals`.

## Main results

1. **Degree-graded monotonicity of `degRevLex`**:
   `PaperLib.RingTheory.Groebner.degRevLex_degreeGraded_monotone` establishes that
   `a ≼[degRevLex] b` implies `a.degree ≤ b.degree`, accompanied by strict-degree, monomial
   divisibility, `toDegRevLex`, and homogeneous leading-exponent degree lemmas.
2. **Homogeneous degree-slice duality between `degRevLex` and `colex`**:
   `PaperLib.RingTheory.Groebner.degRevLex_colex_degreeSlice_compare` shows that on any homogeneous
   degree slice `Finsupp.degreeSlice S d`, `a ≺[degRevLex] b ↔ b ≺[colex] a`, accompanied by weak
   order (`≼`), well-foundedness-free `toDegRevLex`/`toColex`, single-variable, and `Fin (n + 1)`
   snoc/init comparisons.
3. **Bayer–Stillman last-variable divisibility characterization**:
   `PaperLib.RingTheory.Groebner.degRevLex_lastVar_divisibility_char` proves that for any
   homogeneous polynomial `f : MvPolynomial (Fin (n + 1)) R` over an arbitrary commutative
   semiring `R`, `(X (Fin.last n)) ^ k ∣ f ↔ (X (Fin.last n)) ^ k ∣ degRevLex.leadingTerm f`,
   with the `k = 1` corollary, the support-exponent characterization
   `degRevLex_lastVar_le_degree_iff`, and the non-homogeneous counterexample
   `bayerStillman_nonhomogeneous_counterexample` witnessing necessity of homogeneity.
4. **Stars-and-bars cardinality and finiteness of degree slices and sublevels**:
   `PaperLib.RingTheory.Groebner.degreeSlice_card_starsBars_simp` proves the `@[simp]` identity
   `(Finsupp.degreeSlice (Set.univ : Set (Fin (n + 1))) d).ncard = (d + n).choose n` (with the
   `Nat.card` form `natCard_degreeSlice_fin`), derived from the general `Finset σ` formula
   `natCard_degreeSlice_finset` via `Nat.multichoose`, together with finiteness of `degreeSlice`
   and `degreeSublevel` and sublevel hockey-stick cardinalities.
5. **Border-index well-foundedness and finite border-rewrite termination**:
   Defines the lexicographic product `borderDegRevLexLt O` of `O.borderIndex` and `degRevLex`,
   proves `WellFounded (borderDegRevLexLt O)` (`borderIndex_wellFounded_degRevLex`), establishes
   minimal-index border decomposition (`exists_minimal_border_decomp`), develops minimal-index
   rewriting (`BorderRewriteStep`) and `degRevLex`-decreasing border rewriting
   (`DegRevLexBorderStep`) with well-foundedness, normal-form characterization, and finite
   `Relation.ReflTransGen` termination into `O`, and proves finiteness of borders and iterated
   borders of finite order ideals.

All results in this module are proved under standard Lean axioms.
-/

public section

open scoped MonomialOrder Pointwise

namespace PaperLib.RingTheory.Groebner

/-! ### Section 1: Degree-graded monotonicity of `degRevLex` -/

/-- The graded reverse lexicographic order on `DegRevLex (σ →₀ ℕ)` is degree-monotone without
requiring well-foundedness hypotheses on `σ`. -/
theorem toDegRevLex_degree_le_of_le {σ : Type*} [LinearOrder σ] {a b : σ →₀ ℕ}
    (h : TauCeti.toDegRevLex a ≤ TauCeti.toDegRevLex b) : a.degree ≤ b.degree := by
  simpa using TauCeti.DegRevLex.monotone_degree h

/-- Strict inequality in total degree implies strict inequality in `DegRevLex (σ →₀ ℕ)`. -/
theorem toDegRevLex_lt_of_degree_lt {σ : Type*} [LinearOrder σ] {a b : σ →₀ ℕ}
    (h : a.degree < b.degree) : TauCeti.toDegRevLex a < TauCeti.toDegRevLex b := by
  rw [TauCeti.DegRevLex.lt_iff]
  exact Or.inl (by simpa using h)

/-- Degree-graded monotonicity of `TauCeti.MonomialOrder.degRevLex`: if `a ≼[degRevLex] b`, then
`a.degree ≤ b.degree`. -/
theorem degRevLex_degreeGraded_monotone {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {a b : σ →₀ ℕ} (h : a ≼[TauCeti.MonomialOrder.degRevLex] b) : a.degree ≤ b.degree := by
  rw [TauCeti.MonomialOrder.degRevLex_le_iff] at h
  exact toDegRevLex_degree_le_of_le h

/-- Strict total-degree inequality implies strict inequality in
`TauCeti.MonomialOrder.degRevLex`. -/
theorem degRevLex_lt_of_degree_lt {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {a b : σ →₀ ℕ} (h : a.degree < b.degree) : a ≺[TauCeti.MonomialOrder.degRevLex] b := by
  rw [TauCeti.MonomialOrder.degRevLex_lt_iff]
  exact toDegRevLex_lt_of_degree_lt h

/-- Componentwise monomial divisibility implies weak inequality in `degRevLex`. -/
theorem degRevLex_le_of_le {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {a b : σ →₀ ℕ} (h : a ≤ b) : a ≼[TauCeti.MonomialOrder.degRevLex] b := by
  have hzero : (0 : σ →₀ ℕ) ≼[TauCeti.MonomialOrder.degRevLex] (b - a) := by
    rw [map_zero]
    exact TauCeti.MonomialOrder.degRevLex.zero_le _
  have hadd := add_le_add_left hzero (TauCeti.MonomialOrder.degRevLex.toSyn a)
  rw [← map_add, ← map_add, zero_add, tsub_add_cancel_of_le h] at hadd
  exact hadd

/-- Strict componentwise monomial divisibility implies strict inequality in `degRevLex`. -/
theorem degRevLex_lt_of_lt {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {a b : σ →₀ ℕ} (h : a < b) : a ≺[TauCeti.MonomialOrder.degRevLex] b := by
  exact lt_of_le_of_ne (degRevLex_le_of_le h.le) (by
    intro heq
    exact h.ne (TauCeti.MonomialOrder.degRevLex.toSyn.injective heq))

/-- Explicit characterization of strict `degRevLex` inequality via total degree and reversed
colexicographic order `toColex`. -/
theorem degRevLex_lt_iff_degree_lt_or_toColex {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {a b : σ →₀ ℕ} :
    a ≺[TauCeti.MonomialOrder.degRevLex] b ↔
      a.degree < b.degree ∨ a.degree = b.degree ∧ toColex b < toColex a := by
  rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff]
  simp

/-- Explicit characterization of weak `degRevLex` inequality via total degree and reversed
colexicographic order `toColex`. -/
theorem degRevLex_le_iff_degree_lt_or_toColex {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {a b : σ →₀ ℕ} :
    a ≼[TauCeti.MonomialOrder.degRevLex] b ↔
      a.degree < b.degree ∨ a.degree = b.degree ∧ toColex b ≤ toColex a := by
  rw [TauCeti.MonomialOrder.degRevLex_le_iff, TauCeti.DegRevLex.le_iff]
  simp

/-- The `degRevLex` leading exponent of a nonzero homogeneous polynomial of degree `d` has total
degree `d`. -/
theorem degRevLex_degree_eq_of_isHomogeneous {σ R : Type*} [LinearOrder σ] [WellFoundedGT σ]
    [CommSemiring R] {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    (TauCeti.MonomialOrder.degRevLex.degree f).degree = d := by
  have hmem : TauCeti.MonomialOrder.degRevLex.degree f ∈ f.support :=
    TauCeti.MonomialOrder.degRevLex.degree_mem_support hf0
  rw [MvPolynomial.mem_support_iff] at hmem
  by_contra hne
  exact hmem (hf.coeff_eq_zero hne)

/-! ### Section 2: Homogeneous degree-slice duality between `degRevLex` and `colex` -/

/-- On equal-degree exponent vectors, strict `toDegRevLex` order is the exact reverse of strict
`toColex` order, with no well-foundedness assumption on `σ`. -/
theorem toDegRevLex_lt_iff_toColex_gt_of_degree_eq {σ : Type*} [LinearOrder σ]
    {a b : σ →₀ ℕ} (hdeg : a.degree = b.degree) :
    TauCeti.toDegRevLex a < TauCeti.toDegRevLex b ↔ toColex b < toColex a := by
  rw [TauCeti.DegRevLex.lt_iff]
  simp [hdeg]

/-- On equal-degree exponent vectors, weak `toDegRevLex` order is the exact reverse of weak
`toColex` order, with no well-foundedness assumption on `σ`. -/
theorem toDegRevLex_le_iff_toColex_ge_of_degree_eq {σ : Type*} [LinearOrder σ]
    {a b : σ →₀ ℕ} (hdeg : a.degree = b.degree) :
    TauCeti.toDegRevLex a ≤ TauCeti.toDegRevLex b ↔ toColex b ≤ toColex a := by
  rw [TauCeti.DegRevLex.le_iff]
  simp [hdeg]

private lemma toColex_lt_iff_monomialOrder_colex_lt {σ : Type*} [LinearOrder σ] [WellFoundedLT σ]
    {a b : σ →₀ ℕ} :
    toColex a < toColex b ↔ a ≺[PaperLib.MonomialOrder.colex] b := by
  rw [Finsupp.Colex.lt_iff, PaperLib.MonomialOrder.colex_lt_iff]
  simp

/-- On equal-degree exponent vectors, strict `degRevLex` order is the exact reverse of strict
`PaperLib.MonomialOrder.colex`. -/
theorem degRevLex_lt_iff_colex_gt_of_degree_eq {σ : Type*} [LinearOrder σ]
    [WellFoundedLT σ] [WellFoundedGT σ] {a b : σ →₀ ℕ} (hdeg : a.degree = b.degree) :
    a ≺[TauCeti.MonomialOrder.degRevLex] b ↔ b ≺[PaperLib.MonomialOrder.colex] a := by
  rw [TauCeti.MonomialOrder.degRevLex_lt_iff, toDegRevLex_lt_iff_toColex_gt_of_degree_eq hdeg,
    toColex_lt_iff_monomialOrder_colex_lt]

/-- On equal-degree exponent vectors, weak `degRevLex` order is the exact reverse of weak
`PaperLib.MonomialOrder.colex`. -/
theorem degRevLex_le_iff_colex_ge_of_degree_eq {σ : Type*} [LinearOrder σ]
    [WellFoundedLT σ] [WellFoundedGT σ] {a b : σ →₀ ℕ} (hdeg : a.degree = b.degree) :
    a ≼[TauCeti.MonomialOrder.degRevLex] b ↔ b ≼[PaperLib.MonomialOrder.colex] a := by
  rw [le_iff_eq_or_lt, le_iff_eq_or_lt]
  have heq : TauCeti.MonomialOrder.degRevLex.toSyn a = TauCeti.MonomialOrder.degRevLex.toSyn b ↔
      PaperLib.MonomialOrder.colex.toSyn b = PaperLib.MonomialOrder.colex.toSyn a := by
    constructor <;> intro h
    · exact congrArg PaperLib.MonomialOrder.colex.toSyn
        (TauCeti.MonomialOrder.degRevLex.toSyn.injective h).symm
    · exact congrArg TauCeti.MonomialOrder.degRevLex.toSyn
        (PaperLib.MonomialOrder.colex.toSyn.injective h).symm
  rw [heq, degRevLex_lt_iff_colex_gt_of_degree_eq hdeg]

/-- On any homogeneous degree slice `Finsupp.degreeSlice S d`, strict `degRevLex` comparison is the
exact reverse of strict `PaperLib.MonomialOrder.colex` comparison. -/
theorem degRevLex_colex_degreeSlice_compare {σ : Type*} [LinearOrder σ]
    [WellFoundedLT σ] [WellFoundedGT σ] {S : Set σ} {d : ℕ} {a b : σ →₀ ℕ}
    (ha : a ∈ Finsupp.degreeSlice S d) (hb : b ∈ Finsupp.degreeSlice S d) :
    a ≺[TauCeti.MonomialOrder.degRevLex] b ↔ b ≺[PaperLib.MonomialOrder.colex] a := by
  rw [Finsupp.mem_degreeSlice_iff] at ha hb
  exact degRevLex_lt_iff_colex_gt_of_degree_eq (ha.2.trans hb.2.symm)

/-- On any homogeneous degree slice `Finsupp.degreeSlice S d`, weak `degRevLex` comparison is the
exact reverse of weak `PaperLib.MonomialOrder.colex` comparison. -/
theorem degRevLex_colex_degreeSlice_le_iff {σ : Type*} [LinearOrder σ]
    [WellFoundedLT σ] [WellFoundedGT σ] {S : Set σ} {d : ℕ} {a b : σ →₀ ℕ}
    (ha : a ∈ Finsupp.degreeSlice S d) (hb : b ∈ Finsupp.degreeSlice S d) :
    a ≼[TauCeti.MonomialOrder.degRevLex] b ↔ b ≼[PaperLib.MonomialOrder.colex] a := by
  rw [Finsupp.mem_degreeSlice_iff] at ha hb
  exact degRevLex_le_iff_colex_ge_of_degree_eq (ha.2.trans hb.2.symm)

/-- Single-variable weak comparison bridging `TauCeti.MonomialOrder.degRevLex_single_le_iff` and
`MonomialOrder.colex_single_le_iff`. -/
theorem degRevLex_single_le_iff_colex_ge {σ : Type*} [LinearOrder σ]
    [WellFoundedLT σ] [WellFoundedGT σ] (i j : σ) :
    Finsupp.single i 1 ≼[TauCeti.MonomialOrder.degRevLex] Finsupp.single j 1 ↔
      Finsupp.single j 1 ≼[PaperLib.MonomialOrder.colex] Finsupp.single i 1 := by
  rw [TauCeti.MonomialOrder.degRevLex_single_le_iff, MonomialOrder.colex_single_le_iff]

/-- Single-variable strict comparison bridging `degRevLex` and `colex`. -/
theorem degRevLex_single_lt_iff_colex_gt {σ : Type*} [LinearOrder σ]
    [WellFoundedLT σ] [WellFoundedGT σ] (i j : σ) :
    Finsupp.single i 1 ≺[TauCeti.MonomialOrder.degRevLex] Finsupp.single j 1 ↔
      Finsupp.single j 1 ≺[PaperLib.MonomialOrder.colex] Finsupp.single i 1 := by
  exact degRevLex_colex_degreeSlice_compare
    (Finsupp.single_mem_degreeSlice_univ_one i)
    (Finsupp.single_mem_degreeSlice_univ_one j)

private lemma degree_eq_degree_init_add_last {n : ℕ} (a : Fin (n + 1) →₀ ℕ) :
    a.degree = a.init.degree + a (Fin.last n) := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_castSucc]
  simp [Finsupp.init_apply]

/-- On equal-degree exponents over `Fin (n + 1)`, strict `degRevLex` comparison decomposes at the
last coordinate and `Finsupp.init` via `MonomialOrder.colex_lt_iff_snoc`. -/
theorem degRevLex_lt_iff_snoc_of_degree_eq {n : ℕ} {a b : Fin (n + 1) →₀ ℕ}
    (hdeg : a.degree = b.degree) :
    a ≺[TauCeti.MonomialOrder.degRevLex] b ↔
      b (Fin.last n) < a (Fin.last n) ∨
        b (Fin.last n) = a (Fin.last n) ∧ b.init ≺[PaperLib.MonomialOrder.colex] a.init := by
  rw [degRevLex_lt_iff_colex_gt_of_degree_eq hdeg, MonomialOrder.colex_lt_iff_snoc]

/-- Recursive `Fin (n + 1)` characterization of equal-degree `degRevLex` comparison in terms of
the last variable and `degRevLex` on `Finsupp.init`. -/
theorem degRevLex_lt_iff_snoc_degRevLex_of_degree_eq {n : ℕ} {a b : Fin (n + 1) →₀ ℕ}
    (hdeg : a.degree = b.degree) :
    a ≺[TauCeti.MonomialOrder.degRevLex] b ↔
      b (Fin.last n) < a (Fin.last n) ∨
        b (Fin.last n) = a (Fin.last n) ∧
          a.init ≺[TauCeti.MonomialOrder.degRevLex] b.init := by
  rw [degRevLex_lt_iff_snoc_of_degree_eq hdeg]
  constructor
  · rintro (hlt | ⟨heq, hinit⟩)
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      have hinit_deg : a.init.degree = b.init.degree := by
        have ha := degree_eq_degree_init_add_last a
        have hb := degree_eq_degree_init_add_last b
        omega
      exact (degRevLex_lt_iff_colex_gt_of_degree_eq hinit_deg).mpr hinit
  · rintro (hlt | ⟨heq, hinit⟩)
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      have hinit_deg : a.init.degree = b.init.degree := by
        have ha := degree_eq_degree_init_add_last a
        have hb := degree_eq_degree_init_add_last b
        omega
      exact (degRevLex_lt_iff_colex_gt_of_degree_eq hinit_deg).mp hinit

/-- Among two exponents of equal total degree over `Fin (n + 1)`, the `degRevLex`-larger exponent
has the smaller (or equal) exponent in the last variable `Fin.last n`. -/
theorem degRevLex_last_le_of_le_of_degree_eq {n : ℕ} {a b : Fin (n + 1) →₀ ℕ}
    (hdeg : a.degree = b.degree) (hle : a ≼[TauCeti.MonomialOrder.degRevLex] b) :
    b (Fin.last n) ≤ a (Fin.last n) := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · rw [degRevLex_lt_iff_snoc_of_degree_eq hdeg] at hlt
    rcases hlt with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  · have hab : a = b := TauCeti.MonomialOrder.degRevLex.toSyn.injective heq
    simp [hab]

/-! ### Section 3: Bayer–Stillman last-variable divisibility characterization -/

/-- A variable power `(X i) ^ k` divides a multivariate polynomial `f` over an arbitrary commutative
semiring `R` if and only if every exponent in `f.support` has `i`-coordinate at least `k`. -/
theorem X_pow_dvd_iff_forall_mem_support {σ R : Type*} [CommSemiring R]
    (i : σ) (k : ℕ) (f : MvPolynomial σ R) :
    (MvPolynomial.X i : MvPolynomial σ R) ^ k ∣ f ↔ ∀ e ∈ f.support, k ≤ e i := by
  have hXpow : (MvPolynomial.X i : MvPolynomial σ R) ^ k =
      MvPolynomial.monomial (Finsupp.single i k) (1 : R) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  constructor
  · rintro ⟨g, rfl⟩ e he
    rw [MvPolynomial.mem_support_iff, hXpow, MvPolynomial.coeff_monomial_mul'] at he
    split_ifs at he with hle
    · simpa using hle i
    · exact absurd rfl he
  · intro hsupp
    classical
    refine ⟨∑ e ∈ f.support, MvPolynomial.monomial (e - Finsupp.single i k) (f.coeff e), ?_⟩
    rw [hXpow, Finset.mul_sum]
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [MvPolynomial.monomial_mul_monomial, one_mul]
    have hle : Finsupp.single i k ≤ e := by
      intro j
      by_cases hji : j = i
      · subst hji
        simpa using hsupp e he
      · simp [Ne.symm hji]
    rw [add_tsub_cancel_of_le hle]

/-- For a homogeneous polynomial `f` over `Fin (n + 1)`, the `degRevLex` leading exponent minimizes
the exponent of the last variable across `f.support`. -/
theorem degRevLex_last_le_of_isHomogeneous {n d : ℕ} {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Fin (n + 1)) R} (hf : f.IsHomogeneous d) {e : Fin (n + 1) →₀ ℕ}
    (he : e ∈ f.support) :
    (TauCeti.MonomialOrder.degRevLex.degree f) (Fin.last n) ≤ e (Fin.last n) := by
  have hf0 : f ≠ 0 := by
    intro h0
    simp [h0] at he
  have hdeg_e : e.degree = d := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp he) (hf.coeff_eq_zero hne)
  have hdeg_lt : (TauCeti.MonomialOrder.degRevLex.degree f).degree = d :=
    degRevLex_degree_eq_of_isHomogeneous hf hf0
  exact degRevLex_last_le_of_le_of_degree_eq (hdeg_e.trans hdeg_lt.symm)
    (TauCeti.MonomialOrder.degRevLex.le_degree he)

/-- Exponent-level Bayer–Stillman criterion: for a nonzero homogeneous polynomial `f` over
`Fin (n + 1)`, the last-variable exponent of `degRevLex.degree f` is at least `k` if and only if
every exponent in `f.support` has last-variable exponent at least `k`. -/
theorem degRevLex_lastVar_le_degree_iff {n d k : ℕ} {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Fin (n + 1)) R} (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    k ≤ (TauCeti.MonomialOrder.degRevLex.degree f) (Fin.last n) ↔
      ∀ e ∈ f.support, k ≤ e (Fin.last n) := by
  constructor
  · intro hk e he
    exact le_trans hk (degRevLex_last_le_of_isHomogeneous hf he)
  · intro hall
    exact hall _ (TauCeti.MonomialOrder.degRevLex.degree_mem_support hf0)

/-- Bayer–Stillman last-variable divisibility characterization of `degRevLex`: for any homogeneous
polynomial `f : MvPolynomial (Fin (n + 1)) R` over a commutative semiring `R`,
`(X (Fin.last n)) ^ k` divides `f` if and only if it divides `degRevLex.leadingTerm f`. -/
theorem degRevLex_lastVar_divisibility_char {n d k : ℕ} {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Fin (n + 1)) R} (hf : f.IsHomogeneous d) :
    (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ k ∣ f ↔
      (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ k ∣
        TauCeti.MonomialOrder.degRevLex.leadingTerm f := by
  by_cases hf0 : f = 0
  · subst hf0
    simp [TauCeti.MonomialOrder.degRevLex.leadingTerm_zero]
  · rw [X_pow_dvd_iff_forall_mem_support, X_pow_dvd_iff_forall_mem_support,
      ← degRevLex_lastVar_le_degree_iff hf hf0]
    have hlc : TauCeti.MonomialOrder.degRevLex.leadingCoeff f ≠ 0 :=
      (TauCeti.MonomialOrder.degRevLex.leadingCoeff_ne_zero_iff).mpr hf0
    classical
    have hsupp : (TauCeti.MonomialOrder.degRevLex.leadingTerm f).support =
        {TauCeti.MonomialOrder.degRevLex.degree f} := by
      rw [MonomialOrder.leadingTerm, MvPolynomial.support_monomial]
      simp [hlc]
    simp [hsupp]

/-- First-power (`k = 1`) Bayer–Stillman divisibility corollary: a homogeneous polynomial `f` is
divisible by the last variable `X (Fin.last n)` if and only if its `degRevLex` leading term is. -/
theorem degRevLex_lastVar_dvd_iff_dvd_leadingTerm {n d : ℕ} {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Fin (n + 1)) R} (hf : f.IsHomogeneous d) :
    (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ∣ f ↔
      (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ∣
        TauCeti.MonomialOrder.degRevLex.leadingTerm f := by
  simpa using degRevLex_lastVar_divisibility_char (k := 1) hf

/-! ### Section 4: Stars-and-bars cardinality and finiteness of degree slices and sublevels -/

private noncomputable def degreeSliceFinsetEquivWeakCompositions {σ : Type*}
    (s : Finset σ) (d : ℕ) :
    ↥(Finsupp.degreeSlice (s : Set σ) d) ≃ Finset.CountingToolbox.weakCompositions s.card d := by
  classical
  let e : s ≃ Fin s.card := s.equivFin
  refine
    { toFun := fun ⟨α, hα⟩ ↦
        ⟨fun j ↦ α (e.symm j).1, ?_⟩
      invFun := fun ⟨x, hx⟩ ↦
        ⟨Finsupp.onFinset s (fun i ↦ if hi : i ∈ s then x (e ⟨i, hi⟩) else 0) (by
            intro i hi
            by_contra hns
            simp [hns] at hi), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rw [Finset.CountingToolbox.mem_weakCompositions]
    rw [Finsupp.mem_degreeSlice_iff] at hα
    have hsub : α.support ⊆ s := by
      intro i hi
      exact (Finsupp.mem_supportedOn_iff_support_subset.mp hα.1) hi
    calc
      ∑ j : Fin s.card, α (e.symm j).1
        = ∑ i : s, α i.1 := by
            exact Fintype.sum_equiv e.symm (fun j ↦ α (e.symm j).1) (fun i ↦ α i.1)
              (fun _ ↦ rfl)
      _ = ∑ i ∈ s, α i := Finset.sum_coe_sort s (fun i ↦ α i)
      _ = ∑ i ∈ α.support, α i := by
            symm
            exact Finset.sum_subset hsub (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)
      _ = α.degree := by rw [Finsupp.degree_apply]
      _ = d := hα.2
  · rw [Finset.CountingToolbox.mem_weakCompositions] at hx
    rw [Finsupp.mem_degreeSlice_iff]
    refine ⟨?_, ?_⟩
    · rw [Finsupp.mem_supportedOn_iff]
      intro i hi
      have hni : i ∉ s := hi
      simp [Finsupp.onFinset_apply, hni]
    · have hsub :
          (Finsupp.onFinset s (fun i ↦ if hi : i ∈ s then x (e ⟨i, hi⟩) else 0) (by
            intro i hi
            by_contra hns
            simp [hns] at hi)).support ⊆ s :=
        Finsupp.support_onFinset_subset
      rw [Finsupp.degree_apply]
      calc
        (Finsupp.onFinset s (fun i ↦ if hi : i ∈ s then x (e ⟨i, hi⟩) else 0) _).sum
            (fun _ n ↦ n)
          = ∑ i ∈ s, if hi : i ∈ s then x (e ⟨i, hi⟩) else 0 := by
              rw [Finsupp.sum_of_support_subset _ hsub (fun _ n ↦ n) (fun _ _ ↦ rfl)]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [Finsupp.onFinset_apply]
        _ = ∑ i : s, x (e i) := by
              rw [← Finset.sum_coe_sort s (fun i ↦ if hi : i ∈ s then x (e ⟨i, hi⟩) else 0)]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [i.2]
        _ = ∑ j : Fin s.card, x j := by
              exact Fintype.sum_equiv e (fun i ↦ x (e i)) (fun j ↦ x j) (fun _ ↦ rfl)
        _ = d := hx
  · rintro ⟨α, hα⟩
    apply Subtype.ext
    ext i
    rw [Finsupp.onFinset_apply]
    by_cases hi : i ∈ s
    · simp [hi]
    · rw [Finsupp.mem_degreeSlice_iff, Finsupp.mem_supportedOn_iff] at hα
      simp [hi, hα.1 i hi]
  · rintro ⟨x, hx⟩
    apply Subtype.ext
    funext j
    simp [Finsupp.onFinset_apply, (e.symm j).2]

/-- Every homogeneous degree slice `Finsupp.degreeSlice S d` supported on a finite variable set `S`
is finite. -/
theorem finite_degreeSlice {σ : Type*} {S : Set σ} (hS : S.Finite) (d : ℕ) :
    (Finsupp.degreeSlice S d).Finite := by
  have hEq : S = (hS.toFinset : Set σ) := by simp
  rw [hEq]
  have : Finite ↥(Finsupp.degreeSlice (hS.toFinset : Set σ) d) :=
    Finite.of_equiv _ (degreeSliceFinsetEquivWeakCompositions hS.toFinset d).symm
  exact Set.toFinite _

/-- General stars-and-bars cardinality formula for a homogeneous degree slice supported on a finite
set `s : Finset σ`, expressed via `Nat.multichoose`. -/
theorem natCard_degreeSlice_finset {σ : Type*} (s : Finset σ) (d : ℕ) :
    Nat.card ↥(Finsupp.degreeSlice (s : Set σ) d) = Nat.multichoose s.card d := by
  rw [Nat.card_congr (degreeSliceFinsetEquivWeakCompositions s d), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  cases hk : s.card with
  | zero =>
      rw [Finset.CountingToolbox.card_weakCompositions_zero]
      cases d with
      | zero => simp [Nat.multichoose_zero_right]
      | succ d => simp [Nat.multichoose_zero_succ]
  | succ m =>
      rw [Finset.CountingToolbox.card_weakCompositions_succ, Nat.multichoose_eq]
      have h1 : m + 1 + d - 1 = d + m := by omega
      rw [h1, Nat.choose_symm_add]

/-- Stars-and-bars cardinality of the degree-`d` homogeneous slice in `n + 1` variables
(in `Set.ncard` normal form so `simp` also discharges `Nat.card ↥(Finsupp.degreeSlice ...)`). -/
@[simp]
theorem degreeSlice_card_starsBars_simp (n d : ℕ) :
    (Finsupp.degreeSlice (Set.univ : Set (Fin (n + 1))) d).ncard = (d + n).choose n := by
  have huniv : (Set.univ : Set (Fin (n + 1))) = ((Finset.univ : Finset (Fin (n + 1))) : Set _) :=
    by simp
  rw [← Nat.card_coe_set_eq, huniv, natCard_degreeSlice_finset]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.multichoose_eq]
  have h1 : n + 1 + d - 1 = d + n := by omega
  rw [h1, Nat.choose_symm_add]

/-- Stars-and-bars `Nat.card` identity for the degree-`d` homogeneous slice in `n + 1`
variables. -/
theorem natCard_degreeSlice_fin (n d : ℕ) :
    Nat.card ↥(Finsupp.degreeSlice (Set.univ : Set (Fin (n + 1))) d) = (d + n).choose n := by
  simp

/-- Every strict degree sublevel `Finsupp.degreeSublevel S a` supported on a finite variable set
`S` is finite. -/
theorem finite_degreeSublevel {σ : Type*} {S : Set σ} (hS : S.Finite) (a : ℕ) :
    (Finsupp.degreeSublevel S a).Finite := by
  induction a with
  | zero =>
      rw [Finsupp.degreeSublevel_zero]
      exact Set.finite_empty
  | succ a ih =>
      rw [Finsupp.degreeSublevel_succ]
      exact ih.union (finite_degreeSlice hS a)

private lemma natCard_union_disjoint {α : Type*} {s t : Set α}
    (hdisj : Disjoint s t) (hs : s.Finite) (ht : t.Finite) :
    Nat.card ↥(s ∪ t) = Nat.card ↥s + Nat.card ↥t := by
  classical
  let _ : Fintype ↥s := hs.fintype
  let _ : Fintype ↥t := ht.fintype
  let _ : Fintype ↥(s ∪ t) := (hs.union ht).fintype
  have heq : hs.toFinset ∪ ht.toFinset = (hs.union ht).toFinset := by
    ext x
    simp
  have hdisjF : Disjoint hs.toFinset ht.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact Set.disjoint_left.mp hdisj (hs.mem_toFinset.mp hx) (ht.mem_toFinset.mp hy)
  calc
    Nat.card ↥(s ∪ t) = (hs.union ht).toFinset.card := by
        rw [Nat.card_eq_fintype_card, ← Set.Finite.card_toFinset (hs.union ht)]
    _ = (hs.toFinset ∪ ht.toFinset).card := by rw [heq]
    _ = hs.toFinset.card + ht.toFinset.card := Finset.card_union_of_disjoint hdisjF
    _ = Nat.card ↥s + Nat.card ↥t := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Set.Finite.card_toFinset hs, Set.Finite.card_toFinset ht]

/-- Cardinality of a strict degree sublevel `Finsupp.degreeSublevel (s : Set σ) a` as the sum of
the stars-and-bars counts over all degrees `< a`. -/
theorem natCard_degreeSublevel_finset {σ : Type*} (s : Finset σ) (a : ℕ) :
    Nat.card ↥(Finsupp.degreeSublevel (s : Set σ) a) =
      ∑ d ∈ Finset.range a, Nat.multichoose s.card d := by
  induction a with
  | zero =>
      simp [Finsupp.degreeSublevel_zero]
  | succ a ih =>
      have hdisj : Disjoint (Finsupp.degreeSublevel (s : Set σ) a)
          (Finsupp.degreeSlice (s : Set σ) a) := by
        rw [Set.disjoint_left]
        intro α hsub hsl
        rw [Finsupp.mem_degreeSublevel_iff] at hsub
        rw [Finsupp.mem_degreeSlice_iff] at hsl
        omega
      have hfin1 : (Finsupp.degreeSublevel (s : Set σ) a).Finite :=
        finite_degreeSublevel s.finite_toSet a
      have hfin2 : (Finsupp.degreeSlice (s : Set σ) a).Finite :=
        finite_degreeSlice s.finite_toSet a
      rw [Finsupp.degreeSublevel_succ, natCard_union_disjoint hdisj hfin1 hfin2,
        ih, natCard_degreeSlice_finset, Finset.sum_range_succ]

/-- Hockey-stick cardinality formula for the strict degree sublevel of degree `< a` in `n + 1`
variables: `Nat.card ↥(Finsupp.degreeSublevel Set.univ a) = (a + n).choose (n + 1)`. -/
theorem natCard_degreeSublevel_fin (n a : ℕ) :
    Nat.card ↥(Finsupp.degreeSublevel (Set.univ : Set (Fin (n + 1))) a) =
      (a + n).choose (n + 1) := by
  have huniv : (Set.univ : Set (Fin (n + 1))) = ((Finset.univ : Finset (Fin (n + 1))) : Set _) :=
    by simp
  rw [huniv, natCard_degreeSublevel_finset]
  induction a with
  | zero =>
      simp
  | succ a ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Finset.card_univ, Fintype.card_fin, Nat.multichoose_eq]
      have h1 : n + 1 + a - 1 = a + n := by omega
      rw [h1, Nat.choose_symm_add]
      have h2 : a + 1 + n = (a + n) + 1 := by omega
      rw [h2, Nat.choose_succ_succ, Nat.add_comm]

/-! ### Section 5: Border-index well-foundedness and finite border-rewrite termination -/

/-- Strict lexicographic product of `O.borderIndex` and `TauCeti.MonomialOrder.degRevLex`. -/
def borderDegRevLexLt {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    (O : LowerSet (σ →₀ ℕ)) (a b : σ →₀ ℕ) : Prop :=
  O.borderIndex a < O.borderIndex b ∨
    O.borderIndex a = O.borderIndex b ∧ a ≺[TauCeti.MonomialOrder.degRevLex] b

/-- Definitional expansion of `borderDegRevLexLt`. -/
theorem borderDegRevLexLt_def {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    (O : LowerSet (σ →₀ ℕ)) :
    borderDegRevLexLt O = fun a b ↦
      O.borderIndex a < O.borderIndex b ∨
        O.borderIndex a = O.borderIndex b ∧ a ≺[TauCeti.MonomialOrder.degRevLex] b := (rfl)

/-- Pointwise characterization of `borderDegRevLexLt`. -/
@[simp]
theorem borderDegRevLexLt_iff {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {O : LowerSet (σ →₀ ℕ)} {a b : σ →₀ ℕ} :
    borderDegRevLexLt O a b ↔
      O.borderIndex a < O.borderIndex b ∨
        O.borderIndex a = O.borderIndex b ∧ a ≺[TauCeti.MonomialOrder.degRevLex] b := Iff.rfl

/-- `borderDegRevLexLt O` is irreflexive. -/
theorem borderDegRevLexLt_irrefl {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    (O : LowerSet (σ →₀ ℕ)) (a : σ →₀ ℕ) : ¬ borderDegRevLexLt O a a := by
  rw [borderDegRevLexLt_iff]
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

/-- `borderDegRevLexLt O` is transitive. -/
theorem borderDegRevLexLt_trans {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {O : LowerSet (σ →₀ ℕ)} {a b c : σ →₀ ℕ}
    (hab : borderDegRevLexLt O a b) (hbc : borderDegRevLexLt O b c) :
    borderDegRevLexLt O a c := by
  rw [borderDegRevLexLt_iff] at hab hbc ⊢
  rcases hab with h1 | ⟨h1, hlt1⟩
  · rcases hbc with h2 | ⟨h2, _⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (h2 ▸ h1)
  · rcases hbc with h2 | ⟨h2, hlt2⟩
    · exact Or.inl (h1.symm ▸ h2)
    · exact Or.inr ⟨h1.trans h2, lt_trans hlt1 hlt2⟩

/-- Strict decrease in border index implies strict decrease in `borderDegRevLexLt O`. -/
theorem borderDegRevLexLt_of_borderIndex_lt {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {O : LowerSet (σ →₀ ℕ)} {a b : σ →₀ ℕ} (h : O.borderIndex a < O.borderIndex b) :
    borderDegRevLexLt O a b :=
  Or.inl h

/-- Equal border index together with strict `degRevLex` inequality implies `borderDegRevLexLt`. -/
theorem borderDegRevLexLt_of_eq_of_degRevLex_lt {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {O : LowerSet (σ →₀ ℕ)} {a b : σ →₀ ℕ}
    (heq : O.borderIndex a = O.borderIndex b) (hlt : a ≺[TauCeti.MonomialOrder.degRevLex] b) :
    borderDegRevLexLt O a b :=
  Or.inr ⟨heq, hlt⟩

/-- The lexicographic product `borderDegRevLexLt O` of `O.borderIndex` and `degRevLex` is
well-founded on `σ →₀ ℕ` whenever `[LinearOrder σ] [WellFoundedGT σ]`. -/
theorem borderIndex_wellFounded_degRevLex {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    (O : LowerSet (σ →₀ ℕ)) : WellFounded (borderDegRevLexLt O) := by
  have hwf : WellFounded (Prod.Lex (· < · : ℕ → ℕ → Prop)
      (· < · : TauCeti.DegRevLex (σ →₀ ℕ) → TauCeti.DegRevLex (σ →₀ ℕ) → Prop)) :=
    WellFounded.prod_lex wellFounded_lt
      (wellFounded_lt : WellFounded (· < · : TauCeti.DegRevLex (σ →₀ ℕ) → _ → Prop))
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·))
      fun a ↦ (O.borderIndex a, TauCeti.toDegRevLex a)) ?_ (InvImage.wf _ hwf)
  intro a b hab
  rw [borderDegRevLexLt_iff] at hab
  change Prod.Lex (· < ·) (· < ·) (O.borderIndex a, TauCeti.toDegRevLex a)
    (O.borderIndex b, TauCeti.toDegRevLex b)
  rcases hab with hlt | ⟨heq, hlt⟩
  · exact Prod.Lex.left _ _ hlt
  · rw [TauCeti.MonomialOrder.degRevLex_lt_iff] at hlt
    rw [heq]
    exact Prod.Lex.right _ hlt

/-- Minimal-index border decomposition: every exponent `t ∉ O` relative to a nonempty order ideal
`O` decomposes as `t = u + b` with `b ∈ O.border` and `u.degree + 1 = O.borderIndex t`. -/
theorem exists_minimal_border_decomp {σ : Type*} {O : LowerSet (σ →₀ ℕ)}
    (hO : (O : Set (σ →₀ ℕ)).Nonempty) {t : σ →₀ ℕ} (ht : t ∉ O) :
    ∃ (u b : σ →₀ ℕ), b ∈ O.border ∧ t = u + b ∧ u.degree + 1 = O.borderIndex t := by
  have hpos : O.borderIndex t ≠ 0 := by
    intro h0
    exact ht ((O.borderIndex_eq_zero_iff hO).mp h0)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hleast := O.isLeast_degree_decomp_borderIndex hO t
  obtain ⟨t₁, ht₁, t₂, ht₂, hsum⟩ := hleast.1
  rw [Finsupp.mem_degreeSlice_iff] at ht₂
  have ht₂_ne : t₂ ≠ 0 := by
    intro h0
    have : t₂.degree = 0 := by simp [h0]
    omega
  obtain ⟨i, hi⟩ : ∃ i : σ, 0 < t₂ i := by
    by_contra hnone
    push Not at hnone
    apply ht₂_ne
    ext j
    exact Nat.eq_zero_of_le_zero (hnone j)
  have hsingle_le : Finsupp.single i 1 ≤ t₂ := by
    intro j
    by_cases hji : j = i
    · subst hji
      simpa using Nat.succ_le_of_lt hi
    · simp [Ne.symm hji]
  let u : σ →₀ ℕ := t₂ - Finsupp.single i 1
  let b : σ →₀ ℕ := Finsupp.single i 1 + t₁
  have hub : t = u + b := by
    calc
      t = t₁ + t₂ := hsum.symm
      _ = t₁ + (Finsupp.single i 1 + u) := by
            rw [add_tsub_cancel_of_le hsingle_le]
      _ = u + b := by
            dsimp only [b]
            abel
  have hudeg : u.degree + 1 = O.borderIndex t := by
    have hdeg_add : (Finsupp.single i 1 + u).degree = (Finsupp.single i 1).degree + u.degree :=
      map_add Finsupp.degree (Finsupp.single i 1) u
    rw [add_tsub_cancel_of_le hsingle_le] at hdeg_add
    have hsdeg : (Finsupp.single i 1).degree = 1 := by simp
    omega
  have hb_not_mem : b ∉ O := by
    intro hbO
    have hu_slice : u ∈ Finsupp.degreeSlice Set.univ m := by
      rw [Finsupp.mem_degreeSlice_iff]
      refine ⟨by simp [Finsupp.supportedOn_univ], ?_⟩
      omega
    have hle : O.borderIndex t ≤ m := hleast.2 ⟨b, hbO, u, hu_slice, by rw [add_comm, ← hub]⟩
    omega
  have hb_mem : b ∈ O.border := by
    rw [LowerSet.mem_border_iff]
    exact ⟨⟨i, t₁, ht₁, rfl⟩, hb_not_mem⟩
  exact ⟨u, b, hb_mem, hub, hudeg⟩

/-- Single minimal-index border rewrite step: `t = u + b` is replaced by `t' = u + r` where
`b ∈ O.border`, `r ∈ O`, and `u.degree + 1 = O.borderIndex t`. -/
def BorderRewriteStep {σ : Type*} (O : LowerSet (σ →₀ ℕ)) (t t' : σ →₀ ℕ) : Prop :=
  ∃ (u b r : σ →₀ ℕ), b ∈ O.border ∧ r ∈ O ∧
    t = u + b ∧ t' = u + r ∧ u.degree + 1 = O.borderIndex t

/-- Definitional expansion of `BorderRewriteStep`. -/
theorem BorderRewriteStep_def {σ : Type*} (O : LowerSet (σ →₀ ℕ)) :
    BorderRewriteStep O = fun t t' ↦
      ∃ (u b r : σ →₀ ℕ), b ∈ O.border ∧ r ∈ O ∧
        t = u + b ∧ t' = u + r ∧ u.degree + 1 = O.borderIndex t := (rfl)

/-- Pointwise characterization of `BorderRewriteStep`. -/
theorem borderRewriteStep_iff {σ : Type*} {O : LowerSet (σ →₀ ℕ)} {t t' : σ →₀ ℕ} :
    BorderRewriteStep O t t' ↔
      ∃ (u b r : σ →₀ ℕ), b ∈ O.border ∧ r ∈ O ∧
        t = u + b ∧ t' = u + r ∧ u.degree + 1 = O.borderIndex t := Iff.rfl

/-- Every minimal-index border rewrite step strictly decreases `O.borderIndex`. -/
theorem borderIndex_lt_of_borderRewriteStep {σ : Type*} {O : LowerSet (σ →₀ ℕ)} {t t' : σ →₀ ℕ}
    (h : BorderRewriteStep O t t') : O.borderIndex t' < O.borderIndex t := by
  obtain ⟨u, b, r, _, hr, _, rfl, hudeg⟩ := h
  have hO : (O : Set (σ →₀ ℕ)).Nonempty := ⟨r, hr⟩
  have hle := O.borderIndex_add_le hO u r
  rw [O.borderIndex_of_mem hr, add_zero] at hle
  omega

/-- Every minimal-index border rewrite step strictly decreases in `borderDegRevLexLt O`. -/
theorem borderDegRevLexLt_of_borderRewriteStep {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {O : LowerSet (σ →₀ ℕ)} {t t' : σ →₀ ℕ} (h : BorderRewriteStep O t t') :
    borderDegRevLexLt O t' t :=
  borderDegRevLexLt_of_borderIndex_lt (borderIndex_lt_of_borderRewriteStep h)

/-- Minimal-index border rewriting is terminating (the reverse relation is well-founded). -/
theorem wellFounded_borderRewriteStep_rev {σ : Type*} (O : LowerSet (σ →₀ ℕ)) :
    WellFounded (fun t' t ↦ BorderRewriteStep O t t') := by
  refine Subrelation.wf (r := InvImage (· < ·) O.borderIndex) ?_
    (InvImage.wf O.borderIndex wellFounded_lt)
  intro t' t h
  exact borderIndex_lt_of_borderRewriteStep h

/-- Normal forms of `BorderRewriteStep O` for a nonempty order ideal `O` are precisely the
elements of `O`. -/
theorem mem_iff_not_exists_borderRewriteStep {σ : Type*} {O : LowerSet (σ →₀ ℕ)}
    (hO : (O : Set (σ →₀ ℕ)).Nonempty) {t : σ →₀ ℕ} :
    t ∈ O ↔ ¬ ∃ t', BorderRewriteStep O t t' := by
  constructor
  · intro ht ⟨t', hstep⟩
    have hlt := borderIndex_lt_of_borderRewriteStep hstep
    rw [O.borderIndex_of_mem ht] at hlt
    exact Nat.not_lt_zero _ hlt
  · intro hno
    by_contra ht
    obtain ⟨u, b, hb, hub, hudeg⟩ := exists_minimal_border_decomp hO ht
    have h0 : (0 : σ →₀ ℕ) ∈ O := O.zero_mem_iff_nonempty.mpr hO
    exact hno ⟨u + 0, u, b, 0, hb, h0, hub, rfl, hudeg⟩

/-- Any `k`-step `BorderRewriteStep` chain decreases `O.borderIndex` by at least `k`. -/
theorem borderRewrite_chain_length_le_borderIndex {σ : Type*} {O : LowerSet (σ →₀ ℕ)} :
    ∀ (k : ℕ) (seq : Fin (k + 1) → σ →₀ ℕ),
      (∀ j : Fin k, BorderRewriteStep O (seq j.castSucc) (seq j.succ)) →
      k + O.borderIndex (seq (Fin.last k)) ≤ O.borderIndex (seq 0)
  | 0, seq, _ => by simp
  | k + 1, seq, hseq => by
      have hfirst : O.borderIndex (seq (0 : Fin (k + 1)).succ) < O.borderIndex (seq 0) := by
        simpa using borderIndex_lt_of_borderRewriteStep (hseq 0)
      have htail := borderRewrite_chain_length_le_borderIndex k (fun i ↦ seq i.succ) (fun j ↦ by
        simpa using hseq j.succ)
      have hlast : seq (Fin.last k).succ = seq (Fin.last (k + 1)) := by
        rw [Fin.succ_last]
      rw [hlast] at htail
      omega

/-- Every exponent `t` admits a finite `BorderRewriteStep` chain into a nonempty order ideal `O`
of length at most `O.borderIndex t`. -/
theorem exists_borderRewrite_chain_le_borderIndex {σ : Type*} {O : LowerSet (σ →₀ ℕ)}
    (hO : (O : Set (σ →₀ ℕ)).Nonempty) (t : σ →₀ ℕ) :
    ∃ (k : ℕ) (seq : Fin (k + 1) → σ →₀ ℕ),
      k ≤ O.borderIndex t ∧ seq 0 = t ∧ seq (Fin.last k) ∈ O ∧
        ∀ j : Fin k, BorderRewriteStep O (seq j.castSucc) (seq j.succ) := by
  have haux : ∀ n : ℕ, ∀ t : σ →₀ ℕ, O.borderIndex t ≤ n →
      ∃ (k : ℕ) (seq : Fin (k + 1) → σ →₀ ℕ),
        k ≤ O.borderIndex t ∧ seq 0 = t ∧ seq (Fin.last k) ∈ O ∧
          ∀ j : Fin k, BorderRewriteStep O (seq j.castSucc) (seq j.succ) := by
    intro n
    induction n with
    | zero =>
        intro t ht
        have h0 : O.borderIndex t = 0 := Nat.eq_zero_of_le_zero ht
        refine ⟨0, fun _ ↦ t, by omega, rfl, (O.borderIndex_eq_zero_iff hO).mp h0, ?_⟩
        intro j
        exact Fin.elim0 j
    | succ n ih =>
        intro t ht
        by_cases htO : t ∈ O
        · refine ⟨0, fun _ ↦ t, by omega, rfl, htO, fun j ↦ Fin.elim0 j⟩
        · obtain ⟨u, b, hb, hub, hudeg⟩ := exists_minimal_border_decomp hO htO
          have h0 : (0 : σ →₀ ℕ) ∈ O := O.zero_mem_iff_nonempty.mpr hO
          have hstep : BorderRewriteStep O t (u + 0) := ⟨u, b, 0, hb, h0, hub, rfl, hudeg⟩
          have hlt : O.borderIndex (u + 0) < O.borderIndex t :=
            borderIndex_lt_of_borderRewriteStep hstep
          obtain ⟨k, seq, hk, hseq0, hseqLast, hsteps⟩ := ih (u + 0) (by omega)
          let seq' : Fin (k + 2) → σ →₀ ℕ := Fin.cons t seq
          refine ⟨k + 1, seq', by omega, by simp [seq'], ?_, ?_⟩
          · have hlast : seq' (Fin.last (k + 1)) = seq (Fin.last k) := by
              dsimp only [seq']
              rw [← Fin.succ_last, Fin.cons_succ]
            rw [hlast]
            exact hseqLast
          · intro j
            refine Fin.cases ?_ ?_ j
            · simpa [seq', hseq0] using hstep
            · intro j'
              simpa [seq'] using hsteps j'
  exact haux (O.borderIndex t) t le_rfl

/-- Every exponent `t` rewrites in finitely many `BorderRewriteStep` steps
(`Relation.ReflTransGen`) to an element of any nonempty order ideal `O`. -/
theorem exists_reflTransGen_borderRewriteStep_mem {σ : Type*} {O : LowerSet (σ →₀ ℕ)}
    (hO : (O : Set (σ →₀ ℕ)).Nonempty) (t : σ →₀ ℕ) :
    ∃ r ∈ O, Relation.ReflTransGen (BorderRewriteStep O) t r := by
  obtain ⟨k, seq, _, h0, hlast, hsteps⟩ := exists_borderRewrite_chain_le_borderIndex hO t
  refine ⟨seq (Fin.last k), hlast, ?_⟩
  rw [← h0]
  have hchain : ∀ m : ℕ, ∀ (s : Fin (m + 1) → σ →₀ ℕ),
      (∀ j : Fin m, BorderRewriteStep O (s j.castSucc) (s j.succ)) →
      Relation.ReflTransGen (BorderRewriteStep O) (s 0) (s (Fin.last m)) := by
    intro m
    induction m with
    | zero =>
        intro s _
        exact Relation.ReflTransGen.refl
    | succ m ih =>
        intro s hs
        have hhead : BorderRewriteStep O (s 0) (s (0 : Fin (m + 1)).succ) := by
          simpa using hs 0
        have htail := ih (fun i ↦ s i.succ) (fun j ↦ by simpa using hs j.succ)
        have hlastEq : s (Fin.last m).succ = s (Fin.last (m + 1)) := by
          rw [Fin.succ_last]
        rw [hlastEq] at htail
        exact Relation.ReflTransGen.head hhead htail
  exact hchain k seq hsteps

/-- Single `degRevLex`-decreasing border rewrite step relative to an order ideal `O`:
`t = u + b` is replaced by `t' = u + r` where `b ∈ O.border`, `r ∈ O`, and
`r ≺[degRevLex] b`. -/
def DegRevLexBorderStep {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    (O : LowerSet (σ →₀ ℕ)) (t t' : σ →₀ ℕ) : Prop :=
  ∃ (u b r : σ →₀ ℕ), b ∈ O.border ∧ r ∈ O ∧
    r ≺[TauCeti.MonomialOrder.degRevLex] b ∧ t = u + b ∧ t' = u + r

/-- Definitional expansion of `DegRevLexBorderStep`. -/
theorem DegRevLexBorderStep_def {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    (O : LowerSet (σ →₀ ℕ)) :
    DegRevLexBorderStep O = fun t t' ↦
      ∃ (u b r : σ →₀ ℕ), b ∈ O.border ∧ r ∈ O ∧
        r ≺[TauCeti.MonomialOrder.degRevLex] b ∧ t = u + b ∧ t' = u + r := (rfl)

/-- Pointwise characterization of `DegRevLexBorderStep`. -/
theorem degRevLexBorderStep_iff {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {O : LowerSet (σ →₀ ℕ)} {t t' : σ →₀ ℕ} :
    DegRevLexBorderStep O t t' ↔
      ∃ (u b r : σ →₀ ℕ), b ∈ O.border ∧ r ∈ O ∧
        r ≺[TauCeti.MonomialOrder.degRevLex] b ∧ t = u + b ∧ t' = u + r := Iff.rfl

/-- Every `DegRevLexBorderStep` strictly decreases in `TauCeti.MonomialOrder.degRevLex`. -/
theorem degRevLex_lt_of_degRevLexBorderStep {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {O : LowerSet (σ →₀ ℕ)} {t t' : σ →₀ ℕ} (h : DegRevLexBorderStep O t t') :
    t' ≺[TauCeti.MonomialOrder.degRevLex] t := by
  obtain ⟨u, b, r, _, _, hlt, rfl, rfl⟩ := h
  rw [TauCeti.MonomialOrder.degRevLex_lt_iff] at hlt ⊢
  rw [TauCeti.toDegRevLex_add, TauCeti.toDegRevLex_add]
  exact add_lt_add_right hlt (TauCeti.toDegRevLex u)

/-- `DegRevLexBorderStep` is terminating: its reverse relation is well-founded via
`TauCeti.DegRevLex.wellFoundedLT`. -/
theorem wellFounded_degRevLexBorderStep_rev {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    (O : LowerSet (σ →₀ ℕ)) :
    WellFounded (fun t' t ↦ DegRevLexBorderStep O t t') := by
  refine Subrelation.wf (r := InvImage (· < ·) TauCeti.toDegRevLex) ?_
    (InvImage.wf TauCeti.toDegRevLex
      (wellFounded_lt : WellFounded (· < · : TauCeti.DegRevLex (σ →₀ ℕ) → _ → Prop)))
  intro t' t h
  exact (TauCeti.MonomialOrder.degRevLex_lt_iff).mp (degRevLex_lt_of_degRevLexBorderStep h)

/-- Normal forms of `DegRevLexBorderStep O` for a nonempty order ideal `O` are precisely the
elements of `O`. -/
theorem mem_iff_not_exists_degRevLexBorderStep {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {O : LowerSet (σ →₀ ℕ)} (hO : (O : Set (σ →₀ ℕ)).Nonempty) {t : σ →₀ ℕ} :
    t ∈ O ↔ ¬ ∃ t', DegRevLexBorderStep O t t' := by
  constructor
  · intro ht ⟨t', u, b, _, hb, _, _, hub, _⟩
    have hle : b ≤ t := by
      rw [hub]
      exact le_add_of_nonneg_left bot_le
    have hbO : b ∈ O := O.lower hle ht
    exact (LowerSet.mem_border_iff.mp hb).2 hbO
  · intro hno
    by_contra ht
    obtain ⟨b, hb, hbt⟩ := (O.notMem_iff_exists_border_le hO).mp ht
    have h0 : (0 : σ →₀ ℕ) ∈ O := O.zero_mem_iff_nonempty.mpr hO
    have hb_ne : b ≠ 0 := by
      intro hb0
      exact (LowerSet.mem_border_iff.mp hb).2 (hb0 ▸ h0)
    have hb_deg : (0 : σ →₀ ℕ).degree < b.degree := by
      rw [map_zero]
      obtain ⟨i, hi⟩ : ∃ i : σ, 0 < b i := by
        by_contra hnone
        push Not at hnone
        apply hb_ne
        ext j
        exact Nat.eq_zero_of_le_zero (hnone j)
      have hi_mem : i ∈ b.support := Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hi)
      have hle : b i ≤ b.degree := by
        rw [Finsupp.degree_apply]
        exact Finset.single_le_sum (f := fun j ↦ b j) (fun _ _ ↦ Nat.zero_le _) hi_mem
      exact lt_of_lt_of_le hi hle
    have hlt : (0 : σ →₀ ℕ) ≺[TauCeti.MonomialOrder.degRevLex] b :=
      degRevLex_lt_of_degree_lt hb_deg
    have hdecomp : t = (t - b) + b := by
      rw [add_comm, add_tsub_cancel_of_le hbt]
    exact hno ⟨(t - b) + 0, t - b, b, 0, hb, h0, hlt, hdecomp, rfl⟩

/-- Every exponent `t` admits a finite `Relation.ReflTransGen (DegRevLexBorderStep O)` reduction
into any nonempty order ideal `O`. -/
theorem exists_reflTransGen_degRevLexBorderStep_mem {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {O : LowerSet (σ →₀ ℕ)} (hO : (O : Set (σ →₀ ℕ)).Nonempty) (t : σ →₀ ℕ) :
    ∃ r ∈ O, Relation.ReflTransGen (DegRevLexBorderStep O) t r := by
  refine WellFounded.induction
    (C := fun x ↦ ∃ r ∈ O, Relation.ReflTransGen (DegRevLexBorderStep O) x r)
    (wellFounded_degRevLexBorderStep_rev O) t ?_
  intro x ih
  by_cases hx : x ∈ O
  · exact ⟨x, hx, Relation.ReflTransGen.refl⟩
  · have hex : ∃ y, DegRevLexBorderStep O x y := by
      by_contra hno
      exact hx ((mem_iff_not_exists_degRevLexBorderStep hO).mpr hno)
    obtain ⟨y, hxy⟩ := hex
    obtain ⟨r, hr, hyr⟩ := ih y hxy
    exact ⟨r, hr, Relation.ReflTransGen.head hxy hyr⟩

/-- The first border `O.border` of a finite monomial order ideal over a finite variable set is
finite. -/
theorem finite_border {σ : Type*} [Finite σ] {O : LowerSet (σ →₀ ℕ)}
    (hO : (O : Set (σ →₀ ℕ)).Finite) : O.border.Finite := by
  rw [LowerSet.border_def]
  have h1 : (Finsupp.degreeSlice (Set.univ : Set σ) 1).Finite :=
    finite_degreeSlice Set.finite_univ 1
  have hadd : (Finsupp.degreeSlice (Set.univ : Set σ) 1 + (O : Set (σ →₀ ℕ))).Finite :=
    h1.image2 (· + ·) hO
  exact hadd.sdiff

/-- The closed border `O.closedBorder` of a finite monomial order ideal over a finite variable set
is finite. -/
theorem finite_closedBorder {σ : Type*} [Finite σ] {O : LowerSet (σ →₀ ℕ)}
    (hO : (O : Set (σ →₀ ℕ)).Finite) : (O.closedBorder : Set (σ →₀ ℕ)).Finite := by
  rw [LowerSet.coe_closedBorder]
  exact (finite_border hO).union hO

/-- Every iterated closed border `O.iteratedClosedBorder k` of a finite monomial order ideal over a
finite variable set is finite. -/
theorem finite_iteratedClosedBorder {σ : Type*} [Finite σ] {O : LowerSet (σ →₀ ℕ)}
    (hO : (O : Set (σ →₀ ℕ)).Finite) (k : ℕ) :
    (O.iteratedClosedBorder k : Set (σ →₀ ℕ)).Finite := by
  induction k with
  | zero =>
      simpa [LowerSet.iteratedClosedBorder_zero] using hO
  | succ k ih =>
      rw [LowerSet.iteratedClosedBorder_succ]
      exact finite_closedBorder ih

/-- Every iterated border `O.iteratedBorder k` of a finite monomial order ideal over a finite
variable set is finite. -/
theorem finite_iteratedBorder {σ : Type*} [Finite σ] {O : LowerSet (σ →₀ ℕ)}
    (hO : (O : Set (σ →₀ ℕ)).Finite) (k : ℕ) : (O.iteratedBorder k).Finite := by
  cases k with
  | zero =>
      simpa [LowerSet.iteratedBorder_zero] using hO
  | succ k =>
      rw [LowerSet.iteratedBorder_succ]
      exact finite_border (finite_iteratedClosedBorder hO k)

/-! ### Section 6: Concrete non-vacuity and sharpness witnesses on `Fin 2` and `Fin 3` -/

/-- Concrete `Fin 3` degree-2 witness separating `degRevLex` from `colex`:
`X 0 * X 2 ≺[degRevLex] X 1 ^ 2`, whereas `X 1 ^ 2 ≺[colex] X 0 * X 2`. -/
private theorem degRevLex_vs_colex_fin3_witness :
    let a : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
    let b : Fin 3 →₀ ℕ := Finsupp.single 1 2
    a ∈ Finsupp.degreeSlice Set.univ 2 ∧
      b ∈ Finsupp.degreeSlice Set.univ 2 ∧
      a ≺[TauCeti.MonomialOrder.degRevLex] b ∧
      b ≺[PaperLib.MonomialOrder.colex] a := by
  intro a b
  have ha : a ∈ Finsupp.degreeSlice Set.univ 2 := by
    rw [Finsupp.mem_degreeSlice_iff]
    refine ⟨by simp [Finsupp.supportedOn_univ], ?_⟩
    simp [a, map_add]
  have hb : b ∈ Finsupp.degreeSlice Set.univ 2 := by
    rw [Finsupp.mem_degreeSlice_iff]
    refine ⟨by simp [Finsupp.supportedOn_univ], ?_⟩
    simp [b]
  have hcolex : b ≺[PaperLib.MonomialOrder.colex] a := by
    rw [PaperLib.MonomialOrder.colex_lt_iff]
    refine ⟨2, ?_, ?_⟩
    · intro y hy
      omega
    · simp [a, b]
  refine ⟨ha, hb, (degRevLex_colex_degreeSlice_compare ha hb).mpr hcolex, hcolex⟩

/-- Concrete Bayer–Stillman witness on `MvPolynomial (Fin 2) ℚ` showing both positive and negative
divisibility outcomes on homogeneous polynomials of degree `2`. -/
private theorem bayerStillman_homogeneous_witness :
    let f : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2
    let g : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1
    f.IsHomogeneous 2 ∧
      (MvPolynomial.X (Fin.last 1) : MvPolynomial (Fin 2) ℚ) ∣ f ∧
      (MvPolynomial.X (Fin.last 1) : MvPolynomial (Fin 2) ℚ) ∣
        TauCeti.MonomialOrder.degRevLex.leadingTerm f ∧
      g.IsHomogeneous 2 ∧
      ¬ ((MvPolynomial.X (Fin.last 1) : MvPolynomial (Fin 2) ℚ) ∣ g) ∧
      ¬ ((MvPolynomial.X (Fin.last 1) : MvPolynomial (Fin 2) ℚ) ∣
        TauCeti.MonomialOrder.degRevLex.leadingTerm g) := by
  intro f g
  have hf_hom : f.IsHomogeneous 2 := by
    have h1 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).IsHomogeneous
        (1 + 1) :=
      (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).mul (MvPolynomial.isHomogeneous_X ℚ 1)
    have h2 : (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ).IsHomogeneous (1 * 2) :=
      (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow 2
    exact h1.add h2
  have hf_dvd : (MvPolynomial.X (Fin.last 1) : MvPolynomial (Fin 2) ℚ) ∣ f := by
    refine ⟨MvPolynomial.X 0 + MvPolynomial.X 1, ?_⟩
    change MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2 =
      MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1)
    ring
  have hg_hom : g.IsHomogeneous 2 := by
    have h1 : (MvPolynomial.X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ).IsHomogeneous (1 * 2) :=
      (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow 2
    have h2 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).IsHomogeneous
        (1 + 1) :=
      (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).mul (MvPolynomial.isHomogeneous_X ℚ 1)
    exact h1.add h2
  have hg_ndvd : ¬ ((MvPolynomial.X (Fin.last 1) : MvPolynomial (Fin 2) ℚ) ∣ g) := by
    rintro ⟨q, hq⟩
    have hev := congrArg (MvPolynomial.eval ![1, 0]) hq
    simp [g, Fin.last] at hev
  refine ⟨hf_hom, hf_dvd, (degRevLex_lastVar_dvd_iff_dvd_leadingTerm hf_hom).mp hf_dvd,
    hg_hom, hg_ndvd, fun h ↦ hg_ndvd ((degRevLex_lastVar_dvd_iff_dvd_leadingTerm hg_hom).mpr h)⟩

/-- Sharpness counterexample showing homogeneity is essential in
`degRevLex_lastVar_divisibility_char`: for the non-homogeneous polynomial
`f = X 0 + X 1 ^ 2` in `MvPolynomial (Fin 2) ℚ`, `X 1` divides `degRevLex.leadingTerm f`
(namely `X 1 ^ 2`) but does not divide `f`. -/
theorem bayerStillman_nonhomogeneous_counterexample :
    let f : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2
    (∀ d : ℕ, ¬ f.IsHomogeneous d) ∧
      ¬ ((MvPolynomial.X (Fin.last 1) : MvPolynomial (Fin 2) ℚ) ∣ f) ∧
      (MvPolynomial.X (Fin.last 1) : MvPolynomial (Fin 2) ℚ) ∣
        TauCeti.MonomialOrder.degRevLex.leadingTerm f := by
  intro f
  have hlt : TauCeti.MonomialOrder.degRevLex.degree (MvPolynomial.X (0 : Fin 2) :
      MvPolynomial (Fin 2) ℚ) ≺[TauCeti.MonomialOrder.degRevLex]
      TauCeti.MonomialOrder.degRevLex.degree (MvPolynomial.X (1 : Fin 2) ^ 2 :
        MvPolynomial (Fin 2) ℚ) := by
    have hd0 : TauCeti.MonomialOrder.degRevLex.degree
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) = Finsupp.single 0 1 := by
      simp [MonomialOrder.degree_X]
    have hd1 : TauCeti.MonomialOrder.degRevLex.degree
        (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ) = Finsupp.single 1 2 := by
      rw [MonomialOrder.degree_pow, MonomialOrder.degree_X]
      ext i
      simp [Finsupp.single_apply]
    rw [hd0, hd1]
    exact degRevLex_lt_of_degree_lt (by simp)
  have hlt_eq : TauCeti.MonomialOrder.degRevLex.leadingTerm f = MvPolynomial.X 1 ^ 2 := by
    have hcomm : f = MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 := add_comm _ _
    rw [hcomm, MonomialOrder.leadingTerm_add_of_lt hlt, MonomialOrder.leadingTerm_pow,
      MonomialOrder.leadingTerm_X]
  have hndvd : ¬ ((MvPolynomial.X (Fin.last 1) : MvPolynomial (Fin 2) ℚ) ∣ f) := by
    rintro ⟨q, hq⟩
    have hev := congrArg (MvPolynomial.eval ![1, 0]) hq
    simp [f, Fin.last] at hev
  have hlt_dvd : (MvPolynomial.X (Fin.last 1) : MvPolynomial (Fin 2) ℚ) ∣
      TauCeti.MonomialOrder.degRevLex.leadingTerm f := by
    rw [hlt_eq]
    refine ⟨MvPolynomial.X 1, ?_⟩
    change MvPolynomial.X 1 ^ 2 = MvPolynomial.X 1 * MvPolynomial.X 1
    ring
  have hnhom : ∀ d : ℕ, ¬ f.IsHomogeneous d := by
    intro d hd
    have h1 : (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow]
      congr 1
      ext i
      simp
    have hne01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 2 := by
      intro h
      have h0 := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 0) h
      simp at h0
    have hc0 : f.coeff (Finsupp.single 0 1) = 1 := by
      change (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) ^ 2 :
        MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 1) = 1
      rw [h1, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X,
        MvPolynomial.coeff_monomial]
      simp [hne01.symm]
    have hc1 : f.coeff (Finsupp.single 1 2) = 1 := by
      change (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) ^ 2 :
        MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 1 2) = 1
      rw [h1, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X,
        MvPolynomial.coeff_monomial]
      simp [hne01]
    have hd1 : d = 1 := by
      by_contra hne
      have h0 := hd.coeff_eq_zero (d := Finsupp.single 0 1) (by simpa using Ne.symm hne)
      rw [hc0] at h0
      exact one_ne_zero h0
    have hd2 : d = 2 := by
      by_contra hne
      have h0 := hd.coeff_eq_zero (d := Finsupp.single 1 2) (by simpa using Ne.symm hne)
      rw [hc1] at h0
      exact one_ne_zero h0
    omega
  exact ⟨hnhom, hndvd, hlt_dvd⟩

/-- Concrete stars-and-bars cardinality witnesses on `Fin 2` and `Fin 3`. -/
private theorem degreeSlice_starsBars_witness :
    Nat.card ↥(Finsupp.degreeSlice (Set.univ : Set (Fin 3)) 2) = 6 ∧
      Nat.card ↥(Finsupp.degreeSlice (Set.univ : Set (Fin 2)) 3) = 4 ∧
      Nat.card ↥(Finsupp.degreeSublevel (Set.univ : Set (Fin 3)) 3) = 10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [natCard_degreeSlice_fin 2 2]
    decide
  · rw [natCard_degreeSlice_fin 1 3]
    decide
  · rw [natCard_degreeSublevel_fin 2 3]
    decide

/-- Concrete two-step border-rewrite witness onto `O = LowerSet.Iic (Finsupp.single (0 : Fin 2) 1)`:
`X 0 ^ 3` rewrites via `X 0 ^ 2` into `X 0 ∈ O` under both `BorderRewriteStep O` and
`DegRevLexBorderStep O`, strictly descending in `borderDegRevLexLt O`. -/
private theorem borderRewrite_fin2_witness :
    let O : LowerSet (Fin 2 →₀ ℕ) := LowerSet.Iic (Finsupp.single (0 : Fin 2) 1)
    let t₀ : Fin 2 →₀ ℕ := Finsupp.single 0 3
    let t₁ : Fin 2 →₀ ℕ := Finsupp.single 0 2
    let r : Fin 2 →₀ ℕ := Finsupp.single 0 1
    r ∈ O ∧
      t₁ ∈ O.border ∧
      BorderRewriteStep O t₀ t₁ ∧
      BorderRewriteStep O t₁ r ∧
      borderDegRevLexLt O t₁ t₀ ∧
      borderDegRevLexLt O r t₁ ∧
      Relation.ReflTransGen (BorderRewriteStep O) t₀ r ∧
      DegRevLexBorderStep O t₀ t₁ ∧
      DegRevLexBorderStep O t₁ r ∧
      Relation.ReflTransGen (DegRevLexBorderStep O) t₀ r := by
  intro O t₀ t₁ r
  have hr : r ∈ O := by
    change r ≤ r
    exact le_rfl
  have ht₁_not : t₁ ∉ O := by
    intro hle
    have h0 := hle 0
    simp [t₁] at h0
  have ht₁_add : Finsupp.single (0 : Fin 2) 1 + r = t₁ := by
    ext i
    by_cases hi : i = 0 <;> simp [r, t₁, hi]
  have ht₁_border : t₁ ∈ O.border := by
    rw [LowerSet.mem_border_iff]
    exact ⟨⟨0, r, hr, ht₁_add⟩, ht₁_not⟩
  have hind_t₀ : O.borderIndex t₀ = 2 := LowerSet.iteratedBorder_two_witness.2
  have hind_t₁ : O.borderIndex t₁ = 1 := LowerSet.borderIndex_eq_one_iff.mpr ht₁_border
  have ht₀_eq : t₀ = r + t₁ := by
    ext i
    by_cases hi : i = 0 <;> simp [t₀, r, t₁, hi]
  have ht₁_eq : t₁ = r + r := by
    ext i
    by_cases hi : i = 0 <;> simp [r, t₁, hi]
  have hstep1 : BorderRewriteStep O t₀ t₁ := by
    refine ⟨r, t₁, r, ht₁_border, hr, ht₀_eq, ht₁_eq, ?_⟩
    simp [r, hind_t₀]
  have hstep2 : BorderRewriteStep O t₁ r := by
    refine ⟨0, t₁, r, ht₁_border, hr, by simp, by simp, ?_⟩
    simp [hind_t₁]
  have hr_lt_t₁ : r ≺[TauCeti.MonomialOrder.degRevLex] t₁ :=
    degRevLex_lt_of_degree_lt (by simp [r, t₁])
  have hdstep1 : DegRevLexBorderStep O t₀ t₁ :=
    ⟨r, t₁, r, ht₁_border, hr, hr_lt_t₁, ht₀_eq, ht₁_eq⟩
  have hdstep2 : DegRevLexBorderStep O t₁ r :=
    ⟨0, t₁, r, ht₁_border, hr, hr_lt_t₁, by simp, by simp⟩
  refine ⟨hr, ht₁_border, hstep1, hstep2,
    borderDegRevLexLt_of_borderRewriteStep hstep1,
    borderDegRevLexLt_of_borderRewriteStep hstep2,
    Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.single hstep2),
    hdstep1, hdstep2,
    Relation.ReflTransGen.head hdstep1 (Relation.ReflTransGen.single hdstep2)⟩

end PaperLib.RingTheory.Groebner
