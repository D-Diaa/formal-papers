module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Data.Finset.NatAntidiagonal
public import PaperLib.Algebra.OreExtension.Basic
public import PaperLib.Algebra.OreExtension.SigmaDerivation
public import TauCeti.Algebra.OreExtension.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs

/-!
# Ore Formal Power Series Rings with Locally Nilpotent Skew Derivations

Given a commutative semiring `k`, a `k`-algebra semiring (or ring) `R`, a `k`-algebra endomorphism
`σ : R →ₐ[k] R`, and a `σ`-derivation `D : TauCeti.SigmaDerivation σ`, this module develops the
general Ore Leibniz calculus and constructs the Ore formal power series semiring and ring
`R⟦X; σ, D⟧` whenever `D` is locally nilpotent:

1. **General `(σ, D)`-word sums and Ore Leibniz formula**: `PowerSeries.OrePowerSeries.evalWord`,
   `PowerSeries.OrePowerSeries.wordSum`, `PowerSeries.OrePowerSeries.wordSum_eq_sum_evalWord`,
   `PowerSeries.OrePowerSeries.X_pow_mul_C_eq_sum_wordSum`,
   `PowerSeries.OrePowerSeries.coeff_mul_oreExtension`, and
   `PowerSeries.OrePowerSeries.coeff_mul_oreExtension_finsum`.
2. **Eventual vanishing under local nilpotency**:
   `PowerSeries.OrePowerSeries.wordSum_succ_left_eq_sum` and
   `PowerSeries.OrePowerSeries.exists_wordSum_eq_zero_of_isLocallyNilpotent`.
3. **Ore formal power series semiring, ring, and embedding**: `PowerSeries.OrePowerSeries`,
   `PowerSeries.OrePowerSeries.trunc`, `PowerSeries.OrePowerSeries.instSemiring`,
   `PowerSeries.OrePowerSeries.instRing`, `PowerSeries.OrePowerSeries.ofOreExtension`,
   `PowerSeries.OrePowerSeries.C`, `PowerSeries.OrePowerSeries.X`,
   `PowerSeries.OrePowerSeries.X_mul_C`, and `PowerSeries.OrePowerSeries.X_pow_mul_C`.
4. **Concrete witness**: `PowerSeries.OrePowerSeries.isLocallyNilpotent_polynomial_derivative` and
   `PowerSeries.OrePowerSeries.ratPolynomial_witness` over `ℚ[X]`.
-/

public section

noncomputable section

namespace PowerSeries

/-- The Ore formal power series semiring (and ring, when `R` is a ring) `R⟦X; σ, D⟧`
associated to an algebra endomorphism `σ : R →ₐ[k] R` and a locally nilpotent `σ`-derivation
`D : TauCeti.SigmaDerivation σ`, represented by sequences of left coefficients `∑ n ≥ 0, aₙ Xⁿ`
subject to `X * C a = C (σ a) * X + C (D a)`. -/
structure OrePowerSeries {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    (σ : R →ₐ[k] R) (D : TauCeti.SigmaDerivation σ)
    (hD : ∀ a : R, ∃ m : ℕ, 0 < m ∧ (D : R → R)^[m] a = 0) where
  /-- Construct an Ore formal power series from its left-coefficient sequence `ℕ → R`. -/
  mk ::
  /-- The sequence of left coefficients `n ↦ aₙ` of an Ore formal power series. -/
  coeff : ℕ → R

namespace OrePowerSeries

open TauCeti (OreExtension SigmaDerivation)

/-! ### 1. `(σ, D)`-Word Evaluation, Word Sums, and General Ore Leibniz Formula -/

section WordSum

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  (σ : R →ₐ[k] R) (D : SigmaDerivation σ)

/-- Evaluate a word `w : List Bool` as a composite additive endomorphism of `R`, interpreting
`true` as `σ` and `false` as `D`. -/
def evalWord : List Bool → (R →+ R)
  | [] => AddMonoidHom.id R
  | true :: w => σ.toLinearMap.toAddMonoidHom.comp (evalWord w)
  | false :: w => D.toLinearMap.toAddMonoidHom.comp (evalWord w)

/-- Evaluating the empty word returns the identity map. -/
@[simp, grind =]
theorem evalWord_nil (a : R) : evalWord σ D [] a = a := by rfl

/-- Prepending `true` applies `σ` to the result of evaluating the tail word. -/
@[simp, grind =]
theorem evalWord_cons_true (w : List Bool) (a : R) :
    evalWord σ D (true :: w) a = σ (evalWord σ D w a) := by simp [evalWord]

/-- Prepending `false` applies `D` to the result of evaluating the tail word. -/
@[simp, grind =]
theorem evalWord_cons_false (w : List Bool) (a : R) :
    evalWord σ D (false :: w) a = D (evalWord σ D w a) := by simp [evalWord]

/-- The sum `wordSum σ D m j : R →+ R` of all compositions of `m` copies of `σ` and `j` copies
of `D`, defined via the Pascal recurrence. -/
def wordSum : ℕ → ℕ → (R →+ R)
  | 0, 0 => AddMonoidHom.id R
  | m + 1, 0 => σ.toLinearMap.toAddMonoidHom.comp (wordSum m 0)
  | 0, j + 1 => D.toLinearMap.toAddMonoidHom.comp (wordSum 0 j)
  | m + 1, j + 1 =>
      σ.toLinearMap.toAddMonoidHom.comp (wordSum m (j + 1)) +
        D.toLinearMap.toAddMonoidHom.comp (wordSum (m + 1) j)

/-- Base case `wordSum σ D 0 0 a = a`. -/
@[simp, grind =]
theorem wordSum_zero_zero (a : R) : wordSum σ D 0 0 a = a := by simp [wordSum]

/-- Boundary recurrence `wordSum σ D (m + 1) 0 a = σ (wordSum σ D m 0 a)`. -/
@[simp, grind =]
theorem wordSum_succ_zero (m : ℕ) (a : R) :
    wordSum σ D (m + 1) 0 a = σ (wordSum σ D m 0 a) := by simp [wordSum]

/-- Boundary recurrence `wordSum σ D 0 (j + 1) a = D (wordSum σ D 0 j a)`. -/
@[simp, grind =]
theorem wordSum_zero_succ (j : ℕ) (a : R) :
    wordSum σ D 0 (j + 1) a = D (wordSum σ D 0 j a) := by simp [wordSum]

/-- Pascal recurrence for `wordSum`. -/
@[simp, grind =]
theorem wordSum_succ_succ (m j : ℕ) (a : R) :
    wordSum σ D (m + 1) (j + 1) a =
      σ (wordSum σ D m (j + 1) a) + D (wordSum σ D (m + 1) j a) := by simp [wordSum]

/-- With zero `D`-letters, `wordSum σ D m 0` is the `m`-th iterate of `σ`. -/
theorem wordSum_zero_right (m : ℕ) (a : R) : wordSum σ D m 0 a = (σ : R → R)^[m] a := by
  induction m with
  | zero => simp
  | succ m ih => rw [wordSum_succ_zero, ih, Function.iterate_succ_apply']

/-- With zero `σ`-letters, `wordSum σ D 0 j` is the `j`-th iterate of `D`. -/
theorem wordSum_zero_left (j : ℕ) (a : R) : wordSum σ D 0 j a = (D : R → R)^[j] a := by
  induction j with
  | zero => simp
  | succ j ih => rw [wordSum_zero_succ, ih, Function.iterate_succ_apply']

private def wordFinset (n m : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun w ↦ (Finset.univ.filter fun i ↦ w i = true).card = m

private theorem card_filter_cons (n : ℕ) (b : Bool) (w : Fin n → Bool) :
    (Finset.univ.filter fun i : Fin (n + 1) ↦
        Fin.cons (α := fun _ ↦ Bool) b w i = true).card =
      (if b = true then 1 else 0) +
        (Finset.univ.filter fun i : Fin n ↦ w i = true).card := by
  cases b <;>
    simp [Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert, Finset.filter_map,
      Fin.cons_succ, add_comm]

private theorem sum_wordFinset_eq_wordSum (n : ℕ) :
    ∀ m j : ℕ, m + j = n → ∀ a : R,
      wordSum σ D m j a = ∑ w ∈ wordFinset n m, evalWord σ D (List.ofFn w) a := by
  induction n with
  | zero =>
    intro m j hmj a
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ j = 0 := ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (Fin.elim0 (α := Bool))]
    · simp [List.ofFn_zero]
    · intro w _ hw; exact False.elim (hw (Subsingleton.elim _ _))
    · intro hmem
      refine False.elim (hmem ?_)
      simp only [wordFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      simp
  | succ n ih =>
    intro m j hmj a
    have hsplit : wordFinset (n + 1) m =
        (wordFinset (n + 1) m).filter (fun w ↦ w 0 = true) ∪
          (wordFinset (n + 1) m).filter (fun w ↦ w 0 = false) := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter]; cases w 0 <;> simp
    have hdisj : Disjoint ((wordFinset (n + 1) m).filter fun w ↦ w 0 = true)
        ((wordFinset (n + 1) m).filter fun w ↦ w 0 = false) := by
      rw [Finset.disjoint_filter]; intro w _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
    have hcons_inj : ∀ b : Bool, Function.Injective (Fin.cons (n := n) (α := fun _ ↦ Bool) b) :=
      fun _ _ _ huv ↦ funext fun i ↦ by simpa using congrFun huv i.succ
    have himg : ∀ (b : Bool) (m' : ℕ), m = (if b = true then 1 else 0) + m' →
        (wordFinset (n + 1) m).filter (fun w ↦ w 0 = b) =
          (wordFinset n m').image (Fin.cons (α := fun _ ↦ Bool) b) := by
      intro b m' hm'; ext w
      simp only [Finset.mem_filter, wordFinset, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hcard, h0⟩
        refine ⟨Fin.tail w, ?_, by rw [← h0, Fin.cons_self_tail]⟩
        have hcons : Fin.cons (α := fun _ ↦ Bool) b (Fin.tail w) = w := by
          rw [← h0, Fin.cons_self_tail]
        rw [← hcons, card_filter_cons] at hcard; omega
      · rintro ⟨u, hu, rfl⟩
        exact ⟨by rw [card_filter_cons, hu, hm'], by simp⟩
    have hsum_true : ∀ m',
        ∑ w ∈ (wordFinset n m').image (Fin.cons (α := fun _ ↦ Bool) true),
            evalWord σ D (List.ofFn w) a =
          σ (∑ u ∈ wordFinset n m', evalWord σ D (List.ofFn u) a) := fun m' ↦ by
      rw [Finset.sum_image (fun _ _ _ _ huv ↦ hcons_inj true huv), map_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [List.ofFn_succ, Fin.cons_zero]; simp
    have hsum_false :
        ∑ w ∈ (wordFinset n m).image (Fin.cons (α := fun _ ↦ Bool) false),
            evalWord σ D (List.ofFn w) a =
          D (∑ u ∈ wordFinset n m, evalWord σ D (List.ofFn u) a) := by
      rw [Finset.sum_image (fun _ _ _ _ huv ↦ hcons_inj false huv), map_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [List.ofFn_succ, Fin.cons_zero]; simp
    rw [hsplit, Finset.sum_union hdisj]
    cases m with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        have hempty : (wordFinset (n + 1) 0).filter (fun w ↦ w 0 = true) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro w hw h0
          rw [wordFinset, Finset.mem_filter] at hw
          have hpos : 0 < (Finset.univ.filter fun i ↦ w i = true).card :=
            Finset.card_pos.mpr ⟨0, by simp [h0]⟩
          omega
        rw [hempty, Finset.sum_empty, zero_add, himg false 0 rfl, hsum_false,
          ← ih 0 j (by omega) a, wordSum_zero_succ]
    | succ m =>
      cases j with
      | zero =>
        have hempty : (wordFinset (n + 1) (m + 1)).filter (fun w ↦ w 0 = false) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro w hw h0
          rw [wordFinset, Finset.mem_filter] at hw
          have hsub : (Finset.univ.filter fun i ↦ w i = true) ⊆
              Finset.univ.erase (0 : Fin (n + 1)) := fun i hi ↦
            Finset.mem_erase.mpr ⟨fun hi0 ↦ by
              subst hi0; rw [Finset.mem_filter] at hi; rw [h0] at hi; exact Bool.noConfusion hi.2,
              Finset.mem_univ i⟩
          have hle := Finset.card_le_card hsub
          simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin] at hle
          omega
        rw [hempty, Finset.sum_empty, add_zero, himg true m (by simp; omega), hsum_true,
          ← ih m 0 (by omega) a, wordSum_succ_zero]
      | succ j =>
        rw [himg true m (by simp; omega), himg false (m + 1) (by simp), hsum_true, hsum_false,
          ← ih m (j + 1) (by omega) a, ← ih (m + 1) j (by omega) a, wordSum_succ_succ]

/-- **Combinatorial word-sum identity**: `wordSum σ D m j a` equals the sum of `evalWord σ D w a`
over all words `w : Fin (m + j) → Bool` containing exactly `m` occurrences of `true` (`σ`) and
`j` occurrences of `false` (`D`). -/
theorem wordSum_eq_sum_evalWord (m j : ℕ) (a : R) :
    wordSum σ D m j a =
      ∑ w ∈ Finset.univ.filter (fun w : Fin (m + j) → Bool ↦
        (Finset.univ.filter (fun i ↦ w i = true)).card = m),
        evalWord σ D (List.ofFn w) a :=
  sum_wordFinset_eq_wordSum σ D (m + j) m j rfl a

/-- **General Ore Leibniz formula**: in `TauCeti.OreExtension σ D`,
`X ^ n * C a = ∑ m ∈ Finset.range (n + 1), C (wordSum σ D m (n - m) a) * X ^ m`. -/
theorem X_pow_mul_C_eq_sum_wordSum (n : ℕ) (a : R) :
    (OreExtension.X : OreExtension σ D) ^ n * OreExtension.C a =
      ∑ m ∈ Finset.range (n + 1),
        OreExtension.C (wordSum σ D m (n - m) a) * OreExtension.X ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    let T : ℕ → ℕ → OreExtension σ D := fun d m ↦
      OreExtension.C (wordSum σ D m (d - m) a) * OreExtension.X ^ m
    have hmul : (OreExtension.X : OreExtension σ D) ^ (n + 1) * OreExtension.C a =
        (∑ m ∈ Finset.range (n + 1),
            OreExtension.C (σ (wordSum σ D m (n - m) a)) * OreExtension.X ^ (m + 1)) +
          ∑ m ∈ Finset.range (n + 1),
            OreExtension.C (D (wordSum σ D m (n - m) a)) * OreExtension.X ^ m := by
      rw [pow_succ', mul_assoc, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← mul_assoc, OreExtension.X_mul_C, add_mul, mul_assoc, ← pow_succ']
    have h1 : ∑ m ∈ Finset.range (n + 1),
          OreExtension.C (σ (wordSum σ D m (n - m) a)) * OreExtension.X ^ (m + 1) =
        (∑ m ∈ Finset.range n,
            OreExtension.C (σ (wordSum σ D m (n - m) a)) * OreExtension.X ^ (m + 1)) +
          T (n + 1) (n + 1) := by rw [Finset.sum_range_succ]; simp [T]
    have h2 : ∑ m ∈ Finset.range (n + 1),
          OreExtension.C (D (wordSum σ D m (n - m) a)) * OreExtension.X ^ m =
        (∑ m ∈ Finset.range n,
            OreExtension.C (D (wordSum σ D (m + 1) (n - (m + 1)) a)) *
              OreExtension.X ^ (m + 1)) + T (n + 1) 0 := by rw [Finset.sum_range_succ']; simp [T]
    have hmid :
        (∑ m ∈ Finset.range n,
            OreExtension.C (σ (wordSum σ D m (n - m) a)) * OreExtension.X ^ (m + 1)) +
          ∑ m ∈ Finset.range n,
            OreExtension.C (D (wordSum σ D (m + 1) (n - (m + 1)) a)) *
              OreExtension.X ^ (m + 1) = ∑ m ∈ Finset.range n, T (n + 1) (m + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m < n := Finset.mem_range.mp hm
      have hsub1 : n - m = (n - (m + 1)) + 1 := by omega
      have hsub2 : n + 1 - (m + 1) = (n - (m + 1)) + 1 := by omega
      dsimp only [T]
      rw [← add_mul, ← map_add, hsub1, hsub2, wordSum_succ_succ]
    calc
      (OreExtension.X : OreExtension σ D) ^ (n + 1) * OreExtension.C a
        = ((∑ m ∈ Finset.range n, T (n + 1) (m + 1)) + T (n + 1) (n + 1)) + T (n + 1) 0 := by
          rw [hmul, h1, h2, ← hmid]; abel
      _ = ∑ m ∈ Finset.range (n + 2), T (n + 1) m := by
          rw [← Finset.sum_range_succ, ← Finset.sum_range_succ']

/-- The `m`-th coefficient of `X ^ i * C a` in `TauCeti.OreExtension σ D`. -/
theorem coeff_X_pow_mul_C (i : ℕ) (a : R) (m : ℕ) :
    OreExtension.coeff ((OreExtension.X : OreExtension σ D) ^ i * OreExtension.C a) m =
      if m ≤ i then wordSum σ D m (i - m) a else 0 := by
  rw [X_pow_mul_C_eq_sum_wordSum, OreExtension.finsetSum_coeff]
  have hterm : ∀ r : ℕ,
      OreExtension.coeff
        ((OreExtension.C (σ := σ) (δ := D) (wordSum σ D r (i - r) a)) *
          OreExtension.X ^ r) m = if r = m then wordSum σ D r (i - r) a else 0 := fun r ↦ by
    rw [OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial]
  simp_rw [hterm]
  by_cases hmi : m ≤ i
  · simp only [hmi, ↓reduceIte]
    rw [Finset.sum_eq_single m]
    · simp
    · intro r _ hrm; simp [hrm]
    · intro hm; exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hmi)))
  · simp only [hmi, ↓reduceIte]
    exact Finset.sum_eq_zero fun r hr ↦ by
      have hrm : r ≠ m := by have := Finset.mem_range.mp hr; omega
      simp [hrm]

/-- Product of two left monomials in `TauCeti.OreExtension σ D`. -/
theorem monomial_mul_monomial_oreExtension (i j : ℕ) (a b : R) :
    OreExtension.monomial (σ := σ) (δ := D) i a * OreExtension.monomial j b =
      ∑ m ∈ Finset.range (i + 1),
        OreExtension.monomial (m + j) (a * wordSum σ D m (i - m) b) := by
  rw [← OreExtension.C_mul_X_pow_eq_monomial, ← OreExtension.C_mul_X_pow_eq_monomial,
    mul_assoc, ← mul_assoc (OreExtension.X ^ i), X_pow_mul_C_eq_sum_wordSum,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_assoc (OreExtension.C _), ← pow_add, ← mul_assoc (OreExtension.C a),
    ← OreExtension.C_mul, OreExtension.C_mul_X_pow_eq_monomial]

private theorem coeff_monomial_mul_monomial_ore (i j : ℕ) (a b : R) (n : ℕ) :
    OreExtension.coeff
        (OreExtension.monomial (σ := σ) (δ := D) i a * OreExtension.monomial j b) n =
      if j ≤ n ∧ n - j ≤ i then a * wordSum σ D (n - j) (i - (n - j)) b else 0 := by
  rw [monomial_mul_monomial_oreExtension, OreExtension.finsetSum_coeff]
  simp_rw [OreExtension.coeff_monomial]
  by_cases h : j ≤ n ∧ n - j ≤ i
  · simp only [h.1, h.2, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single (n - j)]
    · simp [Nat.sub_add_cancel h.1]
    · intro m _ hm
      have hne : m + j ≠ n := by omega
      simp [hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le h.2)))
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmi := Finset.mem_range.mp hm
    have hne : m + j ≠ n := by omega
    simp [hne]

private theorem coeff_monomial_mul_ore (i : ℕ) (a : R) (q : OreExtension σ D) (n : ℕ) :
    OreExtension.coeff (OreExtension.monomial (σ := σ) (δ := D) i a * q) n =
      ∑ mj ∈ Finset.antidiagonal n,
        if mj.1 ≤ i then a * wordSum σ D mj.1 (i - mj.1) (OreExtension.coeff q mj.2) else 0 := by
  induction q using OreExtension.induction_on with
  | zero => simp
  | add j b q _ _ ih =>
    rw [mul_add, OreExtension.coeff_add, coeff_monomial_mul_monomial_ore, ih]
    simp_rw [OreExtension.coeff_add, map_add, mul_add]
    have hsplit : ∀ mj : ℕ × ℕ,
        (if mj.1 ≤ i then
            a * wordSum σ D mj.1 (i - mj.1)
                (OreExtension.coeff (OreExtension.monomial (σ := σ) (δ := D) j b) mj.2) +
              a * wordSum σ D mj.1 (i - mj.1) (OreExtension.coeff q mj.2)
          else 0) =
        (if mj.1 ≤ i then
            a * wordSum σ D mj.1 (i - mj.1)
              (OreExtension.coeff (OreExtension.monomial (σ := σ) (δ := D) j b) mj.2)
          else 0) +
        (if mj.1 ≤ i then a * wordSum σ D mj.1 (i - mj.1) (OreExtension.coeff q mj.2) else 0) :=
      fun mj ↦ by split_ifs <;> simp
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    by_cases h : j ≤ n ∧ n - j ≤ i
    · simp only [h.1, h.2, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (n - j, j)]
      · simp [h.2]
      · rintro ⟨m, l⟩ hml hne
        rw [Finset.mem_antidiagonal] at hml
        have hlj : j ≠ l := fun heq ↦ hne (Prod.ext (by omega) heq.symm)
        simp [hlj]
      · intro hmem
        exact False.elim (hmem (Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel h.1)))
    · simp only [h, ↓reduceIte]
      refine (Finset.sum_eq_zero fun mj hmj ↦ ?_).symm
      rw [Finset.mem_antidiagonal] at hmj
      by_cases hlj : j = mj.2
      · have hnot : ¬ mj.1 ≤ i := by omega
        simp [hnot]
      · simp [hlj]

/-- `finsum` version of the general Ore polynomial multiplication formula, matching the
coefficient multiplication rule in `OrePowerSeries`. -/
theorem coeff_mul_oreExtension_finsum (p q : OreExtension σ D) (n : ℕ) :
    OreExtension.coeff (p * q) n =
      ∑ mj ∈ Finset.antidiagonal n, ∑ᶠ t : ℕ,
        OreExtension.coeff p (mj.1 + t) * wordSum σ D mj.1 t (OreExtension.coeff q mj.2) := by
  induction p using OreExtension.induction_on with
  | zero => simp
  | add i a p _ _ ih =>
    rw [add_mul, OreExtension.coeff_add, coeff_monomial_mul_ore, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun mj _ ↦ ?_
    simp_rw [OreExtension.coeff_add, add_mul]
    have hsupp1 : (Function.support fun t : ℕ ↦
        OreExtension.coeff (OreExtension.monomial (σ := σ) (δ := D) i a) (mj.1 + t) *
          wordSum σ D mj.1 t (OreExtension.coeff q mj.2)).Finite :=
      (Finset.range (i + 1)).finite_toSet.subset fun t ht ↦ by
        rw [Function.mem_support, OreExtension.coeff_monomial] at ht
        rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
        have hne : i ≠ mj.1 + t := by omega
        simp [hne] at ht
    have hsupp2 : (Function.support fun t : ℕ ↦
        OreExtension.coeff p (mj.1 + t) *
          wordSum σ D mj.1 t (OreExtension.coeff q mj.2)).Finite :=
      (Finset.range (p.natDegree + 1)).finite_toSet.subset fun t ht ↦ by
        rw [Function.mem_support] at ht; rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
        have h0 : OreExtension.coeff p (mj.1 + t) = 0 :=
          OreExtension.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h0] at ht
    rw [finsum_add_distrib hsupp1 hsupp2]
    congr 1; symm
    by_cases hle : mj.1 ≤ i
    · simp only [hle, ↓reduceIte]
      rw [finsum_eq_single _ (i - mj.1)]
      · simp [Nat.add_sub_of_le hle]
      · intro t ht
        have hne : i ≠ mj.1 + t := by omega
        simp [OreExtension.coeff_monomial, hne]
    · simp only [hle, ↓reduceIte]
      refine finsum_eq_zero_of_forall_eq_zero fun t ↦ ?_
      have hne : i ≠ mj.1 + t := by omega
      simp [OreExtension.coeff_monomial, hne]

/-- **General Ore polynomial multiplication formula**: for any `p, q : TauCeti.OreExtension σ D`,
the `n`-th left coefficient of `p * q` is obtained by summing `p_{m + t} * wordSum σ D m t q_j`
over `m + j = n` and `t ≤ p.natDegree`. -/
theorem coeff_mul_oreExtension (p q : OreExtension σ D) (n : ℕ) :
    OreExtension.coeff (p * q) n =
      ∑ mj ∈ Finset.antidiagonal n, ∑ t ∈ Finset.range (p.natDegree + 1),
        OreExtension.coeff p (mj.1 + t) * wordSum σ D mj.1 t (OreExtension.coeff q mj.2) := by
  rw [coeff_mul_oreExtension_finsum]
  refine Finset.sum_congr rfl fun mj _ ↦
    finsum_eq_sum_of_support_subset _ (s := Finset.range (p.natDegree + 1)) fun t ht ↦ ?_
  rw [Function.mem_support] at ht; rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
  have h0 : OreExtension.coeff p (mj.1 + t) = 0 :=
    OreExtension.coeff_eq_zero_of_natDegree_lt (by omega)
  exact ht (by rw [h0, zero_mul])

/-! ### 2. Eventual Vanishing under Local Nilpotency -/

/-- Expansion of `wordSum σ D (m + 1) t a` by peeling off the leading `D`-iterates before the
first `σ`. -/
theorem wordSum_succ_left_eq_sum (m t : ℕ) (a : R) :
    wordSum σ D (m + 1) t a =
      ∑ r ∈ Finset.range (t + 1), (D : R → R)^[r] (σ (wordSum σ D m (t - r) a)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [wordSum_succ_succ, ih, map_sum D]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Function.iterate_zero_apply]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, ← Function.iterate_succ_apply' (D : R → R)]

private theorem iterate_D_zero (n : ℕ) : (D : R → R)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private theorem iterate_D_eq_zero_of_le (a : R) {m t : ℕ}
    (hm : (D : R → R)^[m] a = 0) (ht : m ≤ t) : (D : R → R)^[t] a = 0 := by
  have hadd : (t - m) + m = t := Nat.sub_add_cancel ht
  rw [← hadd, Function.iterate_add_apply, hm, iterate_D_zero]

/-- **Eventual vanishing of word sums**: if `D` is locally nilpotent on `R`, then for every
`m : ℕ` and every `a : R`, `wordSum σ D m t a = 0` for all sufficiently large `t : ℕ`. -/
theorem exists_wordSum_eq_zero_of_isLocallyNilpotent
    (hD : ∀ a : R, ∃ m : ℕ, 0 < m ∧ (D : R → R)^[m] a = 0)
    (m : ℕ) (a : R) :
    ∃ N : ℕ, ∀ t ≥ N, wordSum σ D m t a = 0 := by
  induction m generalizing a with
  | zero =>
    obtain ⟨N, _, hN⟩ := hD a
    exact ⟨N, fun t ht ↦ by rw [wordSum_zero_left]; exact iterate_D_eq_zero_of_le σ D a hN ht⟩
  | succ m ih =>
    obtain ⟨N, hN⟩ := ih a
    let M : ℕ → ℕ := fun s ↦ Classical.choose (hD (σ (wordSum σ D m s a)))
    have hM : ∀ s : ℕ, (D : R → R)^[M s] (σ (wordSum σ D m s a)) = 0 :=
      fun s ↦ (Classical.choose_spec (hD (σ (wordSum σ D m s a)))).2
    let K : ℕ := (Finset.range N).sup M
    refine ⟨N + K, fun t ht ↦ ?_⟩
    rw [wordSum_succ_left_eq_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases htr : N ≤ t - r
    · rw [hN (t - r) htr, map_zero, iterate_D_zero]
    · have hmem : t - r ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge htr)
      have hleK : M (t - r) ≤ K := Finset.le_sup (f := M) hmem
      exact iterate_D_eq_zero_of_le σ D _ (hM (t - r)) (by omega)

end WordSum

/-! ### 3. Carrier, Semiring / Ring Structure, and Finite Truncation -/

section Semiring

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {D : SigmaDerivation σ}
  {hD : ∀ a : R, ∃ m : ℕ, 0 < m ∧ (D : R → R)^[m] a = 0}

/-- Two Ore formal power series are equal if all of their left coefficients agree. -/
@[ext]
theorem ext {f g : OrePowerSeries σ D hD} (h : ∀ n : ℕ, f.coeff n = g.coeff n) : f = g := by
  cases f; cases g; simpa [mk.injEq] using funext h

/-- The coefficient map `OrePowerSeries.coeff` is injective. -/
theorem coeff_injective : Function.Injective (coeff (σ := σ) (D := D) (hD := hD)) :=
  fun _ _ h ↦ ext (congrFun h)

/-- Two Ore formal power series have the same coefficient function iff they are equal. -/
@[simp, grind =]
theorem coeff_inj {f g : OrePowerSeries σ D hD} : f.coeff = g.coeff ↔ f = g :=
  coeff_injective.eq_iff

/-- Extracting the `n`-th coefficient of `OrePowerSeries.mk f`. -/
@[simp]
theorem coeff_mk (f : ℕ → R) (n : ℕ) : (mk (σ := σ) (D := D) (hD := hD) f).coeff n = f n := by rfl

/-- Over a subsingleton semiring, `OrePowerSeries σ D hD` is a subsingleton. -/
instance instSubsingleton [Subsingleton R] : Subsingleton (OrePowerSeries σ D hD) :=
  coeff_injective.subsingleton

/-- Zero Ore formal power series. -/
instance instZero : Zero (OrePowerSeries σ D hD) := ⟨mk fun _ ↦ 0⟩

/-- Multiplicative identity `1` of `OrePowerSeries σ D hD`. -/
instance instOne : One (OrePowerSeries σ D hD) := ⟨mk fun n ↦ if n = 0 then 1 else 0⟩

/-- Pointwise addition of Ore formal power series. -/
instance instAdd : Add (OrePowerSeries σ D hD) := ⟨fun f g ↦ mk fun n ↦ f.coeff n + g.coeff n⟩

/-- Pointwise `ℕ`-scalar multiplication on Ore formal power series. -/
instance instSMulNat : SMul ℕ (OrePowerSeries σ D hD) := ⟨fun m f ↦ mk fun n ↦ m • f.coeff n⟩

/-- Canonical `ℕ`-cast into `OrePowerSeries σ D hD` concentrated in degree `0`. -/
instance instNatCast : NatCast (OrePowerSeries σ D hD) :=
  ⟨fun m ↦ mk fun n ↦ if n = 0 then (m : R) else 0⟩

/-- Ore multiplication on `OrePowerSeries σ D hD`. -/
instance instMul : Mul (OrePowerSeries σ D hD) :=
  ⟨fun f g ↦ mk fun n ↦
    ∑ mj ∈ Finset.antidiagonal n,
      ∑ᶠ t : ℕ, f.coeff (mj.1 + t) * wordSum σ D mj.1 t (g.coeff mj.2)⟩

/-- Coefficients of `0` vanish identically. -/
@[simp, grind =]
theorem coeff_zero (n : ℕ) : (0 : OrePowerSeries σ D hD).coeff n = 0 := by rfl

/-- Coefficients of `1` are `1` in degree `0` and `0` in positive degrees. -/
@[simp, grind =]
theorem coeff_one (n : ℕ) : (1 : OrePowerSeries σ D hD).coeff n = if n = 0 then 1 else 0 := by rfl

/-- Coefficients of a sum are added pointwise. -/
@[simp, grind =]
theorem coeff_add (f g : OrePowerSeries σ D hD) (n : ℕ) :
    (f + g).coeff n = f.coeff n + g.coeff n := by rfl

/-- Coefficients of an `ℕ`-cast. -/
@[simp, grind =]
theorem coeff_natCast (m n : ℕ) :
    ((m : OrePowerSeries σ D hD)).coeff n = if n = 0 then (m : R) else 0 := by rfl

/-- Explicit `finsum` formula for the `n`-th coefficient of a product in `OrePowerSeries σ D hD`. -/
theorem coeff_mul (f g : OrePowerSeries σ D hD) (n : ℕ) :
    (f * g).coeff n =
      ∑ mj ∈ Finset.antidiagonal n,
        ∑ᶠ t : ℕ, f.coeff (mj.1 + t) * wordSum σ D mj.1 t (g.coeff mj.2) := by rfl

/-- Finite-sum formula for `(f * g).coeff n` once `N` exceeds the vanishing threshold of
`wordSum σ D m t (g.coeff j)` for all `m, j ≤ n`. -/
theorem coeff_mul_eq_sum_range (f g : OrePowerSeries σ D hD) (n N : ℕ)
    (hN : ∀ m ≤ n, ∀ j ≤ n, ∀ t ≥ N, wordSum σ D m t (g.coeff j) = 0) :
    (f * g).coeff n =
      ∑ mj ∈ Finset.antidiagonal n,
        ∑ t ∈ Finset.range N, f.coeff (mj.1 + t) * wordSum σ D mj.1 t (g.coeff mj.2) := by
  rw [coeff_mul]
  refine Finset.sum_congr rfl fun mj hmj ↦ ?_
  rw [Finset.mem_antidiagonal] at hmj
  refine finsum_eq_sum_of_support_subset _ (s := Finset.range N) fun t ht ↦ ?_
  rw [Function.mem_support] at ht; rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
  have h0 : wordSum σ D mj.1 t (g.coeff mj.2) = 0 :=
    hN mj.1 (by omega) mj.2 (by omega) t (Nat.le_of_not_lt hge)
  exact ht (by rw [h0, mul_zero])

/-- Truncate an Ore formal power series `f` below degree `M` to an Ore polynomial in
`TauCeti.OreExtension σ D`. -/
def trunc (M : ℕ) (f : OrePowerSeries σ D hD) : OreExtension σ D :=
  ∑ i ∈ Finset.range M, OreExtension.monomial i (f.coeff i)

/-- Definitional formula for `OrePowerSeries.trunc`. -/
theorem trunc_def (M : ℕ) (f : OrePowerSeries σ D hD) :
    trunc M f = ∑ i ∈ Finset.range M, OreExtension.monomial i (f.coeff i) := by rfl

/-- Coefficients of `trunc M f` match `f` below `M` and vanish at or above `M`. -/
@[simp, grind =]
theorem coeff_trunc (M : ℕ) (f : OrePowerSeries σ D hD) (n : ℕ) :
    OreExtension.coeff (trunc M f) n = if n < M then f.coeff n else 0 := by
  rw [trunc_def, OreExtension.finsetSum_coeff]
  simp_rw [OreExtension.coeff_monomial]
  by_cases hn : n < M
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hin; simp [hin]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hn))
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiM := Finset.mem_range.mp hi
    have hne : i ≠ n := by omega
    simp [hne]

private theorem trunc_add (M : ℕ) (f g : OrePowerSeries σ D hD) :
    trunc M (f + g) = trunc M f + trunc M g := by
  ext n; by_cases hn : n < M <;> simp [hn]

private theorem trunc_one (M : ℕ) (hM : 0 < M) : trunc M (1 : OrePowerSeries σ D hD) = 1 := by
  ext n; rw [coeff_trunc, ← OreExtension.C_one, OreExtension.coeff_C, coeff_one]
  by_cases hn0 : n = 0
  · subst hn0; simp [hM]
  · simp [hn0]

private theorem exists_wordSum_coeff_eq_zero (g : OrePowerSeries σ D hD) (B : ℕ) :
    ∃ N : ℕ, ∀ m ≤ B, ∀ j ≤ B, ∀ t ≥ N, wordSum σ D m t (g.coeff j) = 0 := by
  let bound : ℕ × ℕ → ℕ := fun mj ↦
    Classical.choose (exists_wordSum_eq_zero_of_isLocallyNilpotent σ D hD mj.1 (g.coeff mj.2))
  have hbound : ∀ m j t, bound (m, j) ≤ t → wordSum σ D m t (g.coeff j) = 0 := fun m j t ht ↦
    Classical.choose_spec
      (exists_wordSum_eq_zero_of_isLocallyNilpotent σ D hD m (g.coeff j)) t ht
  let S : Finset (ℕ × ℕ) := Finset.range (B + 1) ×ˢ Finset.range (B + 1)
  refine ⟨S.sup bound, fun m hm j hj t ht ↦ ?_⟩
  have hmem : (m, j) ∈ S := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm), Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩
  exact hbound m j t ((Finset.le_sup (f := bound) hmem).trans ht)

private theorem coeff_mul_eq_coeff_oreExtension_mul
    {f g : OrePowerSeries σ D hD} {p q : OreExtension σ D} {n N : ℕ}
    (hN : ∀ m ≤ n, ∀ j ≤ n, ∀ t ≥ N, wordSum σ D m t (g.coeff j) = 0)
    (hp : ∀ i < n + N, OreExtension.coeff p i = f.coeff i)
    (hq : ∀ j ≤ n, OreExtension.coeff q j = g.coeff j) :
    (f * g).coeff n = OreExtension.coeff (p * q) n := by
  rw [coeff_mul_eq_sum_range f g n N hN, coeff_mul_oreExtension_finsum]
  refine Finset.sum_congr rfl fun mj hmj ↦ ?_
  rw [Finset.mem_antidiagonal] at hmj; symm
  rw [hq mj.2 (by omega), finsum_eq_sum_of_support_subset _ (s := Finset.range N)]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htN : t < N := Finset.mem_range.mp ht
    rw [hp (mj.1 + t) (by omega)]
  · intro t ht
    rw [Function.mem_support] at ht; rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
    have h0 : wordSum σ D mj.1 t (g.coeff mj.2) = 0 :=
      hN mj.1 (by omega) mj.2 (by omega) t (Nat.le_of_not_lt hge)
    exact ht (by rw [h0, mul_zero])

/-- Additive commutative monoid structure on `OrePowerSeries σ D hD`. -/
instance instAddCommMonoid : AddCommMonoid (OrePowerSeries σ D hD) where
  add_assoc f g h := ext fun n ↦ add_assoc (f.coeff n) (g.coeff n) (h.coeff n)
  zero_add f := ext fun n ↦ zero_add (f.coeff n)
  add_zero f := ext fun n ↦ add_zero (f.coeff n)
  nsmul := (· • ·)
  nsmul_zero f := ext fun n ↦ zero_nsmul (f.coeff n)
  nsmul_succ m f := ext fun n ↦ succ_nsmul (f.coeff n) m
  add_comm f g := ext fun n ↦ add_comm (f.coeff n) (g.coeff n)

private theorem mul_assoc_aux (f g h : OrePowerSeries σ D hD) : f * g * h = f * (g * h) := by
  ext n
  obtain ⟨N₁, hN₁⟩ := exists_wordSum_coeff_eq_zero h n
  obtain ⟨N₂, hN₂⟩ := exists_wordSum_coeff_eq_zero g (n + N₁)
  obtain ⟨N₃, hN₃⟩ := exists_wordSum_coeff_eq_zero (g * h) n
  let M : ℕ := max (n + N₁ + N₂) (n + N₃) + 1
  let p := trunc M f; let q := trunc M g; let r := trunc M h
  have hL : ((f * g) * h).coeff n = OreExtension.coeff ((p * q) * r) n :=
    coeff_mul_eq_coeff_oreExtension_mul hN₁
      (fun i hi ↦ (coeff_mul_eq_coeff_oreExtension_mul
        (fun m hm j hj t ht ↦ hN₂ m (by omega) j (by omega) t ht)
        (fun l hl ↦ by simp [p, show l < M by omega])
        (fun j hj ↦ by simp [q, show j < M by omega])).symm)
      (fun j hj ↦ by simp [r, show j < M by omega])
  have hR : (f * (g * h)).coeff n = OreExtension.coeff (p * (q * r)) n :=
    coeff_mul_eq_coeff_oreExtension_mul hN₃
      (fun i hi ↦ by simp [p, show i < M by omega])
      (fun j hj ↦ (coeff_mul_eq_coeff_oreExtension_mul
        (fun m hm l hl t ht ↦ hN₁ m (by omega) l (by omega) t ht)
        (fun i hi ↦ by simp [q, show i < M by omega])
        (fun l hl ↦ by simp [r, show l < M by omega])).symm)
  rw [hL, hR, mul_assoc]

private theorem left_distrib_aux (f g h : OrePowerSeries σ D hD) :
    f * (g + h) = f * g + f * h := by
  ext n
  obtain ⟨N₁, hN₁⟩ := exists_wordSum_coeff_eq_zero g n
  obtain ⟨N₂, hN₂⟩ := exists_wordSum_coeff_eq_zero h n
  obtain ⟨N₃, hN₃⟩ := exists_wordSum_coeff_eq_zero (g + h) n
  let M : ℕ := max (max (n + N₁) (n + N₂)) (n + N₃) + 1
  rw [coeff_add,
    coeff_mul_eq_coeff_oreExtension_mul (p := trunc M f) (q := trunc M (g + h)) hN₃
      (fun i hi ↦ by simp [show i < M by omega]) (fun j hj ↦ by simp [show j < M by omega]),
    coeff_mul_eq_coeff_oreExtension_mul (p := trunc M f) (q := trunc M g) hN₁
      (fun i hi ↦ by simp [show i < M by omega]) (fun j hj ↦ by simp [show j < M by omega]),
    coeff_mul_eq_coeff_oreExtension_mul (p := trunc M f) (q := trunc M h) hN₂
      (fun i hi ↦ by simp [show i < M by omega]) (fun j hj ↦ by simp [show j < M by omega]),
    trunc_add, mul_add, OreExtension.coeff_add]

private theorem right_distrib_aux (f g h : OrePowerSeries σ D hD) :
    (f + g) * h = f * h + g * h := by
  ext n
  obtain ⟨N, hN⟩ := exists_wordSum_coeff_eq_zero h n
  let M : ℕ := n + N + 1
  rw [coeff_add,
    coeff_mul_eq_coeff_oreExtension_mul (p := trunc M (f + g)) (q := trunc M h) hN
      (fun i hi ↦ by simp [show i < M by omega]) (fun j hj ↦ by simp [show j < M by omega]),
    coeff_mul_eq_coeff_oreExtension_mul (p := trunc M f) (q := trunc M h) hN
      (fun i hi ↦ by simp [show i < M by omega]) (fun j hj ↦ by simp [show j < M by omega]),
    coeff_mul_eq_coeff_oreExtension_mul (p := trunc M g) (q := trunc M h) hN
      (fun i hi ↦ by simp [show i < M by omega]) (fun j hj ↦ by simp [show j < M by omega]),
    trunc_add, add_mul, OreExtension.coeff_add]

private theorem one_mul_aux (f : OrePowerSeries σ D hD) : 1 * f = f := by
  ext n; obtain ⟨N, hN⟩ := exists_wordSum_coeff_eq_zero f n; let M : ℕ := n + N + 1
  rw [coeff_mul_eq_coeff_oreExtension_mul (p := trunc M (1 : OrePowerSeries σ D hD))
      (q := trunc M f) hN
      (fun i hi ↦ by simp [show i < M by omega]) (fun j hj ↦ by simp [show j < M by omega]),
    trunc_one M (by omega), one_mul, coeff_trunc]
  simp [show n < M by omega]

private theorem mul_one_aux (f : OrePowerSeries σ D hD) : f * 1 = f := by
  ext n; obtain ⟨N, hN⟩ := exists_wordSum_coeff_eq_zero (1 : OrePowerSeries σ D hD) n
  let M : ℕ := n + N + 1
  rw [coeff_mul_eq_coeff_oreExtension_mul (p := trunc M f)
      (q := trunc M (1 : OrePowerSeries σ D hD)) hN
      (fun i hi ↦ by simp [show i < M by omega]) (fun j hj ↦ by simp [show j < M by omega]),
    trunc_one M (by omega), mul_one, coeff_trunc]
  simp [show n < M by omega]

/-- Associative unital semiring structure on `OrePowerSeries σ D hD`. -/
instance instSemiring : Semiring (OrePowerSeries σ D hD) where
  __ := instAddCommMonoid
  one := 1
  mul := (· * ·)
  npow := npowRec
  natCast := Nat.cast
  natCast_zero := by ext n; by_cases hn : n = 0 <;> simp [hn]
  natCast_succ m := by ext n; by_cases hn : n = 0 <;> simp [hn]
  zero_mul f := by ext n; simp [coeff_mul]
  mul_zero f := by ext n; simp [coeff_mul]
  left_distrib f g h := by exact left_distrib_aux f g h
  right_distrib f g h := by exact right_distrib_aux f g h
  mul_assoc f g h := by exact mul_assoc_aux f g h
  one_mul f := by exact one_mul_aux f
  mul_one f := by exact mul_one_aux f

/-- Over a nontrivial semiring `R`, `OrePowerSeries σ D hD` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (OrePowerSeries σ D hD) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg (fun f ↦ f.coeff 0) h)⟩⟩

/-- Extracting the `n`-th left coefficient as an additive monoid homomorphism. -/
def coeffAddMonoidHom (n : ℕ) : OrePowerSeries σ D hD →+ R where
  toFun f := f.coeff n
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Applying `coeffAddMonoidHom n` returns `f.coeff n`. -/
@[simp, grind =]
theorem coeffAddMonoidHom_apply (n : ℕ) (f : OrePowerSeries σ D hD) :
    coeffAddMonoidHom n f = f.coeff n := by rfl

/-- Taking the `n`-th coefficient commutes with finite sums. -/
@[simp, grind =]
theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → OrePowerSeries σ D hD) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (coeffAddMonoidHom (σ := σ) (D := D) (hD := hD) n) f s

end Semiring

section Ring

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
  {σ : R →ₐ[k] R} {D : SigmaDerivation σ}
  {hD : ∀ a : R, ∃ m : ℕ, 0 < m ∧ (D : R → R)^[m] a = 0}

/-- Pointwise negation of Ore formal power series. -/
instance instNeg : Neg (OrePowerSeries σ D hD) := ⟨fun f ↦ mk fun n ↦ -f.coeff n⟩

/-- Pointwise subtraction of Ore formal power series. -/
instance instSub : Sub (OrePowerSeries σ D hD) := ⟨fun f g ↦ mk fun n ↦ f.coeff n - g.coeff n⟩

/-- Pointwise `ℤ`-scalar multiplication on Ore formal power series. -/
instance instSMulInt : SMul ℤ (OrePowerSeries σ D hD) := ⟨fun z f ↦ mk fun n ↦ z • f.coeff n⟩

/-- Canonical `ℤ`-cast into `OrePowerSeries σ D hD` concentrated in degree `0`. -/
instance instIntCast : IntCast (OrePowerSeries σ D hD) :=
  ⟨fun z ↦ mk fun n ↦ if n = 0 then (z : R) else 0⟩

/-- Coefficients of `-f` are negated pointwise. -/
@[simp, grind =]
theorem coeff_neg (f : OrePowerSeries σ D hD) (n : ℕ) : (-f).coeff n = -f.coeff n := by rfl

/-- Coefficients of `f - g` are subtracted pointwise. -/
@[simp, grind =]
theorem coeff_sub (f g : OrePowerSeries σ D hD) (n : ℕ) :
    (f - g).coeff n = f.coeff n - g.coeff n := by rfl

/-- Coefficients of a `ℤ`-cast. -/
@[simp, grind =]
theorem coeff_intCast (z : ℤ) (n : ℕ) :
    ((z : OrePowerSeries σ D hD)).coeff n = if n = 0 then (z : R) else 0 := by rfl

/-- Additive commutative group structure on `OrePowerSeries σ D hD` over a ring `R`. -/
instance instAddCommGroup : AddCommGroup (OrePowerSeries σ D hD) where
  __ := instAddCommMonoid
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg f g := ext fun n ↦ sub_eq_add_neg (f.coeff n) (g.coeff n)
  zsmul := (· • ·)
  zsmul_zero' f := ext fun n ↦ zero_zsmul (f.coeff n)
  zsmul_succ' m f := ext fun n ↦ SubNegMonoid.zsmul_succ' m (f.coeff n)
  zsmul_neg' m f := ext fun n ↦ SubNegMonoid.zsmul_neg' m (f.coeff n)
  neg_add_cancel f := ext fun n ↦ neg_add_cancel (f.coeff n)

/-- Associative unital ring structure on `OrePowerSeries σ D hD` over a ring `R`. -/
instance instRing : Ring (OrePowerSeries σ D hD) where
  __ := instSemiring
  __ := instAddCommGroup
  intCast := Int.cast
  intCast_ofNat m := by ext n; by_cases hn : n = 0 <;> simp [hn]
  intCast_negSucc m := by ext n; by_cases hn : n = 0 <;> simp [hn, Int.cast_negSucc]

end Ring

/-! ### 4. Canonical Embedding, Constants, Variable, and Ore Commutation -/

section EmbeddingAndCalculus

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {D : SigmaDerivation σ}
  {hD : ∀ a : R, ∃ m : ℕ, 0 < m ∧ (D : R → R)^[m] a = 0}

/-- Canonical injective semiring (and ring, over a ring) homomorphism embedding the polynomial
Ore extension `TauCeti.OreExtension σ D` into `OrePowerSeries σ D hD`. -/
def ofOreExtension : OreExtension σ D →+* OrePowerSeries σ D hD where
  toFun p := mk fun n ↦ OreExtension.coeff p n
  map_one' := by
    ext n; rw [coeff_mk, ← OreExtension.C_one, OreExtension.coeff_C, coeff_one]
  map_mul' p q := by
    ext n
    obtain ⟨N, hN⟩ := exists_wordSum_coeff_eq_zero
      (mk (σ := σ) (D := D) (hD := hD) fun i ↦ OreExtension.coeff q i) n
    exact (coeff_mul_eq_coeff_oreExtension_mul (p := p) (q := q) hN
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).symm
  map_zero' := by ext n; simp
  map_add' p q := by ext n; simp

/-- Definitional formula for `OrePowerSeries.ofOreExtension`. -/
theorem ofOreExtension_def (p : OreExtension σ D) :
    ofOreExtension (hD := hD) p = mk fun n ↦ OreExtension.coeff p n := by rfl

/-- The `n`-th coefficient of `ofOreExtension p` equals `TauCeti.OreExtension.coeff p n`. -/
@[simp, grind =]
theorem coeff_ofOreExtension (p : OreExtension σ D) (n : ℕ) :
    (ofOreExtension (hD := hD) p).coeff n = OreExtension.coeff p n := by rfl

/-- The canonical embedding `ofOreExtension` is injective. -/
theorem ofOreExtension_injective :
    Function.Injective (ofOreExtension (σ := σ) (D := D) (hD := hD)) := fun _ _ hpq ↦ by
  ext n; simpa only [coeff_ofOreExtension] using congrArg (fun f ↦ f.coeff n) hpq

/-- Constant-series ring homomorphism `C : R →+* OrePowerSeries σ D hD`. -/
def C : R →+* OrePowerSeries σ D hD :=
  (ofOreExtension (hD := hD)).comp OreExtension.CRingHom

/-- Definitional formula for `OrePowerSeries.C`. -/
theorem C_def (a : R) :
    C (σ := σ) (D := D) (hD := hD) a = ofOreExtension (OreExtension.C a) := by
  simp [C, OreExtension.CRingHom_eq_C]

/-- The `n`-th coefficient of `C a` is `a` when `n = 0` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_C (a : R) (n : ℕ) :
    (C (σ := σ) (D := D) (hD := hD) a).coeff n = if n = 0 then a else 0 := by
  rw [C_def, coeff_ofOreExtension, OreExtension.coeff_C]

/-- `OrePowerSeries.C` is injective. -/
theorem C_injective : Function.Injective (C (σ := σ) (D := D) (hD := hD)) :=
  ofOreExtension_injective.comp OreExtension.CRingHom_injective

/-- `ofOreExtension` maps constant Ore polynomials `C a` to `OrePowerSeries.C a`. -/
@[simp, grind =]
theorem ofOreExtension_C (a : R) :
    ofOreExtension (hD := hD) (OreExtension.C a) = C a := (C_def a).symm

/-- The Ore indeterminate `X` in `OrePowerSeries σ D hD`. -/
def X : OrePowerSeries σ D hD := ofOreExtension (hD := hD) OreExtension.X

/-- Definitional formula for `OrePowerSeries.X`. -/
theorem X_def : (X (σ := σ) (D := D) (hD := hD)) = ofOreExtension OreExtension.X := by rfl

/-- The `n`-th coefficient of `X` is `1` when `n = 1` and `0` otherwise. -/
@[simp, grind =]
theorem coeff_X (n : ℕ) :
    (X (σ := σ) (D := D) (hD := hD)).coeff n = if n = 1 then 1 else 0 := by
  rw [X_def, coeff_ofOreExtension, OreExtension.coeff_X]

/-- `ofOreExtension` maps `TauCeti.OreExtension.X` to `OrePowerSeries.X`. -/
@[simp, grind =]
theorem ofOreExtension_X : ofOreExtension (hD := hD) OreExtension.X = X := by rfl

/-- **Ore commutation relation** in `OrePowerSeries σ D hD`:
`X * C a = C (σ a) * X + C (D a)`. -/
theorem X_mul_C (a : R) :
    (X : OrePowerSeries σ D hD) * C a = C (σ a) * X + C (D a) := by
  rw [← ofOreExtension_X, ← ofOreExtension_C, ← map_mul, OreExtension.X_mul_C,
    map_add, map_mul, ofOreExtension_C, ofOreExtension_C, ofOreExtension_X]

/-- **Higher Ore Leibniz formula** in `OrePowerSeries σ D hD`:
`X ^ n * C a = ∑ m ∈ Finset.range (n + 1), C (wordSum σ D m (n - m) a) * X ^ m`. -/
theorem X_pow_mul_C (n : ℕ) (a : R) :
    (X : OrePowerSeries σ D hD) ^ n * C a =
      ∑ m ∈ Finset.range (n + 1), C (wordSum σ D m (n - m) a) * X ^ m := by
  rw [← ofOreExtension_X, ← ofOreExtension_C, ← map_pow, ← map_mul,
    X_pow_mul_C_eq_sum_wordSum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, map_pow, ofOreExtension_C, ofOreExtension_X]

end EmbeddingAndCalculus

/-! ### 5. Concrete Witness on `ℚ[X]` with Formal Differentiation -/

section ConcreteWitness

private theorem iterate_toSigmaDerivation_derivative' {R : Type*} [CommSemiring R]
    (m : ℕ) (p : Polynomial R) :
    ((Derivation.toSigmaDerivation (Polynomial.derivative' (R := R)) :
      Polynomial R → Polynomial R)^[m] p) = Polynomial.derivative^[m] p := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; rfl

/-- Formal polynomial differentiation `Polynomial.derivative'`, viewed as an identity-twist
`σ`-derivation on `Polynomial R`, is locally nilpotent: every polynomial `p` is annihilated by
its `(p.natDegree + 1)`-th iterate. -/
theorem isLocallyNilpotent_polynomial_derivative {R : Type*} [CommSemiring R] :
    ∀ p : Polynomial R, ∃ m : ℕ, 0 < m ∧
      ((Derivation.toSigmaDerivation (Polynomial.derivative' (R := R)) :
        Polynomial R → Polynomial R)^[m] p) = 0 := fun p ↦
  ⟨p.natDegree + 1, Nat.succ_pos _, by
    rw [iterate_toSigmaDerivation_derivative']
    exact Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self p.natDegree)⟩

/-- Concrete non-degenerate witness on `ℚ[X]` with `σ = id` and `D = Polynomial.derivative`:
the embedding `ofOreExtension` into `OrePowerSeries` is injective, the Weyl relation
`X * C t = C t * X + C 1` holds, and `X` does not commute with `C t`. -/
theorem ratPolynomial_witness :
    Function.Injective
      (ofOreExtension (σ := AlgHom.id ℚ (Polynomial ℚ))
        (D := Derivation.toSigmaDerivation (Polynomial.derivative' (R := ℚ)))
        (hD := isLocallyNilpotent_polynomial_derivative (R := ℚ))) ∧
    (X (σ := AlgHom.id ℚ (Polynomial ℚ))
        (D := Derivation.toSigmaDerivation (Polynomial.derivative' (R := ℚ)))
        (hD := isLocallyNilpotent_polynomial_derivative (R := ℚ)) *
      C Polynomial.X =
      C Polynomial.X * X + C 1) ∧
    (X (σ := AlgHom.id ℚ (Polynomial ℚ))
        (D := Derivation.toSigmaDerivation (Polynomial.derivative' (R := ℚ)))
        (hD := isLocallyNilpotent_polynomial_derivative (R := ℚ)) *
      C Polynomial.X ≠
      C Polynomial.X * X) := by
  let σ : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ := AlgHom.id ℚ (Polynomial ℚ)
  let D : SigmaDerivation σ := Derivation.toSigmaDerivation (Polynomial.derivative' (R := ℚ))
  let hD := isLocallyNilpotent_polynomial_derivative (R := ℚ)
  have hrel : (X (σ := σ) (D := D) (hD := hD)) * C Polynomial.X = C Polynomial.X * X + C 1 := by
    simpa [σ, D, Derivation.toSigmaDerivation_apply, Polynomial.derivative'_apply] using
      X_mul_C (σ := σ) (D := D) (hD := hD) Polynomial.X
  refine ⟨ofOreExtension_injective, hrel, fun hcomm ↦ ?_⟩
  have h0 := congrArg (fun f : OrePowerSeries σ D hD ↦ f.coeff 0) (hrel.symm.trans hcomm)
  simp at h0

end ConcreteWitness

end OrePowerSeries

end PowerSeries
