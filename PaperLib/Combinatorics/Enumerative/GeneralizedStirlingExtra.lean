module

public import PaperLib.Combinatorics.Enumerative.DegenerateBell

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Hsu--Shiue Generalized Stirling Numbers, Dobiński Formula, and Non-Central Stirling Numbers

Algebraic, polynomial, Dobiński-type, and real-analytic vertical generating-function theory for the
Hsu--Shiue three-parameter generalized Stirling numbers $S(n, k; \alpha, \beta, r)$ and the
non-central Stirling numbers of the first kind $s_r(n, k) = S(n, k; -1, 0, r)$.

## Main declarations

- `Combinatorics.genStirling`, `Combinatorics.genStirling_def`,
  `Combinatorics.genStirling_zero_zero`, `Combinatorics.genStirling_zero_succ`,
  `Combinatorics.genStirling_succ_zero`, `Combinatorics.genStirling_succ_succ`,
  `Combinatorics.genStirling_eq_zero_of_lt`, `Combinatorics.genStirling_self`,
  `RingHom.map_genStirling`: recursive definition, boundary/diagonal API, and ring-homomorphism
  naturality over any commutative ring $A$.
- `Combinatorics.degenerateDescPochhammer_eq_sum_genStirling`,
  `Combinatorics.degenerateDescFactorial_eq_sum_genStirling`,
  `Combinatorics.ascPochhammer_add_C_eq_sum_genStirling`,
  `Combinatorics.ascPochhammer_eval_add_eq_sum_genStirling`,
  `Combinatorics.ascPochhammer_eval_eq_sum_genStirling_zero`: Hsu--Shiue Pochhammer basis
  transition identities and shifted rising-to-falling degenerate factorial expansions.
- `Combinatorics.pow_mul_factorial_mul_genStirling`, `Combinatorics.genStirling_eq_dobinski`:
  cleared-denominator ring identity and Dobiński-type alternating binomial formula for
  $S(n, k; -1, -\alpha, r)$ over characteristic-zero fields when $\alpha \neq 0$.
- `Combinatorics.noncentralStirlingFirst`, `Combinatorics.noncentralStirlingFirst_def`,
  `Combinatorics.noncentralStirlingFirst_zero_zero`,
  `Combinatorics.noncentralStirlingFirst_zero_succ`,
  `Combinatorics.noncentralStirlingFirst_succ_zero`,
  `Combinatorics.noncentralStirlingFirst_succ_succ`,
  `Combinatorics.noncentralStirlingFirst_zero_param`,
  `Combinatorics.noncentralStirlingFirst_eq_sum_stirlingFirst`,
  `Combinatorics.noncentralStirlingFirst_eq_sum_choose_stirlingFirst`: non-central Stirling numbers
  of the first kind, recurrences, Stirling expansion, and binomial--Pochhammer convolution.
- `Real.hasSum_noncentralStirlingFirst_div_factorial`,
  `Real.tsum_noncentralStirlingFirst_div_factorial`: convergent real vertical exponential generating
  function $\sum_{n=0}^{\infty} s_r(n, k) \frac{t^n}{n!} = (1 - t)^{-r} \frac{(-\log(1 - t))^k}{k!}$
  on $(-1, 1)$.
- `Combinatorics.exists_genStirling_witness`: non-vacuity, separation, and domain-guard sharpness
  witnesses on $\mathbb{Q}$ and $\mathbb{R}$.
-/

@[expose] public section

open Finset Polynomial
open scoped PowerSeries

namespace Combinatorics

/-! ### Hsu--Shiue generalized Stirling numbers and Pochhammer basis expansions -/

section GeneralizedStirling

variable {A : Type*} [CommRing A]

/-- The Hsu--Shiue generalized Stirling number $S(n, k; \alpha, \beta, r)$ in a commutative ring
$A$, defined recursively by $S(0, 0; \alpha, \beta, r) = 1$,
$S(0, k + 1; \alpha, \beta, r) = 0$,
$S(n + 1, 0; \alpha, \beta, r) = (r - n\alpha)\, S(n, 0; \alpha, \beta, r)$, and
$S(n + 1, k + 1; \alpha, \beta, r) = S(n, k; \alpha, \beta, r) +
((k + 1)\beta - n\alpha + r)\, S(n, k + 1; \alpha, \beta, r)$. -/
def genStirling (α β r : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (r - (n : A) * α) * genStirling α β r n 0
  | n + 1, k + 1 =>
      genStirling α β r n k +
        ((k + 1 : A) * β - (n : A) * α + r) * genStirling α β r n (k + 1)

/-- Pattern-matching characterization of `Combinatorics.genStirling`. -/
theorem genStirling_def (α β r : A) (n k : ℕ) :
    genStirling α β r n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 => (r - (n : A) * α) * genStirling α β r n 0
      | n + 1, k + 1 =>
          genStirling α β r n k +
            ((k + 1 : A) * β - (n : A) * α + r) *
              genStirling α β r n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base value $S(0, 0; \alpha, \beta, r) = 1$. -/
@[simp 1100, grind =]
theorem genStirling_zero_zero (α β r : A) : genStirling α β r 0 0 = 1 := rfl

/-- Top-row boundary vanishing $S(0, k + 1; \alpha, \beta, r) = 0$. -/
@[simp, grind =]
theorem genStirling_zero_succ (α β r : A) (k : ℕ) : genStirling α β r 0 (k + 1) = 0 := rfl

/-- Left-column recurrence
$S(n + 1, 0; \alpha, \beta, r) = (r - n\alpha)\, S(n, 0; \alpha, \beta, r)$. -/
@[simp, grind =]
theorem genStirling_succ_zero (α β r : A) (n : ℕ) :
    genStirling α β r (n + 1) 0 = (r - (n : A) * α) * genStirling α β r n 0 := rfl

/-- Triangular recurrence
$S(n + 1, k + 1; \alpha, \beta, r) = S(n, k; \alpha, \beta, r) +
((k + 1)\beta - n\alpha + r)\, S(n, k + 1; \alpha, \beta, r)$. -/
@[simp, grind =]
theorem genStirling_succ_succ (α β r : A) (n k : ℕ) :
    genStirling α β r (n + 1) (k + 1) =
      genStirling α β r n k +
        ((k + 1 : A) * β - (n : A) * α + r) * genStirling α β r n (k + 1) := rfl

/-- Generalized Stirling numbers vanish above the main diagonal ($n < k$). -/
theorem genStirling_eq_zero_of_lt (α β r : A) {n k : ℕ} (h : n < k) :
    genStirling α β r n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h; simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [genStirling_succ_succ, ih (Nat.lt_of_succ_lt h), ih (Nat.lt_of_succ_lt_succ h)]
      simp

/-- Main-diagonal evaluation $S(n, n; \alpha, \beta, r) = 1$. -/
@[simp, grind =]
theorem genStirling_self (α β r : A) (n : ℕ) : genStirling α β r n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [genStirling_succ_succ, ih, genStirling_eq_zero_of_lt α β r n.lt_succ_self]
    simp

/-- Ring homomorphisms preserve generalized Stirling numbers. -/
theorem _root_.RingHom.map_genStirling {B : Type*} [CommRing B] (f : A →+* B)
    (α β r : A) (n k : ℕ) :
    f (genStirling α β r n k) = genStirling (f α) (f β) (f r) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [ih]

/-- Classical specialization $S(n, k; 1, 0, 0) = s(n, k)$ to signed Stirling numbers of the first
kind. -/
theorem genStirling_one_zero_zero (n k : ℕ) :
    genStirling (1 : A) 0 0 n k = (Nat.signedStirlingFirst n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => cases n <;> simp [ih]
    | succ k =>
      simp only [genStirling_succ_succ, Nat.signedStirlingFirst_succ_succ, Int.cast_sub,
        Int.cast_mul, Int.cast_natCast, ih]
      ring

/-- Classical specialization $S(n, k; 0, 1, 0) = \genfrac{\{}{\}}{0pt}{}{n}{k}$ to Stirling numbers
of the second kind. -/
theorem genStirling_zero_one_zero (n k : ℕ) :
    genStirling (0 : A) 1 0 n k = (n.stirlingSecond k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp [ih]
    | succ k =>
      simp only [genStirling_succ_succ, Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul,
        Nat.cast_one, ih]
      ring

/-- Classical specialization $S(n, k; -1, 1, 0) = L(n, k)$ to unsigned Lah numbers. -/
theorem genStirling_neg_one_one_zero (n k : ℕ) :
    genStirling (-1 : A) 1 0 n k = (Nat.lahNumber n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => cases n <;> simp [ih]
    | succ k =>
      simp only [genStirling_succ_succ, Nat.lahNumber_succ_succ, Nat.cast_add, Nat.cast_mul,
        Nat.cast_one, ih]
      ring

/-- Degenerate specialization $S(n, k; \alpha, 0, 0) = S_{1, \alpha}(n, k)$ to degenerate Stirling
numbers of the first kind. -/
theorem genStirling_alpha_zero_zero (α : A) (n k : ℕ) :
    genStirling α 0 0 n k = degenerateStirlingFirst α n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => cases n <;> simp [ih]
    | succ k => simp only [genStirling_succ_succ, degenerateStirlingFirst_succ_succ, ih]; ring

/-- Degenerate specialization $S(n, k; \alpha, 1, 0) = S_{2, \alpha}(n, k)$ to degenerate Stirling
numbers of the second kind. -/
theorem genStirling_alpha_one_zero (α : A) (n k : ℕ) :
    genStirling α 1 0 n k = degenerateStirlingSecond α n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => cases n <;> simp [ih]
    | succ k => simp only [genStirling_succ_succ, degenerateStirlingSecond_succ_succ, ih]; ring

/-- Hsu--Shiue Pochhammer basis polynomial expansion
$(X)_{n, \alpha} = \sum_{k=0}^{n} S(n, k; \alpha, \beta, r)\, (X - r)_{k, \beta}$
in $A[X]$ over any commutative ring $A$. -/
theorem degenerateDescPochhammer_eq_sum_genStirling (α β r : A) (n : ℕ) :
    degenerateDescPochhammer A α n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (genStirling α β r n k) *
          (degenerateDescPochhammer A β k).comp (Polynomial.X - Polynomial.C r) := by
  let P : ℕ → A[X] := fun k ↦ (degenerateDescPochhammer A β k).comp (X - C r)
  change degenerateDescPochhammer A α n =
    ∑ k ∈ Finset.range (n + 1), C (genStirling α β r n k) * P k
  have hstep : ∀ m k : ℕ,
      P k * (X - C ((m : A) * α)) =
        P (k + 1) + C ((k : A) * β - (m : A) * α + r) * P k := fun m k ↦ by
    have hp1 : P (k + 1) = P k * (X - C r - C ((k : A) * β)) := by
      dsimp only [P]; rw [degenerateDescPochhammer_succ, mul_comp, sub_comp, X_comp, C_comp]
    have hfac : X - C ((m : A) * α) =
        (X - C r - C ((k : A) * β)) + C ((k : A) * β - (m : A) * α + r) := by
      simp only [map_add, map_sub, map_mul]; ring
    rw [hp1, hfac]; ring
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [degenerateDescPochhammer_succ, ih, Finset.sum_mul]
    let g : ℕ → A[X] :=
      fun k ↦ C (((k : A) * β - (n : A) * α + r) * genStirling α β r n k) * P k
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
            C (genStirling α β r n k) * (P k * (X - C ((n : A) * α))) =
          (∑ k ∈ Finset.range (n + 1), C (genStirling α β r n k) * P (k + 1)) +
            ∑ k ∈ Finset.range (n + 1), g k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [g]; rw [hstep n k, map_mul]; ring
    have htop : g (n + 1) = 0 := by
      dsimp only [g]
      rw [genStirling_eq_zero_of_lt α β r n.lt_succ_self, mul_zero, map_zero, zero_mul]
    have hbot : g 0 = C (genStirling α β r (n + 1) 0) * P 0 := by
      dsimp only [g]; rw [genStirling_succ_zero]; congr 2; ring
    have hshift :
        ∑ k ∈ Finset.range (n + 1), g k =
          C (genStirling α β r (n + 1) 0) * P 0 + ∑ k ∈ Finset.range (n + 1), g (k + 1) := by
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), g k), ← htop,
        ← Finset.sum_range_succ g (n + 1), Finset.sum_range_succ' g (n + 1), hbot, add_comm]
    simp_rw [mul_assoc]
    rw [hsplit]
    change (∑ k ∈ Finset.range (n + 1), C (genStirling α β r n k) * P (k + 1)) +
        ∑ k ∈ Finset.range (n + 1), g k =
      ∑ k ∈ Finset.range (n + 2), C (genStirling α β r (n + 1) k) * P k
    rw [hshift, Finset.sum_range_succ' (fun k ↦ C (genStirling α β r (n + 1) k) * P k) (n + 1)]
    have hmid :
        (∑ k ∈ Finset.range (n + 1), C (genStirling α β r n k) * P (k + 1)) +
          ∑ k ∈ Finset.range (n + 1), g (k + 1) =
          ∑ k ∈ Finset.range (n + 1), C (genStirling α β r (n + 1) (k + 1)) * P (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [g]
      simp only [genStirling_succ_succ, map_add, map_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [← hmid]; ring

/-- Evaluation expansion
$(x)_{n, \alpha} = \sum_{k=0}^{n} S(n, k; \alpha, \beta, r)\, (x - r)_{k, \beta}$
in any commutative ring $A$. -/
theorem degenerateDescFactorial_eq_sum_genStirling (α β r x : A) (n : ℕ) :
    degenerateDescFactorial α x n =
      ∑ k ∈ Finset.range (n + 1),
        genStirling α β r n k * degenerateDescFactorial β (x - r) k := by
  have h := congrArg (Polynomial.eval x) (degenerateDescPochhammer_eq_sum_genStirling α β r n)
  simpa [Polynomial.eval_finsetSum, Polynomial.eval_comp] using h

private lemma degenerateDescPochhammer_neg_one (n : ℕ) :
    degenerateDescPochhammer A (-1) n = ascPochhammer A n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescPochhammer_succ, ih, ascPochhammer_succ_right]
    simp [sub_eq_add_neg]

/-- Shifted rising-to-falling degenerate Pochhammer polynomial expansion
$(X + r)^{\overline{n}} = \sum_{k=0}^{n} S(n, k; -1, -\alpha, r)\, (X)_{k, -\alpha}$
in $A[X]$ over any commutative ring $A$. -/
theorem ascPochhammer_add_C_eq_sum_genStirling (α r : A) (n : ℕ) :
    (ascPochhammer A n).comp (Polynomial.X + Polynomial.C r) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (genStirling (-1) (-α) r n k) * degenerateDescPochhammer A (-α) k := by
  have h := congrArg (fun p : A[X] ↦ p.comp (X + C r))
    (degenerateDescPochhammer_eq_sum_genStirling (-1 : A) (-α) r n)
  rw [degenerateDescPochhammer_neg_one, Polynomial.sum_comp] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [mul_comp, C_comp, comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]

/-- Shifted rising-to-falling degenerate factorial evaluation
$(x + r)^{\overline{n}} = \sum_{k=0}^{n} S(n, k; -1, -\alpha, r)\, (x)_{k, -\alpha}$
over any commutative ring $A$. -/
theorem ascPochhammer_eval_add_eq_sum_genStirling (α r x : A) (n : ℕ) :
    (ascPochhammer A n).eval (x + r) =
      ∑ k ∈ Finset.range (n + 1),
        genStirling (-1) (-α) r n k * degenerateDescFactorial (-α) x k := by
  have h := congrArg (Polynomial.eval x) (ascPochhammer_add_C_eq_sum_genStirling α r n)
  simpa [Polynomial.eval_finsetSum, Polynomial.eval_comp] using h

/-- Unshifted rising-to-falling degenerate factorial evaluation ($r = 0$)
$x^{\overline{n}} = \sum_{k=0}^{n} S(n, k; -1, -\alpha, 0)\, (x)_{k, -\alpha}$
over any commutative ring $A$. -/
theorem ascPochhammer_eval_eq_sum_genStirling_zero (α x : A) (n : ℕ) :
    (ascPochhammer A n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        genStirling (-1) (-α) 0 n k * degenerateDescFactorial (-α) x k := by
  simpa using ascPochhammer_eval_add_eq_sum_genStirling α 0 x n

end GeneralizedStirling

/-! ### Dobiński-type formula for generalized Stirling numbers -/

section Dobinski

variable {A : Type*} [CommRing A]

private lemma choose_succ_mul_sub_eq (k l : ℕ) (hl : l ≤ k) :
    (k + 1).choose l * (k + 1 - l) = (k + 1) * k.choose l := by
  cases l with
  | zero => simp
  | succ m =>
    have habs : k.choose m * (k - m) = k.choose (m + 1) * (m + 1) :=
      (Nat.choose_succ_right_eq k m).symm
    rw [Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, add_mul, habs, ← mul_add,
      show m + 1 + (k - m) = k + 1 by omega, mul_comm]

/-- Cleared-denominator Dobiński identity
$\alpha^k k!\, S(n, k; -1, -\alpha, r) =
\sum_{l=0}^{k} (-1)^l \binom{k}{l} (r - l\alpha)^{\overline{n}}$
over any commutative ring $A$. -/
theorem pow_mul_factorial_mul_genStirling (α r : A) (n k : ℕ) :
    α ^ k * (k.factorial : A) * genStirling (-1) (-α) r n k =
      ∑ l ∈ Finset.range (k + 1),
        (-1 : A) ^ l * (k.choose l : A) * (ascPochhammer A n).eval (r - (l : A) * α) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [genStirling_zero_succ, mul_zero, ascPochhammer_zero, eval_one, mul_one]
      calc
        (0 : A) = (-1 + 1 : A) ^ (k + 1) := by rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero k)]
        _ = ∑ l ∈ Finset.range (k + 1 + 1),
              (-1 : A) ^ l * 1 ^ (k + 1 - l) * ((k + 1).choose l : A) := add_pow _ _ _
        _ = ∑ l ∈ Finset.range (k + 1 + 1), (-1 : A) ^ l * ((k + 1).choose l : A) :=
            Finset.sum_congr rfl fun l _ ↦ by rw [one_pow, mul_one]
  | succ n ih =>
    cases k with
    | zero =>
      have h0 := ih 0
      rw [Finset.sum_range_one] at h0; rw [Finset.sum_range_one]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.choose_zero_right,
        Nat.cast_zero, zero_mul, sub_zero] at h0 ⊢
      rw [genStirling_succ_zero, mul_neg, mul_one, sub_neg_eq_add, h0, ascPochhammer_succ_right,
        eval_mul, eval_add, eval_X, eval_natCast]
      ring
    | succ k =>
      have hterm : ∀ l ∈ Finset.range (k + 2),
          (-1 : A) ^ l * ((k + 1).choose l : A) *
              (ascPochhammer A (n + 1)).eval (r - (l : A) * α) =
            ((k + 1 : A) * (-α) - (n : A) * (-1) + r) *
                ((-1 : A) ^ l * ((k + 1).choose l : A) *
                  (ascPochhammer A n).eval (r - (l : A) * α)) +
              (-1 : A) ^ l * ((k + 1).choose l * (k + 1 - l) : ℕ) * α *
                (ascPochhammer A n).eval (r - (l : A) * α) := fun l hl ↦ by
        have hlk : l ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast,
          Nat.cast_mul, Nat.cast_sub hlk, Nat.cast_add, Nat.cast_one]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← ih (k + 1)]
      have htop :
          (-1 : A) ^ (k + 1) * ((k + 1).choose (k + 1) * (k + 1 - (k + 1)) : ℕ) * α *
            (ascPochhammer A n).eval (r - ((k + 1 : ℕ) : A) * α) = 0 := by simp
      have hsecond :
          ∑ l ∈ Finset.range (k + 2),
              (-1 : A) ^ l * ((k + 1).choose l * (k + 1 - l) : ℕ) * α *
                (ascPochhammer A n).eval (r - (l : A) * α) =
            (k + 1 : A) * α * (α ^ k * (k.factorial : A) * genStirling (-1) (-α) r n k) := by
        rw [Finset.sum_range_succ _ (k + 1), htop, add_zero, ih k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [choose_succ_mul_sub_eq k l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
        push_cast; ring
      rw [hsecond, genStirling_succ_succ, Nat.factorial_succ, pow_succ]
      push_cast; ring

/-- Dobiński-type alternating binomial formula
$S(n, k; -1, -\alpha, r) =
\frac{\alpha^{-k}}{k!} \sum_{l=0}^{k} (-1)^l \binom{k}{l} (r - l\alpha)^{\overline{n}}$
over any characteristic-zero field $F$ when $\alpha \neq 0$. -/
theorem genStirling_eq_dobinski {F : Type*} [Field F] [CharZero F] {α : F} (hα : α ≠ 0)
    (r : F) (n k : ℕ) :
    genStirling (-1) (-α) r n k =
      α⁻¹ ^ k / (k.factorial : F) *
        ∑ l ∈ Finset.range (k + 1),
          (-1 : F) ^ l * (k.choose l : F) * (ascPochhammer F n).eval (r - (l : F) * α) := by
  rw [← pow_mul_factorial_mul_genStirling α r n k, inv_eq_one_div, div_pow, one_pow]
  have hfac : (k.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpow : α ^ k ≠ 0 := pow_ne_zero k hα
  field_simp

end Dobinski

/-! ### Non-central Stirling numbers of the first kind and vertical generating functions -/

section NoncentralStirlingFirst

variable {A : Type*} [CommRing A]

/-- The non-central Stirling number of the first kind $s_r(n, k) := S(n, k; -1, 0, r)$ in a
commutative ring $A$, giving the coefficient of $X^k$ in the shifted rising Pochhammer polynomial
$(X + r)^{\overline{n}}$. -/
def noncentralStirlingFirst (r : A) (n k : ℕ) : A := genStirling (-1) 0 r n k

/-- Definitional unfolding of `Combinatorics.noncentralStirlingFirst`. -/
theorem noncentralStirlingFirst_def (r : A) (n k : ℕ) :
    noncentralStirlingFirst r n k = genStirling (-1) 0 r n k := rfl

/-- Base value $s_r(0, 0) = 1$. -/
@[simp 1100, grind =]
theorem noncentralStirlingFirst_zero_zero (r : A) : noncentralStirlingFirst r 0 0 = 1 := rfl

/-- Top-row boundary vanishing $s_r(0, k + 1) = 0$. -/
@[simp, grind =]
theorem noncentralStirlingFirst_zero_succ (r : A) (k : ℕ) :
    noncentralStirlingFirst r 0 (k + 1) = 0 := rfl

/-- Left-column evaluation $s_r(n, 0) = r^{\overline{n}}$ for all $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem noncentralStirlingFirst_zero_right (r : A) (n : ℕ) :
    noncentralStirlingFirst r n 0 = (ascPochhammer A n).eval r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [noncentralStirlingFirst_def, genStirling_succ_zero, ← noncentralStirlingFirst_def, ih,
      ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
    ring

/-- Successor left-column evaluation $s_r(n + 1, 0) = r^{\overline{n + 1}}$. -/
theorem noncentralStirlingFirst_succ_zero (r : A) (n : ℕ) :
    noncentralStirlingFirst r (n + 1) 0 = (ascPochhammer A (n + 1)).eval r :=
  noncentralStirlingFirst_zero_right r (n + 1)

/-- Triangular recurrence $s_r(n + 1, k + 1) = s_r(n, k) + (n + r)\, s_r(n, k + 1)$ over any
commutative ring $A$. -/
@[simp, grind =]
theorem noncentralStirlingFirst_succ_succ (r : A) (n k : ℕ) :
    noncentralStirlingFirst r (n + 1) (k + 1) =
      noncentralStirlingFirst r n k + ((n : A) + r) * noncentralStirlingFirst r n (k + 1) := by
  rw [noncentralStirlingFirst_def, genStirling_succ_succ, ← noncentralStirlingFirst_def,
    ← noncentralStirlingFirst_def]
  ring

/-- Non-central Stirling numbers of the first kind vanish above the main diagonal ($n < k$). -/
theorem noncentralStirlingFirst_eq_zero_of_lt (r : A) {n k : ℕ} (h : n < k) :
    noncentralStirlingFirst r n k = 0 := genStirling_eq_zero_of_lt (-1) 0 r h

/-- Main-diagonal evaluation $s_r(n, n) = 1$. -/
@[simp, grind =]
theorem noncentralStirlingFirst_self (r : A) (n : ℕ) : noncentralStirlingFirst r n n = 1 :=
  genStirling_self (-1) 0 r n

/-- Ring homomorphisms preserve non-central Stirling numbers of the first kind. -/
theorem _root_.RingHom.map_noncentralStirlingFirst {B : Type*} [CommRing B] (f : A →+* B)
    (r : A) (n k : ℕ) :
    f (noncentralStirlingFirst r n k) = noncentralStirlingFirst (f r) n k := by
  simpa [noncentralStirlingFirst_def] using f.map_genStirling (-1) 0 r n k

/-- Central specialization $s_0(n, k) = \genfrac{[}{]}{0pt}{}{n}{k}$ to unsigned Stirling numbers
of the first kind. -/
@[simp, grind =]
theorem noncentralStirlingFirst_zero_param (n k : ℕ) :
    noncentralStirlingFirst (0 : A) n k = (Nat.stirlingFirst n k : A) := by
  induction n generalizing k with
  | zero => cases k <;> simp [noncentralStirlingFirst_def]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [noncentralStirlingFirst_succ_succ, ih, add_zero, Nat.stirlingFirst_succ_succ,
        Nat.cast_add, Nat.cast_mul]
      ring

/-- Shifted rising Pochhammer polynomial expansion
$(X + r)^{\overline{n}} = \sum_{k=0}^{n} s_r(n, k)\, X^k$
in $A[X]$ over any commutative ring $A$. -/
theorem ascPochhammer_add_C_eq_sum_noncentralStirlingFirst (r : A) (n : ℕ) :
    (ascPochhammer A n).comp (Polynomial.X + Polynomial.C r) =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (noncentralStirlingFirst r n k) * (Polynomial.X : A[X]) ^ k := by
  simpa [noncentralStirlingFirst_def] using ascPochhammer_add_C_eq_sum_genStirling (0 : A) r n

/-- Binomial--Stirling expansion
$s_r(n, k) = \sum_{l = k}^{n} \binom{l}{k} \genfrac{[}{]}{0pt}{}{n}{l} r^{l - k}$
over any commutative ring $A$. -/
theorem noncentralStirlingFirst_eq_sum_stirlingFirst (r : A) (n k : ℕ) :
    noncentralStirlingFirst r n k =
      ∑ l ∈ Finset.Icc k n,
        (l.choose k : A) * (Nat.stirlingFirst n l : A) * r ^ (l - k) := by
  rcases lt_or_ge n k with hlt | hle
  · rw [noncentralStirlingFirst_eq_zero_of_lt r hlt, Finset.Icc_eq_empty_of_lt hlt,
      Finset.sum_empty]
  · have hpoly :
        (ascPochhammer A n).comp (X + C r) =
          ∑ l ∈ Finset.range (n + 1), C (Nat.stirlingFirst n l : A) * (X + C r) ^ l := by
      rw [ascPochhammer_eq_sum_C_stirlingFirst A n, Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_comp, C_comp, pow_comp, X_comp]
    rw [ascPochhammer_add_C_eq_sum_noncentralStirlingFirst] at hpoly
    have hcoeff := congrArg (fun p : A[X] ↦ p.coeff k) hpoly
    rw [finsetSum_coeff, finsetSum_coeff] at hcoeff
    have hlhs :
        (∑ j ∈ Finset.range (n + 1),
            (C (noncentralStirlingFirst r n j) * (X : A[X]) ^ j).coeff k) =
          noncentralStirlingFirst r n k := by
      simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_range]
      split_ifs with h
      · rfl
      · exact absurd (Nat.lt_succ_of_le hle) h
    have hterm : ∀ l ∈ Finset.range (n + 1),
        (C (Nat.stirlingFirst n l : A) * (X + C r) ^ l).coeff k =
          if k ≤ l then (l.choose k : A) * (Nat.stirlingFirst n l : A) * r ^ (l - k) else 0 := by
      intro l _
      have hpow : (X + C r) ^ l =
          ∑ j ∈ Finset.range (l + 1), C ((l.choose j : A) * r ^ (l - j)) * (X : A[X]) ^ j := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← C_eq_natCast, ← map_pow, mul_assoc ((X : A[X]) ^ j), ← map_mul,
          mul_comm ((X : A[X]) ^ j), mul_comm (r ^ (l - j))]
      rw [coeff_C_mul, hpow, finsetSum_coeff]
      simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_range, Nat.lt_succ_iff]
      split_ifs with hkl
      · ring
      · simp
    have hfilt : (Finset.range (n + 1)).filter (k ≤ ·) = Finset.Icc k n := by
      ext l; rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hlhs, Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt] at hcoeff
    exact hcoeff

private lemma noncentralStirlingFirst_eq_sum_choose_rat_algebra {R : Type*} [CommRing R]
    [Algebra ℚ R] (r : R) (n k : ℕ) :
    noncentralStirlingFirst r n k =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * (Nat.stirlingFirst j k : R) * (ascPochhammer R (n - j)).eval r := by
  let F₀ : R⟦X⟧ :=
    PowerSeries.mk fun m ↦ algebraMap ℚ R (1 / (m.factorial : ℚ)) * (ascPochhammer R m).eval r
  let G : ℕ → R⟦X⟧ := fun m ↦
    PowerSeries.mk fun j ↦ algebraMap ℚ R (1 / (j.factorial : ℚ)) * (Nat.stirlingFirst j m : R)
  have hinv_succ : ∀ m : ℕ,
      algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) * algebraMap ℚ R ((m : ℚ) + 1) =
        algebraMap ℚ R (1 / (m.factorial : ℚ)) := fun m ↦ by
    rw [← map_mul]; congr 1; rw [Nat.factorial_succ]; push_cast
    have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
  have hcoeff_X_deriv : ∀ (f : R⟦X⟧) (m : ℕ),
      PowerSeries.coeff m (PowerSeries.X * d⁄dX f) = PowerSeries.coeff m f * (m : R) := by
    intro f m
    cases m with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ m => rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; rfl
  have hF₀ : (1 - PowerSeries.X) * d⁄dX F₀ = PowerSeries.C r * F₀ := by
    ext m
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, hcoeff_X_deriv,
      PowerSeries.coeff_C_mul]
    simp only [F₀, PowerSeries.coeff_mk, ascPochhammer_succ_right, eval_mul, eval_add, eval_X,
      eval_natCast]
    have hm1 : ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) := by simp
    calc
      algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) *
            ((ascPochhammer R m).eval r * (r + (m : R))) * ((m : R) + 1) -
          algebraMap ℚ R (1 / (m.factorial : ℚ)) * (ascPochhammer R m).eval r * (m : R)
        = (algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) * algebraMap ℚ R ((m : ℚ) + 1)) *
              ((ascPochhammer R m).eval r * (r + (m : R))) -
            algebraMap ℚ R (1 / (m.factorial : ℚ)) * (ascPochhammer R m).eval r * (m : R) := by
          rw [hm1]; ring
      _ = r * (algebraMap ℚ R (1 / (m.factorial : ℚ)) * (ascPochhammer R m).eval r) := by
          rw [hinv_succ m]; ring
  have hG : ∀ m : ℕ, (1 - PowerSeries.X) * d⁄dX (G (m + 1)) = G m := fun m ↦ by
    ext j
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, hcoeff_X_deriv]
    simp only [G, PowerSeries.coeff_mk, Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul]
    have hj1 : ((j : R) + 1) = algebraMap ℚ R ((j : ℚ) + 1) := by simp
    calc
      algebraMap ℚ R (1 / ((j + 1).factorial : ℚ)) *
            ((j : R) * (Nat.stirlingFirst j (m + 1) : R) + (Nat.stirlingFirst j m : R)) *
            ((j : R) + 1) -
          algebraMap ℚ R (1 / (j.factorial : ℚ)) * (Nat.stirlingFirst j (m + 1) : R) * (j : R)
        = (algebraMap ℚ R (1 / ((j + 1).factorial : ℚ)) * algebraMap ℚ R ((j : ℚ) + 1)) *
              ((j : R) * (Nat.stirlingFirst j (m + 1) : R) + (Nat.stirlingFirst j m : R)) -
            algebraMap ℚ R (1 / (j.factorial : ℚ)) *
              (Nat.stirlingFirst j (m + 1) : R) * (j : R) := by
          rw [hj1]; ring
      _ = algebraMap ℚ R (1 / (j.factorial : ℚ)) * (Nat.stirlingFirst j m : R) := by
          rw [hinv_succ j]; ring
  let H : ℕ → R⟦X⟧ := fun m ↦ G m * F₀
  have hH_coeff : ∀ n m : ℕ,
      PowerSeries.coeff n (H m) =
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * noncentralStirlingFirst r n m := by
    intro n
    induction n with
    | zero =>
      intro m
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
      have hcF : PowerSeries.constantCoeff F₀ = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [F₀]
      have hcG : PowerSeries.constantCoeff (G m) = if m = 0 then 1 else 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; cases m <;> simp [G]
      cases m <;> simp [hcF, hcG]
    | succ n ih =>
      intro m
      cases m with
      | zero =>
        have hG0 : G 0 = 1 := by ext j; cases j <;> simp [G]
        simp [H, hG0, F₀]
      | succ m =>
        have hode : (1 - PowerSeries.X) * d⁄dX (H (m + 1)) =
            PowerSeries.C r * H (m + 1) + H m := by
          calc
            (1 - PowerSeries.X) * d⁄dX (G (m + 1) * F₀)
              = ((1 - PowerSeries.X) * d⁄dX (G (m + 1))) * F₀ +
                  G (m + 1) * ((1 - PowerSeries.X) * d⁄dX F₀) := by
                rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
            _ = G m * F₀ + G (m + 1) * (PowerSeries.C r * F₀) := by rw [hG m, hF₀]
            _ = PowerSeries.C r * (G (m + 1) * F₀) + G m * F₀ := by ring
        have hc := congrArg (PowerSeries.coeff n) hode
        rw [sub_mul, one_mul, map_sub, map_add, PowerSeries.coeff_derivative, hcoeff_X_deriv,
          PowerSeries.coeff_C_mul, ih m, ih (m + 1)] at hc
        have hn1 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
        have hinv : algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) =
            algebraMap ℚ R (1 / (n.factorial : ℚ)) *
              algebraMap ℚ R (1 / ((n : ℚ) + 1)) := by
          rw [← map_mul]; congr 1; rw [Nat.factorial_succ]; push_cast
          have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          field_simp
        have hmul_eq :
            PowerSeries.coeff (n + 1) (H (m + 1)) * ((n : R) + 1) =
              algebraMap ℚ R (1 / (n.factorial : ℚ)) *
                noncentralStirlingFirst r (n + 1) (m + 1) := by
          rw [noncentralStirlingFirst_succ_succ]; linear_combination hc
        have hprod := congrArg (· * algebraMap ℚ R (1 / ((n : ℚ) + 1))) hmul_eq
        have hcancel :
            PowerSeries.coeff (n + 1) (H (m + 1)) *
                (((n : R) + 1) * algebraMap ℚ R (1 / ((n : ℚ) + 1))) =
              PowerSeries.coeff (n + 1) (H (m + 1)) := by
          rw [hn1, ← map_mul, mul_one_div_cancel (by positivity : (n : ℚ) + 1 ≠ 0), map_one,
            mul_one]
        rw [mul_assoc, hcancel, mul_right_comm, ← hinv] at hprod
        exact hprod
  have hc := hH_coeff n k
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      PowerSeries.coeff a (G k) * PowerSeries.coeff b F₀)] at hc
  have hfac := congrArg (· * (n.factorial : R)) hc
  have hlhs :
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * noncentralStirlingFirst r n k *
          (n.factorial : R) =
        noncentralStirlingFirst r n k := by
    rw [mul_right_comm, ← map_natCast (algebraMap ℚ R), ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]
  rw [hlhs, Finset.sum_mul] at hfac
  rw [← hfac]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : algebraMap ℚ R (1 / (j.factorial : ℚ)) *
        algebraMap ℚ R (1 / ((n - j).factorial : ℚ)) * (n.factorial : R) =
      (n.choose j : R) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul, ← map_natCast (algebraMap ℚ R)]
    congr 1
    have hnat : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnj0 : ((n - j).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    field_simp [hj0, hnj0]; linarith
  dsimp only [F₀, G]; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  linear_combination (Nat.stirlingFirst j k : R) * (ascPochhammer R (n - j)).eval r * hch

private lemma eval_ascPochhammer_eq_prod {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    (ascPochhammer R m).eval x = ∏ i ∈ Finset.range m, (x + (i : R)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, ih,
      Finset.prod_range_succ]

/-- Binomial--Pochhammer Cauchy-product convolution identity
$s_r(n, k) = \sum_{j=0}^{n} \binom{n}{j} \genfrac{[}{]}{0pt}{}{j}{k} r^{\overline{n - j}}$
over any commutative ring $A$. -/
theorem noncentralStirlingFirst_eq_sum_choose_stirlingFirst (r : A) (n k : ℕ) :
    noncentralStirlingFirst r n k =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : A) * (Nat.stirlingFirst j k : A) * (ascPochhammer A (n - j)).eval r := by
  let ι : ℤ[X] →+* ℚ[X] := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hinj : Function.Injective ι := Polynomial.map_injective _ Int.cast_injective
  have hint :
      noncentralStirlingFirst (X : ℤ[X]) n k =
        ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℕ) : ℤ[X]) * ((Nat.stirlingFirst j k : ℕ) : ℤ[X]) *
            (ascPochhammer ℤ[X] (n - j)).eval X := by
    apply hinj
    have hrat := noncentralStirlingFirst_eq_sum_choose_rat_algebra (X : ℚ[X]) n k
    have hX : ι (X : ℤ[X]) = (X : ℚ[X]) := by simp [ι]
    rw [ι.map_noncentralStirlingFirst, hX]
    refine hrat.trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, map_natCast, eval_ascPochhammer_eq_prod, map_prod, map_add, hX]
  let ev : ℤ[X] →+* A := Polynomial.eval₂RingHom (Int.castRingHom A) r
  have hev := congrArg ev hint
  rw [ev.map_noncentralStirlingFirst] at hev
  have hevX : ev (X : ℤ[X]) = r := Polynomial.eval₂_X _ _
  rw [hevX] at hev
  refine hev.trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_natCast, eval_ascPochhammer_eq_prod, map_prod, map_add, hevX]

private lemma descPochhammer_eval_neg (r : ℝ) (n : ℕ) :
    (descPochhammer ℝ n).eval (-r) = (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, ascPochhammer_succ_right, eval_mul, eval_sub, eval_X,
      eval_natCast, eval_mul, eval_add, eval_X, eval_natCast, ih, pow_succ]
    ring

private lemma abs_eval_ascPochhammer_le (r : ℝ) (n : ℕ) :
    |(ascPochhammer ℝ n).eval r| ≤ (ascPochhammer ℝ n).eval |r| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast,
      eval_mul, eval_add, eval_X, eval_natCast, abs_mul]
    have h1 : |r + (n : ℝ)| ≤ |r| + (n : ℝ) := by
      calc
        |r + (n : ℝ)| ≤ |r| + |(n : ℝ)| := abs_add_le r (n : ℝ)
        _ = |r| + (n : ℝ) := by rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact mul_le_mul ih h1 (abs_nonneg _) (le_trans (abs_nonneg _) ih)

/- Convergent real binomial rising-Pochhammer series
$\sum_{n=0}^{\infty} r^{\overline{n}} \frac{t^n}{n!} = (1 - t)^{-r}$ on $(-1, 1)$. -/
private lemma hasSum_ascPochhammer_div_factorial (r : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval r * t ^ n / (n.factorial : ℝ))
      ((1 - t) ^ (-r)) := by
  have hneg : |-t| < 1 := by simpa using ht
  have hbin := Real.hasSum_choose_mul_pow (-r) hneg
  rw [sub_eq_add_neg]
  refine hbin.congr_fun fun n ↦ ?_
  have hch : (n.factorial : ℝ) * Ring.choose (-r) n = (descPochhammer ℝ n).eval (-r) := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast]
      simp
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow : (-1 : ℝ) ^ n * (-t) ^ n = t ^ n := by rw [← mul_pow]; simp
  have hch' : Ring.choose (-r) n =
      (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval r / (n.factorial : ℝ) := by
    rw [← descPochhammer_eval_neg, ← hch, mul_div_cancel_left₀ _ hn0]
  rw [hch', ← hpow]
  ring

/-- Convergent real unsigned Stirling series
$\sum_{n=0}^{\infty} \genfrac{[}{]}{0pt}{}{n}{k} \frac{t^n}{n!} =
\frac{(-\log(1 - t))^k}{k!}$ on $(-1, 1)$. -/
theorem _root_.Real.hasSum_stirlingFirst_div_factorial (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (Nat.stirlingFirst n k : ℝ) * t ^ n / (n.factorial : ℝ))
      ((-Real.log (1 - t)) ^ k / (k.factorial : ℝ)) := by
  have hneg : |-t| < 1 := by simpa using ht
  have hs := (Real.hasSum_signedStirlingFirst_div_factorial k hneg).mul_left ((-1 : ℝ) ^ k)
  refine (hs.congr_fun fun n ↦ ?_).trans_eq ?_
  · rcases lt_or_ge n k with hlt | hle
    · simp [Nat.signedStirlingFirst_eq_zero_of_lt hlt, Nat.stirlingFirst_eq_zero_of_lt hlt]
    · rw [Nat.signedStirlingFirst_def]
      push_cast
      have hpow : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (n - k) * (-t) ^ n) = t ^ n := by
        rw [neg_eq_neg_one_mul t, mul_pow]
        have hexp : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ n) = 1 := by
          rw [← pow_add, ← pow_add, show k + (n - k + n) = 2 * n by omega, pow_mul]; norm_num
        linear_combination t ^ n * hexp
      have hnum : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (n - k) * (Nat.stirlingFirst n k : ℝ) * (-t) ^ n) =
          (Nat.stirlingFirst n k : ℝ) * t ^ n := by
        linear_combination (Nat.stirlingFirst n k : ℝ) * hpow
      rw [mul_div_assoc', hnum]
  · rw [← sub_eq_add_neg, show -Real.log (1 - t) = (-1 : ℝ) * Real.log (1 - t) by ring, mul_pow,
      mul_div_assoc']

/-- Convergent real vertical exponential generating function
$\sum_{n=0}^{\infty} s_r(n, k) \frac{t^n}{n!} =
(1 - t)^{-r} \frac{(-\log(1 - t))^k}{k!}$
for all $r \in \mathbb{R}$, $k \in \mathbb{N}$, and $t \in (-1, 1)$. -/
theorem _root_.Real.hasSum_noncentralStirlingFirst_div_factorial (r : ℝ) (k : ℕ)
    {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ noncentralStirlingFirst r n k * t ^ n / (n.factorial : ℝ))
      ((1 - t) ^ (-r) * (-Real.log (1 - t)) ^ k / (k.factorial : ℝ)) := by
  let f : ℕ → ℝ := fun j ↦ (Nat.stirlingFirst j k : ℝ) * t ^ j / (j.factorial : ℝ)
  let g : ℕ → ℝ := fun m ↦ (ascPochhammer ℝ m).eval r * t ^ m / (m.factorial : ℝ)
  have hf : HasSum f ((-Real.log (1 - t)) ^ k / (k.factorial : ℝ)) :=
    Real.hasSum_stirlingFirst_div_factorial k ht
  have hg : HasSum g ((1 - t) ^ (-r)) := hasSum_ascPochhammer_div_factorial r ht
  have habs : |(|t|)| < 1 := by simpa using ht
  have hf_norm : Summable (fun j ↦ ‖f j‖) := by
    refine (Real.hasSum_stirlingFirst_div_factorial k habs).summable.congr fun j ↦ ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  have hg_norm : Summable (fun m ↦ ‖g m‖) := by
    refine Summable.of_nonneg_of_le (fun m ↦ norm_nonneg (g m)) (fun m ↦ ?_)
      (hasSum_ascPochhammer_div_factorial |r| habs).summable
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_eval_ascPochhammer_le r m) (pow_nonneg (abs_nonneg t) m))
      (Nat.cast_nonneg _)
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  refine (hprod.congr_fun fun n ↦ ?_).trans_eq ?_
  · rw [noncentralStirlingFirst_eq_sum_choose_stirlingFirst, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : t ^ j * t ^ (n - j) = t ^ n := by rw [← pow_add, Nat.add_sub_of_le hjn]
    have hch : (n.choose j : ℝ) / (n.factorial : ℝ) =
        1 / ((j.factorial : ℝ) * ((n - j).factorial : ℝ)) := by
      have hnat : (n.choose j : ℝ) * (j.factorial : ℝ) * ((n - j).factorial : ℝ) =
          (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
      have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hnj0 : ((n - j).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
      have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hj0, hnj0, hn0]; linarith
    dsimp only [f, g]
    calc
      (n.choose j : ℝ) * (Nat.stirlingFirst j k : ℝ) *
          (ascPochhammer ℝ (n - j)).eval r * t ^ n / (n.factorial : ℝ)
        = (Nat.stirlingFirst j k : ℝ) * (ascPochhammer ℝ (n - j)).eval r *
            (t ^ j * t ^ (n - j)) * (1 / ((j.factorial : ℝ) * ((n - j).factorial : ℝ))) := by
          rw [hpow, ← hch]; ring
      _ = ((Nat.stirlingFirst j k : ℝ) * t ^ j / (j.factorial : ℝ)) *
            ((ascPochhammer ℝ (n - j)).eval r * t ^ (n - j) / ((n - j).factorial : ℝ)) := by
          ring
  · dsimp only [f, g]
    rw [hf.tsum_eq, hg.tsum_eq, div_mul_comm, div_mul_eq_mul_div]

/-- `tsum` form $(1 - t)^{-r} \frac{(-\log(1 - t))^k}{k!} =
\sum_{n=0}^{\infty} s_r(n, k) \frac{t^n}{n!}$ on $(-1, 1)$. -/
theorem _root_.Real.tsum_noncentralStirlingFirst_div_factorial (r : ℝ) (k : ℕ)
    {t : ℝ} (ht : |t| < 1) :
    (1 - t) ^ (-r) * (-Real.log (1 - t)) ^ k / (k.factorial : ℝ) =
      ∑' n : ℕ, noncentralStirlingFirst r n k * t ^ n / (n.factorial : ℝ) :=
  (Real.hasSum_noncentralStirlingFirst_div_factorial r k ht).tsum_eq.symm

end NoncentralStirlingFirst

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity, separation, and domain-guard sharpness witnesses on `ℚ` and `ℝ` for
`Combinatorics.genStirling`, `Combinatorics.genStirling_eq_dobinski`,
`Combinatorics.noncentralStirlingFirst`, and `Real.hasSum_noncentralStirlingFirst_div_factorial`. -/
theorem exists_genStirling_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      genStirling (2 : ℚ) 3 5 2 1 = 11 ∧
      noncentralStirlingFirst (2 : ℚ) 3 1 = 26 ∧
      noncentralStirlingFirst (0 : ℚ) 3 1 = 2 ∧
      noncentralStirlingFirst (2 : ℚ) 3 1 ≠ noncentralStirlingFirst (0 : ℚ) 3 1 ∧
      genStirling (-1 : ℚ) (-2) 1 1 1 ≠
        ((0 : ℚ)⁻¹) ^ 1 / (Nat.factorial 1 : ℚ) *
          ∑ l ∈ Finset.range 2,
            (-1 : ℚ) ^ l * (Nat.choose 1 l : ℚ) *
              (ascPochhammer ℚ 1).eval (1 - (l : ℚ) * 0) ∧
      HasSum (fun n : ℕ ↦ noncentralStirlingFirst (1 : ℝ) n 1 * (1 / 2 : ℝ) ^ n /
          (n.factorial : ℝ)) (2 * Real.log 2) ∧
      ¬ Summable (fun n : ℕ ↦
          noncentralStirlingFirst (1 : ℝ) n 0 * (1 : ℝ) ^ n / (n.factorial : ℝ)) := by
  have hg21 : genStirling (2 : ℚ) 3 5 2 1 = 11 := by
    norm_num [genStirling_succ_succ, genStirling_succ_zero]
  have hnc2 : noncentralStirlingFirst (2 : ℚ) 3 1 = 26 := by
    norm_num [noncentralStirlingFirst_def, genStirling_succ_succ, genStirling_succ_zero]
  have hnc0 : noncentralStirlingFirst (0 : ℚ) 3 1 = 2 := by
    norm_num [noncentralStirlingFirst_def, genStirling_succ_succ, genStirling_succ_zero]
  have hdob_guard :
      genStirling (-1 : ℚ) (-2) 1 1 1 ≠
        ((0 : ℚ)⁻¹) ^ 1 / (Nat.factorial 1 : ℚ) *
          ∑ l ∈ Finset.range 2,
            (-1 : ℚ) ^ l * (Nat.choose 1 l : ℚ) *
              (ascPochhammer ℚ 1).eval (1 - (l : ℚ) * 0) := by
    norm_num [genStirling_self]
  have hhalf :
      HasSum (fun n : ℕ ↦ noncentralStirlingFirst (1 : ℝ) n 1 * (1 / 2 : ℝ) ^ n /
          (n.factorial : ℝ)) (2 * Real.log 2) := by
    have hs := Real.hasSum_noncentralStirlingFirst_div_factorial (1 : ℝ) 1
      (by norm_num : |(1 / 2 : ℝ)| < 1)
    refine hs.trans_eq ?_
    have h12 : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
    rw [h12, Real.rpow_neg_one, inv_inv, Real.log_inv]; norm_num
  have hnot_sum :
      ¬ Summable (fun n : ℕ ↦
          noncentralStirlingFirst (1 : ℝ) n 0 * (1 : ℝ) ^ n / (n.factorial : ℝ)) := by
    have hconst :
        (fun n : ℕ ↦ noncentralStirlingFirst (1 : ℝ) n 0 * (1 : ℝ) ^ n / (n.factorial : ℝ)) =
          fun _ : ℕ ↦ (1 : ℝ) := by
      ext n
      have hpoch : (ascPochhammer ℝ n).eval 1 = (n.factorial : ℝ) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, ih,
            Nat.factorial_succ]
          push_cast; ring
      have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [noncentralStirlingFirst_zero_right, hpoch, one_pow, mul_one, div_self hn0]
    rw [hconst]
    intro hs
    have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero
    norm_num at h1
  refine ⟨inferInstance, inferInstance, hg21, hnc2, hnc0, ?_, hdob_guard, hhalf, hnot_sum⟩
  rw [hnc2, hnc0]; norm_num

end Combinatorics
