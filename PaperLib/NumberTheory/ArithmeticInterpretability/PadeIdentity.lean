module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Hypergeometric Padé Polynomials and Wronskian for `(1 - z)^{1/5}`

Constructs explicit integer Padé approximants `padePolyP r, padePolyQ r ∈ ℤ[z]` of degree at most
`r` for `(1 - z)^{1/5}`, proves 5-adic integrality of their rational binomial coefficients,
establishes order-`2r + 1` vanishing via the two-way binomial identity at `2r + 1` integer points,
and proves nonvanishing of the Wronskian `p_r(z) q_{r+1}(z) - p_{r+1}(z) q_r(z)`.
-/

@[expose] public section

namespace PadeApprox

open Finset Polynomial

private lemma finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private lemma eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → Polynomial R)
    (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-! ### Rational binomial coefficients and Chu–Vandermonde -/

/-- Rational binomial coefficient `α (α - 1) ⋯ (α - n + 1) / n!`. -/
def ratChoose (α : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => ratChoose α n * (α - n) / (n + 1)

@[simp]
lemma ratChoose_zero (α : ℚ) : ratChoose α 0 = 1 := rfl

lemma ratChoose_succ (α : ℚ) (n : ℕ) :
    ratChoose α (n + 1) = ratChoose α n * (α - n) / (n + 1) := rfl

/-- Polynomial version `X (X - 1) ⋯ (X - n + 1) / n! ∈ ℚ[X]`. -/
noncomputable def polyChoose : ℕ → Polynomial ℚ
  | 0 => 1
  | n + 1 => Polynomial.C ((n + 1 : ℚ)⁻¹) * (polyChoose n * (Polynomial.X - Polynomial.C (n : ℚ)))

lemma polyChoose_eval (α : ℚ) : ∀ n : ℕ, (polyChoose n).eval α = ratChoose α n
  | 0 => by simp [polyChoose, ratChoose]
  | n + 1 => by
      simp only [polyChoose, ratChoose_succ, eval_mul, eval_C, eval_sub, eval_X,
        polyChoose_eval α n]
      ring

lemma natDegree_polyChoose_le : ∀ n : ℕ, (polyChoose n).natDegree ≤ n
  | 0 => by simp [polyChoose]
  | n + 1 => by
      have h1 : (polyChoose n * (Polynomial.X - Polynomial.C (n : ℚ))).natDegree ≤ n + 1 := by
        refine (natDegree_mul_le).trans ?_
        have hx : (Polynomial.X - Polynomial.C (n : ℚ)).natDegree ≤ 1 := by
          refine (natDegree_sub_le _ _).trans ?_
          simp
        exact Nat.add_le_add (natDegree_polyChoose_le n) hx
      exact (natDegree_C_mul_le _ _).trans h1

/-- On natural numbers, `ratChoose` agrees with `Nat.choose`. -/
lemma ratChoose_natCast (m : ℕ) : ∀ n : ℕ, ratChoose (m : ℚ) n = (Nat.choose m n : ℚ)
  | 0 => by simp
  | n + 1 => by
      rw [ratChoose_succ, ratChoose_natCast m n]
      have hrec : (Nat.choose m (n + 1) : ℚ) * (n + 1 : ℚ) =
          (Nat.choose m n : ℚ) * ((m : ℚ) - n) := by
        by_cases hmn : m < n
        · have h1 : Nat.choose m (n + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hmn)
          have h2 : Nat.choose m n = 0 := Nat.choose_eq_zero_of_lt hmn
          simp [h1, h2]
        · push Not at hmn
          have hnat := Nat.choose_succ_right_eq m n
          have hq : (Nat.choose m (n + 1) * (n + 1) : ℚ) =
              (Nat.choose m n * (m - n) : ℚ) := by
            exact_mod_cast (by linarith : Nat.choose m (n + 1) * (n + 1) =
              Nat.choose m n * (m - n))
          have hsub : ((m - n : ℕ) : ℚ) = (m : ℚ) - (n : ℚ) := Nat.cast_sub hmn
          simpa [Nat.cast_mul, hsub] using hq
      have hne : (n + 1 : ℚ) ≠ 0 := by positivity
      rw [div_eq_iff hne]
      linarith

/-- Chu–Vandermonde identity for rational binomial coefficients. -/
lemma ratChoose_add (α β : ℚ) : ∀ n : ℕ,
    ∑ k ∈ range (n + 1), ratChoose α k * ratChoose β (n - k) = ratChoose (α + β) n
  | 0 => by simp
  | n + 1 => by
      have hne : (n + 1 : ℚ) ≠ 0 := by positivity
      apply mul_right_cancel₀ hne
      rw [ratChoose_succ, div_mul_cancel₀ _ hne, ← ratChoose_add α β n, Finset.sum_mul]
      have hsplit :
          ∑ k ∈ range (n + 2), ratChoose α k * ratChoose β (n + 1 - k) * (n + 1 : ℚ) =
            ∑ k ∈ range (n + 2), ratChoose α k * ratChoose β (n + 1 - k) * (k : ℚ) +
            ∑ k ∈ range (n + 2), ratChoose α k * ratChoose β (n + 1 - k) *
              ((n + 1 - k : ℕ) : ℚ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hcast : ((n + 1 - k : ℕ) : ℚ) = (n + 1 : ℚ) - (k : ℚ) := by
          rw [Nat.cast_sub hk']; push_cast; ring
        rw [hcast]
        ring
      rw [hsplit]
      have hsum1 :
          ∑ k ∈ range (n + 2), ratChoose α k * ratChoose β (n + 1 - k) * (k : ℚ) =
            ∑ k ∈ range (n + 1), ratChoose α k * ratChoose β (n - k) * (α - k) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk1 : (k + 1 : ℚ) ≠ 0 := by positivity
        rw [ratChoose_succ, Nat.succ_sub_succ_eq_sub]
        push_cast
        field_simp [hk1]
      have hsum2 :
          ∑ k ∈ range (n + 2), ratChoose α k * ratChoose β (n + 1 - k) *
              ((n + 1 - k : ℕ) : ℚ) =
            ∑ k ∈ range (n + 1), ratChoose α k * ratChoose β (n - k) * (β - (n - k : ℕ)) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : n + 1 - k = (n - k) + 1 := by omega
        rw [hsub, ratChoose_succ]
        have hne' : ((n - k : ℕ) + 1 : ℚ) ≠ 0 := by positivity
        have hcast : (((n - k) + 1 : ℕ) : ℚ) = ((n - k : ℕ) : ℚ) + 1 := by push_cast; ring
        rw [hcast]
        field_simp [hne']
      rw [hsum1, hsum2, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hk'
      rw [hsub]
      ring

lemma abs_ratChoose_fifth_le_one : ∀ n : ℕ, |ratChoose (1 / 5 : ℚ) n| ≤ 1
  | 0 => by simp
  | n + 1 => by
      rw [ratChoose_succ, abs_div, abs_mul]
      have h1 : |ratChoose (1 / 5 : ℚ) n| ≤ 1 := abs_ratChoose_fifth_le_one n
      have h2 : |(1 / 5 : ℚ) - (n : ℚ)| ≤ (n : ℚ) + 1 := by
        rw [abs_le]
        constructor <;> linarith
      have h3 : |(n : ℚ) + 1| = (n : ℚ) + 1 := abs_of_pos (by positivity)
      rw [h3]
      have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
      rw [div_le_one hpos]
      calc |ratChoose (1 / 5 : ℚ) n| * |(1 / 5 : ℚ) - (n : ℚ)|
          ≤ 1 * ((n : ℚ) + 1) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = (n : ℚ) + 1 := one_mul _

lemma abs_ratChoose_neg_fifth_le_one : ∀ n : ℕ, |ratChoose (-1 / 5 : ℚ) n| ≤ 1
  | 0 => by simp
  | n + 1 => by
      rw [ratChoose_succ, abs_div, abs_mul]
      have h1 : |ratChoose (-1 / 5 : ℚ) n| ≤ 1 := abs_ratChoose_neg_fifth_le_one n
      have h2 : |(-1 / 5 : ℚ) - (n : ℚ)| ≤ (n : ℚ) + 1 := by
        rw [abs_le]
        constructor <;> linarith
      have h3 : |(n : ℚ) + 1| = (n : ℚ) + 1 := abs_of_pos (by positivity)
      rw [h3]
      have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
      rw [div_le_one hpos]
      calc |ratChoose (-1 / 5 : ℚ) n| * |(-1 / 5 : ℚ) - (n : ℚ)|
          ≤ 1 * ((n : ℚ) + 1) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = (n : ℚ) + 1 := one_mul _

/-! ### Formal binomial power series and integrality of `25^n * choose(±1/5, n)` -/

/-- Formal power series `(1 + X)^α = ∑ ratChoose α n * X^n ∈ ℚ⟦X⟧`. -/
noncomputable def binomSeries (α : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (ratChoose α)

@[simp]
lemma coeff_binomSeries (α : ℚ) (n : ℕ) :
    PowerSeries.coeff n (binomSeries α) = ratChoose α n :=
  PowerSeries.coeff_mk n (ratChoose α)

lemma binomSeries_mul (α β : ℚ) :
    binomSeries α * binomSeries β = binomSeries (α + β) := by
  ext n
  rw [PowerSeries.coeff_mul, coeff_binomSeries, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (binomSeries α) * PowerSeries.coeff j (binomSeries β))]
  simpa [coeff_binomSeries] using ratChoose_add α β n

lemma binomSeries_zero : binomSeries 0 = 1 := by
  ext n
  cases n with
  | zero => simp [binomSeries]
  | succ n =>
      rw [coeff_binomSeries, PowerSeries.coeff_one]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have h : ∀ m, ratChoose 0 (m + 1) = 0 := by
        intro m
        induction m with
        | zero => simp [ratChoose]
        | succ m ih => rw [ratChoose_succ, ih]; simp
      exact h n

lemma binomSeries_one : binomSeries 1 = 1 + PowerSeries.X := by
  ext n
  match n with
  | 0 => simp [binomSeries]
  | 1 => simp [binomSeries, ratChoose]
  | n + 2 =>
      rw [coeff_binomSeries, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
      have h : ∀ m, ratChoose 1 (m + 2) = 0 := by
        intro m
        induction m with
        | zero => simp [ratChoose]
        | succ m ih => rw [ratChoose_succ, ih]; simp
      simp [h n]

/-- Rescaling coefficients by `c^n` is a ring endomorphism of `PowerSeries ℚ`. -/
private noncomputable def scaleSeries (c : ℚ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ c ^ n * PowerSeries.coeff n f

private lemma coeff_scaleSeries (c : ℚ) (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (scaleSeries c f) = c ^ n * PowerSeries.coeff n f :=
  PowerSeries.coeff_mk n _

private lemma scaleSeries_mul (c : ℚ) (f g : PowerSeries ℚ) :
    scaleSeries c (f * g) = scaleSeries c f * scaleSeries c g := by
  ext n
  rw [coeff_scaleSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hadd : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  rw [coeff_scaleSeries, coeff_scaleSeries, ← hadd, pow_add]
  ring

private lemma scaleSeries_pow (c : ℚ) (f : PowerSeries ℚ) : ∀ k : ℕ,
    scaleSeries c (f ^ k) = (scaleSeries c f) ^ k
  | 0 => by
      ext n
      rw [pow_zero, pow_zero, coeff_scaleSeries, PowerSeries.coeff_one]
      split_ifs with h <;> simp [h]
  | k + 1 => by
      rw [pow_succ, pow_succ, scaleSeries_mul, scaleSeries_pow c f k]

lemma binomSeries_fifth_pow_five : binomSeries (1 / 5 : ℚ) ^ 5 = 1 + PowerSeries.X := by
  have h5 : binomSeries (1 / 5 : ℚ) ^ 5 = binomSeries (5 * (1 / 5 : ℚ)) := by
    calc binomSeries (1 / 5 : ℚ) ^ 5
        = binomSeries (1 / 5 : ℚ) * (binomSeries (1 / 5 : ℚ) * (binomSeries (1 / 5 : ℚ) *
            (binomSeries (1 / 5 : ℚ) * binomSeries (1 / 5 : ℚ)))) := by ring
      _ = binomSeries (5 * (1 / 5 : ℚ)) := by
            simp only [binomSeries_mul]
            congr 1
            ring
  rw [h5]
  norm_num [binomSeries_one]

/-- If `g` has zero constant term and `coeff i g ∈ 5ℤ` for all `1 ≤ i < n`, then for `k ≥ 2`,
`coeff n (g ^ k) ∈ 25ℤ`. -/
private lemma coeff_pow_mem_25Z (g : PowerSeries ℚ) (hg0 : PowerSeries.coeff 0 g = 0) :
    ∀ k : ℕ, ∀ n : ℕ,
      (∀ i, 1 ≤ i → i < n → ∃ z : ℤ, PowerSeries.coeff i g = (5 * z : ℤ)) →
      2 ≤ k → ∃ z : ℤ, PowerSeries.coeff n (g ^ k) = (25 * z : ℤ) := by
  have hprod : ∀ (A B : PowerSeries ℚ) (m : ℕ),
      PowerSeries.coeff 0 A = 0 → PowerSeries.coeff 0 B = 0 →
      (∀ i, 1 ≤ i → i < m → ∃ z : ℤ, PowerSeries.coeff i A = (5 * z : ℤ)) →
      (∀ i, 1 ≤ i → i < m → ∃ z : ℤ, PowerSeries.coeff i B = (5 * z : ℤ)) →
      ∃ z : ℤ, PowerSeries.coeff m (A * B) = (25 * z : ℤ) := by
    intro A B m hA0 hB0 hA hB
    rw [PowerSeries.coeff_mul]
    have hterm : ∀ p ∈ Finset.antidiagonal m,
        ∃ z : ℤ, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B = (25 * z : ℤ) := by
      intro p hp
      have hadd : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
      by_cases h1 : p.1 = 0
      · exact ⟨0, by simp [h1, hA0]⟩
      · by_cases h2 : p.2 = 0
        · exact ⟨0, by simp [h2, hB0]⟩
        · obtain ⟨z1, hz1⟩ := hA p.1 (by omega) (by omega)
          obtain ⟨z2, hz2⟩ := hB p.2 (by omega) (by omega)
          refine ⟨z1 * z2, ?_⟩
          rw [hz1, hz2]
          push_cast
          ring
    choose f hf using hterm
    refine ⟨∑ p ∈ (Finset.antidiagonal m).attach, f p.1 p.2, ?_⟩
    rw [← Finset.sum_attach (Finset.antidiagonal m)]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simpa [Int.cast_mul] using hf p.1 p.2
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
      intro n hlt hk
      cases k with
      | zero => omega
      | succ k' =>
          cases k' with
          | zero =>
              rw [pow_two]
              exact hprod g g n hg0 hg0 hlt hlt
          | succ k'' =>
              have hge : 2 ≤ k'' + 2 := by omega
              have h0 : PowerSeries.coeff 0 (g ^ (k'' + 2)) = 0 := by
                rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
                  ← PowerSeries.coeff_zero_eq_constantCoeff, hg0, zero_pow (by omega)]
              have hB : ∀ i, 1 ≤ i → i < n →
                  ∃ z : ℤ, PowerSeries.coeff i (g ^ (k'' + 2)) = (5 * z : ℤ) := by
                intro i hi1 hin
                obtain ⟨z, hz⟩ := ih i (fun j hj1 hji ↦ hlt j hj1 (hji.trans hin)) hge
                exact ⟨5 * z, by rw [hz]; push_cast; ring⟩
              rw [pow_succ']
              exact hprod g (g ^ (k'' + 2)) n hg0 h0 hlt hB

/-- `25^n * ratChoose (1/5) n` is an integer (in fact a multiple of `5` for `n ≥ 1`). -/
lemma exists_int_mul_five_ratChoose_fifth :
    ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, (25 : ℚ) ^ n * ratChoose (1 / 5 : ℚ) n = (5 * z : ℤ) := by
  let F : PowerSeries ℚ := scaleSeries 25 (binomSeries (1 / 5 : ℚ))
  let g : PowerSeries ℚ := F - 1
  have hF0 : PowerSeries.coeff 0 F = 1 := by
    simp [F, coeff_scaleSeries]
  have hg0 : PowerSeries.coeff 0 g = 0 := by
    rw [show g = F - 1 from rfl, map_sub, hF0, PowerSeries.coeff_one]
    simp
  have hgn : ∀ m, 1 ≤ m → PowerSeries.coeff m g = (25 : ℚ) ^ m * ratChoose (1 / 5 : ℚ) m := by
    intro m hm
    have h1 : PowerSeries.coeff m (1 : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_one]
      simp [show m ≠ 0 by omega]
    simp [g, F, coeff_scaleSeries, h1]
  have hF5 : F ^ 5 = 1 + PowerSeries.C 25 * PowerSeries.X := by
    have hsc := (scaleSeries_pow 25 (binomSeries (1 / 5 : ℚ)) 5).symm
    rw [binomSeries_fifth_pow_five] at hsc
    rw [show F ^ 5 = scaleSeries 25 (1 + PowerSeries.X) from hsc]
    ext m
    rw [coeff_scaleSeries, map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    match m with
    | 0 => simp
    | 1 => simp
    | m + 2 => simp
  have hexp : F ^ 5 = 1 + 5 * g + 10 * g ^ 2 + 10 * g ^ 3 + 5 * g ^ 4 + g ^ 5 := by
    have hFg : F = 1 + g := by simp [g]
    rw [hFg]
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst hn1
        exact ⟨1, by norm_num [ratChoose]⟩
      · have hn2 : 2 ≤ n := by omega
        have hlt : ∀ i, 1 ≤ i → i < n → ∃ z : ℤ, PowerSeries.coeff i g = (5 * z : ℤ) := by
          intro i hi1 hin
          rw [hgn i hi1]
          exact ih i hin hi1
        obtain ⟨z2, hz2⟩ := coeff_pow_mem_25Z g hg0 2 n hlt (by omega)
        obtain ⟨z3, hz3⟩ := coeff_pow_mem_25Z g hg0 3 n hlt (by omega)
        obtain ⟨z4, hz4⟩ := coeff_pow_mem_25Z g hg0 4 n hlt (by omega)
        obtain ⟨z5, hz5⟩ := coeff_pow_mem_25Z g hg0 5 n hlt (by omega)
        have hLHS : PowerSeries.coeff n (F ^ 5) = 0 := by
          rw [hF5, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
          have h0 : n ≠ 0 := by omega
          have h1 : n ≠ 1 := by omega
          simp [h0, h1]
        have hRHS := congrArg (PowerSeries.coeff n) hexp
        rw [hLHS] at hRHS
        have h1 : PowerSeries.coeff n (1 : PowerSeries ℚ) = 0 := by
          rw [PowerSeries.coeff_one]
          simp [show n ≠ 0 by omega]
        simp only [map_add, PowerSeries.coeff_ofNat_mul, h1, zero_add] at hRHS
        refine ⟨-(10 * z2 + 10 * z3 + 5 * z4 + z5), ?_⟩
        rw [← hgn n hn]
        push_cast at hz2 hz3 hz4 hz5 ⊢
        linarith

lemma exists_int_ratChoose_fifth (n : ℕ) :
    ∃ z : ℤ, (25 : ℚ) ^ n * ratChoose (1 / 5 : ℚ) n = (z : ℚ) := by
  cases n with
  | zero => exact ⟨1, by simp⟩
  | succ n =>
      obtain ⟨z, hz⟩ := exists_int_mul_five_ratChoose_fifth (n + 1) (Nat.succ_pos n)
      exact ⟨5 * z, hz⟩

lemma exists_int_ratChoose_neg_fifth :
    ∀ n : ℕ, ∃ z : ℤ, (25 : ℚ) ^ n * ratChoose (-1 / 5 : ℚ) n = (z : ℚ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => exact ⟨1, by simp⟩
      | succ n =>
          have hcv := ratChoose_add (-1 / 5 : ℚ) (1 / 5 : ℚ) (n + 1)
          have hzero : ratChoose ((-1 / 5 : ℚ) + (1 / 5 : ℚ)) (n + 1) = 0 := by
            have h0 : (-1 / 5 : ℚ) + (1 / 5 : ℚ) = 0 := by ring
            rw [h0]
            have := congrArg (PowerSeries.coeff (n + 1)) binomSeries_zero
            rw [coeff_binomSeries, PowerSeries.coeff_one] at this
            simpa using this
          rw [hzero, Finset.sum_range_succ] at hcv
          simp only [Nat.sub_self, ratChoose_zero, mul_one] at hcv
          have hmul : (25 : ℚ) ^ (n + 1) * ratChoose (-1 / 5 : ℚ) (n + 1) =
              - ∑ k ∈ range (n + 1),
                ((25 : ℚ) ^ k * ratChoose (-1 / 5 : ℚ) k) *
                ((25 : ℚ) ^ (n + 1 - k) * ratChoose (1 / 5 : ℚ) (n + 1 - k)) := by
            have h1 : (25 : ℚ) ^ (n + 1) * ratChoose (-1 / 5 : ℚ) (n + 1) =
                -(25 : ℚ) ^ (n + 1) * ∑ k ∈ range (n + 1),
                  ratChoose (-1 / 5 : ℚ) k * ratChoose (1 / 5 : ℚ) (n + 1 - k) := by
              rw [eq_neg_of_add_eq_zero_right hcv]
              ring
            rw [h1, neg_mul, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk' : k ≤ n + 1 := by
              have := Finset.mem_range.mp hk
              omega
            have hpow : (25 : ℚ) ^ (n + 1) = (25 : ℚ) ^ k * (25 : ℚ) ^ (n + 1 - k) := by
              rw [← pow_add, Nat.add_sub_cancel' hk']
            rw [hpow]
            ring
          have hterm : ∀ k ∈ range (n + 1), ∃ z : ℤ,
              ((25 : ℚ) ^ k * ratChoose (-1 / 5 : ℚ) k) *
              ((25 : ℚ) ^ (n + 1 - k) * ratChoose (1 / 5 : ℚ) (n + 1 - k)) = (z : ℚ) := by
            intro k hk
            obtain ⟨z1, hz1⟩ := ih k (Finset.mem_range.mp hk)
            obtain ⟨z2, hz2⟩ := exists_int_ratChoose_fifth (n + 1 - k)
            exact ⟨z1 * z2, by rw [hz1, hz2]; push_cast; ring⟩
          choose f hf using hterm
          refine ⟨- ∑ k ∈ (range (n + 1)).attach, f k.1 k.2, ?_⟩
          rw [hmul, ← Finset.sum_attach (range (n + 1))]
          push_cast
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ hf k.1 k.2

lemma exists_int_ratChoose_add_fifth (r k : ℕ) (hk : k ≤ r) :
    ∃ z : ℤ, (25 : ℚ) ^ r * ratChoose ((r : ℚ) + 1 / 5) k = (z : ℚ) := by
  rw [← ratChoose_add (r : ℚ) (1 / 5 : ℚ) k, Finset.mul_sum]
  have hterm : ∀ j ∈ range (k + 1), ∃ z : ℤ,
      (25 : ℚ) ^ r * (ratChoose (r : ℚ) j * ratChoose (1 / 5 : ℚ) (k - j)) = (z : ℚ) := by
    intro j hj
    have hj' : k - j ≤ r := by
      have := Finset.mem_range.mp hj
      omega
    obtain ⟨z, hz⟩ := exists_int_ratChoose_fifth (k - j)
    refine ⟨(25 : ℤ) ^ (r - (k - j)) * (Nat.choose r j : ℤ) * z, ?_⟩
    rw [ratChoose_natCast]
    have hpow : (25 : ℚ) ^ r = (25 : ℚ) ^ (r - (k - j)) * (25 : ℚ) ^ (k - j) := by
      rw [← pow_add, Nat.sub_add_cancel hj']
    rw [hpow]
    push_cast
    calc (25 : ℚ) ^ (r - (k - j)) * (25 : ℚ) ^ (k - j) *
          ((Nat.choose r j : ℚ) * ratChoose (1 / 5 : ℚ) (k - j))
        = (25 : ℚ) ^ (r - (k - j)) * (Nat.choose r j : ℚ) *
          ((25 : ℚ) ^ (k - j) * ratChoose (1 / 5 : ℚ) (k - j)) := by ring
      _ = (25 : ℚ) ^ (r - (k - j)) * (Nat.choose r j : ℚ) * (z : ℚ) := by rw [hz]
  choose f hf using hterm
  refine ⟨∑ j ∈ (range (k + 1)).attach, f j.1 j.2, ?_⟩
  rw [← Finset.sum_attach (range (k + 1))]
  push_cast
  exact Finset.sum_congr rfl fun j _ ↦ hf j.1 j.2

lemma exists_int_ratChoose_sub_fifth (r k : ℕ) (hk : k ≤ r) :
    ∃ z : ℤ, (25 : ℚ) ^ r * ratChoose ((r : ℚ) - 1 / 5) k = (z : ℚ) := by
  have hsub : (r : ℚ) - 1 / 5 = (r : ℚ) + (-1 / 5 : ℚ) := by ring
  rw [hsub, ← ratChoose_add (r : ℚ) (-1 / 5 : ℚ) k, Finset.mul_sum]
  have hterm : ∀ j ∈ range (k + 1), ∃ z : ℤ,
      (25 : ℚ) ^ r * (ratChoose (r : ℚ) j * ratChoose (-1 / 5 : ℚ) (k - j)) = (z : ℚ) := by
    intro j hj
    have hj' : k - j ≤ r := by
      have := Finset.mem_range.mp hj
      omega
    obtain ⟨z, hz⟩ := exists_int_ratChoose_neg_fifth (k - j)
    refine ⟨(25 : ℤ) ^ (r - (k - j)) * (Nat.choose r j : ℤ) * z, ?_⟩
    rw [ratChoose_natCast]
    have hpow : (25 : ℚ) ^ r = (25 : ℚ) ^ (r - (k - j)) * (25 : ℚ) ^ (k - j) := by
      rw [← pow_add, Nat.sub_add_cancel hj']
    rw [hpow]
    push_cast
    calc (25 : ℚ) ^ (r - (k - j)) * (25 : ℚ) ^ (k - j) *
          ((Nat.choose r j : ℚ) * ratChoose (-1 / 5 : ℚ) (k - j))
        = (25 : ℚ) ^ (r - (k - j)) * (Nat.choose r j : ℚ) *
          ((25 : ℚ) ^ (k - j) * ratChoose (-1 / 5 : ℚ) (k - j)) := by ring
      _ = (25 : ℚ) ^ (r - (k - j)) * (Nat.choose r j : ℚ) * (z : ℚ) := by rw [hz]
  choose f hf using hterm
  refine ⟨∑ j ∈ (range (k + 1)).attach, f j.1 j.2, ?_⟩
  rw [← Finset.sum_attach (range (k + 1))]
  push_cast
  exact Finset.sum_congr rfl fun j _ ↦ hf j.1 j.2

/-! ### Padé identity via the two-way binomial expansion at `2r + 1` integer points -/

/-- The core Padé binomial identity: for all `α ∈ ℚ`, `r : ℕ`, and `n ≤ 2 * r`,
`∑_{k=0}^r choose(α, n - k) choose(r - α, k) choose(2r - k, r)` (summed over `k ≤ min r n`) equals
`choose(r + α, n) choose(2r - n, r)` if `n ≤ r`, and `0` if `r < n ≤ 2r`. -/
lemma pade_binom_identity (α : ℚ) (r n : ℕ) (hn : n ≤ 2 * r) :
    ∑ k ∈ range (r + 1),
      (if k ≤ n then
        ratChoose α (n - k) * ratChoose ((r : ℚ) - α) k * (Nat.choose (2 * r - k) r : ℚ)
       else 0) =
    if n ≤ r then ratChoose ((r : ℚ) + α) n * (Nat.choose (2 * r - n) r : ℚ) else 0 := by
  -- First prove the identity for all `2r + 1` integers `α = a - r` (`0 ≤ a ≤ 2r`),
  -- where both `a = r + α` and `b = r - α` are natural numbers with `a + b = 2r`.
  have hint : ∀ a : ℕ, a ≤ 2 * r →
      ∑ k ∈ range (r + 1),
        (if k ≤ n then
          ratChoose ((a : ℚ) - (r : ℚ)) (n - k) * ratChoose ((2 * r - a : ℕ) : ℚ) k *
            (Nat.choose (2 * r - k) r : ℚ)
         else 0) =
      if n ≤ r then ratChoose (a : ℚ) n * (Nat.choose (2 * r - n) r : ℚ) else 0 := by
    intro a ha
    set b : ℕ := 2 * r - a
    have hab : a + b = 2 * r := Nat.add_sub_cancel' ha
    -- Work in `Polynomial (Polynomial ℚ)`: outer variable `X`, inner variable `Z = C Polynomial.X`.
    let Z : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
    let F : Polynomial (Polynomial ℚ) :=
      (1 + Polynomial.X) ^ a * (1 + Z) ^ a * (1 + Polynomial.X + Z) ^ b
    -- Way 1: expand `((1 + X) + Z) ^ b` and extract `coeff X r`.
    have hway1 : F.coeff r =
        (1 + Polynomial.X) ^ a *
          ∑ k ∈ range (r + 1),
            Polynomial.C ((Nat.choose b k : ℚ) * (Nat.choose (2 * r - k) r : ℚ)) *
              Polynomial.X ^ k := by
      have h1 : (1 + Polynomial.X + Z) ^ b =
          ∑ k ∈ range (b + 1),
            Z ^ k * (1 + Polynomial.X) ^ (b - k) *
              (Nat.choose b k : Polynomial (Polynomial ℚ)) := by
        simpa [add_comm] using add_pow Z (1 + Polynomial.X) b
      have hF1 : F =
          (1 + Z) ^ a * ∑ k ∈ range (b + 1),
            (Polynomial.C (Polynomial.C (Nat.choose b k : ℚ) * Polynomial.X ^ k)) *
              (1 + Polynomial.X) ^ (2 * r - k) := by
        rw [show F = (1 + Z) ^ a * ((1 + Polynomial.X) ^ a * (1 + Polynomial.X + Z) ^ b) by
          simp only [F]; ring]
        rw [h1, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkb : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hexp : a + (b - k) = 2 * r - k := by omega
        have hZpow : Z ^ k = Polynomial.C (Polynomial.X ^ k) := by simp [Z]
        have hCnat : (Nat.choose b k : Polynomial (Polynomial ℚ)) =
            Polynomial.C (Polynomial.C (Nat.choose b k : ℚ)) := by simp
        rw [hZpow, hCnat, ← hexp, pow_add, Polynomial.C_mul]
        ring
      have hcoeff_one_add_X (m : ℕ) :
          ((1 + Polynomial.X : Polynomial (Polynomial ℚ)) ^ m).coeff r =
            Polynomial.C (Nat.choose m r : ℚ) := by
        rw [add_comm, add_pow, finset_sum_coeff]
        have hterm (k : ℕ) :
            (Polynomial.X ^ k * (1 : Polynomial (Polynomial ℚ)) ^ (m - k) *
              (Nat.choose m k : Polynomial (Polynomial ℚ))).coeff r =
            if r = k then Polynomial.C (Nat.choose m k : ℚ) else 0 := by
          rw [one_pow, mul_one,
            show (Nat.choose m k : Polynomial (Polynomial ℚ)) =
              Polynomial.C (Polynomial.C (Nat.choose m k : ℚ)) by simp,
            mul_comm, Polynomial.coeff_C_mul_X_pow]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq (range (m + 1)) r]
        by_cases hrm : r ≤ m
        · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hrm)]
        · have hnot : r ∉ range (m + 1) := by
            intro hc; exact hrm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))
          simp [hnot, Nat.choose_eq_zero_of_lt (by omega : m < r)]
      rw [hF1]
      have hZa : (1 + Z) ^ a = Polynomial.C ((1 + Polynomial.X) ^ a) := by
        simp [Z]
      rw [hZa, Polynomial.coeff_C_mul, finset_sum_coeff]
      congr 1
      simp_rw [Polynomial.coeff_C_mul, hcoeff_one_add_X]
      -- Both `range (b + 1)` and `range (r + 1)` give the same sum since
      -- `choose b k = 0` for `k > b` and `choose (2r - k) r = 0` for `r < k ≤ 2r`.
      have hterm_eq (k : ℕ) :
          Polynomial.C (Nat.choose b k : ℚ) * Polynomial.X ^ k *
            Polynomial.C (Nat.choose (2 * r - k) r : ℚ) =
          Polynomial.C ((Nat.choose b k : ℚ) * (Nat.choose (2 * r - k) r : ℚ)) *
            Polynomial.X ^ k := by
        rw [Polynomial.C_mul]
        ring
      simp_rw [hterm_eq]
      refine Finset.sum_subset_zero_on_sdiff (s₁ := range (min b r + 1)) (s₂ := range (b + 1))
        (by intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
        (fun k hk ↦ ?_) (fun _ _ ↦ rfl) |>.symm.trans ?_
      · have h1 : k < b + 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1
        have h2 : ¬ (k < min b r + 1) := by
          intro hc; exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_range.mpr hc)
        have hkr : r < k := by omega
        have hlt : 2 * r - k < r := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
      · refine Finset.sum_subset_zero_on_sdiff (s₁ := range (min b r + 1)) (s₂ := range (r + 1))
          (by intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
          (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
        have h1 : k < r + 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1
        have h2 : ¬ (k < min b r + 1) := by
          intro hc; exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_range.mpr hc)
        have hkb : b < k := by omega
        simp [Nat.choose_eq_zero_of_lt hkb]
    -- Way 2: rewrite `(1 + X)(1 + Z) = (1 + X + Z) + X * Z`, expand `^ a`, and extract `coeff X r`.
    have hway2 : F.coeff r =
        (1 + Polynomial.X) ^ r *
          ∑ m ∈ range (r + 1),
            Polynomial.C ((Nat.choose a m : ℚ) * (Nat.choose (2 * r - m) r : ℚ)) *
              Polynomial.X ^ m := by
      have hXZ : (1 + Polynomial.X) * (1 + Z) = (1 + Polynomial.X + Z) + Polynomial.X * Z := by
        ring
      have hF2 : F =
          ∑ m ∈ range (a + 1),
            Polynomial.C (Polynomial.C (Nat.choose a m : ℚ) * Polynomial.X ^ m) *
              (Polynomial.X ^ m * (Polynomial.X + (1 + Z)) ^ (2 * r - m)) := by
        have h0 : F = ((1 + Polynomial.X) * (1 + Z)) ^ a * (1 + Polynomial.X + Z) ^ b := by
          simp only [F, mul_pow]
        rw [h0, hXZ, add_comm (1 + Polynomial.X + Z) (Polynomial.X * Z), add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hma : m ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hexp : a - m + b = 2 * r - m := by omega
        have hZpow : (Polynomial.X * Z) ^ m =
            Polynomial.C (Polynomial.X ^ m) * Polynomial.X ^ m := by
          rw [mul_pow]
          simp [Z, mul_comm]
        have hCnat : (Nat.choose a m : Polynomial (Polynomial ℚ)) =
            Polynomial.C (Polynomial.C (Nat.choose a m : ℚ)) := by simp
        have hcomm : 1 + Polynomial.X + Z = Polynomial.X + (1 + Z) := by ring
        rw [hZpow, hCnat, hcomm, ← hexp, pow_add, Polynomial.C_mul]
        ring
      have hcoeff_shift (m : ℕ) (hm : m ≤ r) :
          (Polynomial.X ^ m * (Polynomial.X + (1 + Z)) ^ (2 * r - m)).coeff r =
            Polynomial.C (Nat.choose (2 * r - m) r : ℚ) * (1 + Polynomial.X) ^ r := by
        rw [Polynomial.coeff_X_pow_mul']
        simp only [hm, ↓reduceIte]
        rw [add_pow, finset_sum_coeff]
        rw [Finset.sum_eq_single (r - m)]
        · have hrm : r - m ≤ 2 * r - m := by omega
          have hsub : 2 * r - m - (r - m) = r := by omega
          have hchoose : Nat.choose (2 * r - m) (r - m) = Nat.choose (2 * r - m) r := by
            rw [← Nat.choose_symm hrm, hsub]
          have h1Z : (1 + Z) ^ r = Polynomial.C ((1 + Polynomial.X) ^ r) := by simp [Z]
          rw [hsub, hchoose, h1Z]
          have hCnat : (Nat.choose (2 * r - m) r : Polynomial (Polynomial ℚ)) =
              Polynomial.C (Polynomial.C (Nat.choose (2 * r - m) r : ℚ)) := by simp
          rw [hCnat, mul_assoc, ← Polynomial.C_mul, mul_comm, Polynomial.coeff_C_mul_X_pow]
          simp [mul_comm]
        · intro k _ hk
          have hpowC : (1 + Z) ^ (2 * r - m - k) =
              Polynomial.C ((1 + Polynomial.X) ^ (2 * r - m - k)) := by simp [Z]
          have hCnat : (Nat.choose (2 * r - m) k : Polynomial (Polynomial ℚ)) =
              Polynomial.C (Polynomial.C (Nat.choose (2 * r - m) k : ℚ)) := by simp
          rw [hpowC, hCnat, mul_assoc, ← Polynomial.C_mul, mul_comm, Polynomial.coeff_C_mul_X_pow]
          simp [Ne.symm hk]
        · intro hmem
          exfalso
          exact hmem (Finset.mem_range.mpr (by omega))
      rw [hF2, finset_sum_coeff]
      simp_rw [Polynomial.coeff_C_mul]
      rw [Finset.mul_sum]
      -- Again both `range (a + 1)` and `range (r + 1)` restrict to `range (min a r + 1)`.
      have hterm_le (m : ℕ) (hm : m ≤ r) :
          Polynomial.C (Nat.choose a m : ℚ) * Polynomial.X ^ m *
            (Polynomial.X ^ m * (Polynomial.X + (1 + Z)) ^ (2 * r - m)).coeff r =
          (1 + Polynomial.X) ^ r *
            (Polynomial.C ((Nat.choose a m : ℚ) * (Nat.choose (2 * r - m) r : ℚ)) *
              Polynomial.X ^ m) := by
        rw [hcoeff_shift m hm, Polynomial.C_mul]
        ring
      have hleft :
          ∑ m ∈ range (a + 1),
            Polynomial.C (Nat.choose a m : ℚ) * Polynomial.X ^ m *
              (Polynomial.X ^ m * (Polynomial.X + (1 + Z)) ^ (2 * r - m)).coeff r =
          ∑ m ∈ range (min a r + 1),
            Polynomial.C (Nat.choose a m : ℚ) * Polynomial.X ^ m *
              (Polynomial.X ^ m * (Polynomial.X + (1 + Z)) ^ (2 * r - m)).coeff r := by
        refine (Finset.sum_subset_zero_on_sdiff
          (by intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
          (fun m hm ↦ ?_) (fun _ _ ↦ rfl)).symm
        have h1 : m < a + 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hm).1
        have h2 : ¬ (m < min a r + 1) := by
          intro hc; exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_range.mpr hc)
        have hmr : ¬ (m ≤ r) := by omega
        rw [Polynomial.coeff_X_pow_mul']
        simp [hmr]
      rw [hleft]
      have hright :
          ∑ m ∈ range (r + 1),
            (1 + Polynomial.X) ^ r *
              (Polynomial.C ((Nat.choose a m : ℚ) * (Nat.choose (2 * r - m) r : ℚ)) *
                Polynomial.X ^ m) =
          ∑ m ∈ range (min a r + 1),
            (1 + Polynomial.X) ^ r *
              (Polynomial.C ((Nat.choose a m : ℚ) * (Nat.choose (2 * r - m) r : ℚ)) *
                Polynomial.X ^ m) := by
        refine (Finset.sum_subset_zero_on_sdiff
          (by intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
          (fun m hm ↦ ?_) (fun _ _ ↦ rfl)).symm
        have h1 : m < r + 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hm).1
        have h2 : ¬ (m < min a r + 1) := by
          intro hc; exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_range.mpr hc)
        have hma : a < m := by omega
        simp [Nat.choose_eq_zero_of_lt hma]
      rw [hright]
      refine Finset.sum_congr rfl fun m hm ↦ hterm_le m (by have := Finset.mem_range.mp hm; omega)
    -- Equate Way 1 and Way 2, lift to `PowerSeries ℚ`, multiply by `binomSeries (-r)`,
    -- and extract `coeff n`.
    have heq_poly :
        (1 + Polynomial.X) ^ a *
          ∑ k ∈ range (r + 1),
            Polynomial.C ((Nat.choose b k : ℚ) * (Nat.choose (2 * r - k) r : ℚ)) *
              Polynomial.X ^ k =
        (1 + Polynomial.X) ^ r *
          ∑ m ∈ range (r + 1),
            Polynomial.C ((Nat.choose a m : ℚ) * (Nat.choose (2 * r - m) r : ℚ)) *
              Polynomial.X ^ m :=
      hway1.symm.trans hway2
    have hpow_binom (m : ℕ) :
        (((1 + Polynomial.X : Polynomial ℚ) ^ m : Polynomial ℚ) : PowerSeries ℚ) =
          binomSeries (m : ℚ) := by
      induction m with
      | zero => simp [binomSeries_zero]
      | succ m ih =>
          rw [pow_succ, Polynomial.coe_mul, ih, Polynomial.coe_add, Polynomial.coe_one,
            Polynomial.coe_X, ← binomSeries_one, binomSeries_mul]
          congr 1
          push_cast
          ring
    have heq_ps :
        binomSeries ((a : ℚ) - (r : ℚ)) *
          ((∑ k ∈ range (r + 1),
            Polynomial.C ((Nat.choose b k : ℚ) * (Nat.choose (2 * r - k) r : ℚ)) *
              Polynomial.X ^ k : Polynomial ℚ) : PowerSeries ℚ) =
        ((∑ m ∈ range (r + 1),
            Polynomial.C ((Nat.choose a m : ℚ) * (Nat.choose (2 * r - m) r : ℚ)) *
              Polynomial.X ^ m : Polynomial ℚ) : PowerSeries ℚ) := by
      have hlift := congrArg (fun p : Polynomial ℚ ↦ binomSeries (-(r : ℚ)) * (p : PowerSeries ℚ))
        heq_poly
      simp only [Polynomial.coe_mul, ← mul_assoc] at hlift
      rw [hpow_binom a, hpow_binom r, binomSeries_mul, binomSeries_mul] at hlift
      have h1 : -(r : ℚ) + (a : ℚ) = (a : ℚ) - (r : ℚ) := by ring
      have h2 : -(r : ℚ) + (r : ℚ) = 0 := by ring
      rw [h1, h2, binomSeries_zero, one_mul] at hlift
      exact hlift
    have hcoeff := congrArg (PowerSeries.coeff n) heq_ps
    rw [PowerSeries.coeff_mul] at hcoeff
    -- Simplify RHS of `hcoeff`.
    have hRHS_coeff :
        PowerSeries.coeff n ((∑ m ∈ range (r + 1),
            Polynomial.C ((Nat.choose a m : ℚ) * (Nat.choose (2 * r - m) r : ℚ)) *
              Polynomial.X ^ m : Polynomial ℚ) : PowerSeries ℚ) =
        if n ≤ r then ratChoose (a : ℚ) n * (Nat.choose (2 * r - n) r : ℚ) else 0 := by
      rw [Polynomial.coeff_coe, finset_sum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq (range (r + 1)) n]
      by_cases hnr : n ≤ r
      · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hnr), hnr, ratChoose_natCast]
      · have hnot : n ∉ range (r + 1) := by
          intro hc; exact hnr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))
        simp [hnot, hnr]
    -- Simplify LHS of `hcoeff`.
    have hLHS_coeff :
        ∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 (binomSeries ((a : ℚ) - (r : ℚ))) *
            PowerSeries.coeff p.2 ((∑ k ∈ range (r + 1),
              Polynomial.C ((Nat.choose b k : ℚ) * (Nat.choose (2 * r - k) r : ℚ)) *
                Polynomial.X ^ k : Polynomial ℚ) : PowerSeries ℚ) =
        ∑ k ∈ range (r + 1),
          (if k ≤ n then
            ratChoose ((a : ℚ) - (r : ℚ)) (n - k) * ratChoose (b : ℚ) k *
              (Nat.choose (2 * r - k) r : ℚ)
           else 0) := by
      have hterm (k : ℕ) :
          PowerSeries.coeff k ((∑ j ∈ range (r + 1),
            Polynomial.C ((Nat.choose b j : ℚ) * (Nat.choose (2 * r - j) r : ℚ)) *
              Polynomial.X ^ j : Polynomial ℚ) : PowerSeries ℚ) =
          if k ≤ r then ratChoose (b : ℚ) k * (Nat.choose (2 * r - k) r : ℚ) else 0 := by
        rw [Polynomial.coeff_coe, finset_sum_coeff]
        simp_rw [Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq (range (r + 1)) k]
        by_cases hkr : k ≤ r
        · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hkr), hkr, ratChoose_natCast]
        · have hnot : k ∉ range (r + 1) := by
            intro hc; exact hkr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))
          simp [hnot, hkr]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (binomSeries ((a : ℚ) - (r : ℚ))) *
          PowerSeries.coeff j ((∑ m ∈ range (r + 1),
            Polynomial.C ((Nat.choose b m : ℚ) * (Nat.choose (2 * r - m) r : ℚ)) *
              Polynomial.X ^ m : Polynomial ℚ) : PowerSeries ℚ))]
      rw [← Finset.sum_range_reflect]
      have hrefl :
          ∑ j ∈ range (n + 1),
            PowerSeries.coeff (n + 1 - 1 - j) (binomSeries ((a : ℚ) - (r : ℚ))) *
              PowerSeries.coeff (n - (n + 1 - 1 - j)) ((∑ m ∈ range (r + 1),
                Polynomial.C ((Nat.choose b m : ℚ) * (Nat.choose (2 * r - m) r : ℚ)) *
                  Polynomial.X ^ m : Polynomial ℚ) : PowerSeries ℚ) =
          ∑ k ∈ range (n + 1),
            PowerSeries.coeff (n - k) (binomSeries ((a : ℚ) - (r : ℚ))) *
              PowerSeries.coeff k ((∑ j ∈ range (r + 1),
                Polynomial.C ((Nat.choose b j : ℚ) * (Nat.choose (2 * r - j) r : ℚ)) *
                  Polynomial.X ^ j : Polynomial ℚ) : PowerSeries ℚ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self hjn]
      rw [hrefl]
      -- Rewrite by restricting both sums to `range (min r n + 1)`.
      have h1 :
          ∑ k ∈ range (n + 1),
            PowerSeries.coeff (n - k) (binomSeries ((a : ℚ) - (r : ℚ))) *
              PowerSeries.coeff k ((∑ j ∈ range (r + 1),
                Polynomial.C ((Nat.choose b j : ℚ) * (Nat.choose (2 * r - j) r : ℚ)) *
                  Polynomial.X ^ j : Polynomial ℚ) : PowerSeries ℚ) =
          ∑ k ∈ range (min r n + 1),
            ratChoose ((a : ℚ) - (r : ℚ)) (n - k) * ratChoose (b : ℚ) k *
              (Nat.choose (2 * r - k) r : ℚ) := by
        refine (Finset.sum_subset_zero_on_sdiff
          (by intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
          (fun k hk ↦ ?_) (fun k hk ↦ ?_)).symm
        · have h1' : k < n + 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1
          have h2' : ¬ (k < min r n + 1) := by
            intro hc; exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_range.mpr hc)
          rw [hterm k]
          simp [show ¬ k ≤ r by omega]
        · have hkr : k ≤ r := by have := Finset.mem_range.mp hk; omega
          rw [coeff_binomSeries, hterm k]
          simp only [hkr, ↓reduceIte]
          ring
      have h2 :
          ∑ k ∈ range (r + 1),
            (if k ≤ n then
              ratChoose ((a : ℚ) - (r : ℚ)) (n - k) * ratChoose (b : ℚ) k *
                (Nat.choose (2 * r - k) r : ℚ)
             else 0) =
          ∑ k ∈ range (min r n + 1),
            ratChoose ((a : ℚ) - (r : ℚ)) (n - k) * ratChoose (b : ℚ) k *
              (Nat.choose (2 * r - k) r : ℚ) := by
        refine (Finset.sum_subset_zero_on_sdiff
          (by intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
          (fun k hk ↦ ?_) (fun k hk ↦ ?_)).symm
        · have h1' : k < r + 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1
          have h2' : ¬ (k < min r n + 1) := by
            intro hc; exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_range.mpr hc)
          simp [show ¬ k ≤ n by omega]
        · have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
          simp [hkn]
      exact h1.trans h2.symm
    rw [hLHS_coeff, hRHS_coeff] at hcoeff
    exact hcoeff
  -- Now view LHS - RHS as a polynomial `D ∈ ℚ[X]` of degree `≤ n ≤ 2r` with `2r + 1` roots!
  let lhsPoly : Polynomial ℚ :=
    ∑ k ∈ range (r + 1),
      if k ≤ n then
        polyChoose (n - k) *
          (polyChoose k).comp (Polynomial.C (r : ℚ) - Polynomial.X) *
          Polynomial.C (Nat.choose (2 * r - k) r : ℚ)
      else 0
  let rhsPoly : Polynomial ℚ :=
    if n ≤ r then
      (polyChoose n).comp (Polynomial.C (r : ℚ) + Polynomial.X) *
        Polynomial.C (Nat.choose (2 * r - n) r : ℚ)
    else 0
  let D : Polynomial ℚ := lhsPoly - rhsPoly
  have heval (x : ℚ) :
      D.eval x =
        (∑ k ∈ range (r + 1),
          (if k ≤ n then
            ratChoose x (n - k) * ratChoose ((r : ℚ) - x) k * (Nat.choose (2 * r - k) r : ℚ)
           else 0)) -
        (if n ≤ r then ratChoose ((r : ℚ) + x) n * (Nat.choose (2 * r - n) r : ℚ) else 0) := by
    simp only [D, lhsPoly, rhsPoly, eval_sub, eval_finset_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp [polyChoose_eval]
    · split_ifs <;> simp [polyChoose_eval]
  have hdeg_lhs : lhsPoly.natDegree ≤ n := by
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun k _ ↦ ?_⟩
    dsimp only [Function.comp_apply]
    split_ifs with hkn
    · have h1 : ((polyChoose k).comp (Polynomial.C (r : ℚ) - Polynomial.X)).natDegree ≤ k := by
        refine (natDegree_comp_le).trans ?_
        have hlin : (Polynomial.C (r : ℚ) - Polynomial.X).natDegree ≤ 1 := by
          refine (natDegree_sub_le _ _).trans ?_
          simp
        calc (polyChoose k).natDegree * (Polynomial.C (r : ℚ) - Polynomial.X).natDegree
            ≤ k * 1 := Nat.mul_le_mul (natDegree_polyChoose_le k) hlin
          _ = k := mul_one k
      have h2 : (polyChoose (n - k) *
          (polyChoose k).comp (Polynomial.C (r : ℚ) - Polynomial.X)).natDegree ≤ n := by
        refine (natDegree_mul_le).trans ?_
        have := Nat.add_le_add (natDegree_polyChoose_le (n - k)) h1
        omega
      exact (natDegree_mul_C_le _ _).trans h2
    · simp
  have hdeg_rhs : rhsPoly.natDegree ≤ n := by
    dsimp only [rhsPoly]
    split_ifs
    · refine (natDegree_mul_C_le _ _).trans ?_
      refine (natDegree_comp_le).trans ?_
      have hlin : (Polynomial.C (r : ℚ) + Polynomial.X).natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans ?_
        simp
      calc (polyChoose n).natDegree * (Polynomial.C (r : ℚ) + Polynomial.X).natDegree
          ≤ n * 1 := Nat.mul_le_mul (natDegree_polyChoose_le n) hlin
        _ = n := mul_one n
    · simp
  have hdeg_D : D.natDegree ≤ 2 * r :=
    ((natDegree_sub_le _ _).trans (max_le hdeg_lhs hdeg_rhs)).trans hn
  have hD_zero : D = 0 := by
    by_contra hne
    let pts : Finset ℚ := (range (2 * r + 1)).image (fun a : ℕ ↦ (a : ℚ) - (r : ℚ))
    have hcard : pts.card = 2 * r + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b hab ↦ by
        have : (a : ℚ) = (b : ℚ) := by linarith
        exact_mod_cast this)]
      exact Finset.card_range _
    have hsub : pts.val ⊆ D.roots := by
      intro x hx
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
      have ha' : a ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [heval]
      have hsub_cast : (r : ℚ) - ((a : ℚ) - (r : ℚ)) = ((2 * r - a : ℕ) : ℚ) := by
        rw [Nat.cast_sub ha']
        push_cast
        ring
      have hadd_cast : (r : ℚ) + ((a : ℚ) - (r : ℚ)) = (a : ℚ) := by ring
      rw [hsub_cast, hadd_cast]
      exact sub_eq_zero.mpr (hint a ha')
    have hle : pts.card ≤ D.roots.card :=
      Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
    have hbound := Polynomial.card_roots' D
    omega
  have h0 := congrArg (Polynomial.eval α) hD_zero
  rw [heval, eval_zero, sub_eq_zero] at h0
  exact h0

/-! ### Explicit integer Padé polynomials `padeP r, padeQ r ∈ ℤ[X]` -/

/-- Cleaner integer coefficient helper for `padeP`. -/
noncomputable def padePCoeff (r k : ℕ) : ℤ :=
  if hk : k ≤ r then
    (-1 : ℤ) ^ k * (exists_int_ratChoose_add_fifth r k hk).choose * (Nat.choose (2 * r - k) r : ℤ)
  else 0

/-- Cleaner integer coefficient helper for `padeQ`. -/
noncomputable def padeQCoeff (r k : ℕ) : ℤ :=
  if hk : k ≤ r then
    (-1 : ℤ) ^ k * (exists_int_ratChoose_sub_fifth r k hk).choose * (Nat.choose (2 * r - k) r : ℤ)
  else 0

lemma padePCoeff_of_not_le {r k : ℕ} (hk : ¬ k ≤ r) : padePCoeff r k = 0 := by
  simp only [padePCoeff, hk, ↓reduceDIte]

lemma padeQCoeff_of_not_le {r k : ℕ} (hk : ¬ k ≤ r) : padeQCoeff r k = 0 := by
  simp only [padeQCoeff, hk, ↓reduceDIte]

lemma padePCoeff_cast (r k : ℕ) (hk : k ≤ r) :
    (padePCoeff r k : ℚ) =
      (-1 : ℚ) ^ k * ((25 : ℚ) ^ r * ratChoose ((r : ℚ) + 1 / 5) k) *
        (Nat.choose (2 * r - k) r : ℚ) := by
  simp only [padePCoeff, hk, ↓reduceDIte, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]
  rw [← (exists_int_ratChoose_add_fifth r k hk).choose_spec]

lemma padeQCoeff_cast (r k : ℕ) (hk : k ≤ r) :
    (padeQCoeff r k : ℚ) =
      (-1 : ℚ) ^ k * ((25 : ℚ) ^ r * ratChoose ((r : ℚ) - 1 / 5) k) *
        (Nat.choose (2 * r - k) r : ℚ) := by
  simp only [padeQCoeff, hk, ↓reduceDIte, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]
  rw [← (exists_int_ratChoose_sub_fifth r k hk).choose_spec]

/-- Integer Padé numerator `p_r ∈ ℤ[X]` of degree `≤ r`. -/
noncomputable def padePolyP (r : ℕ) : Polynomial ℤ :=
  ∑ k ∈ range (r + 1), Polynomial.C (padePCoeff r k) * Polynomial.X ^ k

/-- Integer Padé denominator `q_r ∈ ℤ[X]` of degree `≤ r`. -/
noncomputable def padePolyQ (r : ℕ) : Polynomial ℤ :=
  ∑ k ∈ range (r + 1), Polynomial.C (padeQCoeff r k) * Polynomial.X ^ k

lemma coeff_padePolyP (r k : ℕ) : (padePolyP r).coeff k = padePCoeff r k := by
  rw [padePolyP, finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (range (r + 1)) k]
  by_cases hk : k ≤ r
  · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]
  · have hnot : k ∉ range (r + 1) := by
      intro hc; exact hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))
    simp [hnot, padePCoeff, hk]

lemma coeff_padePolyQ (r k : ℕ) : (padePolyQ r).coeff k = padeQCoeff r k := by
  rw [padePolyQ, finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (range (r + 1)) k]
  by_cases hk : k ≤ r
  · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]
  · have hnot : k ∉ range (r + 1) := by
      intro hc; exact hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))
    simp [hnot, padeQCoeff, hk]

lemma natDegree_padePolyP_le (r : ℕ) : (padePolyP r).natDegree ≤ r := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_padePolyP, padePCoeff]
  simp [show ¬ k ≤ r by omega]

lemma natDegree_padePolyQ_le (r : ℕ) : (padePolyQ r).natDegree ≤ r := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_padePolyQ, padeQCoeff]
  simp [show ¬ k ≤ r by omega]

/-- Truncation `S_N(z) = ∑_{m=0}^N choose(1/5, m) (-z)^m ∈ ℚ[X]`. -/
noncomputable def truncFifth (N : ℕ) : Polynomial ℚ :=
  ∑ m ∈ range (N + 1), Polynomial.C ((-1 : ℚ) ^ m * ratChoose (1 / 5 : ℚ) m) * Polynomial.X ^ m

lemma coeff_truncFifth (N m : ℕ) :
    (truncFifth N).coeff m = if m ≤ N then (-1 : ℚ) ^ m * ratChoose (1 / 5 : ℚ) m else 0 := by
  rw [truncFifth, finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (range (N + 1)) m]
  by_cases hm : m ≤ N
  · simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hm), hm]
  · have hnot : m ∉ range (N + 1) := by
      intro hc; exact hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))
    simp [hnot, hm]

lemma natDegree_truncFifth_le (N : ℕ) : (truncFifth N).natDegree ≤ N := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_truncFifth]
  simp [show ¬ m ≤ N by omega]

/-- Padé vanishing: `p_r(z) - S_{2r}(z) * q_r(z)` has zero coefficients in degrees `0, ..., 2r`. -/
lemma coeff_pade_sub_truncFifth_mul_eq_zero (r n : ℕ) (hn : n ≤ 2 * r) :
    ((padePolyP r).map (Int.castRingHom ℚ) -
      truncFifth (2 * r) * (padePolyQ r).map (Int.castRingHom ℚ)).coeff n = 0 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_map, coeff_padePolyP, Polynomial.coeff_mul]
  have hQ : ∀ k, ((padePolyQ r).map (Int.castRingHom ℚ)).coeff k = (padeQCoeff r k : ℚ) := by
    intro k; simp [Polynomial.coeff_map, coeff_padePolyQ]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (truncFifth (2 * r)).coeff i *
      ((padePolyQ r).map (Int.castRingHom ℚ)).coeff j)]
  rw [← Finset.sum_range_reflect]
  have hrefl :
      ∑ j ∈ range (n + 1),
        (truncFifth (2 * r)).coeff (n + 1 - 1 - j) *
          ((padePolyQ r).map (Int.castRingHom ℚ)).coeff (n - (n + 1 - 1 - j)) =
      ∑ k ∈ range (n + 1),
        (truncFifth (2 * r)).coeff (n - k) *
          ((padePolyQ r).map (Int.castRingHom ℚ)).coeff k := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self hjn]
  rw [hrefl]
  have hsum_eq :
      ∑ k ∈ range (n + 1),
        (truncFifth (2 * r)).coeff (n - k) *
          ((padePolyQ r).map (Int.castRingHom ℚ)).coeff k =
      (-1 : ℚ) ^ n * (25 : ℚ) ^ r *
        ∑ k ∈ range (r + 1),
          (if k ≤ n then
            ratChoose (1 / 5 : ℚ) (n - k) * ratChoose ((r : ℚ) - 1 / 5) k *
              (Nat.choose (2 * r - k) r : ℚ)
           else 0) := by
    rw [Finset.mul_sum]
    have h1 :
        ∑ k ∈ range (n + 1),
          (truncFifth (2 * r)).coeff (n - k) *
            ((padePolyQ r).map (Int.castRingHom ℚ)).coeff k =
        ∑ k ∈ range (min r n + 1),
          (-1 : ℚ) ^ n * (25 : ℚ) ^ r *
            (ratChoose (1 / 5 : ℚ) (n - k) * ratChoose ((r : ℚ) - 1 / 5) k *
              (Nat.choose (2 * r - k) r : ℚ)) := by
      refine (Finset.sum_subset_zero_on_sdiff
        (by intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
        (fun k hk ↦ ?_) (fun k hk ↦ ?_)).symm
      · have h1' : k < n + 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1
        have h2' : ¬ (k < min r n + 1) := by
          intro hc; exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_range.mpr hc)
        rw [hQ, padeQCoeff]
        simp [show ¬ k ≤ r by omega]
      · have hkr : k ≤ r := by have := Finset.mem_range.mp hk; omega
        have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
        have hnk : n - k ≤ 2 * r := by omega
        rw [coeff_truncFifth, hQ, padeQCoeff_cast r k hkr]
        simp only [hnk, ↓reduceIte]
        have hpow : (-1 : ℚ) ^ n = (-1 : ℚ) ^ (n - k) * (-1 : ℚ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkn]
        rw [hpow]
        ring
    have h2 :
        ∑ k ∈ range (r + 1),
          (-1 : ℚ) ^ n * (25 : ℚ) ^ r *
            (if k ≤ n then
              ratChoose (1 / 5 : ℚ) (n - k) * ratChoose ((r : ℚ) - 1 / 5) k *
                (Nat.choose (2 * r - k) r : ℚ)
             else 0) =
        ∑ k ∈ range (min r n + 1),
          (-1 : ℚ) ^ n * (25 : ℚ) ^ r *
            (ratChoose (1 / 5 : ℚ) (n - k) * ratChoose ((r : ℚ) - 1 / 5) k *
              (Nat.choose (2 * r - k) r : ℚ)) := by
      refine (Finset.sum_subset_zero_on_sdiff
        (by intro x hx; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
        (fun k hk ↦ ?_) (fun k hk ↦ ?_)).symm
      · have h1' : k < r + 1 := Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1
        have h2' : ¬ (k < min r n + 1) := by
          intro hc; exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_range.mpr hc)
        simp [show ¬ k ≤ n by omega]
      · have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
        simp [hkn]
    exact h1.trans h2.symm
  rw [hsum_eq, pade_binom_identity (1 / 5 : ℚ) r n hn]
  by_cases hnr : n ≤ r
  · simp only [eq_intCast, hnr, ↓reduceIte, padePCoeff_cast r n hnr]
    ring
  · simp only [eq_intCast, hnr, ↓reduceIte, padePCoeff, ↓reduceDIte, Int.cast_zero, mul_zero,
      sub_self]

/-! ### Nonvanishing Wronskian `p_r(z) q_{r+1}(z) - p_{r+1}(z) q_r(z) ≠ 0` -/

/-- The Wronskian `p_r q_{r+1} - p_{r+1} q_r ∈ ℤ[X]` is a nonzero multiple of `X^{2r+1}`. -/
lemma pade_wronskian_eq_monomial (r : ℕ) :
    ∃ c : ℤ, c ≠ 0 ∧
      padePolyP r * padePolyQ (r + 1) - padePolyP (r + 1) * padePolyQ r =
        Polynomial.C c * Polynomial.X ^ (2 * r + 1) := by
  let W : Polynomial ℤ := padePolyP r * padePolyQ (r + 1) - padePolyP (r + 1) * padePolyQ r
  have hdeg : W.natDegree ≤ 2 * r + 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have := Nat.add_le_add (natDegree_padePolyP_le r) (natDegree_padePolyQ_le (r + 1))
      omega
    · refine natDegree_mul_le.trans ?_
      have := Nat.add_le_add (natDegree_padePolyP_le (r + 1)) (natDegree_padePolyQ_le r)
      omega
  have hlow : ∀ n ≤ 2 * r, W.coeff n = 0 := by
    intro n hn
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_zero, ← eq_intCast (Int.castRingHom ℚ), ← Polynomial.coeff_map]
    let P1 := (padePolyP r).map (Int.castRingHom ℚ)
    let Q1 := (padePolyQ r).map (Int.castRingHom ℚ)
    let P2 := (padePolyP (r + 1)).map (Int.castRingHom ℚ)
    let Q2 := (padePolyQ (r + 1)).map (Int.castRingHom ℚ)
    let S := truncFifth (2 * r + 2)
    have hWmap : W.map (Int.castRingHom ℚ) = (P1 - S * Q1) * Q2 - (P2 - S * Q2) * Q1 := by
      simp only [W, P1, Q1, P2, Q2, Polynomial.map_sub, Polynomial.map_mul]
      ring
    rw [hWmap, Polynomial.coeff_sub]
    have hrem1 : ∀ m ≤ 2 * r, (P1 - S * Q1).coeff m = 0 := by
      intro m hm
      have hdiff : (P1 - S * Q1).coeff m =
          (P1 - truncFifth (2 * r) * Q1).coeff m := by
        simp only [Polynomial.coeff_sub, Polynomial.coeff_mul]
        congr 1
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp1 : p.1 ≤ 2 * r := by have := Finset.mem_antidiagonal.mp hp; omega
        have hp1' : p.1 ≤ 2 * r + 2 := by omega
        rw [coeff_truncFifth, coeff_truncFifth]
        simp only [hp1, hp1', ↓reduceIte]
      rw [hdiff]
      exact coeff_pade_sub_truncFifth_mul_eq_zero r m hm
    have hrem2 : ∀ m ≤ 2 * r + 2, (P2 - S * Q2).coeff m = 0 := by
      intro m hm
      simpa [P2, Q2, S, show 2 * (r + 1) = 2 * r + 2 by omega] using
        coeff_pade_sub_truncFifth_mul_eq_zero (r + 1) m (by omega)
    have h1 : ((P1 - S * Q1) * Q2).coeff n = 0 := by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp1 : p.1 ≤ 2 * r := by have := Finset.mem_antidiagonal.mp hp; omega
      rw [hrem1 p.1 hp1, zero_mul]
    have h2 : ((P2 - S * Q2) * Q1).coeff n = 0 := by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp1 : p.1 ≤ 2 * r + 2 := by have := Finset.mem_antidiagonal.mp hp; omega
      rw [hrem2 p.1 hp1, zero_mul]
    rw [h1, h2, sub_self]
  have htop : (W.coeff (2 * r + 1) : ℚ) ≠ 0 := by
    have hmul1 : (padePolyP r * padePolyQ (r + 1)).coeff (2 * r + 1) =
        padePCoeff r r * padeQCoeff (r + 1) (r + 1) := by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (r, r + 1)]
      · rw [coeff_padePolyP, coeff_padePolyQ]
      · intro p hp hne
        have hadd : p.1 + p.2 = 2 * r + 1 := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 ≤ r
        · have hp2 : ¬ (p.2 ≤ r + 1) := by
            have : p.1 ≠ r ∨ p.2 ≠ r + 1 := by
              by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
            omega
          rw [coeff_padePolyQ, padeQCoeff]
          simp [hp2]
        · rw [coeff_padePolyP, padePCoeff]
          simp [hp1]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_antidiagonal.mpr (by omega))
    have hmul2 : (padePolyP (r + 1) * padePolyQ r).coeff (2 * r + 1) =
        padePCoeff (r + 1) (r + 1) * padeQCoeff r r := by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (r + 1, r)]
      · rw [coeff_padePolyP, coeff_padePolyQ]
      · intro p hp hne
        have hadd : p.1 + p.2 = 2 * r + 1 := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 ≤ r + 1
        · have hp2 : ¬ (p.2 ≤ r) := by
            have : p.1 ≠ r + 1 ∨ p.2 ≠ r := by
              by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
            omega
          rw [coeff_padePolyQ, padeQCoeff]
          simp [hp2]
        · rw [coeff_padePolyP, padePCoeff]
          simp [hp1]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_antidiagonal.mpr (by omega))
    have hWtop : (W.coeff (2 * r + 1) : ℚ) =
        (padePCoeff r r : ℚ) * (padeQCoeff (r + 1) (r + 1) : ℚ) -
        (padePCoeff (r + 1) (r + 1) : ℚ) * (padeQCoeff r r : ℚ) := by
      simp only [W, Polynomial.coeff_sub, hmul1, hmul2, Int.cast_sub, Int.cast_mul]
    rw [hWtop, padePCoeff_cast r r le_rfl, padeQCoeff_cast (r + 1) (r + 1) le_rfl,
      padePCoeff_cast (r + 1) (r + 1) le_rfl, padeQCoeff_cast r r le_rfl]
    -- Simplify `choose(2r - r, r) = 1` and `choose(2(r+1) - (r+1), r+1) = 1`.
    have hc1 : Nat.choose (2 * r - r) r = 1 := by
      rw [show 2 * r - r = r by omega, Nat.choose_self]
    have hc2 : Nat.choose (2 * (r + 1) - (r + 1)) (r + 1) = 1 := by
      rw [show 2 * (r + 1) - (r + 1) = r + 1 by omega, Nat.choose_self]
    rw [hc1, hc2]
    -- Express `ratChoose (r + 1 ± 1/5) (r + 1)` in terms of `ratChoose (r ± 1/5) r`.
    have hstep_plus : ∀ m : ℕ, ∀ α : ℚ,
        ratChoose ((m : ℚ) + 1 + α) (m + 1) =
          ((m : ℚ) + 1 + α) / (m + 1 : ℚ) * ratChoose ((m : ℚ) + α) m := by
      intro m
      induction m with
      | zero => intro α; simp [ratChoose]
      | succ m ih =>
          intro α
          rw [ratChoose_succ ((m + 1 : ℕ) + 1 + α) (m + 1),
            ratChoose_succ ((m + 1 : ℕ) + α) m]
          have hshift1 : ((m + 1 : ℕ) : ℚ) + 1 + α = (m : ℚ) + 1 + (α + 1) := by push_cast; ring
          have hshift2 : ((m + 1 : ℕ) : ℚ) + α = (m : ℚ) + (α + 1) := by push_cast; ring
          rw [hshift1, hshift2, ih (α + 1)]
          have h1 : (m : ℚ) + 1 ≠ 0 := by positivity
          have h2 : (m : ℚ) + 1 + 1 ≠ 0 := by positivity
          push_cast
          field_simp [h1, h2]
          ring
    have hp1 := hstep_plus r (1 / 5 : ℚ)
    have hm1 := hstep_plus r (-1 / 5 : ℚ)
    have hr1 : ((r + 1 : ℕ) : ℚ) + 1 / 5 = (r : ℚ) + 1 + 1 / 5 := by push_cast; ring
    have hr2 : ((r + 1 : ℕ) : ℚ) - 1 / 5 = (r : ℚ) + 1 + (-1 / 5 : ℚ) := by push_cast; ring
    have hr3 : (r : ℚ) - 1 / 5 = (r : ℚ) + (-1 / 5 : ℚ) := by ring
    rw [hr1, hr2, hp1, hm1, ← hr3]
    have hne_plus : ratChoose ((r : ℚ) + 1 / 5) r ≠ 0 := by
      have hne_gen : ∀ m : ℕ, ratChoose ((r : ℚ) + 1 / 5) m ≠ 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [ratChoose_succ]
            refine div_ne_zero (mul_ne_zero ih ?_) (by positivity)
            intro heq
            have h5 : (5 : ℚ) * ((r : ℚ) - (m : ℚ)) = -1 := by linarith
            have h5z : (((5 : ℤ) * ((r : ℤ) - (m : ℤ)) : ℤ) : ℚ) = ((-1 : ℤ) : ℚ) := by
              push_cast; linarith
            have hint' : (5 : ℤ) * ((r : ℤ) - (m : ℤ)) = -1 := Int.cast_injective h5z
            omega
      exact hne_gen r
    have hne_minus : ratChoose ((r : ℚ) - 1 / 5) r ≠ 0 := by
      have hne_gen : ∀ m : ℕ, ratChoose ((r : ℚ) - 1 / 5) m ≠ 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [ratChoose_succ]
            refine div_ne_zero (mul_ne_zero ih ?_) (by positivity)
            intro heq
            have h5 : (5 : ℚ) * ((r : ℚ) - (m : ℚ)) = 1 := by linarith
            have h5z : (((5 : ℤ) * ((r : ℤ) - (m : ℤ)) : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
              push_cast; linarith
            have hint' : (5 : ℤ) * ((r : ℤ) - (m : ℤ)) = 1 := Int.cast_injective h5z
            omega
      exact hne_gen r
    have hfactor :
        (-1 : ℚ) ^ r * ((25 : ℚ) ^ r * ratChoose ((r : ℚ) + 1 / 5) r) * (1 : ℕ) *
          ((-1 : ℚ) ^ (r + 1) *
            ((25 : ℚ) ^ (r + 1) * (((r : ℚ) + 1 + -1 / 5) / ((r : ℚ) + 1) *
              ratChoose ((r : ℚ) - 1 / 5) r)) * (1 : ℕ)) -
        (-1 : ℚ) ^ (r + 1) *
          ((25 : ℚ) ^ (r + 1) * (((r : ℚ) + 1 + 1 / 5) / ((r : ℚ) + 1) *
            ratChoose ((r : ℚ) + 1 / 5) r)) * (1 : ℕ) *
          ((-1 : ℚ) ^ r * ((25 : ℚ) ^ r * ratChoose ((r : ℚ) - 1 / 5) r) * (1 : ℕ)) =
        (-1 : ℚ) ^ (2 * r + 1) * (25 : ℚ) ^ (2 * r + 1) *
          ratChoose ((r : ℚ) + 1 / 5) r * ratChoose ((r : ℚ) - 1 / 5) r *
          (-2 / (5 * ((r : ℚ) + 1))) := by
      have hp_neg : (-1 : ℚ) ^ r * (-1 : ℚ) ^ (r + 1) = (-1 : ℚ) ^ (2 * r + 1) := by
        rw [← pow_add]; congr 1; omega
      have hp_25 : (25 : ℚ) ^ r * (25 : ℚ) ^ (r + 1) = (25 : ℚ) ^ (2 * r + 1) := by
        rw [← pow_add]; congr 1; omega
      have hrpos : (r : ℚ) + 1 ≠ 0 := by positivity
      rw [← hp_neg, ← hp_25]
      field_simp [hrpos]
      ring
    rw [hfactor]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) hne_plus) hne_minus) ?_
    · exact pow_ne_zero _ (by norm_num)
    · exact pow_ne_zero _ (by norm_num)
    · exact div_ne_zero (by norm_num) (by positivity)
  refine ⟨W.coeff (2 * r + 1), fun h0 ↦ htop (by simp [h0]), ?_⟩
  change W = Polynomial.C (W.coeff (2 * r + 1)) * Polynomial.X ^ (2 * r + 1)
  ext k
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k = 2 * r + 1
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    by_cases hlt : k ≤ 2 * r
    · exact hlow k hlt
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- For any nonzero `z` in a characteristic-`0` field `K`, at least one of the `r`-th and `(r+1)`-th
Padé linear forms `a * p_r(z) - b * q_r(z)` is nonzero whenever `(a, b) ≠ (0, 0)`. -/
lemma pade_wronskian_ne_zero {K : Type*} [Field K] [CharZero K] (r : ℕ) {z : K} (hz : z ≠ 0) :
    Polynomial.aeval z (padePolyP r) * Polynomial.aeval z (padePolyQ (r + 1)) -
      Polynomial.aeval z (padePolyP (r + 1)) * Polynomial.aeval z (padePolyQ r) ≠ 0 := by
  obtain ⟨c, hc, hW⟩ := pade_wronskian_eq_monomial r
  have h := congrArg (Polynomial.aeval z) hW
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_X] at h
  rw [Polynomial.aeval_C, eq_intCast] at h
  rw [h]
  exact mul_ne_zero (Int.cast_ne_zero.mpr hc) (pow_ne_zero _ hz)


end PadeApprox
