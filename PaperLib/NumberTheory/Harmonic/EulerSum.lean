module

public import PaperLib.NumberTheory.Harmonic.HurwitzDoubleSum
public import PaperLib.NumberTheory.Harmonic.LinearEulerSum

/-!
# Odd-Weight Zeta Evaluations of Classical Linear Euler Sums

Building on `PaperLib.NumberTheory.Harmonic.LinearEulerSum` and
`PaperLib.NumberTheory.Harmonic.HurwitzDoubleSum`, this module establishes parity-filtering and
reverse hockey-stick binomial identities, proves the specialization bridge
$W_{j+1,r+1}(a, b) = S_{a,b} - \mathrm{Re}\,\zeta(a + b)$ together with weight-$4$ evaluations
$S_{2,2}$ and $S_{1,3}$, proves Euler's formula for $S_{1,2q}$ ($q \ge 1$) in both full and paired
even-odd forms, proves the Borwein–Borwein–Girgensohn closed-form evaluation theorem for $S_{p,q}$
at every odd weight $p + q$ ($p \ge 1$, $q \ge 2$), and derives explicit rational zeta evaluations
through weight $9$, following.

## Main declarations

- `Harmonic.sum_Icc_even_add_odd`, `Harmonic.sum_Icc_one_add_neg_one_pow_mul`,
  `Harmonic.sum_Icc_choose_sub_eq_choose`: parity filtering and reverse hockey-stick binomial
  identities
- `Harmonic.hurwitzDoubleSum_nat_add_one`, `Harmonic.linearEulerSum_two_two`,
  `Harmonic.linearEulerSum_one_three`: natural-sequence bridge from `Harmonic.hurwitzDoubleSum` to
  `Harmonic.linearEulerSum` and weight-$4$ evaluations
- `Harmonic.linearEulerSum_one_two_mul`, `Harmonic.linearEulerSum_one_two_mul_even_odd`: Euler's
  formula for $S_{1,2q}$
- `Harmonic.linearEulerSum_odd_weight`: Borwein–Borwein–Girgensohn odd-weight evaluation theorem
  for $S_{p,q}$
- `Harmonic.linearEulerSum_one_two`, `Harmonic.linearEulerSum_one_four`,
  `Harmonic.linearEulerSum_two_three`, `Harmonic.linearEulerSum_three_two`,
  `Harmonic.linearEulerSum_one_six`, `Harmonic.linearEulerSum_two_five`,
  `Harmonic.linearEulerSum_three_four`, `Harmonic.linearEulerSum_four_three`,
  `Harmonic.linearEulerSum_five_two`, `Harmonic.linearEulerSum_one_eight`: explicit odd-weight
  classical linear Euler sum evaluations
-/

@[expose] public section

namespace Harmonic

open Finset

/-! ### Parity Filtering and Hockey-Stick Identities -/

/-- Parity decomposition of a finite sum over $\{2, \dots, 2K - 1\}$ into even indices $2k$ and
odd indices $2k + 1$ for $1 \le k \le K - 1$. -/
theorem sum_Icc_even_add_odd {M : Type*} [AddCommMonoid M] (K : ℕ) (g : ℕ → M) :
    (∑ d ∈ Icc 2 (2 * K - 1), g d) =
      (∑ k ∈ Icc 1 (K - 1), g (2 * k)) + ∑ k ∈ Icc 1 (K - 1), g (2 * k + 1) := by
  rcases K with _ | K
  · simp
  · induction K with
    | zero => simp
    | succ K ih =>
      have hlhs : Icc 2 (2 * (K + 2) - 1) =
          insert (2 * (K + 1) + 1) (insert (2 * (K + 1)) (Icc 2 (2 * (K + 1) - 1))) := by
        ext d; simp only [mem_Icc, mem_insert]; omega
      have hrhs : Icc 1 (K + 2 - 1) = insert (K + 1) (Icc 1 (K + 1 - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hlhs, sum_insert (by simp), sum_insert (by simp), ih,
        hrhs, sum_insert (by simp), sum_insert (by simp)]
      abel

/-- Filtering $\{2, \dots, 2K - 1\}$ by the even-parity weight $1 + (-1)^d$ extracts twice the
sum over even indices $2k$ for $1 \le k \le K - 1$. -/
theorem sum_Icc_one_add_neg_one_pow_mul (K : ℕ) (g : ℕ → ℝ) :
    (∑ d ∈ Icc 2 (2 * K - 1), (1 + (-1 : ℝ) ^ d) * g d) =
      2 * ∑ k ∈ Icc 1 (K - 1), g (2 * k) := by
  rw [sum_Icc_even_add_odd, mul_sum]
  have hev : (∑ k ∈ Icc 1 (K - 1), (1 + (-1 : ℝ) ^ (2 * k)) * g (2 * k)) =
      ∑ k ∈ Icc 1 (K - 1), 2 * g (2 * k) :=
    sum_congr rfl fun k _ ↦ by rw [pow_mul]; norm_num
  have hod : (∑ k ∈ Icc 1 (K - 1), (1 + (-1 : ℝ) ^ (2 * k + 1)) * g (2 * k + 1)) = 0 :=
    sum_eq_zero fun k _ ↦ by rw [pow_succ, pow_mul]; norm_num
  rw [hev, hod, add_zero]

/-- Reverse-index hockey-stick binomial identity: for $p \ge 1$ and $q \in \mathbb{N}$,
$\sum_{d=1}^q \binom{p + q - 1 - d}{p - 1} = \binom{p + q - 1}{p}$. -/
theorem sum_Icc_choose_sub_eq_choose {p q : ℕ} (hp : 1 ≤ p) :
    (∑ d ∈ Icc 1 q, (p + q - 1 - d).choose (p - 1)) = (p + q - 1).choose p := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hrange : ∀ m : ℕ, (∑ j ∈ range m, (p' + j).choose p') = (p' + m).choose (p' + 1) := by
    intro m; induction m with
    | zero =>
      simp only [range_zero, sum_empty, add_zero]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    | succ m ih =>
      have hpm : p' + (m + 1) = (p' + m) + 1 := by omega
      rw [sum_range_succ, ih, hpm, Nat.choose_succ_succ (p' + m) p']
      simp only [Nat.succ_eq_add_one]; omega
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · simp only [Nat.add_sub_cancel]
    have hpq : p' + 1 + q - 1 = p' + q := by omega
    rw [hpq, ← hrange q]
    refine sum_bij (fun d _ ↦ q - d)
      (fun d hd ↦ by rw [mem_Icc] at hd; rw [mem_range]; omega)
      (fun d₁ hd₁ d₂ hd₂ heq ↦ by rw [mem_Icc] at hd₁ hd₂; omega)
      (fun j hj ↦ by
        rw [mem_range] at hj
        exact ⟨q - j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun d hd ↦ by rw [mem_Icc] at hd; congr 1; omega

/-! ### Hurwitz–Euler Bridge and Weight-Four Evaluations -/

/-- Bridge from `Harmonic.hurwitzDoubleSum` on $(j + 1, r + 1)$ to `Harmonic.linearEulerSum`: for
$a \ge 1$ and $b \ge 2$, $W_{j+1,r+1}(a, b) = S_{a,b} - \mathrm{Re}\,\zeta(a + b)$. -/
theorem hurwitzDoubleSum_nat_add_one {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    hurwitzDoubleSum (fun j ↦ (j : ℝ) + 1) (fun r ↦ (r : ℝ) + 1) a b =
      linearEulerSum a b - (riemannZeta (((a + b : ℕ) : ℂ))).re := by
  let u : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 1) ^ a
  let v : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ b
  have hcast_jr : ∀ j r : ℕ, u j * v (j + r + 1) =
      1 / (((j : ℝ) + 1) ^ a * (((j : ℝ) + 1) + ((r : ℝ) + 1)) ^ b) := fun j r ↦ by
    dsimp [u, v]
    have hc : ((j + r + 1 : ℕ) : ℝ) + 1 = ((j : ℝ) + 1) + ((r : ℝ) + 1) := by push_cast; ring
    rw [hc, one_div_mul_one_div]
  have hsum_u : ∀ k : ℕ, (∑ j ∈ range k, u j) * v k =
      genHarmonic k (a : ℝ) / ((k : ℝ) + 1) ^ b := fun k ↦ by
    dsimp [u, v]; rw [genHarmonic_eq_sum_range, one_div, div_eq_mul_inv]
    congr 1; refine sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
  have hshift : ∀ j : ℕ, Summable (fun r : ℕ ↦ u j * v (j + r + 1)) := fun j ↦
    (summable_hurwitzDoubleSum_right (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) ha hb j).congr
      fun r ↦ (hcast_jr j r).symm
  have hk_sum : Summable (fun k : ℕ ↦ (∑ j ∈ range k, u j) * v k) := by
    simp_rw [hsum_u]; exact summable_genHarmonic_sub_one_div_pow ha hb
  rw [hurwitzDoubleSum_def]; simp_rw [← hcast_jr]
  rw [tsum_mul_shift_succ_eq_tsum_sum_range
    (fun j ↦ by dsimp [u]; positivity) (fun k ↦ by dsimp [v]; positivity) hshift hk_sum]
  simp_rw [hsum_u]; exact tsum_genHarmonic_sub_one_div_pow ha hb

/-- Telescoping inner sum for $(j + 1, r + 1)$: for every $r \in \mathbb{N}$,
$\sum_{j=0}^\infty \bigl(\frac{1}{j + 1} - \frac{1}{(j + 1) + (r + 1)}\bigr) = H_{r+1,1}$. -/
theorem hasSum_one_div_nat_add_one_sub_add (r : ℕ) :
    HasSum (fun j : ℕ ↦ 1 / ((j : ℝ) + 1) - 1 / (((j : ℝ) + 1) + ((r : ℝ) + 1)))
      (genHarmonic (r + 1) 1) := by
  have hr : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h := (hasSum_one_div_nat_add_one_mul_add (m := r + 1) (by omega)).mul_left
    ((r + 1 : ℕ) : ℝ)
  rw [mul_div_cancel₀ _ hr] at h
  refine h.congr_fun fun j ↦ ?_
  have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
  rw [hcast]; field_simp; ring

/-- Weight-$4$ diagonal evaluation $S_{2,2} = \frac{7}{4}\,\mathrm{Re}\,\zeta(4)$. -/
theorem linearEulerSum_two_two : linearEulerSum 2 2 = 7 / 4 * (riemannZeta 4).re := by
  have h := linearEulerSum_diag (n := 2) (by omega)
  norm_num at h; rw [h, riemannZeta_two_re_sq]; ring

/-- Weight-$4$ evaluation $S_{1,3} = \frac{5}{4}\,\mathrm{Re}\,\zeta(4)$. -/
theorem linearEulerSum_one_three : linearEulerSum 1 3 = 5 / 4 * (riemannZeta 4).re := by
  have hQ := tsum_inv_pow_mul_tsum_inv_pow_eq
    (x := fun j : ℕ ↦ (j : ℝ) + 1) (y := fun r : ℕ ↦ (r : ℝ) + 1)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (a := 2) (b := 2) (by omega) (by omega)
  have hIcc : Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [tsum_one_div_nat_add_one_pow (n := 2) (by omega), hIcc] at hQ
  simp only [sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), sum_singleton] at hQ
  norm_num at hQ
  have hw13 := hurwitzDoubleSum_nat_add_one (a := 1) (b := 3) (by omega) (by omega)
  have hw22 := hurwitzDoubleSum_nat_add_one (a := 2) (b := 2) (by omega) (by omega)
  norm_num at hw13 hw22
  rw [hw13, hw22, linearEulerSum_two_two] at hQ
  linarith [riemannZeta_two_re_sq]

/-! ### Euler's Formula and Borwein–Borwein–Girgensohn Odd-Weight Theorem -/

/-- Euler's formula for classical linear Euler sums $S_{1,2q}$ ($q \ge 1$):
$S_{1,2q} = (q + 1)\,\mathrm{Re}\,\zeta(2q + 1) -
\frac{1}{2}\sum_{d=2}^{2q-1} \mathrm{Re}\,\zeta(d)\,\mathrm{Re}\,\zeta(2q + 1 - d)$. -/
theorem linearEulerSum_one_two_mul {q : ℕ} (hq : 1 ≤ q) :
    linearEulerSum 1 (2 * q) =
      ((q : ℝ) + 1) * (riemannZeta (((2 * q + 1 : ℕ) : ℂ))).re -
        1 / 2 * ∑ d ∈ Icc 2 (2 * q - 1),
          (riemannZeta (d : ℂ)).re * (riemannZeta (((2 * q + 1 - d : ℕ) : ℂ))).re := by
  have h12q : 1 + 2 * q - 1 = 2 * q := by omega
  have hP := hurwitzDoubleSum_eq_head_add_sum
    (x := fun j : ℕ ↦ (j : ℝ) + 1) (y := fun r : ℕ ↦ (r : ℝ) + 1)
    (g := fun r ↦ genHarmonic (r + 1) 1) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (a := 1) (b := 2 * q) le_rfl (by omega) hasSum_one_div_nat_add_one_sub_add
    (by simpa [h12q] using summable_linearEulerSum le_rfl (m := 2 * q) (by omega))
  have h1 : 1 + 2 * q - 2 = 2 * q - 1 := by omega
  have hIcc1 : Icc 2 1 = (∅ : Finset ℕ) := by decide
  rw [h1, h12q, Nat.choose_self, hIcc1] at hP
  simp only [Nat.sub_self, pow_zero, Nat.cast_one, one_mul, sum_empty, add_zero, pow_one,
    neg_one_mul, Nat.choose_zero_right] at hP
  have hlin1 : (∑' r : ℕ, genHarmonic (r + 1) 1 / ((r : ℝ) + 1) ^ (2 * q)) =
      linearEulerSum 1 (2 * q) := by rw [linearEulerSum_def]; push_cast; rfl
  have hw_lhs : hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1) 1 (2 * q) =
      linearEulerSum 1 (2 * q) - (riemannZeta (((2 * q + 1 : ℕ) : ℂ))).re := by
    simpa [Nat.add_comm] using hurwitzDoubleSum_nat_add_one (a := 1) (b := 2 * q) le_rfl (by omega)
  have hsplit : Icc 2 (2 * q) = insert (2 * q) (Icc 2 (2 * q - 1)) := by
    ext d; simp only [mem_Icc, mem_insert]; omega
  have htop : 1 + 2 * q - 2 * q = 1 := by omega
  rw [hlin1, hsplit, sum_insert (by rw [mem_Icc]; omega), htop, hw_lhs] at hP
  have hrev : (∑ d ∈ Icc 2 (2 * q - 1),
      hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1) (1 + 2 * q - d) d) =
      ∑ d ∈ Icc 2 (2 * q - 1),
        hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1)
          d (1 + 2 * q - d) := by
    refine sum_bij (fun d _ ↦ 1 + 2 * q - d)
      (fun d hd ↦ by rw [mem_Icc] at hd ⊢; omega)
      (fun d₁ hd₁ d₂ hd₂ heq ↦ by rw [mem_Icc] at hd₁ hd₂; omega)
      (fun d hd ↦ ⟨1 + 2 * q - d, mem_Icc.mpr ⟨by rw [mem_Icc] at hd; omega,
        by rw [mem_Icc] at hd; omega⟩, by rw [mem_Icc] at hd; omega⟩)
      fun d hd ↦ by rw [mem_Icc] at hd; congr 1; omega
  have hterm : ∀ d ∈ Icc 2 (2 * q - 1),
      hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1) (1 + 2 * q - d) d +
        hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1) d (1 + 2 * q - d) =
        (riemannZeta (d : ℂ)).re * (riemannZeta (((2 * q + 1 - d : ℕ) : ℂ))).re -
          (riemannZeta (((2 * q + 1 : ℕ) : ℂ))).re := fun d hd ↦ by
    rw [mem_Icc] at hd
    have hw1 := hurwitzDoubleSum_nat_add_one (a := 1 + 2 * q - d) (b := d) (by omega) hd.1
    have hw2 := hurwitzDoubleSum_nat_add_one (a := d) (b := 1 + 2 * q - d) (by omega) (by omega)
    have hst := linearEulerSum_add_symm (n := d) (m := 1 + 2 * q - d) hd.1 (by omega)
    have hadd1 : 1 + 2 * q - d + d = 2 * q + 1 := by omega
    have hadd2 : d + (1 + 2 * q - d) = 2 * q + 1 := by omega
    have hsub : 1 + 2 * q - d = 2 * q + 1 - d := by omega
    rw [hadd1] at hw1; rw [hadd2] at hw2 hst; rw [hsub] at hw1 hw2 hst ⊢; linarith
  have hcard : 2 * q - 1 + 1 - 2 = 2 * q - 2 := by omega
  have hmid : 2 * ∑ d ∈ Icc 2 (2 * q - 1),
      hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1) (1 + 2 * q - d) d =
      (∑ d ∈ Icc 2 (2 * q - 1),
          (riemannZeta (d : ℂ)).re * (riemannZeta (((2 * q + 1 - d : ℕ) : ℂ))).re) -
        (2 * (q : ℝ) - 2) * (riemannZeta (((2 * q + 1 : ℕ) : ℂ))).re := by
    calc 2 * ∑ d ∈ Icc 2 (2 * q - 1),
          hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1) (1 + 2 * q - d) d
        = ∑ d ∈ Icc 2 (2 * q - 1),
            (hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1)
              (1 + 2 * q - d) d +
              hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1)
                d (1 + 2 * q - d)) := by rw [sum_add_distrib, ← hrev, two_mul]
      _ = (∑ d ∈ Icc 2 (2 * q - 1),
            (riemannZeta (d : ℂ)).re * (riemannZeta (((2 * q + 1 - d : ℕ) : ℂ))).re) -
          (2 * (q : ℝ) - 2) * (riemannZeta (((2 * q + 1 : ℕ) : ℂ))).re := by
            rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, Nat.card_Icc, hcard, nsmul_eq_mul,
              Nat.cast_sub (by omega)]
            push_cast; ring
  linarith

/-- Paired even-odd form of Euler's formula for $S_{1,2q}$ ($q \ge 1$):
$S_{1,2q} = (q + 1)\,\mathrm{Re}\,\zeta(2q + 1) -
\sum_{k=1}^{q-1} \mathrm{Re}\,\zeta(2k)\,\mathrm{Re}\,\zeta(2q + 1 - 2k)$. -/
theorem linearEulerSum_one_two_mul_even_odd {q : ℕ} (hq : 1 ≤ q) :
    linearEulerSum 1 (2 * q) =
      ((q : ℝ) + 1) * (riemannZeta (((2 * q + 1 : ℕ) : ℂ))).re -
        ∑ k ∈ Icc 1 (q - 1),
          (riemannZeta ((2 * k : ℕ) : ℂ)).re *
            (riemannZeta (((2 * q + 1 - 2 * k : ℕ) : ℂ))).re := by
  rw [linearEulerSum_one_two_mul hq, sum_Icc_even_add_odd q]
  have hod : (∑ k ∈ Icc 1 (q - 1),
      (riemannZeta (((2 * k + 1 : ℕ) : ℂ))).re *
        (riemannZeta (((2 * q + 1 - (2 * k + 1) : ℕ) : ℂ))).re) =
      ∑ k ∈ Icc 1 (q - 1),
        (riemannZeta ((2 * k : ℕ) : ℂ)).re *
          (riemannZeta (((2 * q + 1 - 2 * k : ℕ) : ℂ))).re := by
    refine sum_bij (fun k _ ↦ q - k)
      (fun k hk ↦ by rw [mem_Icc] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [mem_Icc] at hk₁ hk₂; omega)
      (fun k hk ↦ ⟨q - k, mem_Icc.mpr ⟨by rw [mem_Icc] at hk; omega,
        by rw [mem_Icc] at hk; omega⟩, by rw [mem_Icc] at hk; omega⟩)
      fun k hk ↦ ?_
    rw [mem_Icc] at hk
    have h1 : 2 * k + 1 = 2 * q + 1 - 2 * (q - k) := by omega
    have h2 : 2 * q + 1 - (2 * k + 1) = 2 * (q - k) := by omega
    rw [h2, h1, mul_comm]
  rw [hod]; ring

private lemma hurwitzDoubleSum_odd_weight_tail {K a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b = 2 * K + 1) :
    (-1 : ℝ) ^ a *
        hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1) a b +
      ∑ d ∈ Icc 1 b, ((2 * K - d).choose (a - 1) : ℝ) *
        hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1) d (2 * K + 1 - d) =
      (∑ c ∈ Icc 2 a, (-1 : ℝ) ^ c * ((2 * K - c).choose (b - 1) : ℝ) *
          (riemannZeta (c : ℂ)).re * (riemannZeta (((2 * K + 1 - c : ℕ) : ℂ))).re) +
        (∑ d ∈ Icc 2 b, ((2 * K - d).choose (a - 1) : ℝ) *
          (riemannZeta (d : ℂ)).re * (riemannZeta (((2 * K + 1 - d : ℕ) : ℂ))).re) -
        (((2 * K).choose a : ℕ) : ℝ) * (riemannZeta (((2 * K + 1 : ℕ) : ℂ))).re := by
  have hab1 : a + b - 1 = 2 * K := by omega
  have hab2 : a + b - 2 = 2 * K - 1 := by omega
  have hP := hurwitzDoubleSum_eq_head_add_sum
    (x := fun j : ℕ ↦ (j : ℝ) + 1) (y := fun r : ℕ ↦ (r : ℝ) + 1)
    (g := fun r ↦ genHarmonic (r + 1) 1) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (a := a) (b := b) (by omega) hb hasSum_one_div_nat_add_one_sub_add
    (by simpa [hab1] using summable_linearEulerSum le_rfl (m := 2 * K) (by omega))
  have hlin1 : (∑' r : ℕ, genHarmonic (r + 1) 1 / ((r : ℝ) + 1) ^ (2 * K)) =
      linearEulerSum 1 (2 * K) := by rw [linearEulerSum_def]; push_cast; rfl
  rw [hab1, hab2, hab, hlin1] at hP
  have hmul := congrArg (((-1 : ℝ) ^ a) * ·) hP
  simp only [mul_add, mul_sum] at hmul
  have hhead_sign : (-1 : ℝ) ^ a *
      ((-1 : ℝ) ^ (a - 1) * ((2 * K - 1).choose (b - 1) : ℝ) * linearEulerSum 1 (2 * K)) =
      -(((2 * K - 1).choose (a - 1) : ℝ) * linearEulerSum 1 (2 * K)) := by
    have hsub : 2 * K - 1 - (a - 1) = b - 1 := by omega
    have hch : (2 * K - 1).choose (b - 1) = (2 * K - 1).choose (a - 1) := by
      rw [← hsub, Nat.choose_symm (by omega)]
    have ha_odd : a + (a - 1) = 2 * (a - 1) + 1 := by omega
    have hsgn : (-1 : ℝ) ^ a * (-1 : ℝ) ^ (a - 1) = -1 := by
      rw [← pow_add, ha_odd, pow_succ, pow_mul]; norm_num
    rw [hch]
    linear_combination ((2 * K - 1).choose (a - 1) : ℝ) * linearEulerSum 1 (2 * K) * hsgn
  have hc_eq : (∑ c ∈ Icc 2 a, (-1 : ℝ) ^ a *
      ((-1 : ℝ) ^ (a - c) * ((2 * K - c).choose (b - 1) : ℝ) *
        (∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ c) *
        (∑' r : ℕ, 1 / ((r : ℝ) + 1) ^ (2 * K + 1 - c)))) =
      ∑ c ∈ Icc 2 a, (-1 : ℝ) ^ c * ((2 * K - c).choose (b - 1) : ℝ) *
        (riemannZeta (c : ℂ)).re * (riemannZeta (((2 * K + 1 - c : ℕ) : ℂ))).re := by
    refine sum_congr rfl fun c hc ↦ ?_
    rw [mem_Icc] at hc
    rw [tsum_one_div_nat_add_one_pow hc.1, tsum_one_div_nat_add_one_pow (by omega)]
    have hsgn_c : (-1 : ℝ) ^ a * (-1 : ℝ) ^ (a - c) = (-1 : ℝ) ^ c := by
      have h2a : a + (a - c) + c = 2 * a := by omega
      have hcc : (-1 : ℝ) ^ c * (-1 : ℝ) ^ c = 1 := by rw [← mul_pow]; norm_num
      calc (-1 : ℝ) ^ a * (-1 : ℝ) ^ (a - c)
          = (-1 : ℝ) ^ (a + (a - c) + c) * (-1 : ℝ) ^ c := by
            rw [pow_add, pow_add, mul_assoc _ ((-1 : ℝ) ^ c), hcc, mul_one]
        _ = (-1 : ℝ) ^ c := by rw [h2a, pow_mul]; norm_num
    linear_combination ((2 * K - c).choose (b - 1) : ℝ) *
      (riemannZeta (c : ℂ)).re * (riemannZeta (((2 * K + 1 - c : ℕ) : ℂ))).re * hsgn_c
  have hd_eq : (∑ d ∈ Icc 2 b, (-1 : ℝ) ^ a *
      ((-1 : ℝ) ^ a * (((2 * K - d).choose (a - 1) : ℝ) *
        hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1) (2 * K + 1 - d) d))) =
      (∑ d ∈ Icc 2 b, ((2 * K - d).choose (a - 1) : ℝ) *
          (riemannZeta (d : ℂ)).re * (riemannZeta (((2 * K + 1 - d : ℕ) : ℂ))).re) -
        (∑ d ∈ Icc 2 b, ((2 * K - d).choose (a - 1) : ℝ) *
          (riemannZeta (((2 * K + 1 : ℕ) : ℂ))).re) -
        ∑ d ∈ Icc 2 b, ((2 * K - d).choose (a - 1) : ℝ) *
          hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1)
            d (2 * K + 1 - d) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun d hd ↦ ?_
    rw [mem_Icc] at hd
    have hsgn : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by rw [← mul_pow]; norm_num
    have hw1 := hurwitzDoubleSum_nat_add_one (a := 2 * K + 1 - d) (b := d) (by omega) hd.1
    have hw2 := hurwitzDoubleSum_nat_add_one (a := d) (b := 2 * K + 1 - d) (by omega) (by omega)
    have hst := linearEulerSum_add_symm (n := d) (m := 2 * K + 1 - d) hd.1 (by omega)
    have hadd1 : 2 * K + 1 - d + d = 2 * K + 1 := by omega
    have hadd2 : d + (2 * K + 1 - d) = 2 * K + 1 := by omega
    rw [hadd1] at hw1; rw [hadd2] at hw2 hst
    have hrel : hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1)
        (2 * K + 1 - d) d =
        (riemannZeta (d : ℂ)).re * (riemannZeta (((2 * K + 1 - d : ℕ) : ℂ))).re -
          (riemannZeta (((2 * K + 1 : ℕ) : ℂ))).re -
          hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1)
            d (2 * K + 1 - d) := by linarith
    rw [← mul_assoc, hsgn, one_mul, hrel]; ring
  rw [hhead_sign, hc_eq, hd_eq] at hmul
  have hIb : Icc 1 b = insert 1 (Icc 2 b) := by ext d; simp only [mem_Icc, mem_insert]; omega
  have h12K : 1 + 2 * K = 2 * K + 1 := by omega
  have hd1_w : hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1)
      1 (2 * K + 1 - 1) =
      linearEulerSum 1 (2 * K) - (riemannZeta (((2 * K + 1 : ℕ) : ℂ))).re := by
    simpa [h12K] using hurwitzDoubleSum_nat_add_one (a := 1) (b := 2 * K) le_rfl (by omega)
  have hhs_nat := sum_Icc_choose_sub_eq_choose (p := a) (q := b) (by omega)
  rw [hab1] at hhs_nat
  have hhs : (∑ d ∈ Icc 1 b, ((2 * K - d).choose (a - 1) : ℝ) *
      (riemannZeta (((2 * K + 1 : ℕ) : ℂ))).re) =
      (((2 * K).choose a : ℕ) : ℝ) * (riemannZeta (((2 * K + 1 : ℕ) : ℂ))).re := by
    rw [← sum_mul, ← Nat.cast_sum, hhs_nat]
  rw [hIb, sum_insert (by simp)] at hhs ⊢
  rw [hd1_w]; linarith

/-- Borwein–Borwein–Girgensohn odd-weight evaluation theorem for classical linear Euler sums:
for all natural numbers $p \ge 1$ and $q \ge 2$ with $p + q$ odd, $S_{p,q}$ is a rational linear
combination of $\mathrm{Re}\,\zeta(p + q)$, $\mathrm{Re}\,\zeta(p)\,\mathrm{Re}\,\zeta(q)$ (when
$p \ge 2$ is odd), and $\mathrm{Re}\,\zeta(2k)\,\mathrm{Re}\,\zeta(p + q - 2k)$. -/
theorem linearEulerSum_odd_weight {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) (hw : Odd (p + q)) :
    linearEulerSum p q =
      (1 + (-1 : ℝ) ^ (p - 1) * ((p + q).choose p : ℝ)) / 2 *
          (riemannZeta (((p + q : ℕ) : ℂ))).re +
        (if 2 ≤ p ∧ Odd p then
          (riemannZeta (p : ℂ)).re * (riemannZeta (q : ℂ)).re else 0) +
        (-1 : ℝ) ^ p * ∑ k ∈ Icc 1 ((p + q - 3) / 2),
          (((p + q - 1 - 2 * k).choose (p - 1) : ℝ) +
            ((p + q - 1 - 2 * k).choose (q - 1) : ℝ)) *
            (riemannZeta ((2 * k : ℕ) : ℂ)).re *
            (riemannZeta (((p + q - 2 * k : ℕ) : ℂ))).re := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · obtain ⟨K, hK⟩ := hw
    have hqK : q = 2 * K := by omega
    subst hqK
    rw [linearEulerSum_one_two_mul_even_odd (by omega : 1 ≤ K)]
    have h12K : 1 + 2 * K = 2 * K + 1 := by omega
    have hdiv : (1 + 2 * K - 3) / 2 = K - 1 := by omega
    have hcond : ¬ (2 ≤ 1 ∧ Odd 1) := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim, hdiv, h12K, Nat.choose_one_right]
    have hsum : (∑ k ∈ Icc 1 (K - 1),
        (((2 * K + 1 - 1 - 2 * k).choose 0 : ℝ) +
          ((2 * K + 1 - 1 - 2 * k).choose (2 * K - 1) : ℝ)) *
          (riemannZeta ((2 * k : ℕ) : ℂ)).re *
          (riemannZeta (((2 * K + 1 - 2 * k : ℕ) : ℂ))).re) =
        ∑ k ∈ Icc 1 (K - 1),
          (riemannZeta ((2 * k : ℕ) : ℂ)).re *
            (riemannZeta (((2 * K + 1 - 2 * k : ℕ) : ℂ))).re := by
      refine sum_congr rfl fun k hk ↦ ?_
      rw [mem_Icc] at hk
      rw [Nat.choose_zero_right, Nat.choose_eq_zero_of_lt (by omega)]; norm_num
    simp only [Nat.sub_self, pow_zero, pow_one, hsum]; push_cast; ring
  · obtain ⟨K, hK⟩ := hw
    have htpq := hurwitzDoubleSum_odd_weight_tail hp2 hq hK
    have htqp := hurwitzDoubleSum_odd_weight_tail hq hp2 (by omega : q + p = 2 * K + 1)
    have hQ := tsum_inv_pow_mul_tsum_inv_pow_eq
      (x := fun j : ℕ ↦ (j : ℝ) + 1) (y := fun r : ℕ ↦ (r : ℝ) + 1)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hp2 hq
    rw [tsum_one_div_nat_add_one_pow hp2, tsum_one_div_nat_add_one_pow hq] at hQ
    have hQ' : (riemannZeta (p : ℂ)).re * (riemannZeta (q : ℂ)).re =
        (∑ d ∈ Icc 1 p, ((2 * K - d).choose (q - 1) : ℝ) *
            hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1)
              d (2 * K + 1 - d)) +
          ∑ c ∈ Icc 1 q, ((2 * K - c).choose (p - 1) : ℝ) *
            hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun r : ℕ ↦ (r : ℝ) + 1)
              c (2 * K + 1 - c) := by
      convert hQ using 2 <;> refine sum_congr rfl fun d _ ↦ ?_ <;>
        (have h1 : p + q - 1 - d = 2 * K - d := by omega
         have h2 : p + q - d = 2 * K + 1 - d := by omega
         rw [h1, h2])
    have hext : ∀ {r s : ℕ}, r + s = 2 * K + 1 → 2 ≤ s → ∀ (w : ℕ → ℝ),
        (∑ c ∈ Icc 2 r, w c * ((2 * K - c).choose (s - 1) : ℝ) *
            (riemannZeta (c : ℂ)).re * (riemannZeta (((2 * K + 1 - c : ℕ) : ℂ))).re) =
          ∑ c ∈ Icc 2 (2 * K - 1), w c * ((2 * K - c).choose (s - 1) : ℝ) *
            (riemannZeta (c : ℂ)).re * (riemannZeta (((2 * K + 1 - c : ℕ) : ℂ))).re := by
      intro r s hrs hs w
      refine sum_subset (Icc_subset_Icc_right (by omega)) fun c hc hnot ↦ ?_
      rw [mem_Icc] at hc hnot
      rw [Nat.choose_eq_zero_of_lt (by omega : 2 * K - c < s - 1), Nat.cast_zero]; ring
    have hcomb_rhs :
        (∑ c ∈ Icc 2 p, (-1 : ℝ) ^ c * ((2 * K - c).choose (q - 1) : ℝ) *
            (riemannZeta (c : ℂ)).re * (riemannZeta (((2 * K + 1 - c : ℕ) : ℂ))).re) +
          (∑ d ∈ Icc 2 q, ((2 * K - d).choose (p - 1) : ℝ) *
            (riemannZeta (d : ℂ)).re * (riemannZeta (((2 * K + 1 - d : ℕ) : ℂ))).re) +
          ((∑ c ∈ Icc 2 q, (-1 : ℝ) ^ c * ((2 * K - c).choose (p - 1) : ℝ) *
            (riemannZeta (c : ℂ)).re * (riemannZeta (((2 * K + 1 - c : ℕ) : ℂ))).re) +
            (∑ d ∈ Icc 2 p, ((2 * K - d).choose (q - 1) : ℝ) *
              (riemannZeta (d : ℂ)).re * (riemannZeta (((2 * K + 1 - d : ℕ) : ℂ))).re)) =
        2 * ∑ k ∈ Icc 1 (K - 1),
          (((2 * K - 2 * k).choose (p - 1) : ℝ) + ((2 * K - 2 * k).choose (q - 1) : ℝ)) *
            (riemannZeta ((2 * k : ℕ) : ℂ)).re *
            (riemannZeta (((2 * K + 1 - 2 * k : ℕ) : ℂ))).re := by
      have h2 := hext (by omega : q + p = 2 * K + 1) hp2 (fun _ ↦ 1)
      have h4 := hext hK hq (fun _ ↦ 1)
      simp only [one_mul] at h2 h4
      rw [hext hK hq (fun c ↦ (-1 : ℝ) ^ c), h2,
        hext (by omega : q + p = 2 * K + 1) hp2 (fun c ↦ (-1 : ℝ) ^ c), h4,
        ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
        ← sum_Icc_one_add_neg_one_pow_mul K (fun d ↦
          (((2 * K - d).choose (p - 1) : ℝ) + ((2 * K - d).choose (q - 1) : ℝ)) *
            (riemannZeta (d : ℂ)).re * (riemannZeta (((2 * K + 1 - d : ℕ) : ℂ))).re)]
      exact sum_congr rfl fun d _ ↦ by ring
    have hch_sum : ((2 * K).choose p : ℝ) + ((2 * K).choose q : ℝ) =
        ((2 * K + 1).choose p : ℝ) := by
      have hsub : 2 * K - (p - 1) = q := by omega
      have hp_succ : p - 1 + 1 = p := by omega
      have hsucc := Nat.choose_succ_succ (2 * K) (p - 1)
      simp only [Nat.succ_eq_add_one, hp_succ] at hsucc
      rw [← hsub, Nat.choose_symm (by omega), hsucc, Nat.cast_add, add_comm]
    have hw_pq := hurwitzDoubleSum_nat_add_one (a := p) (b := q) (by omega) hq
    have hw_qp := hurwitzDoubleSum_nat_add_one (a := q) (b := p) (by omega) hp2
    have hst_pq := linearEulerSum_add_symm hp2 hq
    have hqp : q + p = 2 * K + 1 := by omega
    rw [hK] at hw_pq hst_pq; rw [hqp] at hw_qp
    have hq_pow : (-1 : ℝ) ^ q = -((-1 : ℝ) ^ p) := by
      have h1 : (-1 : ℝ) ^ p * (-1 : ℝ) ^ q = -1 := by
        rw [← pow_add, hK, pow_succ, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by rw [← mul_pow]; norm_num
      calc (-1 : ℝ) ^ q = (-1 : ℝ) ^ p * ((-1 : ℝ) ^ p * (-1 : ℝ) ^ q) := by
            rw [← mul_assoc, h2, one_mul]
        _ = -((-1 : ℝ) ^ p) := by rw [h1]; ring
    have hmain : 2 * ((-1 : ℝ) ^ p * linearEulerSum p q) -
        (-1 : ℝ) ^ p * (riemannZeta (((2 * K + 1 : ℕ) : ℂ))).re +
          (1 - (-1 : ℝ) ^ p) * ((riemannZeta (p : ℂ)).re * (riemannZeta (q : ℂ)).re) =
        2 * ∑ k ∈ Icc 1 (K - 1),
          (((2 * K - 2 * k).choose (p - 1) : ℝ) + ((2 * K - 2 * k).choose (q - 1) : ℝ)) *
            (riemannZeta ((2 * k : ℕ) : ℂ)).re *
            (riemannZeta (((2 * K + 1 - 2 * k : ℕ) : ℂ))).re -
          ((2 * K + 1).choose p : ℝ) * (riemannZeta (((2 * K + 1 : ℕ) : ℂ))).re := by
      have hlhs : (-1 : ℝ) ^ p *
          hurwitzDoubleSum (fun j ↦ (j : ℝ) + 1) (fun r ↦ (r : ℝ) + 1) p q + (-1 : ℝ) ^ q *
          hurwitzDoubleSum (fun j ↦ (j : ℝ) + 1) (fun r ↦ (r : ℝ) + 1) q p +
          (riemannZeta (p : ℂ)).re * (riemannZeta (q : ℂ)).re =
          2 * ((-1 : ℝ) ^ p * linearEulerSum p q) -
            (-1 : ℝ) ^ p * (riemannZeta (((2 * K + 1 : ℕ) : ℂ))).re +
            (1 - (-1 : ℝ) ^ p) * ((riemannZeta (p : ℂ)).re * (riemannZeta (q : ℂ)).re) := by
        rw [hq_pow, hw_pq, hw_qp]; linear_combination -((-1 : ℝ) ^ p) * hst_pq
      linarith [htpq, htqp, hQ', hcomb_rhs,
        congrArg (· * (riemannZeta (((2 * K + 1 : ℕ) : ℂ))).re) hch_sum, hlhs]
    have hmul_p := congrArg (((-1 : ℝ) ^ p) * ·) hmain
    have hp_sq : (-1 : ℝ) ^ (p * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
    have hp_m1 : (-1 : ℝ) ^ p * -1 = (-1 : ℝ) ^ (p - 1) := by
      conv_lhs => rw [Nat.eq_add_of_sub_eq (by omega : 1 ≤ p) rfl, pow_succ]
      ring
    have hsum_cast : (∑ k ∈ Icc 1 ((p + q - 3) / 2),
        (((p + q - 1 - 2 * k).choose (p - 1) : ℝ) + ((p + q - 1 - 2 * k).choose (q - 1) : ℝ)) *
          (riemannZeta ((2 * k : ℕ) : ℂ)).re * (riemannZeta (((p + q - 2 * k : ℕ) : ℂ))).re) =
        ∑ k ∈ Icc 1 (K - 1),
          (((2 * K - 2 * k).choose (p - 1) : ℝ) + ((2 * K - 2 * k).choose (q - 1) : ℝ)) *
            (riemannZeta ((2 * k : ℕ) : ℂ)).re *
            (riemannZeta (((2 * K + 1 - 2 * k : ℕ) : ℂ))).re := by
      have hdiv_K : (p + q - 3) / 2 = K - 1 := by omega
      rw [hdiv_K]; refine sum_congr rfl fun k _ ↦ ?_
      have hk1 : p + q - 1 - 2 * k = 2 * K - 2 * k := by omega
      rw [hk1, hK]
    have hparity_term : (if 2 ≤ p ∧ Odd p then
        (riemannZeta (p : ℂ)).re * (riemannZeta (q : ℂ)).re else 0) =
        -((-1 : ℝ) ^ p * (1 - (-1 : ℝ) ^ p)) / 2 *
          ((riemannZeta (p : ℂ)).re * (riemannZeta (q : ℂ)).re) := by
      rcases Nat.even_or_odd p with ⟨m, rfl⟩ | hod_p
      · have hno : ¬ Odd (m + m) := by simp [← two_mul]
        have hmm : m + m = 2 * m := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hno h.2).elim, hmm, pow_mul]; norm_num
      · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, hod_p⟩).elim, Odd.neg_one_pow hod_p]; ring
    rw [hsum_cast, hparity_term, hK]
    linear_combination (1 / 2 : ℝ) * hmul_p +
      -(2 * linearEulerSum p q - (riemannZeta (((2 * K + 1 : ℕ) : ℂ))).re) / 2 * hp_sq +
      1 / 2 * ((2 * K + 1).choose p : ℝ) * (riemannZeta (((2 * K + 1 : ℕ) : ℂ))).re * hp_m1

/-! ### Explicit Odd-Weight Classical Linear Euler Sum Evaluations -/

/-- Euler's weight-$3$ evaluation $S_{1,2} = 2\,\mathrm{Re}\,\zeta(3)$. -/
theorem linearEulerSum_one_two : linearEulerSum 1 2 = 2 * (riemannZeta 3).re := by
  have h := linearEulerSum_one_two_mul_even_odd (q := 1) le_rfl
  norm_num at h; linarith

/-- Weight-$5$ evaluation
$S_{1,4} = 3\,\mathrm{Re}\,\zeta(5) - \mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(3)$. -/
theorem linearEulerSum_one_four :
    linearEulerSum 1 4 = 3 * (riemannZeta 5).re - (riemannZeta 2).re * (riemannZeta 3).re := by
  have h := linearEulerSum_one_two_mul_even_odd (q := 2) (by omega)
  norm_num at h; linarith

/-- Weight-$5$ evaluation
$S_{2,3} = 3\,\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(3) - \frac{9}{2}\,\mathrm{Re}\,\zeta(5)$. -/
theorem linearEulerSum_two_three : linearEulerSum 2 3 =
    3 * (riemannZeta 2).re * (riemannZeta 3).re - 9 / 2 * (riemannZeta 5).re := by
  rw [linearEulerSum_odd_weight (by omega) (by omega) (by decide)]
  have hno : ¬ (2 ≤ 2 ∧ Odd 2) := by decide
  rw [ite_eq_right_iff.mpr fun h ↦ (hno h).elim]; norm_num [Nat.choose]; ring

/-- Weight-$5$ evaluation $S_{3,2} = \frac{11}{2}\,\mathrm{Re}\,\zeta(5) -
2\,\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(3)$. -/
theorem linearEulerSum_three_two : linearEulerSum 3 2 =
    11 / 2 * (riemannZeta 5).re - 2 * (riemannZeta 2).re * (riemannZeta 3).re := by
  have h := linearEulerSum_add_symm (n := 2) (m := 3) (by omega) (by omega)
  norm_num at h; rw [linearEulerSum_two_three] at h; linarith

/-- Weight-$7$ evaluation $S_{1,6} = 4\,\mathrm{Re}\,\zeta(7) -
\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(5) - \mathrm{Re}\,\zeta(4)\,\mathrm{Re}\,\zeta(3)$. -/
theorem linearEulerSum_one_six :
    linearEulerSum 1 6 = 4 * (riemannZeta 7).re - (riemannZeta 2).re * (riemannZeta 5).re -
      (riemannZeta 4).re * (riemannZeta 3).re := by
  have h := linearEulerSum_one_two_mul_even_odd (q := 3) (by omega)
  have hIcc : Icc (1 : ℕ) (3 - 1) = {1, 2} := by decide
  rw [hIcc, sum_insert (by decide), sum_singleton] at h; norm_num at h; linarith

/-- Weight-$7$ evaluation $S_{2,5} = 5\,\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(5) +
2\,\mathrm{Re}\,\zeta(4)\,\mathrm{Re}\,\zeta(3) - 10\,\mathrm{Re}\,\zeta(7)$. -/
theorem linearEulerSum_two_five :
    linearEulerSum 2 5 = 5 * (riemannZeta 2).re * (riemannZeta 5).re +
      2 * (riemannZeta 4).re * (riemannZeta 3).re - 10 * (riemannZeta 7).re := by
  rw [linearEulerSum_odd_weight (by omega) (by omega) (by decide)]
  have hno : ¬ (2 ≤ 2 ∧ Odd 2) := by decide
  have hIcc : Icc (1 : ℕ) ((2 + 5 - 3) / 2) = {1, 2} := by decide
  rw [ite_eq_right_iff.mpr fun h ↦ (hno h).elim, hIcc, sum_insert (by decide), sum_singleton]
  norm_num [Nat.choose]; ring

/-- Weight-$7$ evaluation
$S_{3,4} = 18\,\mathrm{Re}\,\zeta(7) - 10\,\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(5)$. -/
theorem linearEulerSum_three_four : linearEulerSum 3 4 =
    18 * (riemannZeta 7).re - 10 * (riemannZeta 2).re * (riemannZeta 5).re := by
  rw [linearEulerSum_odd_weight (by omega) (by omega) (by decide)]
  have hyes : 2 ≤ 3 ∧ Odd 3 := by decide
  have hIcc : Icc (1 : ℕ) ((3 + 4 - 3) / 2) = {1, 2} := by decide
  rw [ite_eq_left_iff.mpr fun h ↦ (h hyes).elim, hIcc, sum_insert (by decide), sum_singleton]
  norm_num [Nat.choose]; ring

/-- Weight-$7$ evaluation $S_{4,3} = 10\,\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(5) +
\mathrm{Re}\,\zeta(4)\,\mathrm{Re}\,\zeta(3) - 17\,\mathrm{Re}\,\zeta(7)$. -/
theorem linearEulerSum_four_three :
    linearEulerSum 4 3 = 10 * (riemannZeta 2).re * (riemannZeta 5).re +
      (riemannZeta 4).re * (riemannZeta 3).re - 17 * (riemannZeta 7).re := by
  have h := linearEulerSum_add_symm (n := 3) (m := 4) (by omega) (by omega)
  norm_num at h; rw [linearEulerSum_three_four] at h; linarith

/-- Weight-$7$ evaluation $S_{5,2} = 11\,\mathrm{Re}\,\zeta(7) -
4\,\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(5) -
2\,\mathrm{Re}\,\zeta(4)\,\mathrm{Re}\,\zeta(3)$. -/
theorem linearEulerSum_five_two :
    linearEulerSum 5 2 = 11 * (riemannZeta 7).re - 4 * (riemannZeta 2).re * (riemannZeta 5).re -
      2 * (riemannZeta 4).re * (riemannZeta 3).re := by
  have h := linearEulerSum_add_symm (n := 2) (m := 5) (by omega) (by omega)
  norm_num at h; rw [linearEulerSum_two_five] at h; linarith

/-- Weight-$9$ evaluation $S_{1,8} = 5\,\mathrm{Re}\,\zeta(9) -
\mathrm{Re}\,\zeta(2)\,\mathrm{Re}\,\zeta(7) - \mathrm{Re}\,\zeta(4)\,\mathrm{Re}\,\zeta(5) -
\mathrm{Re}\,\zeta(6)\,\mathrm{Re}\,\zeta(3)$. -/
theorem linearEulerSum_one_eight :
    linearEulerSum 1 8 = 5 * (riemannZeta 9).re - (riemannZeta 2).re * (riemannZeta 7).re -
      (riemannZeta 4).re * (riemannZeta 5).re - (riemannZeta 6).re * (riemannZeta 3).re := by
  have h := linearEulerSum_one_two_mul_even_odd (q := 4) (by omega)
  have hIcc : Icc (1 : ℕ) (4 - 1) = {1, 2, 3} := by decide
  rw [hIcc, sum_insert (by decide), sum_insert (by decide), sum_singleton] at h
  norm_num at h; linarith

end Harmonic
