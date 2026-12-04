module

public import PaperLib.NumberTheory.BernoulliPolynomial.PeriodicBernoulli

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Bernoulli Tower Distributions and Auxiliary $(c, d)$-Smoothing Integrality

This module establishes the cyclotomic residue, Bernoulli distribution, and auxiliary
$(c, d)$-smoothing arithmetic underlying Kato's explicit reciprocity tower over arbitrary
pro-levels $M_n = N p^n$ ($N \ge 1$, prime $p$, tower depth $n \ge 1$) and weights $k \ge 2$:

1. **Periodic Bernoulli polynomials and tower distributions**: periodic Bernoulli functions
   $B_k(\langle x \rangle)$ on $\mathbb{Q}$, explicit degree-$1$ and degree-$2$ formulas, Raabe's
   multiplication identity, and trace compatibility across $N p^{n+1} \to N p^n$ for all $n \ge 1$.
2. **Auxiliary $(c, d)$-smoothing integrality and pole cancellation**: exact divisibility
   $24 \mid (c^2 - 1)$ and $12 \mid (c^2 - 1)$ when $\gcd(c, 6) = 1$, tower-lifting of
   `SmoothingPair`, vanishing of constant-term and homogeneous poles under Kato's degree-zero
   divisor and $(c^2 - c^{2 - k} \sigma_c)$, and wild Galois layer congruences modulo $N p^{n+1}$.
3. **Concrete `0`-axiom producers and sharpness counterexamples**: explicit smoothing pairs across
   composite tame levels and higher $p$-power depths ($n = 1, 2$), together with sharpness
   counterexamples at $c = 2$, $c = 3$, unsmoothed poles, and collapsed depth $n = 0$.
-/

@[expose] public section

open scoped BigOperators

namespace NumberTheory.SiegelLogResidue

/-! ### Periodic Bernoulli distributions and pro-level tower compatibility -/

/-- The pro-level cyclotomic and modular tower modulus $M_n = N p^n$. -/
def towerModulus (N p n : ℕ) : ℕ := N * p ^ n

/-- Base-level specialization $M_0 = N$ of `towerModulus`. -/
@[scoped simp]
theorem towerModulus_zero (N p : ℕ) : towerModulus N p 0 = N := by simp [towerModulus]

/-- Multiplicative step relation $M_{n + 1} = M_n p$ along the $p$-power tower. -/
@[scoped simp]
theorem towerModulus_succ (N p n : ℕ) :
    towerModulus N p (n + 1) = towerModulus N p n * p := by
  simp [towerModulus, pow_succ, mul_assoc]

/-- Strict positivity of `towerModulus N p n` when $N \ge 1$ and $p$ is prime. -/
theorem towerModulus_pos {N p : ℕ} (hN : 1 ≤ N) (hp : Nat.Prime p) (n : ℕ) :
    0 < towerModulus N p n :=
  Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) (pow_pos hp.pos n)

/-- Every tower level $n \ge 1$ has modulus $N p^n \ge 2$ when $N \ge 1$ and $p$ is prime. -/
theorem two_le_towerModulus {N p n : ℕ} (hN : 1 ≤ N) (hp : Nat.Prime p) (hn : 1 ≤ n) :
    2 ≤ towerModulus N p n := by
  unfold towerModulus
  have hp_le : 2 ≤ p ^ n := le_trans (by simpa using hp.two_le) (Nat.pow_le_pow_right hp.pos hn)
  exact le_trans (by simpa using hp_le) (Nat.mul_le_mul_right (p ^ n) hN)

/-- The $k$-th periodic Bernoulli polynomial function $x \mapsto B_k(\langle x \rangle)$ on
$\mathbb{Q}$. -/
noncomputable def periodicBernoulliPoly (k : ℕ) (x : ℚ) : ℚ :=
  (Polynomial.bernoulli k).eval (Int.fract x)

/-- Constant periodic Bernoulli polynomial $B_0(\langle x \rangle) = 1$. -/
@[scoped simp]
theorem periodicBernoulliPoly_zero (x : ℚ) : periodicBernoulliPoly 0 x = 1 := by
  simp [periodicBernoulliPoly]

/-- Explicit linear formula $B_1(\langle x \rangle) = \langle x \rangle - 1/2$. -/
theorem periodicBernoulliPoly_one (x : ℚ) :
    periodicBernoulliPoly 1 x = Int.fract x - 1 / 2 := by
  unfold periodicBernoulliPoly
  rw [Polynomial.bernoulli_def]
  simp [Finset.sum_range_succ, bernoulli_one]
  ring

/-- Explicit quadratic formula $B_2(\langle x \rangle) = \langle x \rangle^2 - \langle x \rangle +
1/6$. -/
theorem periodicBernoulliPoly_two (x : ℚ) :
    periodicBernoulliPoly 2 x = Int.fract x ^ 2 - Int.fract x + 1 / 6 := by
  unfold periodicBernoulliPoly
  rw [Polynomial.bernoulli_def]
  simp [Finset.sum_range_succ, bernoulli_one, bernoulli_two]
  ring

/-- Evaluation of `periodicBernoulliPoly k` at any integer $z \in \mathbb{Z}$ equals $B_k$. -/
@[scoped simp]
theorem periodicBernoulliPoly_intCast (k : ℕ) (z : ℤ) :
    periodicBernoulliPoly k (z : ℚ) = bernoulli k := by
  simp [periodicBernoulliPoly, Polynomial.bernoulli_eval_zero]

/-- Unit-period invariance $B_k(\langle x + z \rangle) = B_k(\langle x \rangle)$ for
$z \in \mathbb{Z}$. -/
@[scoped simp]
theorem periodicBernoulliPoly_add_intCast (k : ℕ) (x : ℚ) (z : ℤ) :
    periodicBernoulliPoly k (x + (z : ℚ)) = periodicBernoulliPoly k x := by
  unfold periodicBernoulliPoly
  rw [Int.fract_add_intCast]

/-- Unit-period invariance $B_k(\langle x + 1 \rangle) = B_k(\langle x \rangle)$. -/
theorem periodicBernoulliPoly_add_one (k : ℕ) (x : ℚ) :
    periodicBernoulliPoly k (x + 1) = periodicBernoulliPoly k x := by
  simpa using periodicBernoulliPoly_add_intCast k x 1

/-- Raabe's distribution identity $\sum_{j=0}^{m-1} m^{k-1} B_k((x + j)/m) = B_k(x)$ on
$\mathbb{Q}$. -/
theorem bernoulli_poly_distribution {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (x : ℚ) :
    ∑ j ∈ Finset.range m,
        (m : ℚ) ^ (k - 1) * (Polynomial.bernoulli k).eval ((x + (j : ℚ)) / (m : ℚ)) =
      (Polynomial.bernoulli k).eval x := by
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  rw [← Finset.mul_sum]
  have hsum_eq :
      (∑ j ∈ Finset.range m, (Polynomial.bernoulli k).eval ((x + (j : ℚ)) / (m : ℚ))) =
        ∑ j ∈ Finset.range m, (Polynomial.bernoulli k).eval (x / (m : ℚ) + (j : ℚ) / (m : ℚ)) := by
    refine Finset.sum_congr rfl ?_
    intro j hj_mem
    clear hj_mem
    rw [add_div]
  rw [hsum_eq, Polynomial.bernoulli_eval_raabe k m hm_pos (x / (m : ℚ)), mul_div_cancel₀ x hmQ]
  rw [← mul_assoc, ← zpow_natCast (m : ℚ) (k - 1), ← zpow_add₀ hmQ]
  have hsub : ((k - 1 : ℕ) : ℤ) + (1 - (k : ℤ)) = 0 := by omega
  rw [hsub, zpow_zero, one_mul]

private lemma sum_periodicBernoulliPoly_shift_one (k : ℕ) {m : ℕ} (hm : 1 ≤ m) (x : ℚ) :
    (∑ j ∈ Finset.range m, periodicBernoulliPoly k ((x + 1 + (j : ℚ)) / (m : ℚ))) =
      ∑ j ∈ Finset.range m, periodicBernoulliPoly k ((x + (j : ℚ)) / (m : ℚ)) := by
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm).ne'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Finset.sum_range_succ, Finset.sum_range_succ' _ d]
  have hcongr :
      (∑ j ∈ Finset.range d, periodicBernoulliPoly k ((x + 1 + (j : ℚ)) / ((d + 1 : ℕ) : ℚ))) =
        ∑ j ∈ Finset.range d,
          periodicBernoulliPoly k ((x + ((j + 1 : ℕ) : ℚ)) / ((d + 1 : ℕ) : ℚ)) := by
    refine Finset.sum_congr rfl ?_
    intro j hj_mem
    clear hj_mem
    push_cast
    ring_nf
  have hlast :
      (x + 1 + (d : ℚ)) / ((d + 1 : ℕ) : ℚ) =
        (x + ((0 : ℕ) : ℚ)) / ((d + 1 : ℕ) : ℚ) + 1 := by
    push_cast
    field_simp [hmQ]
    ring
  rw [hcongr, hlast, periodicBernoulliPoly_add_one]

private lemma sum_periodicBernoulliPoly_shift_int (k : ℕ) {m : ℕ} (hm : 1 ≤ m) (x : ℚ) (z : ℤ) :
    (∑ j ∈ Finset.range m, periodicBernoulliPoly k ((x + (z : ℚ) + (j : ℚ)) / (m : ℚ))) =
      ∑ j ∈ Finset.range m, periodicBernoulliPoly k ((x + (j : ℚ)) / (m : ℚ)) := by
  induction z using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have harg : ∀ j : ℚ, (x + (((n : ℤ) + 1 : ℤ) : ℚ) + j) / (m : ℚ) =
        ((x + ((n : ℤ) : ℚ)) + 1 + j) / (m : ℚ) := fun j ↦ by
      push_cast
      ring
    simp only [harg]
    rw [sum_periodicBernoulliPoly_shift_one k hm, ih]
  | pred n ih =>
    push_cast at ih ⊢
    have harg : (x + (-(n : ℚ) - 1)) + 1 = x + -(n : ℚ) := by ring
    rw [← sum_periodicBernoulliPoly_shift_one k hm (x + (-(n : ℚ) - 1)), harg, ih]

/-- Distribution relation $\sum_{j=0}^{m-1} m^{k-1} B_k(\langle (x + j)/m \rangle) =
B_k(\langle x \rangle)$ for $k \ge 1$ and $m \ge 1$. -/
theorem periodicBernoulliPoly_distribution {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (x : ℚ) :
    ∑ j ∈ Finset.range m,
        (m : ℚ) ^ (k - 1) * periodicBernoulliPoly k ((x + (j : ℚ)) / (m : ℚ)) =
      periodicBernoulliPoly k x := by
  have hmQ_pos : (0 : ℚ) < (m : ℚ) := mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  rw [← Finset.mul_sum]
  let r : ℚ := Int.fract x
  have hx_decomp : x = r + (⌊x⌋ : ℚ) := by
    dsimp [r]
    linarith [Int.floor_add_fract x]
  have hshift :
      (∑ j ∈ Finset.range m, periodicBernoulliPoly k ((x + (j : ℚ)) / (m : ℚ))) =
        ∑ j ∈ Finset.range m, periodicBernoulliPoly k ((r + (j : ℚ)) / (m : ℚ)) := by
    conv_lhs =>
      arg 2
      ext j
      rw [hx_decomp]
    exact sum_periodicBernoulliPoly_shift_int k hm r ⌊x⌋
  have hfract_sub : ∀ j ∈ Finset.range m,
      periodicBernoulliPoly k ((r + (j : ℚ)) / (m : ℚ)) =
        (Polynomial.bernoulli k).eval ((r + (j : ℚ)) / (m : ℚ)) := by
    intro j hj
    unfold periodicBernoulliPoly
    have hj1 : (j : ℚ) + 1 ≤ (m : ℚ) := mod_cast (Finset.mem_range.mp hj)
    have hr_nn : 0 ≤ r := Int.fract_nonneg x
    have hr_lt : r < 1 := Int.fract_lt_one x
    have hlt1 : (r + (j : ℚ)) / (m : ℚ) < 1 := (div_lt_one hmQ_pos).mpr (by linarith)
    rw [Int.fract_eq_iff.mpr ⟨by positivity, hlt1, ⟨0, by simp⟩⟩]
  rw [hshift, Finset.sum_congr rfl hfract_sub, Finset.mul_sum]
  exact bernoulli_poly_distribution hk hm r

/-- Normalized pro-level Bernoulli value $(N p^n)^{k-1} B_k(\langle b / (N p^n) \rangle)$. -/
noncomputable def towerBernoulliDist (N p n k : ℕ) (b : ℤ) : ℚ :=
  (towerModulus N p n : ℚ) ^ (k - 1) *
    periodicBernoulliPoly k ((b : ℚ) / (towerModulus N p n : ℚ))

/-- Periodicity of `towerBernoulliDist` modulo the tower modulus $N p^n$. -/
theorem towerBernoulliDist_add_modulus {N p n k : ℕ} (hN : 1 ≤ N) (hp : Nat.Prime p) (b : ℤ) :
    towerBernoulliDist N p n k (b + (towerModulus N p n : ℤ)) =
      towerBernoulliDist N p n k b := by
  unfold towerBernoulliDist
  have hMQ : (towerModulus N p n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (towerModulus_pos hN hp n).ne'
  have hdiv : ((b + (towerModulus N p n : ℤ) : ℤ) : ℚ) / (towerModulus N p n : ℚ) =
      (b : ℚ) / (towerModulus N p n : ℚ) + 1 := by
    push_cast
    field_simp [hMQ]
  rw [hdiv, periodicBernoulliPoly_add_one]

/-- Exact trace compatibility of `towerBernoulliDist` from $N p^{n + 1}$ to $N p^n$. -/
theorem towerBernoulliDist_step {N p n k : ℕ} (hN : 1 ≤ N) (hp : Nat.Prime p) (hk : 1 ≤ k)
    (b : ℤ) :
    ∑ j ∈ Finset.range p,
        towerBernoulliDist N p (n + 1) k (b + (j : ℤ) * (towerModulus N p n : ℤ)) =
      towerBernoulliDist N p n k b := by
  unfold towerBernoulliDist
  have hMQ : (towerModulus N p n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (towerModulus_pos hN hp n).ne'
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hterm : ∀ j ∈ Finset.range p,
      (towerModulus N p (n + 1) : ℚ) ^ (k - 1) *
          periodicBernoulliPoly k
            (((b + (j : ℤ) * (towerModulus N p n : ℤ) : ℤ) : ℚ) /
              (towerModulus N p (n + 1) : ℚ)) =
        (towerModulus N p n : ℚ) ^ (k - 1) *
          ((p : ℚ) ^ (k - 1) *
            periodicBernoulliPoly k
              (((b : ℚ) / (towerModulus N p n : ℚ) + (j : ℚ)) / (p : ℚ))) := by
    intro j hj_mem
    clear hj_mem
    rw [towerModulus_succ]
    push_cast
    rw [mul_pow]
    have harg :
        ((b : ℚ) + (j : ℚ) * (towerModulus N p n : ℚ)) / ((towerModulus N p n : ℚ) * (p : ℚ)) =
          ((b : ℚ) / (towerModulus N p n : ℚ) + (j : ℚ)) / (p : ℚ) := by field_simp [hMQ, hpQ]
    rw [harg, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rw [periodicBernoulliPoly_distribution hk hp.one_lt.le ((b : ℚ) / (towerModulus N p n : ℚ))]

/-! ### Auxiliary $(c, d)$-smoothing integrality and constant-term pole cancellation -/

/-- Exact divisibility $24 \mid (c^2 - 1)$ for every integer $c$ coprime to $6$. -/
theorem twentyFour_dvd_sq_sub_one {c : ℤ} (hc : IsCoprime c 6) :
    (24 : ℤ) ∣ c ^ 2 - 1 := by
  obtain ⟨u, v, huv⟩ := hc
  let q₀ : ℤ := c / 12
  let r₀ : ℤ := c % 12
  have hdiv : c = 12 * q₀ + r₀ := by omega
  have hnot2 : r₀ % 2 ≠ 0 := by
    intro h2
    let hq2 : ℤ := r₀ / 2
    have hr2 : r₀ = 2 * hq2 := by omega
    have h2dvd : (2 : ℤ) ∣ 1 := ⟨u * (6 * q₀ + hq2) + 3 * v, by
      rw [← huv, hdiv, hr2]
      ring⟩
    rcases h2dvd with ⟨w, hw⟩
    omega
  have hnot3 : r₀ % 3 ≠ 0 := by
    intro h3
    let hq3 : ℤ := r₀ / 3
    have hr3 : r₀ = 3 * hq3 := by omega
    have h3dvd : (3 : ℤ) ∣ 1 := ⟨u * (4 * q₀ + hq3) + 2 * v, by
      rw [← huv, hdiv, hr3]
      ring⟩
    rcases h3dvd with ⟨w, hw⟩
    omega
  have hmod12 : r₀ = 1 ∨ r₀ = 5 ∨ r₀ = 7 ∨ r₀ = 11 := by omega
  rcases hmod12 with hr | hr | hr | hr
  · exact ⟨6 * q₀ ^ 2 + q₀, by
      rw [hdiv, hr]
      ring⟩
  · exact ⟨6 * q₀ ^ 2 + 5 * q₀ + 1, by
      rw [hdiv, hr]
      ring⟩
  · exact ⟨6 * q₀ ^ 2 + 7 * q₀ + 2, by
      rw [hdiv, hr]
      ring⟩
  · exact ⟨6 * q₀ ^ 2 + 11 * q₀ + 5, by
      rw [hdiv, hr]
      ring⟩

/-- Exact $\mathbb{Z}$-integrality $12 \mid (c^2 - 1)$ whenever $\gcd(c, 6) = 1$. -/
theorem twelve_dvd_sq_sub_one {c : ℤ} (hc : IsCoprime c 6) : (12 : ℤ) ∣ c ^ 2 - 1 := by
  obtain ⟨k, hk⟩ := twentyFour_dvd_sq_sub_one hc
  exact ⟨2 * k, by linarith⟩

/-- Coercion of $(c^2 - 1) / 12 \in \mathbb{Z}$ agrees with $(c^2 - 1) / 12 \in \mathbb{Q}$
whenever $\gcd(c, 6) = 1$. -/
theorem smoothingShiftInt_cast_rat {c : ℤ} (hc : IsCoprime c 6) :
    (((c ^ 2 - 1) / 12 : ℤ) : ℚ) = ((c : ℚ) ^ 2 - 1) / 12 := by
  obtain ⟨k, hk⟩ := twelve_dvd_sq_sub_one hc
  have hdiv : (c ^ 2 - 1) / 12 = k := by omega
  have hkQ : (c : ℚ) ^ 2 - 1 = 12 * (k : ℚ) := by exact_mod_cast hk
  rw [hdiv, hkQ]
  ring

/-- Auxiliary Kato-Kings smoothing parameters $(c, d)$ at pro-level $M_n = N p^n$ ($N \ge 1$,
prime $p$, tower depth $n \ge 1$), coprime to $6 N p^n$ with $|c|, |d| > 1$. -/
structure SmoothingPair (N p n : ℕ) where
  /-- Tame base level satisfies $N \ge 1$. -/
  level_pos : 1 ≤ N
  /-- Tower prime $p$. -/
  prime_p : Nat.Prime p
  /-- Tower exponent satisfies $n \ge 1$ (no collapse to $n = 0$). -/
  tower_pos : 1 ≤ n
  /-- First smoothing integer $c$. -/
  c : ℤ
  /-- Second smoothing integer $d$. -/
  d : ℤ
  /-- Coprimality $\gcd(c, 6 N p^n) = 1$. -/
  coprime_c : IsCoprime c (6 * (towerModulus N p n : ℤ))
  /-- Coprimality $\gcd(d, 6 N p^n) = 1$. -/
  coprime_d : IsCoprime d (6 * (towerModulus N p n : ℤ))
  /-- Non-degeneracy $|c| > 1$ preventing $c^2 - 1 = 0$. -/
  nontrivial_c : 1 < c.natAbs
  /-- Non-degeneracy $|d| > 1$ preventing $d^2 - 1 = 0$. -/
  nontrivial_d : 1 < d.natAbs

/-- Extraction of $\gcd(c, 6) = 1$ from a `SmoothingPair`. -/
theorem SmoothingPair.coprime_six_c {N p n : ℕ} (S : SmoothingPair N p n) : IsCoprime S.c 6 :=
  S.coprime_c.of_mul_right_left

/-- Extraction of $\gcd(d, 6) = 1$ from a `SmoothingPair`. -/
theorem SmoothingPair.coprime_six_d {N p n : ℕ} (S : SmoothingPair N p n) : IsCoprime S.d 6 :=
  S.coprime_d.of_mul_right_left

/-- Coprimality step $\gcd(x, 6 N p^n) = 1 \implies \gcd(x, 6 N p^{n + 1}) = 1$ for $n \ge 1$. -/
theorem isCoprime_six_towerModulus_succ {x : ℤ} {N p n : ℕ} (hn : 1 ≤ n)
    (hcop : IsCoprime x (6 * (towerModulus N p n : ℤ))) :
    IsCoprime x (6 * (towerModulus N p (n + 1) : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hmod : IsCoprime x ((towerModulus N p m : ℤ) * (p : ℤ)) := by
    simpa [towerModulus_succ] using hcop.of_mul_right_right
  have hnext : (6 * (towerModulus N p (m + 1 + 1) : ℤ)) =
      (6 * (towerModulus N p (m + 1) : ℤ)) * (p : ℤ) := by
    rw [towerModulus_succ]
    push_cast
    ring
  rw [hnext]
  exact hcop.mul_right hmod.of_mul_right_right

/-- Canonical lifting of a `SmoothingPair` from level $N p^n$ to $N p^{n + 1}$ ($n \ge 1$). -/
def SmoothingPair.liftSucc {N p n : ℕ} (S : SmoothingPair N p n) : SmoothingPair N p (n + 1) :=
  ⟨S.level_pos, S.prime_p, Nat.le_add_left 1 n, S.c, S.d,
    isCoprime_six_towerModulus_succ S.tower_pos S.coprime_c,
    isCoprime_six_towerModulus_succ S.tower_pos S.coprime_d, S.nontrivial_c, S.nontrivial_d⟩

/-- Lifting a `SmoothingPair` preserves its first smoothing integer $c$. -/
@[scoped simp]
theorem SmoothingPair.liftSucc_c {N p n : ℕ} (S : SmoothingPair N p n) : S.liftSucc.c = S.c := rfl

/-- Lifting a `SmoothingPair` preserves its second smoothing integer $d$. -/
@[scoped simp]
theorem SmoothingPair.liftSucc_d {N p n : ℕ} (S : SmoothingPair N p n) : S.liftSucc.d = S.d := rfl

/-- Exact $\mathbb{Z}$-integral $q$-valuation shift $((c^2 - 1)/12)(d^2 - 1)$. -/
def SmoothingPair.valuationShift {N p n : ℕ} (S : SmoothingPair N p n) : ℤ :=
  ((S.c ^ 2 - 1) / 12) * (S.d ^ 2 - 1)

/-- Lifting a `SmoothingPair` preserves `valuationShift`. -/
@[scoped simp]
theorem SmoothingPair.valuationShift_liftSucc {N p n : ℕ} (S : SmoothingPair N p n) :
    S.liftSucc.valuationShift = S.valuationShift := rfl

open scoped SmoothingPair

/-- Exact clearing $12 \cdot \mathrm{valuationShift}(S) = (c^2 - 1)(d^2 - 1)$. -/
theorem SmoothingPair.twelve_mul_valuationShift {N p n : ℕ} (S : SmoothingPair N p n) :
    12 * S.valuationShift = (S.c ^ 2 - 1) * (S.d ^ 2 - 1) := by
  unfold SmoothingPair.valuationShift
  obtain ⟨k, hk⟩ := twelve_dvd_sq_sub_one S.coprime_six_c
  have hdiv : (S.c ^ 2 - 1) / 12 = k := by omega
  rw [hdiv, ← mul_assoc, ← hk]

/-- Strict positivity of `SmoothingPair.valuationShift`. -/
theorem SmoothingPair.valuationShift_pos {N p n : ℕ} (S : SmoothingPair N p n) :
    0 < S.valuationShift := by
  have hc_abs : (2 : ℤ) ≤ (S.c.natAbs : ℤ) := mod_cast S.nontrivial_c
  have hd_abs : (2 : ℤ) ≤ (S.d.natAbs : ℤ) := mod_cast S.nontrivial_d
  have hc_sq : 4 ≤ S.c ^ 2 := by nlinarith [Int.natAbs_pow_two S.c, hc_abs]
  have hd_sq : 4 ≤ S.d ^ 2 := by nlinarith [Int.natAbs_pow_two S.d, hd_abs]
  have hprod : 0 < (S.c ^ 2 - 1) * (S.d ^ 2 - 1) := mul_pos (by linarith) (by linarith)
  linarith [S.twelve_mul_valuationShift]

/-- Evaluation of a two-variable kernel on Kato's degree-zero divisor
$\mathfrak{a}_c = c^2 [(x, y)] - \sum_{i,j=0}^{c-1} [(x + i/c, y + j/c)]$. -/
def katoDivisorEval (c : ℕ) (F : ℚ → ℚ → ℚ) (x y : ℚ) : ℚ :=
  (c : ℚ) ^ 2 * F x y -
    ∑ i ∈ Finset.range c, ∑ j ∈ Finset.range c,
      F (x + (i : ℚ) / (c : ℚ)) (y + (j : ℚ) / (c : ℚ))

/-- Kato's weight-$k$ smoothing operator $(c^2 - c^{2 - k} \sigma_c)$ on two-variable kernels. -/
def katoWeightSmoothing (k : ℕ) (c : ℤ) (F : ℚ → ℚ → ℚ) (x y : ℚ) : ℚ :=
  (c : ℚ) ^ 2 * F x y - (c : ℚ) ^ (2 - (k : ℤ)) * F ((c : ℚ) * x) ((c : ℚ) * y)

/-- Vanishing of a pure constant pole $R_0 \in \mathbb{Q}$ on Kato's degree-zero divisor. -/
@[scoped simp]
theorem katoDivisorEval_const (c : ℕ) (R₀ x y : ℚ) :
    katoDivisorEval c (Function.const ℚ (Function.const ℚ R₀)) x y = 0 := by
  unfold katoDivisorEval
  simp only [Function.const_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Vanishing of homogeneous weight-$k$ singular poles $u \mapsto R_0 u^k$ under
$(c^2 - c^{2 - k} \sigma_c)$ for $c \neq 0$. -/
theorem katoWeightSmoothing_homogeneous_pole (k : ℕ) {c : ℤ} (hc : c ≠ 0) (R₀ x y : ℚ) :
    katoWeightSmoothing k c (fun u v0 ↦ R₀ * u ^ k + 0 * v0) x y = 0 := by
  unfold katoWeightSmoothing
  simp only [zero_mul, add_zero]
  have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hexp : (c : ℚ) ^ (2 - (k : ℤ)) * (c : ℚ) ^ k = (c : ℚ) ^ 2 := by
    rw [← zpow_natCast (c : ℚ) k, ← zpow_add₀ hcQ]
    have hsum : (2 - (k : ℤ)) + (k : ℤ) = 2 := by omega
    rw [hsum]
    norm_cast
  rw [mul_pow]
  linear_combination -(R₀ * x ^ k) * hexp

/-- Evaluating $B_{k_1}(\langle u \rangle) B_{k_2}(\langle v \rangle) + R_0$ on Kato's degree-zero
divisor annihilates the pole $R_0$ and applies $(c^2 - c^{2 - (k_1 + k_2)} \sigma_c)$. -/
theorem katoDivisorEval_bernoulli_add_pole {k₁ k₂ c : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hc : 1 ≤ c) (R₀ x y : ℚ) :
    katoDivisorEval c
        (fun u v ↦ periodicBernoulliPoly k₁ u * periodicBernoulliPoly k₂ v + R₀) x y =
      katoWeightSmoothing (k₁ + k₂) (c : ℤ)
        (fun u v ↦ periodicBernoulliPoly k₁ u * periodicBernoulliPoly k₂ v) x y := by
  unfold katoDivisorEval katoWeightSmoothing
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hc).ne'
  have hsx : ∀ i : ℕ, x + (i : ℚ) / (c : ℚ) = ((c : ℚ) * x + (i : ℚ)) / (c : ℚ) :=
    fun i ↦ by field_simp [hcQ]
  have hsy : ∀ j : ℕ, y + (j : ℚ) / (c : ℚ) = ((c : ℚ) * y + (j : ℚ)) / (c : ℚ) :=
    fun j ↦ by field_simp [hcQ]
  simp only [hsx, hsy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_mul_sum]
  have hd1 := periodicBernoulliPoly_distribution hk₁ hc ((c : ℚ) * x)
  have hd2 := periodicBernoulliPoly_distribution hk₂ hc ((c : ℚ) * y)
  rw [← Finset.mul_sum] at hd1 hd2
  have hs1 : (∑ i ∈ Finset.range c, periodicBernoulliPoly k₁ (((c : ℚ) * x + (i : ℚ)) / (c : ℚ))) =
      ((c : ℚ) ^ (k₁ - 1))⁻¹ * periodicBernoulliPoly k₁ ((c : ℚ) * x) := by
    rw [← hd1]
    field_simp [hcQ]
  have hs2 : (∑ j ∈ Finset.range c, periodicBernoulliPoly k₂ (((c : ℚ) * y + (j : ℚ)) / (c : ℚ))) =
      ((c : ℚ) ^ (k₂ - 1))⁻¹ * periodicBernoulliPoly k₂ ((c : ℚ) * y) := by
    rw [← hd2]
    field_simp [hcQ]
  have hexp : ((c : ℚ) ^ (k₁ - 1))⁻¹ * ((c : ℚ) ^ (k₂ - 1))⁻¹ =
      ((c : ℤ) : ℚ) ^ (2 - ((k₁ + k₂ : ℕ) : ℤ)) := by
    rw [Int.cast_natCast, ← zpow_natCast (c : ℚ) (k₁ - 1), ← zpow_natCast (c : ℚ) (k₂ - 1)]
    rw [← zpow_neg, ← zpow_neg, ← zpow_add₀ hcQ]
    have hpow_eq : -((k₁ - 1 : ℕ) : ℤ) + -((k₂ - 1 : ℕ) : ℤ) = 2 - ((k₁ + k₂ : ℕ) : ℤ) := by
      omega
    rw [hpow_eq]
  rw [hs1, hs2]
  push_cast at hexp ⊢
  linear_combination
    -(periodicBernoulliPoly k₁ ((c : ℚ) * x) * periodicBernoulliPoly k₂ ((c : ℚ) * y)) * hexp

/-- The wild $p$-adic Galois layer lift $1 + j N p^n$ from level $N p^n$ to $N p^{n + 1}$. -/
def wildTowerUnit (N p n : ℕ) (j : ℤ) : ℤ := 1 + j * (towerModulus N p n : ℤ)

/-- Coprimality $\gcd(1 + j N p^n, N p^{n + 1}) = 1$ for every tower level $n \ge 1$. -/
theorem wildTowerUnit_coprime {N p n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    IsCoprime (wildTowerUnit N p n j) (towerModulus N p (n + 1) : ℤ) := by
  unfold wildTowerUnit
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcop_base : IsCoprime (1 + j * (towerModulus N p (m + 1) : ℤ))
      (towerModulus N p (m + 1) : ℤ) := ⟨1, -j, by ring⟩
  have hcop_p : IsCoprime (1 + j * (towerModulus N p (m + 1) : ℤ)) (p : ℤ) :=
    ⟨1, -(j * (towerModulus N p m : ℤ)), by
      rw [towerModulus_succ]
      push_cast
      ring⟩
  have hsucc : (towerModulus N p (m + 1 + 1) : ℤ) = (towerModulus N p (m + 1) : ℤ) * (p : ℤ) := by
    rw [towerModulus_succ]
    push_cast
    rfl
  rw [hsucc]
  exact hcop_base.mul_right hcop_p

/-- Additive-to-multiplicative congruence
$(1 + j_1 N p^n)(1 + j_2 N p^n) \equiv 1 + (j_1 + j_2) N p^n \pmod{N p^{n + 1}}$ ($n \ge 1$). -/
theorem wildTowerUnit_mul_modEq {N p n : ℕ} (hn : 1 ≤ n) (j₁ j₂ : ℤ) :
    (wildTowerUnit N p n j₁ * wildTowerUnit N p n j₂) ≡
      wildTowerUnit N p n (j₁ + j₂) [ZMOD (towerModulus N p (n + 1) : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  unfold wildTowerUnit
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨-(j₁ * j₂ * ((N * p ^ m : ℕ) : ℤ)), ?_⟩
  unfold towerModulus
  push_cast
  ring

/-! ### Concrete `0`-axiom ground producers and sharpness counterexamples -/

/-- Concrete `0`-axiom `SmoothingPair` at $(N = 1, p = 5, n = 1)$ with $(c = 7, d = 11)$. -/
def smoothingPairFiveOne : SmoothingPair 1 5 1 :=
  ⟨le_rfl, by decide, le_rfl, 7, 11, ⟨13, -3, rfl⟩, ⟨11, -4, rfl⟩, by decide, by decide⟩

/-- Concrete `0`-axiom `SmoothingPair` at $(N = 1, p = 5, n = 2)$ with $(c = 7, d = 11)$. -/
def smoothingPairFiveTwo : SmoothingPair 1 5 2 :=
  ⟨le_rfl, by decide, by decide, 7, 11, ⟨43, -2, rfl⟩, ⟨41, -3, rfl⟩, by decide, by decide⟩

/-- Concrete `0`-axiom `SmoothingPair` at $(N = 3, p = 7, n = 2)$ with $(c = 5, d = 13)$. -/
def smoothingPairThreeSevenTwo : SmoothingPair 3 7 2 :=
  ⟨by decide, by decide, by decide, 5, 13, ⟨353, -2, rfl⟩, ⟨-407, 6, rfl⟩, by decide, by decide⟩

/-- Exact `0`-axiom evaluations of `valuationShift` and `towerModulus` on the concrete
`SmoothingPair` producers ($480$ at $(7, 11)$ across $n = 1, 2$, and $336$ at $(5, 13)$). -/
theorem concrete_smoothingPair_evaluations :
    smoothingPairFiveOne.valuationShift = 480 ∧
      towerModulus 1 5 2 = 25 ∧
      smoothingPairFiveTwo.valuationShift = 480 ∧
      towerModulus 3 7 2 = 147 ∧
      smoothingPairThreeSevenTwo.valuationShift = 336 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Sharpness Counterexample 1**: when $c = 2$ ($\gcd(2, 6) = 2 > 1$), $12 \nmid (c^2 - 1)$ and
$(c^2 - 1) / 12 = 1/4 \notin \mathbb{Z}$. -/
theorem sharpness_counterexample_c_eq_two :
    ¬ ((12 : ℤ) ∣ (2 : ℤ) ^ 2 - 1) ∧ ∀ z : ℤ, (z : ℚ) ≠ ((2 : ℚ) ^ 2 - 1) / 12 := by
  refine ⟨by decide, ?_⟩
  intro z hz
  have h4 : (4 : ℚ) * (z : ℚ) = 1 := by linarith
  have h4Z : 4 * z = 1 := by exact_mod_cast h4
  omega

/-- **Sharpness Counterexample 2**: when $c = 3$ ($\gcd(3, 6) = 3 > 1$), $12 \nmid (c^2 - 1)$ and
$(c^2 - 1) / 12 = 2/3 \notin \mathbb{Z}$. -/
theorem sharpness_counterexample_c_eq_three :
    ¬ ((12 : ℤ) ∣ (3 : ℤ) ^ 2 - 1) ∧ ∀ z : ℤ, (z : ℚ) ≠ ((3 : ℚ) ^ 2 - 1) / 12 := by
  refine ⟨by decide, ?_⟩
  intro z hz
  have h3 : (3 : ℚ) * (z : ℚ) = 2 := by linarith
  have h3Z : 3 * z = 2 := by exact_mod_cast h3
  omega

/-- **Sharpness Counterexample 3**: without $(c, d)$-smoothing, a nonzero constant-term pole
$R_0 \neq 0$ fails to vanish, and $B_2(0) / 2 = 1 / 12 \notin \mathbb{Z}$. -/
theorem sharpness_unsmoothed_pole_and_nonintegrality :
    (∀ R₀ x y : ℚ, R₀ ≠ 0 → Function.const ℚ (Function.const ℚ R₀) x y ≠ 0) ∧
      (∀ z : ℤ, (z : ℚ) ≠ periodicBernoulliPoly 2 0 / 2) := by
  refine ⟨?_, ?_⟩
  · intro R₀ x0 y0 hR
    simp only [Function.const_apply]
    exact hR
  · intro z hz
    rw [periodicBernoulliPoly_two, Int.fract_zero] at hz
    have h12 : (12 : ℚ) * (z : ℚ) = 1 := by linarith
    have h12Z : 12 * z = 1 := by exact_mod_cast h12
    omega

/-- **Sharpness Counterexample 4**: at collapsed tower exponent $n = 0$ ($N = 1, p = 5$), the lift
$1 + j N p^0$ fails both coprimality to $N p^1$ and multiplicative congruence modulo $N p^1$. -/
theorem sharpness_tower_collapse_n_eq_zero :
    ¬ IsCoprime (wildTowerUnit 1 5 0 4) (towerModulus 1 5 1 : ℤ) ∧
      ¬ ((wildTowerUnit 1 5 0 1 * wildTowerUnit 1 5 0 1) ≡
          wildTowerUnit 1 5 0 (1 + 1) [ZMOD (towerModulus 1 5 1 : ℤ)]) := by
  refine ⟨?_, ?_⟩
  · intro hcop
    obtain ⟨u, v, huv⟩ := hcop
    have heval1 : wildTowerUnit 1 5 0 4 = 5 := rfl
    have heval2 : (towerModulus 1 5 1 : ℤ) = 5 := rfl
    rw [heval1, heval2] at huv
    omega
  · rw [Int.modEq_iff_dvd]
    unfold wildTowerUnit towerModulus
    decide

end NumberTheory.SiegelLogResidue
