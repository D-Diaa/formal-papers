module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Data.Nat.Digits.Lemmas

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gowers Box Averages for Base-$q$ Sum-of-Digits Characters

This module defines the truncated base-$q$ digit sum `Nat.digitSumTrunc` and the $s$-dimensional
Gowers box average `Nat.digitSumGowersAvg` of the additive digit-sum character
$n \mapsto e(\theta s_q^{[0, M)}(n))$ on $\{0, \dots, q^M - 1\}$, establishes modulus and
integer-frequency identities, and proves the exponential Gowers-norm decay bound
`Nat.exists_norm_digitSumGowersAvg_le_exp` under standard Lean axioms via a carry-automaton
contraction argument.

## Main declarations

- `Nat.digitSumTrunc`, `Nat.digitSumTrunc_def`, `Nat.digitSumTrunc_modEq_sub_one`:
  base-$q$ sum of the lowest $M$ digits $s_q^{[0, M)}(n) = s_q(n \bmod q^M)$ and its congruence
  modulo $q - 1$.
- `Nat.digitSumGowersAvg`, `Nat.digitSumGowersAvg_def`: $s$-dimensional Gowers box average of
  $n \mapsto e(\theta s_q^{[0, M)}(n))$ over $\{0, \dots, q^M - 1\}^{s + 1}$.
- `Nat.norm_digitSumGowersAvg_le_one`: unit modulus upper bound $\|U_{q, s, M}(\theta)\| \le 1$
  for $q \ge 2$.
- `Nat.digitSumGowersAvg_of_distInt_eq_zero`: exact evaluation $U_{q, s, M}(\theta) = 1$ whenever
  $\|\theta\| = 0$.
- `Nat.exists_norm_digitSumGowersAvg_le_exp`: uniform exponential Gowers-norm decay bound
  $\|U_{q, s, M}(\theta)\| \le C \exp(-c \|(q - 1)\theta\|^2 M)$ for all $q \ge 2$, $s \ge 1$,
  $M \in \mathbb{N}$, and $\theta \in \mathbb{R}$.

## Formalization notes

None.
-/

public section

namespace Nat

open Finset

/-! ### Truncated Base-$q$ Digit Sum -/

section DigitSumTrunc

/-- Base-$q$ sum of the lowest $M$ digits of $n$, defined as $s_q(n \bmod q^M)$. -/
@[expose] def digitSumTrunc (q M n : ℕ) : ℕ :=
  (Nat.digits q (n % q ^ M)).sum

/-- Definitional equality for `Nat.digitSumTrunc`. -/
theorem digitSumTrunc_def (q M n : ℕ) :
    digitSumTrunc q M n = (Nat.digits q (n % q ^ M)).sum := rfl

@[simp, grind =]
theorem digitSumTrunc_zero_len (q n : ℕ) : digitSumTrunc q 0 n = 0 := by
  simp [digitSumTrunc, Nat.mod_one]

@[simp, grind =]
theorem digitSumTrunc_zero_arg (q M : ℕ) : digitSumTrunc q M 0 = 0 := by
  simp [digitSumTrunc]

/-- Periodicity of `Nat.digitSumTrunc q M` modulo `q ^ M`. -/
@[simp, grind =]
theorem digitSumTrunc_mod (q M n : ℕ) :
    digitSumTrunc q M (n % q ^ M) = digitSumTrunc q M n := by
  simp [digitSumTrunc]

private lemma digits_sum_modEq_sub_one {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (Nat.digits q n).sum ≡ n [MOD q - 1] := by
  have hmod : q ≡ 1 [MOD q - 1] := by
    rw [Nat.ModEq]
    have hq1 : q = (q - 1) + 1 := by omega
    conv_lhs => rw [hq1]
    simp
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Nat.ModEq]
    · rw [Nat.digits_of_two_le_of_pos hq hn, List.sum_cons]
      have hrec := ih (n / q) (Nat.div_lt_self hn (by omega))
      calc
        n % q + (Nat.digits q (n / q)).sum ≡ n % q + n / q [MOD q - 1] := hrec.add_left _
        _ ≡ n % q + q * (n / q) [MOD q - 1] := by
          have hmul : 1 * (n / q) ≡ q * (n / q) [MOD q - 1] := hmod.symm.mul_right _
          simpa using hmul.add_left (n % q)
        _ = n := Nat.mod_add_div n q

/-- Congruence $s_q^{[0, M)}(n) \equiv n \bmod q^M \pmod{q - 1}$ for $q \ge 2$. -/
theorem digitSumTrunc_modEq_sub_one {q : ℕ} (hq : 2 ≤ q) (M n : ℕ) :
    digitSumTrunc q M n ≡ n % q ^ M [MOD q - 1] :=
  digits_sum_modEq_sub_one hq (n % q ^ M)

end DigitSumTrunc

/-! ### Gowers Box Averages of Base-$q$ Digit-Sum Characters -/

section DigitSumGowers

/-- Number of `true` entries in a Boolean hypercube vertex `ε : Fin s → Bool`. -/
@[expose] def hypercubeWeight {s : ℕ} (ε : Fin s → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ ε i = true).card

/-- Definitional equality for `Nat.hypercubeWeight`. -/
theorem hypercubeWeight_def {s : ℕ} (ε : Fin s → Bool) :
    hypercubeWeight ε = (Finset.univ.filter fun i ↦ ε i = true).card := rfl

/-- Hypercube corner shift $\sum_{i < s, \varepsilon_i = \mathrm{true}} r_i$. -/
@[expose] def hypercubeShift {s : ℕ} (ε : Fin s → Bool) (r : Fin s → ℕ) : ℕ :=
  ∑ i : Fin s, if ε i then r i else 0

/-- Definitional equality for `Nat.hypercubeShift`. -/
theorem hypercubeShift_def {s : ℕ} (ε : Fin s → Bool) (r : Fin s → ℕ) :
    hypercubeShift ε r = ∑ i : Fin s, if ε i then r i else 0 := rfl

/-- Iterated complex conjugation $\mathcal{C}^k(z)$, equal to $z$ if $k$ is even and
$\overline{z}$ if $k$ is odd. -/
@[expose] def iterConj (k : ℕ) (z : ℂ) : ℂ :=
  if Even k then z else starRingEnd ℂ z

/-- Definitional equality for `Nat.iterConj`. -/
theorem iterConj_def (k : ℕ) (z : ℂ) :
    iterConj k z = if Even k then z else starRingEnd ℂ z := rfl

/-- The $s$-dimensional Gowers box average
$$U_{q, s, M}(\theta) = \frac{1}{q^{M(s+1)}} \sum_{0 \le n < q^M}
\sum_{r \in \{0, \dots, q^M - 1\}^s}
\prod_{\varepsilon \in \{0, 1\}^s} \mathcal{C}^{|\varepsilon|}
e\!\left(\theta \, s_q^{[0, M)}\!\left(n + \sum_{i < s} \varepsilon_i r_i\right)\right),$$
where $\mathcal{C}$ denotes complex conjugation. -/
@[expose] noncomputable def digitSumGowersAvg (q s M : ℕ) (θ : ℝ) : ℂ :=
  ((1 : ℂ) / ((q : ℂ) ^ (M * (s + 1)))) *
    ∑ n ∈ Finset.range (q ^ M),
      ∑ r ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (q ^ M)),
        ∏ ε : Fin s → Bool,
          iterConj (hypercubeWeight ε)
            (CircleMethod.stdExp (θ * (digitSumTrunc q M (n + hypercubeShift ε r) : ℝ)))

/-- Definitional equality for `Nat.digitSumGowersAvg`. -/
theorem digitSumGowersAvg_def (q s M : ℕ) (θ : ℝ) :
    digitSumGowersAvg q s M θ =
      ((1 : ℂ) / ((q : ℂ) ^ (M * (s + 1)))) *
        ∑ n ∈ Finset.range (q ^ M),
          ∑ r ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (q ^ M)),
            ∏ ε : Fin s → Bool,
              iterConj (hypercubeWeight ε)
                (CircleMethod.stdExp (θ * (digitSumTrunc q M (n + hypercubeShift ε r) : ℝ))) :=
  rfl

private lemma norm_iterConj (k : ℕ) (z : ℂ) : ‖iterConj k z‖ = ‖z‖ := by
  dsimp [iterConj]
  split_ifs <;> simp

/-- Unconditional unit-modulus upper bound $\|U_{q, s, M}(\theta)\| \le 1$ for $q \ge 2$. -/
theorem norm_digitSumGowersAvg_le_one {q : ℕ} (hq : 2 ≤ q) (s M : ℕ) (θ : ℝ) :
    ‖digitSumGowersAvg q s M θ‖ ≤ 1 := by
  rw [digitSumGowersAvg_def, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
  have hq_pos : (0 : ℝ) < (q : ℝ) ^ (M * (s + 1)) := by positivity
  have hterm (n : ℕ) (r : Fin s → ℕ) :
      ‖∏ ε : Fin s → Bool, iterConj (hypercubeWeight ε)
        (CircleMethod.stdExp (θ * (digitSumTrunc q M (n + hypercubeShift ε r) : ℝ)))‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun ε _ ↦ ?_
    rw [norm_iterConj, CircleMethod.norm_stdExp]
  have hsum_le :
      ‖∑ n ∈ Finset.range (q ^ M),
        ∑ r ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (q ^ M)),
          ∏ ε : Fin s → Bool, iterConj (hypercubeWeight ε)
            (CircleMethod.stdExp (θ * (digitSumTrunc q M (n + hypercubeShift ε r) : ℝ)))‖ ≤
        (q : ℝ) ^ (M * (s + 1)) := by
    calc
      _ ≤ ∑ n ∈ Finset.range (q ^ M),
            ‖∑ r ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (q ^ M)),
              ∏ ε : Fin s → Bool, iterConj (hypercubeWeight ε)
                (CircleMethod.stdExp
                  (θ * (digitSumTrunc q M (n + hypercubeShift ε r) : ℝ)))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range (q ^ M),
            ∑ _r ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (q ^ M)), (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        calc
          _ ≤ ∑ r ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (q ^ M)),
                ‖∏ ε : Fin s → Bool, iterConj (hypercubeWeight ε)
                  (CircleMethod.stdExp (θ * (digitSumTrunc q M (n + hypercubeShift ε r) : ℝ)))‖ :=
            norm_sum_le _ _
          _ = ∑ _r ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (q ^ M)), (1 : ℝ) :=
            Finset.sum_congr rfl fun r _ ↦ hterm n r
      _ = (q : ℝ) ^ (M * (s + 1)) := by
        simp only [Finset.sum_const, Finset.card_range, Fintype.card_piFinset,
          nsmul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        push_cast
        rw [← pow_mul, ← pow_add]
        congr 1; ring
  calc
    1 / (q : ℝ) ^ (M * (s + 1)) * _ ≤ 1 / (q : ℝ) ^ (M * (s + 1)) * (q : ℝ) ^ (M * (s + 1)) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 := one_div_mul_cancel hq_pos.ne'

private lemma iterConj_one (k : ℕ) : iterConj k 1 = 1 := by
  dsimp [iterConj]
  split_ifs <;> simp

/-- Exact evaluation $U_{q, s, M}(\theta) = 1$ whenever $q \ge 2$ and $\theta \in \mathbb{Z}$
(i.e., `Real.distInt θ = 0`). -/
theorem digitSumGowersAvg_of_distInt_eq_zero {q : ℕ} (hq : 2 ≤ q) (s M : ℕ)
    {θ : ℝ} (hθ : Real.distInt θ = 0) :
    digitSumGowersAvg q s M θ = 1 := by
  obtain ⟨m, rfl⟩ := Real.distInt_eq_zero_iff.mp hθ
  have hprod_one (n : ℕ) (r : Fin s → ℕ) :
      (∏ ε : Fin s → Bool, iterConj (hypercubeWeight ε)
        (CircleMethod.stdExp
          ((m : ℝ) * (digitSumTrunc q M (n + hypercubeShift ε r) : ℝ)))) = 1 := by
    refine Finset.prod_eq_one fun ε _ ↦ ?_
    have harg : (m : ℝ) * (digitSumTrunc q M (n + hypercubeShift ε r) : ℝ) =
        ((m * ((digitSumTrunc q M (n + hypercubeShift ε r) : ℕ) : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rw [harg, CircleMethod.stdExp_intCast, iterConj_one]
  rw [digitSumGowersAvg_def]
  simp_rw [hprod_one, Finset.sum_const, Fintype.card_piFinset,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.card_range]
  simp only [nsmul_eq_mul, mul_one]
  push_cast
  rw [← pow_mul, ← pow_add]
  have hexp : M * (s + 1) = M + M * s := by ring
  rw [hexp]
  have hq0 : (q : ℂ) ^ (M + M * s) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  exact one_div_mul_cancel hq0

/-! ### Carry-Automaton Contraction and Exponential Decay -/

private lemma digits_sum_mul_add {q : ℕ} (hq : 2 ≤ q) (Z d : ℕ) (hd : d < q) :
    (Nat.digits q (q * Z + d)).sum = d + (Nat.digits q Z).sum := by
  rcases Nat.eq_zero_or_pos (q * Z + d) with h0 | hpos
  · have hZ : Z = 0 := by nlinarith
    have hd0 : d = 0 := by omega
    subst hZ; subst hd0; simp
  · rw [Nat.digits_of_two_le_of_pos hq hpos, List.sum_cons]
    have hmod : (q * Z + d) % q = d := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
    have hdiv : (q * Z + d) / q = Z := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd, add_zero]
    rw [hmod, hdiv]

private lemma digits_sum_pow_mul_add {q : ℕ} (hq : 2 ≤ q) :
    ∀ (k Z d : ℕ), d < q ^ k →
      (Nat.digits q (q ^ k * Z + d)).sum = (Nat.digits q Z).sum + (Nat.digits q d).sum
  | 0, Z, d, hd => by
    have hd0 : d = 0 := by simpa using hd
    subst hd0; simp
  | k + 1, Z, d, hd => by
    have hq0 : 0 < q := by omega
    have hd1 : d / q < q ^ k := by
      rw [Nat.div_lt_iff_lt_mul hq0]
      simpa [pow_succ] using hd
    have hd0 : d % q < q := Nat.mod_lt d hq0
    have hsplit : q ^ (k + 1) * Z + d = q * (q ^ k * Z + d / q) + d % q := by
      have hdm := Nat.div_add_mod d q
      have hpow : q ^ (k + 1) = q * q ^ k := by rw [pow_succ']
      rw [hpow]
      linarith
    have hdsplit : d = q * (d / q) + d % q := (Nat.div_add_mod d q).symm
    rw [hsplit, digits_sum_mul_add hq _ _ hd0, digits_sum_pow_mul_add hq k Z (d / q) hd1]
    conv_rhs => rw [hdsplit, digits_sum_mul_add hq _ _ hd0]
    omega

private lemma digitSumTrunc_pow_mul_add {q : ℕ} (hq : 2 ≤ q) (M k X d : ℕ) (hd : d < q ^ k) :
    digitSumTrunc q (M + k) (q ^ k * X + d) = digitSumTrunc q M X + digitSumTrunc q k d := by
  have hmod : (q ^ k * X + d) % q ^ (M + k) = q ^ k * (X % q ^ M) + d := by
    have hX := Nat.div_add_mod X (q ^ M)
    have hpow : q ^ (M + k) = q ^ k * q ^ M := by rw [pow_add, mul_comm]
    have hlt : q ^ k * (X % q ^ M) + d < q ^ (M + k) := by
      have hxm : X % q ^ M < q ^ M := Nat.mod_lt X (pow_pos (by omega) M)
      have hxm1 : X % q ^ M + 1 ≤ q ^ M := hxm
      have hmul : q ^ k * (X % q ^ M) + q ^ k ≤ q ^ k * q ^ M := by
        calc
          q ^ k * (X % q ^ M) + q ^ k = q ^ k * (X % q ^ M + 1) := by ring
          _ ≤ q ^ k * q ^ M := Nat.mul_le_mul_left _ hxm1
      rw [hpow]; omega
    have heq : q ^ k * X + d = q ^ (M + k) * (X / q ^ M) + (q ^ k * (X % q ^ M) + d) := by
      calc
        q ^ k * X + d = q ^ k * (q ^ M * (X / q ^ M) + X % q ^ M) + d := by rw [hX]
        _ = (q ^ k * q ^ M) * (X / q ^ M) + (q ^ k * (X % q ^ M) + d) := by ring
        _ = q ^ (M + k) * (X / q ^ M) + (q ^ k * (X % q ^ M) + d) := by rw [hpow]
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [digitSumTrunc_def, digitSumTrunc_def, digitSumTrunc_def, hmod, Nat.mod_eq_of_lt hd]
  exact digits_sum_pow_mul_add hq k (X % q ^ M) d hd

private def valQ (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if _ : 2 ≤ q ∧ q ∣ (n + 1) then 1 + valQ q ((n + 1) / q) else 0
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) (by omega)

private lemma valQ_of_dvd {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) (hdvd : q ∣ n) :
    valQ q n = 1 + valQ q (n / q) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [valQ]
    simp [hq, hdvd]

private lemma valQ_of_not_dvd {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) (hndvd : ¬ q ∣ n) :
    valQ q n = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [valQ]
    simp [hq, hndvd]

private lemma valQ_spec {q : ℕ} (hq : 2 ≤ q) :
    ∀ n : ℕ, 0 < n → q ^ valQ q n ∣ n ∧ ¬ q ^ (valQ q n + 1) ∣ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hdvd : q ∣ n
    · rw [valQ_of_dvd hq hn hdvd]
      have hdiv_pos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      have hdiv_lt : n / q < n := Nat.div_lt_self hn (by omega)
      obtain ⟨h1, h2⟩ := ih (n / q) hdiv_lt hdiv_pos
      have hmul : q * (n / q) = n := Nat.mul_div_cancel' hdvd
      constructor
      · rw [add_comm, pow_succ']
        exact (mul_dvd_mul_left q h1).trans (dvd_of_eq hmul)
      · intro hcontr
        rw [show 1 + valQ q (n / q) + 1 = (valQ q (n / q) + 1) + 1 by omega, pow_succ'] at hcontr
        exact h2 ((mul_dvd_mul_iff_left (by omega : q ≠ 0)).mp
          (hcontr.trans (dvd_of_eq hmul.symm)))
    · rw [valQ_of_not_dvd hq hn hdvd]
      simpa using hdvd

private lemma valQ_pow {q : ℕ} (hq : 2 ≤ q) (L : ℕ) : valQ q (q ^ L) = L := by
  obtain ⟨h1, h2⟩ := valQ_spec hq (q ^ L) (pow_pos (by omega) L)
  have hle : valQ q (q ^ L) ≤ L := by
    by_contra hlt
    push Not at hlt
    have hpow : q ^ L < q ^ valQ q (q ^ L) := Nat.pow_lt_pow_right (by omega) hlt
    have hle' : q ^ valQ q (q ^ L) ≤ q ^ L := Nat.le_of_dvd (pow_pos (by omega) L) h1
    omega
  have hge : L ≤ valQ q (q ^ L) := by
    by_contra hlt
    push Not at hlt
    exact h2 (Nat.pow_dvd_pow q (by omega))
  omega

private lemma valQ_eq_of_dvd_iff {q L n₁ n₂ : ℕ} (hq : 2 ≤ q) (h1 : 0 < n₁) (h2 : 0 < n₂)
    (hnd1 : ¬ q ^ L ∣ n₁) (hnd2 : ¬ q ^ L ∣ n₂)
    (hiff : ∀ j ≤ L, q ^ j ∣ n₁ ↔ q ^ j ∣ n₂) :
    valQ q n₁ = valQ q n₂ := by
  obtain ⟨hd1, hnd1'⟩ := valQ_spec hq n₁ h1
  obtain ⟨hd2, hnd2'⟩ := valQ_spec hq n₂ h2
  have hv1 : valQ q n₁ < L := by
    by_contra hge
    exact hnd1 ((Nat.pow_dvd_pow q (by omega)).trans hd1)
  have hv2 : valQ q n₂ < L := by
    by_contra hge
    exact hnd2 ((Nat.pow_dvd_pow q (by omega)).trans hd2)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd2' : q ^ (valQ q n₁ + 1) ∣ n₂ := (Nat.pow_dvd_pow q (by omega)).trans hd2
    exact hnd1' ((hiff (valQ q n₁ + 1) (by omega)).mpr hd2')
  · have hd1' : q ^ (valQ q n₂ + 1) ∣ n₁ := (Nat.pow_dvd_pow q (by omega)).trans hd1
    exact hnd2' ((hiff (valQ q n₂ + 1) (by omega)).mp hd1')

private lemma digits_sum_succ {q : ℕ} (hq : 2 ≤ q) :
    ∀ X : ℕ, ((Nat.digits q (X + 1)).sum : ℤ) - ((Nat.digits q X).sum : ℤ) =
      1 - ((q : ℤ) - 1) * (valQ q (X + 1) : ℤ) := by
  intro X
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    have hq0 : 0 < q := by omega
    by_cases hdvd : q ∣ X + 1
    · have hXpos : 0 < X := by
        have hle := Nat.le_of_dvd (Nat.succ_pos X) hdvd
        omega
      have hXmod : X % q = q - 1 := by
        have hm := Nat.mod_lt X hq0
        have hmod0 : (X + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hdm := Nat.div_add_mod X q
        have : (X % q + 1) % q = 0 := by
          have : X + 1 = q * (X / q) + (X % q + 1) := by omega
          rw [this, Nat.mul_add_mod] at hmod0
          exact hmod0
        have hle : X % q + 1 ≤ q := by omega
        rcases lt_or_eq_of_le hle with hlt | heq
        · rw [Nat.mod_eq_of_lt hlt] at this; omega
        · omega
      have hX1div : (X + 1) / q = X / q + 1 := by
        have hdm := Nat.div_add_mod X q
        have h1 : X + 1 = q * (X / q + 1) := by rw [mul_add, mul_one]; omega
        rw [h1, Nat.mul_div_cancel_left _ hq0]
      have hXeq : X = q * (X / q) + (q - 1) := by
        have hdm := Nat.div_add_mod X q; omega
      have hX1eq : X + 1 = q * (X / q + 1) + 0 := by
        have hdm := Nat.div_add_mod X q; rw [mul_add, mul_one]; omega
      have hsX : (Nat.digits q X).sum = (q - 1) + (Nat.digits q (X / q)).sum := by
        conv_lhs => rw [hXeq]
        exact digits_sum_mul_add hq (X / q) (q - 1) (by omega)
      have hsX1 : (Nat.digits q (X + 1)).sum = (Nat.digits q (X / q + 1)).sum := by
        conv_lhs => rw [hX1eq]
        simpa using digits_sum_mul_add hq (X / q + 1) 0 hq0
      have hv : valQ q (X + 1) = 1 + valQ q (X / q + 1) := by
        rw [valQ_of_dvd hq (Nat.succ_pos X) hdvd, hX1div]
      have hih := ih (X / q) (Nat.div_lt_self hXpos (by omega))
      rw [hsX, hsX1, hv]
      have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      simp only [Nat.cast_add, hq1, Nat.cast_one]
      linarith
    · have hXmod_lt : X % q + 1 < q := by
        have hm := Nat.mod_lt X hq0
        by_contra hge
        have heq : X % q + 1 = q := by omega
        have hdm := Nat.div_add_mod X q
        apply hdvd
        exact ⟨X / q + 1, by rw [mul_add, mul_one]; omega⟩
      have hXeq : X = q * (X / q) + X % q := (Nat.div_add_mod X q).symm
      have hX1eq : X + 1 = q * (X / q) + (X % q + 1) := by omega
      have hsX : (Nat.digits q X).sum = X % q + (Nat.digits q (X / q)).sum := by
        conv_lhs => rw [hXeq]
        exact digits_sum_mul_add hq (X / q) (X % q) (Nat.mod_lt X hq0)
      have hsX1 : (Nat.digits q (X + 1)).sum = (X % q + 1) + (Nat.digits q (X / q)).sum := by
        conv_lhs => rw [hX1eq]
        exact digits_sum_mul_add hq (X / q) (X % q + 1) hXmod_lt
      rw [valQ_of_not_dvd hq (Nat.succ_pos X) hdvd, hsX, hsX1]
      push_cast; ring

private lemma iterConj_mul (k : ℕ) (z w : ℂ) :
    iterConj k (z * w) = iterConj k z * iterConj k w := by
  dsimp [iterConj]
  split_ifs <;> simp

private lemma iterConj_stdExp (k : ℕ) (x : ℝ) :
    iterConj k (CircleMethod.stdExp x) = CircleMethod.stdExp ((-1 : ℝ) ^ k * x) := by
  dsimp [iterConj]
  split_ifs with hev
  · rw [hev.neg_one_pow, one_mul]
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
    rw [hodd.neg_one_pow, neg_one_mul]
    exact CircleMethod.star_stdExp x

private lemma prod_iterConj_stdExp {s : ℕ} (f : (Fin s → Bool) → ℝ) :
    (∏ ε : Fin s → Bool, iterConj (hypercubeWeight ε) (CircleMethod.stdExp (f ε))) =
      CircleMethod.stdExp (∑ ε : Fin s → Bool, (-1 : ℝ) ^ hypercubeWeight ε * f ε) := by
  simp_rw [iterConj_stdExp]
  have hprod : ∀ (S : Finset (Fin s → Bool)),
      (∏ ε ∈ S, CircleMethod.stdExp ((-1 : ℝ) ^ hypercubeWeight ε * f ε)) =
        CircleMethod.stdExp (∑ ε ∈ S, (-1 : ℝ) ^ hypercubeWeight ε * f ε) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp [CircleMethod.stdExp_zero]
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, CircleMethod.stdExp_add]
  exact hprod Finset.univ

private lemma sum_neg_one_pow_hypercubeWeight {s : ℕ} (hs : 1 ≤ s) :
    (∑ ε : Fin s → Bool, (-1 : ℤ) ^ hypercubeWeight ε) = 0 := by
  let i₀ : Fin s := ⟨0, hs⟩
  let flip : (Fin s → Bool) → (Fin s → Bool) := fun ε ↦ Function.update ε i₀ (!ε i₀)
  have hflip_inv : Function.Involutive flip := by
    intro ε; ext i
    by_cases hi : i = i₀
    · subst hi; simp [flip]
    · simp [flip, hi]
  have hweight : ∀ ε : Fin s → Bool,
      (-1 : ℤ) ^ hypercubeWeight (flip ε) = -((-1 : ℤ) ^ hypercubeWeight ε) := by
    intro ε
    let S := Finset.univ.filter fun i : Fin s ↦ ε i = true
    let T := Finset.univ.filter fun i : Fin s ↦ flip ε i = true
    have hdiff : ∀ i : Fin s, i ≠ i₀ → (i ∈ T ↔ i ∈ S) := by
      intro i hi
      simp [S, T, flip, hi]
    cases hε : ε i₀ with
    | false =>
      have hiS : i₀ ∉ S := by simp [S, hε]
      have hTeq : T = insert i₀ S := by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [T, flip, hε]
        · simp [hdiff i hi, hi]
      have hcard : hypercubeWeight (flip ε) = hypercubeWeight ε + 1 := by
        rw [hypercubeWeight_def, hypercubeWeight_def]
        change T.card = S.card + 1
        rw [hTeq, Finset.card_insert_of_notMem hiS]
      rw [hcard, pow_succ]; ring
    | true =>
      have hiT : i₀ ∉ T := by simp [T, flip, hε]
      have hSeq : S = insert i₀ T := by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp [S, hε]
        · simp [hdiff i hi, hi]
      have hcard : hypercubeWeight ε = hypercubeWeight (flip ε) + 1 := by
        rw [hypercubeWeight_def, hypercubeWeight_def]
        change S.card = T.card + 1
        rw [hSeq, Finset.card_insert_of_notMem hiT]
      rw [hcard, pow_succ]; ring
  have hsum : (∑ ε : Fin s → Bool, (-1 : ℤ) ^ hypercubeWeight (flip ε)) =
      ∑ ε : Fin s → Bool, (-1 : ℤ) ^ hypercubeWeight ε :=
    Fintype.sum_equiv hflip_inv.toPerm _ _ fun _ ↦ rfl
  simp_rw [hweight, Finset.sum_neg_distrib] at hsum
  omega

private lemma norm_stdExp_add_stdExp_le (u v : ℝ) :
    ‖CircleMethod.stdExp u + CircleMethod.stdExp v‖ ≤ 2 - 4 * Real.distInt (v - u) ^ 2 := by
  have hfact : CircleMethod.stdExp u + CircleMethod.stdExp v =
      CircleMethod.stdExp u * (1 + CircleMethod.stdExp (v - u)) := by
    rw [mul_add, mul_one, ← CircleMethod.stdExp_add, add_sub_cancel]
  rw [hfact, norm_mul, CircleMethod.norm_stdExp, one_mul]
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (v - u)
  let y : ℝ := v - u - (m : ℝ)
  let t : ℝ := Real.distInt (v - u)
  have ht_eq : t = |y| := hm
  have ht_nn : 0 ≤ t := Real.distInt_nonneg _
  have ht_half : t ≤ 1 / 2 := Real.distInt_le_half _
  have hstd_eq : CircleMethod.stdExp (v - u) = CircleMethod.stdExp y := by
    exact (CircleMethod.stdExp_sub_intCast (v - u) m).symm
  rw [hstd_eq]
  have hnorm_sq : ‖(1 : ℂ) + CircleMethod.stdExp y‖ ^ 2 = (2 * Real.cos (Real.pi * t)) ^ 2 := by
    rw [CircleMethod.stdExp_def, show (2 * Real.pi * Complex.I * (y : ℂ)) =
        (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      mul_one, sub_zero, add_zero, Complex.add_im, Complex.one_im, Complex.cos_ofReal_im,
      Complex.mul_im, zero_add]
    have hcs : Real.cos (2 * Real.pi * y) ^ 2 + Real.sin (2 * Real.pi * y) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hdbl : Real.cos (2 * Real.pi * y) = 2 * Real.cos (Real.pi * y) ^ 2 - 1 := by
      have := Real.cos_two_mul (Real.pi * y)
      rwa [show 2 * (Real.pi * y) = 2 * Real.pi * y by ring] at this
    have hcos_abs : Real.cos (Real.pi * y) = Real.cos (Real.pi * t) := by
      rw [ht_eq]
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]
      · rw [abs_of_nonpos hy, mul_neg, Real.cos_neg]
    rw [← hcos_abs]
    nlinarith [hcs, hdbl]
  have hcos_nn : 0 ≤ Real.cos (Real.pi * t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hnorm_eq : ‖(1 : ℂ) + CircleMethod.stdExp y‖ = 2 * Real.cos (Real.pi * t) := by
    have h1 := congrArg Real.sqrt hnorm_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by linarith)] at h1
    exact h1
  rw [hnorm_eq]
  have hsin_ge : t ≤ Real.sin (Real.pi * t / 2) := by
    have h := Real.mul_le_sin (x := Real.pi * t / 2)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsimp : 2 / Real.pi * (Real.pi * t / 2) = t := by field_simp
    rwa [hsimp] at h
  have hsin_sq : t ^ 2 ≤ Real.sin (Real.pi * t / 2) ^ 2 :=
    pow_le_pow_left₀ ht_nn hsin_ge 2
  have hhalf : Real.cos (Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (Real.pi * t / 2)
    have h2 := Real.sin_sq_add_cos_sq (Real.pi * t / 2)
    have harg : 2 * (Real.pi * t / 2) = Real.pi * t := by ring
    rw [harg] at h1
    linarith
  linarith

private lemma norm_four_stdExp_le (u₁ v₁ u₂ v₂ α : ℝ) (D : ℤ)
    (h1 : v₁ - u₁ = -(D : ℝ) * α) (h2 : v₂ - u₂ = -((D + 1 : ℤ) : ℝ) * α) :
    ‖CircleMethod.stdExp u₁ + CircleMethod.stdExp v₁ +
      CircleMethod.stdExp u₂ + CircleMethod.stdExp v₂‖ ≤ 4 - 2 * Real.distInt α ^ 2 := by
  have htri : ‖CircleMethod.stdExp u₁ + CircleMethod.stdExp v₁ +
      CircleMethod.stdExp u₂ + CircleMethod.stdExp v₂‖ ≤
      ‖CircleMethod.stdExp u₁ + CircleMethod.stdExp v₁‖ +
        ‖CircleMethod.stdExp u₂ + CircleMethod.stdExp v₂‖ := by
    rw [add_assoc]
    exact norm_add_le _ _
  have hb1 := norm_stdExp_add_stdExp_le u₁ v₁
  have hb2 := norm_stdExp_add_stdExp_le u₂ v₂
  rw [h1, neg_mul, Real.distInt_neg] at hb1
  rw [h2, neg_mul, Real.distInt_neg] at hb2
  have hsub : Real.distInt α ≤
      Real.distInt (((D + 1 : ℤ) : ℝ) * α) + Real.distInt ((D : ℝ) * α) := by
    have hα : α = ((D + 1 : ℤ) : ℝ) * α + -((D : ℝ) * α) := by push_cast; ring
    conv_lhs => rw [hα]
    simpa [Real.distInt_neg] using
      Real.distInt_add_le (((D + 1 : ℤ) : ℝ) * α) (-((D : ℝ) * α))
  have hsq : 2 * Real.distInt α ^ 2 ≤
      4 * Real.distInt (((D + 1 : ℤ) : ℝ) * α) ^ 2 + 4 * Real.distInt ((D : ℝ) * α) ^ 2 := by
    have hnn := Real.distInt_nonneg α
    nlinarith [sq_nonneg (Real.distInt (((D + 1 : ℤ) : ℝ) * α) - Real.distInt ((D : ℝ) * α))]
  linarith

private noncomputable def gowersCarryAvg (q s M : ℕ) (θ : ℝ)
    (γ : (Fin s → Bool) → Fin (s + 1)) : ℂ :=
  ((1 : ℂ) / ((q : ℂ) ^ (M * (s + 1)))) *
    ∑ n ∈ Finset.range (q ^ M),
      ∑ r ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (q ^ M)),
        ∏ ε : Fin s → Bool,
          iterConj (hypercubeWeight ε)
            (CircleMethod.stdExp
              (θ * (digitSumTrunc q M (n + hypercubeShift ε r + (γ ε : ℕ)) : ℝ)))

private lemma gowersCarryAvg_zero (q s M : ℕ) (θ : ℝ) :
    gowersCarryAvg q s M θ (fun _ ↦ 0) = digitSumGowersAvg q s M θ := by
  simp [gowersCarryAvg, digitSumGowersAvg]

private lemma norm_gowersCarryAvg_le_one {q : ℕ} (hq : 2 ≤ q) (s M : ℕ) (θ : ℝ)
    (γ : (Fin s → Bool) → Fin (s + 1)) :
    ‖gowersCarryAvg q s M θ γ‖ ≤ 1 := by
  rw [gowersCarryAvg, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
  have hq_pos : (0 : ℝ) < (q : ℝ) ^ (M * (s + 1)) := by positivity
  have hterm (n : ℕ) (r : Fin s → ℕ) :
      ‖∏ ε : Fin s → Bool, iterConj (hypercubeWeight ε)
        (CircleMethod.stdExp
          (θ * (digitSumTrunc q M (n + hypercubeShift ε r + (γ ε : ℕ)) : ℝ)))‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun ε _ ↦ ?_
    rw [norm_iterConj, CircleMethod.norm_stdExp]
  have hsum_le :
      ‖∑ n ∈ Finset.range (q ^ M),
        ∑ r ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (q ^ M)),
          ∏ ε : Fin s → Bool, iterConj (hypercubeWeight ε)
            (CircleMethod.stdExp
              (θ * (digitSumTrunc q M (n + hypercubeShift ε r + (γ ε : ℕ)) : ℝ)))‖ ≤
        (q : ℝ) ^ (M * (s + 1)) := by
    calc
      _ ≤ ∑ n ∈ Finset.range (q ^ M),
            ‖∑ r ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (q ^ M)),
              ∏ ε : Fin s → Bool, iterConj (hypercubeWeight ε)
                (CircleMethod.stdExp
                  (θ * (digitSumTrunc q M (n + hypercubeShift ε r + (γ ε : ℕ)) : ℝ)))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range (q ^ M),
            ∑ _r ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (q ^ M)), (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        calc
          _ ≤ ∑ r ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (q ^ M)),
                ‖∏ ε : Fin s → Bool, iterConj (hypercubeWeight ε)
                  (CircleMethod.stdExp
                    (θ * (digitSumTrunc q M (n + hypercubeShift ε r + (γ ε : ℕ)) : ℝ)))‖ :=
            norm_sum_le _ _
          _ = ∑ _r ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (q ^ M)), (1 : ℝ) :=
            Finset.sum_congr rfl fun r _ ↦ hterm n r
      _ = (q : ℝ) ^ (M * (s + 1)) := by
        simp only [Finset.sum_const, Finset.card_range, Fintype.card_piFinset,
          nsmul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        push_cast
        rw [← pow_mul, ← pow_add]
        congr 1; ring
  calc
    1 / (q : ℝ) ^ (M * (s + 1)) * _ ≤ 1 / (q : ℝ) ^ (M * (s + 1)) * (q : ℝ) ^ (M * (s + 1)) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 := one_div_mul_cancel hq_pos.ne'

private def carryNext (q s k : ℕ) (γ : (Fin s → Bool) → Fin (s + 1)) (A : ℕ) (B : Fin s → ℕ) :
    (Fin s → Bool) → Fin (s + 1) :=
  fun ε ↦ ⟨min s ((A + hypercubeShift ε B + (γ ε : ℕ)) / q ^ k),
    Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

private lemma carryNext_val_of_lt {q s k : ℕ} (hq : 2 ≤ q)
    (γ : (Fin s → Bool) → Fin (s + 1)) {A : ℕ} {B : Fin s → ℕ}
    (hA : A < q ^ k) (hB : ∀ i, B i < q ^ k) (ε : Fin s → Bool) :
    (carryNext q s k γ A B ε : ℕ) = (A + hypercubeShift ε B + (γ ε : ℕ)) / q ^ k := by
  have hqk : 0 < q ^ k := pow_pos (by omega) k
  have hshift : hypercubeShift ε B ≤ s * (q ^ k - 1) := by
    rw [hypercubeShift_def]
    calc
      ∑ i : Fin s, (if ε i then B i else 0) ≤ ∑ _i : Fin s, (q ^ k - 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs
        · exact Nat.le_sub_one_of_lt (hB i)
        · exact Nat.zero_le _
      _ = s * (q ^ k - 1) := by simp
  have hγ : (γ ε : ℕ) ≤ s := Nat.le_of_lt_succ (γ ε).isLt
  have hlt : A + hypercubeShift ε B + (γ ε : ℕ) < (s + 1) * q ^ k := by
    have hA1 : A ≤ q ^ k - 1 := Nat.le_sub_one_of_lt hA
    have h1 : (s + 1) * (q ^ k - 1) + s < (s + 1) * q ^ k := by
      have : (s + 1) * (q ^ k - 1) + (s + 1) = (s + 1) * q ^ k := by
        rw [← mul_add_one, Nat.sub_add_cancel hqk]
      omega
    linarith
  have hdiv_le : (A + hypercubeShift ε B + (γ ε : ℕ)) / q ^ k ≤ s := by
    have hlt' : (A + hypercubeShift ε B + (γ ε : ℕ)) / q ^ k < s + 1 :=
      (Nat.div_lt_iff_lt_mul hqk).mpr hlt
    omega
  simp [carryNext, Nat.min_eq_right hdiv_le]

private def stepPhase (q s k : ℕ) (γ : (Fin s → Bool) → Fin (s + 1)) (A : ℕ) (B : Fin s → ℕ) : ℤ :=
  ∑ ε : Fin s → Bool,
    (-1 : ℤ) ^ hypercubeWeight ε * (digitSumTrunc q k (A + hypercubeShift ε B + (γ ε : ℕ)) : ℤ)

private lemma sum_range_pow_add {α : Type*} [AddCommMonoid α] {q : ℕ} (hq : 0 < q) (M k : ℕ)
    (f : ℕ → α) :
    (∑ n ∈ Finset.range (q ^ (M + k)), f n) =
      ∑ A ∈ Finset.range (q ^ k), ∑ n' ∈ Finset.range (q ^ M), f (q ^ k * n' + A) := by
  have hqk : 0 < q ^ k := pow_pos hq k
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ ↦ q ^ k * p.2 + p.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro p hp
    obtain ⟨hA, hn'⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at hA hn' ⊢
    have hpow : q ^ (M + k) = q ^ k * q ^ M := by rw [pow_add, mul_comm]
    have h1 : q ^ k * p.2 + q ^ k ≤ q ^ k * q ^ M := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hn'
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hA₁, _⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hA₂, _⟩ := Finset.mem_product.mp hp₂
    rw [Finset.mem_range] at hA₁ hA₂
    have hmod := congrArg (· % q ^ k) heq
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hA₁, Nat.mod_eq_of_lt hA₂] at hmod
    have hdiv := congrArg (· / q ^ k) heq
    simp only [Nat.mul_add_div hqk, Nat.div_eq_of_lt hA₁, Nat.div_eq_of_lt hA₂, add_zero] at hdiv
    exact Prod.ext hmod hdiv
  · intro n hn
    rw [Finset.mem_range] at hn
    refine ⟨(n % q ^ k, n / q ^ k), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hqk),
      Finset.mem_range.mpr ?_⟩, Nat.div_add_mod n (q ^ k)⟩
    rw [Nat.div_lt_iff_lt_mul hqk]
    simpa [pow_add] using hn

private lemma sum_piFinset_range_pow_add {α : Type*} [AddCommMonoid α] {q : ℕ} (hq : 0 < q)
    (s M k : ℕ) (f : (Fin s → ℕ) → α) :
    (∑ r ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (q ^ (M + k))), f r) =
      ∑ B ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (q ^ k)),
        ∑ r' ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (q ^ M)),
          f (fun i ↦ q ^ k * r' i + B i) := by
  have hqk : 0 < q ^ k := pow_pos hq k
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ i ↦ q ^ k * p.2 i + p.1 i) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro p hp
    obtain ⟨hB, hr'⟩ := Finset.mem_product.mp hp
    rw [Fintype.mem_piFinset] at hB hr' ⊢
    intro i
    have hBi := Finset.mem_range.mp (hB i)
    have hr'i := Finset.mem_range.mp (hr' i)
    have hpow : q ^ (M + k) = q ^ k * q ^ M := by rw [pow_add, mul_comm]
    have h1 : q ^ k * p.2 i + q ^ k ≤ q ^ k * q ^ M := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hr'i
    rw [Finset.mem_range]; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨hB₁, _⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hB₂, _⟩ := Finset.mem_product.mp hp₂
    rw [Fintype.mem_piFinset] at hB₁ hB₂
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · have h1 := Finset.mem_range.mp (hB₁ i)
      have h2 := Finset.mem_range.mp (hB₂ i)
      have hmod := congrArg (fun g ↦ g i % q ^ k) heq
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hmod
    · have h1 := Finset.mem_range.mp (hB₁ i)
      have h2 := Finset.mem_range.mp (hB₂ i)
      have hdiv := congrArg (fun g ↦ g i / q ^ k) heq
      simpa [Nat.mul_add_div hqk, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2] using hdiv
  · intro r hr
    rw [Fintype.mem_piFinset] at hr
    refine ⟨(fun i ↦ r i % q ^ k, fun i ↦ r i / q ^ k), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Fintype.mem_piFinset]
      exact fun i ↦ Finset.mem_range.mpr (Nat.mod_lt (r i) hqk)
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hqk]
      simpa [pow_add] using Finset.mem_range.mp (hr i)
    · funext i
      exact Nat.div_add_mod (r i) (q ^ k)

private lemma gowersCarryAvg_add {q s : ℕ} (hq : 2 ≤ q) (M k : ℕ) (θ : ℝ)
    (γ : (Fin s → Bool) → Fin (s + 1)) :
    gowersCarryAvg q s (M + k) θ γ =
      ((1 : ℂ) / ((q : ℂ) ^ (k * (s + 1)))) *
        ∑ p ∈ Finset.range (q ^ k) ×ˢ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (q ^ k)),
          CircleMethod.stdExp (θ * (stepPhase q s k γ p.1 p.2 : ℝ)) *
            gowersCarryAvg q s M θ (carryNext q s k γ p.1 p.2) := by
  have hnorm_split : ((1 : ℂ) / ((q : ℂ) ^ ((M + k) * (s + 1)))) =
      ((1 : ℂ) / ((q : ℂ) ^ (k * (s + 1)))) * ((1 : ℂ) / ((q : ℂ) ^ (M * (s + 1)))) := by
    rw [one_div_mul_one_div, ← pow_add]
    congr 2; ring
  have hq0 : 0 < q := by omega
  rw [gowersCarryAvg, hnorm_split, sum_range_pow_add hq0]
  simp_rw [sum_piFinset_range_pow_add hq0]
  rw [Finset.sum_product, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hA_lt : A < q ^ k := Finset.mem_range.mp hA
  have hB_lt : ∀ i, B i < q ^ k := fun i ↦ Finset.mem_range.mp ((Fintype.mem_piFinset.mp hB) i)
  have hterm (n' : ℕ) (r' : Fin s → ℕ) :
      (∏ ε : Fin s → Bool, iterConj (hypercubeWeight ε)
        (CircleMethod.stdExp (θ * (digitSumTrunc q (M + k)
          (q ^ k * n' + A + hypercubeShift ε (fun i ↦ q ^ k * r' i + B i) + (γ ε : ℕ)) : ℝ)))) =
      CircleMethod.stdExp (θ * (stepPhase q s k γ A B : ℝ)) *
        (∏ ε : Fin s → Bool, iterConj (hypercubeWeight ε)
          (CircleMethod.stdExp (θ * (digitSumTrunc q M
            (n' + hypercubeShift ε r' + (carryNext q s k γ A B ε : ℕ)) : ℝ)))) := by
    have hsplit (ε : Fin s → Bool) :
        digitSumTrunc q (M + k)
          (q ^ k * n' + A + hypercubeShift ε (fun i ↦ q ^ k * r' i + B i) + (γ ε : ℕ)) =
        digitSumTrunc q M (n' + hypercubeShift ε r' + (carryNext q s k γ A B ε : ℕ)) +
          digitSumTrunc q k (A + hypercubeShift ε B + (γ ε : ℕ)) := by
      have hshift_eq : hypercubeShift ε (fun i ↦ q ^ k * r' i + B i) =
          q ^ k * hypercubeShift ε r' + hypercubeShift ε B := by
        simp only [hypercubeShift_def, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
      let Z := A + hypercubeShift ε B + (γ ε : ℕ)
      have hZdiv := Nat.div_add_mod Z (q ^ k)
      have hcarry := carryNext_val_of_lt hq γ hA_lt hB_lt ε
      have harg : q ^ k * n' + A + hypercubeShift ε (fun i ↦ q ^ k * r' i + B i) + (γ ε : ℕ) =
          q ^ k * (n' + hypercubeShift ε r' + (carryNext q s k γ A B ε : ℕ)) + Z % q ^ k := by
        rw [hshift_eq, hcarry, mul_add, mul_add]
        dsimp [Z] at hZdiv ⊢
        linarith [hZdiv]
      rw [harg, digitSumTrunc_pow_mul_add hq M k _ _ (Nat.mod_lt Z (pow_pos (by omega) k)),
        digitSumTrunc_mod]
    have hprod_split :
        (∏ ε : Fin s → Bool, iterConj (hypercubeWeight ε)
          (CircleMethod.stdExp (θ * (digitSumTrunc q (M + k)
            (q ^ k * n' + A + hypercubeShift ε (fun i ↦ q ^ k * r' i + B i) + (γ ε : ℕ)) : ℝ)))) =
      (∏ ε : Fin s → Bool, iterConj (hypercubeWeight ε)
        (CircleMethod.stdExp (θ * (digitSumTrunc q k
          (A + hypercubeShift ε B + (γ ε : ℕ)) : ℝ)))) *
      (∏ ε : Fin s → Bool, iterConj (hypercubeWeight ε)
        (CircleMethod.stdExp (θ * (digitSumTrunc q M
          (n' + hypercubeShift ε r' + (carryNext q s k γ A B ε : ℕ)) : ℝ)))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ε _ ↦ ?_
      rw [hsplit ε, Nat.cast_add, mul_add, add_comm, CircleMethod.stdExp_add, iterConj_mul]
    rw [hprod_split, prod_iterConj_stdExp]
    congr 2
    rw [stepPhase, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [gowersCarryAvg]
  ring

private lemma geom_sum_pow_le {q : ℕ} (hq : 2 ≤ q) (m s : ℕ) :
    (∑ i : Fin s, q ^ (m + 1 + i.1)) ≤ q ^ (m + s + 1) - q ^ (m + 1) := by
  have h1 : (q - 1) * (∑ i : Fin s, q ^ (m + 1 + i.1)) = q ^ (m + s + 1) - q ^ (m + 1) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hpow1 : q ^ (m + 1) ≤ q ^ (m + s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow2 : (q - 1) * q ^ (m + 1 + s) = q ^ (m + (s + 1) + 1) - q ^ (m + s + 1) := by
        have hq3 : m + 1 + s = m + s + 1 := by omega
        rw [hq3]
        have hq1 : (q - 1) * q ^ (m + s + 1) + q ^ (m + s + 1) = q * q ^ (m + s + 1) := by
          rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
        have hq2 : q * q ^ (m + s + 1) = q ^ (m + (s + 1) + 1) := by
          rw [← pow_succ']; congr 1
        omega
      rw [hpow2]
      have hpow3 : q ^ (m + s + 1) ≤ q ^ (m + (s + 1) + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hge : 1 ≤ q - 1 := by omega
  calc
    (∑ i : Fin s, q ^ (m + 1 + i.1)) = 1 * (∑ i : Fin s, q ^ (m + 1 + i.1)) := (one_mul _).symm
    _ ≤ (q - 1) * (∑ i : Fin s, q ^ (m + 1 + i.1)) := Nat.mul_le_mul_right _ hge
    _ = q ^ (m + s + 1) - q ^ (m + 1) := h1

private lemma norm_gowersCarryAvg_add_step {q s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) (M : ℕ) (θ : ℝ)
    (γ : (Fin s → Bool) → Fin (s + 1)) {S : ℝ}
    (hS : ∀ η, ‖gowersCarryAvg q s M θ η‖ ≤ S) :
    let k := 2 * s + 4
    ‖gowersCarryAvg q s (M + k) θ γ‖ ≤
      (1 - (2 / ((q : ℝ) ^ (k * (s + 1)))) * Real.distInt (((q : ℝ) - 1) * θ) ^ 2) * S := by
  intro k
  let m : ℕ := s + 1
  let L : ℕ := 2 * s + 2
  have hk_eq : k = L + 2 := by omega
  have hL_eq : L = m + s + 1 := by omega
  let ε₀ : Fin s → Bool := fun _ ↦ false
  have hs_lt_qm : s < q ^ m := by
    have h2 : m < 2 ^ m := Nat.lt_two_pow_self
    have hpow : 2 ^ m ≤ q ^ m := Nat.pow_le_pow_left hq m
    omega
  have hγ_le (ε : Fin s → Bool) : (γ ε : ℕ) ≤ s := Nat.le_of_lt_succ (γ ε).isLt
  have hqm_lt_qL : q ^ m < q ^ L := Nat.pow_lt_pow_right (by omega) (by omega)
  have hqm1_lt_qL : q ^ (m + 1) ≤ q ^ L := Nat.pow_le_pow_right (by omega) (by omega)
  have hγ0_lt_qL : (γ ε₀ : ℕ) + 1 < q ^ L := by
    have := hγ_le ε₀; omega
  let A₁ : ℕ := q ^ L - 1 - (γ ε₀ : ℕ)
  let A₁' : ℕ := A₁ + 1
  let A₂ : ℕ := q ^ (L + 1) - 1 - (γ ε₀ : ℕ)
  let A₂' : ℕ := A₂ + 1
  let B : Fin s → ℕ := fun i ↦ q ^ (m + 1 + i.1)
  have hA₁'_eq : A₁' + (γ ε₀ : ℕ) = q ^ L := by dsimp [A₁', A₁]; omega
  have hA₂'_eq : A₂' + (γ ε₀ : ℕ) = q ^ (L + 1) := by
    have : q ^ L < q ^ (L + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    dsimp [A₂', A₂]; omega
  have hA_ord1 : A₁ < A₁' := Nat.lt_succ_self A₁
  have hA_ord2 : A₁' < A₂ := by
    have h1 : q ^ L + 1 < q ^ (L + 1) := by
      have : 2 * q ^ L ≤ q ^ (L + 1) := by
        calc 2 * q ^ L ≤ q * q ^ L := Nat.mul_le_mul_right (q ^ L) hq
          _ = q ^ (L + 1) := by ring
      have hqL : 2 ≤ q ^ L := by
        have := Nat.pow_le_pow_left hq L
        have h2 : 2 ≤ 2 ^ L := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      omega
    dsimp [A₁', A₁, A₂]; omega
  have hA_ord3 : A₂ < A₂' := Nat.lt_succ_self A₂
  have hB_sum : ∑ i : Fin s, B i ≤ q ^ L - q ^ (m + 1) := by
    simpa [B, hL_eq] using geom_sum_pow_le hq m s
  have hshift_le (ε : Fin s → Bool) : hypercubeShift ε B ≤ q ^ L - q ^ (m + 1) := by
    calc
      hypercubeShift ε B ≤ ∑ i : Fin s, B i := by
        rw [hypercubeShift_def]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs <;> omega
      _ ≤ q ^ L - q ^ (m + 1) := hB_sum
  have hmax_lt (A : ℕ) (hA : A ≤ A₂') (ε : Fin s → Bool) :
      A + hypercubeShift ε B + (γ ε : ℕ) < q ^ k := by
    have hA2_le : A₂' ≤ q ^ (L + 1) := by dsimp [A₂', A₂]; omega
    have hsh := hshift_le ε
    have hγe := hγ_le ε
    have hqm1 : s < q ^ (m + 1) := by
      have : q ^ m < q ^ (m + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hqL1 : q ^ L < q ^ (L + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hqk_ge : 2 * q ^ (L + 1) ≤ q ^ k := by
      calc 2 * q ^ (L + 1) ≤ q * q ^ (L + 1) := Nat.mul_le_mul_right (q ^ (L + 1)) hq
        _ = q ^ (L + 1 + 1) := by ring
        _ = q ^ k := by rw [hk_eq]
    omega
  have hB_lt (i : Fin s) : B i < q ^ k := by
    exact Nat.pow_lt_pow_right (by omega) (by have := i.isLt; omega)
  let P : Finset (ℕ × (Fin s → ℕ)) :=
    Finset.range (q ^ k) ×ˢ Fintype.piFinset (fun _ : Fin s ↦ Finset.range (q ^ k))
  let p₁ : ℕ × (Fin s → ℕ) := (A₁, B)
  let p₁' : ℕ × (Fin s → ℕ) := (A₁', B)
  let p₂ : ℕ × (Fin s → ℕ) := (A₂, B)
  let p₂' : ℕ × (Fin s → ℕ) := (A₂', B)
  have hp_mem (A : ℕ) (hA : A ≤ A₂') : (A, B) ∈ P := by
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hB_lt i)⟩
    have := hmax_lt A hA ε₀; omega
  have hcarry_zero (A : ℕ) (hA : A ≤ A₂') : carryNext q s k γ A B = fun _ ↦ 0 := by
    ext ε
    have hlt := hmax_lt A hA ε
    have hA_lt : A < q ^ k := by omega
    rw [carryNext_val_of_lt hq γ hA_lt hB_lt ε, Nat.div_eq_of_lt hlt]
    rfl
  -- Compute the phase differences Φ(A₁', B) - Φ(A₁, B) and Φ(A₂', B) - Φ(A₂, B).
  have hphase_diff (A : ℕ) (hA : A + 1 ≤ A₂') :
      stepPhase q s k γ (A + 1) B - stepPhase q s k γ A B =
        -((q : ℤ) - 1) * ∑ ε : Fin s → Bool,
          (-1 : ℤ) ^ hypercubeWeight ε * (valQ q (A + 1 + hypercubeShift ε B + (γ ε : ℕ)) : ℤ) := by
    rw [stepPhase, stepPhase, ← Finset.sum_sub_distrib]
    have hterm (ε : Fin s → Bool) :
        (-1 : ℤ) ^ hypercubeWeight ε *
            (digitSumTrunc q k (A + 1 + hypercubeShift ε B + (γ ε : ℕ)) : ℤ) -
          (-1 : ℤ) ^ hypercubeWeight ε *
            (digitSumTrunc q k (A + hypercubeShift ε B + (γ ε : ℕ)) : ℤ) =
        (-1 : ℤ) ^ hypercubeWeight ε -
          ((q : ℤ) - 1) * ((-1 : ℤ) ^ hypercubeWeight ε *
            (valQ q (A + 1 + hypercubeShift ε B + (γ ε : ℕ)) : ℤ)) := by
      have hlt1 := hmax_lt (A + 1) hA ε
      have hlt0 := hmax_lt A (by omega) ε
      rw [digitSumTrunc_def, digitSumTrunc_def, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt0]
      have harg : A + 1 + hypercubeShift ε B + (γ ε : ℕ) =
          (A + hypercubeShift ε B + (γ ε : ℕ)) + 1 := by omega
      rw [harg, ← mul_sub, digits_sum_succ hq]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_neg_one_pow_hypercubeWeight hs, zero_sub, neg_mul]
  let D₁ : ℤ := ∑ ε : Fin s → Bool,
    (-1 : ℤ) ^ hypercubeWeight ε * (valQ q (A₁' + hypercubeShift ε B + (γ ε : ℕ)) : ℤ)
  let D₂ : ℤ := ∑ ε : Fin s → Bool,
    (-1 : ℤ) ^ hypercubeWeight ε * (valQ q (A₂' + hypercubeShift ε B + (γ ε : ℕ)) : ℤ)
  have hD_diff : D₂ = D₁ + 1 := by
    have hterm_eq : ∀ ε : Fin s → Bool, ε ≠ ε₀ →
        valQ q (A₂' + hypercubeShift ε B + (γ ε : ℕ)) =
          valQ q (A₁' + hypercubeShift ε B + (γ ε : ℕ)) := by
      intro ε hne
      have hex : ∃ i : Fin s, ε i = true := by
        by_contra hall
        push Not at hall
        apply hne; ext i
        cases h : ε i
        · rfl
        · exact absurd h (hall i)
      obtain ⟨i₀, hi₀⟩ := hex
      have hsh_ge : q ^ (m + 1) ≤ hypercubeShift ε B := by
        rw [hypercubeShift_def]
        have hle1 : (if ε i₀ then B i₀ else 0) ≤ ∑ i : Fin s, (if ε i then B i else 0) :=
          Finset.single_le_sum (f := fun i : Fin s ↦ if ε i then B i else 0)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
        have hBi₀ : q ^ (m + 1) ≤ B i₀ := Nat.pow_le_pow_right (by omega) (by omega)
        simp only [hi₀, ↓reduceIte] at hle1
        omega
      let Y₁ := A₁' + hypercubeShift ε B + (γ ε : ℕ)
      let Y₂ := A₂' + hypercubeShift ε B + (γ ε : ℕ)
      have hqm1 : s < q ^ (m + 1) := by
        have : q ^ m < q ^ (m + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      have hY1_gt : q ^ L < Y₁ := by
        have hγ0 := hγ_le ε₀
        dsimp [Y₁]; omega
      have hY1_lt : Y₁ < 2 * q ^ L := by
        have hsh := hshift_le ε
        have hγe := hγ_le ε
        dsimp [Y₁]; omega
      have hY2_eq : Y₂ = Y₁ + (q - 1) * q ^ L := by
        have hqL1 : q ^ (L + 1) = q ^ L + (q - 1) * q ^ L := by
          rw [pow_succ', add_comm (q ^ L), ← add_one_mul, Nat.sub_add_cancel (by omega)]
        dsimp [Y₁, Y₂]; omega
      have hnd1 : ¬ q ^ L ∣ Y₁ := by
        rintro ⟨t, ht⟩
        rcases t with _ | _ | t
        · omega
        · omega
        · have hge2 : 2 * q ^ L ≤ q ^ L * (t + 1 + 1) := by
            calc 2 * q ^ L = q ^ L * 2 := by ring
              _ ≤ q ^ L * (t + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
          omega
      have hnd2 : ¬ q ^ L ∣ Y₂ := by
        intro hd
        apply hnd1
        rw [hY2_eq] at hd
        exact (Nat.dvd_add_left (dvd_mul_left (q ^ L) (q - 1))).mp hd
      refine valQ_eq_of_dvd_iff hq (by omega) (by omega) hnd2 hnd1 fun j hj ↦ ?_
      have hpow_dvd : q ^ j ∣ (q - 1) * q ^ L :=
        (Nat.pow_dvd_pow q hj).trans (dvd_mul_left _ _)
      change q ^ j ∣ Y₂ ↔ q ^ j ∣ Y₁
      rw [hY2_eq, Nat.dvd_add_left hpow_dvd]
    have hε₀_1 : A₁' + hypercubeShift ε₀ B + (γ ε₀ : ℕ) = q ^ L := by
      have hsh0 : hypercubeShift ε₀ B = 0 := by simp [hypercubeShift, ε₀]
      omega
    have hε₀_2 : A₂' + hypercubeShift ε₀ B + (γ ε₀ : ℕ) = q ^ (L + 1) := by
      have hsh0 : hypercubeShift ε₀ B = 0 := by simp [hypercubeShift, ε₀]
      omega
    have hw0 : hypercubeWeight ε₀ = 0 := by simp [hypercubeWeight, ε₀]
    dsimp [D₁, D₂]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ε₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ε₀)]
    have hrest :
        (∑ x ∈ Finset.univ.erase ε₀,
          (-1 : ℤ) ^ hypercubeWeight x * (valQ q (A₂' + hypercubeShift x B + (γ x : ℕ)) : ℤ)) =
        (∑ x ∈ Finset.univ.erase ε₀,
          (-1 : ℤ) ^ hypercubeWeight x * (valQ q (A₁' + hypercubeShift x B + (γ x : ℕ)) : ℤ)) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [hterm_eq x (Finset.ne_of_mem_erase hx)]
    rw [hrest, hε₀_1, hε₀_2, valQ_pow hq L, valQ_pow hq (L + 1), hw0]
    push_cast; ring
  -- Split P into the 4 special pairs Q4 and the complement P \ Q4.
  let Q4 : Finset (ℕ × (Fin s → ℕ)) := {p₁, p₁', p₂, p₂'}
  have hQ4_sub : Q4 ⊆ P := by
    intro p hp
    simp only [Q4, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hp_mem A₁ (by omega)
    · exact hp_mem A₁' (by omega)
    · exact hp_mem A₂ (by omega)
    · exact hp_mem A₂' le_rfl
  have hne12 : p₁ ≠ p₁' := fun h ↦ by have := congrArg Prod.fst h; dsimp [p₁, p₁'] at this; omega
  have hne13 : p₁ ≠ p₂ := fun h ↦ by have := congrArg Prod.fst h; dsimp [p₁, p₂] at this; omega
  have hne14 : p₁ ≠ p₂' := fun h ↦ by have := congrArg Prod.fst h; dsimp [p₁, p₂'] at this; omega
  have hne23 : p₁' ≠ p₂ := fun h ↦ by have := congrArg Prod.fst h; dsimp [p₁', p₂] at this; omega
  have hne24 : p₁' ≠ p₂' := fun h ↦ by have := congrArg Prod.fst h; dsimp [p₁', p₂'] at this; omega
  have hne34 : p₂ ≠ p₂' := fun h ↦ by have := congrArg Prod.fst h; dsimp [p₂, p₂'] at this; omega
  have hQ4_card : Q4.card = 4 := by
    dsimp [Q4]
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13, hne14]),
      Finset.card_insert_of_notMem (by simp [hne23, hne24]),
      Finset.card_insert_of_notMem (by simp [hne34]), Finset.card_singleton]
  have hP_card : P.card = q ^ (k * (s + 1)) := by
    dsimp [P]
    rw [Finset.card_product, Finset.card_range, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.card_range, ← pow_mul, ← pow_add]
    congr 1; ring
  let F : ℕ × (Fin s → ℕ) → ℂ := fun p ↦
    CircleMethod.stdExp (θ * (stepPhase q s k γ p.1 p.2 : ℝ)) *
      gowersCarryAvg q s M θ (carryNext q s k γ p.1 p.2)
  have hsum_split : (∑ p ∈ P, F p) = (∑ p ∈ Q4, F p) + (∑ p ∈ P \ Q4, F p) :=
    (Finset.sum_sdiff hQ4_sub).symm.trans (add_comm _ _)
  have hQ4_sum : (∑ p ∈ Q4, F p) =
      (CircleMethod.stdExp (θ * (stepPhase q s k γ A₁ B : ℝ)) +
        CircleMethod.stdExp (θ * (stepPhase q s k γ A₁' B : ℝ)) +
        CircleMethod.stdExp (θ * (stepPhase q s k γ A₂ B : ℝ)) +
        CircleMethod.stdExp (θ * (stepPhase q s k γ A₂' B : ℝ))) *
        gowersCarryAvg q s M θ (fun _ ↦ 0) := by
    dsimp [Q4]
    rw [Finset.sum_insert (by simp [hne12, hne13, hne14]),
      Finset.sum_insert (by simp [hne23, hne24]),
      Finset.sum_insert (by simp [hne34]), Finset.sum_singleton]
    dsimp [F, p₁, p₁', p₂, p₂']
    rw [hcarry_zero A₁ (by omega), hcarry_zero A₁' (by omega),
      hcarry_zero A₂ (by omega), hcarry_zero A₂' le_rfl]
    ring
  have hQ4_norm : ‖∑ p ∈ Q4, F p‖ ≤ (4 - 2 * Real.distInt (((q : ℝ) - 1) * θ) ^ 2) * S := by
    rw [hQ4_sum, norm_mul]
    have h4 := norm_four_stdExp_le
      (θ * (stepPhase q s k γ A₁ B : ℝ)) (θ * (stepPhase q s k γ A₁' B : ℝ))
      (θ * (stepPhase q s k γ A₂ B : ℝ)) (θ * (stepPhase q s k γ A₂' B : ℝ))
      (((q : ℝ) - 1) * θ) D₁
      (by
        rw [← mul_sub, ← Int.cast_sub]
        have hpd := hphase_diff A₁ (by omega)
        change θ * (((stepPhase q s k γ (A₁ + 1) B - stepPhase q s k γ A₁ B : ℤ) : ℝ)) = _
        rw [hpd, show ∑ ε : Fin s → Bool,
            (-1 : ℤ) ^ hypercubeWeight ε * (valQ q (A₁ + 1 + hypercubeShift ε B + (γ ε : ℕ)) : ℤ) =
          D₁ from rfl]
        push_cast; ring)
      (by
        rw [← mul_sub, ← Int.cast_sub]
        have hpd := hphase_diff A₂ (by omega)
        change θ * (((stepPhase q s k γ (A₂ + 1) B - stepPhase q s k γ A₂ B : ℤ) : ℝ)) = _
        rw [hpd, show ∑ ε : Fin s → Bool,
            (-1 : ℤ) ^ hypercubeWeight ε * (valQ q (A₂ + 1 + hypercubeShift ε B + (γ ε : ℕ)) : ℤ) =
          D₂ from rfl, hD_diff]
        push_cast; ring)
    exact mul_le_mul h4 (hS _) (norm_nonneg _) (by
      have := Real.distInt_le_half (((q : ℝ) - 1) * θ)
      have := Real.distInt_nonneg (((q : ℝ) - 1) * θ)
      nlinarith)
  have hrest_norm : ‖∑ p ∈ P \ Q4, F p‖ ≤ (((q : ℝ) ^ (k * (s + 1))) - 4) * S := by
    calc
      ‖∑ p ∈ P \ Q4, F p‖ ≤ ∑ p ∈ P \ Q4, ‖F p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ P \ Q4, S := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        dsimp [F]
        rw [norm_mul, CircleMethod.norm_stdExp, one_mul]
        exact hS _
      _ = ((P \ Q4).card : ℝ) * S := by simp
      _ = (((q : ℝ) ^ (k * (s + 1))) - 4) * S := by
        rw [Finset.card_sdiff_of_subset hQ4_sub, hP_card, hQ4_card]
        have h4le : 4 ≤ q ^ (k * (s + 1)) := by
          have : 4 ≤ 2 ^ 2 := by norm_num
          have h1 : 2 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
          have h2 : q ^ 2 ≤ q ^ (k * (s + 1)) :=
            Nat.pow_le_pow_right (by omega) (by nlinarith)
          omega
        rw [Nat.cast_sub h4le]; push_cast; rfl
  rw [gowersCarryAvg_add hq M k θ γ, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
  change 1 / (q : ℝ) ^ (k * (s + 1)) * ‖∑ p ∈ P, F p‖ ≤ _
  have hqks_pos : (0 : ℝ) < (q : ℝ) ^ (k * (s + 1)) := by positivity
  calc
    1 / (q : ℝ) ^ (k * (s + 1)) * ‖∑ p ∈ P, F p‖
        ≤ 1 / (q : ℝ) ^ (k * (s + 1)) * (‖∑ p ∈ Q4, F p‖ + ‖∑ p ∈ P \ Q4, F p‖) := by
          rw [hsum_split]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ 1 / (q : ℝ) ^ (k * (s + 1)) *
          ((4 - 2 * Real.distInt (((q : ℝ) - 1) * θ) ^ 2) * S +
            (((q : ℝ) ^ (k * (s + 1))) - 4) * S) :=
          mul_le_mul_of_nonneg_left (_root_.add_le_add hQ4_norm hrest_norm) (by positivity)
    _ = (1 - (2 / ((q : ℝ) ^ (k * (s + 1)))) * Real.distInt (((q : ℝ) - 1) * θ) ^ 2) * S := by
          field_simp; ring

private lemma norm_gowersCarryAvg_le_exp_div {q s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) (θ : ℝ) :
    let k := 2 * s + 4
    let δ := 2 / ((q : ℝ) ^ (k * (s + 1)))
    ∀ (M : ℕ) (γ : (Fin s → Bool) → Fin (s + 1)),
      ‖gowersCarryAvg q s M θ γ‖ ≤
        Real.exp (-δ * ((M / k : ℕ) : ℝ) * Real.distInt (((q : ℝ) - 1) * θ) ^ 2) := by
  intro k δ M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro γ
    by_cases hMk : M < k
    · rw [Nat.div_eq_of_lt hMk]
      simpa using norm_gowersCarryAvg_le_one hq s M θ γ
    · push Not at hMk
      let M' := M - k
      have hM_eq : M = M' + k := by omega
      have hM'_lt : M' < M := by omega
      have hdiv : M / k = M' / k + 1 := by
        rw [hM_eq, Nat.add_div_right _ (by omega : 0 < k)]
      let S := Real.exp (-δ * ((M' / k : ℕ) : ℝ) * Real.distInt (((q : ℝ) - 1) * θ) ^ 2)
      have hstep := norm_gowersCarryAvg_add_step hq hs M' θ γ (ih M' hM'_lt)
      rw [hM_eq]
      have h1e : 1 - δ * Real.distInt (((q : ℝ) - 1) * θ) ^ 2 ≤
          Real.exp (-δ * Real.distInt (((q : ℝ) - 1) * θ) ^ 2) := by
        simpa [sub_eq_add_neg, add_comm, neg_mul] using
          Real.add_one_le_exp (-(δ * Real.distInt (((q : ℝ) - 1) * θ) ^ 2))
      calc
        ‖gowersCarryAvg q s (M' + k) θ γ‖
            ≤ (1 - δ * Real.distInt (((q : ℝ) - 1) * θ) ^ 2) * S := hstep
        _ ≤ Real.exp (-δ * Real.distInt (((q : ℝ) - 1) * θ) ^ 2) * S :=
            mul_le_mul_of_nonneg_right h1e (Real.exp_pos _).le
        _ = Real.exp (-δ * (((M' + k) / k : ℕ) : ℝ) * Real.distInt (((q : ℝ) - 1) * θ) ^ 2) := by
            dsimp [S]
            rw [← Real.exp_add, ← hM_eq, hdiv]
            congr 1; push_cast; ring

/-- **Exponential Gowers-norm decay for base-$q$ sum-of-digits characters**:
for every base $q \ge 2$ and box dimension $s \ge 1$, there exist constants $C, c > 0$ depending
only on $q$ and $s$ such that for all $M \in \mathbb{N}$ and all $\theta \in \mathbb{R}$,
$$\|U_{q, s, M}(\theta)\| \le C \exp\!\left(-c \|(q - 1)\theta\|^2 M\right).$$ -/
theorem exists_norm_digitSumGowersAvg_le_exp {q s : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ (M : ℕ) (θ : ℝ),
        ‖digitSumGowersAvg q s M θ‖ ≤
          C * Real.exp (-c * Real.distInt ((q - 1 : ℝ) * θ) ^ 2 * M) := by
  let k : ℕ := 2 * s + 4
  let δ : ℝ := 2 / ((q : ℝ) ^ (k * (s + 1)))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hδ_pos : 0 < δ := by positivity
  refine ⟨Real.exp δ, δ / (k : ℝ), Real.exp_pos δ, _root_.div_pos hδ_pos hk_pos, fun M θ ↦ ?_⟩
  rw [← gowersCarryAvg_zero]
  refine (norm_gowersCarryAvg_le_exp_div hq hs θ M (fun _ ↦ 0)).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hdiv_ge : (M : ℝ) ≤ (k : ℝ) * ((M / k : ℕ) : ℝ) + (k : ℝ) := by
    have h1 : M < k * (M / k) + k := by
      have hmod := Nat.mod_lt M (by omega : 0 < k)
      have hdm := Nat.div_add_mod M k
      omega
    exact_mod_cast h1.le
  have hMdiv : (M : ℝ) / (k : ℝ) - 1 ≤ ((M / k : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]
    linarith
  have hd_le1 : Real.distInt (((q : ℝ) - 1) * θ) ^ 2 ≤ 1 := by
    have h0 := Real.distInt_nonneg (((q : ℝ) - 1) * θ)
    have h1 := Real.distInt_le_half (((q : ℝ) - 1) * θ)
    nlinarith
  have hd_nn : 0 ≤ Real.distInt (((q : ℝ) - 1) * θ) ^ 2 := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hMdiv (mul_nonneg hδ_pos.le hd_nn)
  have hstep : δ * Real.distInt (((q : ℝ) - 1) * θ) ^ 2 ≤ δ := by
    nlinarith
  have halg : -(δ / (k : ℝ)) * Real.distInt (((q : ℝ) - 1) * θ) ^ 2 * (M : ℝ) =
      -(δ * Real.distInt (((q : ℝ) - 1) * θ) ^ 2 * ((M : ℝ) / (k : ℝ))) := by
    ring
  rw [halg]
  linarith

end DigitSumGowers

end Nat
