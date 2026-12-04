module

public import PaperLib.NumberTheory.GaussSum.TwistedUnitSum

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Shifted Nearest-Integer Harmonic Sums and Twisted Unit Gauss Sum Norms

This module formalizes nearest-integer trigonometric and cotangent inequalities expressed in terms
of `Real.distInt`, shifted harmonic sum bounds over $\{1, \dots, N\}$, and refined, uniform, and
explicit $q = 3$ upper bounds for the $\ell^1$ frequency norm sum
$A_{q,m} = \sum_{j=1}^{p-1} \|S_{q,m}(j)\|$ of twisted unit Gauss sums
(`GaussSum.sumNormTwistedUnitGaussSum`).

## Main declarations

- `GaussSum.abs_sin_pi_mul_eq_distInt`, `GaussSum.abs_cos_pi_mul_eq_distInt`,
  `GaussSum.abs_cos_div_sin_pi_mul_eq_distInt`, `GaussSum.sin_pi_mul_ne_zero_of_distInt_ne_zero`,
  `GaussSum.abs_cos_div_sin_pi_mul_le_inv_pi_mul_distInt`: nearest-integer sine, cosine, and
  cotangent identities and upper bounds for `Real.distInt`.
- `GaussSum.distInt_sub_div_ne_zero_of_coprime`: nonvanishing of
  $\bigl\|\frac{m}{q} - \frac{j}{p}\bigr\|_{\mathbb{Z}}$ for coprime $p, q$ and $1 \le m < q$.
- `GaussSum.inv_add_add_inv_add_one_sub_le`, `GaussSum.sum_Ico_inv_add_inv_add_one_le_two_mul_log`,
  `GaussSum.sum_Ico_inv_add_theta_le_two_mul_log`: pointwise and logarithmic shifted harmonic sum
  inequalities for $\theta \in (0, 1)$.
- `GaussSum.mul_distInt_div_eq_of_le_half`, `GaussSum.mul_distInt_sub_div_eq_of_le_half`,
  `GaussSum.sum_range_inv_mul_distInt_add_theta_le`, `GaussSum.sum_range_distInt_sub_div_eq`,
  `GaussSum.sum_range_inv_mul_distInt_le`: evaluation, modular reindexing, and shifted harmonic
  upper bound for $\sum_{j=0}^{p-1} \frac{1}{p \|m/q - j/p\|_{\mathbb{Z}}}$.
- `GaussSum.sumNormTwistedUnitGaussSum_le_refined`,
  `GaussSum.sumNormTwistedUnitGaussSum_le_three_add_two_div_pi_mul_log`,
  `GaussSum.sumNormTwistedUnitGaussSum_lt_three_add_log`,
  `GaussSum.sumNormTwistedUnitGaussSum_three_le`: refined trigonometric-logarithmic, uniform
  logarithmic, and explicit $q = 3$ upper bounds for $A_{q,m}$.
-/

@[expose] public section

namespace GaussSum

/-! ### Nearest-integer trigonometric and shifted harmonic bounds -/

section NearestIntegerAndHarmonicBounds

/-- For every $x \in \mathbb{R}$, $|\sin(\pi x)|$ equals $\sin(\pi \|x\|_{\mathbb{Z}})$. -/
theorem abs_sin_pi_mul_eq_distInt (x : ℝ) :
    |Real.sin (Real.pi * x)| = Real.sin (Real.pi * Real.distInt x) := by
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * Real.distInt x) := by
    have hd0 : 0 ≤ Real.distInt x := Real.distInt_nonneg x
    have hd1 : Real.distInt x ≤ 1 / 2 := Real.distInt_le_half x
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hd0)
      (by nlinarith [Real.pi_pos])
  calc
    |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * Real.distInt x)| := by
      obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
      set y : ℝ := x - (m : ℝ)
      have hx : Real.pi * x = Real.pi * y + (m : ℝ) * Real.pi := by
        dsimp [y]; ring
      rw [hx, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, hm]
      dsimp [y]
      rcases le_total 0 (x - (m : ℝ)) with hy | hy
      · rw [abs_of_nonneg hy]
      · rw [abs_of_nonpos hy, mul_neg, Real.sin_neg, abs_neg]
    _ = Real.sin (Real.pi * Real.distInt x) := abs_of_nonneg hsin_nonneg

/-- For every $x \in \mathbb{R}$, $|\cos(\pi x)|$ equals $\cos(\pi \|x\|_{\mathbb{Z}})$. -/
theorem abs_cos_pi_mul_eq_distInt (x : ℝ) :
    |Real.cos (Real.pi * x)| = Real.cos (Real.pi * Real.distInt x) := by
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi * Real.distInt x) := by
    have hd0 : 0 ≤ Real.distInt x := Real.distInt_nonneg x
    have hd1 : Real.distInt x ≤ 1 / 2 := Real.distInt_le_half x
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  calc
    |Real.cos (Real.pi * x)| = |Real.cos (Real.pi * Real.distInt x)| := by
      obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
      set y : ℝ := x - (m : ℝ)
      have hx : Real.pi * x = Real.pi * y + (m : ℝ) * Real.pi := by
        dsimp [y]; ring
      rw [hx, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, hm]
      dsimp [y]
      rcases le_total 0 (x - (m : ℝ)) with hy | hy
      · rw [abs_of_nonneg hy]
      · rw [abs_of_nonpos hy, mul_neg, Real.cos_neg]
    _ = Real.cos (Real.pi * Real.distInt x) := abs_of_nonneg hcos_nonneg

/-- For every $x \in \mathbb{R}$, the absolute cotangent $|\cos(\pi x) / \sin(\pi x)|$ coincides
with $\cos(\pi \|x\|_{\mathbb{Z}}) / \sin(\pi \|x\|_{\mathbb{Z}})$. -/
theorem abs_cos_div_sin_pi_mul_eq_distInt (x : ℝ) :
    |Real.cos (Real.pi * x) / Real.sin (Real.pi * x)| =
      Real.cos (Real.pi * Real.distInt x) / Real.sin (Real.pi * Real.distInt x) := by
  rw [abs_div, abs_cos_pi_mul_eq_distInt, abs_sin_pi_mul_eq_distInt]

/-- If $x \in \mathbb{R}$ has $\|x\|_{\mathbb{Z}} \ne 0$, then $\sin(\pi x) \ne 0$. -/
theorem sin_pi_mul_ne_zero_of_distInt_ne_zero {x : ℝ} (hx : Real.distInt x ≠ 0) :
    Real.sin (Real.pi * x) ≠ 0 := by
  have hd_pos : 0 < Real.distInt x := lt_of_le_of_ne (Real.distInt_nonneg x) hx.symm
  have hd_le : Real.distInt x ≤ 1 / 2 := Real.distInt_le_half x
  have ht_pos : 0 < Real.pi * Real.distInt x := mul_pos Real.pi_pos hd_pos
  have ht_lt : Real.pi * Real.distInt x < Real.pi := by nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi * Real.distInt x) :=
    Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt
  rw [← abs_ne_zero, abs_sin_pi_mul_eq_distInt]
  exact hsin_pos.ne'

/-- Nearest-integer cotangent inequality: for every $x \in \mathbb{R}$ with
$\|x\|_{\mathbb{Z}} \ne 0$,
$\left|\frac{\cos(\pi x)}{\sin(\pi x)}\right| \le \frac{1}{\pi \|x\|_{\mathbb{Z}}}$. -/
theorem abs_cos_div_sin_pi_mul_le_inv_pi_mul_distInt {x : ℝ} (hx : Real.distInt x ≠ 0) :
    |Real.cos (Real.pi * x) / Real.sin (Real.pi * x)| ≤ 1 / (Real.pi * Real.distInt x) := by
  rw [abs_cos_div_sin_pi_mul_eq_distInt]
  set d := Real.distInt x
  set t := Real.pi * d
  have hd_pos : 0 < d := lt_of_le_of_ne (Real.distInt_nonneg x) hx.symm
  have hd_le : d ≤ 1 / 2 := Real.distInt_le_half x
  have ht_pos : 0 < t := mul_pos Real.pi_pos hd_pos
  have ht_le : t ≤ Real.pi / 2 := by dsimp [t]; nlinarith [Real.pi_pos]
  rcases lt_or_eq_of_le ht_le with ht_lt | ht_eq
  · have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht_lt⟩
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
    have htan : t < Real.sin t / Real.cos t := by
      rw [← Real.tan_eq_sin_div_cos]
      exact Real.lt_tan ht_pos ht_lt
    have hmul : t * Real.cos t ≤ Real.sin t := ((lt_div_iff₀ hcos_pos).mp htan).le
    rw [div_le_div_iff₀ hsin_pos ht_pos]
    linarith
  · rw [ht_eq, Real.cos_pi_div_two, zero_div]
    positivity

/-- If $\gcd(p, q) = 1$, $p \ge 1$, and $1 \le m < q$, then for every $j \in \mathbb{N}$,
$\bigl\|\frac{m}{q} - \frac{j}{p}\bigr\|_{\mathbb{Z}} \ne 0$. -/
theorem distInt_sub_div_ne_zero_of_coprime {p q m : ℕ} (hp : 1 ≤ p)
    (hpq : p.Coprime q) (hm : m ∈ Finset.Ico 1 q) (j : ℕ) :
    Real.distInt ((m : ℝ) / q - (j : ℝ) / p) ≠ 0 := by
  rcases Finset.mem_Ico.mp hm with ⟨hm1, hmq⟩
  have hq : 1 ≤ q := by omega
  have hp_ne : (p : ℝ) ≠ 0 := by positivity
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  rw [ne_eq, Real.distInt_eq_zero_iff]
  rintro ⟨k, hk⟩
  have hmul : (p : ℝ) * (m : ℝ) - (q : ℝ) * (j : ℝ) = (q : ℝ) * ((p : ℝ) * (k : ℝ)) := by
    calc
      (p : ℝ) * (m : ℝ) - (q : ℝ) * (j : ℝ) =
          (p : ℝ) * (q : ℝ) * ((m : ℝ) / q - (j : ℝ) / p) := by field_simp [hp_ne, hq_ne]
      _ = (p : ℝ) * (q : ℝ) * (k : ℝ) := by rw [hk]
      _ = (q : ℝ) * ((p : ℝ) * (k : ℝ)) := by ring
  have h_int : (p : ℤ) * (m : ℤ) = (q : ℤ) * ((j : ℤ) + (p : ℤ) * k) := by
    have h1 : (p : ℤ) * (m : ℤ) - (q : ℤ) * (j : ℤ) = (q : ℤ) * ((p : ℤ) * k) := by
      exact_mod_cast hmul
    linarith
  have hdvd_int : (q : ℤ) ∣ ((p * m : ℕ) : ℤ) := by
    push_cast
    exact ⟨(j : ℤ) + (p : ℤ) * k, h_int⟩
  have hdvd_nat : q ∣ p * m := Int.natCast_dvd_natCast.mp hdvd_int
  have hdvd_m : q ∣ m := hpq.symm.dvd_of_dvd_mul_left hdvd_nat
  have hle : q ≤ m := Nat.le_of_dvd (by omega) hdvd_m
  omega

/-- For $\theta \in (0, 1)$ and $k \ge 1$,
$\frac{1}{k + \theta} + \frac{1}{k + 1 - \theta} \le \frac{1}{k} + \frac{1}{k + 1}$. -/
theorem inv_add_add_inv_add_one_sub_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {k : ℕ}
    (hk : 1 ≤ k) :
    1 / ((k : ℝ) + θ) + 1 / ((k : ℝ) + 1 - θ) ≤ 1 / (k : ℝ) + 1 / ((k : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hkθ_pos : (0 : ℝ) < (k : ℝ) + θ := by linarith
  have hk1θ_pos : (0 : ℝ) < (k : ℝ) + 1 - θ := by linarith
  rw [div_add_div _ _ hkθ_pos.ne' hk1θ_pos.ne', div_add_div _ _ hk_pos.ne' hk1_pos.ne',
    div_le_div_iff₀ (mul_pos hkθ_pos hk1θ_pos) (mul_pos hk_pos hk1_pos)]
  have hprod : 0 ≤ (2 * (k : ℝ) + 1) * (θ * (1 - θ)) :=
    mul_nonneg (by linarith) (mul_nonneg hθ0.le (by linarith))
  linarith

/-- For every $N \in \mathbb{N}$, the harmonic sum satisfies
$\sum_{k=1}^{N} \left(\frac{1}{k} + \frac{1}{k + 1}\right) \le 2 \log(2N + 1)$. -/
theorem sum_Ico_inv_add_inv_add_one_le_two_mul_log (N : ℕ) :
    (∑ k ∈ Finset.Ico 1 (N + 1), (1 / (k : ℝ) + 1 / ((k : ℝ) + 1))) ≤
      2 * Real.log (2 * (N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le N))]
    have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h2N1 : 0 < 2 * (N : ℝ) + 1 := by linarith
    have h2N2 : 0 < 2 * (N : ℝ) + 2 := by linarith
    have h2N3 : 0 < 2 * (N : ℝ) + 3 := by linarith
    have h2N4 : 0 < 2 * (N : ℝ) + 4 := by linarith
    have hlog1 := Real.one_sub_inv_le_log_of_pos (div_pos h2N3 h2N2)
    have hlog2 := Real.one_sub_inv_le_log_of_pos (div_pos h2N2 h2N1)
    rw [inv_div, Real.log_div h2N3.ne' h2N2.ne'] at hlog1
    rw [inv_div, Real.log_div h2N2.ne' h2N1.ne'] at hlog2
    have hsub1 : 1 - (2 * (N : ℝ) + 2) / (2 * (N : ℝ) + 3) = 1 / (2 * (N : ℝ) + 3) := by
      field_simp [h2N3.ne']; ring
    have hsub2 : 1 - (2 * (N : ℝ) + 1) / (2 * (N : ℝ) + 2) = 1 / (2 * (N : ℝ) + 2) := by
      field_simp [h2N2.ne']; ring
    rw [hsub1] at hlog1
    rw [hsub2] at hlog2
    have hcmp : 1 / (2 * (N : ℝ) + 4) ≤ 1 / (2 * (N : ℝ) + 3) :=
      one_div_le_one_div_of_le h2N3 (by linarith)
    have hterm :
        1 / ((N + 1 : ℕ) : ℝ) + 1 / (((N + 1 : ℕ) : ℝ) + 1) =
          2 * (1 / (2 * (N : ℝ) + 2) + 1 / (2 * (N : ℝ) + 4)) := by
      push_cast
      field_simp [h2N2.ne', h2N4.ne']
      ring
    have hgoal_rhs : 2 * ((N + 1 : ℕ) : ℝ) + 1 = 2 * (N : ℝ) + 3 := by
      push_cast; ring
    rw [hterm, hgoal_rhs]
    linarith

/-- For every $\theta \in (0, 1)$ and $N \in \mathbb{N}$,
$\sum_{k=1}^{N} \left(\frac{1}{k + \theta} + \frac{1}{k + 1 - \theta}\right) \le 2 \log(2N + 1)$. -/
theorem sum_Ico_inv_add_theta_le_two_mul_log {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (N : ℕ) :
    (∑ k ∈ Finset.Ico 1 (N + 1), (1 / ((k : ℝ) + θ) + 1 / ((k : ℝ) + 1 - θ))) ≤
      2 * Real.log (2 * (N : ℝ) + 1) := by
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (sum_Ico_inv_add_inv_add_one_le_two_mul_log N)
  exact inv_add_add_inv_add_one_sub_le hθ0 hθ1 (Finset.mem_Ico.mp hk).1

/-- For $p > 0$ and $0 \le y \le p / 2$, $p \cdot \|y / p\|_{\mathbb{Z}} = y$. -/
theorem mul_distInt_div_eq_of_le_half {p y : ℝ} (hp : 0 < p) (hy0 : 0 ≤ y)
    (hy1 : y ≤ p / 2) :
    p * Real.distInt (y / p) = y := by
  have hx0 : 0 ≤ y / p := div_nonneg hy0 hp.le
  have hx1 : y / p ≤ 1 / 2 := (div_le_iff₀ hp).mpr (by linarith)
  rw [Real.distInt_def, abs_sub_round_eq_min, Int.fract_eq_self.mpr ⟨hx0, by linarith⟩,
    min_eq_left (by linarith), mul_div_cancel₀ y hp.ne']

/-- For $p > 0$ and $0 \le y \le p / 2$, $p \cdot \|(p - y) / p\|_{\mathbb{Z}} = y$. -/
theorem mul_distInt_sub_div_eq_of_le_half {p y : ℝ} (hp : 0 < p) (hy0 : 0 ≤ y)
    (hy1 : y ≤ p / 2) :
    p * Real.distInt ((p - y) / p) = y := by
  have hdiv : (p - y) / p = -(y / p) + (1 : ℤ) := by
    push_cast; field_simp [hp.ne']; ring
  rw [hdiv, Real.distInt_add_intCast, Real.distInt_neg, mul_distInt_div_eq_of_le_half hp hy0 hy1]

/-- For $N \ge 1$, $p = 2N + 1$, and $\theta \in (0, 1)$,
$\sum_{n=0}^{p-1} \frac{1}{p \|(n + \theta)/p\|_{\mathbb{Z}}} \le
\frac{1}{\theta} + \frac{1}{1 - \theta} +
\sum_{k=1}^{N} \left(\frac{1}{k + \theta} + \frac{1}{k + 1 - \theta}\right)$. -/
theorem sum_range_inv_mul_distInt_add_theta_le {N : ℕ} (hN : 1 ≤ N) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (∑ n ∈ Finset.range (2 * N + 1),
      1 / (((2 * N + 1 : ℕ) : ℝ) *
        Real.distInt (((n : ℝ) + θ) / ((2 * N + 1 : ℕ) : ℝ)))) ≤
      1 / θ + 1 / (1 - θ) +
        ∑ k ∈ Finset.Ico 1 (N + 1), (1 / ((k : ℝ) + θ) + 1 / ((k : ℝ) + 1 - θ)) := by
  let p := 2 * N + 1
  let f : ℕ → ℝ := fun n ↦ 1 / ((p : ℝ) * Real.distInt (((n : ℝ) + θ) / p))
  have hN_real : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp_real : (p : ℝ) = 2 * (N : ℝ) + 1 := by dsimp [p]; push_cast; ring
  have hp_pos : (0 : ℝ) < p := by linarith
  have hf0 : f 0 = 1 / θ := by
    dsimp [f]
    rw [Nat.cast_zero, zero_add, mul_distInt_div_eq_of_le_half hp_pos hθ0.le (by linarith)]
  have hf2N : f (2 * N) = 1 / (1 - θ) := by
    dsimp [f]
    have hsub : (((2 * N : ℕ) : ℝ) + θ) / p = ((p : ℝ) - (1 - θ)) / p := by
      rw [hp_real]; push_cast; ring
    rw [hsub, mul_distInt_sub_div_eq_of_le_half hp_pos (by linarith) (by linarith)]
  have hfk_low : ∀ k ∈ Finset.Ico 1 N, f k = 1 / ((k : ℝ) + θ) := by
    intro k hk
    dsimp [f]
    have hk_lt : (k : ℝ) + 1 ≤ N := by exact_mod_cast (Finset.mem_Ico.mp hk).2
    have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    rw [mul_distInt_div_eq_of_le_half hp_pos (by linarith) (by linarith)]
  have hfk_high : ∀ k ∈ Finset.Ico 1 N, f (2 * N - k) = 1 / ((k : ℝ) + 1 - θ) := by
    intro k hk
    dsimp [f]
    have hk_lt : k < N := (Finset.mem_Ico.mp hk).2
    have hk_le2N : k ≤ 2 * N := by omega
    have hk_real_lt : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk_lt
    have hk_real_ge : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have hsub : (((2 * N - k : ℕ) : ℝ) + θ) / p = ((p : ℝ) - ((k : ℝ) + 1 - θ)) / p := by
      rw [Nat.cast_sub hk_le2N, hp_real]; push_cast; ring
    rw [hsub, mul_distInt_sub_div_eq_of_le_half hp_pos (by linarith) (by linarith)]
  have hsplit1 : (∑ n ∈ Finset.range p, f n) =
      (∑ n ∈ Finset.range (N + 1), f n) + ∑ n ∈ Finset.Ico (N + 1) (2 * N + 1), f n := by
    dsimp [p]
    exact (Finset.sum_range_add_sum_Ico f (by omega)).symm
  have hlow : (∑ n ∈ Finset.range (N + 1), f n) =
      1 / θ + (∑ k ∈ Finset.Ico 1 N, 1 / ((k : ℝ) + θ)) + f N := by
    rw [← Finset.sum_range_add_sum_Ico f (by omega : 1 ≤ N + 1), Finset.sum_range_one, hf0,
      Finset.sum_Ico_succ_top hN, Finset.sum_congr rfl hfk_low, add_assoc]
  have hhigh_bij : (∑ n ∈ Finset.Ico (N + 1) (2 * N), f n) =
      ∑ k ∈ Finset.Ico 1 N, 1 / ((k : ℝ) + 1 - θ) := by
    symm
    refine Finset.sum_bij (fun k _ ↦ 2 * N - k)
      (fun k hk ↦ by
        rcases Finset.mem_Ico.mp hk with ⟨hk1, hkN⟩
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have h1 := (Finset.mem_Ico.mp hk₁).2
        have h2 := (Finset.mem_Ico.mp hk₂).2
        omega)
      (fun n hn ↦ by
        rcases Finset.mem_Ico.mp hn with ⟨hn1, hn2⟩
        exact ⟨2 * N - n, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ (hfk_high k hk).symm)
  have hhigh : (∑ n ∈ Finset.Ico (N + 1) (2 * N + 1), f n) =
      (∑ k ∈ Finset.Ico 1 N, 1 / ((k : ℝ) + 1 - θ)) + 1 / (1 - θ) := by
    rw [Finset.sum_Ico_succ_top (by omega : N + 1 ≤ 2 * N), hhigh_bij, hf2N]
  have hfN : f N ≤ 1 / ((N : ℝ) + θ) + 1 / ((N : ℝ) + 1 - θ) := by
    dsimp [f]
    have h1_pos : 0 < 1 / ((N : ℝ) + θ) := by positivity
    have h2_pos : 0 < 1 / ((N : ℝ) + 1 - θ) := one_div_pos.mpr (by linarith)
    rcases le_total θ (1 / 2) with hle | hge
    · have hy1 : (N : ℝ) + θ ≤ (p : ℝ) / 2 := by linarith
      rw [mul_distInt_div_eq_of_le_half hp_pos (by linarith) hy1]
      linarith
    · have hsub : (((N : ℝ) + θ) / (p : ℝ)) = ((p : ℝ) - ((N : ℝ) + 1 - θ)) / (p : ℝ) := by
        rw [hp_real]; ring
      have hy1 : (N : ℝ) + 1 - θ ≤ (p : ℝ) / 2 := by linarith
      rw [hsub, mul_distInt_sub_div_eq_of_le_half hp_pos (by linarith) hy1]
      linarith
  have hrhs_split :
      (∑ k ∈ Finset.Ico 1 (N + 1), (1 / ((k : ℝ) + θ) + 1 / ((k : ℝ) + 1 - θ))) =
        (∑ k ∈ Finset.Ico 1 N, 1 / ((k : ℝ) + θ)) +
          (∑ k ∈ Finset.Ico 1 N, 1 / ((k : ℝ) + 1 - θ)) +
          (1 / ((N : ℝ) + θ) + 1 / ((N : ℝ) + 1 - θ)) := by
    rw [Finset.sum_Ico_succ_top hN, Finset.sum_add_distrib]
  have hgoal : (∑ n ∈ Finset.range p, f n) ≤
      1 / θ + 1 / (1 - θ) +
        ∑ k ∈ Finset.Ico 1 (N + 1), (1 / ((k : ℝ) + θ) + 1 / ((k : ℝ) + 1 - θ)) := by
    rw [hsplit1, hlow, hhigh, hrhs_split]
    linarith
  exact hgoal

/-- Reindexing $\sum_{j=0}^{p-1} g\bigl(\bigl\|\frac{m}{q} - \frac{j}{p}\bigr\|_{\mathbb{Z}}\bigr)$
to $\sum_{n=0}^{p-1} g\bigl(\bigl\|\frac{n + \theta}{p}\bigr\|_{\mathbb{Z}}\bigr)$ where
$\theta = ((p m) \bmod q) / q$. -/
theorem sum_range_distInt_sub_div_eq {p q m : ℕ} [NeZero p] (hq : 0 < q) (g : ℝ → ℝ) :
    (∑ j ∈ Finset.range p, g (Real.distInt ((m : ℝ) / q - (j : ℝ) / p))) =
      ∑ n ∈ Finset.range p,
        g (Real.distInt (((n : ℝ) + (((p * m) % q : ℕ) : ℝ) / q) / p)) := by
  let θ : ℝ := (((p * m) % q : ℕ) : ℝ) / q
  set Q : ℕ := (p * m) / q
  let φ : ℕ → ℕ := fun j ↦ ((Q : ZMod p) - (j : ZMod p)).val
  have hφ_mem : ∀ j ∈ Finset.range p, φ j ∈ Finset.range p := fun j _ ↦
    Finset.mem_range.mpr (ZMod.val_lt _)
  have hφ_invol : ∀ j ∈ Finset.range p, φ (φ j) = j := by
    intro j hj
    dsimp [φ]
    rw [ZMod.natCast_zmod_val, sub_sub_cancel, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]
  refine Finset.sum_bij (fun j _ ↦ φ j) hφ_mem
    (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [← hφ_invol j₁ hj₁, ← hφ_invol j₂ hj₂, h])
    (fun n hn ↦ ⟨φ n, hφ_mem n hn, hφ_invol n hn⟩)
    (fun j _ ↦ ?_)
  congr 1
  have hmod : (((φ j : ℕ) : ℤ) : ZMod p) = (((Q : ℤ) - (j : ℤ) : ℤ) : ZMod p) := by
    dsimp [φ]
    rw [Int.cast_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    exact ZMod.natCast_zmod_val ((Q : ZMod p) - (j : ZMod p))
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((φ j : ℕ) : ℤ)
    ((Q : ℤ) - (j : ℤ)) p).mp hmod
  have hdiv : p * m = q * Q + (p * m) % q := (Nat.div_add_mod (p * m) q).symm
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdiv_r : (p : ℝ) * (m : ℝ) = (q : ℝ) * (Q : ℝ) + (((p * m) % q : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  have hc_r : (Q : ℝ) - (j : ℝ) = (φ j : ℝ) + (p : ℝ) * (c : ℝ) := by
    have h1 : (Q : ℤ) - (j : ℤ) - ((φ j : ℕ) : ℤ) = (p : ℤ) * c := hc
    have h2 : (Q : ℤ) - (j : ℤ) = ((φ j : ℕ) : ℤ) + (p : ℤ) * c := by linarith
    exact_mod_cast h2
  have harg : (m : ℝ) / q - (j : ℝ) / p = (((φ j : ℝ) + θ) / p) + (c : ℝ) := by
    dsimp [θ]
    calc
      (m : ℝ) / q - (j : ℝ) / p =
          (((p : ℝ) * (m : ℝ)) / q - (j : ℝ)) / p := by field_simp [hp_ne, hq_ne]
      _ = (((q : ℝ) * (Q : ℝ) + (((p * m) % q : ℕ) : ℝ)) / q - (j : ℝ)) / p := by rw [hdiv_r]
      _ = ((Q : ℝ) - (j : ℝ) + (((p * m) % q : ℕ) : ℝ) / q) / p := by
          congr 1; field_simp [hq_ne]; ring
      _ = ((φ j : ℝ) + (p : ℝ) * (c : ℝ) + (((p * m) % q : ℕ) : ℝ) / q) / p := by rw [hc_r]
      _ = (((φ j : ℝ) + (((p * m) % q : ℕ) : ℝ) / q) / p) + (c : ℝ) := by
          field_simp [hp_ne]; ring
  rw [harg, Real.distInt_add_intCast]

/-- Nearest-integer harmonic sum inequality: for $N \ge 1$, $p = 2N + 1$, $\gcd(p, q) = 1$,
$1 \le m < q$, and $\theta = ((p m) \bmod q) / q \in (0, 1)$,
$\sum_{j=0}^{p-1} \frac{1}{p \|m/q - j/p\|_{\mathbb{Z}}} \le
\frac{1}{\theta} + \frac{1}{1 - \theta} +
\sum_{k=1}^{N} \left(\frac{1}{k + \theta} + \frac{1}{k + 1 - \theta}\right)$. -/
theorem sum_range_inv_mul_distInt_le {N q m : ℕ} (hN : 1 ≤ N)
    (hpq : (2 * N + 1).Coprime q) (hm : m ∈ Finset.Ico 1 q) :
    (∑ j ∈ Finset.range (2 * N + 1),
      1 / (((2 * N + 1 : ℕ) : ℝ) *
        Real.distInt ((m : ℝ) / q - (j : ℝ) / ((2 * N + 1 : ℕ) : ℝ)))) ≤
      1 / ((((2 * N + 1) * m) % q : ℕ) / (q : ℝ)) +
        1 / (1 - (((2 * N + 1) * m) % q : ℕ) / (q : ℝ)) +
        ∑ k ∈ Finset.Ico 1 (N + 1),
          (1 / ((k : ℝ) + (((2 * N + 1) * m) % q : ℕ) / (q : ℝ)) +
            1 / ((k : ℝ) + 1 - (((2 * N + 1) * m) % q : ℕ) / (q : ℝ))) := by
  let p := 2 * N + 1
  let θ : ℝ := (((p * m) % q : ℕ) : ℝ) / q
  rcases Finset.mem_Ico.mp hm with ⟨hm1, hmq⟩
  have hq : 0 < q := by omega
  have : NeZero p := ⟨by dsimp [p]; omega⟩
  have hmod_ne : (p * m) % q ≠ 0 := by
    intro h0
    have hdvd : q ∣ p * m := Nat.dvd_of_mod_eq_zero h0
    have hdvd_m : q ∣ m := hpq.symm.dvd_of_dvd_mul_left hdvd
    have hle : q ≤ m := Nat.le_of_dvd (by omega) hdvd_m
    omega
  have hmod_pos : 0 < (p * m) % q := Nat.pos_of_ne_zero hmod_ne
  have hmod_lt : (p * m) % q < q := Nat.mod_lt _ hq
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by
    dsimp [θ]
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast hmod_lt)
  rw [sum_range_distInt_sub_div_eq hq (fun d ↦ 1 / ((p : ℝ) * d))]
  exact sum_range_inv_mul_distInt_add_theta_le hN hθ0 hθ1

end NearestIntegerAndHarmonicBounds

/-! ### Refined, uniform, and $q = 3$ bounds for $A_{q,m}$ -/

section SumNormTwistedUnitGaussSumBounds

private lemma r_ne_zero {p q m : ℕ} (hpq : p.Coprime q) (hm : m ∈ Finset.Ico 1 q) :
    (m * (p % q)) % q ≠ 0 := by
  have hr_eq : (m * (p % q)) % q = (p * m) % q := by simp [mul_comm m, Nat.mul_mod]
  rw [hr_eq]
  intro h0
  have hdvd : q ∣ p * m := Nat.dvd_of_mod_eq_zero h0
  have hdvd_m : q ∣ m := hpq.symm.dvd_of_dvd_mul_left hdvd
  rcases Finset.mem_Ico.mp hm with ⟨_, _⟩
  have hq : 0 < q := by omega
  have hle : q ≤ m := Nat.le_of_dvd (by omega) hdvd_m
  omega

/-- Refined trigonometric-logarithmic bound for $A_{q,m}$: for any odd integer $p > 2$ and
$q \ge 2$ with $\gcd(p, q) = 1$, $m \in \{1, \dots, q - 1\}$, and
$r = (m (p \bmod q)) \bmod q$,
$A_{q,m} \le p \left(\left|\cos\!\left(\frac{\pi r}{q}\right)\right| +
\frac{\sin(\pi r / q)}{\pi} \left(\frac{q}{r} + \frac{q}{q - r} + 2 \log p\right)\right)$. -/
theorem sumNormTwistedUnitGaussSum_le_refined {p q m : ℕ} [NeZero p] (hp_odd : p % 2 = 1)
    (hp_gt : 2 < p) (hpq : p.Coprime q) (hm : m ∈ Finset.Ico 1 q) :
    sumNormTwistedUnitGaussSum p q m ≤
      (p : ℝ) * (|Real.cos (Real.pi * (((m * (p % q)) % q : ℕ) : ℝ) / q)| +
        (Real.sin (Real.pi * (((m * (p % q)) % q : ℕ) : ℝ) / q) / Real.pi) *
          ((q : ℝ) / (((m * (p % q)) % q : ℕ) : ℝ) +
            (q : ℝ) / ((q : ℝ) - (((m * (p % q)) % q : ℕ) : ℝ)) + 2 * Real.log p)) := by
  let r := (m * (p % q)) % q
  rcases Finset.mem_Ico.mp hm with ⟨hm1, hmq⟩
  have hq : 1 ≤ q := by omega
  have hq_pos : 0 < q := by omega
  set N := p / 2
  have hN : 1 ≤ N := by omega
  have hpN : p = 2 * N + 1 := by omega
  have hr_eq : r = (p * m) % q := by
    simp [r, mul_comm, Nat.mul_mod]
  have hr_ne : r ≠ 0 := r_ne_zero hpq hm
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_ne
  have hr_lt : r < q := by dsimp [r]; exact Nat.mod_lt _ hq_pos
  set θ : ℝ := (r : ℝ) / q
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by
    dsimp [θ]
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast hr_lt)
  have hsin_θ_nonneg : 0 ≤ Real.sin (Real.pi * θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  let d : ℕ → ℝ := fun j ↦ Real.distInt ((m : ℝ) / q - (j : ℝ) / p)
  have hd_ne : ∀ j : ℕ, d j ≠ 0 :=
    distInt_sub_div_ne_zero_of_coprime (by omega) hpq hm
  have hpi_θ : Real.pi * (r : ℝ) / q = Real.pi * θ := by dsimp [θ]; ring
  have hterm : ∀ j ∈ Finset.Ico 1 p,
      ‖twistedUnitGaussSum p q m (j : ZMod p)‖ ≤
        |Real.cos (Real.pi * θ)| + Real.sin (Real.pi * θ) * (1 / (Real.pi * d j)) := by
    intro j _
    have hsin_j : Real.sin (Real.pi * ((m : ℝ) / q - (j : ℝ) / p)) ≠ 0 :=
      sin_pi_mul_ne_zero_of_distInt_ne_zero (hd_ne j)
    refine (norm_twistedUnitGaussSum_natCast_le_abs_cos_add_sin_mul_abs_cot hq hsin_j).trans ?_
    rw [show Real.pi * (((m * (p % q)) % q : ℕ) : ℝ) / (q : ℝ) = Real.pi * θ from hpi_θ]
    gcongr
    exact abs_cos_div_sin_pi_mul_le_inv_pi_mul_distInt (hd_ne j)
  have hsum1 :
      sumNormTwistedUnitGaussSum p q m ≤
        (∑ _j ∈ Finset.Ico 1 p, |Real.cos (Real.pi * θ)|) +
          Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Ico 1 p, (1 / (Real.pi * d j)) := by
    calc
      sumNormTwistedUnitGaussSum p q m =
        ∑ j ∈ Finset.Ico 1 p, ‖twistedUnitGaussSum p q m (j : ZMod p)‖ := rfl
      _ ≤
          ∑ j ∈ Finset.Ico 1 p,
            (|Real.cos (Real.pi * θ)| + Real.sin (Real.pi * θ) * (1 / (Real.pi * d j))) :=
        Finset.sum_le_sum hterm
      _ = (∑ _j ∈ Finset.Ico 1 p, |Real.cos (Real.pi * θ)|) +
            Real.sin (Real.pi * θ) * ∑ j ∈ Finset.Ico 1 p, (1 / (Real.pi * d j)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcos_sum :
      (∑ _j ∈ Finset.Ico 1 p, |Real.cos (Real.pi * θ)|) ≤ (p : ℝ) * |Real.cos (Real.pi * θ)| := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hle : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hp_pos : (0 : ℝ) < p := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hd_rewrite :
      (∑ j ∈ Finset.Ico 1 p, (1 / (Real.pi * d j))) =
        ((p : ℝ) / Real.pi) * ∑ j ∈ Finset.Ico 1 p, (1 / ((p : ℝ) * d j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdj : d j ≠ 0 := hd_ne j
    field_simp [hp_pos.ne', hpi_pos.ne', hdj]
  have hIco_le_range :
      (∑ j ∈ Finset.Ico 1 p, (1 / ((p : ℝ) * d j))) ≤
        ∑ j ∈ Finset.range p, (1 / ((p : ℝ) * d j)) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ p), Finset.sum_range_one]
    have hd0 : 0 ≤ 1 / ((p : ℝ) * d 0) :=
      one_div_nonneg.mpr (mul_nonneg hp_pos.le (Real.distInt_nonneg _))
    linarith
  have hrange_bound :
      (∑ j ∈ Finset.range p, (1 / ((p : ℝ) * d j))) ≤
        1 / θ + 1 / (1 - θ) + 2 * Real.log p := by
    have hpq' : (2 * N + 1).Coprime q := hpN ▸ hpq
    have h1 := sum_range_inv_mul_distInt_le hN hpq' hm
    have hθ_eq : ((((2 * N + 1) * m) % q : ℕ) : ℝ) / q = θ := by
      rw [← hpN, ← hr_eq]
    dsimp only [d]
    conv_lhs => rw [hpN]
    rw [hθ_eq] at h1
    have h2 := sum_Ico_inv_add_theta_le_two_mul_log hθ0 hθ1 N
    have hp_cast : 2 * (N : ℝ) + 1 = (p : ℝ) := by exact_mod_cast hpN.symm
    rw [hp_cast] at h2
    linarith
  have hθ_inv1 : 1 / θ = (q : ℝ) / (r : ℝ) := one_div_div (r : ℝ) (q : ℝ)
  have hθ_inv2 : 1 / (1 - θ) = (q : ℝ) / ((q : ℝ) - (r : ℝ)) := by
    dsimp [θ]
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    have hsub_ne : (q : ℝ) - (r : ℝ) ≠ 0 := by
      have : (r : ℝ) < (q : ℝ) := by exact_mod_cast hr_lt
      linarith
    field_simp [hq_ne, hsub_ne]
  rw [hpi_θ, ← hθ_inv1, ← hθ_inv2]
  have hcomb :
      Real.sin (Real.pi * θ) * (∑ j ∈ Finset.Ico 1 p, (1 / (Real.pi * d j))) ≤
        (p : ℝ) * ((Real.sin (Real.pi * θ) / Real.pi) *
          (1 / θ + 1 / (1 - θ) + 2 * Real.log p)) := by
    rw [hd_rewrite, ← mul_assoc]
    have hcoeff :
        Real.sin (Real.pi * θ) * ((p : ℝ) / Real.pi) =
          (p : ℝ) * (Real.sin (Real.pi * θ) / Real.pi) := by ring
    rw [hcoeff, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (hIco_le_range.trans hrange_bound)
      (mul_nonneg hp_pos.le (div_nonneg hsin_θ_nonneg hpi_pos.le))
  linarith

/-- Uniform upper bound for $A_{q,m}$: for any odd integer $p > 2$ and $q \ge 2$ with
$\gcd(p, q) = 1$ and $m \in \{1, \dots, q - 1\}$,
$A_{q,m} \le p \left(3 + \frac{2}{\pi} \log p\right)$. -/
theorem sumNormTwistedUnitGaussSum_le_three_add_two_div_pi_mul_log {p q m : ℕ} [NeZero p]
    (hp_odd : p % 2 = 1) (hp_gt : 2 < p) (hpq : p.Coprime q) (hm : m ∈ Finset.Ico 1 q) :
    sumNormTwistedUnitGaussSum p q m ≤ (p : ℝ) * (3 + (2 / Real.pi) * Real.log p) := by
  refine (sumNormTwistedUnitGaussSum_le_refined hp_odd hp_gt hpq hm).trans ?_
  set r := (m * (p % q)) % q
  rcases Finset.mem_Ico.mp hm with ⟨hm1, hmq⟩
  have hq : 0 < q := by omega
  have hr_ne : r ≠ 0 := r_ne_zero hpq hm
  have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr_ne)
  have hr_lt : (r : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.mod_lt _ hq)
  have hqr_pos : 0 < (q : ℝ) - (r : ℝ) := by linarith
  have hq_pos : 0 < (q : ℝ) := by positivity
  set θ : ℝ := (r : ℝ) / q
  have hθ0 : 0 < θ := div_pos hr_pos hq_pos
  have hθ1 : 0 < 1 - θ := by
    dsimp [θ]
    rw [sub_pos, div_lt_one hq_pos]
    exact hr_lt
  have hpi_θ : Real.pi * (r : ℝ) / q = Real.pi * θ := by dsimp [θ]; ring
  rw [hpi_θ]
  have hcos : |Real.cos (Real.pi * θ)| ≤ 1 := Real.abs_cos_le_one _
  have hsin1 : Real.sin (Real.pi * θ) ≤ Real.pi * θ :=
    (Real.sin_lt (mul_pos Real.pi_pos hθ0)).le
  have hsin2 : Real.sin (Real.pi * θ) ≤ Real.pi * (1 - θ) := by
    have hsymm : Real.sin (Real.pi * θ) = Real.sin (Real.pi * (1 - θ)) := by
      rw [← Real.sin_pi_sub]
      congr 1; ring
    rw [hsymm]
    exact (Real.sin_lt (mul_pos Real.pi_pos hθ1)).le
  have hsin_le1 : Real.sin (Real.pi * θ) ≤ 1 := Real.sin_le_one _
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hterm1 : (Real.sin (Real.pi * θ) / Real.pi) * ((q : ℝ) / (r : ℝ)) ≤ 1 := by
    have hdiv : (q : ℝ) / (r : ℝ) = 1 / θ := (one_div_div (r : ℝ) (q : ℝ)).symm
    rw [hdiv, div_mul_div_comm, mul_one, div_le_one (mul_pos hpi_pos hθ0)]
    exact hsin1
  have hterm2 : (Real.sin (Real.pi * θ) / Real.pi) * ((q : ℝ) / ((q : ℝ) - (r : ℝ))) ≤ 1 := by
    have hdiv : (q : ℝ) / ((q : ℝ) - (r : ℝ)) = 1 / (1 - θ) := by
      dsimp [θ]; field_simp [hq_pos.ne', hqr_pos.ne']
    rw [hdiv, div_mul_div_comm, mul_one, div_le_one (mul_pos hpi_pos hθ1)]
    exact hsin2
  have hlog_nonneg : 0 ≤ Real.log p :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hterm3 :
      (Real.sin (Real.pi * θ) / Real.pi) * (2 * Real.log p) ≤ (2 / Real.pi) * Real.log p := by
    calc
      (Real.sin (Real.pi * θ) / Real.pi) * (2 * Real.log p) =
          Real.sin (Real.pi * θ) * ((2 / Real.pi) * Real.log p) := by ring
      _ ≤ 1 * ((2 / Real.pi) * Real.log p) :=
        mul_le_mul_of_nonneg_right hsin_le1 (by positivity)
      _ = (2 / Real.pi) * Real.log p := one_mul _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith

/-- Strict logarithmic bound for $A_{q,m}$: for any odd integer $p > 2$ and $q \ge 2$ with
$\gcd(p, q) = 1$ and $m \in \{1, \dots, q - 1\}$,
$A_{q,m} < p (3 + \log p)$. -/
theorem sumNormTwistedUnitGaussSum_lt_three_add_log {p q m : ℕ} [NeZero p]
    (hp_odd : p % 2 = 1) (hp_gt : 2 < p) (hpq : p.Coprime q) (hm : m ∈ Finset.Ico 1 q) :
    sumNormTwistedUnitGaussSum p q m < (p : ℝ) * (3 + Real.log p) := by
  refine (sumNormTwistedUnitGaussSum_le_three_add_two_div_pi_mul_log
    hp_odd hp_gt hpq hm).trans_lt ?_
  have hp_pos : (0 : ℝ) < p := by positivity
  have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hpi : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  refine mul_lt_mul_of_pos_left ?_ hp_pos
  nlinarith

/-- Explicit $q = 3$ bound for $A_{3,m}$: for any odd integer $p > 3$ with $\gcd(p, 3) = 1$ and
$m \in \{1, 2\}$,
$A_{3,m} \le p \left(\frac{\sqrt{3}}{2\pi}\left(\frac{9}{2} + 2 \log p\right) +
\frac{1}{2}\right)$. -/
theorem sumNormTwistedUnitGaussSum_three_le {p m : ℕ} [NeZero p] (hp_odd : p % 2 = 1)
    (hp_gt : 3 < p) (hp3 : p.Coprime 3) (hm : m ∈ Finset.Ico 1 3) :
    sumNormTwistedUnitGaussSum p 3 m ≤
      (p : ℝ) * ((Real.sqrt 3 / (2 * Real.pi)) * (9 / 2 + 2 * Real.log p) + 1 / 2) := by
  refine (sumNormTwistedUnitGaussSum_le_refined hp_odd (by omega) hp3 hm).trans_eq ?_
  set r := (m * (p % 3)) % 3
  have hr_ne : r ≠ 0 := r_ne_zero hp3 hm
  have hr_lt : r < 3 := by dsimp [r]; exact Nat.mod_lt _ (by decide)
  have hr_cases : r = 1 ∨ r = 2 := by omega
  rcases hr_cases with hr1 | hr2
  · rw [hr1]
    push_cast
    have harg : Real.pi * 1 / 3 = Real.pi / 3 := by ring
    rw [harg, Real.cos_pi_div_three, Real.sin_pi_div_three, abs_of_pos (by norm_num)]
    ring
  · rw [hr2]
    push_cast
    have harg : Real.pi * 2 / 3 = Real.pi - Real.pi / 3 := by ring
    rw [harg, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three,
      abs_neg, abs_of_pos (by norm_num)]
    ring

end SumNormTwistedUnitGaussSumBounds

end GaussSum
