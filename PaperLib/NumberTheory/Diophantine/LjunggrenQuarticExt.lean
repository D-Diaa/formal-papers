module

import PaperLib.NumberTheory.Diophantine.QuarticPadeApproximation
import PaperLib.NumberTheory.ExponentialEquation.GaussianPowerSum
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Ljunggren's Quartic Theorem via Diagonal Padé Approximation

This module proves Ljunggren's (1942) quartic Diophantine theorem classifying all natural-number
solutions to $y^2 + 1 = 2 z^4$ and its classical cubic-quadratic corollary classifying all natural
numbers $x \ge 2$ for which $(x + 1)(x^2 + 1)$ is a perfect square. All declarations in this
module are proved with standard Lean axioms.

The proof follows the elementary Padé-approximation method of Chen (1994), using the self-contained
diagonal quartic Padé approximants from
`PaperLib.NumberTheory.Diophantine.QuarticPadeApproximation` and Mordell's Gaussian-integer
power-sum parametrization from `PaperLib.NumberTheory.ExponentialEquation.GaussianPowerSum`:

1. **Odd Pell descent and small indices**: every positive solution $(H, P)$ to $H^2 + 1 = 2 P^2$
   lies on the odd Pell sequence $(H_0, P_0) = (1, 1)$,
   $(H_{k + 1}, P_{k + 1}) = (3 H_k + 4 P_k, 2 H_k + 3 P_k)$. Direct square bracketing rules out
   every index $k \le 26$ except $k = 0$ (giving $(1, 1)$) and $k = 3$ (giving $(239, 13)$), while
   monotonicity yields $z > 19\,900\,000\,000$ for $k \ge 27$.
2. **Gaussian fourth-power factorization and Padé elimination**: writing $1 + Y i = (1 - i)\gamma^4$
   in $\mathbb{Z}[i]$ with $Y = \pm y$ and comparing with the fundamental solution
   $1 + 239 i = (1 - i)(2 - 3 i)^4$ produces Gaussian integers $U_0, V_0$ of norm
   $\sqrt{13 z}$ approximating $\omega = (1 - 2/(1 + 239 i))^{1/4}$ to within
   $1 / (\sqrt{2}\, z^2)$. Evaluating the diagonal Padé linear forms
   $U_0 \widetilde{Q}_m(1 + 239 i) - V_0 \widetilde{P}_m(1 + 239 i)$ at a suitably chosen degree
   $m \in \{r, r + 1\}$ produces a nonzero Gaussian integer of complex modulus strictly less than
   $1$, a contradiction.
3. **Quartic reduction for $(x + 1)(x^2 + 1) = y^2$**: parity and coprime power-factorization
   descent reduce $(x + 1)(x^2 + 1) = y^2$ ($x \ge 2$) directly to Ljunggren's equation, leaving
   $(x, y) = (7, 20)$ as the unique solution with $x \ge 2$ (alongside the boundary witness
   $(x, y) = (1, 2)$).

## Main declarations

* `Nat.sq_add_one_eq_two_mul_pow_four_iff`: **Ljunggren's Quartic Theorem** —
  $y^2 + 1 = 2 z^4 \iff (y, z) = (1, 1) \lor (y, z) = (239, 13)$ for $y, z \in \mathbb{N}$.
* `Nat.add_one_mul_sq_add_one_eq_sq_iff`: for $x \ge 2$,
  $(x + 1)(x^2 + 1) = y^2 \iff x = 7 \land y = 20$.
* `Nat.add_one_mul_sq_add_one_eq_sq_one_witness`: sharpness witness at $x = 1$ showing
  $(1 + 1)(1^2 + 1) = 2^2$.
-/

public section

open NumberTheory.QuarticPade

namespace Nat

/-! ### Section 1: Odd Pell descent and small indices `k ≤ 26` -/

private def pellPair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
    let p := pellPair k
    (3 * p.1 + 4 * p.2, 2 * p.1 + 3 * p.2)

private lemma pellPair_snd_mono : Monotone fun k ↦ (pellPair k).2 := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  dsimp only [pellPair]
  omega

private lemma exists_pellPair_of_sq_add_one_eq_two_mul_sq :
    ∀ P H : ℕ, 0 < P → H ^ 2 + 1 = 2 * P ^ 2 → ∃ k : ℕ, pellPair k = (H, P) := by
  intro P
  induction P using Nat.strong_induction_on with
  | ind P ih =>
    intro H hP hEq
    by_cases hP1 : P = 1
    · subst hP1
      have hH : H = 1 := by nlinarith
      exact ⟨0, by simp [pellPair, hH]⟩
    · by_cases hP2 : P = 2
      · subst hP2
        have : H ≤ 2 ∨ 3 ≤ H := by omega
        rcases this with h | h <;> nlinarith
      · have hP3 : 3 ≤ P := by omega
        have hHP : P < H := by nlinarith
        have h3H : 4 * P < 3 * H := by nlinarith
        have h3P : 2 * H < 3 * P := by nlinarith
        set H' : ℕ := 3 * H - 4 * P
        set P' : ℕ := 3 * P - 2 * H
        have hP'_pos : 0 < P' := by omega
        have hP'_lt : P' < P := by omega
        have hEq' : H' ^ 2 + 1 = 2 * P' ^ 2 := by
          dsimp only [H', P']
          zify [show 4 * P ≤ 3 * H by omega, show 2 * H ≤ 3 * P by omega] at hEq ⊢
          nlinarith
        obtain ⟨k, hk⟩ := ih P' hP'_lt H' hP'_pos hEq'
        refine ⟨k + 1, ?_⟩
        dsimp only [pellPair]
        rw [hk]
        ext <;> dsimp only <;> omega

private lemma not_sq_of_between {P s : ℕ} (h1 : s ^ 2 < P) (h2 : P < (s + 1) ^ 2) :
    ∀ z : ℕ, z ^ 2 ≠ P := by
  intro z hz
  have hle : z ≤ s ∨ s + 1 ≤ z := by omega
  rcases hle with h | h
  · have : z ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left h 2
    omega
  · have : (s + 1) ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left h 2
    omega

private def pellNotSqRoot (i : Fin 27) : ℕ :=
  match i.1 with
  | 1 => 2
  | 2 => 5
  | 4 => 31
  | 5 => 75
  | 6 => 182
  | 7 => 441
  | 8 => 1066
  | 9 => 2573
  | 10 => 6214
  | 11 => 15001
  | 12 => 36217
  | 13 => 87437
  | 14 => 211093
  | 15 => 509624
  | 16 => 1230343
  | 17 => 2970311
  | 18 => 7170966
  | 19 => 17312244
  | 20 => 41795454
  | 21 => 100903153
  | 22 => 243601760
  | 23 => 588106675
  | 24 => 1419815110
  | 25 => 3427736897
  | 26 => 8275288905
  | _ => 0

private lemma pellNotSqRoot_spec :
    ∀ i : Fin 27, i.1 ≠ 0 → i.1 ≠ 3 →
      (pellNotSqRoot i) ^ 2 < (pellPair i.1).2 ∧
        (pellPair i.1).2 < (pellNotSqRoot i + 1) ^ 2 := by
  decide

private lemma pellPair_27_snd : (pellPair 27).2 = 399133058537705128729 := by
  decide

private lemma small_or_large_of_sq_add_one_eq_two_mul_pow_four {y z : ℕ}
    (h : y ^ 2 + 1 = 2 * z ^ 4) :
    (y = 1 ∧ z = 1) ∨ (y = 239 ∧ z = 13) ∨ 19900000000 < z := by
  have hz_pos : 0 < z := by
    by_contra hz0
    have : z = 0 := by omega
    subst this
    omega
  have hP_pos : 0 < z ^ 2 := by positivity
  have hEq : y ^ 2 + 1 = 2 * (z ^ 2) ^ 2 := by
    calc y ^ 2 + 1 = 2 * z ^ 4 := h
      _ = 2 * (z ^ 2) ^ 2 := by ring
  obtain ⟨k, hk⟩ := exists_pellPair_of_sq_add_one_eq_two_mul_sq (z ^ 2) y hP_pos hEq
  by_cases hk27 : k < 27
  · by_cases hk0 : k = 0
    · subst hk0
      have hy : y = 1 := (Prod.mk.inj hk).1.symm
      have hz2 : z ^ 2 = 1 := (Prod.mk.inj hk).2.symm
      exact Or.inl ⟨hy, by nlinarith⟩
    · by_cases hk3 : k = 3
      · subst hk3
        have hk' : (239, 169) = (y, z ^ 2) := hk
        have hy : y = 239 := (Prod.mk.inj hk').1.symm
        have hz2 : z ^ 2 = 169 := (Prod.mk.inj hk').2.symm
        exact Or.inr (Or.inl ⟨hy, by nlinarith⟩)
      · exfalso
        have hbr := pellNotSqRoot_spec ⟨k, hk27⟩ hk0 hk3
        exact not_sq_of_between hbr.1 hbr.2 z (Prod.mk.inj hk).2.symm
  · right; right
    have hge : (pellPair 27).2 ≤ (pellPair k).2 := pellPair_snd_mono (by omega)
    have hz2 : 399133058537705128729 ≤ z ^ 2 := by
      rw [pellPair_27_snd, (Prod.mk.inj hk).2] at hge
      exact hge
    nlinarith

/-! ### Section 2: Gaussian-integer fourth-power factorization -/

private lemma gaussianInt_pow_four_mod_four {u v : ℕ} {s₂ : ℤ}
    (hu : Odd u) (hv : 2 ∣ v) :
    let γ : GaussianInt := ⟨(u : ℤ), s₂ * (v : ℤ)⟩
    ((γ ^ 4).re + (γ ^ 4).im) % 4 = 1 := by
  intro γ
  have hre : (γ ^ 4).re =
      (u : ℤ) ^ 4 - 6 * (u : ℤ) ^ 2 * (s₂ * (v : ℤ)) ^ 2 + (s₂ * (v : ℤ)) ^ 4 := by
    simp only [γ, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  have him : (γ ^ 4).im =
      4 * (u : ℤ) ^ 3 * (s₂ * (v : ℤ)) - 4 * (u : ℤ) * (s₂ * (v : ℤ)) ^ 3 := by
    simp only [γ, pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  rcases hu with ⟨a, rfl⟩
  rcases hv with ⟨b, rfl⟩
  rw [hre, him]
  have hsum :
      ((2 * a + 1 : ℕ) : ℤ) ^ 4 - 6 * ((2 * a + 1 : ℕ) : ℤ) ^ 2 * (s₂ * ((2 * b : ℕ) : ℤ)) ^ 2 +
        (s₂ * ((2 * b : ℕ) : ℤ)) ^ 4 +
        (4 * ((2 * a + 1 : ℕ) : ℤ) ^ 3 * (s₂ * ((2 * b : ℕ) : ℤ)) -
          4 * ((2 * a + 1 : ℕ) : ℤ) * (s₂ * ((2 * b : ℕ) : ℤ)) ^ 3) =
      4 * (4 * (a : ℤ) ^ 4 + 8 * (a : ℤ) ^ 3 + 6 * (a : ℤ) ^ 2 + 2 * (a : ℤ) -
        6 * (2 * (a : ℤ) + 1) ^ 2 * s₂ ^ 2 * (b : ℤ) ^ 2 +
        4 * s₂ ^ 4 * (b : ℤ) ^ 4 +
        (2 * (a : ℤ) + 1) ^ 3 * s₂ * (2 * (b : ℤ)) -
        (2 * (a : ℤ) + 1) * (s₂ * (2 * (b : ℤ))) ^ 3) + 1 := by
    push_cast
    ring
  rw [hsum]
  omega

private lemma exists_gaussian_pow_four_of_sum_one {a b : ℤ} {z : ℕ}
    (hz : 0 < z) (hodd_z : Odd z) (hsum : a + b = 1) (hdiv : (2 : ℤ) ∣ b)
    (hsq : a ^ 2 + b ^ 2 = (z : ℤ) ^ 4) :
    ∃ γ : GaussianInt,
      γ.re ^ 2 + γ.im ^ 2 = (z : ℤ) ∧ (⟨a, b⟩ : GaussianInt) = γ ^ 4 := by
  have hcop : IsCoprime a b := ⟨1, 1, by linarith⟩
  obtain ⟨u, v, s₁, s₂, hzuv, _, hv, hs₁, hs₂, hpow⟩ :=
    GaussianInt.exists_pow_of_sq_add_sq_eq_pow (by positivity) (by omega) hcop hdiv hsq
  set γ : GaussianInt := ⟨(u : ℤ), s₂ * (v : ℤ)⟩
  have hu_odd : Odd u := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    rcases hev with ⟨m, rfl⟩
    rcases hv with ⟨n, rfl⟩
    rcases hodd_z with ⟨c, rfl⟩
    have hZ : (2 * c + 1 : ℤ) = ((m + m : ℕ) : ℤ) ^ 2 + ((2 * n : ℕ) : ℤ) ^ 2 := by
      exact_mod_cast hzuv
    have hev_rhs : (((m + m : ℕ) : ℤ) ^ 2 + ((2 * n : ℕ) : ℤ) ^ 2) % 2 = 0 := by
      push_cast; ring_nf; omega
    omega
  have hmod : ((γ ^ 4).re + (γ ^ 4).im) % 4 = 1 :=
    gaussianInt_pow_four_mod_four (s₂ := s₂) hu_odd hv
  have hs₁_one : s₁ = 1 := by
    have hre : a = s₁ * (γ ^ 4).re := by
      simpa [Zsqrtd.re_mul] using congrArg Zsqrtd.re hpow
    have him : b = s₁ * (γ ^ 4).im := by
      simpa [Zsqrtd.im_mul] using congrArg Zsqrtd.im hpow
    have h1 : (1 : ℤ) = s₁ * ((γ ^ 4).re + (γ ^ 4).im) := by linarith
    rcases hs₁ with rfl | rfl
    · rfl
    · omega
  subst hs₁_one
  refine ⟨γ, ?_, ?_⟩
  · have hs2 : s₂ ^ 2 = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
    simp only [γ]
    nlinarith [hzuv, hs2]
  · simpa [γ] using hpow

private lemma exists_gaussian_pow_four {y z : ℕ} (hz : 0 < z) (h : y ^ 2 + 1 = 2 * z ^ 4) :
    ∃ (Y : ℤ) (γ : GaussianInt),
      1 + Y ^ 2 = 2 * (z : ℤ) ^ 4 ∧
      γ.re ^ 2 + γ.im ^ 2 = (z : ℤ) ∧
      (⟨1, Y⟩ : GaussianInt) = (⟨1, -1⟩ : GaussianInt) * γ ^ 4 := by
  have hy_odd : Odd y := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    rcases hev with ⟨m, rfl⟩
    have : (m + m) ^ 2 = 4 * m ^ 2 := by ring
    omega
  rcases hy_odd with ⟨t, rfl⟩
  have hsq : ((t + 1 : ℕ) : ℤ) ^ 2 + (t : ℤ) ^ 2 = (z : ℤ) ^ 4 := by
    have hnat : (t + 1) ^ 2 + t ^ 2 = z ^ 4 := by nlinarith
    exact_mod_cast hnat
  have hodd_z : Odd z := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    rcases hev with ⟨m, rfl⟩
    have hnat : (t + 1) ^ 2 + t ^ 2 = (m + m) ^ 4 := by nlinarith
    have hmod : ((t + 1) ^ 2 + t ^ 2) % 2 = 1 := by
      rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> ring_nf <;> omega
    have hmod2 : ((m + m) ^ 4) % 2 = 0 := by ring_nf; omega
    omega
  have hZ : ((2 * t + 1 : ℕ) : ℤ) ^ 2 + 1 = 2 * (z : ℤ) ^ 4 := by exact_mod_cast h
  by_cases ht : 2 ∣ t
  · have hdiv : (2 : ℤ) ∣ -(t : ℤ) := by
      rcases ht with ⟨k, rfl⟩; exact ⟨-(k : ℤ), by push_cast; ring⟩
    obtain ⟨γ, hγ_norm, hpow⟩ := exists_gaussian_pow_four_of_sum_one
      (a := ((t + 1 : ℕ) : ℤ)) (b := -(t : ℤ)) hz hodd_z
      (by push_cast; ring) hdiv (by linarith)
    refine ⟨-((2 * t + 1 : ℕ) : ℤ), γ, by linarith, hγ_norm, ?_⟩
    have hmul : (⟨1, -((2 * t + 1 : ℕ) : ℤ)⟩ : GaussianInt) =
        (⟨1, -1⟩ : GaussianInt) * (⟨((t + 1 : ℕ) : ℤ), -(t : ℤ)⟩ : GaussianInt) := by
      ext <;> simp
      ring
    rw [hmul, hpow]
  · have hdiv : (2 : ℤ) ∣ ((t + 1 : ℕ) : ℤ) := by
      rcases (show 2 ∣ t + 1 by omega) with ⟨k, hk⟩
      exact ⟨(k : ℤ), by exact_mod_cast hk⟩
    obtain ⟨γ, hγ_norm, hpow⟩ := exists_gaussian_pow_four_of_sum_one
      (a := -(t : ℤ)) (b := ((t + 1 : ℕ) : ℤ)) hz hodd_z
      (by push_cast; ring) hdiv (by linarith)
    refine ⟨((2 * t + 1 : ℕ) : ℤ), γ, by linarith, hγ_norm, ?_⟩
    have hmul : (⟨1, ((2 * t + 1 : ℕ) : ℤ)⟩ : GaussianInt) =
        (⟨1, -1⟩ : GaussianInt) * (⟨-(t : ℤ), ((t + 1 : ℕ) : ℤ)⟩ : GaussianInt) := by
      ext <;> simp
      ring
    rw [hmul, hpow]

/-! ### Section 3: Fourth-root relation and Chen's Padé elimination -/

private lemma norm_gaussianInt_sq (g : GaussianInt) :
    ‖(g : ℂ)‖ ^ 2 = (g.re : ℝ) ^ 2 + (g.im : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, GaussianInt.toComplex_def]
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.intCast_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  ring

private lemma one_le_norm_gaussianInt {g : GaussianInt} (hg : g ≠ 0) :
    (1 : ℝ) ≤ ‖(g : ℂ)‖ := by
  have hnz : g.re ≠ 0 ∨ g.im ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (Zsqrtd.ext h.1 h.2)
  have hsq_int : (1 : ℤ) ≤ g.re ^ 2 + g.im ^ 2 := by
    rcases hnz with h | h <;> rcases lt_or_gt_of_ne h with h | h <;> nlinarith
  have hsq : (1 : ℝ) ≤ ‖(g : ℂ)‖ ^ 2 := by
    rw [norm_gaussianInt_sq]
    exact_mod_cast hsq_int
  nlinarith [norm_nonneg (g : ℂ)]

private lemma pow_four_eq_pow_four_iff {α β : ℂ} (h : α ^ 4 = β ^ 4) :
    ∃ u : GaussianInt, ‖(u : ℂ)‖ = 1 ∧ α = (u : ℂ) * β := by
  have hfac :
      (α - β) * (α + β) * (α - Complex.I * β) * (α + Complex.I * β) = 0 := by
    have : (α - β) * (α + β) * (α - Complex.I * β) * (α + Complex.I * β) =
        α ^ 4 - β ^ 4 := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [this, h, sub_self]
  simp only [_root_.mul_eq_zero] at hfac
  rcases hfac with ((h1' | h2') | h3) | h4
  · refine ⟨1, by simp, ?_⟩
    simp [sub_eq_zero.mp h1']
  · refine ⟨-1, by simp, ?_⟩
    simp [eq_neg_of_add_eq_zero_left h2']
  · refine ⟨⟨0, 1⟩, ?_, ?_⟩
    · have hsq : ‖((⟨0, 1⟩ : GaussianInt) : ℂ)‖ ^ 2 = 1 := by
        rw [norm_gaussianInt_sq]; norm_num
      nlinarith [norm_nonneg ((⟨0, 1⟩ : GaussianInt) : ℂ)]
    · have hI : ((⟨0, 1⟩ : GaussianInt) : ℂ) = Complex.I := by
        simp [GaussianInt.toComplex_def]
      rw [hI]
      exact sub_eq_zero.mp h3
  · refine ⟨⟨0, -1⟩, ?_, ?_⟩
    · have hsq : ‖((⟨0, -1⟩ : GaussianInt) : ℂ)‖ ^ 2 = 1 := by
        rw [norm_gaussianInt_sq]; norm_num
      nlinarith [norm_nonneg ((⟨0, -1⟩ : GaussianInt) : ℂ)]
    · have hI : ((⟨0, -1⟩ : GaussianInt) : ℂ) = -Complex.I := by
        simp [GaussianInt.toComplex_def]
      rw [hI]
      linear_combination h4

private lemma one_sub_two_div_eq_neg_I_mul_pow_four {Y : ℤ} {γ : GaussianInt}
    (hγ : (γ : ℂ) ≠ 0)
    (hB : (⟨1, Y⟩ : GaussianInt) = (⟨1, -1⟩ : GaussianInt) * γ ^ 4) :
    1 - 2 / ((⟨1, Y⟩ : GaussianInt) : ℂ) =
      -Complex.I * (((star γ : GaussianInt) : ℂ) / (γ : ℂ)) ^ 4 := by
  have h1m : ((⟨1, -1⟩ : GaussianInt) : ℂ) = 1 - Complex.I := by
    simp [GaussianInt.toComplex_def, sub_eq_add_neg]
  have h1p : ((⟨1, 1⟩ : GaussianInt) : ℂ) = 1 + Complex.I := by
    simp [GaussianInt.toComplex_def]
  have hB_C : ((⟨1, Y⟩ : GaussianInt) : ℂ) = (1 - Complex.I) * (γ : ℂ) ^ 4 := by
    have := congrArg (fun g : GaussianInt ↦ (g : ℂ)) hB
    simpa [map_mul, map_pow, h1m] using this
  have hB_star : (⟨1, -Y⟩ : GaussianInt) = (⟨1, 1⟩ : GaussianInt) * (star γ) ^ 4 := by
    have := congrArg star hB
    simpa [star_mul, star_pow, mul_comm] using this
  have hB_star_C : ((⟨1, -Y⟩ : GaussianInt) : ℂ) =
      (1 + Complex.I) * ((star γ : GaussianInt) : ℂ) ^ 4 := by
    have := congrArg (fun g : GaussianInt ↦ (g : ℂ)) hB_star
    simpa [map_mul, map_pow, h1p] using this
  have hB_sub : ((⟨1, Y⟩ : GaussianInt) : ℂ) - 2 = -((⟨1, -Y⟩ : GaussianInt) : ℂ) := by
    simp [GaussianInt.toComplex_def]; ring
  have h1m_ne : (1 - Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hB_ne : ((⟨1, Y⟩ : GaussianInt) : ℂ) ≠ 0 := by
    rw [hB_C]
    exact mul_ne_zero h1m_ne (pow_ne_zero 4 hγ)
  rw [one_sub_div hB_ne, hB_sub, hB_star_C, hB_C, div_pow]
  field_simp [hγ, h1m_ne]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma exists_fourthRoot_approx {y z : ℕ} (hz : 2 ≤ z) (h : y ^ 2 + 1 = 2 * z ^ 4) :
    ∃ U₀ V₀ : GaussianInt,
      ‖(U₀ : ℂ)‖ = Real.sqrt (13 * (z : ℝ)) ∧
      ‖(V₀ : ℂ)‖ = Real.sqrt (13 * (z : ℝ)) ∧
      V₀ ≠ 0 ∧
      ‖(U₀ : ℂ) / (V₀ : ℂ) - fourthRootSeries (2 / ((⟨1, 239⟩ : GaussianInt) : ℂ))‖ ≤
        1 / (Real.sqrt 2 * (z : ℝ) ^ 2) := by
  obtain ⟨Y, γ, hY, hγ_norm, hB⟩ := exists_gaussian_pow_four (by omega) h
  set A : GaussianInt := ⟨1, 239⟩
  set B : GaussianInt := ⟨1, Y⟩
  set γ₀ : GaussianInt := ⟨2, -3⟩
  have hA_eq : A = (⟨1, -1⟩ : GaussianInt) * γ₀ ^ 4 := by
    ext <;> decide
  have hA_norm_sq : ‖(A : ℂ)‖ ^ 2 = 57122 := by
    rw [norm_gaussianInt_sq]; norm_num [A]
  have hA_gt : (4 : ℝ) < ‖(A : ℂ)‖ := by
    nlinarith [norm_nonneg (A : ℂ), hA_norm_sq]
  have h2A_le : ‖(2 : ℂ) / (A : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hB_norm_sq : ‖(B : ℂ)‖ ^ 2 = 2 * (z : ℝ) ^ 4 := by
    rw [norm_gaussianInt_sq]
    have hY_R : (1 : ℝ) + (Y : ℝ) ^ 2 = 2 * (z : ℝ) ^ 4 := by exact_mod_cast hY
    simpa [B] using hY_R
  have hB_norm : ‖(B : ℂ)‖ = Real.sqrt 2 * (z : ℝ) ^ 2 := by
    have hpos : 0 ≤ Real.sqrt 2 * (z : ℝ) ^ 2 := by positivity
    have hsq : (Real.sqrt 2 * (z : ℝ) ^ 2) ^ 2 = 2 * (z : ℝ) ^ 4 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    nlinarith [norm_nonneg (B : ℂ), hB_norm_sq, hsq]
  have h2B_le : ‖(2 : ℂ) / (B : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_ofNat, hB_norm]
    have hzR : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hden_pos : (0 : ℝ) < Real.sqrt 2 * (z : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have hγ₀_norm : ‖(γ₀ : ℂ)‖ ^ 2 = 13 := by
    rw [norm_gaussianInt_sq]; norm_num [γ₀]
  have hγ₀_star_norm : ‖((star γ₀ : GaussianInt) : ℂ)‖ ^ 2 = 13 := by
    rw [norm_gaussianInt_sq]; norm_num [γ₀]
  have hγ_norm_C : ‖(γ : ℂ)‖ ^ 2 = (z : ℝ) := by
    rw [norm_gaussianInt_sq]; exact_mod_cast hγ_norm
  have hγ_star_norm_C : ‖((star γ : GaussianInt) : ℂ)‖ ^ 2 = (z : ℝ) := by
    rw [norm_gaussianInt_sq]
    have : (star γ).re ^ 2 + (star γ).im ^ 2 = (z : ℤ) := by
      simpa using hγ_norm
    exact_mod_cast this
  have hγ₀_ne : (γ₀ : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hγ₀_norm; norm_num at hγ₀_norm
  have hγ₀_star_ne : ((star γ₀ : GaussianInt) : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hγ₀_star_norm; norm_num at hγ₀_star_norm
  have hγ_ne : (γ : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hγ_norm_C
    have : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  have hγ_star_ne : ((star γ : GaussianInt) : ℂ) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hγ_star_norm_C
    have : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  set ω : ℂ := fourthRootSeries (2 / (A : ℂ))
  set fB : ℂ := fourthRootSeries (2 / (B : ℂ))
  have hω4 : ω ^ 4 = -Complex.I * (((star γ₀ : GaussianInt) : ℂ) / (γ₀ : ℂ)) ^ 4 := by
    rw [fourthRootSeries_pow_four (lt_of_le_of_lt h2A_le (by norm_num))]
    exact one_sub_two_div_eq_neg_I_mul_pow_four hγ₀_ne hA_eq
  have hfB4 : fB ^ 4 = -Complex.I * (((star γ : GaussianInt) : ℂ) / (γ : ℂ)) ^ 4 := by
    rw [fourthRootSeries_pow_four (lt_of_le_of_lt h2B_le (by norm_num))]
    exact one_sub_two_div_eq_neg_I_mul_pow_four hγ_ne hB
  set U : GaussianInt := star γ₀ * γ
  set V : GaussianInt := γ₀ * star γ
  have hU_C : (U : ℂ) = ((star γ₀ : GaussianInt) : ℂ) * (γ : ℂ) := by
    simp [U, map_mul]
  have hV_C : (V : ℂ) = (γ₀ : ℂ) * ((star γ : GaussianInt) : ℂ) := by
    simp [V, map_mul]
  have hU_ne : (U : ℂ) ≠ 0 := by rw [hU_C]; exact mul_ne_zero hγ₀_star_ne hγ_ne
  have hV_ne : (V : ℂ) ≠ 0 := by rw [hV_C]; exact mul_ne_zero hγ₀_ne hγ_star_ne
  have hpow4 : (((V : ℂ) / (U : ℂ)) * ω) ^ 4 = fB ^ 4 := by
    rw [mul_pow, hω4, hfB4, hU_C, hV_C]
    field_simp [hγ₀_ne, hγ₀_star_ne, hγ_ne, hγ_star_ne]
  obtain ⟨u, hu_norm, hu_eq⟩ := pow_four_eq_pow_four_iff hpow4
  set U₀ : GaussianInt := u * U
  refine ⟨U₀, V, ?_, ?_, ?_, ?_⟩
  · have hU₀_sq : ‖(U₀ : ℂ)‖ ^ 2 = 13 * (z : ℝ) := by
      rw [show (U₀ : ℂ) = (u : ℂ) * (U : ℂ) by simp [U₀, map_mul], norm_mul, hu_norm, one_mul,
        hU_C, norm_mul, mul_pow, hγ₀_star_norm, hγ_norm_C]
    rw [← Real.sqrt_sq (norm_nonneg (U₀ : ℂ)), hU₀_sq]
  · have hV_sq : ‖(V : ℂ)‖ ^ 2 = 13 * (z : ℝ) := by
      rw [hV_C, norm_mul, mul_pow, hγ₀_norm, hγ_star_norm_C]
    rw [← Real.sqrt_sq (norm_nonneg (V : ℂ)), hV_sq]
  · intro hV0
    apply hV_ne
    simp [hV0]
  · have hω_eq : ω = ((U₀ : ℂ) / (V : ℂ)) * fB := by
      have hU₀_C : (U₀ : ℂ) = (u : ℂ) * (U : ℂ) := by simp [U₀, map_mul]
      rw [hU₀_C]
      have h1 : (V : ℂ) * ω = (u : ℂ) * (U : ℂ) * fB := by
        calc (V : ℂ) * ω = (U : ℂ) * (((V : ℂ) / (U : ℂ)) * ω) := by field_simp [hU_ne]
          _ = (U : ℂ) * ((u : ℂ) * fB) := by rw [hu_eq]
          _ = (u : ℂ) * (U : ℂ) * fB := by ring
      field_simp [hV_ne]
      linear_combination h1
    have hratio_norm : ‖(U₀ : ℂ) / (V : ℂ)‖ = 1 := by
      have hU₀_sq : ‖(U₀ : ℂ)‖ ^ 2 = 13 * (z : ℝ) := by
        rw [show (U₀ : ℂ) = (u : ℂ) * (U : ℂ) by simp [U₀, map_mul], norm_mul, hu_norm, one_mul,
          hU_C, norm_mul, mul_pow, hγ₀_star_norm, hγ_norm_C]
      have hV_sq : ‖(V : ℂ)‖ ^ 2 = 13 * (z : ℝ) := by
        rw [hV_C, norm_mul, mul_pow, hγ₀_norm, hγ_star_norm_C]
      have hUV_eq : ‖(U₀ : ℂ)‖ = ‖(V : ℂ)‖ := by
        nlinarith [norm_nonneg (U₀ : ℂ), norm_nonneg (V : ℂ), hU₀_sq, hV_sq]
      rw [norm_div, hUV_eq, div_self (norm_ne_zero_iff.mpr hV_ne)]
    have hdiff : (U₀ : ℂ) / (V : ℂ) - ω = -((U₀ : ℂ) / (V : ℂ)) * (fB - 1) := by
      rw [hω_eq]; ring
    calc ‖(U₀ : ℂ) / (V : ℂ) - ω‖
        = ‖-((U₀ : ℂ) / (V : ℂ)) * (fB - 1)‖ := by rw [hdiff]
      _ = ‖fB - 1‖ := by rw [norm_mul, norm_neg, hratio_norm, one_mul]
      _ ≤ ‖(2 : ℂ) / (B : ℂ)‖ / 2 := norm_fourthRootSeries_sub_one_le h2B_le
      _ = 1 / (Real.sqrt 2 * (z : ℝ) ^ 2) := by
        rw [norm_div, Complex.norm_ofNat, hB_norm]
        ring

private lemma odd_sq_lt_pow_59 : ∀ r : ℕ, 1 ≤ r → (2 * r + 1) ^ 2 < 59 ^ r
  | 0, h => by omega
  | 1, _ => by norm_num
  | r + 2, _ => by
    have ih := odd_sq_lt_pow_59 (r + 1) (by omega)
    have h1 : (2 * (r + 2) + 1) ^ 2 ≤ 9 * (2 * (r + 1) + 1) ^ 2 := by nlinarith
    have hpos : 0 < 59 ^ (r + 1) := Nat.pow_pos (by omega)
    calc (2 * (r + 2) + 1) ^ 2 ≤ 9 * (2 * (r + 1) + 1) ^ 2 := h1
      _ < 9 * 59 ^ (r + 1) := by nlinarith
      _ < 59 ^ (r + 2) := by
        rw [show 59 ^ (r + 2) = 59 ^ (r + 1) * 59 by rw [pow_succ]]
        omega

private lemma pade_inductive_ineq :
    ∀ s : ℕ, 3 ≤ s →
      36 * 3857 ^ (2 * (s + 2)) * (13 * (2 * s + 1) ^ 2) ^ 3 <
        (237 ^ 2 * 59 ^ (2 * s)) ^ 3 := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    have hstep : (2 * (s + 1) + 1) ^ 6 ≤ 64 * (2 * s + 1) ^ 6 := by
      have h2 : 2 * (s + 1) + 1 ≤ 2 * (2 * s + 1) := by omega
      calc (2 * (s + 1) + 1) ^ 6 ≤ (2 * (2 * s + 1)) ^ 6 := Nat.pow_le_pow_left h2 6
        _ = 64 * (2 * s + 1) ^ 6 := by ring
    have hlhs :
        36 * 3857 ^ (2 * (s + 1 + 2)) * (13 * (2 * (s + 1) + 1) ^ 2) ^ 3 ≤
          (3857 ^ 2 * 64) *
            (36 * 3857 ^ (2 * (s + 2)) * (13 * (2 * s + 1) ^ 2) ^ 3) := by
      have hpow : 3857 ^ (2 * (s + 1 + 2)) = 3857 ^ 2 * 3857 ^ (2 * (s + 2)) := by
        rw [show 2 * (s + 1 + 2) = 2 + 2 * (s + 2) by omega, pow_add]
      rw [hpow]
      calc 36 * (3857 ^ 2 * 3857 ^ (2 * (s + 2))) * (13 * (2 * (s + 1) + 1) ^ 2) ^ 3
          = 36 * 3857 ^ 2 * 3857 ^ (2 * (s + 2)) * 13 ^ 3 * (2 * (s + 1) + 1) ^ 6 := by ring
        _ ≤ 36 * 3857 ^ 2 * 3857 ^ (2 * (s + 2)) * 13 ^ 3 * (64 * (2 * s + 1) ^ 6) := by
            exact Nat.mul_le_mul_left _ hstep
        _ = (3857 ^ 2 * 64) *
              (36 * 3857 ^ (2 * (s + 2)) * (13 * (2 * s + 1) ^ 2) ^ 3) := by ring
    have hrhs :
        (237 ^ 2 * 59 ^ (2 * (s + 1))) ^ 3 =
          59 ^ 6 * (237 ^ 2 * 59 ^ (2 * s)) ^ 3 := by
      have hpow : 59 ^ (2 * (s + 1)) = 59 ^ 2 * 59 ^ (2 * s) := by
        rw [show 2 * (s + 1) = 2 + 2 * s by omega, pow_add]
      rw [hpow]
      ring
    have hcoeff : 3857 ^ 2 * 64 < 59 ^ 6 := by norm_num
    rw [hrhs]
    calc 36 * 3857 ^ (2 * (s + 1 + 2)) * (13 * (2 * (s + 1) + 1) ^ 2) ^ 3
        ≤ (3857 ^ 2 * 64) *
            (36 * 3857 ^ (2 * (s + 2)) * (13 * (2 * s + 1) ^ 2) ^ 3) := hlhs
      _ < (3857 ^ 2 * 64) * (237 ^ 2 * 59 ^ (2 * s)) ^ 3 :=
          Nat.mul_lt_mul_of_pos_left ih (by norm_num)
      _ ≤ 59 ^ 6 * (237 ^ 2 * 59 ^ (2 * s)) ^ 3 :=
          Nat.mul_le_mul_right _ (le_of_lt hcoeff)

private lemma exists_pade_degree_bound {z : ℕ} (hz : 19900000000 < z) :
    ∃ r : ℕ, 3 ≤ r ∧
      13 * (2 * r + 1) ^ 2 * z < 237 ^ 2 * 59 ^ (2 * r) ∧
      36 * 3857 ^ (2 * (r + 1)) < z ^ 3 := by
  classical
  have hex : ∃ k : ℕ,
      13 * (2 * (k + 3) + 1) ^ 2 * z < 237 ^ 2 * 59 ^ (2 * (k + 3)) := by
    set R : ℕ := max 3 (13 * z)
    refine ⟨R - 3, ?_⟩
    have hR : R - 3 + 3 = R := by omega
    rw [hR]
    have hR1 : 1 ≤ R := by omega
    have h1 : (2 * R + 1) ^ 2 < 59 ^ R := odd_sq_lt_pow_59 R hR1
    have h2 : 13 * z < 59 ^ R := by
      calc 13 * z ≤ R := le_max_right _ _
        _ < 2 ^ R := Nat.lt_two_pow_self
        _ ≤ 59 ^ R := Nat.pow_le_pow_left (by omega) R
    have h3 : 13 * z < 237 ^ 2 * 59 ^ R :=
      lt_of_lt_of_le h2 (Nat.le_mul_of_pos_left _ (by norm_num))
    calc 13 * (2 * R + 1) ^ 2 * z = (13 * z) * (2 * R + 1) ^ 2 := by ring
      _ < (237 ^ 2 * 59 ^ R) * 59 ^ R := Nat.mul_lt_mul'' h3 h1
      _ = 237 ^ 2 * 59 ^ (2 * R) := by rw [two_mul, pow_add]; ring
  have hk_spec :
      13 * (2 * (Nat.find hex + 3) + 1) ^ 2 * z < 237 ^ 2 * 59 ^ (2 * (Nat.find hex + 3)) :=
    Nat.find_spec hex
  refine ⟨Nat.find hex + 3, by omega, hk_spec, ?_⟩
  rcases hk : Nat.find hex with _ | k'
  · have hbase : 36 * 3857 ^ 8 < 19900000000 ^ 3 := by norm_num
    have hz3 : 19900000000 ^ 3 < z ^ 3 := Nat.pow_lt_pow_left hz (by omega)
    exact lt_trans hbase hz3
  · have hmin : ¬ (13 * (2 * (k' + 3) + 1) ^ 2 * z < 237 ^ 2 * 59 ^ (2 * (k' + 3))) :=
      Nat.find_min hex (by rw [hk]; exact Nat.lt_succ_self k')
    set s : ℕ := k' + 3
    have hs : 3 ≤ s := by omega
    have hle : 237 ^ 2 * 59 ^ (2 * s) ≤ 13 * (2 * s + 1) ^ 2 * z := Nat.le_of_not_lt hmin
    have hcube : (237 ^ 2 * 59 ^ (2 * s)) ^ 3 ≤ (13 * (2 * s + 1) ^ 2) ^ 3 * z ^ 3 := by
      calc (237 ^ 2 * 59 ^ (2 * s)) ^ 3
          ≤ (13 * (2 * s + 1) ^ 2 * z) ^ 3 := Nat.pow_le_pow_left hle 3
        _ = (13 * (2 * s + 1) ^ 2) ^ 3 * z ^ 3 := by ring
    have hind := pade_inductive_ineq s hs
    have hstrict :
        36 * 3857 ^ (2 * (s + 2)) * (13 * (2 * s + 1) ^ 2) ^ 3 <
          z ^ 3 * (13 * (2 * s + 1) ^ 2) ^ 3 := by
      calc 36 * 3857 ^ (2 * (s + 2)) * (13 * (2 * s + 1) ^ 2) ^ 3
          < (237 ^ 2 * 59 ^ (2 * s)) ^ 3 := hind
        _ ≤ (13 * (2 * s + 1) ^ 2) ^ 3 * z ^ 3 := hcube
        _ = z ^ 3 * (13 * (2 * s + 1) ^ 2) ^ 3 := by ring
    exact Nat.lt_of_mul_lt_mul_right hstrict

private lemma norm_linear_comb_lt_one {z r m : ℕ} {U₀ V₀ : GaussianInt}
    (hz : 0 < z)
    (hm : m = r ∨ m = r + 1)
    (hr1 : 13 * (2 * r + 1) ^ 2 * z < 237 ^ 2 * 59 ^ (2 * r))
    (hr2 : 36 * 3857 ^ (2 * (r + 1)) < z ^ 3)
    (hV_norm : ‖(V₀ : ℂ)‖ = Real.sqrt (13 * (z : ℝ)))
    (hV_ne : (V₀ : ℂ) ≠ 0)
    (happrox :
      ‖(U₀ : ℂ) / (V₀ : ℂ) - fourthRootSeries (2 / ((⟨1, 239⟩ : GaussianInt) : ℂ))‖ ≤
        1 / (Real.sqrt 2 * (z : ℝ) ^ 2)) :
    ‖((U₀ * padeDenInt m ⟨1, 239⟩ - V₀ * padeNumInt m ⟨1, 239⟩ : GaussianInt) : ℂ)‖ < 1 := by
  set A : GaussianInt := ⟨1, 239⟩
  set a : ℝ := ‖(A : ℂ)‖
  set ω : ℂ := fourthRootSeries (2 / (A : ℂ))
  have ha_sq : a ^ 2 = 57122 := by
    dsimp [a]; rw [norm_gaussianInt_sq]; norm_num [A]
  have ha_gt : (239 : ℝ) < a := by nlinarith [norm_nonneg (A : ℂ), ha_sq]
  have ha_pos : (0 : ℝ) < a := by linarith
  have hA_ne : (A : ℂ) ≠ 0 := norm_ne_zero_iff.mp ha_pos.ne'
  have h16a : 16 * (a + 2) ≤ 3857 := by nlinarith [norm_nonneg (A : ℂ), ha_sq]
  have h2a_le : ‖(2 : ℂ) / (A : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    change 2 / a ≤ 1 / 2
    rw [div_le_iff₀ ha_pos]
    linarith
  set Qm : ℂ := Polynomial.aeval (2 / (A : ℂ)) (padeDenQ m)
  set Pm : ℂ := Polynomial.aeval (2 / (A : ℂ)) (padeNumQ m)
  have hL_eq :
      ((U₀ * padeDenInt m A - V₀ * padeNumInt m A : GaussianInt) : ℂ) =
        (4 : ℂ) ^ m * (A : ℂ) ^ m * (V₀ : ℂ) *
          (((U₀ : ℂ) / (V₀ : ℂ) - ω) * Qm - (Pm - ω * Qm)) := by
    rw [map_sub, map_mul, map_mul, padeDenInt_toComplex m hA_ne, padeNumInt_toComplex m hA_ne]
    field_simp [hV_ne]
    ring
  have hL_le :
      ‖((U₀ * padeDenInt m A - V₀ * padeNumInt m A : GaussianInt) : ℂ)‖ ≤
        (4 * a) ^ m * ‖(V₀ : ℂ)‖ * (‖(U₀ : ℂ) / (V₀ : ℂ) - ω‖ * ‖Qm‖) +
        (4 * a) ^ m * ‖(V₀ : ℂ)‖ * ‖Pm - ω * Qm‖ := by
    rw [hL_eq, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat, ← mul_pow]
    have htri :
        ‖((U₀ : ℂ) / (V₀ : ℂ) - ω) * Qm - (Pm - ω * Qm)‖ ≤
          ‖(U₀ : ℂ) / (V₀ : ℂ) - ω‖ * ‖Qm‖ + ‖Pm - ω * Qm‖ := by
      calc ‖((U₀ : ℂ) / (V₀ : ℂ) - ω) * Qm - (Pm - ω * Qm)‖
          ≤ ‖((U₀ : ℂ) / (V₀ : ℂ) - ω) * Qm‖ + ‖Pm - ω * Qm‖ := norm_sub_le _ _
        _ = ‖(U₀ : ℂ) / (V₀ : ℂ) - ω‖ * ‖Qm‖ + ‖Pm - ω * Qm‖ := by rw [norm_mul]
    have hfac_nn : 0 ≤ (4 * a) ^ m * ‖(V₀ : ℂ)‖ := by positivity
    calc (4 * a) ^ m * ‖(V₀ : ℂ)‖ * ‖((U₀ : ℂ) / (V₀ : ℂ) - ω) * Qm - (Pm - ω * Qm)‖
        ≤ (4 * a) ^ m * ‖(V₀ : ℂ)‖ *
            (‖(U₀ : ℂ) / (V₀ : ℂ) - ω‖ * ‖Qm‖ + ‖Pm - ω * Qm‖) :=
          mul_le_mul_of_nonneg_left htri hfac_nn
      _ = _ := by ring
  have hT1 : (4 * a) ^ m * ‖(V₀ : ℂ)‖ * (‖(U₀ : ℂ) / (V₀ : ℂ) - ω‖ * ‖Qm‖) < 1 / 2 := by
    have hQ : ‖Qm‖ ≤ (4 : ℝ) ^ m * (1 + 2 / a) ^ m := by
      have := norm_aeval_padeDenQ_le m (2 / (A : ℂ))
      simpa [Qm, norm_div, Complex.norm_ofNat, a] using this
    have hpow_eq : (4 * a) ^ m * ((4 : ℝ) ^ m * (1 + 2 / a) ^ m) = (16 * (a + 2)) ^ m := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      field_simp [ha_pos.ne']
      ring
    have hm_le : m ≤ r + 1 := by rcases hm with rfl | rfl <;> omega
    have hbase_le : (16 * (a + 2)) ^ m ≤ (3857 : ℝ) ^ (r + 1) := by
      calc (16 * (a + 2)) ^ m ≤ (3857 : ℝ) ^ m :=
            pow_le_pow_left₀ (by positivity) h16a m
        _ ≤ (3857 : ℝ) ^ (r + 1) := pow_le_pow_right₀ (by norm_num) hm_le
    have hprod_le :
        (4 * a) ^ m * ‖(V₀ : ℂ)‖ * (‖(U₀ : ℂ) / (V₀ : ℂ) - ω‖ * ‖Qm‖) ≤
          (3857 : ℝ) ^ (r + 1) * Real.sqrt (13 * (z : ℝ)) / (Real.sqrt 2 * (z : ℝ) ^ 2) := by
      calc (4 * a) ^ m * ‖(V₀ : ℂ)‖ * (‖(U₀ : ℂ) / (V₀ : ℂ) - ω‖ * ‖Qm‖)
          ≤ (4 * a) ^ m * ‖(V₀ : ℂ)‖ *
              ((1 / (Real.sqrt 2 * (z : ℝ) ^ 2)) * ((4 : ℝ) ^ m * (1 + 2 / a) ^ m)) := by
            gcongr
        _ = ((4 * a) ^ m * ((4 : ℝ) ^ m * (1 + 2 / a) ^ m)) * ‖(V₀ : ℂ)‖ /
              (Real.sqrt 2 * (z : ℝ) ^ 2) := by ring
        _ = (16 * (a + 2)) ^ m * Real.sqrt (13 * (z : ℝ)) / (Real.sqrt 2 * (z : ℝ) ^ 2) := by
            rw [hpow_eq, hV_norm]
        _ ≤ (3857 : ℝ) ^ (r + 1) * Real.sqrt (13 * (z : ℝ)) / (Real.sqrt 2 * (z : ℝ) ^ 2) := by
            gcongr
    have hden_pos : (0 : ℝ) < Real.sqrt 2 * (z : ℝ) ^ 2 := by positivity
    refine lt_of_le_of_lt hprod_le ?_
    rw [div_lt_iff₀ hden_pos]
    have hsq_lt :
        ((3857 : ℝ) ^ (r + 1) * Real.sqrt (13 * (z : ℝ))) ^ 2 <
          (1 / 2 * (Real.sqrt 2 * (z : ℝ) ^ 2)) ^ 2 := by
      have hz_pos_R : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
      have hr2_R : (36 : ℝ) * (3857 : ℝ) ^ (2 * (r + 1)) < (z : ℝ) ^ 3 := by
        exact_mod_cast hr2
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num),
        ← pow_mul, mul_comm (r + 1) 2]
      have hpow_z : ((z : ℝ) ^ 2) ^ 2 = (z : ℝ) ^ 3 * (z : ℝ) := by ring
      rw [hpow_z]
      nlinarith [pow_pos (show (0 : ℝ) < 3857 by norm_num) (2 * (r + 1))]
    nlinarith [sq_nonneg ((3857 : ℝ) ^ (r + 1) * Real.sqrt (13 * (z : ℝ))),
      show (0 : ℝ) ≤ (3857 : ℝ) ^ (r + 1) * Real.sqrt (13 * (z : ℝ)) by positivity,
      show (0 : ℝ) ≤ 1 / 2 * (Real.sqrt 2 * (z : ℝ) ^ 2) by positivity]
  have hT2 : (4 * a) ^ m * ‖(V₀ : ℂ)‖ * ‖Pm - ω * Qm‖ < 1 / 2 := by
    have hrem := norm_pade_remainder_le m h2a_le
    have h2a_norm : ‖(2 : ℂ) / (A : ℂ)‖ = 2 / a := by rw [norm_div, Complex.norm_ofNat]
    rw [h2a_norm] at hrem
    have ha2_pos : (0 : ℝ) < a - 2 := by linarith
    have h1m2a_ne : (1 - 2 / a : ℝ) ≠ 0 := by
      have : 2 / a < 1 := (div_lt_one ha_pos).mpr (by linarith)
      linarith
    have hsimp :
        (4 * a) ^ m *
            (((2 * (m : ℝ) + 1) / (4 * (1 - 2 / a))) *
              ((2 / a) ^ 2 / (4 * (1 - 2 / a))) ^ m * (2 / a)) =
          ((2 * (m : ℝ) + 1) / (2 * (a - 2))) * (4 / (a - 2)) ^ m := by
      have hpow_id : (4 * a) ^ m * ((2 / a) ^ 2 / (4 * (1 - 2 / a))) ^ m =
          (4 / (a - 2)) ^ m := by
        rw [← mul_pow]
        congr 1
        field_simp [ha_pos.ne', ha2_pos.ne', h1m2a_ne]
        ring
      have hfront : ((2 * (m : ℝ) + 1) / (4 * (1 - 2 / a))) * (2 / a) =
          (2 * (m : ℝ) + 1) / (2 * (a - 2)) := by
        field_simp [ha_pos.ne', ha2_pos.ne', h1m2a_ne]
        ring
      calc (4 * a) ^ m *
              (((2 * (m : ℝ) + 1) / (4 * (1 - 2 / a))) *
                ((2 / a) ^ 2 / (4 * (1 - 2 / a))) ^ m * (2 / a))
          = (((2 * (m : ℝ) + 1) / (4 * (1 - 2 / a))) * (2 / a)) *
              ((4 * a) ^ m * ((2 / a) ^ 2 / (4 * (1 - 2 / a))) ^ m) := by ring
        _ = ((2 * (m : ℝ) + 1) / (2 * (a - 2))) * (4 / (a - 2)) ^ m := by
            rw [hfront, hpow_id]
    have h4a_le : 4 / (a - 2) ≤ 1 / 59 := by
      rw [div_le_div_iff₀ ha2_pos (by norm_num)]
      linarith
    have h2a_inv : (2 * (m : ℝ) + 1) / (2 * (a - 2)) ≤ (2 * (m : ℝ) + 1) / (2 * 237) := by
      gcongr
      linarith
    have hm_bound :
        (2 * (m : ℝ) + 1) * (1 / 59 : ℝ) ^ m ≤ (2 * (r : ℝ) + 1) * (1 / 59 : ℝ) ^ r := by
      rcases hm with rfl | rfl
      · exact le_rfl
      · rw [pow_succ]
        push_cast
        have hstep : (2 * ((r : ℝ) + 1) + 1) * (1 / 59) ≤ 2 * (r : ℝ) + 1 := by linarith
        calc (2 * ((r : ℝ) + 1) + 1) * ((1 / 59 : ℝ) ^ r * (1 / 59))
            = ((2 * ((r : ℝ) + 1) + 1) * (1 / 59)) * (1 / 59 : ℝ) ^ r := by ring
          _ ≤ (2 * (r : ℝ) + 1) * (1 / 59 : ℝ) ^ r := by gcongr
    have hT2_le :
        (4 * a) ^ m * ‖(V₀ : ℂ)‖ * ‖Pm - ω * Qm‖ ≤
          Real.sqrt (13 * (z : ℝ)) * (2 * (r : ℝ) + 1) / (2 * 237 * (59 : ℝ) ^ r) := by
      calc (4 * a) ^ m * ‖(V₀ : ℂ)‖ * ‖Pm - ω * Qm‖
          ≤ (4 * a) ^ m * ‖(V₀ : ℂ)‖ *
              (((2 * (m : ℝ) + 1) / (4 * (1 - 2 / a))) *
                ((2 / a) ^ 2 / (4 * (1 - 2 / a))) ^ m * (2 / a)) := by
            gcongr
        _ = ‖(V₀ : ℂ)‖ *
              ((4 * a) ^ m *
                (((2 * (m : ℝ) + 1) / (4 * (1 - 2 / a))) *
                  ((2 / a) ^ 2 / (4 * (1 - 2 / a))) ^ m * (2 / a))) := by ring
        _ = Real.sqrt (13 * (z : ℝ)) *
              (((2 * (m : ℝ) + 1) / (2 * (a - 2))) * (4 / (a - 2)) ^ m) := by
            rw [hV_norm, hsimp]
        _ ≤ Real.sqrt (13 * (z : ℝ)) *
              (((2 * (m : ℝ) + 1) / (2 * 237)) * (1 / 59 : ℝ) ^ m) := by
            gcongr
        _ = Real.sqrt (13 * (z : ℝ)) * ((2 * (m : ℝ) + 1) * (1 / 59 : ℝ) ^ m) / (2 * 237) := by
            ring
        _ ≤ Real.sqrt (13 * (z : ℝ)) * ((2 * (r : ℝ) + 1) * (1 / 59 : ℝ) ^ r) / (2 * 237) := by
            gcongr
        _ = Real.sqrt (13 * (z : ℝ)) * (2 * (r : ℝ) + 1) / (2 * 237 * (59 : ℝ) ^ r) := by
            rw [one_div, inv_pow]; ring
    refine lt_of_le_of_lt hT2_le ?_
    have hden_pos : (0 : ℝ) < 2 * 237 * (59 : ℝ) ^ r := by positivity
    rw [div_lt_iff₀ hden_pos]
    have hsq_lt :
        (Real.sqrt (13 * (z : ℝ)) * (2 * (r : ℝ) + 1)) ^ 2 <
          (1 / 2 * (2 * 237 * (59 : ℝ) ^ r)) ^ 2 := by
      have hr1_R : (13 : ℝ) * (2 * (r : ℝ) + 1) ^ 2 * (z : ℝ) <
          (237 : ℝ) ^ 2 * (59 : ℝ) ^ (2 * r) := by
        exact_mod_cast hr1
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hrhs_eq : (1 / 2 * (2 * 237 * (59 : ℝ) ^ r)) ^ 2 =
          (237 : ℝ) ^ 2 * (59 : ℝ) ^ (2 * r) := by
        rw [show (1 / 2 * (2 * 237 * (59 : ℝ) ^ r)) = 237 * (59 : ℝ) ^ r by ring,
          mul_pow, ← pow_mul, mul_comm r 2]
      rw [hrhs_eq]
      linarith
    nlinarith [show (0 : ℝ) ≤ Real.sqrt (13 * (z : ℝ)) * (2 * (r : ℝ) + 1) by positivity,
      show (0 : ℝ) ≤ 1 / 2 * (2 * 237 * (59 : ℝ) ^ r) by positivity]
  linarith

private lemma not_sq_add_one_eq_two_mul_pow_four_of_gt {y z : ℕ}
    (hz : 19900000000 < z) (h : y ^ 2 + 1 = 2 * z ^ 4) : False := by
  obtain ⟨r, _, hr1, hr2⟩ := exists_pade_degree_bound hz
  obtain ⟨U₀, V₀, _, hV_norm, hV_ne_G, happrox⟩ := exists_fourthRoot_approx (by omega) h
  have hA_ne : (⟨1, 239⟩ : GaussianInt) ≠ 0 := by
    intro h0
    have := congrArg Zsqrtd.re h0
    norm_num at this
  obtain ⟨m, hm, hL_ne⟩ := exists_linear_ne_zero r hA_ne (Or.inr hV_ne_G)
  have hm_or : m = r ∨ m = r + 1 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  have hV_ne_C : (V₀ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hV_norm
    have hpos : (0 : ℝ) < Real.sqrt (13 * (z : ℝ)) := by
      have : (0 : ℝ) < (z : ℝ) := by positivity
      positivity
    linarith
  have hge : (1 : ℝ) ≤
      ‖((U₀ * padeDenInt m ⟨1, 239⟩ - V₀ * padeNumInt m ⟨1, 239⟩ : GaussianInt) : ℂ)‖ :=
    one_le_norm_gaussianInt hL_ne
  have hlt :
      ‖((U₀ * padeDenInt m ⟨1, 239⟩ - V₀ * padeNumInt m ⟨1, 239⟩ : GaussianInt) : ℂ)‖ < 1 :=
    norm_linear_comb_lt_one (by omega) hm_or hr1 hr2 hV_norm hV_ne_C happrox
  linarith

/-! ### Section 4: Ljunggren's Quartic Theorem -/

/-- **Ljunggren's Quartic Theorem** (W. Ljunggren, *Zur Theorie der Gleichung
$x^2 + 1 = D y^4$*, Avh. Norske Vid.-Akad. Oslo I **5**, 1942): the only natural-number solutions
to `y ^ 2 + 1 = 2 * z ^ 4` are `(y, z) = (1, 1)` and `(y, z) = (239, 13)`. -/
theorem sq_add_one_eq_two_mul_pow_four_iff {y z : ℕ} :
    y ^ 2 + 1 = 2 * z ^ 4 ↔ (y = 1 ∧ z = 1) ∨ (y = 239 ∧ z = 13) := by
  constructor
  · intro h
    rcases small_or_large_of_sq_add_one_eq_two_mul_pow_four h with h1 | h2 | hgt
    · exact Or.inl h1
    · exact Or.inr h2
    · exact False.elim (not_sq_add_one_eq_two_mul_pow_four_of_gt hgt h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-! ### Section 5: Corollary `(x + 1) * (x ^ 2 + 1) = y ^ 2` -/

private lemma exists_pow_of_coprime_mul_eq_pow {a b c k : ℕ}
    (hab : a.Coprime b) (h : a * b = c ^ k) :
    (∃ u : ℕ, a = u ^ k) ∧ (∃ v : ℕ, b = v ^ k) := by
  have hunit : IsUnit (gcd a b) := by
    rw [hab.gcd_eq_one]
    exact isUnit_one
  have hunit' : IsUnit (gcd b a) := by
    rw [hab.symm.gcd_eq_one]
    exact isUnit_one
  exact ⟨exists_eq_pow_of_mul_eq_pow hunit h,
    exists_eq_pow_of_mul_eq_pow hunit' (by rwa [mul_comm])⟩

private lemma odd_u_impossible {u v : ℕ} (hu : 2 ≤ u) (hu_odd : Odd u) (hv_odd : Odd v)
    (h : v ^ 2 = u ^ 4 + (u ^ 2 - 1) ^ 2) : False := by
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  have hv_gt : u ^ 2 - 1 < v := by nlinarith
  have hprod : (v + (u ^ 2 - 1)) * (v - (u ^ 2 - 1)) = u ^ 4 := by
    zify [hu2, le_of_lt hv_gt] at h ⊢
    nlinarith
  have hsum_odd : Odd (v + (u ^ 2 - 1)) := by
    rcases hu_odd with ⟨a, rfl⟩
    rcases hv_odd with ⟨b, rfl⟩
    have hsq : (2 * a + 1) ^ 2 - 1 = 4 * a ^ 2 + 4 * a := by
      have : (2 * a + 1) ^ 2 = 4 * a ^ 2 + 4 * a + 1 := by ring
      omega
    exact ⟨b + 2 * a ^ 2 + 2 * a, by omega⟩
  have hcop : (v + (u ^ 2 - 1)).Coprime (v - (u ^ 2 - 1)) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd (v + (u ^ 2 - 1)) (v - (u ^ 2 - 1))
    have hd1 : d ∣ v + (u ^ 2 - 1) := Nat.gcd_dvd_left _ _
    have hd2 : d ∣ v - (u ^ 2 - 1) := Nat.gcd_dvd_right _ _
    have hd_u4 : d ∣ u ^ 4 := by
      rw [← hprod]
      exact dvd_mul_of_dvd_left hd1 _
    have hd_2sub : d ∣ 2 * (u ^ 2 - 1) := by
      have : (v + (u ^ 2 - 1)) - (v - (u ^ 2 - 1)) = 2 * (u ^ 2 - 1) := by omega
      rw [← this]
      exact Nat.dvd_sub hd1 hd2
    have hd_odd : Odd d := hsum_odd.of_dvd_nat hd1
    have hd_sub : d ∣ u ^ 2 - 1 := by
      have hcop2 : d.Coprime 2 := by
        rw [Nat.coprime_two_right]
        exact hd_odd
      exact hcop2.dvd_of_dvd_mul_left hd_2sub
    have hcop_u : (u ^ 4).Coprime (u ^ 2 - 1) := by
      have h1 : (u ^ 2).Coprime (u ^ 2 - 1) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have : Nat.gcd (u ^ 2) (u ^ 2 - 1) ∣ u ^ 2 - (u ^ 2 - 1) :=
          Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
        have hsub1 : u ^ 2 - (u ^ 2 - 1) = 1 := by omega
        rw [hsub1] at this
        exact Nat.eq_one_of_dvd_one this
      simpa [show u ^ 4 = (u ^ 2) ^ 2 by ring] using h1.pow_left 2
    exact Nat.eq_one_of_dvd_one (hcop_u ▸ Nat.dvd_gcd hd_u4 hd_sub)
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := exists_pow_of_coprime_mul_eq_pow hcop hprod
  have hAB : A * B = u := by
    have : (A * B) ^ 4 = u ^ 4 := by rw [mul_pow, ← hA, ← hB, hprod]
    exact Nat.pow_left_injective (by omega : 4 ≠ 0) this
  have hBA : B < A := by
    have hu2_gt : 1 < u ^ 2 := by nlinarith only [hu]
    have hlt4 : B ^ 4 < A ^ 4 := by rw [← hA, ← hB]; omega
    by_contra hle
    have : A ^ 4 ≤ B ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  have hB_odd : Odd B := by
    have hB4_odd : Odd (B ^ 4) := by
      rw [← hB]
      rcases hu_odd with ⟨a, rfl⟩
      rcases hv_odd with ⟨b, rfl⟩
      have hsq : (2 * a + 1) ^ 2 - 1 = 4 * a ^ 2 + 4 * a := by
        have : (2 * a + 1) ^ 2 = 4 * a ^ 2 + 4 * a + 1 := by ring
        omega
      refine ⟨b - (2 * a ^ 2 + 2 * a), ?_⟩
      omega
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    rcases hev with ⟨m, rfl⟩
    rcases hB4_odd with ⟨t, ht⟩
    have : (m + m) ^ 4 = 16 * m ^ 4 := by ring
    omega
  have hA_odd : Odd A := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    rcases hev with ⟨m, rfl⟩
    rcases hu_odd with ⟨t, ht⟩
    have h2u : 2 * (m * B) = 2 * t + 1 := by
      have : (m + m) * B = 2 * t + 1 := hAB.trans ht
      linarith
    omega
  have hsub_eq : (A ^ 2 - B ^ 2) ^ 2 = 2 * (B ^ 4 - 1) := by
    have hB1 : 1 ≤ B := by rcases hB_odd with ⟨m, rfl⟩; omega
    have hB2A2 : B ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left (le_of_lt hBA) 2
    have hB4 : 1 ≤ B ^ 4 := Nat.one_le_pow 4 B hB1
    have hdiff : A ^ 4 - B ^ 4 = 2 * (u ^ 2 - 1) := by rw [← hA, ← hB]; omega
    zify [hu2, hB2A2, hB4, Nat.pow_le_pow_left (le_of_lt hBA) 4] at hdiff ⊢
    rw [← hAB] at hdiff
    push_cast at hdiff
    linear_combination hdiff
  have h2_M : 2 ∣ A ^ 2 - B ^ 2 := by
    rcases hA_odd with ⟨a, rfl⟩
    rcases hB_odd with ⟨b, rfl⟩
    have hB2A2 : (2 * b + 1) ^ 2 ≤ (2 * a + 1) ^ 2 := Nat.pow_le_pow_left (le_of_lt hBA) 2
    have hsqA : (2 * a + 1) ^ 2 = 4 * a ^ 2 + 4 * a + 1 := by ring
    have hsqB : (2 * b + 1) ^ 2 = 4 * b ^ 2 + 4 * b + 1 := by ring
    refine ⟨2 * a ^ 2 + 2 * a - (2 * b ^ 2 + 2 * b), ?_⟩
    omega
  rcases h2_M with ⟨M, hM⟩
  have h2_B1 : 2 ∣ B ^ 2 + 1 := by
    rcases hB_odd with ⟨b, rfl⟩
    exact ⟨2 * b ^ 2 + 2 * b + 1, by ring⟩
  rcases h2_B1 with ⟨K, hK⟩
  have hK_odd : Odd K := by
    rcases hB_odd with ⟨b, rfl⟩
    refine ⟨b ^ 2 + b, ?_⟩
    have : (2 * b + 1) ^ 2 + 1 = 2 * (2 * (b ^ 2 + b) + 1) := by ring
    omega
  have hB1 : 1 ≤ B := by rcases hB_odd with ⟨m, rfl⟩; omega
  have hB2 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B hB1
  have hMK : (B ^ 2 - 1) * K = M ^ 2 := by
    have hB4 : 1 ≤ B ^ 4 := Nat.one_le_pow 4 B hB1
    zify [hB2, hB4] at hsub_eq hM hK ⊢
    have hsqM : (2 * (M : ℤ)) ^ 2 = 2 * ((B : ℤ) ^ 4 - 1) := by rw [← hM, hsub_eq]
    have hB4_fac : (B : ℤ) ^ 4 - 1 = ((B : ℤ) ^ 2 - 1) * ((B : ℤ) ^ 2 + 1) := by ring
    rw [hB4_fac, hK] at hsqM
    linarith [hsqM]
  have hcop_BK : (B ^ 2 - 1).Coprime K := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd (B ^ 2 - 1) K
    have hd1 : d ∣ B ^ 2 - 1 := Nat.gcd_dvd_left _ _
    have hd2 : d ∣ K := Nat.gcd_dvd_right _ _
    have hd_2 : d ∣ 2 := by
      have hsub : 2 * K - (B ^ 2 - 1) = 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right hd2 2) hd1
    have hd_odd : Odd d := hK_odd.of_dvd_nat hd2
    have hcop2 : d.Coprime 2 := by
      rw [Nat.coprime_two_right]; exact hd_odd
    exact Nat.eq_one_of_dvd_one (hcop2 ▸ Nat.dvd_gcd dvd_rfl hd_2)
  obtain ⟨⟨s, hs⟩, _⟩ := exists_pow_of_coprime_mul_eq_pow hcop_BK hMK
  have hB_eq1 : B = 1 := by
    have hsB : s ^ 2 + 1 = B ^ 2 := by omega
    have hs_lt : s < B := by nlinarith only [hsB]
    have hs_zero : s = 0 := by nlinarith only [hsB, hs_lt]
    nlinarith only [hsB, hs_zero]
  subst hB_eq1
  simp only [one_pow, Nat.sub_self, mul_zero] at hsub_eq
  have hA_eq1 : A = 1 := by
    have hA2 : A ^ 2 - 1 = 0 := by nlinarith only [hsub_eq]
    have hA2_le : A ^ 2 ≤ 1 := by omega
    nlinarith only [hA2_le, hBA]
  omega

private lemma even_u_solution {u v : ℕ} (hu : 2 ≤ u) (hu_even : Even u) (hv_odd : Odd v)
    (h : v ^ 2 = u ^ 4 + (u ^ 2 - 1) ^ 2) : u = 2 := by
  rcases hu_even with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have hu2 : 1 ≤ (k + k) ^ 2 := by nlinarith only [hk]
  have hkk : (k + k) ^ 2 = 4 * k ^ 2 := by ring
  have h4k2 : 1 ≤ 4 * k ^ 2 := by nlinarith only [hk]
  have h4pos : 0 < (k + k) ^ 4 := by positivity
  have hv_gt : (k + k) ^ 2 - 1 < v := by nlinarith only [h, h4pos]
  have hsum_even : 2 ∣ v + ((k + k) ^ 2 - 1) := by
    rcases hv_odd with ⟨b, rfl⟩
    rw [hkk]
    exact ⟨b + 2 * k ^ 2, by omega⟩
  have hdiff_even : 2 ∣ v - ((k + k) ^ 2 - 1) := by
    rcases hv_odd with ⟨b, rfl⟩
    rw [hkk]
    exact ⟨b + 1 - 2 * k ^ 2, by omega⟩
  rcases hsum_even with ⟨p, hp⟩
  rcases hdiff_even with ⟨q, hq⟩
  have hpq_sum : p + q = v := by omega
  have hpq_diff : p - q = 4 * k ^ 2 - 1 := by omega
  have hpq_prod : p * q = 4 * k ^ 4 := by
    have h4 : (2 * p) * (2 * q) = (k + k) ^ 4 := by
      rw [← hp, ← hq]
      zify [hu2, le_of_lt hv_gt] at h ⊢
      nlinarith only [h]
    have : (k + k) ^ 4 = 16 * k ^ 4 := by ring
    nlinarith only [h4, this]
  have hcop_pq : p.Coprime q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd p q
    have hd1 : d ∣ p := Nat.gcd_dvd_left _ _
    have hd2 : d ∣ q := Nat.gcd_dvd_right _ _
    have hd_sub : d ∣ 4 * k ^ 2 - 1 := hpq_diff ▸ Nat.dvd_sub hd1 hd2
    have hd_4k4 : d ∣ 4 * k ^ 4 := hpq_prod ▸ dvd_mul_of_dvd_left hd1 q
    have hcop_4k4 : (4 * k ^ 4).Coprime (4 * k ^ 2 - 1) := by
      have h1 : (4 * k ^ 2).Coprime (4 * k ^ 2 - 1) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hsub : 4 * k ^ 2 - (4 * k ^ 2 - 1) = 1 := by omega
        have := Nat.dvd_sub (Nat.gcd_dvd_left (4 * k ^ 2) (4 * k ^ 2 - 1))
          (Nat.gcd_dvd_right (4 * k ^ 2) (4 * k ^ 2 - 1))
        rw [hsub] at this
        exact Nat.eq_one_of_dvd_one this
      have h2 : (4 * k ^ 2) ^ 2 = 4 * (4 * k ^ 4) := by ring
      have h3 : (4 * (4 * k ^ 4)).Coprime (4 * k ^ 2 - 1) := h2 ▸ h1.pow_left 2
      exact h3.coprime_mul_left
    exact Nat.eq_one_of_dvd_one (hcop_4k4 ▸ Nat.dvd_gcd hd_4k4 hd_sub)
  rcases Nat.even_or_odd p with hp_ev | hp_odd
  · have hq_odd : Odd q := by
      rcases hp_ev with ⟨a, rfl⟩
      rcases hv_odd with ⟨b, hb⟩
      exact ⟨b - a, by omega⟩
    have h4_p : 4 ∣ p := by
      have h4_pq : 4 ∣ p * q := ⟨k ^ 4, hpq_prod⟩
      have hcop4q : (4 : ℕ).Coprime q := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact (Nat.coprime_two_left.mpr hq_odd).pow_left 2
      exact hcop4q.dvd_of_dvd_mul_right h4_pq
    rcases h4_p with ⟨p', rfl⟩
    have hp'q : p' * q = k ^ 4 := by linarith
    have hcop_p'q : p'.Coprime q := hcop_pq.coprime_mul_left
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := exists_pow_of_coprime_mul_eq_pow hcop_p'q hp'q
    have hAB : A * B = k := by
      have : (A * B) ^ 4 = k ^ 4 := by rw [mul_pow, ← hA, ← hB, hp'q]
      exact Nat.pow_left_injective (by omega : 4 ≠ 0) this
    have hZ : (2 * (A : ℤ) ^ 2 - (B : ℤ) ^ 2) ^ 2 + 1 = 2 * (B : ℤ) ^ 4 := by
      have hdiffZ : (4 * p' : ℤ) - (q : ℤ) = 4 * (k : ℤ) ^ 2 - 1 := by
        have h2 : q ≤ 4 * p' := by omega
        zify [h4k2, h2] at hpq_diff
        exact hpq_diff
      rw [hA, hB, ← hAB] at hdiffZ
      push_cast at hdiffZ
      linear_combination hdiffZ
    set Y₀ : ℕ := (2 * (A : ℤ) ^ 2 - (B : ℤ) ^ 2).natAbs
    have hY₀ : Y₀ ^ 2 + 1 = 2 * B ^ 4 := by
      have h1 : (Y₀ : ℤ) ^ 2 + 1 = 2 * (B : ℤ) ^ 4 := by
        simpa [Y₀, Int.natAbs_sq] using hZ
      exact_mod_cast h1
    rcases sq_add_one_eq_two_mul_pow_four_iff.mp hY₀ with ⟨hY1, hB1⟩ | ⟨hY239, hB13⟩
    · subst hB1
      have hA_pos : 1 ≤ A := by
        by_contra h0
        have : A = 0 := by omega
        subst this; omega
      have hA_eq : 2 * (A : ℤ) ^ 2 - 1 = 1 ∨ 2 * (A : ℤ) ^ 2 - 1 = -1 := by
        have hnat : (2 * (A : ℤ) ^ 2 - 1).natAbs = 1 := by simpa [Y₀] using hY1
        rcases Int.natAbs_eq (2 * (A : ℤ) ^ 2 - 1) with h1 | h1 <;> omega
      have hA1 : A = 1 := by
        rcases hA_eq with h1 | h1 <;> nlinarith only [h1, hA_pos]
      omega
    · subst hB13
      have hA_eq : 2 * (A : ℤ) ^ 2 - 169 = 239 ∨ 2 * (A : ℤ) ^ 2 - 169 = -239 := by
        have hnat : (2 * (A : ℤ) ^ 2 - 169).natAbs = 239 := by
          simpa [Y₀] using hY239
        rcases Int.natAbs_eq (2 * (A : ℤ) ^ 2 - 169) with h1 | h1 <;> omega
      rcases hA_eq with h1 | h1
      · have hA2 : A ^ 2 = 204 := by
          have : (A : ℤ) ^ 2 = 204 := by linarith
          exact_mod_cast this
        have : A ≤ 14 ∨ 15 ≤ A := by omega
        rcases this with h' | h' <;> nlinarith only [hA2, h']
      · nlinarith only [h1]
  · have h4_q : 4 ∣ q := by
      have h4_pq : 4 ∣ p * q := ⟨k ^ 4, hpq_prod⟩
      have hcop4p : (4 : ℕ).Coprime p := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact (Nat.coprime_two_left.mpr hp_odd).pow_left 2
      exact hcop4p.dvd_of_dvd_mul_left h4_pq
    rcases h4_q with ⟨q', rfl⟩
    have hpq' : p * q' = k ^ 4 := by linarith
    have hcop_pq' : p.Coprime q' := hcop_pq.coprime_mul_left_right
    obtain ⟨⟨B, hB⟩, ⟨A, hA⟩⟩ := exists_pow_of_coprime_mul_eq_pow hcop_pq' hpq'
    have hB_odd : Odd B := by
      by_contra hev
      rw [Nat.not_odd_iff_even] at hev
      rcases hev with ⟨m, rfl⟩
      rcases hp_odd with ⟨t, ht⟩
      rw [hB] at ht
      have : (m + m) ^ 4 = 16 * m ^ 4 := by ring
      omega
    have hmod : (B ^ 4) % 4 = 1 := by
      rcases hB_odd with ⟨m, rfl⟩
      have : (2 * m + 1) ^ 4 = 4 * (4 * m ^ 4 + 8 * m ^ 3 + 6 * m ^ 2 + 2 * m) + 1 := by ring
      omega
    have hB4_eq : B ^ 4 + 1 = 4 * (A ^ 4 + k ^ 2) := by omega
    omega

/-- For `x ≥ 2`, `(x + 1) * (x ^ 2 + 1) = y ^ 2` holds in `ℕ` if and only if `x = 7` and
`y = 20`. -/
theorem add_one_mul_sq_add_one_eq_sq_iff {x y : ℕ} (hx : 2 ≤ x) :
    (x + 1) * (x ^ 2 + 1) = y ^ 2 ↔ x = 7 ∧ y = 20 := by
  constructor
  · intro h
    rcases Nat.even_or_odd x with hx_ev | hx_odd
    · exfalso
      have hcop : (x + 1).Coprime (x ^ 2 + 1) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        set d := Nat.gcd (x + 1) (x ^ 2 + 1)
        have hd1 : d ∣ x + 1 := Nat.gcd_dvd_left _ _
        have hd2 : d ∣ x ^ 2 + 1 := Nat.gcd_dvd_right _ _
        have hd_2 : d ∣ 2 := by
          have hmul : d ∣ (x + 1) * (x - 1) := dvd_mul_of_dvd_left hd1 _
          have hadd : (x + 1) * (x - 1) + 2 = x ^ 2 + 1 := by
            zify [show 1 ≤ x by omega]
            ring
          have hsub : (x ^ 2 + 1) - (x + 1) * (x - 1) = 2 := by omega
          rw [← hsub]
          exact Nat.dvd_sub hd2 hmul
        have hx1_odd : Odd (x + 1) := by
          rcases hx_ev with ⟨m, rfl⟩; exact ⟨m, by ring⟩
        have hd_odd : Odd d := hx1_odd.of_dvd_nat hd1
        have hcop2 : d.Coprime 2 := by rw [Nat.coprime_two_right]; exact hd_odd
        exact Nat.eq_one_of_dvd_one (hcop2 ▸ Nat.dvd_gcd dvd_rfl hd_2)
      obtain ⟨_, ⟨v, hv⟩⟩ := exists_pow_of_coprime_mul_eq_pow hcop h
      exact not_sq_of_between (s := x) (by nlinarith) (by nlinarith) v hv.symm
    · rcases hx_odd with ⟨m, rfl⟩
      have hm : 1 ≤ m := by omega
      have h2y : 2 ∣ y := by
        have h4 : 2 ∣ y ^ 2 := by
          refine ⟨2 * (m + 1) * (2 * m ^ 2 + 2 * m + 1), ?_⟩
          nlinarith
        exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h4
      rcases h2y with ⟨w, rfl⟩
      have hmw : (m + 1) * (2 * m ^ 2 + 2 * m + 1) = w ^ 2 := by nlinarith
      have hcop : (m + 1).Coprime (2 * m ^ 2 + 2 * m + 1) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        set d := Nat.gcd (m + 1) (2 * m ^ 2 + 2 * m + 1)
        have hd1 : d ∣ m + 1 := Nat.gcd_dvd_left _ _
        have hd2 : d ∣ 2 * m ^ 2 + 2 * m + 1 := Nat.gcd_dvd_right _ _
        have hd_1 : d ∣ 1 := by
          have hsub : (2 * m ^ 2 + 2 * m + 1) - 2 * m * (m + 1) = 1 := by
            have : 2 * m * (m + 1) = 2 * m ^ 2 + 2 * m := by ring
            omega
          rw [← hsub]
          exact Nat.dvd_sub hd2 (dvd_mul_of_dvd_right hd1 (2 * m))
        exact Nat.eq_one_of_dvd_one hd_1
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := exists_pow_of_coprime_mul_eq_pow hcop hmw
      have hu2 : 2 ≤ u := by nlinarith
      have hv_odd : Odd v := by
        have hv2_odd : Odd (v ^ 2) := ⟨m ^ 2 + m, by linarith⟩
        by_contra hev
        rw [Nat.not_odd_iff_even] at hev
        rcases hev with ⟨a, rfl⟩
        rcases hv2_odd with ⟨b, hb⟩
        have : (a + a) ^ 2 = 4 * a ^ 2 := by ring
        omega
      have hv_eq : v ^ 2 = u ^ 4 + (u ^ 2 - 1) ^ 2 := by
        have hm_eq : m = u ^ 2 - 1 := by omega
        rw [hm_eq] at hv
        zify [show 1 ≤ u ^ 2 by nlinarith] at hv ⊢
        nlinarith
      rcases Nat.even_or_odd u with hu_ev | hu_odd
      · have hu_eq2 : u = 2 := even_u_solution hu2 hu_ev hv_odd hv_eq
        have hm_eq3 : m = 3 := by nlinarith
        subst hm_eq3
        refine ⟨rfl, ?_⟩
        have hw : w = 10 := by nlinarith
        omega
      · exact False.elim (odd_u_impossible hu2 hu_odd hv_odd hv_eq)
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Boundary sharpness witness at `x = 1` for `Nat.add_one_mul_sq_add_one_eq_sq_iff`:
`(1 + 1) * (1 ^ 2 + 1) = 2 ^ 2`. -/
theorem add_one_mul_sq_add_one_eq_sq_one_witness : (1 + 1) * (1 ^ 2 + 1) = 2 ^ 2 := by
  norm_num

end Nat
