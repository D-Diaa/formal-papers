/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Moments.Hamburger

/-!
# Degenerate Hamburger Moment Sequences and Exponential-Rate Rigidity

This module develops rigidity theorems for Hamburger moment sequences on $\mathbb{R}$ when a
Cauchy--Schwarz Hankel inequality $b_k^2 \le b_0 b_{2k}$ holds with equality ($b_0 = 1$),
together with consequences for sequences of exponential moments $s_n(t) = e^{-\alpha_n t}$, all
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Odd-order degenerate moment rigidity**: if $b_0 = 1$ and $b_{4m+2} = b_{2m+1}^2$, then
   every representing probability measure is supported at the unique real $(2m+1)$-st root $r$
   of $b_{2m+1}$, forcing $b_n = r^n$ for all $n \in \mathbb{N}$ (and
   $b_n = b_{2m+1}^{n/(2m+1)}$ whenever $b_{2m+1} \ge 0$).
2. **Even-order degenerate moment rigidity**: if $b_0 = 1$, $m \ge 1$, and $b_{4m} = b_{2m}^2$,
   then every representing probability measure is supported on $\{-r, r\}$ with
   $r = b_{2m}^{1/(2m)}$ and upper-atom weight $p = (b_1 + r)/(2r)$, determining all even and
   odd moments explicitly.
3. **Exponential-rate midpoint inequalities and linearity rigidity**: if
   $n \mapsto e^{-\alpha_n t}$ is a Hamburger moment sequence for all $t > 0$, then
   $\alpha_{2j} + \alpha_{2k} \le 2\alpha_{j+k}$ for all $j, k \in \mathbb{N}$; if in addition
   $\alpha_0 = 0$ and $\alpha_2 = 2\alpha_1$, then $\alpha_n = n \alpha_1$ for all
   $n \in \mathbb{N}$.

## Main results

- `PaperLib.MeasureTheory.IsHamburgerMomentSeq.eq_pow_of_sq_middle_odd`,
  `PaperLib.MeasureTheory.IsHamburgerMomentSeq.eq_rpow_of_sq_middle_odd`: odd-order degenerate
  moment rigidity and nonnegative fractional-power formula.
- `PaperLib.MeasureTheory.IsHamburgerMomentSeq.eq_twoPoint_of_sq_middle_even`,
  `PaperLib.MeasureTheory.isHamburgerMomentSeq_twoPointSymmetric`: even-order symmetric two-point
  moment rigidity and explicit witness.
- `PaperLib.MeasureTheory.IsHamburgerMomentSeq.two_mul_le_add_of_exp`,
  `PaperLib.MeasureTheory.IsHamburgerMomentSeq.concave_exp_rate`,
  `PaperLib.MeasureTheory.IsHamburgerMomentSeq.linear_exp_rate_of_two`: Hankel exponential-rate
  midpoint inequalities and linearity rigidity.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics, Springer International
  Publishing, 2017, doi:10.1007/978-3-319-64546-9, ISBN 9783319645452.
* J. A. Shohat and J. D. Tamarkin, *The Problem of Moments*, Mathematical Surveys and Monographs
  1, American Mathematical Society, 1943, doi:10.1090/surv/001, ISBN 9780821815014.
* N. I. Akhiezer, *The Classical Moment Problem and Some Related Questions in Analysis*, Society
  for Industrial and Applied Mathematics, 2020, doi:10.1137/1.9781611976397, ISBN 9781611976380.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer Nature Switzerland, 2021,
  doi:10.1007/978-3-030-61871-1, ISBN 9783030618711.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory

private lemma rpow_one_div_pow_nat {y : ℝ} (hy : 0 ≤ y) (k n : ℕ) :
    (y ^ ((1 : ℝ) / k)) ^ n = y ^ ((n : ℝ) / k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy, one_div_mul_eq_div]

private lemma rpow_one_div_pow_self {y : ℝ} (hy : 0 ≤ y) {k : ℕ} (hk : 1 ≤ k) :
    (y ^ ((1 : ℝ) / k)) ^ k = y := by
  simpa [one_div] using Real.rpow_inv_natCast_pow hy (by omega)

private lemma odd_root_pow (c : ℝ) (m : ℕ) :
    (if 0 ≤ c then c ^ ((1 : ℝ) / (2 * m + 1)) else -((-c) ^ ((1 : ℝ) / (2 * m + 1)))) ^
      (2 * m + 1) = c := by
  split_ifs with hc
  · have h := rpow_one_div_pow_self hc (k := 2 * m + 1) (by omega)
    push_cast at h
    exact h
  · have hc' : 0 ≤ -c := by linarith
    have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have h := rpow_one_div_pow_self hc' (k := 2 * m + 1) (by omega)
    push_cast at h
    rw [hodd.neg_pow, h, neg_neg]

private lemma integral_sq_sub_eq_zero_of_represents {μ : Measure ℝ} {b : ℕ → ℝ}
    (hprob : IsProbabilityMeasure μ) (hμ : RepresentsHamburgerMoment μ b) (k : ℕ)
    (hsq : b (2 * k) = b k ^ 2) :
    (fun x : ℝ ↦ (x ^ k - b k) ^ 2) =ᵐ[μ] 0 := by
  have hint2k : Integrable (fun x : ℝ ↦ x ^ (2 * k)) μ := hμ.integrable_pow (2 * k)
  have hintk : Integrable (fun x : ℝ ↦ x ^ k) μ := hμ.integrable_pow k
  have hintc : Integrable (fun _ : ℝ ↦ b k ^ 2) μ := integrable_const (b k ^ 2)
  have heq : (fun x : ℝ ↦ (x ^ k - b k) ^ 2) =
      fun x : ℝ ↦ x ^ (2 * k) - 2 * b k * x ^ k + b k ^ 2 := by
    ext x; rw [two_mul, pow_add]; ring
  have hint : Integrable (fun x : ℝ ↦ (x ^ k - b k) ^ 2) μ := by
    rw [heq]; exact (hint2k.sub (hintk.const_mul (2 * b k))).add hintc
  have hval : ∫ x : ℝ, (x ^ k - b k) ^ 2 ∂μ = 0 := by
    simp only [heq]
    rw [integral_add (f := fun x : ℝ ↦ x ^ (2 * k) - 2 * b k * x ^ k)
        (g := fun _ : ℝ ↦ b k ^ 2) (hint2k.sub (hintk.const_mul (2 * b k))) hintc,
      integral_sub (f := fun x : ℝ ↦ x ^ (2 * k)) (g := fun x : ℝ ↦ 2 * b k * x ^ k)
        hint2k (hintk.const_mul (2 * b k)),
      integral_const_mul, hμ.integral_pow_eq (2 * k), hμ.integral_pow_eq k,
      integral_const, probReal_univ, one_smul, hsq]
    ring
  exact (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hint).mp hval

/-- **Degenerate odd-order Hamburger moment rigidity**: if a Hamburger moment sequence
$b : \mathbb{N} \to \mathbb{R}$ satisfies $b_0 = 1$ and $b_{4m+2} = b_{2m+1}^2$ for some
$m \in \mathbb{N}$, then every representing probability measure is supported at the unique real
$(2m+1)$-st root $r$ of $b_{2m+1}$, so $b_n = r^n$ for all $n \in \mathbb{N}$. -/
theorem IsHamburgerMomentSeq.eq_pow_of_sq_middle_odd {b : ℕ → ℝ} (hb : IsHamburgerMomentSeq b)
    (hb0 : b 0 = 1) (m : ℕ) (hsq : b (4 * m + 2) = b (2 * m + 1) ^ 2) :
    ∃ r : ℝ, r ^ (2 * m + 1) = b (2 * m + 1) ∧ ∀ n : ℕ, b n = r ^ n := by
  obtain ⟨μ, hprob, hμ⟩ := exists_isProbabilityMeasure_representsHamburgerMoment_iff.mpr
    ⟨isHamburgerMomentSeq_iff_isHankelPosSemidef.mp hb, hb0⟩
  have hae_sq : (fun x : ℝ ↦ (x ^ (2 * m + 1) - b (2 * m + 1)) ^ 2) =ᵐ[μ] 0 :=
    integral_sq_sub_eq_zero_of_represents hprob hμ (2 * m + 1)
      (by convert hsq using 2; omega)
  let r : ℝ := if 0 ≤ b (2 * m + 1) then (b (2 * m + 1)) ^ ((1 : ℝ) / (2 * m + 1))
    else -((-b (2 * m + 1)) ^ ((1 : ℝ) / (2 * m + 1)))
  have hr_pow : r ^ (2 * m + 1) = b (2 * m + 1) := odd_root_pow (b (2 * m + 1)) m
  have hinj : Function.Injective (fun x : ℝ ↦ x ^ (2 * m + 1)) :=
    (Odd.strictMono_pow ⟨m, rfl⟩).injective
  have hae_eq : ∀ᵐ x ∂μ, x = r := by
    filter_upwards [hae_sq] with x hx
    have hx' : x ^ (2 * m + 1) = r ^ (2 * m + 1) := by
      rw [hr_pow, ← sub_eq_zero]
      exact sq_eq_zero_iff.mp hx
    exact hinj hx'
  refine ⟨r, hr_pow, fun n ↦ ?_⟩
  have hae_pow : (fun x : ℝ ↦ x ^ n) =ᵐ[μ] fun _ ↦ r ^ n := by
    filter_upwards [hae_eq] with x hx
    rw [hx]
  rw [← hμ.integral_pow_eq n, integral_congr_ae hae_pow, integral_const, probReal_univ, one_smul]

/-- **Nonnegative odd-order degenerate moment formula**: under the hypotheses of
`PaperLib.MeasureTheory.IsHamburgerMomentSeq.eq_pow_of_sq_middle_odd`, if $b_{2m+1} \ge 0$, then
$b_n = b_{2m+1}^{n/(2m+1)}$ for every $n \in \mathbb{N}$. -/
theorem IsHamburgerMomentSeq.eq_rpow_of_sq_middle_odd {b : ℕ → ℝ} (hb : IsHamburgerMomentSeq b)
    (hb0 : b 0 = 1) (m : ℕ) (hnonneg : 0 ≤ b (2 * m + 1))
    (hsq : b (4 * m + 2) = b (2 * m + 1) ^ 2) :
    ∀ n : ℕ, b n = (b (2 * m + 1)) ^ ((n : ℝ) / (2 * m + 1)) := by
  obtain ⟨r, hr_pow, hbn⟩ := IsHamburgerMomentSeq.eq_pow_of_sq_middle_odd hb hb0 m hsq
  have hinj : Function.Injective (fun x : ℝ ↦ x ^ (2 * m + 1)) :=
    (Odd.strictMono_pow ⟨m, rfl⟩).injective
  have hr_eq : r = (b (2 * m + 1)) ^ ((1 : ℝ) / (2 * m + 1)) := by
    apply hinj
    dsimp only
    have h := rpow_one_div_pow_self hnonneg (k := 2 * m + 1) (by omega)
    push_cast at h
    rw [hr_pow, h]
  intro n
  rw [hbn n, hr_eq]
  have h := rpow_one_div_pow_nat hnonneg (2 * m + 1) n
  push_cast at h
  exact h

/-- **Degenerate even-order Hamburger moment rigidity (symmetric two-point support)**: if a
Hamburger moment sequence $b : \mathbb{N} \to \mathbb{R}$ satisfies $b_0 = 1$ and
$b_{4m} = b_{2m}^2$ for some $m \ge 1$, then every representing probability measure is
supported on $\{-r, r\}$ with $r = b_{2m}^{1/(2m)}$ and upper-atom weight
$p = (b_1 + r)/(2r)$, determining all even and odd moments explicitly. -/
theorem IsHamburgerMomentSeq.eq_twoPoint_of_sq_middle_even {b : ℕ → ℝ}
    (hb : IsHamburgerMomentSeq b) (hb0 : b 0 = 1) {m : ℕ} (hm : 1 ≤ m)
    (hsq : b (4 * m) = b (2 * m) ^ 2) :
    let r : ℝ := (b (2 * m)) ^ ((1 : ℝ) / (2 * m))
    let p : ℝ := (b 1 + r) / (2 * r)
    (∀ n : ℕ, b (2 * n) = (b (2 * m)) ^ ((n : ℝ) / m)) ∧
      (∀ n : ℕ,
        b (2 * n + 1) =
          (b (2 * m)) ^ ((2 * n + 1 : ℝ) / (2 * m)) * p -
            (b (2 * m)) ^ ((2 * n + 1 : ℝ) / (2 * m)) * (1 - p)) := by
  dsimp only
  have hpsd : IsHankelPosSemidef b := isHamburgerMomentSeq_iff_isHankelPosSemidef.mp hb
  have hb2m_nonneg : 0 ≤ b (2 * m) := hpsd.even_nonneg m
  obtain ⟨μ, hprob, hμ⟩ :=
    exists_isProbabilityMeasure_representsHamburgerMoment_iff.mpr ⟨hpsd, hb0⟩
  have hae_sq : (fun x : ℝ ↦ (x ^ (2 * m) - b (2 * m)) ^ 2) =ᵐ[μ] 0 :=
    integral_sq_sub_eq_zero_of_represents hprob hμ (2 * m)
      (by convert hsq using 2; omega)
  let r : ℝ := (b (2 * m)) ^ ((1 : ℝ) / (2 * m))
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg hb2m_nonneg _
  have hr_pow2m : r ^ (2 * m) = b (2 * m) := by
    dsimp only [r]
    have h := rpow_one_div_pow_self hb2m_nonneg (k := 2 * m) (by omega)
    push_cast at h
    exact h
  have hae_two : ∀ᵐ x ∂μ, x = r ∨ x = -r := by
    filter_upwards [hae_sq] with x hx
    have hx_pow : x ^ (2 * m) = r ^ (2 * m) := by
      rw [hr_pow2m, ← sub_eq_zero]
      exact sq_eq_zero_iff.mp hx
    have heven_m : Even (2 * m) := ⟨m, two_mul m⟩
    have habs_pow : |x| ^ (2 * m) = |r| ^ (2 * m) := by
      rw [heven_m.pow_abs, heven_m.pow_abs, hx_pow]
    have habs : |x| = r := by
      rw [← abs_of_nonneg hr_nonneg]
      exact (pow_left_inj₀ (abs_nonneg x) (abs_nonneg r) (by omega)).mp habs_pow
    exact eq_or_eq_neg_of_abs_eq habs
  have hae_even : ∀ n : ℕ, (fun x : ℝ ↦ x ^ (2 * n)) =ᵐ[μ] fun _ ↦ r ^ (2 * n) := by
    intro n
    filter_upwards [hae_two] with x hx
    rcases hx with rfl | rfl
    · rfl
    · exact Even.neg_pow ⟨n, two_mul n⟩ r
  have hae_odd : ∀ n : ℕ, (fun x : ℝ ↦ x ^ (2 * n + 1)) =ᵐ[μ] fun x : ℝ ↦ x * r ^ (2 * n) := by
    intro n
    filter_upwards [hae_two] with x hx
    rw [pow_succ, mul_comm]
    rcases hx with rfl | rfl
    · rfl
    · rw [Even.neg_pow ⟨n, two_mul n⟩ r]
  have hb_even_r : ∀ n : ℕ, b (2 * n) = r ^ (2 * n) := fun n ↦ by
    rw [← hμ.integral_pow_eq (2 * n), integral_congr_ae (hae_even n), integral_const,
      probReal_univ, one_smul]
  have hb_odd_r : ∀ n : ℕ, b (2 * n + 1) = b 1 * r ^ (2 * n) := fun n ↦ by
    have h1 : ∫ x : ℝ, x ∂μ = b 1 := by
      simpa using hμ.integral_pow_eq 1
    rw [← hμ.integral_pow_eq (2 * n + 1), integral_congr_ae (hae_odd n), integral_mul_const, h1]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [hb_even_r n]
    have h := rpow_one_div_pow_nat hb2m_nonneg (2 * m) (2 * n)
    push_cast at h
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : (2 * (n : ℝ)) / (2 * (m : ℝ)) = (n : ℝ) / (m : ℝ) := by
      field_simp [hm_ne]
    rw [hdiv] at h
    exact h
  · have hr_odd : (b (2 * m)) ^ ((2 * n + 1 : ℝ) / (2 * m)) = r ^ (2 * n + 1) := by
      have h := rpow_one_div_pow_nat hb2m_nonneg (2 * m) (2 * n + 1)
      push_cast at h
      exact h.symm
    rw [hb_odd_r n, hr_odd]
    rcases eq_or_ne r 0 with hr0 | hr_ne
    · have hb1_zero : b 1 = 0 := by
        have hae_zero : (fun x : ℝ ↦ x ^ 1) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hae_two] with x hx
          rcases hx with rfl | rfl <;> simp [hr0]
        rw [← hμ.integral_pow_eq 1, integral_congr_ae hae_zero, integral_zero]
      simp [hb1_zero, hr0]
    · dsimp only [r] at hr_ne ⊢
      rw [pow_succ']
      field_simp [hr_ne]
      ring

/-- **Symmetric two-point Hamburger moment witness**: for any $r \in \mathbb{R}$ and
$p \in [0, 1]$, the convex combination $p\,\delta_r + (1 - p)\,\delta_{-r}$ represents the
Hamburger moment sequence $b_{2n} = r^{2n}$, $b_{2n+1} = (2p - 1) r^{2n+1}$ with $b_0 = 1$
and $b_{4m} = b_{2m}^2$. -/
theorem isHamburgerMomentSeq_twoPointSymmetric (r : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsHamburgerMomentSeq (fun n ↦ p * r ^ n + (1 - p) * (-r) ^ n) := by
  let μ₁ : Measure ℝ := ENNReal.ofReal p • Measure.dirac r
  let μ₂ : Measure ℝ := ENNReal.ofReal (1 - p) • Measure.dirac (-r)
  have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hfin : IsFiniteMeasure (μ₁ + μ₂) := ⟨by simp [μ₁, μ₂, ENNReal.add_lt_top]⟩
  refine ⟨μ₁ + μ₂, ⟨hfin, fun n ↦ ⟨?_, ?_⟩⟩⟩
  · exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  · dsimp only [μ₁, μ₂]
    rw [integral_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      integral_dirac' (fun x : ℝ ↦ x ^ n) r (continuous_id.pow n).stronglyMeasurable,
      integral_dirac' (fun x : ℝ ↦ x ^ n) (-r) (continuous_id.pow n).stronglyMeasurable]
    simp [ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal h1]

/-- **Hankel exponential-rate inequality**: if $n \mapsto e^{-\alpha_n}$ is a Hamburger moment
sequence, then $\alpha_{2j} + \alpha_{2k} \le 2\alpha_{j+k}$ for all $j, k \in \mathbb{N}$. -/
theorem IsHamburgerMomentSeq.two_mul_le_add_of_exp {α : ℕ → ℝ}
    (h : IsHamburgerMomentSeq (fun n ↦ Real.exp (-α n))) (j k : ℕ) :
    α (2 * j) + α (2 * k) ≤ 2 * α (j + k) := by
  have hcs := (isHamburgerMomentSeq_iff_isHankelPosSemidef.mp h).sq_add_le_mul j k
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp] at hcs
  push_cast at hcs
  linarith

/-- **Exponential-rate midpoint inequalities**: if $n \mapsto e^{-\alpha_n t}$ is a Hamburger
moment sequence for every $t > 0$, then $\alpha$ satisfies midpoint concavity along even
neighbors $\alpha_{2(m-1)} + \alpha_{2(m+1)} \le 2\alpha_{2m}$ ($m \ge 1$), the mixed-parity
Hankel bound $\alpha_{2n} + \alpha_{2i} \le 2\alpha_{n+i}$, and the odd-doubled midpoint bound
$\alpha_{2(2i+1)} + \alpha_{2(2i+2n+1)} \le 2\alpha_{4i+2n+2}$. -/
theorem IsHamburgerMomentSeq.concave_exp_rate {α : ℕ → ℝ}
    (h : ∀ t : ℝ, 0 < t → IsHamburgerMomentSeq (fun n ↦ Real.exp (-α n * t))) :
    (∀ m : ℕ, 1 ≤ m → α (2 * (m - 1)) + α (2 * (m + 1)) ≤ 2 * α (2 * m)) ∧
      (∀ i n : ℕ, α (2 * n) + α (2 * i) ≤ 2 * α (n + i)) ∧
      (∀ i n : ℕ,
        α (2 * (2 * i + 1)) + α (2 * (2 * i + 2 * n + 1)) ≤ 2 * α (4 * i + 2 * n + 2)) := by
  have h1 : IsHamburgerMomentSeq (fun n ↦ Real.exp (-α n)) := by
    simpa using h 1 zero_lt_one
  refine ⟨fun m hm ↦ ?_, fun i n ↦ IsHamburgerMomentSeq.two_mul_le_add_of_exp h1 n i,
      fun i n ↦ ?_⟩
  · have hstep := IsHamburgerMomentSeq.two_mul_le_add_of_exp h1 (m - 1) (m + 1)
    have hidx : m - 1 + (m + 1) = 2 * m := by omega
    rwa [hidx] at hstep
  · have hstep := IsHamburgerMomentSeq.two_mul_le_add_of_exp h1 (2 * i + 1) (2 * i + 2 * n + 1)
    have hidx : 2 * i + 1 + (2 * i + 2 * n + 1) = 4 * i + 2 * n + 2 := by omega
    rwa [hidx] at hstep

/-- **Linearity rigidity for exponential-moment rates**: if $\alpha_0 = 0$,
$n \mapsto e^{-\alpha_n t}$ is a Hamburger moment sequence for every $t > 0$, and
$\alpha_2 = 2\alpha_1$, then $\alpha_n = n \alpha_1$ for every $n \in \mathbb{N}$. -/
theorem IsHamburgerMomentSeq.linear_exp_rate_of_two {α : ℕ → ℝ} (h0 : α 0 = 0)
    (h : ∀ t : ℝ, 0 < t → IsHamburgerMomentSeq (fun n ↦ Real.exp (-α n * t)))
    (h2 : α 2 = 2 * α 1) :
    ∀ n : ℕ, α n = (n : ℝ) * α 1 := by
  let s : ℕ → ℝ := fun n ↦ Real.exp (-α n)
  have hs : IsHamburgerMomentSeq s := by
    simpa [s] using h 1 zero_lt_one
  have hs0 : s 0 = 1 := by simp [s, h0]
  have hsq : s 2 = s 1 ^ 2 := by
    dsimp only [s]
    rw [h2, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hpow :=
    IsHamburgerMomentSeq.eq_rpow_of_sq_middle_odd hs hs0 0 (Real.exp_pos (-α 1)).le hsq
  intro n
  have hn := hpow n
  dsimp only [s] at hn
  rw [← Real.exp_mul] at hn
  have hneg := Real.exp_injective hn
  push_cast at hneg
  linarith

end PaperLib.MeasureTheory
