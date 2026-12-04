module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import PaperLib.NumberTheory.Analytic.HilbertInequality
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Divisor-Power Moments, Mean-Value Inequalities, and Dyadic Interval Decompositions

Establishes foundational analytic and combinatorial bounds for Type I short-interval dispersion:

- Submultiplicativity $d_k(a b) \le d_k(a)\,d_k(b)$ (`CircleMethod.zeta_pow_mul_le`), harmonic
  first and second moments (`CircleMethod.sum_Icc_zeta_pow_div_le`,
  `CircleMethod.sum_Icc_zeta_pow_sq_div_le`), the Mardzhanishvili-type unweighted second moment
  (`CircleMethod.sum_Icc_zeta_pow_sq_le`), and the individual power majorant
  $d_5(n) \le C\,n^{1/4}$ (`CircleMethod.exists_zeta_pow_five_le_mul_rpow_quarter`).
- The continuous Montgomery–Vaughan exponential-polynomial mean-value inequality
  `CircleMethod.integral_norm_sum_stdExp_sq_le` deduced from the generalized Hilbert inequality.
- Binary-tree decomposition of integer intervals `Finset.Ico a b` into pairwise disjoint dyadic
  blocks with at most two blocks per scale (`CircleMethod.exists_dyadic_Ico_decomp`).

## Main declarations

- `CircleMethod.zeta_pow_mul_le`, `CircleMethod.sum_Icc_zeta_pow_div_le`,
  `CircleMethod.sum_Icc_zeta_pow_sq_div_le`, `CircleMethod.sum_Icc_zeta_pow_sq_le`,
  `CircleMethod.exists_zeta_pow_five_le_mul_rpow_quarter`
- `CircleMethod.integral_norm_sum_stdExp_sq_le`
- `CircleMethod.exists_dyadic_Ico_decomp`
-/

public section

namespace CircleMethod

open Complex Finset MeasureTheory Real
open scoped ArithmeticFunction.zeta

/-! ### 1. Divisor-power submultiplicativity, harmonic moments, and individual majorant -/

/-- Submultiplicativity $d_k(a b) \le d_k(a)\,d_k(b)$ of $d_k = \zeta^k$ for all
$k, a, b \in \mathbb{N}$. -/
theorem zeta_pow_mul_le (k a b : ℕ) :
    ((ζ : ArithmeticFunction ℕ) ^ k) (a * b) ≤
      ((ζ : ArithmeticFunction ℕ) ^ k) a * ((ζ : ArithmeticFunction ℕ) ^ k) b := by
  induction k generalizing a b with
  | zero =>
    rw [pow_zero, ArithmeticFunction.one_apply, ArithmeticFunction.one_apply,
      ArithmeticFunction.one_apply]
    by_cases hab : a * b = 1
    · rcases mul_eq_one.mp hab with ⟨rfl, rfl⟩; simp
    · simp [hab]
  | succ k ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    rw [pow_succ, ArithmeticFunction.mul_zeta_apply, ArithmeticFunction.mul_zeta_apply,
      ArithmeticFunction.mul_zeta_apply]
    let φ : ℕ → ℕ × ℕ := fun x ↦ (Nat.gcd x a, x / Nat.gcd x a)
    have hmem : ∀ x ∈ (a * b).divisors, φ x ∈ a.divisors ×ˢ b.divisors := by
      intro x hx
      rcases Nat.mem_divisors.mp hx with ⟨hdvd, _⟩
      set g := Nat.gcd x a
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x (Nat.pos_of_ne_zero ha)
      have hgx : g ∣ x := Nat.gcd_dvd_left x a
      have hga : g ∣ a := Nat.gcd_dvd_right x a
      have hcop : Nat.Coprime (x / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hdvd_mul : g * (x / g) ∣ g * ((a / g) * b) := by
        have h1 : g * (x / g) = x := Nat.mul_div_cancel' hgx
        have h2 : g * ((a / g) * b) = a * b := by
          rw [← mul_assoc, Nat.mul_div_cancel' hga]
        rw [h1, h2]
        exact hdvd
      have hdvd_b : x / g ∣ b :=
        hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg_pos hdvd_mul)
      exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hga, ha⟩,
        Nat.mem_divisors.mpr ⟨hdvd_b, hb⟩⟩
    have hinj : Set.InjOn φ (a * b).divisors := by
      intro x₁ _ x₂ _ heq
      have h₁ : (φ x₁).1 * (φ x₁).2 = x₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left x₁ a)
      have h₂ : (φ x₂).1 * (φ x₂).2 = x₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left x₂ a)
      rw [← h₁, ← h₂, heq]
    calc ∑ x ∈ (a * b).divisors, ((ζ : ArithmeticFunction ℕ) ^ k) x
        ≤ ∑ x ∈ (a * b).divisors,
            ((ζ : ArithmeticFunction ℕ) ^ k) (φ x).1 *
              ((ζ : ArithmeticFunction ℕ) ^ k) (φ x).2 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have hx_eq : x = (φ x).1 * (φ x).2 :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_left x a)).symm
          conv_lhs => rw [hx_eq]
          exact ih (φ x).1 (φ x).2
      _ = ∑ p ∈ ((a * b).divisors).image φ,
            ((ζ : ArithmeticFunction ℕ) ^ k) p.1 * ((ζ : ArithmeticFunction ℕ) ^ k) p.2 :=
          (Finset.sum_image (f := fun p : ℕ × ℕ ↦
            ((ζ : ArithmeticFunction ℕ) ^ k) p.1 *
              ((ζ : ArithmeticFunction ℕ) ^ k) p.2) hinj).symm
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors,
            ((ζ : ArithmeticFunction ℕ) ^ k) p.1 * ((ζ : ArithmeticFunction ℕ) ^ k) p.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ Nat.zero_le _
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
          exact hmem x hx
      _ = (∑ d₁ ∈ a.divisors, ((ζ : ArithmeticFunction ℕ) ^ k) d₁) *
            (∑ d₂ ∈ b.divisors, ((ζ : ArithmeticFunction ℕ) ^ k) d₂) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]

private lemma sum_Icc_inv_le_one_add_log {M : ℕ} :
    ∑ q ∈ Finset.Icc 1 M, (q : ℝ)⁻¹ ≤ 1 + Real.log M := by
  calc ∑ q ∈ Finset.Icc 1 M, (q : ℝ)⁻¹
      = (harmonic M : ℝ) := by simp [harmonic_eq_sum_Icc]
    _ ≤ 1 + Real.log M := harmonic_le_one_add_log M

/-- Harmonic first moment bound $\sum_{n=1}^{M} d_k(n) / n \le (1 + \log M)^k$ for $M \ge 1$. -/
theorem sum_Icc_zeta_pow_div_le (k : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, (((ζ : ArithmeticFunction ℕ) ^ k) n : ℝ) / n ≤
      (1 + Real.log M) ^ k := by
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (Nat.one_le_cast.mpr hM)
  induction k with
  | zero =>
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
    rw [pow_zero, pow_zero, Finset.sum_eq_single 1]
    · simp
    · intro n _ hn1; simp [hn1]
    · intro habs; exact False.elim (habs h1)
  | succ k ih =>
    let S := (Finset.Icc 1 M).sigma fun n ↦ n.divisors
    let ψ : (_ : ℕ) × ℕ → ℕ × ℕ := fun p ↦ (p.2, p.1 / p.2)
    have hmem : ∀ p ∈ S, ψ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M := by
      intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hn, hd⟩
      rw [Finset.mem_Icc] at hn
      rcases Nat.mem_divisors.mp hd with ⟨hdvd, hn0⟩
      have hd_pos : 1 ≤ p.2 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn0 hdvd)
      have hd_le : p.2 ≤ M := (Nat.le_of_dvd hn.1 hdvd).trans hn.2
      have hq_pos : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd hn.1 hdvd) hd_pos
      have hq_le : p.1 / p.2 ≤ M := (Nat.div_le_self p.1 p.2).trans hn.2
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩,
        Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩⟩
    have hinj : Set.InjOn ψ S := by
      rintro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
      rcases Finset.mem_sigma.mp hp₁ with ⟨_, hd₁⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨_, hd₂⟩
      have heq1 : d₁ = d₂ := congr_arg Prod.fst heq
      have heq2 : n₁ / d₁ = n₂ / d₂ := congr_arg Prod.snd heq
      have hn1 : n₁ = d₁ * (n₁ / d₁) :=
        (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)).symm
      have hn2 : n₂ = d₂ * (n₂ / d₂) :=
        (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)).symm
      have hn_eq : n₁ = n₂ := by
        calc n₁ = d₁ * (n₁ / d₁) := hn1
          _ = d₂ * (n₂ / d₂) := congr_arg₂ (· * ·) heq1 heq2
          _ = n₂ := hn2.symm
      subst hn_eq heq1; rfl
    have hexpand : ∑ n ∈ Finset.Icc 1 M, (((ζ : ArithmeticFunction ℕ) ^ (k + 1)) n : ℝ) / n =
        ∑ p ∈ S, ((((ζ : ArithmeticFunction ℕ) ^ k) (ψ p).1 : ℝ) / (ψ p).1) *
          ((ψ p).2 : ℝ)⁻¹ := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [pow_succ, ArithmeticFunction.mul_zeta_apply, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdvd := Nat.dvd_of_mem_divisors hd
      have hn_eq : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      rw [hn_eq]
      dsimp [ψ]
      ring
    calc ∑ n ∈ Finset.Icc 1 M, (((ζ : ArithmeticFunction ℕ) ^ (k + 1)) n : ℝ) / n
        = ∑ q ∈ S.image ψ, ((((ζ : ArithmeticFunction ℕ) ^ k) q.1 : ℝ) / q.1) * (q.2 : ℝ)⁻¹ := by
          rw [hexpand, Finset.sum_image hinj]
      _ ≤ ∑ q ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
            ((((ζ : ArithmeticFunction ℕ) ^ k) q.1 : ℝ) / q.1) * (q.2 : ℝ)⁻¹ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          exact hmem p hp
      _ = (∑ d ∈ Finset.Icc 1 M, (((ζ : ArithmeticFunction ℕ) ^ k) d : ℝ) / d) *
            (∑ q ∈ Finset.Icc 1 M, (q : ℝ)⁻¹) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ (1 + Real.log M) ^ k * (1 + Real.log M) :=
          mul_le_mul ih sum_Icc_inv_le_one_add_log
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (1 + Real.log M) ^ (k + 1) := (pow_succ _ _).symm

/-- Harmonic second moment bound $\sum_{n=1}^{M} d_k(n)^2 / n \le (1 + \log M)^{k^2}$ for
$M \ge 1$. -/
theorem sum_Icc_zeta_pow_sq_div_le (k : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, (((ζ : ArithmeticFunction ℕ) ^ k) n : ℝ) ^ 2 / n ≤
      (1 + Real.log M) ^ (k ^ 2) := by
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (Nat.one_le_cast.mpr hM)
  induction k with
  | zero =>
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, hM⟩
    rw [pow_zero, Nat.zero_pow two_pos, pow_zero, Finset.sum_eq_single 1]
    · simp
    · intro n _ hn1; simp [hn1]
    · intro habs; exact False.elim (habs h1)
  | succ k ih =>
    let I := Finset.Icc 1 M
    let T := I.sigma fun n ↦ n.divisors ×ˢ n.divisors
    let Φ : (_ : ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
      fun t ↦ ((Nat.gcd t.2.1 t.2.2, t.2.1 / Nat.gcd t.2.1 t.2.2),
        (t.2.2 / Nat.gcd t.2.1 t.2.2, t.1 / Nat.lcm t.2.1 t.2.2))
    have hprops : ∀ t ∈ T,
        1 ≤ t.2.1 ∧ t.2.1 ≤ M ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ M ∧
        t.2.1 ∣ t.1 ∧ t.2.2 ∣ t.1 ∧
        t.1 = Nat.gcd t.2.1 t.2.2 * (t.2.1 / Nat.gcd t.2.1 t.2.2) *
          (t.2.2 / Nat.gcd t.2.1 t.2.2) * (t.1 / Nat.lcm t.2.1 t.2.2) := by
      intro t ht
      rcases Finset.mem_sigma.mp ht with ⟨hn, hab⟩
      rw [Finset.mem_Icc] at hn
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      rcases Nat.mem_divisors.mp ha with ⟨had, hn0⟩
      rcases Nat.mem_divisors.mp hb with ⟨hbd, _⟩
      have ha1 : 1 ≤ t.2.1 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn0 had)
      have hb1 : 1 ≤ t.2.2 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn0 hbd)
      set g := Nat.gcd t.2.1 t.2.2
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left t.2.2 ha1
      have hga : g * (t.2.1 / g) = t.2.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hgb : g * (t.2.2 / g) = t.2.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hlcm_eq : Nat.lcm t.2.1 t.2.2 = g * (t.2.1 / g) * (t.2.2 / g) := by
        apply Nat.eq_of_mul_eq_mul_left hg_pos
        calc g * Nat.lcm t.2.1 t.2.2
            = t.2.1 * t.2.2 := Nat.gcd_mul_lcm t.2.1 t.2.2
          _ = (g * (t.2.1 / g)) * (g * (t.2.2 / g)) := by rw [hga, hgb]
          _ = g * (g * (t.2.1 / g) * (t.2.2 / g)) := by ring
      have hlcm_dvd : Nat.lcm t.2.1 t.2.2 ∣ t.1 := Nat.lcm_dvd had hbd
      refine ⟨ha1, (Nat.le_of_dvd hn.1 had).trans hn.2,
        hb1, (Nat.le_of_dvd hn.1 hbd).trans hn.2, had, hbd, ?_⟩
      rw [← hlcm_eq]
      exact (Nat.mul_div_cancel' hlcm_dvd).symm
    have hmem : ∀ t ∈ T, Φ t ∈ (I ×ˢ I) ×ˢ (I ×ˢ I) := by
      intro t ht
      obtain ⟨ha1, haM, hb1, hbM, had, hbd, _⟩ := hprops t ht
      rcases Finset.mem_sigma.mp ht with ⟨hn, _⟩
      rw [Finset.mem_Icc] at hn
      set g := Nat.gcd t.2.1 t.2.2
      have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left t.2.2 ha1
      have hg_le_a : g ≤ t.2.1 := Nat.le_of_dvd ha1 (Nat.gcd_dvd_left _ _)
      have hg_le_b : g ≤ t.2.2 := Nat.le_of_dvd hb1 (Nat.gcd_dvd_right _ _)
      have hlcm_dvd : Nat.lcm t.2.1 t.2.2 ∣ t.1 := Nat.lcm_dvd had hbd
      have hlcm1 : 1 ≤ Nat.lcm t.2.1 t.2.2 :=
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt ha1) (Nat.ne_of_gt hb1))
      exact Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hg1, hg_le_a.trans haM⟩,
           Finset.mem_Icc.mpr ⟨Nat.div_pos hg_le_a hg1, (Nat.div_le_self _ _).trans haM⟩⟩,
         Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos hg_le_b hg1, (Nat.div_le_self _ _).trans hbM⟩,
           Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn.1 hlcm_dvd) hlcm1,
             (Nat.div_le_self _ _).trans hn.2⟩⟩⟩
    have hinj : Set.InjOn Φ T := by
      rintro ⟨n₁, a₁, b₁⟩ ht₁ ⟨n₂, a₂, b₂⟩ ht₂ heq
      obtain ⟨_, _, _, _, _, _, hn1⟩ := hprops ⟨n₁, a₁, b₁⟩ ht₁
      obtain ⟨_, _, _, _, _, _, hn2⟩ := hprops ⟨n₂, a₂, b₂⟩ ht₂
      have hg : (Φ ⟨n₁, a₁, b₁⟩).1.1 = (Φ ⟨n₂, a₂, b₂⟩).1.1 := congr_arg (fun x ↦ x.1.1) heq
      have ha' : (Φ ⟨n₁, a₁, b₁⟩).1.2 = (Φ ⟨n₂, a₂, b₂⟩).1.2 := congr_arg (fun x ↦ x.1.2) heq
      have hb' : (Φ ⟨n₁, a₁, b₁⟩).2.1 = (Φ ⟨n₂, a₂, b₂⟩).2.1 := congr_arg (fun x ↦ x.2.1) heq
      have hq : (Φ ⟨n₁, a₁, b₁⟩).2.2 = (Φ ⟨n₂, a₂, b₂⟩).2.2 := congr_arg (fun x ↦ x.2.2) heq
      have ha_eq : a₁ = a₂ := by
        calc a₁ = (Φ ⟨n₁, a₁, b₁⟩).1.1 * (Φ ⟨n₁, a₁, b₁⟩).1.2 :=
              (Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ b₁)).symm
          _ = (Φ ⟨n₂, a₂, b₂⟩).1.1 * (Φ ⟨n₂, a₂, b₂⟩).1.2 := congr_arg₂ (· * ·) hg ha'
          _ = a₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left a₂ b₂)
      have hb_eq : b₁ = b₂ := by
        calc b₁ = (Φ ⟨n₁, a₁, b₁⟩).1.1 * (Φ ⟨n₁, a₁, b₁⟩).2.1 :=
              (Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ b₁)).symm
          _ = (Φ ⟨n₂, a₂, b₂⟩).1.1 * (Φ ⟨n₂, a₂, b₂⟩).2.1 := congr_arg₂ (· * ·) hg hb'
          _ = b₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a₂ b₂)
      have hn_eq : n₁ = n₂ := by
        dsimp at hn1 hn2 hg ha' hb' hq
        rw [hn1, hn2]
        exact congr_arg₂ (· * ·) (congr_arg₂ (· * ·) (congr_arg₂ (· * ·) hg ha') hb') hq
      subst hn_eq ha_eq hb_eq; rfl
    have hexpand : ∑ n ∈ I, (((ζ : ArithmeticFunction ℕ) ^ (k + 1)) n : ℝ) ^ 2 / n =
        ∑ t ∈ T, ((((ζ : ArithmeticFunction ℕ) ^ k) t.2.1 : ℝ) *
          (((ζ : ArithmeticFunction ℕ) ^ k) t.2.2 : ℝ)) / t.1 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hval : ((ζ : ArithmeticFunction ℕ) ^ (k + 1)) n =
          ∑ a ∈ n.divisors, ((ζ : ArithmeticFunction ℕ) ^ k) a := by
        rw [pow_succ, ArithmeticFunction.mul_zeta_apply]
      rw [hval, Nat.cast_sum, sq, Finset.sum_mul_sum, Finset.sum_product, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_div _ _ _
    let w : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun u ↦
      ((((ζ : ArithmeticFunction ℕ) ^ k) u.1.1 : ℝ) ^ 2 / u.1.1) *
        ((((ζ : ArithmeticFunction ℕ) ^ k) u.1.2 : ℝ) / u.1.2) *
        ((((ζ : ArithmeticFunction ℕ) ^ k) u.2.1 : ℝ) / u.2.1) * (u.2.2 : ℝ)⁻¹
    have hterm : ∀ t ∈ T,
        ((((ζ : ArithmeticFunction ℕ) ^ k) t.2.1 : ℝ) *
          (((ζ : ArithmeticFunction ℕ) ^ k) t.2.2 : ℝ)) / t.1 ≤ w (Φ t) := by
      intro t ht
      obtain ⟨_, _, _, _, _, _, hn_eq⟩ := hprops t ht
      have hmul_a : ((ζ : ArithmeticFunction ℕ) ^ k) t.2.1 ≤
          ((ζ : ArithmeticFunction ℕ) ^ k) (Φ t).1.1 *
            ((ζ : ArithmeticFunction ℕ) ^ k) (Φ t).1.2 := by
        have heq := (Nat.mul_div_cancel' (Nat.gcd_dvd_left t.2.1 t.2.2)).symm
        conv_lhs => rw [heq]
        exact zeta_pow_mul_le k _ _
      have hmul_b : ((ζ : ArithmeticFunction ℕ) ^ k) t.2.2 ≤
          ((ζ : ArithmeticFunction ℕ) ^ k) (Φ t).1.1 *
            ((ζ : ArithmeticFunction ℕ) ^ k) (Φ t).2.1 := by
        have heq := (Nat.mul_div_cancel' (Nat.gcd_dvd_right t.2.1 t.2.2)).symm
        conv_lhs => rw [heq]
        exact zeta_pow_mul_le k _ _
      have hnum : ((((ζ : ArithmeticFunction ℕ) ^ k) t.2.1 : ℝ) *
          (((ζ : ArithmeticFunction ℕ) ^ k) t.2.2 : ℝ)) ≤
            (((ζ : ArithmeticFunction ℕ) ^ k) (Φ t).1.1 : ℝ) ^ 2 *
              (((ζ : ArithmeticFunction ℕ) ^ k) (Φ t).1.2 : ℝ) *
              (((ζ : ArithmeticFunction ℕ) ^ k) (Φ t).2.1 : ℝ) := by
        have h := Nat.mul_le_mul hmul_a hmul_b
        have hR : (((((ζ : ArithmeticFunction ℕ) ^ k) t.2.1 *
            ((ζ : ArithmeticFunction ℕ) ^ k) t.2.2 : ℕ) : ℝ)) ≤
            ((((((ζ : ArithmeticFunction ℕ) ^ k) (Φ t).1.1 *
              ((ζ : ArithmeticFunction ℕ) ^ k) (Φ t).1.2) *
              (((ζ : ArithmeticFunction ℕ) ^ k) (Φ t).1.1 *
              ((ζ : ArithmeticFunction ℕ) ^ k) (Φ t).2.1) : ℕ) : ℝ)) := by
          exact_mod_cast h
        push_cast at hR
        linarith
      have hden : (t.1 : ℝ) = ((Φ t).1.1 : ℝ) * ((Φ t).1.2 : ℝ) *
          ((Φ t).2.1 : ℝ) * ((Φ t).2.2 : ℝ) := by exact_mod_cast hn_eq
      calc ((((ζ : ArithmeticFunction ℕ) ^ k) t.2.1 : ℝ) *
              (((ζ : ArithmeticFunction ℕ) ^ k) t.2.2 : ℝ)) / t.1
          ≤ ((((ζ : ArithmeticFunction ℕ) ^ k) (Φ t).1.1 : ℝ) ^ 2 *
              (((ζ : ArithmeticFunction ℕ) ^ k) (Φ t).1.2 : ℝ) *
              (((ζ : ArithmeticFunction ℕ) ^ k) (Φ t).2.1 : ℝ)) / t.1 :=
            div_le_div_of_nonneg_right hnum (Nat.cast_nonneg t.1)
        _ = w (Φ t) := by rw [hden]; dsimp [w]; ring
    have hHK := sum_Icc_zeta_pow_div_le k hM
    have hprod4 : ∑ u ∈ (I ×ˢ I) ×ˢ (I ×ˢ I), w u =
        ((∑ g ∈ I, (((ζ : ArithmeticFunction ℕ) ^ k) g : ℝ) ^ 2 / g) *
          (∑ a' ∈ I, (((ζ : ArithmeticFunction ℕ) ^ k) a' : ℝ) / a')) *
        ((∑ b' ∈ I, (((ζ : ArithmeticFunction ℕ) ^ k) b' : ℝ) / b') *
          (∑ q ∈ I, (q : ℝ)⁻¹)) := by
      let f₁ : ℕ × ℕ → ℝ := fun p ↦
        ((((ζ : ArithmeticFunction ℕ) ^ k) p.1 : ℝ) ^ 2 / p.1) *
          ((((ζ : ArithmeticFunction ℕ) ^ k) p.2 : ℝ) / p.2)
      let f₂ : ℕ × ℕ → ℝ := fun p ↦
        ((((ζ : ArithmeticFunction ℕ) ^ k) p.1 : ℝ) / p.1) * (p.2 : ℝ)⁻¹
      have hw_eq : ∀ u : (ℕ × ℕ) × (ℕ × ℕ), w u = f₁ u.1 * f₂ u.2 := fun _ ↦ by
        dsimp [w, f₁, f₂]; ring
      simp_rw [hw_eq]
      rw [Finset.sum_product, ← Finset.sum_mul_sum]
      congr 1
      · rw [Finset.sum_product]; dsimp [f₁]; rw [← Finset.sum_mul_sum]
      · rw [Finset.sum_product]; dsimp [f₂]; rw [← Finset.sum_mul_sum]
    calc ∑ n ∈ I, (((ζ : ArithmeticFunction ℕ) ^ (k + 1)) n : ℝ) ^ 2 / n
        ≤ ∑ t ∈ T, w (Φ t) := by rw [hexpand]; exact Finset.sum_le_sum hterm
      _ = ∑ u ∈ T.image Φ, w u := (Finset.sum_image hinj).symm
      _ ≤ ∑ u ∈ (I ×ˢ I) ×ˢ (I ×ˢ I), w u := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by dsimp [w]; positivity
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
          exact hmem t ht
      _ = ((∑ g ∈ I, (((ζ : ArithmeticFunction ℕ) ^ k) g : ℝ) ^ 2 / g) *
            (∑ a' ∈ I, (((ζ : ArithmeticFunction ℕ) ^ k) a' : ℝ) / a')) *
          ((∑ b' ∈ I, (((ζ : ArithmeticFunction ℕ) ^ k) b' : ℝ) / b') *
            (∑ q ∈ I, (q : ℝ)⁻¹)) := hprod4
      _ ≤ ((1 + Real.log M) ^ (k ^ 2) * (1 + Real.log M) ^ k) *
            ((1 + Real.log M) ^ k * (1 + Real.log M)) := by
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · exact mul_le_mul ih hHK (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          · exact mul_le_mul hHK sum_Icc_inv_le_one_add_log
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (1 + Real.log M) ^ ((k + 1) ^ 2) := by
          have hexp : k ^ 2 + k + (k + 1) = (k + 1) ^ 2 := by ring
          rw [← pow_add, ← pow_succ, ← pow_add, hexp]

/-- Unweighted second moment bound $\sum_{n=1}^{M} d_k(n)^2 \le M (1 + \log M)^{k^2}$ for
$M \ge 1$. -/
theorem sum_Icc_zeta_pow_sq_le (k : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M, (((ζ : ArithmeticFunction ℕ) ^ k) n : ℝ) ^ 2 ≤
      (M : ℝ) * (1 + Real.log M) ^ (k ^ 2) := by
  calc ∑ n ∈ Finset.Icc 1 M, (((ζ : ArithmeticFunction ℕ) ^ k) n : ℝ) ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 M, (M : ℝ) * ((((ζ : ArithmeticFunction ℕ) ^ k) n : ℝ) ^ 2 / n) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn.1
        have hn_le : (n : ℝ) ≤ M := Nat.cast_le.mpr hn.2
        calc (((ζ : ArithmeticFunction ℕ) ^ k) n : ℝ) ^ 2
            = (n : ℝ) * ((((ζ : ArithmeticFunction ℕ) ^ k) n : ℝ) ^ 2 / n) := by
              field_simp
          _ ≤ (M : ℝ) * ((((ζ : ArithmeticFunction ℕ) ^ k) n : ℝ) ^ 2 / n) :=
              mul_le_mul_of_nonneg_right hn_le (by positivity)
    _ = (M : ℝ) * ∑ n ∈ Finset.Icc 1 M, (((ζ : ArithmeticFunction ℕ) ^ k) n : ℝ) ^ 2 / n :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (M : ℝ) * (1 + Real.log M) ^ (k ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_Icc_zeta_pow_sq_div_le k hM) (Nat.cast_nonneg M)

private lemma zeta_pow_prime_pow_le (k : ℕ) {p e : ℕ} (hp : p.Prime) :
    ((ζ : ArithmeticFunction ℕ) ^ k) (p ^ e) ≤ (e + 1) ^ k := by
  induction k generalizing e with
  | zero =>
    rw [pow_zero, pow_zero, ArithmeticFunction.one_apply]
    split_ifs <;> omega
  | succ k ih =>
    rw [pow_succ, ArithmeticFunction.mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    calc ∑ i ∈ Finset.range (e + 1), ((ζ : ArithmeticFunction ℕ) ^ k) (p ^ i)
        ≤ ∑ i ∈ Finset.range (e + 1), (e + 1) ^ k := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          exact (ih (e := i)).trans (Nat.pow_le_pow_left (by omega) k)
      _ = (e + 1) * (e + 1) ^ k := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = (e + 1) ^ (k + 1) := by ring

private lemma prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Uniform sub-polynomial individual majorant $d_5(n) \le C\,n^{1/4}$ for all $n \ge 1$. -/
theorem exists_zeta_pow_five_le_mul_rpow_quarter :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) := by
  set C : ℝ := ((40 : ℝ) ^ 5) ^ (2 ^ 20 : ℕ)
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hmult : ArithmeticFunction.IsMultiplicative ((ζ : ArithmeticFunction ℕ) ^ 5) :=
    ArithmeticFunction.isMultiplicative_zeta.pow
  have hfac_zeta : (((ζ : ArithmeticFunction ℕ) ^ 5) n : ℝ) =
      ∏ p ∈ n.primeFactors,
        (((ζ : ArithmeticFunction ℕ) ^ 5) (p ^ (n.factorization p)) : ℝ) := by
    have h := hmult.multiplicative_factorization ((ζ : ArithmeticFunction ℕ) ^ 5) hn0
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact_mod_cast h
  have hfac_n : (n : ℝ) ^ (1 / 4 : ℝ) =
      ∏ p ∈ n.primeFactors, ((p ^ (n.factorization p) : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    have hn_prod : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p ^ (n.factorization p) : ℕ) : ℝ) := by
      have h := ArithmeticFunction.isMultiplicative_id.multiplicative_factorization
        ArithmeticFunction.id hn0
      rw [Finsupp.prod, Nat.support_factorization] at h
      simp only [ArithmeticFunction.id_apply] at h
      exact_mod_cast h
    conv_lhs => rw [hn_prod]
    exact prod_rpow_nonneg n.primeFactors _ (fun _ _ ↦ Nat.cast_nonneg _) (1 / 4 : ℝ)
  let w : ℕ → ℝ := fun p ↦ if p < 2 ^ 20 then (40 : ℝ) ^ 5 else 1
  have hprime_bd : ∀ p ∈ n.primeFactors,
      (((ζ : ArithmeticFunction ℕ) ^ 5) (p ^ (n.factorization p)) : ℝ) ≤
        w p * ((p ^ (n.factorization p) : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    set e := n.factorization p
    have hpe : (((ζ : ArithmeticFunction ℕ) ^ 5) (p ^ e) : ℝ) ≤ ((e + 1 : ℕ) : ℝ) ^ 5 := by
      exact_mod_cast zeta_pow_prime_pow_le 5 hp_prime
    dsimp [w]
    split_ifs with hlt
    · set t : ℝ := (e : ℝ) * (Real.log 2 / 20)
      have he_le : ((e + 1 : ℕ) : ℝ) ≤ 40 * Real.exp t := by
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have he_t : (e : ℝ) ≤ 40 * t := by dsimp [t]; nlinarith [show (0 : ℝ) ≤ e by positivity]
        have hexp : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
        push_cast; linarith
      have hpow5 : ((e + 1 : ℕ) : ℝ) ^ 5 ≤ (40 : ℝ) ^ 5 * Real.exp (5 * t) := by
        calc ((e + 1 : ℕ) : ℝ) ^ 5
            ≤ (40 * Real.exp t) ^ 5 := pow_le_pow_left₀ (by positivity) he_le 5
          _ = (40 : ℝ) ^ 5 * (Real.exp t) ^ 5 := by ring
          _ = (40 : ℝ) ^ 5 * Real.exp (5 * t) := by rw [← Real.exp_nat_mul]; push_cast; ring
      have hexp2 : Real.exp (5 * t) ≤ ((p ^ e : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        have h5t : 5 * t = (e : ℝ) / 4 * Real.log 2 := by dsimp [t]; ring
        have h2pow : Real.exp (5 * t) = ((2 ^ e : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
          rw [h5t, Nat.cast_pow, Nat.cast_ofNat,
            ← Real.rpow_natCast 2 e, ← Real.rpow_mul zero_le_two,
            Real.rpow_def_of_pos zero_lt_two]
          ring_nf
        rw [h2pow]
        exact Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast Nat.pow_le_pow_left hp_prime.two_le e) (by positivity)
      exact hpe.trans (hpow5.trans (mul_le_mul_of_nonneg_left hexp2 (by positivity)))
    · rw [one_mul]
      have hp_ge : ((2 ^ 20 : ℕ) : ℝ) ≤ p := Nat.cast_le.mpr (not_lt.mp hlt)
      have he2 : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
      have h32 : ((e + 1 : ℕ) : ℝ) ^ 5 ≤ (((2 ^ 20 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ e := by
        have h32_base : (32 : ℝ) = ((2 ^ 20 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
          have h20 : ((2 ^ 20 : ℕ) : ℝ) = (32 : ℝ) ^ (4 : ℕ) := by norm_num
          rw [h20, ← Real.rpow_natCast (32 : ℝ) 4, ← Real.rpow_mul (by positivity)]
          norm_num
        calc ((e + 1 : ℕ) : ℝ) ^ 5
            ≤ (((2 ^ e : ℕ) : ℝ)) ^ 5 :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast he2) 5
          _ = (32 : ℝ) ^ e := by
              rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm, pow_mul]
              norm_num
          _ = (((2 ^ 20 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ e := by rw [h32_base]
      have hrpow_p : (((2 ^ 20 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ e ≤
          ((p ^ e : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        calc (((2 ^ 20 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ e
            ≤ ((p : ℝ) ^ (1 / 4 : ℝ)) ^ e :=
              pow_le_pow_left₀ (by positivity)
                (Real.rpow_le_rpow (by positivity) hp_ge (by positivity)) e
          _ = ((p ^ e : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
              rw [Nat.cast_pow, ← Real.rpow_natCast ((p : ℝ) ^ (1 / 4 : ℝ)) e,
                ← Real.rpow_mul (Nat.cast_nonneg p), ← Real.rpow_natCast (p : ℝ) e,
                ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
      exact hpe.trans (h32.trans hrpow_p)
  have hprod_w : ∏ p ∈ n.primeFactors, w p ≤ C := by
    rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (· < 2 ^ 20)]
    have hnot : ∏ p ∈ n.primeFactors.filter (fun p ↦ ¬ p < 2 ^ 20), w p = 1 :=
      Finset.prod_eq_one fun p hp ↦ by
        have h : ¬ p < 2 ^ 20 := (Finset.mem_filter.mp hp).2
        simp [w]; omega
    rw [hnot, mul_one]
    have hcard : #(n.primeFactors.filter (· < 2 ^ 20)) ≤ 2 ^ 20 := by
      calc #(n.primeFactors.filter (· < 2 ^ 20))
          ≤ #(Finset.range (2 ^ 20)) := Finset.card_le_card fun p hp ↦
            Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
        _ = 2 ^ 20 := Finset.card_range _
    calc ∏ p ∈ n.primeFactors.filter (· < 2 ^ 20), w p
        = ∏ _p ∈ n.primeFactors.filter (· < 2 ^ 20), (40 : ℝ) ^ 5 :=
          Finset.prod_congr rfl fun p hp ↦ by
            have h : p < 2 ^ 20 := (Finset.mem_filter.mp hp).2
            simp [w]; omega
      _ = ((40 : ℝ) ^ 5) ^ #(n.primeFactors.filter (· < 2 ^ 20)) := Finset.prod_const _
      _ ≤ C := pow_le_pow_right₀ (by norm_num) hcard
  rw [hfac_zeta, hfac_n]
  calc ∏ p ∈ n.primeFactors, (((ζ : ArithmeticFunction ℕ) ^ 5) (p ^ (n.factorization p)) : ℝ)
      ≤ ∏ p ∈ n.primeFactors, (w p * ((p ^ (n.factorization p) : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
        gcongr with p hp
        exact hprime_bd p hp
    _ = (∏ p ∈ n.primeFactors, w p) *
          ∏ p ∈ n.primeFactors, ((p ^ (n.factorization p) : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
        Finset.prod_mul_distrib
    _ ≤ C * ∏ p ∈ n.primeFactors, ((p ^ (n.factorization p) : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hprod_w (Finset.prod_nonneg fun _ _ ↦ by positivity)

/-! ### 2. Continuous Montgomery–Vaughan exponential-polynomial mean-value inequality -/

/-- **Montgomery–Vaughan continuous mean-value inequality**: for any finite index set $s$,
$\delta$-well-spaced real frequencies $f : \iota \to \mathbb{R}$ ($\delta > 0$,
$|f(i) - f(j)| \ge \delta$ for distinct $i, j \in s$), complex coefficients $c : \iota \to
\mathbb{C}$, and $A \le B$,
$$\int_A^B \left\|\sum_{i \in s} c_i\,e(f(i)\,t)\right\|^2 dt
  \le \left(B - A + \delta^{-1}\right) \sum_{i \in s} \|c_i\|^2.$$ -/
theorem integral_norm_sum_stdExp_sq_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hsp : (s : Set ι).Pairwise fun i j ↦ δ ≤ |f i - f j|) (c : ι → ℂ)
    {A B : ℝ} (hAB : A ≤ B) :
    (∫ t in A..B, ‖∑ i ∈ s, c i * stdExp (f i * t)‖ ^ 2) ≤
      (B - A + δ⁻¹) * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  classical
  set P : ℝ → ℂ := fun t ↦ ∑ i ∈ s, c i * stdExp (f i * t)
  have hI_nn : 0 ≤ ∫ t in A..B, ‖P t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hAB fun _ _ ↦ sq_nonneg _
  have hcast : ((∫ t in A..B, ‖P t‖ ^ 2 : ℝ) : ℂ) =
      ∫ t in A..B, ∑ i ∈ s, ∑ j ∈ s, c i * star (c j) * stdExp ((f i - f j) * t) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hnorm : ((‖P t‖ ^ 2 : ℝ) : ℂ) = P t * star (P t) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
    rw [hnorm]
    simp only [P, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul, star_stdExp,
      show c i * stdExp (f i * t) * (stdExp (-(f j * t)) * star (c j)) =
        c i * star (c j) * (stdExp (f i * t) * stdExp (-(f j * t))) by ring,
      ← stdExp_add, show f i * t + -(f j * t) = (f i - f j) * t by ring]
  have hpair_int : ∀ i ∈ s, ∀ j ∈ s,
      (∫ t in A..B, c i * star (c j) * stdExp ((f i - f j) * t)) =
        if i = j then c i * star (c j) * ((B - A : ℝ) : ℂ)
        else (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((c i * stdExp (f i * B)) * star (c j * stdExp (f j * B)) *
              ((f i - f j : ℝ)⁻¹ : ℂ) -
            (c i * stdExp (f i * A)) * star (c j * stdExp (f j * A)) *
              ((f i - f j : ℝ)⁻¹ : ℂ)) := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, sub_self, zero_mul, stdExp_zero, mul_one,
        intervalIntegral.integral_const, Complex.real_smul]
      ring
    · simp only [hij, ↓reduceIte]
      set ω : ℝ := f i - f j
      have hω_ne : ω ≠ 0 := by
        intro h0
        have hle : δ ≤ |f i - f j| := hsp hi hj hij
        rw [show f i - f j = ω from rfl, h0, abs_zero] at hle
        linarith
      have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_ne
      have hpiC : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      let F : ℝ → ℂ := fun t ↦ (2 * (Real.pi : ℂ) * Complex.I * ω)⁻¹ * stdExp (ω * t)
      have hderiv : ∀ t ∈ Set.uIcc A B, HasDerivAt F (stdExp (ω * t)) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ ↦ ω * u) ω t := by
          simpa using (hasDerivAt_id t).const_mul ω
        have h2 : HasDerivAt (fun u : ℝ ↦ stdExp (ω * u))
            (ω • (2 * Real.pi * Complex.I * stdExp (ω * t))) t :=
          HasDerivAt.scomp t (hasDerivAt_stdExp (ω * t)) h1
        have h3 := h2.const_mul (2 * (Real.pi : ℂ) * Complex.I * ω)⁻¹
        dsimp [F]
        convert h3 using 1
        rw [Complex.real_smul]
        field_simp [hpiC, hωC]
      have hint_ω : IntervalIntegrable (fun t ↦ stdExp (ω * t)) volume A B :=
        (by fun_prop : Continuous fun t : ℝ ↦ stdExp (ω * t)).intervalIntegrable A B
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ω]
      simp only [F, ω, star_mul, star_stdExp,
        show -(f j * B) = -f j * B by ring, show -(f j * A) = -f j * A by ring]
      have hB_exp : stdExp ((f i - f j) * B) = stdExp (f i * B) * stdExp (-f j * B) := by
        rw [← stdExp_add]; congr 1; ring
      have hA_exp : stdExp ((f i - f j) * A) = stdExp (f i * A) * stdExp (-f j * A) := by
        rw [← stdExp_add]; congr 1; ring
      rw [hB_exp, hA_exp]
      field_simp [hpiC, hωC]
  have hsum_int : (∫ t in A..B, ∑ i ∈ s, ∑ j ∈ s,
      c i * star (c j) * stdExp ((f i - f j) * t)) =
        ∑ i ∈ s, ∑ j ∈ s, ∫ t in A..B, c i * star (c j) * stdExp ((f i - f j) * t) := by
    have hint2 : ∀ i ∈ s, ∀ j ∈ s,
        IntervalIntegrable (fun t ↦ c i * star (c j) * stdExp ((f i - f j) * t)) volume A B :=
      fun i _ j _ ↦ (by fun_prop : Continuous fun t : ℝ ↦
        c i * star (c j) * stdExp ((f i - f j) * t)).intervalIntegrable A B
    have hint1 : ∀ i ∈ s,
        IntervalIntegrable (fun t ↦ ∑ j ∈ s, c i * star (c j) * stdExp ((f i - f j) * t))
          volume A B := fun i hi ↦ by
      have heq : (fun t ↦ ∑ j ∈ s, c i * star (c j) * stdExp ((f i - f j) * t)) =
          ∑ j ∈ s, fun t ↦ c i * star (c j) * stdExp ((f i - f j) * t) := by
        funext t; simp only [Finset.sum_apply]
      exact heq ▸ IntervalIntegrable.sum s (hint2 i hi)
    rw [intervalIntegral.integral_finsetSum hint1]
    exact Finset.sum_congr rfl fun i hi ↦ intervalIntegral.integral_finsetSum (hint2 i hi)
  rw [hsum_int] at hcast
  let fS : ↥s → ℝ := fun x ↦ f x.1
  have hws : AnalyticNumberTheory.IsWellSpaced fS δ := by
    rw [AnalyticNumberTheory.isWellSpaced_iff]
    exact ⟨hδ, fun x y hxy ↦ hsp x.2 y.2 (Subtype.coe_ne_coe.mpr hxy)⟩
  let xB : ↥s → ℂ := fun x ↦ c x.1 * stdExp (f x.1 * B)
  let xA : ↥s → ℂ := fun x ↦ c x.1 * stdExp (f x.1 * A)
  have hsplit : (∑ i ∈ s, ∑ j ∈ s, ∫ t in A..B, c i * star (c j) * stdExp ((f i - f j) * t)) =
      ((B - A : ℝ) : ℂ) * (∑ i ∈ s, ((‖c i‖ ^ 2 : ℝ) : ℂ)) +
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((∑ x : ↥s, ∑ y : ↥s, xB x * star (xB y) *
              (AnalyticNumberTheory.hilbertKernel fS x y : ℂ)) -
           (∑ x : ↥s, ∑ y : ↥s, xA x * star (xA y) *
              (AnalyticNumberTheory.hilbertKernel fS x y : ℂ))) := by
    have hcongr : (∑ i ∈ s, ∑ j ∈ s,
        ∫ t in A..B, c i * star (c j) * stdExp ((f i - f j) * t)) =
          ∑ x : ↥s, ∑ y : ↥s,
            ∫ t in A..B, c x.1 * star (c y.1) * stdExp ((f x.1 - f y.1) * t) := by
      rw [← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_coe_sort s]
    rw [hcongr]
    have hcongr2 : ∀ x y : ↥s,
        (∫ t in A..B, c x.1 * star (c y.1) * stdExp ((f x.1 - f y.1) * t)) =
          (if x = y then ((‖c x.1‖ ^ 2 : ℝ) : ℂ) * ((B - A : ℝ) : ℂ) else 0) +
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            (xB x * star (xB y) * (AnalyticNumberTheory.hilbertKernel fS x y : ℂ) -
             xA x * star (xA y) * (AnalyticNumberTheory.hilbertKernel fS x y : ℂ)) := by
      intro x y
      rw [hpair_int x.1 x.2 y.1 y.2, AnalyticNumberTheory.hilbertKernel_def]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, Complex.ofReal_zero, mul_zero, sub_self]
        have hcc : c x.1 * star (c x.1) = ((‖c x.1‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
        rw [hcc, add_zero]
      · have hval_ne : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
        simp only [hval_ne, hxy, ↓reduceIte, zero_add]
        dsimp [xB, xA, fS]
        push_cast; rfl
    simp_rw [hcongr2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_coe_sort s (fun i ↦ ((‖c i‖ ^ 2 : ℝ) : ℂ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Finset.sum_ite_eq, mul_comm]
  rw [hsplit] at hcast
  have hhilb_B := AnalyticNumberTheory.norm_sum_hilbert_complex_conj_le hws xB xB
  have hhilb_A := AnalyticNumberTheory.norm_sum_hilbert_complex_conj_le hws xA xA
  have hnorm_B : (∑ x : ↥s, ‖xB x‖ ^ 2) = ∑ i ∈ s, ‖c i‖ ^ 2 := by
    rw [← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [xB]; rw [norm_mul, norm_stdExp, mul_one]
  have hnorm_A : (∑ x : ↥s, ‖xA x‖ ^ 2) = ∑ i ∈ s, ‖c i‖ ^ 2 := by
    rw [← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [xA]; rw [norm_mul, norm_stdExp, mul_one]
  have hS_nn : 0 ≤ ∑ i ∈ s, ‖c i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrpow_sq : (∑ i ∈ s, ‖c i‖ ^ 2) ^ (1 / 2 : ℝ) *
      (∑ i ∈ s, ‖c i‖ ^ 2) ^ (1 / 2 : ℝ) = ∑ i ∈ s, ‖c i‖ ^ 2 := by
    rw [← Real.rpow_add_of_nonneg hS_nn (by norm_num) (by norm_num)]
    norm_num
  rw [hnorm_B, mul_assoc, hrpow_sq] at hhilb_B
  rw [hnorm_A, mul_assoc, hrpow_sq] at hhilb_A
  have h2pi_inv : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hdiag_norm : ‖((B - A : ℝ) : ℂ) * ∑ i ∈ s, ((‖c i‖ ^ 2 : ℝ) : ℂ)‖ =
      (B - A) * ∑ i ∈ s, ‖c i‖ ^ 2 := by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hAB) hS_nn)]
  calc ∫ t in A..B, ‖P t‖ ^ 2
      = ‖((∫ t in A..B, ‖P t‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hI_nn]
    _ ≤ ‖((B - A : ℝ) : ℂ) * ∑ i ∈ s, ((‖c i‖ ^ 2 : ℝ) : ℂ)‖ +
          ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
            (‖∑ x : ↥s, ∑ y : ↥s, xB x * star (xB y) *
                (AnalyticNumberTheory.hilbertKernel fS x y : ℂ)‖ +
             ‖∑ x : ↥s, ∑ y : ↥s, xA x * star (xA y) *
                (AnalyticNumberTheory.hilbertKernel fS x y : ℂ)‖) := by
        rw [hcast]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ (B - A) * (∑ i ∈ s, ‖c i‖ ^ 2) +
          (2 * Real.pi)⁻¹ * (2 * ((Real.pi / δ) * ∑ i ∈ s, ‖c i‖ ^ 2)) := by
        rw [hdiag_norm, h2pi_inv]
        gcongr
        linarith
    _ = (B - A + δ⁻¹) * ∑ i ∈ s, ‖c i‖ ^ 2 := by
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        have hδ_ne : δ ≠ 0 := hδ.ne'
        field_simp [hpi_ne, hδ_ne]

/-! ### 3. Binary-tree dyadic decomposition of integer intervals -/

/-- Binary-tree dyadic decomposition of any integer interval `Finset.Ico a b` ($a \le b \le 2^i$)
into pairwise disjoint dyadic blocks $[r 2^k, (r + 1) 2^k)$ using at most two blocks at each
level $0 \le k \le i$. -/
theorem exists_dyadic_Ico_decomp :
    ∀ (i a b : ℕ), a ≤ b → b ≤ 2 ^ i →
      ∃ T : ℕ → Finset ℕ,
        (∀ k ≤ i, T k ⊆ Finset.range (2 ^ (i - k)) ∧ #(T k) ≤ 2) ∧
        (((Finset.range (i + 1)).sigma T : Set ((_ : ℕ) × ℕ)).PairwiseDisjoint
          fun p ↦ Finset.Ico (p.2 * 2 ^ p.1) ((p.2 + 1) * 2 ^ p.1)) ∧
        ((Finset.range (i + 1)).sigma T).biUnion
          (fun p ↦ Finset.Ico (p.2 * 2 ^ p.1) ((p.2 + 1) * 2 ^ p.1)) = Finset.Ico a b
  | 0, a, b, hab, hb => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨fun _ ↦ ∅, fun _ _ ↦ ⟨Finset.empty_subset _, by simp⟩,
        fun _ hx ↦ by simp at hx, by ext m; simp⟩
    · obtain rfl : a = 0 := by omega
      obtain rfl : b = 1 := by omega
      refine ⟨fun k ↦ if k = 0 then {0} else ∅, ?_, ?_, ?_⟩
      · intro k hk; obtain rfl : k = 0 := by omega
        simp
      · rintro ⟨k₁, r₁⟩ hx ⟨k₂, r₂⟩ hy hxy
        change Disjoint (Finset.Ico (r₁ * 2 ^ k₁) ((r₁ + 1) * 2 ^ k₁))
          (Finset.Ico (r₂ * 2 ^ k₂) ((r₂ + 1) * 2 ^ k₂))
        rcases Finset.mem_sigma.mp hx with ⟨hk₁, hr₁⟩
        rcases Finset.mem_sigma.mp hy with ⟨hk₂, hr₂⟩
        dsimp only at hk₁ hr₁ hk₂ hr₂
        rw [Finset.mem_range] at hk₁ hk₂
        obtain rfl : k₁ = 0 := by omega
        obtain rfl : k₂ = 0 := by omega
        simp only [↓reduceIte, Finset.mem_singleton] at hr₁ hr₂
        subst hr₁ hr₂
        exact False.elim (hxy rfl)
      · ext m; simp only [Finset.mem_biUnion, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨k, r⟩, ⟨hk, hr⟩, hm⟩
          dsimp only at hk hr hm
          obtain rfl : k = 0 := by omega
          simp only [↓reduceIte, Finset.mem_singleton] at hr; subst hr; omega
        · intro hm
          exact ⟨⟨0, 0⟩, ⟨by dsimp; omega, by simp⟩, by dsimp; omega⟩
  | i + 1, a, b, hab, hb => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨fun _ ↦ ∅, fun _ _ ↦ ⟨Finset.empty_subset _, by simp⟩,
        fun _ hx ↦ by simp at hx, by ext m; simp⟩
    · set a' := (a + 1) / 2
      set b' := b / 2
      have hab' : a' ≤ b' := Nat.div_le_div_right hlt
      have hb' : b' ≤ 2 ^ i := by rw [pow_succ'] at hb; omega
      obtain ⟨T₀, hsub₀, hdisj₀, heq₀⟩ := exists_dyadic_Ico_decomp i a' b' hab' hb'
      let S₀ : Finset ℕ :=
        (if a % 2 = 1 then {a} else ∅) ∪ (if b % 2 = 1 then {b - 1} else ∅)
      let T : ℕ → Finset ℕ := fun k ↦
        match k with
        | 0 => S₀
        | k' + 1 => if k' ≤ i then T₀ k' else ∅
      have hmul2 (x k : ℕ) : x * 2 ^ (k + 1) = 2 * (x * 2 ^ k) := by ring
      refine ⟨T, ?_, ?_, ?_⟩
      · intro k hk
        cases k with
        | zero =>
          dsimp [T, S₀]
          refine ⟨Finset.union_subset ?_ ?_, ?_⟩
          · split_ifs with ha_odd
            · intro r hr; rw [Finset.mem_singleton.mp hr, Finset.mem_range]; omega
            · exact Finset.empty_subset _
          · split_ifs with hb_odd
            · intro r hr; rw [Finset.mem_singleton.mp hr, Finset.mem_range]; omega
            · exact Finset.empty_subset _
          · calc #(S₀) ≤ #(if a % 2 = 1 then {a} else (∅ : Finset ℕ)) +
                  #(if b % 2 = 1 then {b - 1} else (∅ : Finset ℕ)) := Finset.card_union_le _ _
              _ ≤ 1 + 1 := by split_ifs <;> simp
              _ = 2 := rfl
        | succ k' =>
          have hk' : k' ≤ i := by omega
          dsimp [T]; simp only [hk', ↓reduceIte]
          simpa [Nat.succ_sub_succ_eq_sub] using hsub₀ k' hk'
      · rintro ⟨k₁, r₁⟩ hx ⟨k₂, r₂⟩ hy hxy
        change Disjoint (Finset.Ico (r₁ * 2 ^ k₁) ((r₁ + 1) * 2 ^ k₁))
          (Finset.Ico (r₂ * 2 ^ k₂) ((r₂ + 1) * 2 ^ k₂))
        rcases Finset.mem_sigma.mp hx with ⟨hk₁, hr₁⟩
        rcases Finset.mem_sigma.mp hy with ⟨hk₂, hr₂⟩
        dsimp only at hk₁ hr₁ hk₂ hr₂
        rw [Finset.mem_range] at hk₁ hk₂
        cases k₁ with
        | zero =>
          cases k₂ with
          | zero =>
            have hne : r₁ ≠ r₂ := fun h ↦ hxy (by subst h; rfl)
            rw [Finset.disjoint_left]
            intro m hm₁ hm₂; rw [Finset.mem_Ico] at hm₁ hm₂; omega
          | succ k₂' =>
            have hk₂_le : k₂' ≤ i := by omega
            dsimp [T] at hr₁ hr₂; simp only [hk₂_le, ↓reduceIte] at hr₂
            have hIco₂ : Finset.Ico (r₂ * 2 ^ k₂') ((r₂ + 1) * 2 ^ k₂') ⊆ Finset.Ico a' b' := by
              rw [← heq₀]; intro q hq; rw [Finset.mem_biUnion]
              exact ⟨⟨k₂', r₂⟩,
                Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), hr₂⟩, hq⟩
            rw [Finset.disjoint_left]
            intro m hm₁ hm₂; rw [Finset.mem_Ico] at hm₁ hm₂
            have hm_eq : m = r₁ := by omega
            rw [hm_eq, hmul2 r₂ k₂', hmul2 (r₂ + 1) k₂'] at hm₂
            have hdiv : r₁ / 2 ∈ Finset.Ico a' b' :=
              hIco₂ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            rw [Finset.mem_Ico] at hdiv
            dsimp [S₀] at hr₁
            rcases Finset.mem_union.mp hr₁ with hA | hB <;> split_ifs at * <;>
              simp only [Finset.mem_singleton, Finset.notMem_empty] at * <;> omega
        | succ k₁' =>
          cases k₂ with
          | zero =>
            have hk₁_le : k₁' ≤ i := by omega
            dsimp [T] at hr₁ hr₂; simp only [hk₁_le, ↓reduceIte] at hr₁
            have hIco₁ : Finset.Ico (r₁ * 2 ^ k₁') ((r₁ + 1) * 2 ^ k₁') ⊆ Finset.Ico a' b' := by
              rw [← heq₀]; intro q hq; rw [Finset.mem_biUnion]
              exact ⟨⟨k₁', r₁⟩,
                Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), hr₁⟩, hq⟩
            rw [Finset.disjoint_left]
            intro m hm₁ hm₂; rw [Finset.mem_Ico] at hm₁ hm₂
            have hm_eq : m = r₂ := by omega
            rw [hm_eq, hmul2 r₁ k₁', hmul2 (r₁ + 1) k₁'] at hm₁
            have hdiv : r₂ / 2 ∈ Finset.Ico a' b' :=
              hIco₁ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            rw [Finset.mem_Ico] at hdiv
            dsimp [S₀] at hr₂
            rcases Finset.mem_union.mp hr₂ with hA | hB <;> split_ifs at * <;>
              simp only [Finset.mem_singleton, Finset.notMem_empty] at * <;> omega
          | succ k₂' =>
            have hk₁_le : k₁' ≤ i := by omega
            have hk₂_le : k₂' ≤ i := by omega
            dsimp [T] at hr₁ hr₂
            simp only [hk₁_le, hk₂_le, ↓reduceIte] at hr₁ hr₂
            have hne0 : (⟨k₁', r₁⟩ : (_ : ℕ) × ℕ) ≠ ⟨k₂', r₂⟩ := fun h ↦ hxy (by
              rcases Sigma.mk.inj_iff.mp h with ⟨hk_eq, hr_eq⟩
              subst hk_eq; obtain rfl : r₁ = r₂ := eq_of_heq hr_eq; rfl)
            have hdisj : Disjoint (Finset.Ico (r₁ * 2 ^ k₁') ((r₁ + 1) * 2 ^ k₁'))
                (Finset.Ico (r₂ * 2 ^ k₂') ((r₂ + 1) * 2 ^ k₂')) :=
              hdisj₀
                (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), hr₁⟩)
                (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), hr₂⟩) hne0
            rw [Finset.disjoint_left] at hdisj ⊢
            intro m hm₁ hm₂; rw [Finset.mem_Ico] at hm₁ hm₂
            rw [hmul2 r₁ k₁', hmul2 (r₁ + 1) k₁'] at hm₁
            rw [hmul2 r₂ k₂', hmul2 (r₂ + 1) k₂'] at hm₂
            have hm_div₁ : m / 2 ∈ Finset.Ico (r₁ * 2 ^ k₁') ((r₁ + 1) * 2 ^ k₁') :=
              Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            have hm_div₂ : m / 2 ∈ Finset.Ico (r₂ * 2 ^ k₂') ((r₂ + 1) * 2 ^ k₂') :=
              Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            exact hdisj hm_div₁ hm_div₂
      · ext m
        simp only [Finset.mem_biUnion, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨k, r⟩, ⟨hk, hr⟩, hm⟩
          dsimp only at hk hr hm
          cases k with
          | zero =>
            dsimp [T, S₀] at hr
            rcases Finset.mem_union.mp hr with hA | hB <;> split_ifs at * <;>
              simp only [Finset.mem_singleton, Finset.notMem_empty] at * <;> omega
          | succ k' =>
            have hk' : k' ≤ i := by omega
            dsimp [T] at hr; simp only [hk', ↓reduceIte] at hr
            rw [hmul2 r k', hmul2 (r + 1) k'] at hm
            have hm_div : m / 2 ∈ Finset.Ico (r * 2 ^ k') ((r + 1) * 2 ^ k') :=
              Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            have hdiv : m / 2 ∈ Finset.Ico a' b' := by
              rw [← heq₀, Finset.mem_biUnion]
              exact ⟨⟨k', r⟩,
                Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega), hr⟩, hm_div⟩
            rw [Finset.mem_Ico] at hdiv; omega
        · intro hm
          by_cases h_endA : m = a ∧ a % 2 = 1
          · refine ⟨⟨0, a⟩, ⟨by dsimp; omega, ?_⟩, by dsimp; omega⟩
            dsimp [T, S₀]; exact Finset.mem_union.mpr (Or.inl (by simp [h_endA.2]))
          · by_cases h_endB : m = b - 1 ∧ b % 2 = 1
            · refine ⟨⟨0, b - 1⟩, ⟨by dsimp; omega, ?_⟩, by dsimp; omega⟩
              dsimp [T, S₀]; exact Finset.mem_union.mpr (Or.inr (by simp [h_endB.2]))
            · have hdiv : m / 2 ∈ Finset.Ico a' b' := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              rw [← heq₀, Finset.mem_biUnion] at hdiv
              rcases hdiv with ⟨⟨k', r₀⟩, hsig0, hIco0⟩
              rcases Finset.mem_sigma.mp hsig0 with ⟨hk0, hr₀⟩
              dsimp only at hk0 hr₀ hIco0
              rw [Finset.mem_range] at hk0
              have hk' : k' ≤ i := by omega
              refine ⟨⟨k' + 1, r₀⟩, ⟨by dsimp; omega, ?_⟩, ?_⟩
              · dsimp [T]; simp only [hk', ↓reduceIte]; exact hr₀
              · rw [Finset.mem_Ico] at hIco0; dsimp
                rw [hmul2 r₀ k', hmul2 (r₀ + 1) k']; omega

end CircleMethod
