module

public import PaperLib.NumberTheory.DiophantineApproximation.BakerWustholz

import PaperLib.Meta.Megatheorem
import TauCeti.NumberTheory.Height.NumberField
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quotients of Prime Logarithms: Irrationality and Baker–Wüstholz Bounds

This module proves the irrationality of ratios $\log p / \log q$ for distinct primes $p \ne q$,
and deduces effective power-law irrationality-measure lower bounds and finiteness results for
rational approximations to $\log p / \log q$ from the Baker–Wüstholz theorem for real positive
algebraic logarithms (`Real.bakerWustholz_linearForm_log`).

## Main declarations

- `Real.irrational_log_div_log_of_prime_ne`, `Real.log_div_log_ne_rat_of_prime_ne`,
  `Real.not_irrational_log_div_log_self`, `Real.irrational_log_div_log_two_three`:
  irrationality of $\log p / \log q$ for distinct primes $p \ne q$, rationality of the diagonal
  case $p = q$, and the specialization $\log 2 / \log 3$.
- `Real.bugeaudLogQuotConst`, `Real.bugeaudLogQuotConst_def`, `Real.bugeaudLogQuotConst_pos`:
  definition and positivity of the Baker–Wüstholz quotient exponent constant
  $\gamma = C(2, 1) / (\log 2)^2$.
- `Real.bugeaud_log_prime_quotient_lower_bound`,
  `Real.bugeaud_log_prime_quotient_pair_finite`,
  `Real.bugeaud_log_prime_quotient_finite`: effective lower bound
  $|a / b - \log p / \log q| \ge C / b^{\gamma \log p \log q + 1}$ and finiteness of better
  approximations by pairs $(a, b) \in \mathbb{Z} \times \mathbb{N}$ and rationals
  $r \in \mathbb{Q}$.
-/

public section

namespace Real

/-! ### Irrationality of Quotients of Prime Logarithms -/

/-- The ratio `Real.log p / Real.log q` of the natural logarithms of two distinct primes `p ≠ q`
is irrational. -/
theorem irrational_log_div_log_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : Irrational (Real.log p / Real.log q) := by
  rintro ⟨r, hr⟩
  have hp2 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hq2 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp2
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq2
  have hr_pos : (0 : ℚ) < r := by
    rw [← Rat.cast_pos (K := ℝ), hr]
    exact div_pos hlogp_pos hlogq_pos
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hden_pos : 0 < r.den := r.den_pos
  let m : ℕ := r.num.natAbs
  let n : ℕ := r.den
  have hm_eq : (m : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
  have hr_cast : (r : ℝ) = (m : ℝ) / (n : ℝ) := by
    rw [Rat.cast_def, ← hm_eq, Int.cast_natCast]
  have hmul_log : (n : ℝ) * Real.log p = (m : ℝ) * Real.log q := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    have hlogq0 : Real.log q ≠ 0 := hlogq_pos.ne'
    have h1 : (m : ℝ) / (n : ℝ) = Real.log p / Real.log q := hr_cast.symm.trans hr
    rw [div_eq_div_iff hn0 hlogq0] at h1
    linarith
  have hlog_pow : Real.log ((p : ℝ) ^ n) = Real.log ((q : ℝ) ^ m) := by
    rw [Real.log_pow, Real.log_pow, hmul_log]
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast hp.pos) n
  have hq_pos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos (by exact_mod_cast hq.pos) m
  have hpow_real : ((p ^ n : ℕ) : ℝ) = ((q ^ m : ℕ) : ℝ) := by
    push_cast
    exact Real.log_injOn_pos hp_pos hq_pos hlog_pow
  have hpow_nat : p ^ n = q ^ m := Nat.cast_injective hpow_real
  have hp_dvd_qm : p ∣ q ^ m := by
    rw [← hpow_nat]
    exact dvd_pow_self p hden_pos.ne'
  have hp_dvd_q : p ∣ q := hp.dvd_of_dvd_pow hp_dvd_qm
  exact hne ((hq.eq_one_or_self_of_dvd p hp_dvd_q).resolve_left hp.ne_one)

/-- For distinct primes `p ≠ q`, the ratio `Real.log p / Real.log q` is not equal to any
rational number `r : ℚ`. -/
theorem log_div_log_ne_rat_of_prime_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (r : ℚ) : Real.log p / Real.log q ≠ r :=
  (irrational_log_div_log_of_prime_ne hp hq hne).ne_rat r

/-- For any prime `p`, the ratio `Real.log p / Real.log p` equals `1` and is not irrational. -/
theorem not_irrational_log_div_log_self {p : ℕ} (hp : p.Prime) :
    ¬ Irrational (Real.log p / Real.log p) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hne : Real.log p ≠ 0 := (Real.log_pos hp1).ne'
  rw [div_self hne]
  exact not_irrational_one

/-- The ratio `Real.log 2 / Real.log 3` is irrational. -/
theorem irrational_log_div_log_two_three : Irrational (Real.log 2 / Real.log 3) := by
  simpa using irrational_log_div_log_of_prime_ne Nat.prime_two Nat.prime_three (by decide)

/-! ### Exponent Constant for Rational Approximations to Prime Logarithm Quotients -/

/-- The uniform Baker–Wüstholz quotient exponent constant
`C(2, 1) / (Real.log 2) ^ 2` governing rational approximations to `Real.log p / Real.log q`. -/
noncomputable def bugeaudLogQuotConst : ℝ :=
  NumberField.bakerWustholzConst 2 1 / (Real.log 2) ^ 2

/-- Defining formula for `Real.bugeaudLogQuotConst`. -/
theorem bugeaudLogQuotConst_def :
    bugeaudLogQuotConst = NumberField.bakerWustholzConst 2 1 / (Real.log 2) ^ 2 :=
  (rfl)

/-- The Baker–Wüstholz quotient exponent constant `Real.bugeaudLogQuotConst` is positive. -/
theorem bugeaudLogQuotConst_pos : 0 < bugeaudLogQuotConst := by
  rw [bugeaudLogQuotConst_def]
  have hC : 0 < NumberField.bakerWustholzConst 2 1 :=
    NumberField.bakerWustholzConst_pos (by norm_num) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_pos hC (pow_pos hlog2 2)

/-! ### Baker–Wüstholz Quantitative Lower Bound and Finiteness Corollaries -/

private lemma bakerModifiedHeight_rat_natCast_le {m : ℕ} (hm : 2 ≤ m) :
    NumberField.bakerModifiedHeight (Complex.ofRealHom.comp (Rat.castHom ℝ)) (m : ℚ) ≤
      Real.log m / Real.log 2 := by
  rw [NumberField.bakerModifiedHeight_def]
  have hfin : (Module.finrank ℚ ℚ : ℝ) = 1 := by
    rw [Module.finrank_self, Nat.cast_one]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    exact Real.log_lt_log (by norm_num) h2e
  have hlogm_nonneg : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hlogm_le : Real.log m ≤ Real.log m / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    exact mul_le_of_le_one_right hlogm_nonneg hlog2_lt.le
  have hlog_cmplx :
      ‖Complex.log ((Complex.ofRealHom.comp (Rat.castHom ℝ)) (m : ℚ))‖ = Real.log m := by
    have hcoe : (Complex.ofRealHom.comp (Rat.castHom ℝ)) (m : ℚ) = ((m : ℝ) : ℂ) := by
      simp
    rw [hcoe, ← Complex.ofReal_log (by positivity), Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hlogm_nonneg]
  refine max_le ?_ (max_le ?_ ?_)
  · rw [NumberField.absLogHeight₁_natCast]
    exact hlogm_le
  · rw [hlog_cmplx, hfin, div_one]
    exact hlogm_le
  · rw [hfin, div_one, one_le_div hlog2_pos]
    exact Real.log_le_log (by norm_num) hm2

/-- **Effective Baker–Wüstholz lower bound for rational approximations to $\log p / \log q$**:
for distinct primes $p \ne q$, there exists a positive constant $C > 0$ (depending effectively on
$p$ and $q$) such that every rational $a / b$ with $a \in \mathbb{Z}$ and $b \ge 1$ satisfies
\[
  \Bigl|\frac{a}{b} - \frac{\log p}{\log q}\Bigr|
    \ge \frac{C}{b^{\gamma \log p \log q + 1}},
\]
where $\gamma = \mathrm{bugeaudLogQuotConst} = C(2, 1) / (\log 2)^2$. -/
@[megatheorem_corollary]
theorem bugeaud_log_prime_quotient_lower_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℤ) (b : ℕ), 1 ≤ b →
        C / (b : ℝ) ^ (bugeaudLogQuotConst * Real.log p * Real.log q + 1) ≤
          |(a : ℝ) / b - Real.log p / Real.log q| := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp1
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq1
  set α₀ : ℝ := Real.log p / Real.log q
  have hα₀_pos : 0 < α₀ := div_pos hlogp_pos hlogq_pos
  set μ : ℝ := bugeaudLogQuotConst * Real.log p * Real.log q
  have hμ_pos : 0 < μ := mul_pos (mul_pos bugeaudLogQuotConst_pos hlogp_pos) hlogq_pos
  set K₁ : ℝ := max (Real.exp 1) (α₀ + 1)
  have hexp_le_K₁ : Real.exp 1 ≤ K₁ := le_max_left _ _
  have hα₁_le_K₁ : α₀ + 1 ≤ K₁ := le_max_right _ _
  have hK₁_gt1 : 1 < K₁ := by
    have h1e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    exact h1e.trans_le hexp_le_K₁
  have hK₁_pos : 0 < K₁ := zero_lt_one.trans hK₁_gt1
  set C : ℝ := min 1 (K₁ ^ (-μ) / Real.log q)
  have hC_pos : 0 < C := lt_min zero_lt_one (div_pos (Real.rpow_pos_of_pos hK₁_pos (-μ)) hlogq_pos)
  refine ⟨C, hC_pos, fun a b hb ↦ ?_⟩
  have hb_ge1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < b := zero_lt_one.trans_le hb_ge1
  rcases le_or_gt 1 |(a : ℝ) / b - α₀| with hfar | hnear
  · have hbpow_ge1 : (1 : ℝ) ≤ (b : ℝ) ^ (μ + 1) :=
      Real.one_le_rpow hb_ge1 (by linarith)
    have hC_le1 : C ≤ 1 := min_le_left _ _
    have hdiv_le : C / (b : ℝ) ^ (μ + 1) ≤ 1 := by
      rw [div_le_one (Real.rpow_pos_of_pos hb_pos _)]
      exact hC_le1.trans hbpow_ge1
    exact hdiv_le.trans hfar
  · have ha_bound : |(a : ℝ)| ≤ K₁ * (b : ℝ) := by
      have htri : |(a : ℝ) / b| ≤ α₀ + 1 := by
        have h1 : |(a : ℝ) / b| - |α₀| ≤ |(a : ℝ) / b - α₀| := abs_sub_abs_le_abs_sub _ _
        rw [abs_of_pos hα₀_pos] at h1
        linarith
      rw [abs_div, abs_of_pos hb_pos, div_le_iff₀ hb_pos] at htri
      exact htri.trans (mul_le_mul_of_nonneg_right hα₁_le_K₁ hb_pos.le)
    let α : Fin 2 → ℚ := ![(p : ℚ), (q : ℚ)]
    let coeff : Fin 2 → ℤ := ![-(b : ℤ), a]
    have hα_pos : ∀ i : Fin 2, 0 < (Rat.castHom ℝ) (α i) := by
      intro i
      fin_cases i
      · simpa [α] using (by exact_mod_cast hp.pos : (0 : ℝ) < p)
      · simpa [α] using (by exact_mod_cast hq.pos : (0 : ℝ) < q)
    have hsum_eq :
        (∑ i : Fin 2, (coeff i : ℝ) * Real.log ((Rat.castHom ℝ) (α i))) =
          -(b : ℝ) * Real.log p + (a : ℝ) * Real.log q := by
      simp [α, coeff, Fin.sum_univ_two]
    have hΛ_ne : (∑ i : Fin 2, (coeff i : ℝ) * Real.log ((Rat.castHom ℝ) (α i))) ≠ 0 := by
      rw [hsum_eq]
      intro h0
      have heq : (a : ℝ) * Real.log q = (b : ℝ) * Real.log p := by linarith
      have hrat : Real.log p / Real.log q = (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) := by
        push_cast
        rw [div_eq_div_iff hlogq_pos.ne' hb_pos.ne']
        linarith
      exact log_div_log_ne_rat_of_prime_ne hp hq hne ((a : ℚ) / b) hrat
    have hBW :=
      Real.bakerWustholz_linearForm_log (Rat.castHom ℝ) (by decide : 1 ≤ 2) α hα_pos coeff
        hΛ_ne
    set E : ℝ :=
      NumberField.bakerWustholzConst 2 (Module.finrank ℚ ℚ) *
        ∏ i : Fin 2,
          NumberField.bakerModifiedHeight (Complex.ofRealHom.comp (Rat.castHom ℝ)) (α i)
    have hE_le : E ≤ μ := by
      have hC21_nonneg : 0 ≤ NumberField.bakerWustholzConst 2 1 :=
        NumberField.bakerWustholzConst_nonneg 2 1
      have hp_ht :
          NumberField.bakerModifiedHeight (Complex.ofRealHom.comp (Rat.castHom ℝ)) (p : ℚ) ≤
            Real.log p / Real.log 2 :=
        bakerModifiedHeight_rat_natCast_le hp.two_le
      have hq_ht :
          NumberField.bakerModifiedHeight (Complex.ofRealHom.comp (Rat.castHom ℝ)) (q : ℚ) ≤
            Real.log q / Real.log 2 :=
        bakerModifiedHeight_rat_natCast_le hq.two_le
      have hprod_le :
          (∏ i : Fin 2,
              NumberField.bakerModifiedHeight
                (Complex.ofRealHom.comp (Rat.castHom ℝ)) (α i)) ≤
            (Real.log p / Real.log 2) * (Real.log q / Real.log 2) := by
        rw [Fin.prod_univ_two]
        exact mul_le_mul hp_ht hq_ht (NumberField.bakerModifiedHeight_nonneg _ _)
          (div_nonneg hlogp_pos.le (Real.log_pos (by norm_num)).le)
      calc E = NumberField.bakerWustholzConst 2 1 *
            (∏ i : Fin 2,
              NumberField.bakerModifiedHeight
                (Complex.ofRealHom.comp (Rat.castHom ℝ)) (α i)) := by
            simp [E]
        _ ≤ NumberField.bakerWustholzConst 2 1 *
            ((Real.log p / Real.log 2) * (Real.log q / Real.log 2)) :=
            mul_le_mul_of_nonneg_left hprod_le hC21_nonneg
        _ = μ := by
            simp only [μ, bugeaudLogQuotConst_def]
            ring
    set B : ℝ := NumberField.bakerCoeffBound coeff
    have hB_ge_e : Real.exp 1 ≤ B := NumberField.exp_one_le_bakerCoeffBound coeff
    have hB_pos : 0 < B := NumberField.bakerCoeffBound_pos coeff
    have hB_ge1 : 1 ≤ B := (Real.one_le_exp zero_le_one).trans hB_ge_e
    have hB_le : B ≤ K₁ * (b : ℝ) := by
      dsimp [B]
      rw [NumberField.bakerCoeffBound_def]
      refine max_le ?_ ?_
      · calc Real.exp 1 = Real.exp 1 * 1 := (mul_one _).symm
          _ ≤ K₁ * (b : ℝ) := mul_le_mul hexp_le_K₁ hb_ge1 zero_le_one hK₁_pos.le
      · have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
        have hsup : Finset.univ.sup (fun i ↦ (coeff i).natAbs) = max b a.natAbs := by
          rw [huniv, Finset.sup_insert, Finset.sup_singleton]
          simp [coeff]
        rw [hsup, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
        refine max_le ?_ ha_bound
        calc (b : ℝ) = 1 * (b : ℝ) := (one_mul _).symm
          _ ≤ K₁ * (b : ℝ) := mul_le_mul_of_nonneg_right hK₁_gt1.le hb_pos.le
    have hΛ_abs_pos : 0 < |-(b : ℝ) * Real.log p + (a : ℝ) * Real.log q| := by
      rw [← hsum_eq]
      exact abs_pos.mpr hΛ_ne
    have hexp_bw : B ^ (-E) ≤ |-(b : ℝ) * Real.log p + (a : ℝ) * Real.log q| := by
      have h1 :
          -(E * Real.log B) ≤ Real.log |-(b : ℝ) * Real.log p + (a : ℝ) * Real.log q| := by
        simpa only [hsum_eq] using hBW
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log hΛ_abs_pos] at h2
      rw [Real.rpow_def_of_pos hB_pos, show Real.log B * -E = -(E * Real.log B) by ring]
      exact h2
    have hpow_le : (K₁ * (b : ℝ)) ^ (-μ) ≤ B ^ (-E) := by
      have h1 : (K₁ * (b : ℝ)) ^ (-μ) ≤ B ^ (-μ) :=
        Real.rpow_le_rpow_of_nonpos hB_pos hB_le (neg_nonpos.mpr hμ_pos.le)
      have h2 : B ^ (-μ) ≤ B ^ (-E) :=
        Real.rpow_le_rpow_of_exponent_le hB_ge1 (neg_le_neg hE_le)
      exact h1.trans h2
    have hmul_pow : (K₁ * (b : ℝ)) ^ (-μ) = K₁ ^ (-μ) * (b : ℝ) ^ (-μ) :=
      Real.mul_rpow hK₁_pos.le hb_pos.le
    have hΛ_eq_mul :
        |-(b : ℝ) * Real.log p + (a : ℝ) * Real.log q| =
          ((b : ℝ) * Real.log q) * |(a : ℝ) / b - α₀| := by
      have hbq_pos : 0 < (b : ℝ) * Real.log q := mul_pos hb_pos hlogq_pos
      calc |-(b : ℝ) * Real.log p + (a : ℝ) * Real.log q|
        _ = |((b : ℝ) * Real.log q) * ((a : ℝ) / b - α₀)| := by
            congr 1
            simp only [α₀]
            field_simp [hb_pos.ne', hlogq_pos.ne']
            ring
        _ = |(b : ℝ) * Real.log q| * |(a : ℝ) / b - α₀| := abs_mul _ _
        _ = ((b : ℝ) * Real.log q) * |(a : ℝ) / b - α₀| := by rw [abs_of_pos hbq_pos]
    have hlow :
        K₁ ^ (-μ) * (b : ℝ) ^ (-μ) ≤ ((b : ℝ) * Real.log q) * |(a : ℝ) / b - α₀| := by
      rw [← hmul_pow, ← hΛ_eq_mul]
      exact hpow_le.trans hexp_bw
    have hC_le_quot : C ≤ K₁ ^ (-μ) / Real.log q := min_le_right _ _
    have hdiv_eq :
        (K₁ ^ (-μ) / Real.log q) / (b : ℝ) ^ (μ + 1) =
          (K₁ ^ (-μ) * (b : ℝ) ^ (-μ)) / ((b : ℝ) * Real.log q) := by
      rw [Real.rpow_neg hb_pos.le, Real.rpow_add hb_pos, Real.rpow_one]
      field_simp [hb_pos.ne', hlogq_pos.ne', (Real.rpow_pos_of_pos hb_pos μ).ne']
    calc C / (b : ℝ) ^ (μ + 1)
      _ ≤ (K₁ ^ (-μ) / Real.log q) / (b : ℝ) ^ (μ + 1) :=
          div_le_div_of_nonneg_right hC_le_quot (Real.rpow_nonneg hb_pos.le _)
      _ = (K₁ ^ (-μ) * (b : ℝ) ^ (-μ)) / ((b : ℝ) * Real.log q) := hdiv_eq
      _ ≤ |(a : ℝ) / b - α₀| := (div_le_iff₀ (mul_pos hb_pos hlogq_pos)).mpr (by linarith)

/-- **Finiteness of good rational-pair approximations to $\log p / \log q$**: there exists a
uniform positive constant $\gamma > 0$ such that for all distinct primes $p \ne q$, some $C > 0$
makes the set of pairs $(a, b) \in \mathbb{Z} \times \mathbb{N}$ with $b \ge 1$ and
$|a / b - \log p / \log q| < C / b^{\gamma \log p \log q + 1}$ finite. -/
@[megatheorem_corollary]
theorem bugeaud_log_prime_quotient_pair_finite :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ {p q : ℕ}, p.Prime → q.Prime → p ≠ q →
        ∃ C : ℝ, 0 < C ∧
          {x : ℤ × ℕ | 1 ≤ x.2 ∧
            |(x.1 : ℝ) / (x.2 : ℝ) - Real.log p / Real.log q| <
              C / (x.2 : ℝ) ^ (γ * Real.log p * Real.log q + 1)}.Finite := by
  refine ⟨bugeaudLogQuotConst, bugeaudLogQuotConst_pos, fun {p q} hp hq hne ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := bugeaud_log_prime_quotient_lower_bound hp hq hne
  refine ⟨C, hC_pos, ?_⟩
  have hempty :
      {x : ℤ × ℕ | 1 ≤ x.2 ∧
        |(x.1 : ℝ) / (x.2 : ℝ) - Real.log p / Real.log q| <
          C / (x.2 : ℝ) ^ (bugeaudLogQuotConst * Real.log p * Real.log q + 1)} = ∅ := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun hb ↦ hC a b hb
  rw [hempty]
  exact Set.finite_empty

/-- **Finiteness of good rational approximations to $\log p / \log q$**: there exists a uniform
positive constant $\gamma > 0$ such that for all distinct primes $p \ne q$, some $C > 0$ makes
the set of rational numbers $r = a / b$ ($b \ge 1$) with
$|r - \log p / \log q| < C / b^{\gamma \log p \log q + 1}$ finite. -/
@[megatheorem_corollary]
theorem bugeaud_log_prime_quotient_finite :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ {p q : ℕ}, p.Prime → q.Prime → p ≠ q →
        ∃ C : ℝ, 0 < C ∧
          {r : ℚ | ∃ (a : ℤ) (b : ℕ), 1 ≤ b ∧ r = (a : ℚ) / b ∧
            |(r : ℝ) - Real.log p / Real.log q| <
              C / (b : ℝ) ^ (γ * Real.log p * Real.log q + 1)}.Finite := by
  refine ⟨bugeaudLogQuotConst, bugeaudLogQuotConst_pos, fun {p q} hp hq hne ↦ ?_⟩
  obtain ⟨C, hC_pos, hC⟩ := bugeaud_log_prime_quotient_lower_bound hp hq hne
  refine ⟨C, hC_pos, ?_⟩
  have hempty :
      {r : ℚ | ∃ (a : ℤ) (b : ℕ), 1 ≤ b ∧ r = (a : ℚ) / b ∧
        |(r : ℝ) - Real.log p / Real.log q| <
          C / (b : ℝ) ^ (bugeaudLogQuotConst * Real.log p * Real.log q + 1)} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
    rintro a b hb rfl
    push_cast
    exact hC a b hb
  rw [hempty]
  exact Set.finite_empty

end Real
