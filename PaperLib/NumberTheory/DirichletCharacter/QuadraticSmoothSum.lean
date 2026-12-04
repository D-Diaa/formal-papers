module

public import PaperLib.NumberTheory.DirichletCharacter.OddSquareSum

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Soundararajan's Smoothed Odd-Squarefree Quadratic Character Sum Asymptotic

Establishes Soundararajan's smoothed odd-squarefree character sum asymptotic
(Soundararajan, *Ann. of Math.* **152** (2000), Lemma 2.1) for the real primitive quadratic
Dirichlet character family $\{\chi_{8d}\}$, together with explicit evaluations of the main term at
$n = 1$ and $n = 9$ and non-square cancellation at $n = 3$.

## Main declarations

- **Soundararajan's smoothed character sum asymptotic**:
  `DirichletCharacter.exists_abs_oddSquarefreeSmoothSum_quadraticCharEight_sub_le`,
  `DirichletCharacter.exists_abs_oddSquarefreeSmoothSum_quadraticCharEight_sub_riemannZeta_le`,
  `DirichletCharacter.exists_abs_oddSquarefreeSmoothSum_quadraticCharEight_sub_le_of_support_Ioo`.
- **Explicit evaluations and asymptotic limits**:
  `DirichletCharacter.oddSquareEulerFactor_nine`,
  `DirichletCharacter.mainTerm_schwartzBumpIooOneTwo_one_pos`,
  `DirichletCharacter.mainTerm_schwartzBumpIooOneTwo_nine_pos`,
  `DirichletCharacter.tendsto_oddSquarefreeSmoothSum_div_one`,
  `DirichletCharacter.tendsto_oddSquarefreeSmoothSum_div_nine`,
  `DirichletCharacter.tendsto_oddSquarefreeSmoothSum_div_three_zero`.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology ArithmeticFunction.Moebius

namespace DirichletCharacter

open PaperLib.DirichletCharacter

/-! ### 1. Soundararajan's smoothed odd-squarefree character sum asymptotic -/

section Asymptotic

private lemma abs_tsum_schwartz_step_sub_integral_le (Φ : SchwartzMap ℝ ℝ)
    (hΦ0 : ∀ t : ℝ, t ≤ 0 → Φ t = 0) {h : ℝ} (hh : 0 < h) :
    |(∑' q : ℕ, Φ (((q + 1 : ℕ) : ℝ) * h)) - h⁻¹ * (∫ t : ℝ, Φ t)| ≤
      ∫ u : ℝ, |deriv Φ u| := by
  set V : ℝ := ∫ u : ℝ, |deriv Φ u|
  have hdΦ_int : Integrable (fun u : ℝ ↦ |deriv Φ u|) volume :=
    (SchwartzMap.derivCLM ℝ ℝ Φ).integrable.norm
  have hsum_q : Summable (fun q : ℕ ↦ Φ (((q + 1 : ℕ) : ℝ) * h)) := by
    obtain ⟨M, _, hM⟩ := Φ.decay 2 0
    refine Summable.of_norm_bounded
      (((summable_nat_add_iff 1).mpr hasSum_zeta_two.summable).mul_left (M / h ^ 2)) fun q ↦ ?_
    have hq_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
    have hdec := hM (((q + 1 : ℕ) : ℝ) * h)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos hq_pos hh), mul_pow] at hdec
    rw [Real.norm_eq_abs, mul_one_div, div_div, le_div_iff₀' (by positivity)]; linarith
  have hstep_q : ∀ q : ℕ,
      |Φ (((q + 1 : ℕ) : ℝ) * h) - h⁻¹ * (∫ t in ((q : ℝ) * h)..(((q + 1 : ℕ) : ℝ) * h), Φ t)| ≤
        ∫ u in ((q : ℝ) * h)..(((q + 1 : ℕ) : ℝ) * h), |deriv Φ u| := fun q ↦ by
    set a : ℝ := (q : ℝ) * h; set b : ℝ := ((q + 1 : ℕ) : ℝ) * h
    have hab_eq : b - a = h := by simp only [a, b]; push_cast; ring
    have hab : a ≤ b := by linarith
    have hrew : Φ b - h⁻¹ * (∫ t in a..b, Φ t) = h⁻¹ * (∫ t in a..b, (Φ b - Φ t)) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const Φ.integrable.intervalIntegrable,
        intervalIntegral.integral_const, smul_eq_mul, hab_eq]
      field_simp [hh.ne']
    have hpt : ∀ t ∈ Set.Ioc a b, ‖Φ b - Φ t‖ ≤ ∫ u in a..b, |deriv Φ u| := fun t ht ↦ by
      have hftc : ∫ u in t..b, deriv Φ u = Φ b - Φ t :=
        intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ Φ.differentiableAt)
          (SchwartzMap.derivCLM ℝ ℝ Φ).integrable.intervalIntegrable
      rw [← hftc, intervalIntegral.integral_of_le (Set.mem_Ioc.mp ht).2,
        intervalIntegral.integral_of_le hab]
      refine (norm_integral_le_integral_norm _).trans ?_
      simp only [Real.norm_eq_abs]
      exact setIntegral_mono_set hdΦ_int.integrableOn (.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun u hu ↦ ⟨(Set.mem_Ioc.mp ht).1.le.trans_lt (Set.mem_Ioc.mp hu).1,
          (Set.mem_Ioc.mp hu).2⟩)
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hh), intervalIntegral.integral_of_le hab,
      ← Real.norm_eq_abs]
    have hint_bd : ‖∫ t in Set.Ioc a b, (Φ b - Φ t)‖ ≤ (∫ u in a..b, |deriv Φ u|) * h := by
      have h1 := MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (s := Set.Ioc a b)
        (by simpa using Real.volume_Ioc (a := a) (b := b) ▸ ENNReal.ofReal_lt_top) hpt
      rw [MeasureTheory.measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab), hab_eq] at h1
      exact h1
    calc h⁻¹ * ‖∫ t in Set.Ioc a b, (Φ b - Φ t)‖
        ≤ h⁻¹ * ((∫ u in a..b, |deriv Φ u|) * h) :=
          mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hh.le)
      _ = ∫ u in a..b, |deriv Φ u| := by field_simp [hh.ne']
  have hfin : ∀ Q : ℕ,
      |(∑ q ∈ range Q, Φ (((q + 1 : ℕ) : ℝ) * h)) - h⁻¹ * (∫ t in (0 : ℝ)..((Q : ℝ) * h), Φ t)| ≤
        V := fun Q ↦ by
    have hadj_Φ : ∫ t in (0 : ℝ)..((Q : ℝ) * h), Φ t =
        ∑ q ∈ range Q, ∫ t in ((q : ℝ) * h)..(((q + 1 : ℕ) : ℝ) * h), Φ t := by
      simpa [zero_mul] using (intervalIntegral.sum_integral_adjacent_intervals
        (a := fun q : ℕ ↦ (q : ℝ) * h) (n := Q)
        (fun q _ ↦ Φ.integrable.intervalIntegrable)).symm
    have hadj_V : (∑ q ∈ range Q, ∫ u in ((q : ℝ) * h)..(((q + 1 : ℕ) : ℝ) * h), |deriv Φ u|) =
        ∫ u in (0 : ℝ)..((Q : ℝ) * h), |deriv Φ u| := by
      simpa [zero_mul] using intervalIntegral.sum_integral_adjacent_intervals
        (a := fun q : ℕ ↦ (q : ℝ) * h) (n := Q) (fun q _ ↦ hdΦ_int.intervalIntegrable)
    calc
      |(∑ q ∈ range Q, Φ (((q + 1 : ℕ) : ℝ) * h)) - h⁻¹ * (∫ t in (0 : ℝ)..((Q : ℝ) * h), Φ t)|
        = |∑ q ∈ range Q, (Φ (((q + 1 : ℕ) : ℝ) * h) -
            h⁻¹ * (∫ t in ((q : ℝ) * h)..(((q + 1 : ℕ) : ℝ) * h), Φ t))| := by
          rw [hadj_Φ, mul_sum, ← sum_sub_distrib]
      _ ≤ ∑ q ∈ range Q, ∫ u in ((q : ℝ) * h)..(((q + 1 : ℕ) : ℝ) * h), |deriv Φ u| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ ↦ hstep_q q)
      _ = ∫ u in (0 : ℝ)..((Q : ℝ) * h), |deriv Φ u| := hadj_V
      _ ≤ V := by
          rw [intervalIntegral.integral_of_le (by positivity)]
          exact setIntegral_le_integral hdΦ_int (.of_forall fun _ ↦ abs_nonneg _)
  have hIoi : ∫ t in Set.Ioi (0 : ℝ), Φ t = ∫ t : ℝ, Φ t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ hΦ0 t (not_lt.mp ht)
  have htend_int : Tendsto (fun Q : ℕ ↦ ∫ t in (0 : ℝ)..((Q : ℝ) * h), Φ t) atTop
      (𝓝 (∫ t : ℝ, Φ t)) := by
    rw [← hIoi]
    exact intervalIntegral_tendsto_integral_Ioi 0 Φ.integrable.integrableOn
      (tendsto_natCast_atTop_atTop.atTop_mul_const hh)
  have htend_diff : Tendsto (fun Q : ℕ ↦
      |(∑ q ∈ range Q, Φ (((q + 1 : ℕ) : ℝ) * h)) - h⁻¹ * (∫ t in (0 : ℝ)..((Q : ℝ) * h), Φ t)|)
      atTop (𝓝 |(∑' q : ℕ, Φ (((q + 1 : ℕ) : ℝ) * h)) - h⁻¹ * (∫ t : ℝ, Φ t)|) :=
    (hsum_q.hasSum.tendsto_sum_nat.sub (htend_int.const_mul h⁻¹)).abs
  exact le_of_tendsto htend_diff (.of_forall hfin)

private lemma sum_divisors_moebius_div_eq_prod {M : ℕ} (hM : M ≠ 0) :
    ∑ r ∈ M.divisors, (μ r : ℝ) / (r : ℝ) = ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ)) := by
  let invArith : ArithmeticFunction ℝ := ⟨fun r ↦ (r : ℝ)⁻¹, by simp⟩
  have hmult : invArith.IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨by simp [invArith], fun {a b} _ _ _ ↦ ?_⟩
    simp only [invArith, ArithmeticFunction.coe_mk, Nat.cast_mul, mul_inv_rev]; ring
  have hprod := hmult.prodPrimeFactors_one_sub invArith hM
  simpa [invArith, one_div, div_eq_mul_inv] using hprod.symm

private lemma abs_sum_divisors_moebius_div_le_one {M : ℕ} (hM : M ≠ 0) :
    |∑ r ∈ M.divisors, (μ r : ℝ) / (r : ℝ)| ≤ 1 := by
  have hnn : ∀ p ∈ M.primeFactors, 0 ≤ 1 - 1 / (p : ℝ) := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : 1 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  rw [sum_divisors_moebius_div_eq_prod hM, abs_of_nonneg (Finset.prod_nonneg hnn)]
  refine Finset.prod_le_one₀ hnn fun p hp ↦ ?_
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.pos_of_mem_primeFactors hp)
  linarith [one_div_pos.mpr hp0]

private lemma oddSquare_mainTerm_const_eq {n : ℕ} (hn : _root_.Odd n) :
    (∑ r ∈ (2 * n).divisors, (μ r : ℝ) / (r : ℝ)) *
        (∑' α : ℕ, if 1 ≤ α ∧ α.Coprime (2 * n) then (μ α : ℝ) / (α : ℝ) ^ 2 else 0) =
      (2 / (3 * (Real.pi ^ 2 / 6))) * oddSquareEulerFactor n := by
  set M : ℕ := 2 * n
  have hn0 : n ≠ 0 := hn.pos.ne'; have hM0 : M ≠ 0 := by positivity
  have : NeZero M := ⟨hM0⟩
  let χ₀ : DirichletCharacter ℂ M := 1
  have hmul_one := DirichletCharacter.LSeries.mul_mu_eq_one χ₀ (s := 2) (by norm_num)
  have hcl : LSeries (fun k : ℕ ↦ χ₀ k) 2 =
      (((Real.pi ^ 2 / 6) * ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ) ^ 2) : ℝ) : ℂ) := by
    have h1 : χ₀ = changeLevel (one_dvd M) (1 : DirichletCharacter ℂ 1) :=
      (changeLevel_one (one_dvd M)).symm
    rw [h1, DirichletCharacter.LSeries_changeLevel (one_dvd M) (1 : DirichletCharacter ℂ 1)
      (by norm_num), congrFun DirichletCharacter.LSeries_modOne_eq 2,
      LSeries_one_eq_riemannZeta (by norm_num), riemannZeta_two]
    push_cast; congr 1
    refine prod_congr rfl fun p _ ↦ ?_
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul]; congr 1
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) from (Complex.ofReal_natCast p).symm,
      show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hp_nn,
      Real.rpow_neg hp_nn, Real.rpow_two, one_div, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast]
  have hmu_series : LSeries ((fun k : ℕ ↦ χ₀ k) * (fun k : ℕ ↦ (μ k : ℂ))) 2 =
      (((∑' α : ℕ, if 1 ≤ α ∧ α.Coprime M then (μ α : ℝ) / (α : ℝ) ^ 2 else 0) : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]; refine tsum_congr fun α ↦ ?_
    rcases eq_or_ne α 0 with rfl | hα0
    · simp
    · have hα1 : 1 ≤ α := Nat.one_le_iff_ne_zero.mpr hα0
      rw [LSeries.term_of_ne_zero hα0, Pi.mul_apply]
      have hpow2 : (α : ℂ) ^ (2 : ℂ) = (((α : ℝ) ^ 2 : ℝ) : ℂ) := by norm_cast
      rw [hpow2]
      by_cases hcop : α.Coprime M
      · have hu : IsUnit (α : ZMod M) := (ZMod.isUnit_iff_coprime α M).mpr hcop
        rw [ite_eq_left ⟨hα1, hcop⟩, MulChar.one_apply hu, one_mul]; push_cast; rfl
      · have hnu : ¬ IsUnit (α : ZMod M) := by rwa [ZMod.isUnit_iff_coprime]
        rw [ite_eq_right (fun h ↦ hcop h.2), MulChar.map_nonunit _ hnu, zero_mul, zero_div,
          Complex.ofReal_zero]
  rw [hcl, hmu_series, ← Complex.ofReal_mul] at hmul_one
  have hreal_inv : ((Real.pi ^ 2 / 6) * ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ) ^ 2)) *
      (∑' α : ℕ, if 1 ≤ α ∧ α.Coprime M then (μ α : ℝ) / (α : ℝ) ^ 2 else 0) = 1 :=
    Complex.ofReal_injective (by simpa using hmul_one)
  have htsum_eq : (∑' α : ℕ, if 1 ≤ α ∧ α.Coprime M then (μ α : ℝ) / (α : ℝ) ^ 2 else 0) =
      ((Real.pi ^ 2 / 6) * ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ) ^ 2))⁻¹ :=
    eq_inv_of_mul_eq_one_right hreal_inv
  have hrearr : (∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ))) *
      ((Real.pi ^ 2 / 6) * ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ) ^ 2))⁻¹ =
      (Real.pi ^ 2 / 6)⁻¹ *
        ∏ p ∈ M.primeFactors, ((1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ) ^ 2)⁻¹) := by
    rw [mul_inv, ← Finset.prod_inv_distrib, ← mul_assoc, mul_comm _ (Real.pi ^ 2 / 6)⁻¹,
      mul_assoc, ← Finset.prod_mul_distrib]
  rw [sum_divisors_moebius_div_eq_prod hM0, htsum_eq, hrearr]
  have hcancel : (∏ p ∈ M.primeFactors, ((1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ) ^ 2)⁻¹)) =
      ∏ p ∈ M.primeFactors, (p : ℝ) / ((p : ℝ) + 1) := by
    refine prod_congr rfl fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) + 1 ≠ 0 := by linarith
    have h1sub : 1 - 1 / (p : ℝ) ^ 2 ≠ 0 := by
      have : 1 / (p : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith); linarith
    rw [← div_eq_mul_inv, eq_div_iff hp1, div_mul_eq_mul_div, div_eq_iff h1sub]
    have hsq : ((p : ℝ) - 1) * ((p : ℝ) + 1) = (p : ℝ) ^ 2 - 1 := by ring
    field_simp; linarith
  have hpf_M : M.primeFactors = insert 2 n.primeFactors := by
    simp only [M, Nat.primeFactors_mul two_ne_zero hn0, Nat.Prime.primeFactors Nat.prime_two,
      singleton_union]
  have h2_not_mem : 2 ∉ n.primeFactors := fun h2 ↦ by
    have : 2 ∣ n := Nat.dvd_of_mem_primeFactors h2; have := Nat.odd_iff.mp hn; omega
  rw [hcancel, hpf_M, prod_insert h2_not_mem, ← oddSquareEulerFactor_def]; ring

private lemma one_add_log_le_mul_rpow {x η : ℝ} (hx : 1 ≤ x) (hη : 0 < η) :
    1 + Real.log x ≤ (1 + 1 / η) * x ^ η := by
  have hx_pos : 0 < x := by linarith
  have hxr_pos : 0 < x ^ η := Real.rpow_pos_of_pos hx_pos η
  have hxr_ge_one : 1 ≤ x ^ η := Real.one_le_rpow hx hη.le
  have hlog : η * Real.log x ≤ x ^ η - 1 := by
    have h1 := Real.log_le_sub_one_of_pos hxr_pos; rwa [Real.log_rpow hx_pos] at h1
  have hdiv : Real.log x ≤ (x ^ η - 1) / η := (le_div_iff₀' hη).mpr hlog
  have h1div : (x ^ η - 1) / η ≤ (1 / η) * x ^ η := by
    rw [div_eq_mul_inv, one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hη.le)
  linarith

private lemma abs_smoothSum_sub_le_of_lt (Φ : SchwartzMap ℝ ℝ) {ε X : ℝ} (hε : 0 < ε)
    (hX : 1 ≤ X) {n : ℕ} (hXn : X < (n : ℝ)) :
    |oddSquarefreeSmoothSum Φ X (fun d hd ↦ quadraticCharEight ℝ d hd n) -
      (if IsSquare n then
        (∫ t : ℝ, Φ t) * (2 * X / (3 * (Real.pi ^ 2 / 6))) * oddSquareEulerFactor n
      else 0)| ≤
      (SchwartzMap.seminorm ℝ 0 0 Φ + 2 * SchwartzMap.seminorm ℝ 2 0 Φ + |∫ t : ℝ, Φ t|) *
        X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ) := by
  have hX0 : 0 < X := by linarith
  set C₀ := SchwartzMap.seminorm ℝ 0 0 Φ; set C₂ := SchwartzMap.seminorm ℝ 2 0 Φ
  set IΦ := |∫ t : ℝ, Φ t|
  have hC₀ : 0 ≤ C₀ := apply_nonneg _ _; have hC₂ : 0 ≤ C₂ := apply_nonneg _ _
  have hIΦ : 0 ≤ IΦ := abs_nonneg _
  have hsum_bd : |oddSquarefreeSmoothSum Φ X (fun d hd ↦ quadraticCharEight ℝ d hd n)| ≤
      (C₀ + 2 * C₂) * X := by
    rw [oddSquarefreeSmoothSum_def]
    have hall_sum : Summable (fun d : ℕ ↦ if 1 ≤ d then |Φ ((d : ℝ) / X)| else 0) := by
      obtain ⟨M, _, hM⟩ := Φ.decay 2 0
      refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun d ↦ ?_)
        (hasSum_zeta_two.summable.mul_left (M * X ^ 2))
      split_ifs with hd1
      · have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hdec := hM ((d : ℝ) / X)
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (div_pos hd_pos hX0), div_pow, div_mul_eq_mul_div,
          div_le_iff₀ (pow_pos hX0 2)] at hdec
        rw [mul_one_div, le_div_iff₀' (pow_pos hd_pos 2)]; exact hdec
      · have hM0 : 0 ≤ M := by
          linarith [hM 0, norm_nonneg (iteratedFDeriv ℝ 0 (Φ : ℝ → ℝ) 0)]
        exact mul_nonneg (mul_nonneg hM0 (sq_nonneg X))
          (div_nonneg zero_le_one (sq_nonneg (d : ℝ)))
    have hsub_pt : ∀ d : {d : ℕ // IsOddSquarefree d},
        |quadraticCharEight ℝ d.1 d.2 n * Φ ((d.1 : ℝ) / X)| ≤
          (if 1 ≤ d.1 then |Φ ((d.1 : ℝ) / X)| else 0) := fun d ↦ by
      rw [ite_eq_left (Nat.succ_le_of_lt (pos_of_isOddSquarefree d.2)), abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (abs_quadraticCharEight_le_one d.2 (n : ZMod (8 * d.1)))
    have hsub_sum : Summable (fun d : {d : ℕ // IsOddSquarefree d} ↦
        |quadraticCharEight ℝ d.1 d.2 n * Φ ((d.1 : ℝ) / X)|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hsub_pt
        (hall_sum.comp_injective Subtype.val_injective)
    have hsub_sum' : Summable (fun d : {d : ℕ // IsOddSquarefree d} ↦
        ‖quadraticCharEight ℝ d.1 d.2 n * Φ ((d.1 : ℝ) / X)‖) := by
      simpa only [Real.norm_eq_abs] using hsub_sum
    have hts1 : |∑' d : {d : ℕ // IsOddSquarefree d},
        quadraticCharEight ℝ d.1 d.2 n * Φ ((d.1 : ℝ) / X)| ≤
        ∑' d : {d : ℕ // IsOddSquarefree d},
          |quadraticCharEight ℝ d.1 d.2 n * Φ ((d.1 : ℝ) / X)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub_sum'
    have hts2 : ∑' d : {d : ℕ // IsOddSquarefree d},
        |quadraticCharEight ℝ d.1 d.2 n * Φ ((d.1 : ℝ) / X)| ≤
        ∑' d : {d : ℕ // IsOddSquarefree d},
          (if 1 ≤ d.1 then |Φ ((d.1 : ℝ) / X)| else 0) :=
      Summable.tsum_le_tsum hsub_pt hsub_sum (hall_sum.comp_injective Subtype.val_injective)
    have hts3 : ∑' d : {d : ℕ // IsOddSquarefree d},
        (if 1 ≤ d.1 then |Φ ((d.1 : ℝ) / X)| else 0) ≤
        ∑' d : ℕ, (if 1 ≤ d then |Φ ((d : ℝ) / X)| else 0) :=
      tsum_comp_le_tsum_of_inj hall_sum (fun _ ↦ by split_ifs <;> positivity) Subtype.val_injective
    exact hts1.trans (hts2.trans (hts3.trans (tsum_abs_schwartz_div_le Φ hX)))
  have hmain_bd : |if IsSquare n then
      (∫ t : ℝ, Φ t) * (2 * X / (3 * (Real.pi ^ 2 / 6))) * oddSquareEulerFactor n
      else 0| ≤ IΦ * X := by
    split_ifs
    · rw [abs_mul, abs_mul, abs_of_pos (oddSquareEulerFactor_pos n)]
      have hfrac : |2 * X / (3 * (Real.pi ^ 2 / 6))| ≤ X := by
        rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
        have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
        nlinarith
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hfrac hIΦ)
        (oddSquareEulerFactor_le_one n) (oddSquareEulerFactor_pos n).le (by positivity)).trans_eq
        (mul_one _)
    · rw [abs_zero]; positivity
  have hX_le : X ≤ X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ) := by
    have hsqrtX_le : Real.sqrt X ≤ X ^ (1 / 2 + ε) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    calc
      X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX0.le).symm
      _ ≤ X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ) :=
        mul_le_mul hsqrtX_le (Real.sqrt_le_sqrt hXn.le) (Real.sqrt_nonneg _) (by positivity)
  calc
    |oddSquarefreeSmoothSum Φ X (fun d hd ↦ quadraticCharEight ℝ d hd n) - _|
      ≤ (C₀ + 2 * C₂) * X + IΦ * X := (abs_sub _ _).trans (add_le_add hsum_bd hmain_bd)
    _ = (C₀ + 2 * C₂ + IΦ) * X := by ring
    _ ≤ (C₀ + 2 * C₂ + IΦ) * X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hX_le (by positivity)

private noncomputable def doubleSumAlphaTerm (Φ : SchwartzMap ℝ ℝ) (X : ℝ) (n : ℕ) [NeZero n]
    (α : ℕ) : ℂ :=
  if 1 ≤ α ∧ α.Coprime (2 * n) then
    (μ α : ℂ) * ∑' m : ℕ, (if 1 ≤ m then
      jacobiEvenChar n m * (Φ (((α ^ 2 * m : ℕ) : ℝ) / X) : ℂ) else 0)
  else 0

private lemma summable_and_tail_doubleSumAlphaTerm (Φ : SchwartzMap ℝ ℝ) {X : ℝ} (hX : 1 ≤ X)
    (n : ℕ) [NeZero n] {A : ℕ} (hA1 : 1 ≤ A) (h2A : Real.sqrt X ≤ 2 * (A : ℝ)) :
    Summable (doubleSumAlphaTerm Φ X n) ∧
      ‖∑' k : ℕ, doubleSumAlphaTerm Φ X n (k + (A + 1))‖ ≤
        (4 * Real.pi ^ 2 / 3) * SchwartzMap.seminorm ℝ 2 0 Φ * Real.sqrt X := by
  have hX0 : 0 < X := by linarith
  set C₂ := SchwartzMap.seminorm ℝ 2 0 Φ; have hC₂ : 0 ≤ C₂ := apply_nonneg _ _
  have hF_norm : ∀ α : ℕ, 1 ≤ α →
      ‖doubleSumAlphaTerm Φ X n α‖ ≤
        C₂ * (Real.pi ^ 2 / 6) * X ^ 2 * ((1 : ℝ) / (α : ℝ) ^ 4) := fun α hα1 ↦ by
    dsimp only [doubleSumAlphaTerm]; split_ifs
    · have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα1
      have hm_bd : ∀ m : ℕ,
          ‖if 1 ≤ m then jacobiEvenChar n m * (Φ (((α ^ 2 * m : ℕ) : ℝ) / X) : ℂ) else 0‖ ≤
            C₂ * X ^ 2 / (α : ℝ) ^ 4 * ((1 : ℝ) / (m : ℝ) ^ 2) := fun m ↦ by
        split_ifs with hm1
        · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          have hu_pos : 0 < ((α ^ 2 * m : ℕ) : ℝ) / X := by
            have hnum : (0 : ℝ) < ((α ^ 2 * m : ℕ) : ℝ) := by
              exact_mod_cast Nat.mul_pos (pow_pos hα1 2) hm1
            exact div_pos hnum hX0
          have hdec := Φ.le_seminorm' ℝ 2 0 (((α ^ 2 * m : ℕ) : ℝ) / X)
          simp only [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_pos hu_pos] at hdec
          rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hX0 2)] at hdec
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          refine (mul_le_mul ((jacobiEvenChar n).norm_le_one m) ?_
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          rw [mul_one_div, div_div, le_div_iff₀' (by positivity)]
          simpa [Nat.cast_mul, Nat.cast_pow, mul_pow,
            show ((α : ℝ) ^ 2) ^ 2 = (α : ℝ) ^ 4 by ring] using hdec
        · rw [norm_zero]; positivity
      have hm_sum_norm : Summable (fun m : ℕ ↦
          ‖if 1 ≤ m then jacobiEvenChar n m * (Φ (((α ^ 2 * m : ℕ) : ℝ) / X) : ℂ) else 0‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hm_bd
          (hasSum_zeta_two.summable.mul_left (C₂ * X ^ 2 / (α : ℝ) ^ 4))
      rw [norm_mul]
      have hμ1 : ‖(μ α : ℂ)‖ ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hts_m : ‖∑' m : ℕ,
          if 1 ≤ m then jacobiEvenChar n m * (Φ (((α ^ 2 * m : ℕ) : ℝ) / X) : ℂ) else 0‖ ≤
          C₂ * (Real.pi ^ 2 / 6) * X ^ 2 / (α : ℝ) ^ 4 := by
        refine (norm_tsum_le_tsum_norm hm_sum_norm).trans ?_
        refine (Summable.tsum_le_tsum hm_bd hm_sum_norm
          (hasSum_zeta_two.summable.mul_left (C₂ * X ^ 2 / (α : ℝ) ^ 4))).trans_eq ?_
        rw [tsum_mul_left, hasSum_zeta_two.tsum_eq]; ring
      exact (mul_le_mul hμ1 hts_m (norm_nonneg _) zero_le_one).trans_eq (by ring)
    · rw [norm_zero]; positivity
  have hF_sum : Summable (doubleSumAlphaTerm Φ X n) := by
    refine Summable.of_norm_bounded
      (hasSum_zeta_two.summable.mul_left (C₂ * (Real.pi ^ 2 / 6) * X ^ 2)) fun α ↦ ?_
    rcases eq_or_ne α 0 with rfl | hα0
    · simp [doubleSumAlphaTerm]
    · have hα1 : 1 ≤ α := Nat.one_le_iff_ne_zero.mpr hα0
      have h1 : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα1
      exact (hF_norm α hα1).trans (mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by omega)))
        (by positivity))
  refine ⟨hF_sum, ?_⟩
  have hs4 : Summable (fun k : ℕ ↦
      C₂ * (Real.pi ^ 2 / 6) * X ^ 2 * ((1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 4)) := by
    have hs2_shift : Summable (fun k : ℕ ↦ (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 2) :=
      ((summable_nat_add_iff (A + 1)).mpr hasSum_zeta_two.summable).congr fun k ↦ by simp [add_comm]
    refine (hs2_shift.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_).mul_left _
    have h1 : (1 : ℝ) ≤ ((A + 1 + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ A + 1 + k)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by omega))
  have hFk_bd : ∀ k : ℕ, ‖doubleSumAlphaTerm Φ X n (k + (A + 1))‖ ≤
      C₂ * (Real.pi ^ 2 / 6) * X ^ 2 * ((1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 4) := fun k ↦ by
    simpa [show k + (A + 1) = A + 1 + k by ring] using hF_norm (k + (A + 1)) (by omega)
  have hFk : Summable (fun k : ℕ ↦ ‖doubleSumAlphaTerm Φ X n (k + (A + 1))‖) :=
    hs4.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hFk_bd
  have hX2_div : X ^ 2 * (1 / (A : ℝ) ^ 3) ≤ 8 * Real.sqrt X := by
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
    have hp3 : (Real.sqrt X) ^ 3 ≤ (2 * (A : ℝ)) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg X) h2A 3
    have hsqX : (Real.sqrt X) ^ 3 = X * Real.sqrt X := by
      calc (Real.sqrt X) ^ 3 = (Real.sqrt X * Real.sqrt X) * Real.sqrt X := by ring
        _ = X * Real.sqrt X := by rw [Real.mul_self_sqrt hX0.le]
    have hX2 : X ^ 2 = (X * Real.sqrt X) * Real.sqrt X := by
      calc X ^ 2 = X * (Real.sqrt X * Real.sqrt X) := by rw [Real.mul_self_sqrt hX0.le, sq]
        _ = (X * Real.sqrt X) * Real.sqrt X := by ring
    rw [mul_one_div, div_le_iff₀ (pow_pos hA_pos 3), hX2]
    nlinarith [Real.sqrt_nonneg X, show (2 * (A : ℝ)) ^ 3 = 8 * (A : ℝ) ^ 3 by ring]
  calc
    ‖∑' k : ℕ, doubleSumAlphaTerm Φ X n (k + (A + 1))‖
      ≤ ∑' k : ℕ, ‖doubleSumAlphaTerm Φ X n (k + (A + 1))‖ := norm_tsum_le_tsum_norm hFk
    _ ≤ ∑' k : ℕ, C₂ * (Real.pi ^ 2 / 6) * X ^ 2 *
          ((1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 4) := Summable.tsum_le_tsum hFk_bd hFk hs4
    _ = C₂ * (Real.pi ^ 2 / 6) * (X ^ 2 * ∑' k : ℕ, (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 4) := by
        rw [tsum_mul_left]; ring
    _ ≤ C₂ * (Real.pi ^ 2 / 6) * (X ^ 2 * (1 / (A : ℝ) ^ 3)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (tsum_inv_add_pow_four_le hA1) (by positivity)) (by positivity)
    _ ≤ C₂ * (Real.pi ^ 2 / 6) * (8 * Real.sqrt X) :=
        mul_le_mul_of_nonneg_left hX2_div (by positivity)
    _ = (4 * Real.pi ^ 2 / 3) * C₂ * Real.sqrt X := by ring

private lemma abs_smoothSum_le_of_ge_not_isSquare (Φ : SchwartzMap ℝ ℝ)
    (hΦ0 : ∀ t : ℝ, t ≤ 0 → Φ t = 0) {ε X : ℝ} (hε : 0 < ε) (hX : 1 ≤ X)
    {n : ℕ} [NeZero n] (hn : _root_.Odd n) (hnX : (n : ℝ) ≤ X) (hnsq : ¬ IsSquare n) :
    |oddSquarefreeSmoothSum Φ X (fun d hd ↦ quadraticCharEight ℝ d hd n)| ≤
      (Real.sqrt 2 * (∫ u : ℝ, |deriv Φ u|) * Nat.divisorRpowBoundConst (ε / 2) *
        (1 + 1 / (ε / 2)) * (2 : ℝ) ^ ε +
        (4 * Real.pi ^ 2 / 3) * SchwartzMap.seminorm ℝ 2 0 Φ) *
        X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ) := by
  have hX0 : 0 < X := by linarith
  have h2n_ge2 : 2 ≤ 2 * n := by have := hn.pos; omega
  set V := ∫ u : ℝ, |deriv Φ u|; have hV : 0 ≤ V := integral_nonneg fun _ ↦ abs_nonneg _
  have hdiv_pos := Nat.divisorRpowBoundConst_pos (half_pos hε)
  obtain ⟨A, hA_eq⟩ : ∃ A : ℕ, A = ⌊Real.sqrt X⌋₊ := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA_eq ▸ (Nat.one_le_floor_iff _).mpr (Real.one_le_sqrt.mpr hX)
  have hAX : (A : ℝ) ≤ Real.sqrt X := hA_eq ▸ Nat.floor_le (Real.sqrt_nonneg X)
  have h2A : Real.sqrt X ≤ 2 * (A : ℝ) := by
    have hlt : Real.sqrt X < (A : ℝ) + 1 := hA_eq ▸ Nat.lt_floor_add_one (Real.sqrt X)
    have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
    linarith
  have ⟨hF_sum, htail_bd⟩ := summable_and_tail_doubleSumAlphaTerm Φ hX n hA1 h2A
  have hψ_ne1 : jacobiEvenChar n ≠ 1 := fun h1 ↦
    hnsq ((jacobiEvenChar_eq_one_iff_isSquare hn).mp h1)
  have hF_pv : ∀ α ∈ Icc 1 A,
      ‖doubleSumAlphaTerm Φ X n α‖ ≤ (((2 * n).divisors.card : ℝ) * Real.sqrt (2 * n : ℝ) *
        (1 + Real.log (2 * n : ℝ))) * V := fun α hα_mem ↦ by
    have hα1 : 1 ≤ α := (mem_Icc.mp hα_mem).1
    dsimp only [doubleSumAlphaTerm]; split_ifs
    · rw [norm_mul]
      have hμ1 : ‖(μ α : ℂ)‖ ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hY_pos : 0 < X / (α : ℝ) ^ 2 := by
        have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα1
        positivity
      have hrew_Y : (fun m : ℕ ↦ if 1 ≤ m then
          jacobiEvenChar n m * (Φ (((α ^ 2 * m : ℕ) : ℝ) / X) : ℂ) else 0) =
          fun m : ℕ ↦ if 1 ≤ m then
            jacobiEvenChar n m * (Φ ((m : ℝ) / (X / (α : ℝ) ^ 2)) : ℂ) else 0 := by
        ext m; split_ifs with hm1
        · congr 2; have : (α : ℝ) ≠ 0 := by exact_mod_cast (by omega : α ≠ 0)
          push_cast; field_simp
        · rfl
      rw [hrew_Y]
      have hts := norm_tsum_imprimitive_mul_schwartz_le Φ h2n_ge2 hψ_ne1 hY_pos
      rw [show (((2 * n : ℕ) : ℝ)) = 2 * (n : ℝ) by push_cast; ring] at hts
      exact (mul_le_mul hμ1 hts (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [norm_zero]
      have : 0 ≤ Real.log (2 * (n : ℝ)) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * n))
      positivity
  have hdiv_half : ((2 * n).divisors.card : ℝ) * (1 + Real.log (2 * n : ℝ)) ≤
      Nat.divisorRpowBoundConst (ε / 2) * (1 + 1 / (ε / 2)) * (2 : ℝ) ^ ε * X ^ ε := by
    have htau := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (half_pos hε) (2 * n)
    have hlog := one_add_log_le_mul_rpow (x := (2 * n : ℝ))
      (by exact_mod_cast (by omega : 1 ≤ 2 * n)) (half_pos hε)
    have hlog0 : 0 ≤ 1 + Real.log (2 * n : ℝ) := by
      linarith [Real.log_nonneg
        (show (1 : ℝ) ≤ (2 * n : ℝ) by exact_mod_cast (by omega : 1 ≤ 2 * n))]
    have hmul_2n :
        ((2 * n : ℕ) : ℝ) ^ (ε / 2) * (2 * n : ℝ) ^ (ε / 2) = (2 : ℝ) ^ ε * (n : ℝ) ^ ε := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.pos
      push_cast; rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2 * (n : ℝ)), add_halves,
        Real.mul_rpow zero_le_two hn_pos.le]
    have hpos_c : 0 ≤ Nat.divisorRpowBoundConst (ε / 2) * (1 + 1 / (ε / 2)) * (2 : ℝ) ^ ε :=
      mul_nonneg (mul_nonneg hdiv_pos.le (by positivity)) (by positivity)
    calc
      ((2 * n).divisors.card : ℝ) * (1 + Real.log (2 * n : ℝ))
        ≤ (Nat.divisorRpowBoundConst (ε / 2) * ((2 * n : ℕ) : ℝ) ^ (ε / 2)) *
            ((1 + 1 / (ε / 2)) * (2 * n : ℝ) ^ (ε / 2)) :=
          mul_le_mul htau hlog hlog0 (by positivity)
      _ = Nat.divisorRpowBoundConst (ε / 2) * (1 + 1 / (ε / 2)) *
            (((2 * n : ℕ) : ℝ) ^ (ε / 2) * (2 * n : ℝ) ^ (ε / 2)) := by ring
      _ = Nat.divisorRpowBoundConst (ε / 2) * (1 + 1 / (ε / 2)) * (2 : ℝ) ^ ε * (n : ℝ) ^ ε := by
          rw [hmul_2n]; ring
      _ ≤ Nat.divisorRpowBoundConst (ε / 2) * (1 + 1 / (ε / 2)) * (2 : ℝ) ^ ε * X ^ ε :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) hnX hε.le) hpos_c
  have hAX_rpow : (A : ℝ) * X ^ ε ≤ X ^ (1 / 2 + ε) := by
    calc (A : ℝ) * X ^ ε ≤ Real.sqrt X * X ^ ε :=
        mul_le_mul_of_nonneg_right hAX (Real.rpow_nonneg hX0.le ε)
      _ = X ^ (1 / 2 + ε) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX0]
  have hhead_nonsq : ‖∑ α ∈ Icc 1 A, doubleSumAlphaTerm Φ X n α‖ ≤
      (Real.sqrt 2 * V * Nat.divisorRpowBoundConst (ε / 2) * (1 + 1 / (ε / 2)) * (2 : ℝ) ^ ε) *
        X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ) := by
    have hcoeff_nn : 0 ≤ Real.sqrt 2 * V * Nat.divisorRpowBoundConst (ε / 2) *
        (1 + 1 / (ε / 2)) * (2 : ℝ) ^ ε :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hV) hdiv_pos.le)
        (by positivity)) (by positivity)
    calc
      ‖∑ α ∈ Icc 1 A, doubleSumAlphaTerm Φ X n α‖
        ≤ ∑ _α ∈ Icc 1 A, (((2 * n).divisors.card : ℝ) * Real.sqrt (2 * n : ℝ) *
            (1 + Real.log (2 * n : ℝ))) * V := (norm_sum_le _ _).trans (sum_le_sum hF_pv)
      _ = (A : ℝ) * ((((2 * n).divisors.card : ℝ) * (1 + Real.log (2 * n : ℝ))) *
            (Real.sqrt 2 * Real.sqrt (n : ℝ)) * V) := by
          rw [Real.sqrt_mul zero_le_two (n : ℝ), sum_const, Nat.card_Icc, nsmul_eq_mul,
            Nat.add_sub_cancel A 1]; ring
      _ ≤ (A : ℝ) * ((Nat.divisorRpowBoundConst (ε / 2) * (1 + 1 / (ε / 2)) *
            (2 : ℝ) ^ ε * X ^ ε) * (Real.sqrt 2 * Real.sqrt (n : ℝ)) * V) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hdiv_half (by positivity)) hV) (Nat.cast_nonneg A)
      _ = (Real.sqrt 2 * V * Nat.divisorRpowBoundConst (ε / 2) * (1 + 1 / (ε / 2)) *
            (2 : ℝ) ^ ε) * ((A : ℝ) * X ^ ε) * Real.sqrt (n : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAX_rpow hcoeff_nn)
          (Real.sqrt_nonneg _)
  have hsqrtX_main : Real.sqrt X ≤ X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ) := by
    have hrpow : Real.sqrt X ≤ X ^ (1 / 2 + ε) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    exact hrpow.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_sqrt.mpr (by exact_mod_cast hn.pos)))
  have hF_split : ∑' α : ℕ, doubleSumAlphaTerm Φ X n α =
      (∑ α ∈ Icc 1 A, doubleSumAlphaTerm Φ X n α) +
        ∑' k : ℕ, doubleSumAlphaTerm Φ X n (k + (A + 1)) := by
    rw [← hF_sum.sum_add_tsum_nat_add (A + 1)]; congr 1
    have hIcc : range (A + 1) = insert 0 (Icc 1 A) := by
      ext α; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hIcc, sum_insert (by simp),
      show doubleSumAlphaTerm Φ X n 0 = 0 by simp [doubleSumAlphaTerm],
      zero_add]
  have hjac8_norm : ‖(jacobiSym 8 n : ℂ)‖ ≤ 1 := by
    rcases jacobiSym.trichotomy 8 n with h0 | h1 | hm1
    · simp [h0]
    · simp [h1]
    · rw [hm1]; norm_num
  rw [← Real.norm_eq_abs, ← Complex.norm_real,
    oddSquarefreeSmoothSum_ofReal_eq_double_tsum Φ hX0 hΦ0 hn, norm_mul]
  change ‖(jacobiSym 8 n : ℂ)‖ * ‖∑' α : ℕ, doubleSumAlphaTerm Φ X n α‖ ≤ _
  rw [hF_split]
  calc
    ‖(jacobiSym 8 n : ℂ)‖ * ‖_ + _‖
      ≤ 1 * (‖∑ α ∈ Icc 1 A, doubleSumAlphaTerm Φ X n α‖ +
          ‖∑' k : ℕ, doubleSumAlphaTerm Φ X n (k + (A + 1))‖) :=
        mul_le_mul hjac8_norm (norm_add_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ (Real.sqrt 2 * V * Nat.divisorRpowBoundConst (ε / 2) * (1 + 1 / (ε / 2)) * (2 : ℝ) ^ ε) *
          X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ) +
          ((4 * Real.pi ^ 2 / 3) * SchwartzMap.seminorm ℝ 2 0 Φ) *
            (X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ)) := by
        rw [one_mul]
        exact add_le_add hhead_nonsq
          (htail_bd.trans (mul_le_mul_of_nonneg_left hsqrtX_main
            (mul_nonneg (by positivity) (apply_nonneg _ _))))
    _ = _ := by ring

private lemma abs_coprime_schwartz_tsum_sub_le (Φ : SchwartzMap ℝ ℝ)
    (hΦ0 : ∀ t : ℝ, t ≤ 0 → Φ t = 0) {X : ℝ} (hX0 : 0 < X) {M α : ℕ} (hM0 : M ≠ 0)
    (hα1 : 1 ≤ α) :
    |(∑' m : ℕ, if 1 ≤ m ∧ m.Coprime M then Φ (((α ^ 2 * m : ℕ) : ℝ) / X) else 0) -
      (∫ t : ℝ, Φ t) * X / (α : ℝ) ^ 2 * ∑ r ∈ M.divisors, (μ r : ℝ) / (r : ℝ)| ≤
      (M.divisors.card : ℝ) * (∫ u : ℝ, |deriv Φ u|) := by
  have hr_sum : ∀ r ∈ M.divisors,
      Summable (fun m : ℕ ↦ if 1 ≤ m ∧ r ∣ m then
        (μ r : ℝ) * Φ (((α ^ 2 * m : ℕ) : ℝ) / X) else 0) := fun r _ ↦ by
    obtain ⟨B, _, hB⟩ := Φ.decay 2 0
    refine Summable.of_norm_bounded (hasSum_zeta_two.summable.mul_left (B * X ^ 2)) fun m ↦ ?_
    split_ifs with hmr
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmr.1
      have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα1
      have hu_pos : 0 < ((α ^ 2 * m : ℕ) : ℝ) / X := by
        have hnum : (0 : ℝ) < ((α ^ 2 * m : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (pow_pos hα1 2) hmr.1
        exact div_pos hnum hX0
      have hdec := hB (((α ^ 2 * m : ℕ) : ℝ) / X)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hu_pos, div_pow, div_mul_eq_mul_div,
        div_le_iff₀ (pow_pos hX0 2)] at hdec
      rw [Real.norm_eq_abs, abs_mul]
      have hμr : |(μ r : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hΦm : |Φ (((α ^ 2 * m : ℕ) : ℝ) / X)| ≤ B * X ^ 2 * ((1 : ℝ) / (m : ℝ) ^ 2) := by
        rw [mul_one_div, le_div_iff₀' (pow_pos hm_pos 2)]
        have hle_am : (m : ℝ) ^ 2 ≤ ((α ^ 2 * m : ℕ) : ℝ) ^ 2 := by
          have hnat : m ≤ α ^ 2 * m := Nat.le_mul_of_pos_left m (pow_pos hα1 2)
          exact pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hnat) 2
        exact (mul_le_mul_of_nonneg_right hle_am (abs_nonneg _)).trans hdec
      exact (mul_le_mul hμr hΦm (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [Real.norm_eq_abs, abs_zero]; positivity
  have hpt_m : ∀ m : ℕ,
      (if 1 ≤ m ∧ m.Coprime M then Φ (((α ^ 2 * m : ℕ) : ℝ) / X) else 0) =
        ∑ r ∈ M.divisors,
          (if 1 ≤ m ∧ r ∣ m then (μ r : ℝ) * Φ (((α ^ 2 * m : ℕ) : ℝ) / X) else 0) := fun m ↦ by
    by_cases hm1 : 1 ≤ m
    · simp only [hm1, true_and]
      have hgcd0 : Nat.gcd m M ≠ 0 := Nat.gcd_ne_zero_left (by omega)
      have hfilt : (∑ r ∈ M.divisors,
          if r ∣ m then (μ r : ℝ) * Φ (((α ^ 2 * m : ℕ) : ℝ) / X) else 0) =
          (∑ r ∈ (Nat.gcd m M).divisors, (μ r : ℝ)) * Φ (((α ^ 2 * m : ℕ) : ℝ) / X) := by
        rw [sum_mul, ← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
        ext r; simp [mem_filter, Nat.mem_divisors, hM0, hgcd0, Nat.dvd_gcd_iff, and_comm]
      have hmoeb_r : ∑ r ∈ (Nat.gcd m M).divisors, (μ r : ℝ) = if m.Coprime M then 1 else 0 := by
        have hc := congrArg Complex.re (sum_moebius_divisors_complex (Nat.gcd m M))
        simpa [Nat.Coprime, apply_ite Complex.re] using hc
      rw [hfilt, hmoeb_r]; split_ifs <;> ring
    · simp [hm1]
  have hm_moeb : (∑' m : ℕ, if 1 ≤ m ∧ m.Coprime M then Φ (((α ^ 2 * m : ℕ) : ℝ) / X) else 0) =
      ∑ r ∈ M.divisors, (μ r : ℝ) *
        ∑' q : ℕ, Φ (((q + 1 : ℕ) : ℝ) * (((α ^ 2 * r : ℕ) : ℝ) / X)) := by
    simp_rw [hpt_m]; rw [Summable.tsum_finsetSum hr_sum]
    refine sum_congr rfl fun r hr ↦ ?_
    have hr_pos : 0 < r := Nat.pos_of_mem_divisors hr
    have hpull : (∑' m : ℕ, if 1 ≤ m ∧ r ∣ m then
        (μ r : ℝ) * Φ (((α ^ 2 * m : ℕ) : ℝ) / X) else 0) =
        (μ r : ℝ) * ∑' m : ℕ, if 1 ≤ m ∧ r ∣ m then Φ (((α ^ 2 * m : ℕ) : ℝ) / X) else 0 := by
      rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_; split_ifs <;> ring
    rw [hpull]; congr 1
    have hinj_r : Function.Injective (fun q : ℕ ↦ r * (q + 1)) := fun _ _ hq ↦ by
      have := mul_left_cancel₀ hr_pos.ne' hq; omega
    refine (hinj_r.tsum_eq ?_).symm.trans (tsum_congr fun q ↦ ?_)
    · intro m hm_mem; rw [Function.mem_support] at hm_mem
      by_cases hmr : 1 ≤ m ∧ r ∣ m
      · rcases hmr.2 with ⟨k, rfl⟩
        rcases eq_or_ne k 0 with rfl | hk0
        · simp at hmr
        · exact ⟨k - 1, show r * (k - 1 + 1) = r * k by
            rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)]⟩
      · simp [hmr] at hm_mem
    · have h1 : 1 ≤ r * (q + 1) := by nlinarith
      have hdvd : r ∣ r * (q + 1) := dvd_mul_right r (q + 1)
      simp only [h1, hdvd, and_self, ↓reduceIte]; congr 2; push_cast; ring
  rw [hm_moeb]
  have hrew : (∑ r ∈ M.divisors, (μ r : ℝ) *
        ∑' q : ℕ, Φ (((q + 1 : ℕ) : ℝ) * (((α ^ 2 * r : ℕ) : ℝ) / X))) -
      (∫ t : ℝ, Φ t) * X / (α : ℝ) ^ 2 * ∑ r ∈ M.divisors, (μ r : ℝ) / (r : ℝ) =
      ∑ r ∈ M.divisors, (μ r : ℝ) *
        ((∑' q : ℕ, Φ (((q + 1 : ℕ) : ℝ) * (((α ^ 2 * r : ℕ) : ℝ) / X))) -
          ((((α ^ 2 * r : ℕ) : ℝ) / X))⁻¹ * (∫ t : ℝ, Φ t)) := by
    rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun r hr ↦ ?_
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hr).ne'
    have hα0 : (α : ℝ) ≠ 0 := by exact_mod_cast (by omega : α ≠ 0)
    have hrew_r : ∑' q : ℕ, Φ (((q + 1 : ℕ) : ℝ) * (((α ^ 2 * r : ℕ) : ℝ) / X)) =
        ∑' q : ℕ, Φ ((α : ℝ) ^ 2 * (r : ℝ) * ((q : ℝ) + 1) / X) := by
      refine tsum_congr fun q ↦ ?_; congr 1; push_cast; ring
    rw [hrew_r]; push_cast; field_simp [hX0.ne']
  rw [hrew]
  calc
    |∑ r ∈ M.divisors, (μ r : ℝ) * _|
      ≤ ∑ r ∈ M.divisors, |(μ r : ℝ)| * |_| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ ↦ le_of_eq (abs_mul _ _))
    _ ≤ ∑ _r ∈ M.divisors, (∫ u : ℝ, |deriv Φ u|) := by
        refine sum_le_sum fun r hr ↦ ?_
        have hr_pos : 0 < r := Nat.pos_of_mem_divisors hr
        have hμr : |(μ r : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        exact (mul_le_mul hμr (abs_tsum_schwartz_step_sub_integral_le Φ hΦ0 (by positivity))
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (M.divisors.card : ℝ) * (∫ u : ℝ, |deriv Φ u|) := by simp

private lemma abs_doubleSumAlphaTerm_re_sub_le_of_isSquare (Φ : SchwartzMap ℝ ℝ)
    (hΦ0 : ∀ t : ℝ, t ≤ 0 → Φ t = 0) {X : ℝ} (hX0 : 0 < X)
    {n : ℕ} [NeZero n] (hn : _root_.Odd n) (hsq : IsSquare n) {α : ℕ} (hα1 : 1 ≤ α) :
    |(doubleSumAlphaTerm Φ X n α).re -
      (∫ t : ℝ, Φ t) * X * (∑ r ∈ (2 * n).divisors, (μ r : ℝ) / (r : ℝ)) *
        (if 1 ≤ α ∧ α.Coprime (2 * n) then (μ α : ℝ) / (α : ℝ) ^ 2 else 0)| ≤
      ((2 * n).divisors.card : ℝ) * (∫ u : ℝ, |deriv Φ u|) := by
  have hψ1 : jacobiEvenChar n = 1 := (jacobiEvenChar_eq_one_iff_isSquare hn).mpr hsq
  have hV : 0 ≤ ∫ u : ℝ, |deriv Φ u| := integral_nonneg fun _ ↦ abs_nonneg _
  dsimp only [doubleSumAlphaTerm]
  by_cases hα_cop : α.Coprime (2 * n)
  · have hc : 1 ≤ α ∧ α.Coprime (2 * n) := ⟨hα1, hα_cop⟩
    rw [ite_eq_left hc, ite_eq_left hc, hψ1]
    have hm_real : (∑' m : ℕ, if 1 ≤ m then
        (1 : DirichletCharacter ℂ (2 * n)) m * (Φ (((α ^ 2 * m : ℕ) : ℝ) / X) : ℂ) else 0) =
        (((∑' m : ℕ, if 1 ≤ m ∧ m.Coprime (2 * n) then
          Φ (((α ^ 2 * m : ℕ) : ℝ) / X) else 0) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; refine tsum_congr fun m ↦ ?_
      by_cases hm1 : 1 ≤ m
      · by_cases hm_cop : m.Coprime (2 * n)
        · have hu : IsUnit (m : ZMod (2 * n)) := (ZMod.isUnit_iff_coprime m (2 * n)).mpr hm_cop
          simp [hm1, hm_cop, MulChar.one_apply hu]
        · have hnu : ¬ IsUnit (m : ZMod (2 * n)) := by rwa [ZMod.isUnit_iff_coprime]
          simp [hm1, hm_cop, MulChar.map_nonunit _ hnu]
      · simp [hm1]
    rw [hm_real, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    set S_r : ℝ := ∑ r ∈ (2 * n).divisors, (μ r : ℝ) / (r : ℝ)
    have hrew : (μ α : ℝ) * (∑' m : ℕ, if 1 ≤ m ∧ m.Coprime (2 * n) then
          Φ (((α ^ 2 * m : ℕ) : ℝ) / X) else 0) -
        (∫ t : ℝ, Φ t) * X * S_r * ((μ α : ℝ) / (α : ℝ) ^ 2) =
        (μ α : ℝ) * ((∑' m : ℕ, if 1 ≤ m ∧ m.Coprime (2 * n) then
          Φ (((α ^ 2 * m : ℕ) : ℝ) / X) else 0) -
          (∫ t : ℝ, Φ t) * X / (α : ℝ) ^ 2 * S_r) := by ring
    rw [hrew, abs_mul]
    have hμ_abs : |(μ α : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    exact (mul_le_mul hμ_abs
      (abs_coprime_schwartz_tsum_sub_le Φ hΦ0 hX0 (mul_ne_zero two_ne_zero hn.pos.ne') hα1)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [ite_eq_right (fun h ↦ hα_cop h.2), ite_eq_right (fun h ↦ hα_cop h.2)]
    simp only [Complex.zero_re, mul_zero, sub_zero, abs_zero]; positivity

private lemma summable_and_tail_moebius_coprime_sq (n : ℕ) {A : ℕ} (hA1 : 1 ≤ A) :
    Summable (fun α : ℕ ↦ if 1 ≤ α ∧ α.Coprime (2 * n) then (μ α : ℝ) / (α : ℝ) ^ 2 else 0) ∧
      |∑' k : ℕ,
        (if 1 ≤ k + (A + 1) ∧ (k + (A + 1)).Coprime (2 * n) then
          (μ (k + (A + 1)) : ℝ) / ((k + (A + 1) : ℕ) : ℝ) ^ 2
        else 0)| ≤ 1 / (A : ℝ) := by
  let g : ℕ → ℝ := fun α ↦ if 1 ≤ α ∧ α.Coprime (2 * n) then (μ α : ℝ) / (α : ℝ) ^ 2 else 0
  have hg_sum : Summable g := by
    refine hasSum_zeta_two.summable.of_norm_bounded fun α ↦ ?_
    dsimp only [g]; split_ifs
    · have hα_abs : |(α : ℝ)| = (α : ℝ) := abs_of_nonneg (Nat.cast_nonneg α)
      rw [Real.norm_eq_abs, abs_div, abs_pow, hα_abs]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := α)) (by positivity)
    · rw [Real.norm_eq_abs, abs_zero]; positivity
  refine ⟨hg_sum, ?_⟩
  have hs_sq : Summable (fun k : ℕ ↦ (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff (A + 1)).mpr hasSum_zeta_two.summable).congr fun k ↦ by simp [add_comm]
  have hpt_k : ∀ k : ℕ, |g (k + (A + 1))| ≤ (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 2 := fun k ↦ by
    dsimp only [g]; split_ifs
    · have hk_abs : |((k + (A + 1) : ℕ) : ℝ)| = ((k + (A + 1) : ℕ) : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [abs_div, abs_pow, hk_abs, show k + (A + 1) = A + 1 + k by ring]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := A + 1 + k))
        (by positivity)
    · rw [abs_zero]; positivity
  have hs_gk : Summable (fun k : ℕ ↦ |g (k + (A + 1))|) :=
    hs_sq.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt_k
  have hs_gk_norm : Summable (fun k : ℕ ↦ ‖g (k + (A + 1))‖) := by
    simpa only [Real.norm_eq_abs] using hs_gk
  have h1 : |∑' k : ℕ, g (k + (A + 1))| ≤ ∑' k : ℕ, |g (k + (A + 1))| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_gk_norm
  have h2 : ∑' k : ℕ, |g (k + (A + 1))| ≤ ∑' k : ℕ, (1 : ℝ) / ((A + 1 + k : ℕ) : ℝ) ^ 2 :=
    Summable.tsum_le_tsum hpt_k hs_gk hs_sq
  exact h1.trans (h2.trans (tsum_inv_add_sq_le hA1))

private lemma abs_smoothSum_sub_le_of_ge_isSquare (Φ : SchwartzMap ℝ ℝ)
    (hΦ0 : ∀ t : ℝ, t ≤ 0 → Φ t = 0) {ε X : ℝ} (hε : 0 < ε) (hX : 1 ≤ X)
    {n : ℕ} [NeZero n] (hn : _root_.Odd n) (hnX : (n : ℝ) ≤ X) (hsq : IsSquare n) :
    |oddSquarefreeSmoothSum Φ X (fun d hd ↦ quadraticCharEight ℝ d hd n) -
      (∫ t : ℝ, Φ t) * (2 * X / (3 * (Real.pi ^ 2 / 6))) * oddSquareEulerFactor n| ≤
      ((4 * Real.pi ^ 2 / 3) * SchwartzMap.seminorm ℝ 2 0 Φ +
        (∫ u : ℝ, |deriv Φ u|) * Nat.divisorRpowBoundConst ε * (2 : ℝ) ^ ε +
        2 * |∫ t : ℝ, Φ t|) * X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ) := by
  have hX0 : 0 < X := by linarith
  set V := ∫ u : ℝ, |deriv Φ u|; set IΦ := |∫ t : ℝ, Φ t|
  have hV : 0 ≤ V := integral_nonneg fun _ ↦ abs_nonneg _; have hIΦ : 0 ≤ IΦ := abs_nonneg _
  have hdiv_pos := Nat.divisorRpowBoundConst_pos hε
  obtain ⟨A, hA_eq⟩ : ∃ A : ℕ, A = ⌊Real.sqrt X⌋₊ := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA_eq ▸ (Nat.one_le_floor_iff _).mpr (Real.one_le_sqrt.mpr hX)
  have hAX : (A : ℝ) ≤ Real.sqrt X := hA_eq ▸ Nat.floor_le (Real.sqrt_nonneg X)
  have h2A : Real.sqrt X ≤ 2 * (A : ℝ) := by
    have hlt : Real.sqrt X < (A : ℝ) + 1 := hA_eq ▸ Nat.lt_floor_add_one (Real.sqrt X)
    have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
    linarith
  have ⟨hF_sum, htail_bd⟩ := summable_and_tail_doubleSumAlphaTerm Φ hX n hA1 h2A
  have hjac8 : jacobiSym 8 n = 1 := by
    obtain ⟨k, rfl⟩ := hsq; have hk_odd : _root_.Odd k := (Nat.odd_mul.mp hn).1
    have hcop8 : Int.gcd 8 (k : ℤ) = 1 := by
      rw [show (8 : ℤ) = ((2 ^ 3 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
      exact (Nat.coprime_two_left.mpr hk_odd).pow_left 3
    rw [← sq, jacobiSym.pow_right, jacobiSym.sq_one hcop8]
  have hre_split : oddSquarefreeSmoothSum Φ X (fun d hd ↦ quadraticCharEight ℝ d hd n) =
      (∑ α ∈ Icc 1 A, (doubleSumAlphaTerm Φ X n α).re) +
        (∑' k : ℕ, doubleSumAlphaTerm Φ X n (k + (A + 1))).re := by
    have hsum : ((oddSquarefreeSmoothSum Φ X
        (fun d hd ↦ quadraticCharEight ℝ d hd n) : ℝ) : ℂ) =
        (∑ α ∈ Icc 1 A, doubleSumAlphaTerm Φ X n α) +
          ∑' k : ℕ, doubleSumAlphaTerm Φ X n (k + (A + 1)) := by
      rw [oddSquarefreeSmoothSum_ofReal_eq_double_tsum Φ hX0 hΦ0 hn, hjac8, Int.cast_one, one_mul]
      change ∑' α : ℕ, doubleSumAlphaTerm Φ X n α = _
      rw [← hF_sum.sum_add_tsum_nat_add (A + 1)]; congr 1
      have hIcc : range (A + 1) = insert 0 (Icc 1 A) := by
        ext α; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hIcc, sum_insert (by simp), show doubleSumAlphaTerm Φ X n 0 = 0 by
        simp [doubleSumAlphaTerm], zero_add]
    simpa [Complex.add_re] using congrArg Complex.re hsum
  set S_r : ℝ := ∑ r ∈ (2 * n).divisors, (μ r : ℝ) / (r : ℝ)
  let g_α : ℕ → ℝ := fun α ↦ if 1 ≤ α ∧ α.Coprime (2 * n) then (μ α : ℝ) / (α : ℝ) ^ 2 else 0
  have hgt := summable_and_tail_moebius_coprime_sq n hA1
  have hg_α_sum : Summable g_α := hgt.1
  have hgt_abs := hgt.2
  have hmain_id : (∫ t : ℝ, Φ t) * (2 * X / (3 * (Real.pi ^ 2 / 6))) * oddSquareEulerFactor n =
      (∫ t : ℝ, Φ t) * X * S_r * (∑' α : ℕ, g_α α) := by
    have hid := oddSquare_mainTerm_const_eq hn; change S_r * (∑' α : ℕ, g_α α) = _ at hid
    calc (∫ t : ℝ, Φ t) * (2 * X / (3 * (Real.pi ^ 2 / 6))) * oddSquareEulerFactor n
        = (∫ t : ℝ, Φ t) * X * ((2 / (3 * (Real.pi ^ 2 / 6))) * oddSquareEulerFactor n) := by ring
      _ = (∫ t : ℝ, Φ t) * X * (S_r * (∑' α : ℕ, g_α α)) := by rw [← hid]
      _ = (∫ t : ℝ, Φ t) * X * S_r * (∑' α : ℕ, g_α α) := by ring
  have hg_split : ∑' α : ℕ, g_α α = (∑ α ∈ Icc 1 A, g_α α) + ∑' k : ℕ, g_α (k + (A + 1)) := by
    rw [← hg_α_sum.sum_add_tsum_nat_add (A + 1)]; congr 1
    have hIcc : range (A + 1) = insert 0 (Icc 1 A) := by
      ext α; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hIcc, sum_insert (by simp), show g_α 0 = 0 by simp [g_α], zero_add]
  have herr_head : |(∑ α ∈ Icc 1 A, (doubleSumAlphaTerm Φ X n α).re) -
      (∫ t : ℝ, Φ t) * X * S_r * ∑ α ∈ Icc 1 A, g_α α| ≤
      (A : ℝ) * (((2 * n).divisors.card : ℝ) * V) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun α hα ↦
      abs_doubleSumAlphaTerm_re_sub_le_of_isSquare Φ hΦ0 hX0 hn hsq
        (mem_Icc.mp hα).1).trans_eq ?_)
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel A 1]
  have herr_gtail : |(∫ t : ℝ, Φ t) * X * S_r * ∑' k : ℕ, g_α (k + (A + 1))| ≤
      2 * IΦ * Real.sqrt X := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hX0]
    have hSr1 : |S_r| ≤ 1 :=
      abs_sum_divisors_moebius_div_le_one (mul_ne_zero two_ne_zero hn.pos.ne')
    have hXA : X * (1 / (A : ℝ)) ≤ 2 * Real.sqrt X := by
      have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
      rw [mul_one_div, div_le_iff₀ hA_pos]
      calc X = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX0.le).symm
        _ ≤ Real.sqrt X * (2 * (A : ℝ)) := mul_le_mul_of_nonneg_left h2A (Real.sqrt_nonneg X)
        _ = 2 * Real.sqrt X * (A : ℝ) := by ring
    calc
      |∫ (t : ℝ), Φ t| * X * |S_r| * |∑' (k : ℕ), g_α (k + (A + 1))|
        ≤ IΦ * X * 1 * (1 / (A : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hSr1 (by positivity)) hgt_abs
            (abs_nonneg _) (by positivity)
      _ = IΦ * (X * (1 / (A : ℝ))) := by ring
      _ ≤ IΦ * (2 * Real.sqrt X) := mul_le_mul_of_nonneg_left hXA hIΦ
      _ = 2 * IΦ * Real.sqrt X := by ring
  have hcard_bd :
      ((2 * n).divisors.card : ℝ) ≤ Nat.divisorRpowBoundConst ε * (2 : ℝ) ^ ε * X ^ ε := by
    calc ((2 * n).divisors.card : ℝ)
        ≤ Nat.divisorRpowBoundConst ε * ((2 * n : ℕ) : ℝ) ^ ε :=
          Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε (2 * n)
      _ = Nat.divisorRpowBoundConst ε * (2 : ℝ) ^ ε * (n : ℝ) ^ ε := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow zero_le_two (Nat.cast_nonneg n)]; ring
      _ ≤ Nat.divisorRpowBoundConst ε * (2 : ℝ) ^ ε * X ^ ε :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) hnX hε.le)
            (mul_nonneg hdiv_pos.le (by positivity))
  have hAX_rpow : (A : ℝ) * X ^ ε ≤ X ^ (1 / 2 + ε) := by
    calc (A : ℝ) * X ^ ε ≤ Real.sqrt X * X ^ ε :=
        mul_le_mul_of_nonneg_right hAX (Real.rpow_nonneg hX0.le ε)
      _ = X ^ (1 / 2 + ε) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX0]
  have hsqrtX_main : Real.sqrt X ≤ X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ) := by
    have hrpow : Real.sqrt X ≤ X ^ (1 / 2 + ε) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    exact hrpow.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_sqrt.mpr (by exact_mod_cast hn.pos)))
  have hhead_rpow : (A : ℝ) * (((2 * n).divisors.card : ℝ) * V) ≤
      V * Nat.divisorRpowBoundConst ε * (2 : ℝ) ^ ε * X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ) := by
    have hcoeff_nn : 0 ≤ V * Nat.divisorRpowBoundConst ε * (2 : ℝ) ^ ε :=
      mul_nonneg (mul_nonneg hV hdiv_pos.le) (by positivity)
    calc (A : ℝ) * (((2 * n).divisors.card : ℝ) * V)
        ≤ (A : ℝ) * ((Nat.divisorRpowBoundConst ε * (2 : ℝ) ^ ε * X ^ ε) * V) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_bd hV) (Nat.cast_nonneg A)
      _ = V * Nat.divisorRpowBoundConst ε * (2 : ℝ) ^ ε * ((A : ℝ) * X ^ ε) := by ring
      _ ≤ V * Nat.divisorRpowBoundConst ε * (2 : ℝ) ^ ε * X ^ (1 / 2 + ε) :=
          mul_le_mul_of_nonneg_left hAX_rpow hcoeff_nn
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg hcoeff_nn (by positivity))
          (Real.one_le_sqrt.mpr (by exact_mod_cast hn.pos))
  rw [hre_split, hmain_id, hg_split, mul_add]
  have hdecomp : (∑ α ∈ Icc 1 A, (doubleSumAlphaTerm Φ X n α).re) +
      (∑' k : ℕ, doubleSumAlphaTerm Φ X n (k + (A + 1))).re -
      ((∫ t : ℝ, Φ t) * X * S_r * ∑ α ∈ Icc 1 A, g_α α +
        (∫ t : ℝ, Φ t) * X * S_r * ∑' k : ℕ, g_α (k + (A + 1))) =
      ((∑ α ∈ Icc 1 A, (doubleSumAlphaTerm Φ X n α).re) -
        (∫ t : ℝ, Φ t) * X * S_r * ∑ α ∈ Icc 1 A, g_α α) +
        ((∑' k : ℕ, doubleSumAlphaTerm Φ X n (k + (A + 1))).re -
          (∫ t : ℝ, Φ t) * X * S_r * ∑' k : ℕ, g_α (k + (A + 1))) := by ring
  rw [hdecomp]
  have hre_tail : |(∑' k : ℕ, doubleSumAlphaTerm Φ X n (k + (A + 1))).re| ≤
      (4 * Real.pi ^ 2 / 3) * SchwartzMap.seminorm ℝ 2 0 Φ * Real.sqrt X :=
    (Complex.abs_re_le_norm _).trans htail_bd
  have htail_sub : |(∑' k : ℕ, doubleSumAlphaTerm Φ X n (k + (A + 1))).re -
      (∫ t : ℝ, Φ t) * X * S_r * ∑' k : ℕ, g_α (k + (A + 1))| ≤
      (4 * Real.pi ^ 2 / 3) * SchwartzMap.seminorm ℝ 2 0 Φ * (X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ)) +
        2 * IΦ * (X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ)) :=
    (abs_sub _ _).trans (add_le_add
      (hre_tail.trans (mul_le_mul_of_nonneg_left hsqrtX_main
        (mul_nonneg (by positivity) (apply_nonneg _ _))))
      (herr_gtail.trans (mul_le_mul_of_nonneg_left hsqrtX_main (by positivity))))
  calc |_ + _| ≤ |∑ α ∈ Icc 1 A, (doubleSumAlphaTerm Φ X n α).re - _| + |_| := abs_add_le _ _
    _ ≤ V * Nat.divisorRpowBoundConst ε * (2 : ℝ) ^ ε * X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ) + _ :=
        add_le_add (herr_head.trans hhead_rpow) htail_sub
    _ = _ := by ring

/-- **Soundararajan's smoothed odd-squarefree quadratic character sum asymptotic**
(Soundararajan, *Ann. of Math.* **152** (2000), Lemma 2.1): for any real-valued Schwartz function
$\Phi$ vanishing on $(-\infty, 0]$ and any $\varepsilon > 0$, there exists $C > 0$ such that for
all $X \ge 1$ and all odd $n \in \mathbb{N}$, the smoothed sum of $\chi_{8d}(n)$ over odd
squarefree $d$ equals the square main term
$\mathbf{1}_{n = \square}\left(\int_{\mathbb{R}} \Phi\right)\frac{2X}{3(\pi^2/6)}\prod_{p \mid n}
\frac{p}{p+1}$ up to $O_{\Phi, \varepsilon}(X^{1/2 + \varepsilon}\sqrt{n})$. -/
theorem exists_abs_oddSquarefreeSmoothSum_quadraticCharEight_sub_le
    (Φ : SchwartzMap ℝ ℝ) (hΦ0 : ∀ t : ℝ, t ≤ 0 → Φ t = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ X → ∀ {n : ℕ}, _root_.Odd n →
      |oddSquarefreeSmoothSum Φ X (fun d hd ↦ quadraticCharEight ℝ d hd n) -
        (if IsSquare n then
          (∫ t : ℝ, Φ t) * (2 * X / (3 * (Real.pi ^ 2 / 6))) * oddSquareEulerFactor n
        else 0)| ≤
        C * X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ) := by
  set C₀ := SchwartzMap.seminorm ℝ 0 0 Φ; set C₂ := SchwartzMap.seminorm ℝ 2 0 Φ
  set V := ∫ u : ℝ, |deriv Φ u|; set IΦ := |∫ t : ℝ, Φ t|
  have hC₀ : 0 ≤ C₀ := apply_nonneg _ _; have hC₂ : 0 ≤ C₂ := apply_nonneg _ _
  have hV : 0 ≤ V := integral_nonneg fun _ ↦ abs_nonneg _; have hIΦ : 0 ≤ IΦ := abs_nonneg _
  have hdiv1 := Nat.divisorRpowBoundConst_pos (half_pos hε)
  have hdiv2 := Nat.divisorRpowBoundConst_pos hε
  let C1 := C₀ + 2 * C₂ + IΦ
  let C2 := Real.sqrt 2 * V * Nat.divisorRpowBoundConst (ε / 2) * (1 + 1 / (ε / 2)) * (2 : ℝ) ^ ε +
    (4 * Real.pi ^ 2 / 3) * C₂
  let C3 := (4 * Real.pi ^ 2 / 3) * C₂ + V * Nat.divisorRpowBoundConst ε * (2 : ℝ) ^ ε + 2 * IΦ
  let C : ℝ := 1 + C1 + C2 + C3
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  have hC3 : 0 ≤ C3 := by positivity
  refine ⟨C, by positivity, fun {X} hX {n} hn ↦ ?_⟩
  have hXn_nn : 0 ≤ X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ) := by
    have hX0 : 0 ≤ X := by linarith
    exact mul_nonneg (Real.rpow_nonneg hX0 _) (Real.sqrt_nonneg _)
  rcases lt_or_ge X (n : ℝ) with hXn | hnX
  · refine (abs_smoothSum_sub_le_of_lt Φ hε hX hXn).trans ?_
    rw [mul_assoc, mul_assoc C]
    exact mul_le_mul_of_nonneg_right (by change C1 ≤ C; simp only [C]; linarith) hXn_nn
  · have : NeZero n := ⟨hn.pos.ne'⟩
    by_cases hsq : IsSquare n
    · rw [ite_eq_left hsq]
      refine (abs_smoothSum_sub_le_of_ge_isSquare Φ hΦ0 hε hX hn hnX hsq).trans ?_
      rw [mul_assoc, mul_assoc C]
      exact mul_le_mul_of_nonneg_right (by change C3 ≤ C; simp only [C]; linarith) hXn_nn
    · rw [ite_eq_right hsq, sub_zero]
      refine (abs_smoothSum_le_of_ge_not_isSquare Φ hΦ0 hε hX hn hnX hsq).trans ?_
      rw [mul_assoc, mul_assoc C]
      exact mul_le_mul_of_nonneg_right (by change C2 ≤ C; simp only [C]; linarith) hXn_nn

/-- Companion form of Soundararajan's smoothed odd-squarefree character sum asymptotic expressed
directly via `(riemannZeta 2).re`. -/
theorem exists_abs_oddSquarefreeSmoothSum_quadraticCharEight_sub_riemannZeta_le
    (Φ : SchwartzMap ℝ ℝ) (hΦ0 : ∀ t : ℝ, t ≤ 0 → Φ t = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ X → ∀ {n : ℕ}, _root_.Odd n →
      |oddSquarefreeSmoothSum Φ X (fun d hd ↦ quadraticCharEight ℝ d hd n) -
        (if IsSquare n then
          (∫ t : ℝ, Φ t) * (2 * X / (3 * (riemannZeta 2).re)) * oddSquareEulerFactor n
        else 0)| ≤
        C * X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ) := by
  have hzeta2 : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
    rw [riemannZeta_two]; norm_cast
  rw [hzeta2]; exact exists_abs_oddSquarefreeSmoothSum_quadraticCharEight_sub_le Φ hΦ0 hε

/-- Specialization of Soundararajan's smoothed odd-squarefree character sum asymptotic to Schwartz
test functions supported in the dyadic window $(1, 2)$. -/
theorem exists_abs_oddSquarefreeSmoothSum_quadraticCharEight_sub_le_of_support_Ioo
    (Φ : SchwartzMap ℝ ℝ) (hsupp : Function.support (Φ : ℝ → ℝ) ⊆ Set.Ioo 1 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ X → ∀ {n : ℕ}, _root_.Odd n →
      |oddSquarefreeSmoothSum Φ X (fun d hd ↦ quadraticCharEight ℝ d hd n) -
        (if IsSquare n then
          (∫ t : ℝ, Φ t) * (2 * X / (3 * (Real.pi ^ 2 / 6))) * oddSquareEulerFactor n
        else 0)| ≤
        C * X ^ (1 / 2 + ε) * Real.sqrt (n : ℝ) := by
  refine exists_abs_oddSquarefreeSmoothSum_quadraticCharEight_sub_le Φ (fun t ht ↦ ?_) hε
  by_contra hne; have hmem := Set.mem_Ioo.mp (hsupp (Function.mem_support.mpr hne)); linarith

end Asymptotic

/-! ### 2. Concrete main-term and cancellation witnesses -/

section Witnesses

/-- Concrete evaluation of `oddSquareEulerFactor` at the odd square $n = 9 = 3^2$:
$\mathfrak{a}(9) = 3 / 4$. -/
theorem oddSquareEulerFactor_nine : oddSquareEulerFactor 9 = 3 / 4 := by
  have hpf : (9 : ℕ).primeFactors = {3} := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.primeFactors_pow_succ,
      Nat.Prime.primeFactors Nat.prime_three]
  rw [oddSquareEulerFactor_def, hpf, prod_singleton]; norm_num

/-- Non-vacuity witness at $n = 1$: the asymptotic main-term coefficient for `schwartzBumpIooOneTwo`
is strictly positive. -/
theorem mainTerm_schwartzBumpIooOneTwo_one_pos :
    0 < (∫ t : ℝ, schwartzBumpIooOneTwo t) *
      (2 / (3 * (Real.pi ^ 2 / 6))) * oddSquareEulerFactor 1 := by
  have h1 := integral_schwartzBumpIooOneTwo_pos; have h2 := oddSquareEulerFactor_pos 1; positivity

/-- Non-vacuity witness at $n = 9 = 3^2$: the asymptotic main-term coefficient for
`schwartzBumpIooOneTwo` is strictly positive. -/
theorem mainTerm_schwartzBumpIooOneTwo_nine_pos :
    0 < (∫ t : ℝ, schwartzBumpIooOneTwo t) *
      (2 / (3 * (Real.pi ^ 2 / 6))) * oddSquareEulerFactor 9 := by
  have h1 := integral_schwartzBumpIooOneTwo_pos; have h2 := oddSquareEulerFactor_pos 9; positivity

private lemma tendsto_rpow_neg_quarter_atTop :
    Tendsto (fun X : ℝ ↦ X ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop (by norm_num)

/-- Concrete asymptotic limit at $n = 1$ with `schwartzBumpIooOneTwo`: as $X \to \infty$,
$X^{-1} \mathcal{S}_{\Phi_0}(X; d \mapsto \chi_{8d}(1)) \to \frac{4}{\pi^2} \int \Phi_0 > 0$. -/
theorem tendsto_oddSquarefreeSmoothSum_div_one :
    Tendsto (fun X : ℝ ↦
        oddSquarefreeSmoothSum schwartzBumpIooOneTwo X
          (fun d hd ↦ quadraticCharEight ℝ d hd 1) / X)
      atTop (𝓝 ((∫ t : ℝ, schwartzBumpIooOneTwo t) * (4 / Real.pi ^ 2))) := by
  obtain ⟨C, _, hbd⟩ :=
    exists_abs_oddSquarefreeSmoothSum_quadraticCharEight_sub_le_of_support_Ioo
      schwartzBumpIooOneTwo support_schwartzBumpIooOneTwo_subset_Ioo (ε := 1 / 4) (by norm_num)
  rw [Metric.tendsto_nhds]; intro δ hδ
  have htend : Tendsto (fun X : ℝ ↦ C * X ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_rpow_neg_quarter_atTop.const_mul C
  filter_upwards [eventually_ge_atTop (1 : ℝ), Metric.tendsto_nhds.mp htend δ hδ] with X hX1 hXδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hXδ
  rw [Real.dist_eq]; have hX0 : 0 < X := by linarith
  have h1 := hbd hX1 odd_one
  simp only [IsSquare.one, ↓reduceIte, oddSquareEulerFactor_one, mul_one, Nat.cast_one,
    Real.sqrt_one] at h1
  have hsub : oddSquarefreeSmoothSum schwartzBumpIooOneTwo X
      (fun d hd ↦ quadraticCharEight ℝ d hd 1) / X -
      (∫ t : ℝ, schwartzBumpIooOneTwo t) * (4 / Real.pi ^ 2) =
      (oddSquarefreeSmoothSum schwartzBumpIooOneTwo X
        (fun d hd ↦ quadraticCharEight ℝ d hd 1) -
        (∫ t : ℝ, schwartzBumpIooOneTwo t) * (2 * X / (3 * (Real.pi ^ 2 / 6)))) / X := by
    field_simp [hX0.ne', Real.pi_ne_zero]; ring
  rw [hsub, abs_div, abs_of_pos hX0]
  have hpow : X ^ (1 / 2 + (1 / 4 : ℝ)) / X = X ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_sub_one hX0.ne']; congr 1; norm_num
  calc |_| / X ≤ (C * X ^ (1 / 2 + (1 / 4 : ℝ))) / X := div_le_div_of_nonneg_right h1 hX0.le
    _ = C * X ^ (-(1 / 4 : ℝ)) := by rw [mul_div_assoc, hpow]
    _ < δ := hXδ

/-- Concrete asymptotic limit at $n = 9 = 3^2$ with `schwartzBumpIooOneTwo`: as $X \to \infty$,
$X^{-1} \mathcal{S}_{\Phi_0}(X; d \mapsto \chi_{8d}(9)) \to \frac{3}{\pi^2} \int \Phi_0 > 0$. -/
theorem tendsto_oddSquarefreeSmoothSum_div_nine :
    Tendsto (fun X : ℝ ↦
        oddSquarefreeSmoothSum schwartzBumpIooOneTwo X
          (fun d hd ↦ quadraticCharEight ℝ d hd 9) / X)
      atTop (𝓝 ((∫ t : ℝ, schwartzBumpIooOneTwo t) * (3 / Real.pi ^ 2))) := by
  obtain ⟨C, _, hbd⟩ :=
    exists_abs_oddSquarefreeSmoothSum_quadraticCharEight_sub_le_of_support_Ioo
      schwartzBumpIooOneTwo support_schwartzBumpIooOneTwo_subset_Ioo (ε := 1 / 4) (by norm_num)
  rw [Metric.tendsto_nhds]; intro δ hδ
  have htend : Tendsto (fun X : ℝ ↦ 3 * C * X ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_rpow_neg_quarter_atTop.const_mul (3 * C)
  filter_upwards [eventually_ge_atTop (1 : ℝ), Metric.tendsto_nhds.mp htend δ hδ] with X hX1 hXδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hXδ
  rw [Real.dist_eq]; have hX0 : 0 < X := by linarith
  have hsq9 : IsSquare (9 : ℕ) := ⟨3, by norm_num⟩
  have h9 := hbd (X := X) hX1 (n := 9) ⟨4, by norm_num⟩
  simp only [hsq9, ↓reduceIte, oddSquareEulerFactor_nine] at h9
  have hsqrt9 : Real.sqrt ((9 : ℕ) : ℝ) = 3 := by
    rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt9] at h9
  have hsub : oddSquarefreeSmoothSum schwartzBumpIooOneTwo X
      (fun d hd ↦ quadraticCharEight ℝ d hd 9) / X -
      (∫ t : ℝ, schwartzBumpIooOneTwo t) * (3 / Real.pi ^ 2) =
      (oddSquarefreeSmoothSum schwartzBumpIooOneTwo X
        (fun d hd ↦ quadraticCharEight ℝ d hd 9) -
        (∫ t : ℝ, schwartzBumpIooOneTwo t) * (2 * X / (3 * (Real.pi ^ 2 / 6))) * (3 / 4)) / X := by
    field_simp [hX0.ne', Real.pi_ne_zero]; ring
  rw [hsub, abs_div, abs_of_pos hX0]
  have hpow : X ^ (1 / 2 + (1 / 4 : ℝ)) / X = X ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_sub_one hX0.ne']; congr 1; norm_num
  calc |_| / X ≤ (C * X ^ (1 / 2 + (1 / 4 : ℝ)) * 3) / X := div_le_div_of_nonneg_right h9 hX0.le
    _ = 3 * C * (X ^ (1 / 2 + (1 / 4 : ℝ)) / X) := by ring
    _ = 3 * C * X ^ (-(1 / 4 : ℝ)) := by rw [hpow]
    _ < δ := hXδ

/-- Sharpness / non-square cancellation witness at $n = 3$: for every Schwartz function $\Phi$
vanishing on $(-\infty, 0]$, $X^{-1} \mathcal{S}_{\Phi}(X; d \mapsto \chi_{8d}(3)) \to 0$ as
$X \to \infty$. -/
theorem tendsto_oddSquarefreeSmoothSum_div_three_zero (Φ : SchwartzMap ℝ ℝ)
    (hΦ0 : ∀ t : ℝ, t ≤ 0 → Φ t = 0) :
    Tendsto (fun X : ℝ ↦
        oddSquarefreeSmoothSum Φ X (fun d hd ↦ quadraticCharEight ℝ d hd 3) / X)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ :=
    exists_abs_oddSquarefreeSmoothSum_quadraticCharEight_sub_le Φ hΦ0 (ε := 1 / 4) (by norm_num)
  have hnsq3 : ¬ IsSquare (3 : ℕ) := fun ⟨k, hk⟩ ↦ by
    rcases le_or_gt k 1 with hk1 | hk2 <;> nlinarith
  rw [Metric.tendsto_nhds]; intro δ hδ
  have htend : Tendsto (fun X : ℝ ↦ C * Real.sqrt 3 * X ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_rpow_neg_quarter_atTop.const_mul (C * Real.sqrt 3)
  filter_upwards [eventually_ge_atTop (1 : ℝ), Metric.tendsto_nhds.mp htend δ hδ] with X hX1 hXδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hXδ
  rw [Real.dist_eq, sub_zero]; have hX0 : 0 < X := by linarith
  have h3 := hbd (X := X) hX1 (n := 3) ⟨1, by norm_num⟩
  simp only [hnsq3, ↓reduceIte, sub_zero, Nat.cast_ofNat] at h3
  have hpow : X ^ (1 / 2 + (1 / 4 : ℝ)) / X = X ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_sub_one hX0.ne']; congr 1; norm_num
  rw [abs_div, abs_of_pos hX0]
  calc |_| / X ≤ (C * X ^ (1 / 2 + (1 / 4 : ℝ)) * Real.sqrt 3) / X :=
      div_le_div_of_nonneg_right h3 hX0.le
    _ = C * Real.sqrt 3 * (X ^ (1 / 2 + (1 / 4 : ℝ)) / X) := by ring
    _ = C * Real.sqrt 3 * X ^ (-(1 / 4 : ℝ)) := by rw [hpow]
    _ < δ := hXδ

end Witnesses

end DirichletCharacter
