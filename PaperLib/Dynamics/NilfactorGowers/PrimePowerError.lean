module

public import PaperLib.Dynamics.NilfactorGowers.LatticeTransference
public import PaperLib.Dynamics.NilfactorGowers.VariationalTransfer

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Prime-Power Error Reduction for Lattice Averages

This module isolates the elementary prime-power tail estimates used by
`PaperLib.Dynamics.NilfactorGowers.PrimeReduction`, decomposing `vonMangoldtLatticeAvg` into
the prime-logarithmic average `primeLogLatticeAvg` plus the prime-power error `primePowErrAvg`
and proving an unconditional `ℓ^p(ℤ^d)` $1$-variation bound on `primePowErrAvg`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators
open MeasureTheory.VariationalTransfer MeasureTheory.LatticeTransference

namespace MeasureTheory.PrimeReduction

/-! ### 1. Elementary Logarithm, Power-Sum, and Countable Minkowski Helpers -/

theorem log_le_inv_mul_rpow {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    Real.log x ≤ α⁻¹ * x ^ α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  have h2 : α * Real.log x ≤ x ^ α := by linarith
  calc Real.log x = α⁻¹ * (α * Real.log x) := by field_simp [hα.ne']
    _ ≤ α⁻¹ * x ^ α := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hα.le)

private lemma log_pow_le_const_mul_rpow {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ m ≤ ((2 * (m : ℝ)) ^ m) * x ^ (1 / 2 : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ (2 * (m : ℝ)) * x ^ (1 / (2 * (m : ℝ))) := by
    simpa [one_div, inv_inv] using log_le_inv_mul_rpow (α := (2 * (m : ℝ))⁻¹) (by positivity) hx0
  calc Real.log x ^ m
      ≤ ((2 * (m : ℝ)) * x ^ (1 / (2 * (m : ℝ)))) ^ m :=
        pow_le_pow_left₀ hlog_nn h1 m
    _ = ((2 * (m : ℝ)) ^ m) * (x ^ (1 / (2 * (m : ℝ)))) ^ m := mul_pow _ _ m
    _ = ((2 * (m : ℝ)) ^ m) * x ^ (1 / 2 : ℝ) := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        congr 1
        field_simp [hm0.ne']

private lemma invLog_pos_of_ge_two {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < n))

theorem sum_inv_log_pow_le (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∑ k ∈ Finset.Icc 2 (N - 1), (Real.log (k : ℝ))⁻¹ ^ m ≤
        C * (N : ℝ) / Real.log (N : ℝ) ^ m := by
  let C : ℝ := ((2 * (m : ℝ)) ^ m) * (Real.log 2)⁻¹ ^ m + (2 : ℝ) ^ m
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCpos : 0 < C := by positivity
  refine ⟨C, hCpos, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN : 0 < Real.log (N : ℝ) := invLog_pos_of_ge_two hN
  let S := Finset.Icc 2 (N - 1)
  let Slo := S.filter fun k ↦ k ≤ Nat.sqrt N
  let Shi := S.filter fun k ↦ ¬ k ≤ Nat.sqrt N
  have hsplit : ∑ k ∈ S, (Real.log (k : ℝ))⁻¹ ^ m =
      (∑ k ∈ Slo, (Real.log (k : ℝ))⁻¹ ^ m) + ∑ k ∈ Shi, (Real.log (k : ℝ))⁻¹ ^ m :=
    (Finset.sum_filter_add_sum_filter_not S (fun k ↦ k ≤ Nat.sqrt N) _).symm
  have hlo : ∑ k ∈ Slo, (Real.log (k : ℝ))⁻¹ ^ m ≤
      ((2 * (m : ℝ)) ^ m) * (Real.log 2)⁻¹ ^ m * (N : ℝ) / Real.log (N : ℝ) ^ m := by
    have hterm : ∀ k ∈ Slo, (Real.log (k : ℝ))⁻¹ ^ m ≤ (Real.log 2)⁻¹ ^ m := fun k hk ↦ by
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hle : Real.log 2 ≤ Real.log (k : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hk2)
      exact pow_le_pow_left₀ (by positivity)
        (inv_anti₀ hlog2 hle) m
    have hcard : (Slo.card : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hsub : Slo ⊆ Finset.Icc 1 (Nat.sqrt N) := fun k hk ↦ by
        have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
        have h2 := (Finset.mem_filter.mp hk).2
        exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
      have hcle : Slo.card ≤ Nat.sqrt N := by
        calc Slo.card ≤ (Finset.Icc 1 (Nat.sqrt N)).card := Finset.card_le_card hsub
          _ = Nat.sqrt N := by rw [Nat.card_Icc]; omega
      have hsq : ((Nat.sqrt N : ℝ)) ^ 2 ≤ (N : ℝ) := by
        rw [sq]; exact_mod_cast Nat.sqrt_le N
      calc (Slo.card : ℝ) ≤ (Nat.sqrt N : ℝ) := Nat.cast_le.mpr hcle
        _ ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le hsq
        _ = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hpow := log_pow_le_const_mul_rpow hm hN1
    have hmul : (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) ^ m ≤
        ((2 * (m : ℝ)) ^ m) * (N : ℝ) := by
      calc (N : ℝ) ^ (1 / 2 : ℝ) * Real.log (N : ℝ) ^ m
          ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (((2 * (m : ℝ)) ^ m) * (N : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
        _ = ((2 * (m : ℝ)) ^ m) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = ((2 * (m : ℝ)) ^ m) * (N : ℝ) := by
            rw [← Real.rpow_add hNpos]; norm_num
    have hdiv : (N : ℝ) ^ (1 / 2 : ℝ) ≤ ((2 * (m : ℝ)) ^ m) * (N : ℝ) / Real.log (N : ℝ) ^ m := by
      rw [le_div_iff₀ (pow_pos hlogN m)]
      exact hmul
    calc ∑ k ∈ Slo, (Real.log (k : ℝ))⁻¹ ^ m
        ≤ ∑ _k ∈ Slo, (Real.log 2)⁻¹ ^ m := Finset.sum_le_sum hterm
      _ = (Slo.card : ℝ) * (Real.log 2)⁻¹ ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log 2)⁻¹ ^ m := by gcongr
      _ ≤ (((2 * (m : ℝ)) ^ m) * (N : ℝ) / Real.log (N : ℝ) ^ m) * (Real.log 2)⁻¹ ^ m := by gcongr
      _ = _ := by ring
  have hhi : ∑ k ∈ Shi, (Real.log (k : ℝ))⁻¹ ^ m ≤
      (2 : ℝ) ^ m * (N : ℝ) / Real.log (N : ℝ) ^ m := by
    have hterm : ∀ k ∈ Shi, (Real.log (k : ℝ))⁻¹ ^ m ≤ (2 / Real.log (N : ℝ)) ^ m := fun k hk ↦ by
      have hkgt : Nat.sqrt N < k := lt_of_not_ge (Finset.mem_filter.mp hk).2
      have hk_sq : (N : ℝ) < (k : ℝ) ^ 2 := by
        have hlt : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
        have hle : Nat.sqrt N + 1 ≤ k := hkgt
        have hlt2 : N < k * k := lt_of_lt_of_le hlt (Nat.mul_le_mul hle hle)
        rw [sq]; exact_mod_cast hlt2
      have hsqrt_le : Real.sqrt (N : ℝ) ≤ (k : ℝ) :=
        (Real.sqrt_le_left (Nat.cast_nonneg k)).mpr hk_sq.le
      have hlog_ge : Real.log (N : ℝ) / 2 ≤ Real.log (k : ℝ) := by
        calc Real.log (N : ℝ) / 2 = Real.log (Real.sqrt (N : ℝ)) := by
              rw [Real.log_sqrt hNpos.le]
          _ ≤ Real.log (k : ℝ) := Real.log_le_log (Real.sqrt_pos.mpr hNpos) hsqrt_le
      have hinv : (Real.log (k : ℝ))⁻¹ ≤ 2 / Real.log (N : ℝ) := by
        calc (Real.log (k : ℝ))⁻¹ ≤ (Real.log (N : ℝ) / 2)⁻¹ :=
              inv_anti₀ (by positivity) hlog_ge
          _ = 2 / Real.log (N : ℝ) := by rw [inv_div]
      exact pow_le_pow_left₀ (by positivity) hinv m
    have hcard : (Shi.card : ℝ) ≤ (N : ℝ) := by
      have hle : Shi.card ≤ N := by
        calc Shi.card ≤ S.card := Finset.card_filter_le _ _
          _ ≤ N := by rw [Nat.card_Icc]; omega
      exact_mod_cast hle
    calc ∑ k ∈ Shi, (Real.log (k : ℝ))⁻¹ ^ m
        ≤ ∑ _k ∈ Shi, (2 / Real.log (N : ℝ)) ^ m := Finset.sum_le_sum hterm
      _ = (Shi.card : ℝ) * (2 / Real.log (N : ℝ)) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (2 / Real.log (N : ℝ)) ^ m := by gcongr
      _ = (2 : ℝ) ^ m * (N : ℝ) / Real.log (N : ℝ) ^ m := by rw [div_pow]; ring
  rw [hsplit]
  calc _ ≤ ((2 * (m : ℝ)) ^ m) * (Real.log 2)⁻¹ ^ m * (N : ℝ) / Real.log (N : ℝ) ^ m +
          (2 : ℝ) ^ m * (N : ℝ) / Real.log (N : ℝ) ^ m := add_le_add hlo hhi
    _ = C * (N : ℝ) / Real.log (N : ℝ) ^ m := by dsimp only [C]; ring

private lemma eLpNorm_tsum_le_count {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) (f : ℕ → α → ℝ≥0∞) :
    eLpNorm (fun x ↦ ∑' n : ℕ, f n x) p Measure.count ≤
      ∑' n : ℕ, eLpNorm (f n) p Measure.count := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  set pr : ℝ := p.toReal
  have hpr : 0 < pr := ENNReal.toReal_pos hp0 hpt
  have hpart : ∀ K : ℕ,
      eLpNorm (fun x ↦ ∑ n ∈ Finset.range K, f n x) p Measure.count ≤
        ∑ n ∈ Finset.range K, eLpNorm (f n) p Measure.count := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      have hfun : (fun x ↦ ∑ n ∈ Finset.range (K + 1), f n x) =
          (fun x ↦ ∑ n ∈ Finset.range K, f n x) + f K := by
        ext x; simp [Finset.sum_range_succ]
      rw [hfun, Finset.sum_range_succ]
      exact (eLpNorm_add_le hp).trans (add_le_add ih le_rfl)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
    (measurable_of_countable _).aestronglyMeasurable]
  have hrpow_sup : ∀ x : α, ‖∑' n : ℕ, f n x‖ₑ ^ pr =
      ⨆ K : ℕ, (∑ n ∈ Finset.range K, f n x) ^ pr := fun x ↦ by
    rw [eNorm_eq_self, ENNReal.tsum_eq_iSup_nat]
    apply le_antisymm
    · set R := ⨆ K : ℕ, (∑ n ∈ Finset.range K, f n x) ^ pr
      have h1 : (⨆ K : ℕ, ∑ n ∈ Finset.range K, f n x) ≤ R ^ (1 / pr) := by
        refine iSup_le fun K ↦ ?_
        calc ∑ n ∈ Finset.range K, f n x
            = ((∑ n ∈ Finset.range K, f n x) ^ pr) ^ (1 / pr) := by
              rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]
          _ ≤ R ^ (1 / pr) := ENNReal.rpow_le_rpow
              (le_iSup (fun K' ↦ (∑ n ∈ Finset.range K', f n x) ^ pr) K) (by positivity)
      calc _ ≤ (R ^ (1 / pr)) ^ pr := ENNReal.rpow_le_rpow h1 hpr.le
        _ = R := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one]
    · exact iSup_le fun K ↦ ENNReal.rpow_le_rpow
        (le_iSup (fun K' ↦ ∑ n ∈ Finset.range K', f n x) K) hpr.le
  rw [lintegral_congr hrpow_sup,
    lintegral_iSup (f := fun K x ↦ (∑ n ∈ Finset.range K, f n x) ^ pr)
      (fun K ↦ measurable_of_countable _)
      (fun K₁ K₂ h x ↦ ENNReal.rpow_le_rpow
        (Finset.sum_le_sum_of_subset (Finset.range_mono h)) hpr.le)]
  have hmono_iSup : (⨆ K : ℕ, ∫⁻ x, (∑ n ∈ Finset.range K, f n x) ^ pr ∂Measure.count) ^
      (1 / pr) ≤ ∑' n : ℕ, eLpNorm (f n) p Measure.count := by
    suffices h : ⨆ K : ℕ, ∫⁻ x, (∑ n ∈ Finset.range K, f n x) ^ pr ∂Measure.count ≤
        (∑' n : ℕ, eLpNorm (f n) p Measure.count) ^ pr by
      calc _ ≤ ((∑' n : ℕ, eLpNorm (f n) p Measure.count) ^ pr) ^ (1 / pr) :=
            ENNReal.rpow_le_rpow h (by positivity)
        _ = _ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]
    refine iSup_le fun K ↦ ?_
    have hK := (hpart K).trans (sum_le_tsum (Finset.range K))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable] at hK
    simp only [eNorm_eq_self] at hK
    have hpow := ENNReal.rpow_le_rpow hK hpr.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one] at hpow
    exact hpow
  exact hmono_iSup

theorem eLpNorm_shift_count {d : ℕ} (v : Fin d → ℤ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (g : (Fin d → ℤ) → ℂ) :
    eLpNorm (fun m ↦ g (m + v)) p Measure.count = eLpNorm g p Measure.count := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable,
    lintegral_count, lintegral_count]
  congr 1
  exact (Equiv.addRight v).tsum_eq fun m ↦ ‖g m‖ₑ ^ p.toReal

theorem eLpNorm_const_mul_count {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    eLpNorm (fun x ↦ c * f x) p Measure.count = c * eLpNorm f p Measure.count := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable]
  simp_rw [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hpr.le]
  rw [lintegral_const_mul _ (measurable_of_countable _),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / p.toReal),
    ← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]

/-! ### 2. Prime-Power Error Reduction (`vonMangoldtLatticeAvg` → `primeLogLatticeAvg`) -/

/-- Proper prime-power weight $\Lambda(n)\mathbf{1}_{n\text{ not prime}}$. -/
noncomputable def ppWeight (n : ℕ) : ℝ :=
  if Nat.Prime n then 0 else ArithmeticFunction.vonMangoldt n

@[simp] theorem ppWeight_apply (n : ℕ) :
    ppWeight n = if Nat.Prime n then 0 else ArithmeticFunction.vonMangoldt n := rfl

theorem ppWeight_nonneg (n : ℕ) : 0 ≤ ppWeight n := by
  unfold ppWeight; split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

/-- Partial sum $\sum_{n=1}^N \Lambda(n)\mathbf{1}_{n\text{ not prime}}$ of proper prime powers. -/
noncomputable def ppSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ppWeight n

@[simp] theorem ppSum_apply (N : ℕ) : ppSum N = ∑ n ∈ Finset.Icc 1 N, ppWeight n := rfl

theorem ppSum_nonneg (N : ℕ) : 0 ≤ ppSum N :=
  Finset.sum_nonneg fun n _ ↦ ppWeight_nonneg n

theorem ppSum_le_four_mul_rpow (N : ℕ) (hN : 1 ≤ N) :
    ppSum N ≤ 4 * (N : ℝ) ^ (3 / 4 : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let T : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦ ppWeight n ≠ 0
  let S : Finset (Σ _ : ℕ, ℕ) :=
    ((Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime).sigma fun p ↦ Finset.Icc 2 (Nat.log p N)
  let φ : ℕ → Σ _ : ℕ, ℕ := fun n ↦ ⟨n.minFac, Nat.log n.minFac n⟩
  have hT_prop : ∀ n ∈ T, φ n ∈ S ∧ (φ n).1 ^ (φ n).2 = n ∧ ppWeight n = Real.log (φ n).1 := by
    intro n hn
    have hmem := (Finset.mem_filter.mp hn).1
    have hne : ppWeight n ≠ 0 := (Finset.mem_filter.mp hn).2
    have hnotp : ¬ Nat.Prime n := fun hp ↦ hne (by simp [ppWeight, hp])
    have hvne : ArithmeticFunction.vonMangoldt n ≠ 0 := fun h ↦ hne (by simp [ppWeight, hnotp, h])
    have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hvne
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hkpos, hpk⟩ := hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hpk
      exact hnotp (hpk ▸ hp)
    have hmf : n.minFac = p := by
      have hn1 : n ≠ 1 := by
        have hlt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        omega
      have hmf_p : Nat.Prime n.minFac := Nat.minFac_prime hn1
      have hdiv_pk : n.minFac ∣ p ^ k := hpk.symm ▸ Nat.minFac_dvd n
      have hdiv : n.minFac ∣ p := hmf_p.dvd_of_dvd_pow hdiv_pk
      exact (hp.eq_one_or_self_of_dvd _ hdiv).resolve_left hmf_p.ne_one
    have hlogk : Nat.log p n = k := by
      rw [← hpk, Nat.log_pow hp.one_lt k]
    have hnN : n ≤ N := (Finset.mem_Icc.mp hmem).2
    have hp_sq : p * p ≤ N := by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ = n := hpk
        _ ≤ N := hnN
    have hp_sqrt : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hp_sq
    have hk_log : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt (hpk.symm ▸ hnN)
    refine ⟨?_, ?_, ?_⟩
    · simp only [S, φ, hmf, hlogk, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨hp.two_le, hp_sqrt⟩, hp⟩, hk2, hk_log⟩
    · simp only [φ, hmf, hlogk, hpk]
    · simp only [ppWeight, hnotp, ↓reduceIte, φ, hmf]
      rw [← hpk, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hinj : Set.InjOn φ (T : Set ℕ) := fun a ha b hb hab ↦ by
    have ha' := (hT_prop a ha).2.1
    have hb' := (hT_prop b hb).2.1
    rw [← ha', ← hb', hab]
  have hsum_le : ppSum N ≤ ∑ x ∈ S, Real.log (x.1 : ℝ) := by
    have hfilt : ppSum N = ∑ n ∈ T, ppWeight n := by
      unfold ppSum
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun n _ ↦ by split_ifs with h <;> simp_all
    rw [hfilt]
    calc ∑ n ∈ T, ppWeight n
        = ∑ n ∈ T, Real.log ((φ n).1 : ℝ) := Finset.sum_congr rfl fun n hn ↦ (hT_prop n hn).2.2
      _ = ∑ x ∈ T.image φ, Real.log (x.1 : ℝ) :=
          (Finset.sum_image (f := fun x : Σ _ : ℕ, ℕ ↦ Real.log (x.1 : ℝ))
            fun a ha b hb h ↦ hinj ha hb h).symm
      _ ≤ ∑ x ∈ S, Real.log (x.1 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) (fun x hx _ ↦ ?_)
          · rw [Finset.mem_image] at hx; obtain ⟨n, hn, rfl⟩ := hx; exact (hT_prop n hn).1
          · have h2 : 2 ≤ x.1 :=
              (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).1).1
            exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x.1))
  have hS_le : ∑ x ∈ S, Real.log (x.1 : ℝ) ≤ (Nat.sqrt N : ℝ) * Real.log (N : ℝ) := by
    rw [Finset.sum_sigma]
    have hinner : ∀ p ∈ (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime,
        ∑ _k ∈ Finset.Icc 2 (Nat.log p N), Real.log (p : ℝ) ≤ Real.log (N : ℝ) := fun p hp ↦ by
      have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.Icc 2 (Nat.log p N)).card : ℝ) ≤ (Nat.log p N : ℝ) := by
        exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 2 (Nat.log p N)).card ≤ _)
      have hpow_le : (p : ℝ) ^ Nat.log p N ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self p (by omega : N ≠ 0)
      have hlog_p_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      calc ((Finset.Icc 2 (Nat.log p N)).card : ℝ) * Real.log (p : ℝ)
          ≤ (Nat.log p N : ℝ) * Real.log (p : ℝ) := by gcongr
        _ = Real.log ((p : ℝ) ^ Nat.log p N) := (Real.log_pow _ _).symm
        _ ≤ Real.log (N : ℝ) :=
            Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp_prime.pos) _) hpow_le
    have hcard_p : (((Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime).card : ℝ) ≤
        (Nat.sqrt N : ℝ) := by
      have hle : ((Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime).card ≤ Nat.sqrt N := by
        calc _ ≤ (Finset.Icc 2 (Nat.sqrt N)).card := Finset.card_filter_le _ _
          _ ≤ Nat.sqrt N := by rw [Nat.card_Icc]; omega
      exact_mod_cast hle
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    calc ∑ p ∈ (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime,
            ∑ _k ∈ Finset.Icc 2 (Nat.log p N), Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime, Real.log (N : ℝ) :=
          Finset.sum_le_sum hinner
      _ = (((Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime).card : ℝ) * Real.log (N : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.sqrt N : ℝ) * Real.log (N : ℝ) := by gcongr
  have hsqrt_le : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le N)
  have hlog_le : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    simpa [one_div, inv_inv] using log_le_inv_mul_rpow (α := (4 : ℝ)⁻¹) (by norm_num) hNpos
  calc ppSum N ≤ (Nat.sqrt N : ℝ) * Real.log (N : ℝ) := hsum_le.trans hS_le
    _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (4 * (N : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
    _ = 4 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ = 4 * (N : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num

private lemma summable_ppSum_div_mul :
    Summable fun N : ℕ ↦ ppSum N / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) := by
  have hbase : Summable fun N : ℕ ↦ (4 : ℝ) * ((N : ℝ) ^ (5 / 4 : ℝ))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)).mul_left 4
  refine Summable.of_nonneg_of_le (fun N ↦ by have := ppSum_nonneg N; positivity) (fun N ↦ ?_) hbase
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ppSum]
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hle := ppSum_le_four_mul_rpow N hN
    have hden : (N : ℝ) ^ (2 : ℝ) ≤ (N : ℝ) * ((N + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_two, sq]; push_cast; nlinarith
    calc ppSum N / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))
        ≤ (4 * (N : ℝ) ^ (3 / 4 : ℝ)) / ((N : ℝ) ^ (2 : ℝ)) :=
          div_le_div₀ (by positivity) hle (by positivity) hden
      _ = 4 * ((N : ℝ) ^ (3 / 4 : ℝ) / (N : ℝ) ^ (2 : ℝ)) := by ring
      _ = 4 * ((N : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
          rw [← Real.rpow_sub hNpos, show (3 / 4 : ℝ) - 2 = -(5 / 4 : ℝ) by norm_num,
            Real.rpow_neg hNpos.le]

private lemma summable_ppWeight_div :
    Summable fun N : ℕ ↦ ppWeight (N + 1) / ((N + 1 : ℕ) : ℝ) := by
  let B : ℝ := 4 + ∑' m : ℕ, ppSum m / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))
  refine summable_of_sum_range_le (c := B)
    (fun N ↦ by have := ppWeight_nonneg (N + 1); positivity) fun K ↦ ?_
  have habel : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, ppWeight (n + 1) / ((n + 1 : ℕ) : ℝ) =
        (if M = 0 then 0 else ppSum M / (M : ℝ)) +
          ∑ n ∈ Finset.range (M - 1), ppSum (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp [ppSum, ppWeight, ArithmeticFunction.vonMangoldt_apply_one]
      · rw [Finset.sum_range_succ, ih]
        have hMne : M ≠ 0 := by omega
        have hM1ne : M + 1 ≠ 0 := by omega
        have hsub : M + 1 - 1 = M := by omega
        have hsub' : M = (M - 1) + 1 := by omega
        have hpp_succ : ppSum (M + 1) = ppSum M + ppWeight (M + 1) := by
          unfold ppSum
          have heq : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [heq, Finset.sum_insert (by simp), add_comm]
        simp only [hMne, hM1ne, ↓reduceIte, hsub]
        conv_rhs => rw [hsub', Finset.sum_range_succ, ← hsub']
        rw [show (M - 1) + 2 = M + 1 by omega, hpp_succ]
        have hMpos : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMne
        have hM1pos : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM1ne
        push_cast at hM1pos ⊢
        field_simp [hMpos, hM1pos]
        ring
  rw [habel K]
  have h1 : (if K = 0 then 0 else ppSum K / (K : ℝ)) ≤ 4 := by
    split_ifs with hK
    · norm_num
    · have hKpos : 1 ≤ K := by omega
      have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hKpos
      calc ppSum K / (K : ℝ)
          ≤ (4 * (K : ℝ) ^ (3 / 4 : ℝ)) / (K : ℝ) := by
            gcongr; exact ppSum_le_four_mul_rpow K hKpos
        _ ≤ (4 * (K : ℝ)) / (K : ℝ) := by
            gcongr
            calc (K : ℝ) ^ (3 / 4 : ℝ) ≤ (K : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
              _ = (K : ℝ) := Real.rpow_one _
        _ = 4 := by field_simp [hKR.ne']
  have h2 : ∑ n ∈ Finset.range (K - 1),
        ppSum (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) ≤
      ∑' m : ℕ, ppSum m / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
    have heq : ∑ n ∈ Finset.range (K - 1),
          ppSum (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) =
        ∑ m ∈ (Finset.range (K - 1)).image (· + 1), ppSum m / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    rw [heq]
    exact summable_ppSum_div_mul.sum_le_tsum _ fun m _ ↦ by
      have := ppSum_nonneg m; positivity
  linarith

/-- Log-weighted prime polynomial lattice average on $\mathbb{Z}^d$. -/
noncomputable def primeLogLatticeAvg (d N : ℕ) (g : (Fin d → ℤ) → ℂ)
    (m : Fin d → ℤ) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime,
    (Real.log (q : ℝ) : ℂ) * g (m + polyVec d q)

@[simp] theorem primeLogLatticeAvg_apply (d N : ℕ) (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    primeLogLatticeAvg d N g m =
      ((N : ℂ)⁻¹) * ∑ q ∈ (Finset.Icc 2 N).filter Nat.Prime,
        (Real.log (q : ℝ) : ℂ) * g (m + polyVec d q) := rfl

/-- Proper prime-power error lattice average `vonMangoldtLatticeAvg - primeLogLatticeAvg`. -/
noncomputable def primePowErrAvg (d N : ℕ) (g : (Fin d → ℤ) → ℂ)
    (m : Fin d → ℤ) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, (ppWeight n : ℂ) * g (m + polyVec d n)

@[simp] theorem primePowErrAvg_apply (d N : ℕ) (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    primePowErrAvg d N g m =
      ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, (ppWeight n : ℂ) * g (m + polyVec d n) := rfl

theorem vonMangoldtLatticeAvg_eq_add (d N : ℕ) (g : (Fin d → ℤ) → ℂ) (m : Fin d → ℤ) :
    vonMangoldtLatticeAvg d N g m = primeLogLatticeAvg d N g m + primePowErrAvg d N g m := by
  classical
  simp only [vonMangoldtLatticeAvg_apply, primeLogLatticeAvg, primePowErrAvg, ← mul_add]
  congr 1
  have hsub : (Finset.Icc 2 N).filter Nat.Prime = (Finset.Icc 1 N).filter Nat.Prime := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨h2, hN⟩, hp⟩ ↦ ⟨⟨by omega, hN⟩, hp⟩,
      fun ⟨⟨_, hN⟩, hp⟩ ↦ ⟨⟨hp.two_le, hN⟩, hp⟩⟩
  rw [hsub, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hp : Nat.Prime n
  · simp [ppWeight, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [ppWeight, hp]

theorem exists_eLpNorm_rVariation_one_primePowErrAvg_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ⊤) (d : ℕ) :
    ∃ C : ℝ≥0, ∀ g : (Fin d → ℤ) → ℂ,
      eLpNorm (rVariationFunctional {N : ℕ | 2 ≤ N} 1 (fun N ↦ primePowErrAvg d N g))
        p Measure.count ≤ (C : ℝ≥0∞) * eLpNorm g p Measure.count := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  let a : ℕ → ℝ := fun N ↦
    ppWeight (N + 1) / ((N + 1 : ℕ) : ℝ) + ppSum N / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))
  have ha_nn : ∀ N, 0 ≤ a N := fun N ↦ by
    have := ppWeight_nonneg (N + 1); have := ppSum_nonneg N; positivity
  have ha_sum : Summable a := summable_ppWeight_div.add summable_ppSum_div_mul
  let Cval : ℝ := ∑' N : ℕ, a N
  have hCval_nn : 0 ≤ Cval := tsum_nonneg ha_nn
  refine ⟨⟨Cval, hCval_nn⟩, fun g ↦ ?_⟩
  have hstep : ∀ N : ℕ, 2 ≤ N →
      eLpNorm (fun m ↦ ENNReal.ofReal ‖primePowErrAvg d (N + 1) g m -
          primePowErrAvg d N g m‖) p Measure.count ≤
        ENNReal.ofReal (a N) * eLpNorm g p Measure.count := fun N hN ↦ by
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN10 : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hptw : ∀ m : Fin d → ℤ,
        ENNReal.ofReal ‖primePowErrAvg d (N + 1) g m - primePowErrAvg d N g m‖ ≤
          ENNReal.ofReal (ppWeight (N + 1) / ((N + 1 : ℕ) : ℝ)) *
              ‖g (m + polyVec d (N + 1))‖ₑ +
            ∑ n ∈ Finset.Icc 1 N,
              ENNReal.ofReal (ppWeight n / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) *
                ‖g (m + polyVec d n)‖ₑ := fun m ↦ by
      have hdiff_eq : primePowErrAvg d (N + 1) g m - primePowErrAvg d N g m =
          (((N + 1 : ℕ) : ℂ)⁻¹ * (ppWeight (N + 1) : ℂ)) * g (m + polyVec d (N + 1)) -
            (((N : ℂ) * ((N + 1 : ℕ) : ℂ))⁻¹) *
              ∑ n ∈ Finset.Icc 1 N, (ppWeight n : ℂ) * g (m + polyVec d n) := by
        unfold primePowErrAvg
        have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hinv : ((N + 1 : ℕ) : ℂ)⁻¹ - (N : ℂ)⁻¹ = -((N : ℂ) * ((N + 1 : ℕ) : ℂ))⁻¹ := by
          push_cast at hN10 ⊢; field_simp [hN0, hN10]; ring
        calc ((N + 1 : ℕ) : ℂ)⁻¹ * ((ppWeight (N + 1) : ℂ) * g (m + polyVec d (N + 1)) +
              ∑ n ∈ Finset.Icc 1 N, (ppWeight n : ℂ) * g (m + polyVec d n)) -
              (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (ppWeight n : ℂ) * g (m + polyVec d n)
            = (((N + 1 : ℕ) : ℂ)⁻¹ * (ppWeight (N + 1) : ℂ)) * g (m + polyVec d (N + 1)) +
                (((N + 1 : ℕ) : ℂ)⁻¹ - (N : ℂ)⁻¹) *
                  ∑ n ∈ Finset.Icc 1 N, (ppWeight n : ℂ) * g (m + polyVec d n) := by ring
          _ = _ := by rw [hinv]; ring
      have hnorm_le : ‖primePowErrAvg d (N + 1) g m - primePowErrAvg d N g m‖ ≤
          (ppWeight (N + 1) / ((N + 1 : ℕ) : ℝ)) * ‖g (m + polyVec d (N + 1))‖ +
            ∑ n ∈ Finset.Icc 1 N,
              (ppWeight n / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) * ‖g (m + polyVec d n)‖ := by
        rw [hdiff_eq]
        have h1 : ‖(((N + 1 : ℕ) : ℂ)⁻¹ * (ppWeight (N + 1) : ℂ)) *
              g (m + polyVec d (N + 1))‖ =
            (ppWeight (N + 1) / ((N + 1 : ℕ) : ℝ)) * ‖g (m + polyVec d (N + 1))‖ := by
          rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
            Real.norm_of_nonneg (ppWeight_nonneg _), inv_mul_eq_div]
        have h2 : ‖(((N : ℂ) * ((N + 1 : ℕ) : ℂ))⁻¹) *
              ∑ n ∈ Finset.Icc 1 N, (ppWeight n : ℂ) * g (m + polyVec d n)‖ ≤
            ∑ n ∈ Finset.Icc 1 N,
              (ppWeight n / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) * ‖g (m + polyVec d n)‖ := by
          rw [norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
          calc (((N : ℝ) * ((N + 1 : ℕ) : ℝ))⁻¹) *
                ‖∑ n ∈ Finset.Icc 1 N, (ppWeight n : ℂ) * g (m + polyVec d n)‖
              ≤ (((N : ℝ) * ((N + 1 : ℕ) : ℝ))⁻¹) *
                  ∑ n ∈ Finset.Icc 1 N, ‖(ppWeight n : ℂ) * g (m + polyVec d n)‖ := by
                gcongr; exact norm_sum_le _ _
            _ = ∑ n ∈ Finset.Icc 1 N,
                  (ppWeight n / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) * ‖g (m + polyVec d n)‖ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ ↦ ?_
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ppWeight_nonneg _)]
                ring
        exact (norm_sub_le _ _).trans (add_le_add h1.le h2)
      calc ENNReal.ofReal ‖primePowErrAvg d (N + 1) g m - primePowErrAvg d N g m‖
          ≤ ENNReal.ofReal ((ppWeight (N + 1) / ((N + 1 : ℕ) : ℝ)) *
              ‖g (m + polyVec d (N + 1))‖ +
            ∑ n ∈ Finset.Icc 1 N,
              (ppWeight n / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) * ‖g (m + polyVec d n)‖) :=
            ENNReal.ofReal_le_ofReal hnorm_le
        _ = ENNReal.ofReal (ppWeight (N + 1) / ((N + 1 : ℕ) : ℝ)) *
              ‖g (m + polyVec d (N + 1))‖ₑ +
            ∑ n ∈ Finset.Icc 1 N,
              ENNReal.ofReal (ppWeight n / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) *
                ‖g (m + polyVec d n)‖ₑ := by
            rw [ENNReal.ofReal_add (by have := ppWeight_nonneg (N + 1); positivity)
              (Finset.sum_nonneg fun n _ ↦ by have := ppWeight_nonneg n; positivity),
              ENNReal.ofReal_mul (by have := ppWeight_nonneg (N + 1); positivity),
              ofReal_norm, ENNReal.ofReal_sum_of_nonneg
                (fun n _ ↦ by have := ppWeight_nonneg n; positivity)]
            congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [ENNReal.ofReal_mul (by have := ppWeight_nonneg n; positivity), ofReal_norm]
    have hsum_lp : eLpNorm (fun m ↦ ∑ n ∈ Finset.Icc 1 N,
          ENNReal.ofReal (ppWeight n / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) *
            ‖g (m + polyVec d n)‖ₑ) p Measure.count ≤
        ENNReal.ofReal (ppSum N / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) * eLpNorm g p Measure.count := by
      have hfin : ∀ s : Finset ℕ,
          eLpNorm (fun m ↦ ∑ n ∈ s,
            ENNReal.ofReal (ppWeight n / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) *
              ‖g (m + polyVec d n)‖ₑ) p Measure.count ≤
          (∑ n ∈ s, ENNReal.ofReal (ppWeight n / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)))) *
            eLpNorm g p Measure.count := fun s ↦ by
        classical
        refine Finset.induction_on s (by simp) fun n s hn ih ↦ ?_
        have hfun : (fun m ↦ ∑ k ∈ insert n s,
              ENNReal.ofReal (ppWeight k / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) *
                ‖g (m + polyVec d k)‖ₑ) =
            (fun m ↦ ENNReal.ofReal (ppWeight n / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) *
              ‖g (m + polyVec d n)‖ₑ) +
            (fun m ↦ ∑ k ∈ s, ENNReal.ofReal (ppWeight k / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) *
              ‖g (m + polyVec d k)‖ₑ) := by
          ext m; simp [Finset.sum_insert hn]
        rw [hfun, Finset.sum_insert hn, add_mul]
        refine (eLpNorm_add_le hp).trans (add_le_add ?_ ih)
        rw [eLpNorm_const_mul_count hp0 hpt,
          eLpNorm_eNorm (f := fun m ↦ g (m + polyVec d n)),
          eLpNorm_shift_count (polyVec d n) hp0 hpt]
        exact (measurable_of_countable _).aestronglyMeasurable
      refine (hfin (Finset.Icc 1 N)).trans ?_
      have heq_sum : ∑ n ∈ Finset.Icc 1 N,
            ENNReal.ofReal (ppWeight n / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) =
          ENNReal.ofReal (ppSum N / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ by have := ppWeight_nonneg n; positivity),
          ← Finset.sum_div, ppSum]
      rw [heq_sum]
    have hfirst : eLpNorm (fun m ↦ ENNReal.ofReal (ppWeight (N + 1) / ((N + 1 : ℕ) : ℝ)) *
          ‖g (m + polyVec d (N + 1))‖ₑ) p Measure.count =
        ENNReal.ofReal (ppWeight (N + 1) / ((N + 1 : ℕ) : ℝ)) * eLpNorm g p Measure.count := by
      rw [eLpNorm_const_mul_count hp0 hpt,
        eLpNorm_eNorm (f := fun m ↦ g (m + polyVec d (N + 1))),
        eLpNorm_shift_count (polyVec d (N + 1)) hp0 hpt]
      exact (measurable_of_countable _).aestronglyMeasurable
    have htri : eLpNorm (fun m ↦ ENNReal.ofReal ‖primePowErrAvg d (N + 1) g m -
          primePowErrAvg d N g m‖) p Measure.count ≤
        eLpNorm (fun m ↦ ENNReal.ofReal (ppWeight (N + 1) / ((N + 1 : ℕ) : ℝ)) *
            ‖g (m + polyVec d (N + 1))‖ₑ) p Measure.count +
          eLpNorm (fun m ↦ ∑ n ∈ Finset.Icc 1 N,
            ENNReal.ofReal (ppWeight n / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) *
              ‖g (m + polyVec d n)‖ₑ) p Measure.count := by
      refine (eLpNorm_mono_eNorm (g := (fun m ↦ ENNReal.ofReal
          (ppWeight (N + 1) / ((N + 1 : ℕ) : ℝ)) * ‖g (m + polyVec d (N + 1))‖ₑ) +
          (fun m ↦ ∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal
            (ppWeight n / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) * ‖g (m + polyVec d n)‖ₑ))
        (measurable_of_countable _).aestronglyMeasurable
        fun m ↦ by simpa only [eNorm_eq_self, Pi.add_apply] using hptw m).trans ?_
      exact eLpNorm_add_le hp
    calc _ ≤ ENNReal.ofReal (ppWeight (N + 1) / ((N + 1 : ℕ) : ℝ)) * eLpNorm g p Measure.count +
            ENNReal.ofReal (ppSum N / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) *
              eLpNorm g p Measure.count := htri.trans (add_le_add hfirst.le hsum_lp)
      _ = ENNReal.ofReal (a N) * eLpNorm g p Measure.count := by
          rw [← add_mul, ← ENNReal.ofReal_add (by have := ppWeight_nonneg (N + 1); positivity)
            (by have := ppSum_nonneg N; positivity)]
  have hpt_v1 : ∀ m : Fin d → ℤ,
      rVariationFunctional {N : ℕ | 2 ≤ N} 1 (fun N ↦ primePowErrAvg d N g) m ≤
        ∑' N : ℕ, if 2 ≤ N then ENNReal.ofReal
          ‖primePowErrAvg d (N + 1) g m - primePowErrAvg d N g m‖ else 0 := fun m ↦ by
    rw [rVariationFunctional_apply]
    exact rVariationSeminorm_one_ge_le_tsum_succ 2 (fun N ↦ primePowErrAvg d N g m)
  calc eLpNorm (rVariationFunctional {N : ℕ | 2 ≤ N} 1 (fun N ↦ primePowErrAvg d N g))
        p Measure.count
      ≤ eLpNorm (fun m ↦ ∑' N : ℕ, if 2 ≤ N then ENNReal.ofReal
          ‖primePowErrAvg d (N + 1) g m - primePowErrAvg d N g m‖ else 0) p Measure.count :=
        eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable
          fun m ↦ by simpa only [eNorm_eq_self] using hpt_v1 m
    _ ≤ ∑' N : ℕ, eLpNorm (fun m ↦ if 2 ≤ N then ENNReal.ofReal
          ‖primePowErrAvg d (N + 1) g m - primePowErrAvg d N g m‖ else 0) p Measure.count :=
        eLpNorm_tsum_le_count hp hpt _
    _ ≤ ∑' N : ℕ, ENNReal.ofReal (a N) * eLpNorm g p Measure.count := by
        refine tsum_le_tsum fun N ↦ ?_
        by_cases hN : 2 ≤ N
        · simpa only [hN, ↓reduceIte] using hstep N hN
        · simp [hN]
    _ = (∑' N : ℕ, ENNReal.ofReal (a N)) * eLpNorm g p Measure.count := ENNReal.tsum_mul_right
    _ = ((NNReal.mk Cval hCval_nn : ℝ≥0) : ℝ≥0∞) * eLpNorm g p Measure.count := by
        rw [← ENNReal.ofReal_tsum_of_nonneg ha_nn ha_sum, ENNReal.ofReal_eq_coe_nnreal hCval_nn]


end MeasureTheory.PrimeReduction
