module

public import PaperLib.NumberTheory.BhargavaFactorial.EulerKronecker
public import PaperLib.NumberTheory.BhargavaFactorial.PrimeError
public import PaperLib.NumberTheory.BhargavaFactorial.VandermondeEnergy

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Lamoureux's Number-Field Stirling Formula and Optimal Vandermonde Energy Asymptotics

This module proves unconditionally (under standard Lean axioms) Lamoureux's two-term Stirling
formula for the norm of the Pólya--Ostrowski factorial ideal of a number field $K$:
\[
  \log \mathrm{Nm}_{K/\mathbb{Q}}([n]!_{\mathcal{O}_K})
  = n \log n + (\gamma - \gamma_K - 1) n + o_K(n),
\]
together with the Byszewski--Frączyk--Szumowicz asymptotic for the Vandermonde energy ideal
$\mathcal{E}(T)$ of $n$-optimal subsets $T \subset \mathcal{O}_K$ ($\lvert T \rvert = n + 1$):
\[
  \log \mathrm{Nm}_{K/\mathbb{Q}}(\mathcal{E}(T))
  = n^2 \log n - \left(\frac{3}{2} + \gamma_K - \gamma\right) n^2 + o_K(n^2).
\]

## Main declarations

- `NumberField.hasIntegral_primePsi_sub_id_div_sq`,
  `NumberField.integral_Ioi_primePsi_sub_id_div_sq`: integrability of
  $(\psi_K(u) - u) / u^2$ on $(1, \infty)$ and its exact Abel--Mellin evaluation
  $\int_1^\infty \frac{\psi_K(u) - u}{u^2}\,\mathrm{d}u = -\gamma_K - 1$.
- `NumberField.isLittleO_log_absNorm_bhargavaFactorial_univ`: Lamoureux's two-term Stirling
  formula $\log \mathrm{Nm}([n]!_{\mathcal{O}_K}) - (n \log n + (\gamma - \gamma_K - 1)n) = o_K(n)$.
- `NumberField.isLittleO_log_absNorm_vandermondeEnergy_optimal`: the Barnes-level Stirling
  formula $\log \mathrm{Nm}(\mathcal{E}(T)) - (n^2 \log n - (\frac{3}{2} + \gamma_K - \gamma)n^2) =
  o_K(n^2)$ for any sequence of $n$-optimal subsets $T_n \subset \mathcal{O}_K$ of size $n + 1$.
-/

public noncomputable section

open Asymptotics Complex Filter IsDedekindDomain MeasureTheory NumberField Set TauCeti
open scoped BigOperators nonZeroDivisors NumberField Topology

namespace NumberField

section MellinIntegral

private lemma integrableOn_Ioi_two_inv_mul_log_sq :
    IntegrableOn (fun u : ℝ ↦ 1 / (u * Real.log u ^ 2)) (Set.Ioi 2) := by
  have hderiv : ∀ u ∈ Set.Ici (2 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -(1 / Real.log x)) (1 / (u * Real.log u ^ 2)) u := by
    intro u hu
    have hu2 : (2 : ℝ) ≤ u := hu
    have hu0 : u ≠ 0 := by linarith
    have hlog0 : Real.log u ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hder : -(-u⁻¹ / Real.log u ^ 2) = 1 / (u * Real.log u ^ 2) := by
      rw [neg_div, neg_neg, one_div, mul_inv, div_eq_mul_inv, mul_comm (u⁻¹)]
    convert (((Real.hasDerivAt_log hu0).inv hlog0).neg).congr_deriv hder using 1
    ext x; simp [one_div]
  have hlim : Tendsto (fun x : ℝ ↦ -(1 / Real.log x)) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop Real.tendsto_log_atTop).neg
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun u (hu : u ∈ Set.Ioi 2) ↦ div_nonneg zero_le_one
      (mul_nonneg (by linarith [show (2 : ℝ) ≤ u from hu.le]) (sq_nonneg _))) hlim

/-- Integrability of `u ↦ (ψ_K(u) - u) / u ^ 2` on `Set.Ioi 1`. -/
theorem hasIntegral_primePsi_sub_id_div_sq (K : Type*) [Field K] [NumberField K] :
    IntegrableOn (fun u : ℝ ↦ (TauCeti.primePsi K Set.univ u - u) / u ^ 2) (Set.Ioi 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_primePsi_sub_le_div_log_sq K
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (TauCeti.primePsi K Set.univ u - u) / u ^ 2)
      (volume.restrict (Set.Ioi 1)) := by
    refine (((TauCeti.primePsi_mono (K := K) Set.univ).measurable.sub measurable_id).div
      (measurable_id.pow_const 2)).aestronglyMeasurable
  have hsplit : Set.Ioi (1 : ℝ) = Set.Ioc 1 2 ∪ Set.Ioi 2 :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · refine ⟨hmeas.mono_set Set.Ioc_subset_Ioi_self, ?_⟩
    have hbound : ∀ᵐ u ∂volume.restrict (Set.Ioc (1 : ℝ) 2),
        ‖(TauCeti.primePsi K Set.univ u - u) / u ^ 2‖ₑ ≤
          ENNReal.ofReal (TauCeti.primePsi K Set.univ 2 + 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu_pos : (0 : ℝ) < u := by linarith [hu.1]
      rw [Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos (sq_pos_of_pos hu_pos)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle2 : TauCeti.primePsi K Set.univ u ≤ TauCeti.primePsi K Set.univ 2 :=
        TauCeti.primePsi_mono (K := K) Set.univ hu.2
      have hnn : 0 ≤ TauCeti.primePsi K Set.univ u :=
        TauCeti.primePsi_nonneg (K := K) Set.univ u
      have hnum : |TauCeti.primePsi K Set.univ u - u| ≤ TauCeti.primePsi K Set.univ 2 + 2 :=
        abs_le.mpr ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
      have hden : (1 : ℝ) ≤ u ^ 2 := by nlinarith [hu.1]
      have hconst_nn : 0 ≤ TauCeti.primePsi K Set.univ 2 + 2 := by
        linarith [TauCeti.primePsi_nonneg (K := K) Set.univ 2]
      calc |TauCeti.primePsi K Set.univ u - u| / u ^ 2
          ≤ (TauCeti.primePsi K Set.univ 2 + 2) / u ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg u)
        _ ≤ (TauCeti.primePsi K Set.univ 2 + 2) / 1 :=
            div_le_div_of_nonneg_left hconst_nn zero_lt_one hden
        _ = TauCeti.primePsi K Set.univ 2 + 2 := div_one _
    calc ∫⁻ u in Set.Ioc (1 : ℝ) 2, ‖(TauCeti.primePsi K Set.univ u - u) / u ^ 2‖ₑ
        ≤ ∫⁻ _ in Set.Ioc (1 : ℝ) 2, ENNReal.ofReal (TauCeti.primePsi K Set.univ 2 + 2) :=
          MeasureTheory.lintegral_mono_ae hbound
      _ = ENNReal.ofReal (TauCeti.primePsi K Set.univ 2 + 2) * volume (Set.Ioc (1 : ℝ) 2) :=
          MeasureTheory.setLIntegral_const _ _
      _ < ⊤ := by
          rw [Real.volume_Ioc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · refine Integrable.mono' (integrableOn_Ioi_two_inv_mul_log_sq.const_mul C)
      (hmeas.mono_set (Set.Ioi_subset_Ioi (by norm_num))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 2 < u)
    have hu_pos : 0 < u := zero_lt_two.trans hu
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hu_pos)]
    have h1 := hbd u hu.le
    calc |TauCeti.primePsi K Set.univ u - u| / u ^ 2
        ≤ (C * u / Real.log u ^ 2) / u ^ 2 := div_le_div_of_nonneg_right h1 (sq_nonneg u)
      _ = C * (1 / (u * Real.log u ^ 2)) := by
          field_simp [hu_pos.ne']

private lemma integral_Ioi_rpow_neg_id {σ : ℝ} (hσ : 1 < σ) :
    ∫ u in Set.Ioi (1 : ℝ), u ^ (-σ) = 1 / (σ - 1) := by
  have h2 := integral_Ioi_rpow_of_lt (by linarith : -σ < -1) zero_lt_one
  rw [h2, Real.one_rpow, show -σ + 1 = -(σ - 1) by ring, neg_div_neg_eq]

private lemma integral_Ioi_primePsi_div_rpow (K : Type*) [Field K] [NumberField K]
    {σ : ℝ} (hσ : 1 < σ) :
    ∫ u in Set.Ioi (1 : ℝ), TauCeti.primePsi K Set.univ u * u ^ (-(σ + 1)) =
      (1 / σ) * (-deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ)).re := by
  have hterm_int : ∀ n : ℕ, 1 ≤ n →
      ∫ u in Set.Ioi (1 : ℝ),
        (TauCeti.primeVonMangoldtCoeff K Set.univ n *
          Set.indicator (Set.Ici (n : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) u) * u ^ (-(σ + 1)) =
      (1 / σ) * (TauCeti.primeVonMangoldtCoeff K Set.univ n * (n : ℝ) ^ (-σ)) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    by_cases hn_eq1 : n = 1
    · subst hn_eq1
      have hψ1 : TauCeti.primeVonMangoldtCoeff K Set.univ 1 = 0 := by simp
      simp [hψ1]
    · have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
      have hinter2 : Set.Ici (n : ℝ) ∩ Set.Ioi (1 : ℝ) = Set.Ici (n : ℝ) :=
        Set.inter_eq_left.mpr (Set.Ici_subset_Ioi.mpr (by linarith))
      have hint_rpow : ∫ u in Set.Ioi (1 : ℝ),
          Set.indicator (Set.Ici (n : ℝ)) (fun x : ℝ ↦ x ^ (-(σ + 1))) u =
          (n : ℝ) ^ (-σ) / σ := by
        rw [MeasureTheory.integral_indicator measurableSet_Ici,
          MeasureTheory.Measure.restrict_restrict measurableSet_Ici, hinter2,
          MeasureTheory.integral_Ici_eq_integral_Ioi]
        have h := integral_Ioi_rpow_of_lt (by linarith : -(σ + 1) < -1) hn0
        rw [h, show -(σ + 1) + 1 = -σ by ring]
        field_simp [show σ ≠ 0 by linarith]
      have hcongr : (fun u : ℝ ↦
          (TauCeti.primeVonMangoldtCoeff K Set.univ n *
            Set.indicator (Set.Ici (n : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) u) * u ^ (-(σ + 1))) =
          fun u : ℝ ↦ TauCeti.primeVonMangoldtCoeff K Set.univ n *
            Set.indicator (Set.Ici (n : ℝ)) (fun x : ℝ ↦ x ^ (-(σ + 1))) u := by
        ext u; by_cases hu : u ∈ Set.Ici (n : ℝ) <;> simp [hu]
      rw [hcongr, MeasureTheory.integral_const_mul, hint_rpow]
      ring
  have hsumΛ := TauCeti.LSeriesHasSum_primeVonMangoldtCoeff_univ (K := K) (s := (σ : ℂ))
    (by simpa using hσ)
  have hsum_real : HasSum
      (fun n : ℕ ↦ TauCeti.primeVonMangoldtCoeff K Set.univ n * (n : ℝ) ^ (-σ))
      (-deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ)).re := by
    have hre := (Complex.continuous_re.tendsto _).comp hsumΛ.tendsto_sum_nat
    refine hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ mul_nonneg
      (TauCeti.primeVonMangoldtCoeff_nonneg _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)) _ |>.mpr ?_
    refine hre.congr fun N ↦ ?_
    simp only [Function.comp_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp
    · rw [LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast n,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div, Complex.ofReal_re,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  have hψ_tsum : ∀ u : ℝ, 1 ≤ u →
      TauCeti.primePsi K Set.univ u =
        ∑' n : ℕ, TauCeti.primeVonMangoldtCoeff K Set.univ n *
          Set.indicator (Set.Ici (n : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) u := by
    intro u hu
    rw [TauCeti.primePsi_eq_sum_range, tsum_eq_sum (s := Finset.range (⌊u⌋₊ + 1)) fun n hn ↦ ?_]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hle : (n : ℝ) ≤ u := (Nat.le_floor_iff (by linarith)).mp
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      simp [hle]
    · simp only [Finset.mem_range, not_lt] at hn
      have hgt : u < (n : ℝ) := (Nat.floor_lt (by linarith)).mp (Nat.lt_of_succ_le hn)
      simp [not_le.mpr hgt]
  have hcongr_int :
      ∫ u in Set.Ioi (1 : ℝ), TauCeti.primePsi K Set.univ u * u ^ (-(σ + 1)) =
      ∫ u in Set.Ioi (1 : ℝ), ∑' n : ℕ,
        (TauCeti.primeVonMangoldtCoeff K Set.univ n *
          Set.indicator (Set.Ici (n : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) u) * u ^ (-(σ + 1)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
    rw [hψ_tsum u hu.le, ← tsum_mul_right]
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun u : ℝ ↦ (TauCeti.primeVonMangoldtCoeff K Set.univ n *
        Set.indicator (Set.Ici (n : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) u) * u ^ (-(σ + 1)))
      (volume.restrict (Set.Ioi 1)) := fun n ↦
    (((measurable_const.mul (measurable_const.indicator measurableSet_Ici)).mul
      (measurable_id.pow_const _)).aestronglyMeasurable)
  have hf_nonneg : ∀ n : ℕ, 0 ≤ᵐ[volume.restrict (Set.Ioi 1)]
      fun u : ℝ ↦ (TauCeti.primeVonMangoldtCoeff K Set.univ n *
        Set.indicator (Set.Ici (n : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) u) * u ^ (-(σ + 1)) := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    exact mul_nonneg (mul_nonneg (TauCeti.primeVonMangoldtCoeff_nonneg _ _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u)) (Real.rpow_nonneg (by linarith) _)
  have htot : HasSum (fun n : ℕ ↦
      ∫ u in Set.Ioi (1 : ℝ),
        (TauCeti.primeVonMangoldtCoeff K Set.univ n *
          Set.indicator (Set.Ici (n : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) u) * u ^ (-(σ + 1)))
      ((1 / σ) * (-deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ)).re) := by
    refine (hsum_real.mul_left (1 / σ)).congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact hterm_int n (Nat.pos_of_ne_zero hn)
  have hf_int : ∀ n : ℕ, IntegrableOn
      (fun u : ℝ ↦ (TauCeti.primeVonMangoldtCoeff K Set.univ n *
        Set.indicator (Set.Ici (n : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) u) * u ^ (-(σ + 1)))
      (Set.Ioi 1) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · by_cases hn1 : n = 1
      · subst hn1; simp
      · have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
        have hinter2 : Set.Ioi (1 : ℝ) ∩ Set.Ici (n : ℝ) = Set.Ici (n : ℝ) :=
          Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr (by linarith))
        have hae_ici : Set.Ici (n : ℝ) =ᵐ[volume] Set.Ioi (n : ℝ) :=
          MeasureTheory.ae_eq_set.mpr
            ⟨by rw [Set.Ici_sdiff_Ioi, Set.Icc_self]; exact MeasureTheory.measure_singleton _,
             by rw [Set.sdiff_eq_empty.mpr Set.Ioi_subset_Ici_self]; simp⟩
        have h_ici : IntegrableOn (fun x : ℝ ↦ x ^ (-(σ + 1))) (Set.Ici (n : ℝ)) :=
          (integrableOn_Ioi_rpow_of_lt (by linarith : -(σ + 1) < -1)
            (by linarith : (0 : ℝ) < (n : ℝ))).congr_set_ae hae_ici
        have h_ind : IntegrableOn
            (Set.indicator (Set.Ici (n : ℝ)) (fun x : ℝ ↦ x ^ (-(σ + 1)))) (Set.Ioi (1 : ℝ)) :=
          (MeasureTheory.integrableOn_indicator_iff
            measurableSet_Ici.nullMeasurableSet).mpr (by rw [Set.inter_comm, hinter2]; exact h_ici)
        have hcongr_n : (fun u : ℝ ↦
            (TauCeti.primeVonMangoldtCoeff K Set.univ n *
              Set.indicator (Set.Ici (n : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) u) * u ^ (-(σ + 1))) =
            fun u : ℝ ↦ TauCeti.primeVonMangoldtCoeff K Set.univ n *
              Set.indicator (Set.Ici (n : ℝ)) (fun x : ℝ ↦ x ^ (-(σ + 1))) u := by
          ext u; by_cases hu : u ∈ Set.Ici (n : ℝ) <;> simp [hu]
        rw [hcongr_n]
        exact h_ind.const_mul _
  have htsum_eq := MeasureTheory.integral_tsum hf_meas
    (by
      have h_enorm : (fun n : ℕ ↦ ∫⁻ u in Set.Ioi (1 : ℝ),
          ‖(TauCeti.primeVonMangoldtCoeff K Set.univ n *
            Set.indicator (Set.Ici (n : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) u) * u ^ (-(σ + 1))‖ₑ) =
          fun n : ℕ ↦ ENNReal.ofReal (∫ u in Set.Ioi (1 : ℝ),
            (TauCeti.primeVonMangoldtCoeff K Set.univ n *
              Set.indicator (Set.Ici (n : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) u) * u ^ (-(σ + 1))) := by
        ext n
        have h_ae :
            (fun u : ℝ ↦
              ‖(TauCeti.primeVonMangoldtCoeff K Set.univ n *
                Set.indicator (Set.Ici (n : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) u) *
                u ^ (-(σ + 1))‖ₑ) =ᵐ[volume.restrict (Set.Ioi 1)]
            fun u : ℝ ↦
              ENNReal.ofReal
                ((TauCeti.primeVonMangoldtCoeff K Set.univ n *
                  Set.indicator (Set.Ici (n : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) u) *
                  u ^ (-(σ + 1))) := by
          filter_upwards [hf_nonneg n] with u hu
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hu]
        rw [MeasureTheory.lintegral_congr_ae h_ae,
          ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hf_int n) (hf_nonneg n)]
      rw [h_enorm]
      exact ENNReal.tsum_coe_ne_top_iff_summable.mpr htot.summable.toNNReal)
  rw [hcongr_int, htsum_eq, htot.tsum_eq]

/-- **Exact Abel--Mellin integral of `(ψ_K(u) - u) / u ^ 2`**:
$\int_1^\infty \frac{\psi_K(u) - u}{u^2}\,\mathrm{d}u = -\gamma_K - 1$. -/
theorem integral_Ioi_primePsi_sub_id_div_sq (K : Type*) [Field K] [NumberField K] :
    ∫ u in Set.Ioi (1 : ℝ), (TauCeti.primePsi K Set.univ u - u) / u ^ 2 =
      -eulerKroneckerConstant K - 1 := by
  have hint_dom := hasIntegral_primePsi_sub_id_div_sq K
  have hdom_lim : Tendsto
      (fun σ : ℝ ↦ ∫ u in Set.Ioi (1 : ℝ), (TauCeti.primePsi K Set.univ u - u) * u ^ (-(σ + 1)))
      (𝓝[>] (1 : ℝ))
      (𝓝 (∫ u in Set.Ioi (1 : ℝ), (TauCeti.primePsi K Set.univ u - u) / u ^ 2)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ |(TauCeti.primePsi K Set.univ u - u) / u ^ 2|) ?_ ?_ hint_dom.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with σ _
      exact (((TauCeti.primePsi_mono (K := K) Set.univ).measurable.sub measurable_id).mul
        (measurable_id.pow_const _)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      have hu0 : 0 < u := zero_lt_one.trans hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _),
        abs_div, abs_of_pos (sq_pos_of_pos hu0), div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [← Real.rpow_natCast u 2, ← Real.rpow_neg hu0.le, Nat.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le hu.le (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      have hu0 : 0 < u := zero_lt_one.trans hu
      have hlim_u : Tendsto (fun σ : ℝ ↦ (TauCeti.primePsi K Set.univ u - u) * u ^ (-(σ + 1)))
          (𝓝[>] (1 : ℝ)) (𝓝 ((TauCeti.primePsi K Set.univ u - u) * u ^ (-((1 : ℝ) + 1)))) :=
        tendsto_const_nhds.mul ((Real.continuousAt_const_rpow hu0.ne').tendsto.comp
          (continuous_id.add continuous_const |>.neg.continuousWithinAt))
      have heq_lim : (TauCeti.primePsi K Set.univ u - u) * u ^ (-((1 : ℝ) + 1)) =
          (TauCeti.primePsi K Set.univ u - u) / u ^ 2 := by
        rw [show -((1 : ℝ) + 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le,
          Real.rpow_natCast, div_eq_mul_inv]
      rwa [heq_lim] at hlim_u
  have hre1 : ∀ σ : ℝ, (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := fun σ ↦ by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
  have hformula : ∀ σ : ℝ, 1 < σ →
      ∫ u in Set.Ioi (1 : ℝ), (TauCeti.primePsi K Set.univ u - u) * u ^ (-(σ + 1)) =
      (1 / σ) * (-deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ) -
        1 / ((σ : ℂ) - 1)).re - 1 / σ := by
    intro σ hσ
    have hint1 : IntegrableOn (fun u : ℝ ↦ TauCeti.primePsi K Set.univ u * u ^ (-(σ + 1)))
        (Set.Ioi 1) := by
      have h1 : IntegrableOn (fun u : ℝ ↦ (TauCeti.primePsi K Set.univ u - u) * u ^ (-(σ + 1)))
          (Set.Ioi 1) := by
        refine hint_dom.norm.mono'
          ((((TauCeti.primePsi_mono (K := K) Set.univ).measurable.sub measurable_id).mul
            (measurable_id.pow_const _)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
        have hu0 : 0 < u := zero_lt_one.trans hu
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu0 _),
          abs_div, abs_of_pos (sq_pos_of_pos hu0), div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← Real.rpow_natCast u 2, ← Real.rpow_neg hu0.le, Nat.cast_ofNat]
        exact Real.rpow_le_rpow_of_exponent_le hu.le (by linarith)
      have h2 : IntegrableOn (fun u : ℝ ↦ u ^ (-σ)) (Set.Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) zero_lt_one
      refine (h1.add h2).congr_fun (fun u (hu : 1 < u) ↦ ?_) measurableSet_Ioi
      have hu0 : 0 < u := zero_lt_one.trans hu
      have hpow : u * u ^ (-(σ + 1)) = u ^ (-σ) := by
        calc u * u ^ (-(σ + 1)) = u ^ (1 : ℝ) * u ^ (-(σ + 1)) := by rw [Real.rpow_one]
          _ = u ^ (1 + -(σ + 1)) := (Real.rpow_add hu0 _ _).symm
          _ = u ^ (-σ) := by ring_nf
      rw [Pi.add_apply]
      linear_combination -hpow
    have hint2 : IntegrableOn (fun u : ℝ ↦ u ^ (-σ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) zero_lt_one
    have hsub_fn : Set.EqOn (fun u : ℝ ↦ (TauCeti.primePsi K Set.univ u - u) * u ^ (-(σ + 1)))
        (fun u : ℝ ↦ TauCeti.primePsi K Set.univ u * u ^ (-(σ + 1)) - u ^ (-σ)) (Set.Ioi 1) := by
      intro u (hu : 1 < u)
      have hu0 : 0 < u := zero_lt_one.trans hu
      have hpow : u * u ^ (-(σ + 1)) = u ^ (-σ) := by
        calc u * u ^ (-(σ + 1)) = u ^ (1 : ℝ) * u ^ (-(σ + 1)) := by rw [Real.rpow_one]
          _ = u ^ (1 + -(σ + 1)) := (Real.rpow_add hu0 _ _).symm
          _ = u ^ (-σ) := by ring_nf
      linear_combination -hpow
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hsub_fn,
      MeasureTheory.integral_sub hint1 hint2, integral_Ioi_primePsi_div_rpow K hσ,
      integral_Ioi_rpow_neg_id hσ, Complex.sub_re, hre1 σ]
    field_simp [show σ ≠ 0 by linarith, show σ - 1 ≠ 0 by linarith]
    ring
  have hlim_rhs : Tendsto
      (fun σ : ℝ ↦
        (1 / σ) * (-deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ) -
          1 / ((σ : ℂ) - 1)).re - 1 / σ)
      (𝓝[>] (1 : ℝ)) (𝓝 (-eulerKroneckerConstant K - 1)) := by
    have h1 := tendsto_neg_logDeriv_dedekindZeta_sub K
    have hreal_maps : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[{s : ℂ | 1 < s.re}] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨Complex.continuous_ofReal.continuousWithinAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
      simpa using hσ
    have h2 : Tendsto
        (fun σ : ℝ ↦ (-deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ) -
          1 / ((σ : ℂ) - 1)).re)
        (𝓝[>] (1 : ℝ)) (𝓝 (-eulerKroneckerConstant K)) := by
      have h2' := (Complex.continuous_re.tendsto _).comp (h1.comp hreal_maps)
      change Tendsto
        (fun σ : ℝ ↦ (-deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ) -
          1 / ((σ : ℂ) - 1)).re)
        (𝓝[>] (1 : ℝ)) (𝓝 (-eulerKroneckerConstant K)) at h2'
      exact h2'
    have hinv : Tendsto (fun σ : ℝ ↦ 1 / σ) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      have hinv' : Tendsto (fun σ : ℝ ↦ σ⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 ((1 : ℝ)⁻¹)) :=
        (continuousAt_id.inv₀ one_ne_zero).continuousWithinAt
      simpa [one_div] using hinv'
    simpa using (hinv.mul h2).sub hinv
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      ∫ u in Set.Ioi (1 : ℝ), (TauCeti.primePsi K Set.univ u - u) * u ^ (-(σ + 1)) =
      (1 / σ) * (-deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ) -
        1 / ((σ : ℂ) - 1)).re - 1 / σ := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    exact hformula σ hσ
  exact tendsto_nhds_unique (hdom_lim.congr' hev) hlim_rhs

end MellinIntegral

section LamoureuxStirling

private lemma riemann_sum_primePsi_sub_integral_tendsto (K : Type*) [Field K] [NumberField K] :
    Tendsto
      (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 n, (TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) -
          (n : ℝ) / (k : ℝ))) / (n : ℝ) -
        ∫ u in Set.Icc (1 : ℝ) (n : ℝ), (TauCeti.primePsi K Set.univ u - u) / u ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨C_ψ, hC_ψ, hpsi_ub⟩ : ∃ C > (0 : ℝ), ∀ x : ℝ, 1 ≤ x →
      TauCeti.primePsi K Set.univ x ≤ C * x := by
    obtain ⟨C₁, hC₁, hbd⟩ := exists_abs_primePsi_sub_le_div_log_sq K
    have hpsi2 : 0 ≤ TauCeti.primePsi K Set.univ 2 := TauCeti.primePsi_nonneg _ _
    refine ⟨TauCeti.primePsi K Set.univ 2 + C₁ / Real.log 2 ^ 2 + 1, by positivity, fun x hx ↦ ?_⟩
    by_cases hx2 : 2 ≤ x
    · have hlog2 : 0 < Real.log 2 ^ 2 := sq_pos_of_pos (Real.log_pos (by norm_num))
      have h1 := (abs_sub_le_iff.mp (hbd x hx2)).1
      have hdiv : C₁ * x / Real.log x ^ 2 ≤ (C₁ / Real.log 2 ^ 2) * x := by
        calc C₁ * x / Real.log x ^ 2 = (C₁ / Real.log x ^ 2) * x := by ring
          _ ≤ (C₁ / Real.log 2 ^ 2) * x :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left hC₁.le hlog2
                (pow_le_pow_left₀ (Real.log_pos (by norm_num)).le
                  (Real.log_le_log (by norm_num) hx2) 2))
              (by linarith)
      have hnn : 0 ≤ TauCeti.primePsi K Set.univ 2 * x :=
        mul_nonneg hpsi2 (by linarith)
      nlinarith
    · push Not at hx2
      have hle2 : TauCeti.primePsi K Set.univ x ≤ TauCeti.primePsi K Set.univ 2 :=
        TauCeti.primePsi_mono _ hx2.le
      have hlog2 : 0 < Real.log 2 ^ 2 := sq_pos_of_pos (Real.log_pos (by norm_num))
      have hnn : 0 ≤ (C₁ / Real.log 2 ^ 2 + 1) * x := by positivity
      nlinarith [TauCeti.primePsi_nonneg (K := K) Set.univ x]
  have hpit : Tendsto (fun x : ℝ ↦ (TauCeti.primePsi K Set.univ x - x) / x) atTop (𝓝 0) := by
    have hbig := isBigO_primePsi_sub_id_div_log_sq K
    obtain ⟨C₂, hC₂⟩ := hbig.bound
    have hlog : Tendsto (fun x : ℝ ↦ 1 / Real.log x ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_log_atTop)
    refine squeeze_zero_norm' ?_ (by simpa using hlog.const_mul C₂)
    filter_upwards [hC₂, eventually_gt_atTop (1 : ℝ)] with x hbx hx1
    have hlog_pos : 0 < Real.log x ^ 2 := sq_pos_of_pos (Real.log_pos hx1)
    rw [Real.norm_eq_abs] at hbx ⊢
    rw [abs_div, abs_of_pos (by linarith : 0 < x)]
    rw [Real.norm_of_nonneg (div_nonneg (by linarith) hlog_pos.le)] at hbx
    calc |TauCeti.primePsi K Set.univ x - x| / x
        ≤ (C₂ * (x / Real.log x ^ 2)) / x := div_le_div_of_nonneg_right hbx (by linarith)
      _ = C₂ * (1 / Real.log x ^ 2) := by
          field_simp [show x ≠ 0 by linarith]
      _ = C₂ * (Real.log x ^ 2)⁻¹ := by rw [one_div]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((2 * C_ψ + 4) / ε + 2)
  have hK₀_ge2 : 2 ≤ K₀ := by
    have : (2 : ℝ) ≤ (K₀ : ℝ) := by linarith [show (0 : ℝ) < (2 * C_ψ + 4) / ε by positivity]
    exact Nat.cast_le.mp this
  have hfin_lim : Tendsto
      (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 (K₀ - 1),
          ((TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) - (n : ℝ) / (k : ℝ)) / (n : ℝ) -
            (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
              (TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t)) / (n : ℝ))))
      atTop (𝓝 0) := by
    have hterm_lim : ∀ k ∈ Finset.Icc 1 (K₀ - 1), Tendsto
        (fun n : ℕ ↦
          (TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) - (n : ℝ) / (k : ℝ)) / (n : ℝ) -
            (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
              (TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t)) / (n : ℝ))
        atTop (𝓝 0) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : Tendsto (fun n : ℕ ↦
          (TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) - (n : ℝ) / (k : ℝ)) / (n : ℝ))
          atTop (𝓝 0) := by
        have hcomp := hpit.comp ((tendsto_natCast_atTop_atTop).atTop_div_const hk_pos)
        simpa using (hcomp.div_const (k : ℝ)).congr' (by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
          dsimp only [Function.comp_apply]
          field_simp [hn0, hk_pos.ne'])
      have h2 : Tendsto (fun n : ℕ ↦
          (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
            (TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t)) / (n : ℝ))
          atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop] at hpit ⊢
        intro δ hδ
        obtain ⟨X₀, hX₀⟩ := hpit (δ / ((k + 1 : ℕ) : ℝ)) (by positivity)
        obtain ⟨N₁, hN₁⟩ := exists_nat_ge (max (X₀ * ((k + 1 : ℕ) : ℝ)) 1)
        refine ⟨N₁, fun n hn ↦ ?_⟩
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := (le_max_right _ _).trans (hN₁.trans (Nat.cast_le.mpr hn))
        have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
        have hmon_int : IntervalIntegrable
            (fun t : ℝ ↦ TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t) volume
            (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
          refine (AntitoneOn.intervalIntegrable ?_).sub (ContinuousOn.intervalIntegrable ?_)
          · intro t₁ ht₁ t₂ ht₂ ht₁₂
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)] at ht₁ ht₂
            have hinv_le : 1 / t₂ ≤ 1 / t₁ := one_div_le_one_div_of_le (by linarith [ht₁.1]) ht₁₂
            have hdiv_le : (n : ℝ) / t₂ ≤ (n : ℝ) / t₁ := by
              simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_le hn_pos.le
            exact TauCeti.primePsi_mono _ hdiv_le
          · refine continuousOn_const.div continuousOn_id fun t ht ↦ ?_
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)] at ht
            linarith [ht.1]
        have hbound : ‖∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
            (TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t)‖ ≤
            (δ / ((k + 1 : ℕ) : ℝ) * (n : ℝ)) * |((k + 1 : ℕ) : ℝ) - (k : ℝ)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
          rw [Set.uIoc_of_le (by exact_mod_cast Nat.le_succ k)] at ht
          have ht_pos : 0 < t := by linarith [ht.1]
          have ht_ge1 : (1 : ℝ) ≤ t := by
            linarith [show (1 : ℝ) ≤ (k : ℝ) from Nat.one_le_cast.mpr hk1, ht.1]
          have hnt_ge : X₀ ≤ (n : ℝ) / t := by
            rw [le_div_iff₀ ht_pos]
            by_cases hX₀0 : 0 ≤ X₀
            · calc X₀ * t ≤ X₀ * ((k + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left ht.2 hX₀0
                _ ≤ (n : ℝ) := (le_max_left _ _).trans (hN₁.trans (Nat.cast_le.mpr hn))
            · push Not at hX₀0
              nlinarith
          have h1 := hX₀ ((n : ℝ) / t) hnt_ge
          rw [Real.dist_eq, sub_zero, abs_div,
            abs_of_pos (div_pos hn_pos ht_pos), div_lt_iff₀ (div_pos hn_pos ht_pos)] at h1
          rw [Real.norm_eq_abs]
          have hdiv_le : (n : ℝ) / t ≤ (n : ℝ) := div_le_self hn_pos.le ht_ge1
          nlinarith [show 0 < δ / ((k + 1 : ℕ) : ℝ) by positivity]
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
        have hdiff1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
        rw [hdiff1, abs_one, mul_one] at hbound
        refine lt_of_le_of_lt hbound ?_
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        have hlt_k : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith [show 0 < δ * (n : ℝ) by positivity]
      simpa using h1.sub h2
    classical
    have hsum_lim : ∀ s : Finset ℕ,
        (∀ k ∈ s, Tendsto (fun n : ℕ ↦
          (TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) - (n : ℝ) / (k : ℝ)) / (n : ℝ) -
            (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
              (TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t)) / (n : ℝ))
          atTop (𝓝 0)) →
        Tendsto (fun n : ℕ ↦ ∑ k ∈ s,
          ((TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) - (n : ℝ) / (k : ℝ)) / (n : ℝ) -
            (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
              (TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t)) / (n : ℝ)))
          atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs
        simp only [Finset.sum_insert ha]
        simpa using (hs a (Finset.mem_insert_self a s)).add
          (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
    exact hsum_lim _ hterm_lim
  rw [Metric.tendsto_atTop] at hfin_lim
  obtain ⟨N₀, hN₀⟩ := hfin_lim (ε / 2) (half_pos hε)
  refine ⟨max N₀ (K₀ + 1), fun n hn ↦ ?_⟩
  have hn_N₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_K₀ : K₀ + 1 ≤ n := (le_max_right _ _).trans hn
  have hn1_nat : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcov : ∫ u in Set.Icc (1 : ℝ) (n : ℝ), (TauCeti.primePsi K Set.univ u - u) / u ^ 2 =
      (∫ t in (1 : ℝ)..(n : ℝ), (TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t)) /
        (n : ℝ) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (Nat.one_le_cast.mpr hn1_nat)]
    have h1n : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1_nat
    have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      (a := (1 : ℝ)) (b := (n : ℝ))
      (f := fun t : ℝ ↦ (n : ℝ) / t) (f' := fun t : ℝ ↦ -(n : ℝ) / t ^ 2)
      (g := fun u : ℝ ↦ (TauCeti.primePsi K Set.univ u - u) / u ^ 2)
      (continuousOn_const.div continuousOn_id fun t ht ↦ by
        rw [Set.uIcc_of_le h1n] at ht; linarith [ht.1])
      (fun t ht ↦ by
        rw [min_eq_left h1n, max_eq_right h1n] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hd : HasDerivAt (fun x : ℝ ↦ (n : ℝ) / x) (-(n : ℝ) * (1 / t ^ 2)) t := by
          simpa [div_eq_mul_inv] using ((hasDerivAt_id t).inv ht0).const_mul (n : ℝ)
        exact hd.congr_deriv (by ring))
      (fun t ht ↦ by
        rw [min_eq_left h1n, max_eq_right h1n] at ht
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t))
    rw [div_one, div_self hn_pos.ne'] at hcomp
    have hsub_eq :
        (∫ t in (1 : ℝ)..(n : ℝ),
          ((fun u : ℝ ↦ (TauCeti.primePsi K Set.univ u - u) / u ^ 2) ∘
            fun t : ℝ ↦ (n : ℝ) / t) t * (-(n : ℝ) / t ^ 2)) =
        -((∫ t in (1 : ℝ)..(n : ℝ),
          (TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t)) / (n : ℝ)) := by
      have hneg_int :
          (∫ t in (1 : ℝ)..(n : ℝ),
            ((fun u : ℝ ↦ (TauCeti.primePsi K Set.univ u - u) / u ^ 2) ∘
              fun t : ℝ ↦ (n : ℝ) / t) t * (-(n : ℝ) / t ^ 2)) =
          ∫ t in (1 : ℝ)..(n : ℝ),
            -((TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t) / (n : ℝ)) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le h1n] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        dsimp only [Function.comp_apply]
        field_simp [hn_pos.ne', ht0]
      rw [hneg_int, intervalIntegral.integral_neg, intervalIntegral.integral_div]
    rw [hsub_eq, intervalIntegral.integral_symm (a := (1 : ℝ)) (b := (n : ℝ))] at hcomp
    linarith
  rw [hcov]
  have hsum_split :
      (∑ k ∈ Finset.Icc 1 n, (TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) -
        (n : ℝ) / (k : ℝ))) / (n : ℝ) =
      (∑ k ∈ Finset.Icc 1 (K₀ - 1), (TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) -
        (n : ℝ) / (k : ℝ))) / (n : ℝ) +
      (∑ k ∈ Finset.Icc K₀ n, (TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) -
        (n : ℝ) / (k : ℝ))) / (n : ℝ) := by
    rw [← add_div, ← Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega)]
    congr 2
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hint_split :
      (∫ t in (1 : ℝ)..(n : ℝ), (TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t)) /
        (n : ℝ) =
      (∑ k ∈ Finset.Icc 1 (K₀ - 1),
        (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          (TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t)) / (n : ℝ)) +
      (∫ t in (K₀ : ℝ)..(n : ℝ), (TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t)) /
        (n : ℝ) := by
    have hmon_all : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ (n : ℝ) →
        IntervalIntegrable (fun t : ℝ ↦ TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t)
          volume a b := by
      intro a b ha hab _
      refine (AntitoneOn.intervalIntegrable ?_).sub (ContinuousOn.intervalIntegrable ?_)
      · intro t₁ ht₁ t₂ ht₂ ht₁₂
        rw [Set.uIcc_of_le hab] at ht₁ ht₂
        have hinv_le : 1 / t₂ ≤ 1 / t₁ := one_div_le_one_div_of_le (by linarith [ht₁.1]) ht₁₂
        have hdiv_le : (n : ℝ) / t₂ ≤ (n : ℝ) / t₁ := by
          simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_le hn_pos.le
        exact TauCeti.primePsi_mono _ hdiv_le
      · refine continuousOn_const.div continuousOn_id fun t ht ↦ ?_
        rw [Set.uIcc_of_le hab] at ht; linarith [ht.1]
    have htele : ∀ M : ℕ, 1 ≤ M → M ≤ n →
        (∑ k ∈ Finset.Icc 1 (M - 1),
          ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
            (TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t)) =
        ∫ t in (1 : ℝ)..(M : ℝ), (TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t) := by
      intro M hM1 hMn
      induction M with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le hM1 with h1 | hm1
        · have hm0 : m = 0 := by omega
          subst hm0; simp
        · have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel (by omega : 1 ≤ m)
          rw [Nat.add_sub_cancel]
          conv_lhs => rw [← hm_sub]
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m - 1 + 1), hm_sub,
            ih (by omega) (by omega),
            intervalIntegral.integral_add_adjacent_intervals
              (hmon_all 1 (m : ℝ) le_rfl (Nat.one_le_cast.mpr (by omega))
                (Nat.cast_le.mpr (by omega)))
              (hmon_all (m : ℝ) ((m + 1 : ℕ) : ℝ) (Nat.one_le_cast.mpr (by omega))
                (by exact_mod_cast Nat.le_succ m) (Nat.cast_le.mpr hMn))]
    rw [← Finset.sum_div, htele K₀ (by omega) (by omega), ← add_div,
      intervalIntegral.integral_add_adjacent_intervals
        (hmon_all 1 (K₀ : ℝ) le_rfl (Nat.one_le_cast.mpr (by omega)) (Nat.cast_le.mpr (by omega)))
        (hmon_all (K₀ : ℝ) (n : ℝ) (Nat.one_le_cast.mpr (by omega))
          (Nat.cast_le.mpr (by omega)) le_rfl)]
  have htail_bd :
      |(∑ k ∈ Finset.Icc K₀ n, (TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) -
          (n : ℝ) / (k : ℝ))) / (n : ℝ) -
        (∫ t in (K₀ : ℝ)..(n : ℝ), (TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t)) /
          (n : ℝ)| < ε / 2 := by
    have hanti_bounds : ∀ g : ℝ → ℝ, AntitoneOn g (Set.Icc (K₀ : ℝ) (n : ℝ)) →
        (∑ k ∈ Finset.Icc (K₀ + 1) n, g (k : ℝ) ≤ ∫ t in (K₀ : ℝ)..(n : ℝ), g t) ∧
        (∫ t in (K₀ : ℝ)..(n : ℝ), g t ≤ ∑ k ∈ Finset.Icc K₀ (n - 1), g (k : ℝ)) := by
      intro g hg
      have hint_g : ∀ m : ℕ, K₀ ≤ m → m < n →
          g ((m + 1 : ℕ) : ℝ) ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t ∧
          ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), g t ≤ g (m : ℝ) := by
        intro m hm1 hm2
        have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        have hdiff : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
        have hsub : Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Icc (K₀ : ℝ) (n : ℝ) := fun t ht ↦
          ⟨(Nat.cast_le.mpr hm1).trans ht.1, ht.2.trans (Nat.cast_le.mpr hm2)⟩
        have hsub_u : Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Icc (K₀ : ℝ) (n : ℝ) := by
          rw [Set.uIcc_of_le hle]; exact hsub
        have hgi : IntervalIntegrable g volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
          (hg.mono hsub_u).intervalIntegrable
        refine ⟨?_, ?_⟩
        · simpa [hdiff] using intervalIntegral.integral_mono_on hle intervalIntegrable_const hgi
            fun t ht ↦ hg (hsub ht) (hsub ⟨hle, le_rfl⟩) ht.2
        · simpa [hdiff] using intervalIntegral.integral_mono_on hle hgi intervalIntegrable_const
            fun t ht ↦ hg (hsub ⟨le_rfl, hle⟩) (hsub ht) ht.1
      have hind : ∀ M : ℕ, K₀ ≤ M → M ≤ n →
          (∑ k ∈ Finset.Icc (K₀ + 1) M, g (k : ℝ) ≤ ∫ t in (K₀ : ℝ)..(M : ℝ), g t) ∧
          (∫ t in (K₀ : ℝ)..(M : ℝ), g t ≤ ∑ k ∈ Finset.Icc K₀ (M - 1), g (k : ℝ)) := by
        intro M hM1 hMn
        induction M with
        | zero => omega
        | succ m ih =>
          rcases eq_or_lt_of_le hM1 with heq | hgt
          · have hm_eq : m + 1 = K₀ := heq.symm
            rw [hm_eq]
            simp [Finset.Icc_eq_empty (by omega : ¬ K₀ ≤ K₀ - 1)]
          · obtain ⟨ih1, ih2⟩ := ih (by omega) (by omega)
            obtain ⟨hs1, hs2⟩ := hint_g m (by omega) (by omega)
            have hgi1 : IntervalIntegrable g volume (K₀ : ℝ) (m : ℝ) :=
              (hg.mono fun t ht ↦ by
                rw [Set.uIcc_of_le (Nat.cast_le.mpr (by omega))] at ht
                exact ⟨ht.1, ht.2.trans (Nat.cast_le.mpr (by omega))⟩).intervalIntegrable
            have hgi2 : IntervalIntegrable g volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
              (hg.mono fun t ht ↦ by
                rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ m)] at ht
                exact ⟨(Nat.cast_le.mpr (by omega)).trans ht.1,
                  ht.2.trans (Nat.cast_le.mpr hMn)⟩).intervalIntegrable
            rw [← intervalIntegral.integral_add_adjacent_intervals hgi1 hgi2]
            have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel (by omega : 1 ≤ m)
            refine ⟨?_, ?_⟩
            · rw [Finset.sum_Icc_succ_top (by omega : K₀ + 1 ≤ m + 1)]
              linarith
            · rw [Nat.add_sub_cancel]
              conv_rhs => rw [← hm_sub]
              rw [Finset.sum_Icc_succ_top (by omega : K₀ ≤ m - 1 + 1), hm_sub]
              linarith
      exact hind n (by omega) le_rfl
    have hψ_anti : AntitoneOn (fun t : ℝ ↦ TauCeti.primePsi K Set.univ ((n : ℝ) / t))
        (Set.Icc (K₀ : ℝ) (n : ℝ)) := fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ by
      have hinv_le : 1 / t₂ ≤ 1 / t₁ :=
        one_div_le_one_div_of_le
          (by linarith [ht₁.1, show (2 : ℝ) ≤ (K₀ : ℝ) by exact_mod_cast hK₀_ge2]) ht₁₂
      have hdiv_le : (n : ℝ) / t₂ ≤ (n : ℝ) / t₁ := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_le hn_pos.le
      exact TauCeti.primePsi_mono _ hdiv_le
    have hid_anti : AntitoneOn (fun t : ℝ ↦ (n : ℝ) / t) (Set.Icc (K₀ : ℝ) (n : ℝ)) :=
      fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ by
        have hinv_le : 1 / t₂ ≤ 1 / t₁ :=
          one_div_le_one_div_of_le
            (by linarith [ht₁.1, show (2 : ℝ) ≤ (K₀ : ℝ) by exact_mod_cast hK₀_ge2]) ht₁₂
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_le hn_pos.le
    obtain ⟨hψ1, hψ2⟩ := hanti_bounds _ hψ_anti
    obtain ⟨hi1, hi2⟩ := hanti_bounds _ hid_anti
    have hψ_int : IntervalIntegrable (fun t : ℝ ↦ TauCeti.primePsi K Set.univ ((n : ℝ) / t))
        volume (K₀ : ℝ) (n : ℝ) :=
      (hψ_anti.mono (by rw [Set.uIcc_of_le (Nat.cast_le.mpr (by omega))])).intervalIntegrable
    have hi_int : IntervalIntegrable (fun t : ℝ ↦ (n : ℝ) / t) volume (K₀ : ℝ) (n : ℝ) :=
      (hid_anti.mono (by rw [Set.uIcc_of_le (Nat.cast_le.mpr (by omega))])).intervalIntegrable
    rw [Finset.sum_sub_distrib, intervalIntegral.integral_sub hψ_int hi_int]
    have hsum_ψ_split1 :
        ∑ k ∈ Finset.Icc K₀ n, TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) =
        TauCeti.primePsi K Set.univ ((n : ℝ) / (K₀ : ℝ)) +
          ∑ k ∈ Finset.Icc (K₀ + 1) n, TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) := by
      rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega), Finset.sum_insert (by simp)]
    have hsum_ψ_split2 :
        ∑ k ∈ Finset.Icc K₀ n, TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) =
        (∑ k ∈ Finset.Icc K₀ (n - 1), TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ))) +
          TauCeti.primePsi K Set.univ ((n : ℝ) / (n : ℝ)) := by
      have hsub_add : n - 1 + 1 = n := Nat.sub_add_cancel hn1_nat
      conv_lhs => rw [← hsub_add]
      rw [Finset.sum_Icc_succ_top (by omega : K₀ ≤ n - 1 + 1), hsub_add]
    have hsum_i_split1 :
        ∑ k ∈ Finset.Icc K₀ n, (n : ℝ) / (k : ℝ) =
        (n : ℝ) / (K₀ : ℝ) + ∑ k ∈ Finset.Icc (K₀ + 1) n, (n : ℝ) / (k : ℝ) := by
      rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega), Finset.sum_insert (by simp)]
    have hsum_i_split2 :
        ∑ k ∈ Finset.Icc K₀ n, (n : ℝ) / (k : ℝ) =
        (∑ k ∈ Finset.Icc K₀ (n - 1), (n : ℝ) / (k : ℝ)) + (n : ℝ) / (n : ℝ) := by
      have hsub_add : n - 1 + 1 = n := Nat.sub_add_cancel hn1_nat
      conv_lhs => rw [← hsub_add]
      rw [Finset.sum_Icc_succ_top (by omega : K₀ ≤ n - 1 + 1), hsub_add]
    have hψ_K₀_bd : TauCeti.primePsi K Set.univ ((n : ℝ) / (K₀ : ℝ)) ≤
        C_ψ * ((n : ℝ) / (K₀ : ℝ)) := by
      refine hpsi_ub _ ((le_div_iff₀ (by positivity)).mpr ?_)
      rw [one_mul]
      exact_mod_cast (by omega : K₀ ≤ n)
    have hψ_nn : 0 ≤ TauCeti.primePsi K Set.univ ((n : ℝ) / (n : ℝ)) :=
      TauCeti.primePsi_nonneg _ _
    have hdiff_abs :
        |(∑ k ∈ Finset.Icc K₀ n, TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) -
            ∑ k ∈ Finset.Icc K₀ n, (n : ℝ) / (k : ℝ)) -
          ((∫ t in (K₀ : ℝ)..(n : ℝ), TauCeti.primePsi K Set.univ ((n : ℝ) / t)) -
            ∫ t in (K₀ : ℝ)..(n : ℝ), (n : ℝ) / t)| ≤
        (C_ψ + 1) * ((n : ℝ) / (K₀ : ℝ)) := by
      rw [abs_le]
      refine ⟨by linarith [show (0 : ℝ) ≤ (n : ℝ) / (n : ℝ) by positivity,
          show (0 : ℝ) ≤ (n : ℝ) / (K₀ : ℝ) by positivity],
        by linarith [show (0 : ℝ) ≤ (n : ℝ) / (n : ℝ) by positivity,
          show (0 : ℝ) ≤ (n : ℝ) / (K₀ : ℝ) by positivity]⟩
    rw [← sub_div, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
    refine lt_of_le_of_lt hdiff_abs ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    have hK₀_gt : (2 * C_ψ + 4) / ε < (K₀ : ℝ) := by linarith
    have hK₀_mul : 2 * C_ψ + 4 < ε * (K₀ : ℝ) := by
      have := (div_lt_iff₀ hε).mp hK₀_gt
      linarith [show (K₀ : ℝ) * ε = ε * (K₀ : ℝ) by ring]
    nlinarith [show 0 < (n : ℝ) by exact hn_pos]
  have hfin_bd := hN₀ n hn_N₀
  rw [Real.dist_eq, sub_zero, Finset.sum_sub_distrib, ← Finset.sum_div] at hfin_bd
  rw [Real.dist_eq, sub_zero, hsum_split, hint_split]
  have hrearr :
      ((∑ k ∈ Finset.Icc 1 (K₀ - 1),
          (TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) - (n : ℝ) / (k : ℝ))) / (n : ℝ) +
        (∑ k ∈ Finset.Icc K₀ n,
          (TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) - (n : ℝ) / (k : ℝ))) / (n : ℝ)) -
      ((∑ k ∈ Finset.Icc 1 (K₀ - 1),
          (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
            (TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t)) / (n : ℝ)) +
        (∫ t in (K₀ : ℝ)..(n : ℝ),
          (TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t)) / (n : ℝ)) =
      ((∑ k ∈ Finset.Icc 1 (K₀ - 1),
          (TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) - (n : ℝ) / (k : ℝ))) / (n : ℝ) -
        ∑ k ∈ Finset.Icc 1 (K₀ - 1),
          (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
            (TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t)) / (n : ℝ)) +
      ((∑ k ∈ Finset.Icc K₀ n,
          (TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) - (n : ℝ) / (k : ℝ))) / (n : ℝ) -
        (∫ t in (K₀ : ℝ)..(n : ℝ),
          (TauCeti.primePsi K Set.univ ((n : ℝ) / t) - (n : ℝ) / t)) / (n : ℝ)) := by ring
  rw [hrearr]
  exact (abs_add_le _ _).trans_lt ((add_lt_add hfin_bd htail_bd).trans_eq (add_halves ε))

/-- **Lamoureux's number-field Stirling formula**: for every number field `K`,
$\log \mathrm{Nm}_{K/\mathbb{Q}}([n]!_{\mathcal{O}_K}) =
n \log n + (\gamma - \gamma_K - 1) n + o_K(n)$ as $n \to \infty$. -/
theorem isLittleO_log_absNorm_bhargavaFactorial_univ (K : Type*) [Field K] [NumberField K] :
    (fun n : ℕ ↦
        Real.log (Ideal.absNorm (IsDedekindDomain.bhargavaFactorial (𝓞 K) Set.univ n) : ℝ) -
          ((n : ℝ) * Real.log (n : ℝ) +
            (Real.eulerMascheroniConstant - eulerKroneckerConstant K - 1) * (n : ℝ))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) := by
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn h0
    exact absurd h0 ((Nat.cast_ne_zero (R := ℝ)).mpr (Nat.ne_of_gt hn)))]
  have h1 : Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant)
      atTop (𝓝 0) := by
    simpa using Real.tendsto_harmonic_sub_log.sub_const Real.eulerMascheroniConstant
  have h2 := riemann_sum_primePsi_sub_integral_tendsto K
  have h3 : Tendsto
      (fun n : ℕ ↦
        (∫ u in Set.Icc (1 : ℝ) (n : ℝ), (TauCeti.primePsi K Set.univ u - u) / u ^ 2) -
          (-eulerKroneckerConstant K - 1))
      atTop (𝓝 0) := by
    rw [← integral_Ioi_primePsi_sub_id_div_sq K]
    have hUnion : (⋃ n : ℕ, Set.Ioc (1 : ℝ) (n : ℝ)) = Set.Ioi (1 : ℝ) := by
      ext u; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
      exact ⟨fun ⟨_, h1, _⟩ ↦ h1, fun hu ↦ let ⟨n, hn⟩ := exists_nat_ge u; ⟨n, hu, hn⟩⟩
    have h_tendsto_Ioc : Tendsto
        (fun n : ℕ ↦ ∫ u in Set.Ioc (1 : ℝ) (n : ℝ), (TauCeti.primePsi K Set.univ u - u) / u ^ 2)
        atTop (𝓝 (∫ u in Set.Ioi (1 : ℝ), (TauCeti.primePsi K Set.univ u - u) / u ^ 2)) := by
      have hm := MeasureTheory.tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioc)
        (fun _ _ hmn ↦ Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn))
        (hUnion ▸ hasIntegral_primePsi_sub_id_div_sq K)
      rwa [hUnion] at hm
    have h_eq_Icc : ∀ n : ℕ,
        (∫ u in Set.Icc (1 : ℝ) (n : ℝ), (TauCeti.primePsi K Set.univ u - u) / u ^ 2) =
        ∫ u in Set.Ioc (1 : ℝ) (n : ℝ), (TauCeti.primePsi K Set.univ u - u) / u ^ 2 :=
      fun _ ↦ MeasureTheory.integral_Icc_eq_integral_Ioc
    simp_rw [h_eq_Icc]
    have h_sub := h_tendsto_Ioc.sub_const
      (∫ u in Set.Ioi (1 : ℝ), (TauCeti.primePsi K Set.univ u - u) / u ^ 2)
    rwa [sub_self] at h_sub
  have htot : Tendsto
      (fun n : ℕ ↦
        ((harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant) +
          ((∑ k ∈ Finset.Icc 1 n, (TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) -
            (n : ℝ) / (k : ℝ))) / (n : ℝ) -
            ∫ u in Set.Icc (1 : ℝ) (n : ℝ), (TauCeti.primePsi K Set.univ u - u) / u ^ 2) +
          ((∫ u in Set.Icc (1 : ℝ) (n : ℝ), (TauCeti.primePsi K Set.univ u - u) / u ^ 2) -
            (-eulerKroneckerConstant K - 1)))
      atTop (𝓝 0) := by
    simpa using (h1.add h2).add h3
  have hhar_sum : ∀ n : ℕ, (harmonic n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [harmonic_succ, Rat.cast_add, ih, Finset.sum_Icc_succ_top (Nat.succ_pos m)]
      simp [one_div]
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hsum_rec := sum_Icc_polyaLogRecurrence_eq_log_absNorm K n
  have hsum_psi := sum_Icc_polyaLogRecurrence_eq_sum_primePsi K n
  have hhar_eq : ∑ k ∈ Finset.Icc 1 n, (n : ℝ) / (k : ℝ) = (n : ℝ) * (harmonic n : ℝ) := by
    rw [hhar_sum n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsum_sub :
      (∑ k ∈ Finset.Icc 1 n, (TauCeti.primePsi K Set.univ ((n : ℝ) / (k : ℝ)) -
        (n : ℝ) / (k : ℝ))) =
      Real.log (Ideal.absNorm (IsDedekindDomain.bhargavaFactorial (𝓞 K) Set.univ n) : ℝ) -
        (n : ℝ) * (harmonic n : ℝ) := by
    rw [Finset.sum_sub_distrib, ← hsum_psi, hsum_rec, hhar_eq]
  rw [hsum_sub]
  field_simp [hn0]
  ring

private lemma sum_Icc_log_sub_integral_isBigO :
    (fun n : ℕ ↦ (∑ m ∈ Finset.Icc 1 n, (m : ℝ) * Real.log (m : ℝ)) -
      ((1 / 2 : ℝ) * (n : ℝ) ^ 2 * Real.log (n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ 2)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  have hmono : MonotoneOn (fun x : ℝ ↦ x * Real.log x) (Set.Ici 1) := by
    intro x hx y hy hxy
    exact mul_le_mul hxy (Real.log_le_log (by linarith [show (1 : ℝ) ≤ x from hx]) hxy)
      (Real.log_nonneg hx) (by linarith [show (1 : ℝ) ≤ y from hy])
  have hint_eval : ∀ n : ℕ, 1 ≤ n →
      ∫ x in (1 : ℝ)..(n : ℝ), x * Real.log x =
        (1 / 2 : ℝ) * (n : ℝ) ^ 2 * Real.log (n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ 2 + 1 / 4 := by
    intro n hn
    have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) (n : ℝ),
        HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 * Real.log t - (1 / 4 : ℝ) * t ^ 2)
          (x * Real.log x) x := by
      intro x hx
      rw [Set.uIcc_of_le (Nat.one_le_cast.mpr hn)] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      exact ((((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_log hx0)).sub
        ((hasDerivAt_pow 2 x).const_mul (1 / 4 : ℝ))).congr_deriv (by
          field_simp [hx0]; ring)
    have hsub_n : Set.uIcc (1 : ℝ) (n : ℝ) ⊆ Set.Ici 1 := by
      rw [Set.uIcc_of_le (Nat.one_le_cast.mpr hn)]
      exact Set.Icc_subset_Ici_self
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hmono.mono hsub_n).intervalIntegrable]
    simp
  have hbounds : ∀ n : ℕ, 1 ≤ n →
      |(∑ m ∈ Finset.Icc 1 n, (m : ℝ) * Real.log (m : ℝ)) -
        ((1 / 2 : ℝ) * (n : ℝ) ^ 2 * Real.log (n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ 2)| ≤
      (n : ℝ) * Real.log (n : ℝ) + 1 := by
    intro n hn
    have hstep : ∀ m : ℕ, 1 ≤ m →
        (m : ℝ) * Real.log (m : ℝ) ≤ ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), x * Real.log x ∧
        ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), x * Real.log x ≤
          ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := by
      intro m hm1
      have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have hdiff : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      have hsub : Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Ici 1 := fun x hx ↦
        (Nat.one_le_cast.mpr hm1).trans hx.1
      have hsub_u : Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Ici 1 := by
        rw [Set.uIcc_of_le hle]; exact hsub
      have hi : IntervalIntegrable (fun x : ℝ ↦ x * Real.log x) volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
        (hmono.mono hsub_u).intervalIntegrable
      refine ⟨?_, ?_⟩
      · simpa [hdiff] using intervalIntegral.integral_mono_on hle intervalIntegrable_const hi
          fun x hx ↦ hmono (hsub ⟨le_rfl, hle⟩) (hsub hx) hx.1
      · simpa [hdiff] using intervalIntegral.integral_mono_on hle hi intervalIntegrable_const
          fun x hx ↦ hmono (hsub hx) (hsub ⟨hle, le_rfl⟩) hx.2
    have hind : ∀ M : ℕ, 1 ≤ M →
        (∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * Real.log (m : ℝ) ≤
          ∫ x in (1 : ℝ)..(M : ℝ), x * Real.log x) ∧
        (∫ x in (1 : ℝ)..(M : ℝ), x * Real.log x ≤
          ∑ m ∈ Finset.Icc 2 M, (m : ℝ) * Real.log (m : ℝ)) := by
      intro M hM1
      induction M with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le hM1 with heq | hgt
        · have hk0 : k = 0 := by omega
          subst hk0; simp
        · obtain ⟨ih1, ih2⟩ := ih (by omega)
          obtain ⟨hs1, hs2⟩ := hstep k (by omega)
          have hsub1 : Set.uIcc (1 : ℝ) (k : ℝ) ⊆ Set.Ici 1 := by
            rw [Set.uIcc_of_le (Nat.one_le_cast.mpr (by omega))]
            exact Set.Icc_subset_Ici_self
          have hsub2 : Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.Ici 1 := by
            rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)]
            exact fun x hx ↦ (Nat.one_le_cast.mpr (by omega)).trans hx.1
          have hi1 : IntervalIntegrable (fun x : ℝ ↦ x * Real.log x) volume (1 : ℝ) (k : ℝ) :=
            (hmono.mono hsub1).intervalIntegrable
          have hi2 : IntervalIntegrable (fun x : ℝ ↦ x * Real.log x) volume
              (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
            (hmono.mono hsub2).intervalIntegrable
          rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
          have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel (by omega : 1 ≤ k)
          refine ⟨?_, ?_⟩
          · rw [Nat.add_sub_cancel]
            conv_lhs => rw [← hk_sub]
            rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k - 1 + 1), hk_sub]
            linarith
          · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1)]
            linarith
    obtain ⟨h1, h2⟩ := hind n hn
    have hsplit1 : ∑ m ∈ Finset.Icc 1 n, (m : ℝ) * Real.log (m : ℝ) =
        (∑ m ∈ Finset.Icc 1 (n - 1), (m : ℝ) * Real.log (m : ℝ)) + (n : ℝ) * Real.log (n : ℝ) := by
      have hsub_add : n - 1 + 1 = n := Nat.sub_add_cancel hn
      conv_lhs => rw [← hsub_add]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n - 1 + 1), hsub_add]
    have hsplit2 : ∑ m ∈ Finset.Icc 1 n, (m : ℝ) * Real.log (m : ℝ) =
        ∑ m ∈ Finset.Icc 2 n, (m : ℝ) * Real.log (m : ℝ) := by
      rw [← Finset.insert_Icc_add_one_left_eq_Icc hn, Finset.sum_insert (by simp)]
      norm_num
    rw [hint_eval n hn] at h1 h2
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hnn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) :=
        mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (Nat.one_le_cast.mpr hn))
      linarith
    · linarith
  rw [isLittleO_iff_tendsto' (by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn h0
    exact absurd h0 (pow_ne_zero 2 ((Nat.cast_ne_zero (R := ℝ)).mpr (Nat.ne_of_gt hn))))]
  have hlog_div : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [add_div] using h1.add h2
  refine squeeze_zero_norm' ?_ hlog_div
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hn_pos),
    div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
  have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith [show (1 : ℝ) ≤ (n : ℝ) from Nat.one_le_cast.mpr hn]
  calc |(∑ m ∈ Finset.Icc 1 n, (m : ℝ) * Real.log (m : ℝ)) -
          ((1 / 2 : ℝ) * (n : ℝ) ^ 2 * Real.log (n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ 2)| * (n : ℝ)
      ≤ ((n : ℝ) * Real.log (n : ℝ) + 1) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (hbounds n hn) hn_pos.le
    _ = (n : ℝ) ^ 2 * Real.log (n : ℝ) + (n : ℝ) := by ring
    _ ≤ (n : ℝ) ^ 2 * Real.log (n : ℝ) + (n : ℝ) ^ 2 := by linarith
    _ = (Real.log (n : ℝ) + 1) * (n : ℝ) ^ 2 := by ring

/-- **Byszewski--Frączyk--Szumowicz optimal Vandermonde energy Stirling formula**: for any family
of $n$-optimal subsets $T_n \subset \mathcal{O}_K$ ($\lvert T_n \rvert = n + 1$),
$\log \mathrm{Nm}_{K/\mathbb{Q}}(\mathcal{E}(T_n)) =
n^2 \log n - (\frac{3}{2} + \gamma_K - \gamma) n^2 + o_K(n^2)$ as $n \to \infty$. -/
theorem isLittleO_log_absNorm_vandermondeEnergy_optimal (K : Type*) [Field K] [NumberField K]
    (T : ℕ → Finset (𝓞 K)) (hopt : ∀ n : ℕ, IsOptimalEnergySubset (𝓞 K) n (T n)) :
    (fun n : ℕ ↦
        Real.log (Ideal.absNorm (vandermondeEnergyIdeal (𝓞 K) (T n)) : ℝ) -
          ((n : ℝ) ^ 2 * Real.log (n : ℝ) -
            (3 / 2 + eulerKroneckerConstant K - Real.eulerMascheroniConstant) * (n : ℝ) ^ 2))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 := by
  have heq_energy : ∀ n : ℕ,
      Real.log (Ideal.absNorm (vandermondeEnergyIdeal (𝓞 K) (T n)) : ℝ) =
        2 * ∑ m ∈ Finset.Icc 1 n,
          Real.log (Ideal.absNorm (bhargavaFactorial (𝓞 K) Set.univ m) : ℝ) := by
    intro n
    have hopt_n := (isOptimalEnergySubset_iff (R := 𝓞 K) (n := n) (T := T n)).mp (hopt n)
    rw [hopt_n.2, map_pow, Nat.cast_pow,
      Real.log_pow, Nat.cast_ofNat, map_prod, Nat.cast_prod,
      Real.log_prod fun m _ ↦ Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors
        ⟨_, mem_nonZeroDivisors_of_ne_zero (bhargavaFactorial_ne_bot (𝓞 K) Set.univ m)⟩)]
  set r : ℕ → ℝ := fun m ↦
    Real.log (Ideal.absNorm (bhargavaFactorial (𝓞 K) Set.univ m) : ℝ) -
      ((m : ℝ) * Real.log (m : ℝ) +
        (Real.eulerMascheroniConstant - eulerKroneckerConstant K - 1) * (m : ℝ))
  have hr : r =o[atTop] fun m : ℕ ↦ (m : ℝ) := isLittleO_log_absNorm_bhargavaFactorial_univ K
  have hsum_r : (fun n : ℕ ↦ ∑ m ∈ Finset.Icc 1 n, r m) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 := by
    rw [isLittleO_iff] at hr ⊢
    intro c hc
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hr (half_pos hc))
    set C_fin : ℝ := ∑ m ∈ Finset.Icc 1 M, |r m|
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * C_fin / c + M + 2)
    filter_upwards [eventually_ge_atTop N₁] with n hn
    have hMn : M ≤ n := by
      have : (M : ℝ) ≤ (n : ℝ) :=
        le_trans (by linarith [show (0 : ℝ) ≤ 2 * C_fin / c by positivity])
          (Nat.cast_le.mpr hn)
      exact Nat.cast_le.mp this
    have hn1_pos : (0 : ℝ) < (n : ℝ) :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * C_fin / c + M + 2)
        (hN₁.le.trans (Nat.cast_le.mpr hn))
    have hn1_real : (1 : ℝ) ≤ (n : ℝ) :=
      le_trans (by linarith [show (0 : ℝ) ≤ 2 * C_fin / c by positivity])
        (hN₁.le.trans (Nat.cast_le.mpr hn))
    rw [show Finset.Icc 1 n = Finset.Icc 1 M ∪ Finset.Icc (M + 1) n by
        ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega),
      Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : |∑ m ∈ Finset.Icc 1 M, r m| ≤ C_fin := Finset.abs_sum_le_sum_abs _ _
    have h2 : |∑ m ∈ Finset.Icc (M + 1) n, r m| ≤ (c / 2) * (n : ℝ) ^ 2 := by
      calc |∑ m ∈ Finset.Icc (M + 1) n, r m|
          ≤ ∑ m ∈ Finset.Icc (M + 1) n, |r m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Icc (M + 1) n, (c / 2) * (m : ℝ) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hmM : M ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
            have hbm := hM m hmM
            rwa [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg m)] at hbm
        _ ≤ ∑ _m ∈ Finset.Icc 1 n, (c / 2) * (n : ℝ) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_left (by omega : 1 ≤ M + 1))
              fun _ _ _ ↦ by positivity).trans ?_
            refine Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2) (by positivity)
        _ = (c / 2) * (n : ℝ) ^ 2 := by simp [Nat.card_Icc]; ring
    have hfin_lt : C_fin < (c / 2) * (n : ℝ) ^ 2 := by
      have hN1_ge : (M : ℝ) + 2 ≤ (N₁ : ℝ) := by
        linarith [show (0 : ℝ) ≤ 2 * C_fin / c by positivity]
      have hn_gt : 2 * C_fin / c < (n : ℝ) := by
        linarith [(Nat.cast_le.mpr hn : (N₁ : ℝ) ≤ (n : ℝ))]
      have hmul : 2 * C_fin < c * (n : ℝ) := by
        have := (div_lt_iff₀ hc).mp hn_gt
        linarith [show (n : ℝ) * c = c * (n : ℝ) by ring]
      have hcn_le : c * (n : ℝ) ≤ c * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hc.le
      linarith
    linarith [abs_add_le (∑ m ∈ Finset.Icc 1 M, r m) (∑ m ∈ Finset.Icc (M + 1) n, r m)]
  have hsum_lin :
      (fun n : ℕ ↦ (∑ m ∈ Finset.Icc 1 n, (m : ℝ)) - (1 / 2 : ℝ) * (n : ℝ) ^ 2) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 2 := by
    rw [isLittleO_iff_tendsto' (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn h0
      exact absurd h0 (pow_ne_zero 2 ((Nat.cast_ne_zero (R := ℝ)).mpr (Nat.ne_of_gt hn))))]
    have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hsum_nat : (∑ m ∈ Finset.Icc 1 n, (m : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      have h1 : 2 * ∑ m ∈ Finset.Icc 1 n, m = n * (n + 1) := by
        have hr : ∑ m ∈ Finset.range (n + 1), m = ∑ m ∈ Finset.Icc 1 n, m := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
          have hico : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
          simp [hico]
        rw [← hr, mul_comm, mul_comm n (n + 1)]
        simpa [Nat.add_sub_cancel] using Finset.sum_range_id_mul_two (n + 1)
      have h2 : ((2 * ∑ m ∈ Finset.Icc 1 n, m : ℕ) : ℝ) = ((n * (n + 1) : ℕ) : ℝ) :=
        congrArg Nat.cast h1
      push_cast at h2
      linarith
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    rw [hsum_nat]
    field_simp [hn0]
    ring
  set c_K : ℝ := Real.eulerMascheroniConstant - eulerKroneckerConstant K - 1
  have hcomb :
      (fun n : ℕ ↦
        2 * (((∑ m ∈ Finset.Icc 1 n, (m : ℝ) * Real.log (m : ℝ)) -
          ((1 / 2 : ℝ) * (n : ℝ) ^ 2 * Real.log (n : ℝ) - (1 / 4 : ℝ) * (n : ℝ) ^ 2)) + c_K *
          ((∑ m ∈ Finset.Icc 1 n, (m : ℝ)) - (1 / 2 : ℝ) * (n : ℝ) ^ 2) +
          ∑ m ∈ Finset.Icc 1 n, r m)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 :=
    ((sum_Icc_log_sub_integral_isBigO.add (hsum_lin.const_mul_left c_K)).add
      hsum_r).const_mul_left 2
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  rw [heq_energy n]
  have hsum_split :
      (∑ m ∈ Finset.Icc 1 n,
        Real.log (Ideal.absNorm (bhargavaFactorial (𝓞 K) Set.univ m) : ℝ)) =
      (∑ m ∈ Finset.Icc 1 n, (m : ℝ) * Real.log (m : ℝ)) +
        c_K * (∑ m ∈ Finset.Icc 1 n, (m : ℝ)) + ∑ m ∈ Finset.Icc 1 n, r m := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [r, c_K]; ring
  rw [hsum_split]
  dsimp only [c_K]
  ring

end LamoureuxStirling

end NumberField
