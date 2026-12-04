module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyDual
public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyLittlewood

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 1D Hilbert-Space-Valued Wavelet Square-Function Upper Bound

This module establishes the 1D Hilbert-space-valued wavelet square-function upper bound for all
$0 < p < 2$: for any complex Hilbert space $H$, finite support $S \subseteq \mathrm{WavIdx}$,
and coefficients $c : \mathrm{WavIdx} \to H$,
$$
  \int_0^1 \Bigl(\sum_{e \in S} |I_e|^{-1}\,\|c_e\|_H^2\,\mathbf{1}_{I_e}(t)\Bigr)^{p/2} dt
  \;\le\; C_p \int_{\mathbb{T}} \Bigl\|\sum_{e \in S} w_e(e^{2\pi i \theta})\, c_e\Bigr\|_H^p
    \, d\theta,
$$
where $C_p > 0$ depends only on $p$ (and is uniform over all Hilbert spaces $H$).

## Main declarations

* `PolydiscHardyUpper.radialSlice`, `PolydiscHardyUpper.radialSliceFun`: disjoint radial slices
  `J_j = (1 - 1 / (2 L_{j+1}), 1 - 1 / (4 L_{j+1})]` and local Littlewood–Paley slice amplitudes.
* `PolydiscHardyUpper.exists_integral_wavSqFun_rpow_le`: uniform 1D upper bound for all
  `0 < p < 2`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate
open PolydiscHardyCore PolydiscHardyWavelet PolydiscHardyMaximal PolydiscHardyLower
  PolydiscHardyLittlewood PolydiscHardyDual

namespace PolydiscHardyUpper

/-! ### Section 1: Disjoint Radial Slices, Off-Center Poisson Averaging, and Maximal Bounds -/

section RadialSliceAndPoisson

/-- Disjoint radial slice `J_j = (1 - 1 / (2 L_{j+1}), 1 - 1 / (4 L_{j+1})]` associated to
scale `j + 1`. -/
noncomputable def radialSlice (j : ℕ) : Set ℝ :=
  Set.Ioc (1 - 1 / (2 * (scaleLen (j + 1) : ℝ))) (1 - 1 / (4 * (scaleLen (j + 1) : ℝ)))

/-- Local Littlewood–Paley slice amplitude on `radialSlice j`. -/
noncomputable def radialSliceFun {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (j : ℕ) (F : ℂ → H) (ω : AddCircle (1 : ℝ)) : ℝ :=
  Real.sqrt (∫ r in radialSlice j, (1 - r) * ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ 2)

private lemma radialSliceFun_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (j : ℕ) (F : ℂ → H) (ω : AddCircle (1 : ℝ)) :
    0 ≤ radialSliceFun j F ω :=
  Real.sqrt_nonneg _

private lemma differentiable_deriv_wavSum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Finset WavIdx) (c : WavIdx → H) :
    Differentiable ℂ (deriv (wavSum S c)) := by
  have hA : AnalyticOnNhd ℂ (wavSum S c) Set.univ :=
    DifferentiableOn.analyticOnNhd (differentiableOn_univ.mpr (differentiable_wavSum S c))
      isOpen_univ
  exact differentiableOn_univ.mp hA.deriv.differentiableOn

private lemma continuous_radialSliceFun {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (j : ℕ) (S : Finset WavIdx) (c : WavIdx → H) :
    Continuous (fun ω : AddCircle (1 : ℝ) ↦ radialSliceFun j (wavSum S c) ω) := by
  unfold radialSliceFun
  refine Continuous.sqrt ?_
  have hdF_cont : Continuous (deriv (wavSum S c)) := (differentiable_deriv_wavSum S c).continuous
  set a : ℝ := 1 - 1 / (2 * (scaleLen (j + 1) : ℝ))
  set b : ℝ := 1 - 1 / (4 * (scaleLen (j + 1) : ℝ))
  have hjoint : Continuous (fun p : AddCircle (1 : ℝ) × ℝ ↦
      (1 - p.2) * ‖deriv (wavSum S c) ((p.2 : ℂ) * circleChar p.1)‖ ^ 2) :=
    (continuous_const.sub continuous_snd).mul
      ((hdF_cont.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
        (continuous_circleChar.comp continuous_fst))).norm.pow 2)
  obtain ⟨MA, hMA⟩ := (isCompact_univ.prod (isCompact_Icc (a := a) (b := b)))
    |>.exists_bound_of_continuousOn hjoint.continuousOn
  rw [continuous_iff_continuousAt]
  intro ω₀
  refine continuousAt_of_dominated (bound := fun _ ↦ max MA 0) ?_ ?_
    (integrableOn_const (by rw [radialSlice, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_
  · exact Eventually.of_forall fun ω ↦
      (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun ω ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (hMA (ω, r) ⟨trivial, hr.1.le, hr.2⟩).trans (le_max_left _ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r _
    exact (hjoint.comp (continuous_id.prodMk continuous_const)).continuousAt

private lemma radialSlice_volume (j : ℕ) :
    volume (radialSlice j) = ENNReal.ofReal (1 / (4 * (scaleLen (j + 1) : ℝ))) := by
  unfold radialSlice
  rw [Real.volume_Ioc]
  congr 1
  have hL : (scaleLen (j + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (scaleLen_pos _).ne'
  field_simp [hL]; ring

private lemma radialSlice_pairwise_disjoint :
    Pairwise (fun j₁ j₂ : ℕ ↦ Disjoint (radialSlice j₁) (radialSlice j₂)) := by
  intro j₁ j₂ hne
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  refine Set.disjoint_left.mpr fun r hr1 hr2 ↦ ?_
  have hL1 : (0 : ℝ) < (scaleLen (j₁ + 1) : ℝ) := Nat.cast_pos.mpr (scaleLen_pos _)
  have hL2 : (0 : ℝ) < (scaleLen (j₂ + 1) : ℝ) := Nat.cast_pos.mpr (scaleLen_pos _)
  have h2L : 2 * (scaleLen (j₁ + 1) : ℝ) ≤ (scaleLen (j₂ + 1) : ℝ) := by
    have hnat : 2 * scaleLen (j₁ + 1) ≤ scaleLen (j₂ + 1) := by
      rw [scaleLen_succ, scaleLen_succ, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast hnat
  have hdiv : 1 / (2 * (scaleLen (j₂ + 1) : ℝ)) ≤ 1 / (4 * (scaleLen (j₁ + 1) : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith [hr1.2, hr2.1]

private lemma radialSlice_subset_Ioc {j N : ℕ} (hj : j < N) :
    radialSlice j ⊆ Set.Ioc (0 : ℝ) (1 - 1 / (4 * (scaleLen (N + 1) : ℝ))) := by
  intro r hr
  have hL4 : (4 : ℝ) ≤ (scaleLen (j + 1) : ℝ) := by exact_mod_cast scaleLen_ge_four (j + 1)
  have hL_le : (scaleLen (j + 1) : ℝ) ≤ (scaleLen (N + 1) : ℝ) := by
    have : scaleLen (j + 1) ≤ scaleLen (N + 1) := by
      rw [scaleLen_succ, scaleLen_succ]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have h1 : 1 / (2 * (scaleLen (j + 1) : ℝ)) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : 1 / (4 * (scaleLen (N + 1) : ℝ)) ≤ 1 / (4 * (scaleLen (j + 1) : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

private lemma poissonKernel_le_cauchy_mul_weight (j : ℕ) {r : ℝ} (hr : r ∈ radialSlice j)
    (φ ω c : AddCircle (1 : ℝ)) :
    let L : ℝ := (scaleLen (j + 1) : ℝ)
    let δ : ℝ := 1 / L
    let s : ℝ := 1 - δ
    poissonKernel (s / r) (φ - ω) ≤
      16 * (1 + L * ‖φ - c‖) ^ 2 * (δ / (δ ^ 2 + ‖c - ω‖ ^ 2)) := by
  set L : ℝ := (scaleLen (j + 1) : ℝ)
  set δ : ℝ := 1 / L
  set s : ℝ := 1 - δ
  have hL4 : (4 : ℝ) ≤ L := by dsimp [L]; exact_mod_cast scaleLen_ge_four (j + 1)
  have hL_pos : 0 < L := by linarith
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hL4
  have hr_lo : 1 - δ / 2 < r := by
    have : 1 / (2 * L) = δ / 2 := by dsimp [δ]; ring
    linarith [hr.1]
  have hr_hi : r ≤ 1 - δ / 4 := by
    have : 1 / (4 * L) = δ / 4 := by dsimp [δ]; ring
    linarith [hr.2]
  have hr_ge : (7 / 8 : ℝ) ≤ r := by linarith
  have hr_pos : 0 < r := by linarith
  have hr_lt1 : r < 1 := by linarith
  set ρ : ℝ := s / r
  have hρ_ge : (1 / 2 : ℝ) ≤ ρ := by
    dsimp [ρ, s]; rw [le_div_iff₀ hr_pos]; nlinarith
  have hρ_lt1 : ρ < 1 := by
    dsimp [ρ, s]; rw [div_lt_one hr_pos]; linarith
  have h1mρ_ge : δ / 2 ≤ 1 - ρ := by
    have hle : (1 - δ) / r ≤ 1 - δ / 2 := (div_le_iff₀ hr_pos).mpr (by nlinarith)
    dsimp [ρ, s]; linarith
  have h1mρ_le : 1 - ρ ≤ δ := by
    have hge : 1 - δ ≤ (1 - δ) / r := (le_div_iff₀ hr_pos).mpr (by nlinarith)
    dsimp [ρ, s]; linarith
  -- Step 1: centered Cauchy bound for poissonKernel ρ (φ - ω)
  have hP_cent : poissonKernel ρ (φ - ω) ≤ 8 * (δ / (δ ^ 2 + ‖φ - ω‖ ^ 2)) := by
    rw [poissonKernel_def]
    have hden_ge : (1 / 4 : ℝ) * (δ ^ 2 + ‖φ - ω‖ ^ 2) ≤
        ‖(1 : ℂ) - (ρ : ℂ) * circleChar (φ - ω)‖ ^ 2 := by
      rw [norm_one_sub_mul_circleChar_sq]
      have h4 := four_mul_norm_le_norm_circleChar_sub_one (φ - ω)
      have h4sq : 16 * ‖φ - ω‖ ^ 2 ≤ ‖circleChar (φ - ω) - 1‖ ^ 2 := by
        nlinarith [norm_nonneg (φ - ω)]
      have hsq1 : (δ / 2) ^ 2 ≤ (1 - ρ) ^ 2 := by nlinarith
      nlinarith
    have hnum_le : 1 - ρ ^ 2 ≤ 2 * δ := by
      have : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
      rw [this]; nlinarith
    have hden_pos : 0 < ‖(1 : ℂ) - (ρ : ℂ) * circleChar (φ - ω)‖ ^ 2 := by
      have : 0 < (1 / 4 : ℝ) * (δ ^ 2 + ‖φ - ω‖ ^ 2) := by positivity
      linarith
    calc
      (1 - ρ ^ 2) / ‖(1 : ℂ) - (ρ : ℂ) * circleChar (φ - ω)‖ ^ 2
          ≤ (2 * δ) / ((1 / 4 : ℝ) * (δ ^ 2 + ‖φ - ω‖ ^ 2)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 8 * (δ / (δ ^ 2 + ‖φ - ω‖ ^ 2)) := by
            field_simp [show δ ^ 2 + ‖φ - ω‖ ^ 2 ≠ 0 by positivity]; ring
  -- Step 2: Peetre weight shift from φ to c
  have hpeetre : δ ^ 2 + ‖c - ω‖ ^ 2 ≤
      2 * (1 + L * ‖φ - c‖) ^ 2 * (δ ^ 2 + ‖φ - ω‖ ^ 2) := by
    have htri : ‖c - ω‖ ≤ ‖φ - c‖ + ‖φ - ω‖ := by
      have h1 : c - ω = -(φ - c) + (φ - ω) := by abel
      rw [h1]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    have hsq_tri : ‖c - ω‖ ^ 2 ≤ 2 * ‖φ - c‖ ^ 2 + 2 * ‖φ - ω‖ ^ 2 := by
      nlinarith [sq_nonneg (‖φ - c‖ - ‖φ - ω‖), norm_nonneg (c - ω), norm_nonneg (φ - c),
        norm_nonneg (φ - ω)]
    have hLδ : L * δ = 1 := mul_one_div_cancel hL_pos.ne'
    have hw_sq : (1 + L * ‖φ - c‖) ^ 2 * δ ^ 2 = (δ + ‖φ - c‖) ^ 2 := by
      have : (1 + L * ‖φ - c‖) * δ = δ + ‖φ - c‖ := by
        calc (1 + L * ‖φ - c‖) * δ = δ + (L * δ) * ‖φ - c‖ := by ring
        _ = δ + ‖φ - c‖ := by rw [hLδ, one_mul]
      rw [← mul_pow, this]
    have hw_ge1 : (1 : ℝ) ≤ (1 + L * ‖φ - c‖) ^ 2 := by
      have : (1 : ℝ) ≤ 1 + L * ‖φ - c‖ := by linarith [mul_nonneg hL_pos.le (norm_nonneg (φ - c))]
      nlinarith
    have hterm1 : δ ^ 2 + 2 * ‖φ - c‖ ^ 2 ≤ 2 * ((1 + L * ‖φ - c‖) ^ 2 * δ ^ 2) := by
      rw [hw_sq]
      nlinarith [mul_nonneg hδ_pos.le (norm_nonneg (φ - c)), sq_nonneg δ]
    have hterm2 : 2 * ‖φ - ω‖ ^ 2 ≤ 2 * ((1 + L * ‖φ - c‖) ^ 2 * ‖φ - ω‖ ^ 2) := by
      nlinarith [sq_nonneg ‖φ - ω‖]
    linarith
  have hshift : δ / (δ ^ 2 + ‖φ - ω‖ ^ 2) ≤
      2 * (1 + L * ‖φ - c‖) ^ 2 * (δ / (δ ^ 2 + ‖c - ω‖ ^ 2)) := by
    rw [show 2 * (1 + L * ‖φ - c‖) ^ 2 * (δ / (δ ^ 2 + ‖c - ω‖ ^ 2)) =
          (2 * (1 + L * ‖φ - c‖) ^ 2 * δ) / (δ ^ 2 + ‖c - ω‖ ^ 2) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- Elementary Jensen inequality `(⨍_{Ioc a b} f^q) ≤ (⨍_{Ioc a b} f^2)^{q/2}` for `0 < q < 2`
proved directly via Young's inequality. -/
private lemma avg_rpow_le_rpow_avg_sq {a b q : ℝ} (hab : a < b) (hq0 : 0 < q) (hq2 : q < 2)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b)) (hf_nn : ∀ r ∈ Set.Ioc a b, 0 ≤ f r) :
    (b - a)⁻¹ * ∫ r in Set.Ioc a b, f r ^ q ≤
      ((b - a)⁻¹ * ∫ r in Set.Ioc a b, f r ^ 2) ^ (q / 2) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hint_q : IntegrableOn (fun r ↦ f r ^ q) (Set.Ioc a b) volume :=
    (hf_cont.rpow_const fun _ _ ↦ Or.inr hq0.le).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_2 : IntegrableOn (fun r ↦ f r ^ 2) (Set.Ioc a b) volume :=
    (hf_cont.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  set A : ℝ := (b - a)⁻¹ * ∫ r in Set.Ioc a b, f r ^ 2
  have hA_nn : 0 ≤ A := mul_nonneg (inv_nonneg.mpr hba.le)
    (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hint0 : ∫ r in Set.Ioc a b, f r ^ 2 = 0 := by
      have : (b - a)⁻¹ * ∫ r in Set.Ioc a b, f r ^ 2 = 0 := hA0.symm
      exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hba.ne')
    have hae : (fun r ↦ f r ^ 2) =ᵐ[volume.restrict (Set.Ioc a b)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_2).mp hint0
    have haeq : (fun r ↦ f r ^ q) =ᵐ[volume.restrict (Set.Ioc a b)] 0 := by
      filter_upwards [hae] with r hr
      simp only [Pi.zero_apply, sq_eq_zero_iff] at hr ⊢
      rw [hr, Real.zero_rpow hq0.ne']
    rw [integral_congr_ae haeq, show (∫ r in Set.Ioc a b, (0 : ℝ → ℝ) r) = 0 by simp,
      mul_zero, ← hA0, Real.zero_rpow (by positivity)]
  · set B : ℝ := Real.sqrt A
    have hB_pos : 0 < B := Real.sqrt_pos.mpr hA_pos
    have hB_sq : B ^ 2 = A := Real.sq_sqrt hA_nn
    have hconj : (2 / q).HolderConjugate (2 / (2 - q)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hq0).mpr hq2, ?_⟩
      field_simp [hq0.ne', (sub_pos.mpr hq2).ne']; ring
    have hpt : ∀ r ∈ Set.Ioc a b,
        f r ^ q ≤ B ^ q * ((q / 2) * (f r ^ 2 / B ^ 2) + (1 - q / 2)) := fun r hr ↦ by
      have hy := Real.young_inequality_of_nonneg
        (Real.rpow_nonneg (div_nonneg (hf_nn r hr) hB_pos.le) q) zero_le_one hconj
      rw [mul_one, Real.one_rpow, ← Real.rpow_mul (div_nonneg (hf_nn r hr) hB_pos.le),
        mul_div_cancel₀ 2 hq0.ne', Real.rpow_two, div_pow,
        show (f r ^ 2 / B ^ 2) / (2 / q) = (q / 2) * (f r ^ 2 / B ^ 2) by
          field_simp [hq0.ne'],
        show (1 : ℝ) / (2 / (2 - q)) = 1 - q / 2 by
          field_simp [(sub_pos.mpr hq2).ne']] at hy
      have hdiv : (f r / B) ^ q = f r ^ q / B ^ q := Real.div_rpow (hf_nn r hr) hB_pos.le q
      rw [hdiv, div_le_iff₀ (Real.rpow_pos_of_pos hB_pos q)] at hy
      linarith
    have hint_rhs : IntegrableOn
        (fun r ↦ B ^ q * ((q / 2) * (f r ^ 2 / B ^ 2) + (1 - q / 2))) (Set.Ioc a b) volume :=
      (((hint_2.div_const (B ^ 2)).const_mul (q / 2)).add
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))).const_mul
        (B ^ q)
    have hvol : (volume.real (Set.Ioc a b)) = b - a := by
      rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal hba.le]
    have hcalc : (b - a)⁻¹ *
        ∫ r in Set.Ioc a b, B ^ q * ((q / 2) * (f r ^ 2 / B ^ 2) + (1 - q / 2)) = B ^ q := by
      rw [integral_const_mul, integral_add ((hint_2.div_const (B ^ 2)).const_mul (q / 2))
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)),
        integral_const_mul, integral_div, setIntegral_const, smul_eq_mul, hvol]
      have hA_eq : (b - a)⁻¹ * ((∫ r in Set.Ioc a b, f r ^ 2) / B ^ 2) = 1 := by
        rw [← mul_div_assoc, hB_sq]; exact div_self hA_pos.ne'
      calc
        (b - a)⁻¹ * (B ^ q * ((q / 2) * ((∫ r in Set.Ioc a b, f r ^ 2) / B ^ 2) +
            (b - a) * (1 - q / 2)))
            = B ^ q * ((q / 2) * ((b - a)⁻¹ * ((∫ r in Set.Ioc a b, f r ^ 2) / B ^ 2)) +
                (b - a)⁻¹ * (b - a) * (1 - q / 2)) := by ring
        _ = B ^ q * ((q / 2) * 1 + 1 * (1 - q / 2)) := by
              rw [hA_eq, inv_mul_cancel₀ hba.ne']
        _ = B ^ q := by ring
    have hBq : B ^ q = A ^ (q / 2) := by
      dsimp only [B]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA_nn]; ring_nf
    calc
      (b - a)⁻¹ * ∫ r in Set.Ioc a b, f r ^ q
          ≤ (b - a)⁻¹ * ∫ r in Set.Ioc a b, B ^ q * ((q / 2) * (f r ^ 2 / B ^ 2) + (1 - q / 2)) :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_q hint_rhs measurableSet_Ioc hpt)
              (inv_nonneg.mpr hba.le)
      _ = B ^ q := hcalc
      _ = A ^ (q / 2) := hBq

private lemma ofReal_norm_deriv_le_uncenteredMaximal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : Finset WavIdx) (c : WavIdx → H)
    {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) (j : ℕ) {ctr x : AddCircle (1 : ℝ)}
    (hdist : dist x ctr ≤ 1 / (scaleLen (j + 1) : ℝ)) (φ : AddCircle (1 : ℝ)) :
    let L : ℝ := (scaleLen (j + 1) : ℝ)
    let s : ℝ := 1 - 1 / L
    ENNReal.ofReal ‖deriv (wavSum S c) ((s : ℂ) * circleChar φ)‖ ≤
      ENNReal.ofReal ((128 : ℝ) ^ (1 / q) * (4 * L) * (1 + L * ‖φ - ctr‖) ^ (2 / q)) *
        TauCeti.uncenteredMaximalFunction unitCircleMeasure
          (fun ω ↦ ENNReal.ofReal (radialSliceFun j (wavSum S c) ω ^ q)) x ^ (1 / q) := by
  set F : ℂ → H := wavSum S c
  set L : ℝ := (scaleLen (j + 1) : ℝ)
  set δ : ℝ := 1 / L
  set s : ℝ := 1 - δ
  set a : ℝ := 1 - 1 / (2 * L)
  set b : ℝ := 1 - 1 / (4 * L)
  have hL4 : (4 : ℝ) ≤ L := by dsimp [L]; exact_mod_cast scaleLen_ge_four (j + 1)
  have hL_pos : 0 < L := by linarith
  have hδ_pos : 0 < δ := by positivity
  have hab : a < b := by
    dsimp [a, b]
    have : 1 / (4 * L) < 1 / (2 * L) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  have hba : b - a = 1 / (4 * L) := by dsimp [a, b]; field_simp [hL_pos.ne']; ring
  have hba_inv : (b - a)⁻¹ = 4 * L := by rw [hba, one_div, inv_inv]
  have hslice_eq : radialSlice j = Set.Ioc a b := rfl
  -- Continuity of deriv F on ℂ
  have hdF_diff : Differentiable ℂ (deriv F) := differentiable_deriv_wavSum S c
  have hdF_cont : Continuous (deriv F) := hdF_diff.continuous
  -- Step 1: pointwise subharmonic bound for each r ∈ radialSlice j
  have hsub_r : ∀ r ∈ Set.Ioc a b,
      ‖deriv F ((s : ℂ) * circleChar φ)‖ ^ q ≤
        16 * (1 + L * ‖φ - ctr‖) ^ 2 *
          ∫ ω : AddCircle (1 : ℝ),
            (δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) * ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ q
            ∂unitCircleMeasure := by
    intro r hr
    have hr_pos : 0 < r := by
      have : 1 / (2 * L) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith [hr.1]
    have hs_pos : 0 < s := by
      have : 1 / L ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hL4
      dsimp [s, δ]; linarith
    have hs_lt_r : s < r := by
      have : 1 / (2 * L) < 1 / L := one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith [hr.1]
    let G : ℂ → H := fun z ↦ deriv F ((r : ℂ) * z)
    have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 2) :=
      (hdF_diff.comp ((differentiable_const _).mul differentiable_id)).differentiableOn
    have hsub := norm_rpow_le_poissonIntegral_of_differentiableOn (R := 2) (by norm_num)
      hG_diff hq0 (r := s / r) (div_nonneg hs_pos.le hr_pos.le) ((div_lt_one hr_pos).mpr hs_lt_r) φ
    have hval : G (((s / r : ℝ) : ℂ) * circleChar φ) = deriv F ((s : ℂ) * circleChar φ) := by
      dsimp only [G]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ s hr_pos.ne']
    rw [hval] at hsub
    have hint1 : Integrable (fun ω : AddCircle (1 : ℝ) ↦
        poissonKernel (s / r) (φ - ω) * ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ q)
        unitCircleMeasure :=
      (((continuous_poissonKernel (div_nonneg hs_pos.le hr_pos.le)
          ((div_lt_one hr_pos).mpr hs_lt_r)).comp (continuous_const.sub continuous_id)).mul
        ((hdF_cont.comp (continuous_const.mul continuous_circleChar)).norm.rpow_const fun _ ↦
          Or.inr hq0.le)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun ω : AddCircle (1 : ℝ) ↦
        (δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) * ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ q)
        unitCircleMeasure := by
      have hc : Continuous (fun ω : AddCircle (1 : ℝ) ↦ δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) :=
        continuous_const.div
          (continuous_const.add ((continuous_const.sub continuous_id).norm.pow 2))
          fun ω ↦ by positivity
      exact (hc.mul ((hdF_cont.comp (continuous_const.mul continuous_circleChar)).norm.rpow_const
        fun _ ↦ Or.inr hq0.le)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc
      ‖deriv F ((s : ℂ) * circleChar φ)‖ ^ q
          ≤ ∫ ω, poissonKernel (s / r) (φ - ω) * ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ q
              ∂unitCircleMeasure := by simpa [G] using hsub
      _ ≤ ∫ ω, (16 * (1 + L * ‖φ - ctr‖) ^ 2) *
            ((δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) * ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ q)
            ∂unitCircleMeasure := by
            refine integral_mono hint1 (hint2.const_mul _) fun ω ↦ ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (poissonKernel_le_cauchy_mul_weight j hr φ ω ctr) (by positivity)
      _ = 16 * (1 + L * ‖φ - ctr‖) ^ 2 *
            ∫ ω, (δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) * ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ q
            ∂unitCircleMeasure := integral_const_mul _ _
  -- Step 2: integrate over r ∈ Ioc a b and apply Fubini + Jensen
  let Φ : ℝ × AddCircle (1 : ℝ) → ℝ := fun p ↦
    (δ / (δ ^ 2 + ‖ctr - p.2‖ ^ 2)) * ‖deriv F ((p.1 : ℂ) * circleChar p.2)‖ ^ q
  have hΦ_cont : Continuous Φ := by
    have hc1 : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦ δ / (δ ^ 2 + ‖ctr - p.2‖ ^ 2)) :=
      continuous_const.div
        (continuous_const.add ((continuous_const.sub continuous_snd).norm.pow 2))
        fun p ↦ by positivity
    have hc2 : Continuous (fun p : ℝ × AddCircle (1 : ℝ) ↦
        ‖deriv F ((p.1 : ℂ) * circleChar p.2)‖ ^ q) :=
      (hdF_cont.comp ((Complex.continuous_ofReal.comp continuous_fst).mul
        (continuous_circleChar.comp continuous_snd))).norm.rpow_const fun _ ↦ Or.inr hq0.le
    exact hc1.mul hc2
  have hΦ_int : Integrable Φ ((volume.restrict (Set.Ioc a b)).prod unitCircleMeasure) := by
    obtain ⟨MΦ, hMΦ⟩ := ((isCompact_Icc (a := a) (b := b)).prod
      (isCompact_univ (X := AddCircle (1 : ℝ)))).exists_bound_of_continuousOn hΦ_cont.continuousOn
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hprod_eq : (volume.prod unitCircleMeasure).restrict
        (Set.Ioc a b ×ˢ (Set.univ : Set (AddCircle (1 : ℝ)))) =
        (volume.restrict (Set.Ioc a b)).prod unitCircleMeasure := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    refine Integrable.mono' (integrable_const (max MΦ 0)) hΦ_cont.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p ∂((volume.restrict (Set.Ioc a b)).prod unitCircleMeasure),
        p.1 ∈ Set.Ioc a b := by
      rw [← hprod_eq]
      have hm : MeasurableSet (Set.Ioc a b ×ˢ (Set.univ : Set (AddCircle (1 : ℝ)))) :=
        measurableSet_Ioc.prod MeasurableSet.univ
      filter_upwards [ae_restrict_mem hm] with p hp
      exact hp.1
    filter_upwards [hmem] with p hp
    exact (hMΦ p ⟨⟨hp.1.le, hp.2⟩, trivial⟩).trans (le_max_left _ _)
  have hint_A : Integrable (fun ω : AddCircle (1 : ℝ) ↦
      (δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) * radialSliceFun j F ω ^ q) unitCircleMeasure := by
    have hcont_A := continuous_radialSliceFun j S c
    have hc1 : Continuous (fun ω : AddCircle (1 : ℝ) ↦ δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) :=
      continuous_const.div
        (continuous_const.add ((continuous_const.sub continuous_id).norm.pow 2))
        fun _ ↦ by positivity
    exact (hc1.mul (hcont_A.rpow_const fun _ ↦ Or.inr hq0.le)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have havg_real : ‖deriv F ((s : ℂ) * circleChar φ)‖ ^ q ≤
      16 * (1 + L * ‖φ - ctr‖) ^ 2 * (4 * L) ^ q *
        ∫ ω : AddCircle (1 : ℝ),
          (δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) * radialSliceFun j F ω ^ q ∂unitCircleMeasure := by
    have hvol_ab : volume.real (Set.Ioc a b) = b - a := by
      rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
    have h1 : (b - a) * ‖deriv F ((s : ℂ) * circleChar φ)‖ ^ q ≤
        16 * (1 + L * ‖φ - ctr‖) ^ 2 *
          ∫ r in Set.Ioc a b, (∫ ω, Φ (r, ω) ∂unitCircleMeasure) := by
      calc
        (b - a) * ‖deriv F ((s : ℂ) * circleChar φ)‖ ^ q
            = ∫ _ in Set.Ioc a b, ‖deriv F ((s : ℂ) * circleChar φ)‖ ^ q := by
              rw [setIntegral_const, smul_eq_mul, hvol_ab]
        _ ≤ ∫ r in Set.Ioc a b,
              (16 * (1 + L * ‖φ - ctr‖) ^ 2) * (∫ ω, Φ (r, ω) ∂unitCircleMeasure) :=
              setIntegral_mono_on
                (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
                (hΦ_int.integral_prod_left.const_mul _) measurableSet_Ioc hsub_r
        _ = 16 * (1 + L * ‖φ - ctr‖) ^ 2 *
              ∫ r in Set.Ioc a b, (∫ ω, Φ (r, ω) ∂unitCircleMeasure) := integral_const_mul _ _
    have hswap : ∫ r in Set.Ioc a b, (∫ ω, Φ (r, ω) ∂unitCircleMeasure) =
        ∫ ω : AddCircle (1 : ℝ),
          (δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) *
            (∫ r in Set.Ioc a b, ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ q) ∂unitCircleMeasure := by
      rw [integral_integral_swap hΦ_int]
      congr 1; funext ω; dsimp only [Φ]; rw [integral_const_mul]
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sub_pos.mpr hab).le)
    rw [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hab).ne', one_mul, hswap] at hmul
    have hjensen : ∀ ω : AddCircle (1 : ℝ),
        (b - a)⁻¹ * ∫ r in Set.Ioc a b, ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ q ≤
          (4 * L) ^ q * radialSliceFun j F ω ^ q := fun ω ↦ by
      have hcont_f : ContinuousOn (fun r : ℝ ↦ ‖deriv F ((r : ℂ) * circleChar ω)‖)
          (Set.Icc a b) :=
        (hdF_cont.comp ((Complex.continuous_ofReal.comp continuous_id).mul
          continuous_const)).norm.continuousOn
      have hjen := avg_rpow_le_rpow_avg_sq hab hq0 hq2 hcont_f fun _ _ ↦ norm_nonneg _
      have h1mr : ∀ r ∈ Set.Ioc a b,
          ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ 2 ≤
            (4 * L) * ((1 - r) * ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ 2) := fun r hr ↦ by
        have h1mr_ge : 1 / (4 * L) ≤ 1 - r := by dsimp [b] at hr; linarith [hr.2]
        have hmul1 : 1 ≤ (4 * L) * (1 - r) := by
          have := mul_le_mul_of_nonneg_left h1mr_ge (by positivity : (0 : ℝ) ≤ 4 * L)
          rwa [mul_one_div_cancel (by positivity : (4 * L : ℝ) ≠ 0)] at this
        nlinarith [sq_nonneg ‖deriv F ((r : ℂ) * circleChar ω)‖]
      have hint_sq : IntegrableOn (fun r : ℝ ↦ ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ 2)
          (Set.Ioc a b) volume :=
        (hcont_f.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hint_w : IntegrableOn
          (fun r : ℝ ↦ (1 - r) * ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ 2) (Set.Ioc a b) volume :=
        ((continuousOn_const.sub continuousOn_id).mul (hcont_f.pow 2)).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      have hle_sq : (b - a)⁻¹ * ∫ r in Set.Ioc a b, ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ 2 ≤
          (4 * L) ^ 2 * radialSliceFun j F ω ^ 2 := by
        have hnn_int : 0 ≤ ∫ r in radialSlice j, (1 - r) * ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ 2 :=
          setIntegral_nonneg measurableSet_Ioc fun r hr ↦ by
            have : r ≤ 1 := by
              have : 0 < 1 / (4 * L) := by positivity
              linarith [hr.2]
            exact mul_nonneg (by linarith) (sq_nonneg _)
        rw [radialSliceFun, Real.sq_sqrt hnn_int, hslice_eq, hba_inv]
        calc
          (4 * L) * ∫ r in Set.Ioc a b, ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ 2
              ≤ (4 * L) * ∫ r in Set.Ioc a b,
                  (4 * L) * ((1 - r) * ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (setIntegral_mono_on hint_sq (hint_w.const_mul _) measurableSet_Ioc h1mr)
                  (by positivity)
          _ = (4 * L) ^ 2 * ∫ r in Set.Ioc a b,
                (1 - r) * ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ 2 := by
                rw [integral_const_mul]; ring
      calc
        (b - a)⁻¹ * ∫ r in Set.Ioc a b, ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ q
            ≤ ((b - a)⁻¹ * ∫ r in Set.Ioc a b, ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ 2) ^ (q / 2) :=
              hjen
        _ ≤ ((4 * L) ^ 2 * radialSliceFun j F ω ^ 2) ^ (q / 2) :=
              Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hab).le)
                (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)) hle_sq (by positivity)
        _ = (4 * L) ^ q * radialSliceFun j F ω ^ q := by
              rw [Real.mul_rpow (by positivity) (sq_nonneg _),
                ← Real.rpow_natCast (4 * L) 2, ← Real.rpow_mul (by positivity),
                ← Real.rpow_natCast (radialSliceFun j F ω) 2,
                ← Real.rpow_mul (radialSliceFun_nonneg j F ω),
                show ((2 : ℕ) : ℝ) * (q / 2) = q by norm_num; ring]
    have hint_lhs : Integrable (fun ω : AddCircle (1 : ℝ) ↦
        (δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) *
          ((b - a)⁻¹ * ∫ r in Set.Ioc a b, ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ q))
        unitCircleMeasure := by
      have heq : (fun ω : AddCircle (1 : ℝ) ↦
          (δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) *
            ((b - a)⁻¹ * ∫ r in Set.Ioc a b, ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ q)) =
          fun ω ↦ (b - a)⁻¹ * ∫ r in Set.Ioc a b, Φ (r, ω) := by
        funext ω; dsimp only [Φ]; rw [integral_const_mul]; ring
      rw [heq]; exact hΦ_int.integral_prod_right.const_mul _
    calc
      ‖deriv F ((s : ℂ) * circleChar φ)‖ ^ q
          ≤ 16 * (1 + L * ‖φ - ctr‖) ^ 2 *
              ((b - a)⁻¹ * ∫ ω, (δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) *
                (∫ r in Set.Ioc a b, ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ q)
                ∂unitCircleMeasure) := by linarith
      _ = 16 * (1 + L * ‖φ - ctr‖) ^ 2 *
            ∫ ω, (δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) *
              ((b - a)⁻¹ * ∫ r in Set.Ioc a b, ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ q)
              ∂unitCircleMeasure := by
            congr 1; rw [← integral_const_mul]
            congr 1; funext ω; ring
      _ ≤ 16 * (1 + L * ‖φ - ctr‖) ^ 2 *
            ∫ ω, (4 * L) ^ q * ((δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) * radialSliceFun j F ω ^ q)
              ∂unitCircleMeasure := by
            refine mul_le_mul_of_nonneg_left
              (integral_mono hint_lhs (hint_A.const_mul _) fun ω ↦ ?_) (by positivity)
            calc
              (δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) *
                  ((b - a)⁻¹ * ∫ r in Set.Ioc a b, ‖deriv F ((r : ℂ) * circleChar ω)‖ ^ q)
                  ≤ (δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) * ((4 * L) ^ q * radialSliceFun j F ω ^ q) :=
                    mul_le_mul_of_nonneg_left (hjensen ω) (by positivity)
              _ = (4 * L) ^ q * ((δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) * radialSliceFun j F ω ^ q) := by
                    ring
      _ = 16 * (1 + L * ‖φ - ctr‖) ^ 2 * (4 * L) ^ q *
            ∫ ω, (δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) * radialSliceFun j F ω ^ q
              ∂unitCircleMeasure := by
            rw [integral_const_mul]; ring
  -- Step 3: convert to ℝ≥0∞, apply lintegral_cauchyKernel_mul_le_eight_mul_uncenteredMaximal,
  -- and raise to 1 / q
  have henn : ENNReal.ofReal (‖deriv F ((s : ℂ) * circleChar φ)‖ ^ q) ≤
      ENNReal.ofReal (128 * (1 + L * ‖φ - ctr‖) ^ 2 * (4 * L) ^ q) *
        TauCeti.uncenteredMaximalFunction unitCircleMeasure
          (fun ω ↦ ENNReal.ofReal (radialSliceFun j F ω ^ q)) x := by
    calc
      ENNReal.ofReal (‖deriv F ((s : ℂ) * circleChar φ)‖ ^ q)
          ≤ ENNReal.ofReal (16 * (1 + L * ‖φ - ctr‖) ^ 2 * (4 * L) ^ q *
              ∫ ω, (δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) * radialSliceFun j F ω ^ q
                ∂unitCircleMeasure) := ENNReal.ofReal_le_ofReal havg_real
      _ = ENNReal.ofReal (16 * (1 + L * ‖φ - ctr‖) ^ 2 * (4 * L) ^ q) *
            ∫⁻ ω, ENNReal.ofReal ((δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) * radialSliceFun j F ω ^ q)
              ∂unitCircleMeasure := by
            rw [ENNReal.ofReal_mul (by positivity),
              ofReal_integral_eq_lintegral_ofReal hint_A
                (Eventually.of_forall fun ω ↦ mul_nonneg (by positivity)
                  (Real.rpow_nonneg (radialSliceFun_nonneg j F ω) q))]
      _ = ENNReal.ofReal (16 * (1 + L * ‖φ - ctr‖) ^ 2 * (4 * L) ^ q) *
            ∫⁻ ω, ENNReal.ofReal (δ / (δ ^ 2 + ‖ctr - ω‖ ^ 2)) *
              ENNReal.ofReal (radialSliceFun j F ω ^ q) ∂unitCircleMeasure := by
            congr 1; refine lintegral_congr fun ω ↦ ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (16 * (1 + L * ‖φ - ctr‖) ^ 2 * (4 * L) ^ q) *
            (8 * TauCeti.uncenteredMaximalFunction unitCircleMeasure
              (fun ω ↦ ENNReal.ofReal (radialSliceFun j F ω ^ q)) x) :=
            mul_le_mul_right
              (lintegral_cauchyKernel_mul_le_eight_mul_uncenteredMaximal _ hδ_pos hdist) _
      _ = ENNReal.ofReal (128 * (1 + L * ‖φ - ctr‖) ^ 2 * (4 * L) ^ q) *
            TauCeti.uncenteredMaximalFunction unitCircleMeasure
              (fun ω ↦ ENNReal.ofReal (radialSliceFun j F ω ^ q)) x := by
            rw [← mul_assoc, mul_comm _ (8 : ℝ≥0∞), ← ENNReal.ofReal_ofNat 8,
              ← ENNReal.ofReal_mul (by norm_num)]
            congr 2; ring
  have hrpow := ENNReal.rpow_le_rpow henn (show 0 ≤ 1 / q by positivity)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hrpow
  have hconst_eq : (128 * (1 + L * ‖φ - ctr‖) ^ 2 * (4 * L) ^ q) ^ (1 / q) =
      (128 : ℝ) ^ (1 / q) * (4 * L) * (1 + L * ‖φ - ctr‖) ^ (2 / q) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast (1 + L * ‖φ - ctr‖) 2,
      ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]
    have h2q : ((2 : ℕ) : ℝ) * (1 / q) = 2 / q := by norm_num; ring
    rw [h2q]; ring
  rwa [hconst_eq] at hrpow

private lemma lintegral_inv_one_add_sq_le (L : ℝ) (hL : 0 < L) (c : AddCircle (1 : ℝ)) :
    ∫⁻ φ : AddCircle (1 : ℝ), ENNReal.ofReal (1 / (1 + L * ‖φ - c‖) ^ 2) ∂unitCircleMeasure ≤
      ENNReal.ofReal (8 / L) := by
  set δ : ℝ := 1 / L
  have hδ : 0 < δ := by positivity
  have hpt : ∀ φ : AddCircle (1 : ℝ),
      ENNReal.ofReal (1 / (1 + L * ‖φ - c‖) ^ 2) ≤
        ENNReal.ofReal δ * (ENNReal.ofReal (δ / (δ ^ 2 + ‖c - φ‖ ^ 2)) * 1) := fun φ ↦ by
    rw [mul_one, ← ENNReal.ofReal_mul hδ.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hLδ : L * δ = 1 := mul_one_div_cancel hL.ne'
    have h1 : (1 + L * ‖φ - c‖) * δ = δ + ‖c - φ‖ := by
      rw [norm_sub_rev φ c]
      calc (1 + L * ‖c - φ‖) * δ = δ + (L * δ) * ‖c - φ‖ := by ring
      _ = δ + ‖c - φ‖ := by rw [hLδ, one_mul]
    have hsq : δ ^ 2 + ‖c - φ‖ ^ 2 ≤ (1 + L * ‖φ - c‖) ^ 2 * δ ^ 2 := by
      rw [← mul_pow, h1]
      nlinarith [mul_nonneg hδ.le (norm_nonneg (c - φ))]
    rw [show δ * (δ / (δ ^ 2 + ‖c - φ‖ ^ 2)) = δ ^ 2 / (δ ^ 2 + ‖c - φ‖ ^ 2) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hM1 : TauCeti.uncenteredMaximalFunction unitCircleMeasure (fun _ ↦ (1 : ℝ≥0∞)) c ≤ 1 := by
    refine TauCeti.uncenteredMaximalFunction_le fun y r hmem ↦ ?_
    have hr : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hmem)
    obtain ⟨hpos, hlt⟩ := unitCircleMeasure_ball_pos_lt_top y hr
    rw [setLAverage_eq]
    have h1 : ∫⁻ _ in Metric.ball y r, (‖(1 : ℝ≥0∞)‖ₑ) ∂unitCircleMeasure =
        unitCircleMeasure (Metric.ball y r) := by
      simp
    rw [h1, ENNReal.div_self hpos.ne' hlt.ne]
  calc
    ∫⁻ φ, ENNReal.ofReal (1 / (1 + L * ‖φ - c‖) ^ 2) ∂unitCircleMeasure
        ≤ ∫⁻ φ, ENNReal.ofReal δ * (ENNReal.ofReal (δ / (δ ^ 2 + ‖c - φ‖ ^ 2)) * 1)
            ∂unitCircleMeasure := lintegral_mono hpt
    _ = ENNReal.ofReal δ * ∫⁻ φ, ENNReal.ofReal (δ / (δ ^ 2 + ‖c - φ‖ ^ 2)) * 1
          ∂unitCircleMeasure := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal δ *
          (8 * TauCeti.uncenteredMaximalFunction unitCircleMeasure (fun _ ↦ (1 : ℝ≥0∞)) c) :=
          mul_le_mul_right (lintegral_cauchyKernel_mul_le_eight_mul_uncenteredMaximal _ hδ
            (by rw [dist_self]; exact hδ.le)) _
    _ ≤ ENNReal.ofReal δ * (8 * 1) := mul_le_mul_right (mul_le_mul_right hM1 8) _
    _ = ENNReal.ofReal (8 / L) := by
          rw [mul_one, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul hδ.le]
          congr 1; dsimp [δ]; ring

private lemma measurable_inv_one_add_sq (L : ℝ) (hL : 0 < L) (c : AddCircle (1 : ℝ)) :
    Measurable (fun φ : AddCircle (1 : ℝ) ↦ ENNReal.ofReal (1 / (1 + L * ‖φ - c‖) ^ 2)) := by
  have hcont : Continuous (fun φ : AddCircle (1 : ℝ) ↦ 1 / (1 + L * ‖φ - c‖) ^ 2) :=
    continuous_const.div
      ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).norm)).pow
        2)
      fun φ ↦ ne_of_gt (sq_pos_of_pos (by have := norm_nonneg (φ - c); positivity))
  exact hcont.measurable.ennreal_ofReal

private lemma dist_half_wavInterval_le (e : WavIdx) {t : ℝ} (ht : t ∈ wavInterval e) :
    dist ((t / 2 : ℝ) : AddCircle (1 : ℝ)) ((wavCenter e : ℝ) : AddCircle (1 : ℝ)) ≤
      1 / (scaleLen e.1.1 : ℝ) ∧
    dist ((-(t / 2) : ℝ) : AddCircle (1 : ℝ)) ((-(wavCenter e) : ℝ) : AddCircle (1 : ℝ)) ≤
      1 / (scaleLen e.1.1 : ℝ) := by
  set L : ℝ := (scaleLen e.1.1 : ℝ)
  have hL : 0 < L := Nat.cast_pos.mpr (scaleLen_pos _)
  have hdiff : |t / 2 - wavCenter e| ≤ 1 / (4 * L) := by
    rw [wavInterval_def, Set.mem_Ico] at ht
    rw [abs_le]
    have hlo : (e.1.2 : ℝ) / (2 * L) ≤ t / 2 := by
      have := ht.1; rw [div_eq_mul_inv] at this ⊢
      calc (e.1.2 : ℝ) * (2 * L)⁻¹ = ((e.1.2 : ℝ) * L⁻¹) / 2 := by ring
      _ ≤ t / 2 := by linarith
    have hhi : t / 2 ≤ ((e.1.2 : ℝ) + 1) / (2 * L) := by
      have := ht.2.le; rw [div_eq_mul_inv] at this ⊢
      calc t / 2 ≤ (((e.1.2 : ℝ) + 1) * L⁻¹) / 2 := by linarith
      _ = ((e.1.2 : ℝ) + 1) * (2 * L)⁻¹ := by ring
    constructor
    · have hsub : wavCenter e - (e.1.2 : ℝ) / (2 * L) = 1 / (4 * L) := by
        dsimp [wavCenter, L]; field_simp [hL.ne']; ring
      linarith
    · have hsub : ((e.1.2 : ℝ) + 1) / (2 * L) - wavCenter e = 1 / (4 * L) := by
        dsimp [wavCenter, L]; field_simp [hL.ne']; ring
      linarith
  have hle_half : |t / 2 - wavCenter e| ≤ |(1 : ℝ)| / 2 := by
    have hL4 : (4 : ℝ) ≤ L := by dsimp [L]; exact_mod_cast scaleLen_ge_four _
    have : 1 / (4 * L) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [abs_one]; linarith
  have hdist1 : dist ((t / 2 : ℝ) : AddCircle (1 : ℝ)) ((wavCenter e : ℝ) : AddCircle (1 : ℝ)) =
      |t / 2 - wavCenter e| := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr hle_half
  have h14 : 1 / (4 * L) ≤ 1 / L := one_div_le_one_div_of_le hL (by linarith)
  have hdist2 : dist ((-(t / 2) : ℝ) : AddCircle (1 : ℝ))
      ((-(wavCenter e) : ℝ) : AddCircle (1 : ℝ)) =
      dist ((t / 2 : ℝ) : AddCircle (1 : ℝ)) ((wavCenter e : ℝ) : AddCircle (1 : ℝ)) := by
    rw [dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub,
      show -(t / 2) - -(wavCenter e) = -(t / 2 - wavCenter e) by ring,
      QuotientAddGroup.mk_neg, norm_neg]
  exact ⟨by rw [hdist1]; linarith, by rw [hdist2, hdist1]; linarith⟩

private lemma exists_pointwise_scale_succ_bound {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (S : Finset WavIdx) (c : WavIdx → H)
      (j k : ℕ) (hk : k < scaleLen (j + 1)),
      let e : WavIdx := ⟨(j + 1, k), hk⟩
      e ∈ S → ∀ t ∈ wavInterval e,
        ENNReal.ofReal ((scaleLen (j + 1) : ℝ) * ‖c e‖ ^ 2) ≤
          ENNReal.ofReal K *
            (TauCeti.uncenteredMaximalFunction unitCircleMeasure
              (fun ω ↦ ENNReal.ofReal (radialSliceFun j (wavSum S c) ω ^ q))
              ((t / 2 : ℝ) : AddCircle (1 : ℝ)) ^ (2 / q) +
             TauCeti.uncenteredMaximalFunction unitCircleMeasure
              (fun ω ↦ ENNReal.ofReal (radialSliceFun j (wavSum S c) ω ^ q))
              ((-(t / 2) : ℝ) : AddCircle (1 : ℝ)) ^ (2 / q)) := by
  set M : ℕ := Nat.ceil (2 / q) + 2
  obtain ⟨Cw, hCw_nn, hCw⟩ := exists_wavDualKer_decay M
  set K0 : ℝ := 32 * (Cw + 1) * (128 : ℝ) ^ (1 / q)
  refine ⟨4 * K0 ^ 2, by positivity, fun {H} _ _ _ S c j k hk heS t ht ↦ ?_⟩
  set e : WavIdx := ⟨(j + 1, k), hk⟩
  set L : ℝ := (scaleLen (j + 1) : ℝ)
  set s : ℝ := 1 - 1 / L
  have hL_pos : 0 < L := Nat.cast_pos.mpr (scaleLen_pos (j + 1))
  set F : ℂ → H := wavSum S c
  set Mp : ℝ≥0∞ := TauCeti.uncenteredMaximalFunction unitCircleMeasure
    (fun ω ↦ ENNReal.ofReal (radialSliceFun j F ω ^ q)) ((t / 2 : ℝ) : AddCircle (1 : ℝ)) ^ (1 / q)
  set Mm : ℝ≥0∞ := TauCeti.uncenteredMaximalFunction unitCircleMeasure
    (fun ω ↦ ENNReal.ofReal (radialSliceFun j F ω ^ q))
    ((-(t / 2) : ℝ) : AddCircle (1 : ℝ)) ^ (1 / q)
  obtain ⟨hd1, hd2⟩ := dist_half_wavInterval_le e ht
  have hM_ge : 2 / q + 2 ≤ (M : ℝ) := by
    have : 2 / q ≤ (Nat.ceil (2 / q) : ℝ) := Nat.le_ceil _
    dsimp [M]; push_cast; linarith
  have hpow_drop : ∀ u : ℝ, 0 ≤ u →
      (1 / (1 + u) ^ M) * (1 + u) ^ (2 / q) ≤ 1 / (1 + u) ^ 2 := fun u hu ↦ by
    have h1 : (1 : ℝ) ≤ 1 + u := by linarith
    have hpos : 0 < 1 + u := by linarith
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [← Real.rpow_natCast (1 + u) 2, ← Real.rpow_natCast (1 + u) M,
      ← Real.rpow_add hpos]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num; linarith)
  have hrec := wavCoeff_eq_integral_deriv_wavSum S c hk heS
  have hnorm_le : ‖c e‖ ≤ ∫ φ : AddCircle (1 : ℝ),
      ‖wavDualKer e φ‖ * ‖deriv F ((s : ℂ) * circleChar φ)‖ ∂unitCircleMeasure := by
    rw [hrec]
    calc
      ‖∫ φ, starRingEnd ℂ (wavDualKer e φ) • deriv F ((s : ℂ) * circleChar φ)
          ∂unitCircleMeasure‖
          ≤ ∫ φ, ‖starRingEnd ℂ (wavDualKer e φ) • deriv F ((s : ℂ) * circleChar φ)‖
              ∂unitCircleMeasure := norm_integral_le_integral_norm _
      _ = ∫ φ, ‖wavDualKer e φ‖ * ‖deriv F ((s : ℂ) * circleChar φ)‖ ∂unitCircleMeasure := by
            congr 1; funext φ; rw [norm_smul, Complex.norm_conj]
  have hdF_cont : Continuous (deriv F) := (differentiable_deriv_wavSum S c).continuous
  have hint_prod : Integrable (fun φ : AddCircle (1 : ℝ) ↦
      ‖wavDualKer e φ‖ * ‖deriv F ((s : ℂ) * circleChar φ)‖) unitCircleMeasure :=
    ((continuous_wavDualKer e).norm.mul
      (hdF_cont.comp (continuous_const.mul continuous_circleChar)).norm)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt_φ : ∀ φ : AddCircle (1 : ℝ),
      ENNReal.ofReal (‖wavDualKer e φ‖ * ‖deriv F ((s : ℂ) * circleChar φ)‖) ≤
        ENNReal.ofReal ((Cw + 1) * (128 : ℝ) ^ (1 / q) * 4 * Real.sqrt L) *
          (ENNReal.ofReal (1 / (1 + L * ‖φ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ 2) * Mp +
           ENNReal.ofReal (1 / (1 + L * ‖φ - (-(wavCenter e : ℝ) : AddCircle (1 : ℝ))‖) ^ 2) *
             Mm) := by
    intro φ
    have hker := hCw j k hk φ
    have hker' : ‖wavDualKer e φ‖ ≤
        (Cw + 1) / Real.sqrt L *
          (1 / (1 + L * ‖φ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ M +
           1 / (1 + L * ‖φ - (-(wavCenter e : ℝ) : AddCircle (1 : ℝ))‖) ^ M) := by
      have hsub_eq : φ - (-(wavCenter e : ℝ) : AddCircle (1 : ℝ)) =
          φ + (wavCenter e : AddCircle (1 : ℝ)) := sub_neg_eq_add _ _
      rw [hsub_eq]
      exact hker.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) (by positivity))
    have hd_p := ofReal_norm_deriv_le_uncenteredMaximal S c hq0 hq2 j hd1 φ
    have hd_m := ofReal_norm_deriv_le_uncenteredMaximal S c hq0 hq2 j hd2 φ
    have hcoef_eq : ((Cw + 1) / Real.sqrt L) * ((128 : ℝ) ^ (1 / q) * (4 * L)) =
        (Cw + 1) * (128 : ℝ) ^ (1 / q) * 4 * Real.sqrt L := by
      have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
      have hne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
      field_simp [hne]; nlinarith [hsqL]
    have hterm1 : ENNReal.ofReal (((Cw + 1) / Real.sqrt L) *
          (1 / (1 + L * ‖φ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ M)) *
          ENNReal.ofReal ‖deriv F ((s : ℂ) * circleChar φ)‖ ≤
        ENNReal.ofReal ((Cw + 1) * (128 : ℝ) ^ (1 / q) * 4 * Real.sqrt L) *
          (ENNReal.ofReal (1 / (1 + L * ‖φ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ 2) * Mp) := by
      calc
        _ ≤ ENNReal.ofReal (((Cw + 1) / Real.sqrt L) *
              (1 / (1 + L * ‖φ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ M)) *
              (ENNReal.ofReal ((128 : ℝ) ^ (1 / q) * (4 * L) *
                (1 + L * ‖φ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ (2 / q)) * Mp) :=
              mul_le_mul_right hd_p _
        _ = ENNReal.ofReal (((Cw + 1) / Real.sqrt L) * ((128 : ℝ) ^ (1 / q) * (4 * L)) *
              ((1 / (1 + L * ‖φ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ M) *
                (1 + L * ‖φ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ (2 / q))) * Mp := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2; ring
        _ ≤ ENNReal.ofReal ((Cw + 1) * (128 : ℝ) ^ (1 / q) * 4 * Real.sqrt L *
              (1 / (1 + L * ‖φ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ 2)) * Mp := by
              rw [hcoef_eq]
              refine mul_le_mul_left (ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left (hpow_drop _ (by positivity)) (by positivity))) _
        _ = _ := by rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    have hterm2 : ENNReal.ofReal (((Cw + 1) / Real.sqrt L) *
          (1 / (1 + L * ‖φ - (-(wavCenter e : ℝ) : AddCircle (1 : ℝ))‖) ^ M)) *
          ENNReal.ofReal ‖deriv F ((s : ℂ) * circleChar φ)‖ ≤
        ENNReal.ofReal ((Cw + 1) * (128 : ℝ) ^ (1 / q) * 4 * Real.sqrt L) *
          (ENNReal.ofReal
            (1 / (1 + L * ‖φ - (-(wavCenter e : ℝ) : AddCircle (1 : ℝ))‖) ^ 2) * Mm) := by
      calc
        _ ≤ ENNReal.ofReal (((Cw + 1) / Real.sqrt L) *
              (1 / (1 + L * ‖φ - (-(wavCenter e : ℝ) : AddCircle (1 : ℝ))‖) ^ M)) *
              (ENNReal.ofReal ((128 : ℝ) ^ (1 / q) * (4 * L) *
                (1 + L * ‖φ - (-(wavCenter e : ℝ) : AddCircle (1 : ℝ))‖) ^ (2 / q)) * Mm) :=
              mul_le_mul_right hd_m _
        _ = ENNReal.ofReal (((Cw + 1) / Real.sqrt L) * ((128 : ℝ) ^ (1 / q) * (4 * L)) *
              ((1 / (1 + L * ‖φ - (-(wavCenter e : ℝ) : AddCircle (1 : ℝ))‖) ^ M) *
                (1 + L * ‖φ - (-(wavCenter e : ℝ) : AddCircle (1 : ℝ))‖) ^ (2 / q))) * Mm := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
              congr 2; ring
        _ ≤ ENNReal.ofReal ((Cw + 1) * (128 : ℝ) ^ (1 / q) * 4 * Real.sqrt L *
              (1 / (1 + L * ‖φ - (-(wavCenter e : ℝ) : AddCircle (1 : ℝ))‖) ^ 2)) * Mm := by
              rw [hcoef_eq]
              refine mul_le_mul_left (ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left (hpow_drop _ (by positivity)) (by positivity))) _
        _ = _ := by rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    calc
      ENNReal.ofReal (‖wavDualKer e φ‖ * ‖deriv F ((s : ℂ) * circleChar φ)‖)
          = ENNReal.ofReal ‖wavDualKer e φ‖ *
              ENNReal.ofReal ‖deriv F ((s : ℂ) * circleChar φ)‖ :=
            ENNReal.ofReal_mul (norm_nonneg _)
      _ ≤ (ENNReal.ofReal (((Cw + 1) / Real.sqrt L) *
            (1 / (1 + L * ‖φ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ M)) +
           ENNReal.ofReal (((Cw + 1) / Real.sqrt L) *
            (1 / (1 + L * ‖φ - (-(wavCenter e : ℝ) : AddCircle (1 : ℝ))‖) ^ M))) *
            ENNReal.ofReal ‖deriv F ((s : ℂ) * circleChar φ)‖ := by
            refine mul_le_mul_left ?_ _
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
            exact ENNReal.ofReal_le_ofReal hker'
      _ = _ := add_mul _ _ _
      _ ≤ _ := by rw [mul_add]; exact add_le_add hterm1 hterm2
  have hmeas_w1 : Measurable (fun φ : AddCircle (1 : ℝ) ↦
      ENNReal.ofReal (1 / (1 + L * ‖φ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ 2) * Mp) :=
    (measurable_inv_one_add_sq L hL_pos _).mul_const Mp
  have hce_bound : ENNReal.ofReal (Real.sqrt L * ‖c e‖) ≤ ENNReal.ofReal K0 * (Mp + Mm) := by
    have hce_lint : ENNReal.ofReal ‖c e‖ ≤
        ENNReal.ofReal ((Cw + 1) * (128 : ℝ) ^ (1 / q) * 4 * Real.sqrt L) *
          (ENNReal.ofReal (8 / L) * Mp + ENNReal.ofReal (8 / L) * Mm) := by
      calc
        ENNReal.ofReal ‖c e‖
            ≤ ENNReal.ofReal (∫ φ, ‖wavDualKer e φ‖ * ‖deriv F ((s : ℂ) * circleChar φ)‖
                ∂unitCircleMeasure) := ENNReal.ofReal_le_ofReal hnorm_le
        _ = ∫⁻ φ, ENNReal.ofReal (‖wavDualKer e φ‖ * ‖deriv F ((s : ℂ) * circleChar φ)‖)
              ∂unitCircleMeasure :=
              ofReal_integral_eq_lintegral_ofReal hint_prod
                (Eventually.of_forall fun _ ↦ by positivity)
        _ ≤ ∫⁻ φ, ENNReal.ofReal ((Cw + 1) * (128 : ℝ) ^ (1 / q) * 4 * Real.sqrt L) *
              (ENNReal.ofReal (1 / (1 + L * ‖φ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ 2) * Mp +
               ENNReal.ofReal
                 (1 / (1 + L * ‖φ - (-(wavCenter e : ℝ) : AddCircle (1 : ℝ))‖) ^ 2) * Mm)
              ∂unitCircleMeasure := lintegral_mono hpt_φ
        _ = ENNReal.ofReal ((Cw + 1) * (128 : ℝ) ^ (1 / q) * 4 * Real.sqrt L) *
              (∫⁻ φ, ENNReal.ofReal (1 / (1 + L * ‖φ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ 2) *
                Mp ∂unitCircleMeasure +
               ∫⁻ φ, ENNReal.ofReal
                 (1 / (1 + L * ‖φ - (-(wavCenter e : ℝ) : AddCircle (1 : ℝ))‖) ^ 2) * Mm
                 ∂unitCircleMeasure) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmeas_w1]
        _ ≤ _ := by
              refine mul_le_mul_right (add_le_add ?_ ?_) _
              · rw [lintegral_mul_const _ (measurable_inv_one_add_sq L hL_pos _)]
                exact mul_le_mul_left (lintegral_inv_one_add_sq_le L hL_pos _) Mp
              · rw [lintegral_mul_const _ (measurable_inv_one_add_sq L hL_pos _)]
                exact mul_le_mul_left (lintegral_inv_one_add_sq_le L hL_pos _) Mm
    calc
      ENNReal.ofReal (Real.sqrt L * ‖c e‖)
          = ENNReal.ofReal (Real.sqrt L) * ENNReal.ofReal ‖c e‖ :=
            ENNReal.ofReal_mul (Real.sqrt_nonneg L)
      _ ≤ ENNReal.ofReal (Real.sqrt L) *
            (ENNReal.ofReal ((Cw + 1) * (128 : ℝ) ^ (1 / q) * 4 * Real.sqrt L) *
              (ENNReal.ofReal (8 / L) * (Mp + Mm))) := by
            rw [mul_add]; exact mul_le_mul_right hce_lint _
      _ = ENNReal.ofReal (Real.sqrt L * ((Cw + 1) * (128 : ℝ) ^ (1 / q) * 4 * Real.sqrt L) *
            (8 / L)) * (Mp + Mm) := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg L),
              ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal K0 * (Mp + Mm) := by
            congr 2
            have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
            dsimp only [K0]
            have : Real.sqrt L * ((Cw + 1) * (128 : ℝ) ^ (1 / q) * 4 * Real.sqrt L) * (8 / L) =
                32 * (Cw + 1) * (128 : ℝ) ^ (1 / q) * ((Real.sqrt L * Real.sqrt L) / L) := by ring
            rw [this, hsqL, div_self hL_pos.ne', mul_one]
  -- Square both sides
  have hsq_enn := ENNReal.rpow_le_rpow hce_bound (show (0 : ℝ) ≤ 2 by norm_num)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    Real.rpow_two, mul_pow, Real.sq_sqrt hL_pos.le,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two] at hsq_enn
  have hadd_sq : (Mp + Mm) ^ (2 : ℝ) ≤ 4 * (Mp ^ (2 : ℝ) + Mm ^ (2 : ℝ)) := by
    have hle : Mp + Mm ≤ 2 * max Mp Mm := by
      rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
    calc
      (Mp + Mm) ^ (2 : ℝ) ≤ (2 * max Mp Mm) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hle (by norm_num)
      _ = (2 : ℝ≥0∞) ^ (2 : ℝ) * (max Mp Mm) ^ (2 : ℝ) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = 4 * (max Mp Mm) ^ (2 : ℝ) := by norm_num
      _ ≤ 4 * (Mp ^ (2 : ℝ) + Mm ^ (2 : ℝ)) := by
            refine mul_le_mul_right ?_ 4
            rcases le_total Mp Mm with h | h
            · rw [max_eq_right h]; exact le_add_self
            · rw [max_eq_left h]; exact le_self_add
  have hMp2 : Mp ^ (2 : ℝ) =
      TauCeti.uncenteredMaximalFunction unitCircleMeasure
        (fun ω ↦ ENNReal.ofReal (radialSliceFun j F ω ^ q))
        ((t / 2 : ℝ) : AddCircle (1 : ℝ)) ^ (2 / q) := by
    dsimp only [Mp]
    rw [← ENNReal.rpow_mul, show (1 / q) * 2 = 2 / q by ring]
  have hMm2 : Mm ^ (2 : ℝ) =
      TauCeti.uncenteredMaximalFunction unitCircleMeasure
        (fun ω ↦ ENNReal.ofReal (radialSliceFun j F ω ^ q))
        ((-(t / 2) : ℝ) : AddCircle (1 : ℝ)) ^ (2 / q) := by
    dsimp only [Mm]
    rw [← ENNReal.rpow_mul, show (1 / q) * 2 = 2 / q by ring]
  calc
    ENNReal.ofReal (L * ‖c e‖ ^ 2)
        ≤ ENNReal.ofReal (K0 ^ 2) * (Mp + Mm) ^ (2 : ℝ) := hsq_enn
    _ ≤ ENNReal.ofReal (K0 ^ 2) * (4 * (Mp ^ (2 : ℝ) + Mm ^ (2 : ℝ))) :=
          mul_le_mul_right hadd_sq _
    _ = ENNReal.ofReal (4 * K0 ^ 2) * (Mp ^ (2 : ℝ) + Mm ^ (2 : ℝ)) := by
          rw [← mul_assoc, mul_comm _ (4 : ℝ≥0∞), ← ENNReal.ofReal_ofNat 4,
            ← ENNReal.ofReal_mul (by norm_num)]
    _ = _ := by rw [hMp2, hMm2]

end RadialSliceAndPoisson

/-! ### Section 2: Factor-of-2 Change of Variables and Main Upper Bound -/

section MainUpperBound

private lemma lintegral_Ico_comp_half_le {g : AddCircle (1 : ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t in Set.Ico (0 : ℝ) 1, g ((t / 2 : ℝ) : AddCircle (1 : ℝ)) ≤
      2 * ∫⁻ θ : AddCircle (1 : ℝ), g θ ∂unitCircleMeasure := by
  let h : ℝ → ℝ≥0∞ :=
    (Set.Ioo (0 : ℝ) (1 / 2)).indicator (fun u ↦ g (u : AddCircle (1 : ℝ)))
  have hh_meas : Measurable h :=
    (hg.comp (AddCircle.continuous_mk' 1).measurable).indicator measurableSet_Ioo
  have hpre : ∀ t : ℝ,
      (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ g ((t / 2 : ℝ) : AddCircle (1 : ℝ))) t =
        h ((1 / 2 : ℝ) * t) := fun t ↦ by
    dsimp only [h]
    have hiff : t ∈ Set.Ioo (0 : ℝ) 1 ↔ (1 / 2 : ℝ) * t ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
      simp only [Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hiff.mp ht)]
      congr 2; ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hiff.mpr ht)]
  have hmap : ∫⁻ t, h ((1 / 2 : ℝ) * t) = 2 * ∫⁻ u, h u := by
    have ha : (1 / 2 : ℝ) ≠ 0 := by norm_num
    have hm := lintegral_map hh_meas (measurable_const_mul (1 / 2 : ℝ)) (μ := volume)
    rw [Real.map_volume_mul_left ha, lintegral_smul_measure] at hm
    have h2 : ENNReal.ofReal |(1 / 2 : ℝ)⁻¹| = 2 := by norm_num
    rw [h2] at hm
    exact hm.symm
  calc
    ∫⁻ t in Set.Ico (0 : ℝ) 1, g ((t / 2 : ℝ) : AddCircle (1 : ℝ))
        = ∫⁻ t in Set.Ioo (0 : ℝ) 1, g ((t / 2 : ℝ) : AddCircle (1 : ℝ)) := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
    _ = ∫⁻ t, (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ g ((t / 2 : ℝ) : AddCircle (1 : ℝ))) t :=
          (lintegral_indicator measurableSet_Ioo _).symm
    _ = ∫⁻ t, h ((1 / 2 : ℝ) * t) := lintegral_congr hpre
    _ = 2 * ∫⁻ u, h u := hmap
    _ = 2 * ∫⁻ u in Set.Ioo (0 : ℝ) (1 / 2), g (u : AddCircle (1 : ℝ)) := by
          rw [lintegral_indicator measurableSet_Ioo]
    _ ≤ 2 * ∫⁻ u in Set.Ioc (0 : ℝ) (0 + 1), g (u : AddCircle (1 : ℝ)) :=
          mul_le_mul_right (lintegral_mono_set
            (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right (by norm_num)))) 2
    _ = 2 * ∫⁻ θ : AddCircle (1 : ℝ), g θ ∂unitCircleMeasure := by
          rw [AddCircle.lintegral_preimage (T := (1 : ℝ)) 0, unitCircleMeasure_eq_volume]

private lemma lintegral_Ico_comp_neg_half_le {g : AddCircle (1 : ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t in Set.Ico (0 : ℝ) 1, g ((-(t / 2) : ℝ) : AddCircle (1 : ℝ)) ≤
      2 * ∫⁻ θ : AddCircle (1 : ℝ), g θ ∂unitCircleMeasure := by
  let h : ℝ → ℝ≥0∞ :=
    (Set.Ioo (-1 / 2 : ℝ) 0).indicator (fun u ↦ g (u : AddCircle (1 : ℝ)))
  have hh_meas : Measurable h :=
    (hg.comp (AddCircle.continuous_mk' 1).measurable).indicator measurableSet_Ioo
  have hpre : ∀ t : ℝ,
      (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ g ((-(t / 2) : ℝ) : AddCircle (1 : ℝ))) t =
        h ((-1 / 2 : ℝ) * t) := fun t ↦ by
    dsimp only [h]
    have hiff : t ∈ Set.Ioo (0 : ℝ) 1 ↔ (-1 / 2 : ℝ) * t ∈ Set.Ioo (-1 / 2 : ℝ) 0 := by
      simp only [Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hiff.mp ht)]
      congr 2; ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (mt hiff.mpr ht)]
  have hmap : ∫⁻ t, h ((-1 / 2 : ℝ) * t) = 2 * ∫⁻ u, h u := by
    have ha : (-1 / 2 : ℝ) ≠ 0 := by norm_num
    have hm := lintegral_map hh_meas (measurable_const_mul (-1 / 2 : ℝ)) (μ := volume)
    rw [Real.map_volume_mul_left ha, lintegral_smul_measure] at hm
    have h2 : ENNReal.ofReal |(-1 / 2 : ℝ)⁻¹| = 2 := by norm_num
    rw [h2] at hm
    exact hm.symm
  calc
    ∫⁻ t in Set.Ico (0 : ℝ) 1, g ((-(t / 2) : ℝ) : AddCircle (1 : ℝ))
        = ∫⁻ t in Set.Ioo (0 : ℝ) 1, g ((-(t / 2) : ℝ) : AddCircle (1 : ℝ)) := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
    _ = ∫⁻ t, (Set.Ioo (0 : ℝ) 1).indicator (fun t ↦ g ((-(t / 2) : ℝ) : AddCircle (1 : ℝ))) t :=
          (lintegral_indicator measurableSet_Ioo _).symm
    _ = ∫⁻ t, h ((-1 / 2 : ℝ) * t) := lintegral_congr hpre
    _ = 2 * ∫⁻ u, h u := hmap
    _ = 2 * ∫⁻ u in Set.Ioo (-1 / 2 : ℝ) 0, g (u : AddCircle (1 : ℝ)) := by
          rw [lintegral_indicator measurableSet_Ioo]
    _ ≤ 2 * ∫⁻ u in Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1), g (u : AddCircle (1 : ℝ)) :=
          mul_le_mul_right (lintegral_mono_set
            (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right (by norm_num)))) 2
    _ = 2 * ∫⁻ θ : AddCircle (1 : ℝ), g θ ∂unitCircleMeasure := by
          rw [AddCircle.lintegral_preimage (T := (1 : ℝ)) (-1 / 2), unitCircleMeasure_eq_volume]

private lemma add_rpow_le_two_rpow_mul {r : ℝ} (hr : 0 < r) (a b : ℝ≥0∞) :
    (a + b) ^ r ≤ ENNReal.ofReal ((2 : ℝ) ^ r) * (a ^ r + b ^ r) := by
  have hle : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc
    (a + b) ^ r ≤ (2 * max a b) ^ r := ENNReal.rpow_le_rpow hle hr.le
    _ = (2 : ℝ≥0∞) ^ r * (max a b) ^ r := ENNReal.mul_rpow_of_nonneg _ _ hr.le
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ r) * (a ^ r + b ^ r) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg zero_le_two hr.le, ENNReal.ofReal_ofNat]
          refine mul_le_mul_right ?_ _
          rcases le_total a b with h | h
          · rw [max_eq_right h]; exact le_add_self
          · rw [max_eq_left h]; exact le_self_add

private lemma real_add_rpow_le_two_rpow_mul {r : ℝ} (hr : 0 < r) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have hle : a + b ≤ 2 * max a b := by
    linarith [le_max_left a b, le_max_right a b]
  calc
    (a + b) ^ r ≤ (2 * max a b) ^ r := Real.rpow_le_rpow (by linarith) hle hr.le
    _ = (2 : ℝ) ^ r * (max a b) ^ r := Real.mul_rpow zero_le_two (le_trans ha (le_max_left a b))
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total a b with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha r]
          · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb r]

/-- **Uniform 1D Hilbert-space-valued wavelet square-function upper bound**: for every `0 < p < 2`,
there exists `C > 0` depending only on `p` such that for every complex Hilbert space `H`, every
finite support `S : Finset WavIdx`, and every `c : WavIdx → H`,
`∫_{0}^{1} wavSqFun S c t ^ p dt ≤ C * ∫ ‖wavSum S c (circleChar θ)‖ ^ p ∂unitCircleMeasure`. -/
theorem exists_integral_wavSqFun_rpow_le {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (S : Finset WavIdx) (c : WavIdx → H),
      ∫ t in Set.Ico (0 : ℝ) 1, wavSqFun S c t ^ p ≤
        C * ∫ θ : AddCircle (1 : ℝ), ‖wavSum S c (circleChar θ)‖ ^ p ∂unitCircleMeasure := by
  set q : ℝ := p / 2
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq2 : q < 2 := by dsimp [q]; linarith
  obtain ⟨K, hK_pos, hK⟩ := exists_pointwise_scale_succ_bound hq0 hq2
  have hr_gt1 : 1 < 4 / p := by rw [one_lt_div hp0]; linarith
  obtain ⟨Cfs, hCfs_pos, hCfs⟩ :=
    feffermanStein_circle (ι := ℕ) (F := ℝ≥0∞) (p := (2 : ℝ)) (r := 4 / p) (by norm_num) hr_gt1
  obtain ⟨Clp, hClp_pos, hClp⟩ := exists_integral_gFun_rpow_le hp0 hp2
  set C0 : ℝ := 3 * (320 : ℝ) ^ p
  set Cpos : ℝ := 4 * (2 * K) ^ q * (Cfs : ℝ) ^ 2 * Clp
  set C : ℝ := (2 : ℝ) ^ q * (C0 + Cpos)
  refine ⟨C, by positivity, fun {H} _ _ _ S c ↦ ?_⟩
  classical
  set F : ℂ → H := wavSum S c
  set I : ℝ := ∫ θ : AddCircle (1 : ℝ), ‖F (circleChar θ)‖ ^ p ∂unitCircleMeasure
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  set S0 : Finset WavIdx := S.filter (fun e ↦ e.1.1 = 0)
  set Spos : Finset WavIdx := S.filter (fun e ↦ e.1.1 ≠ 0)
  have hS_split : ∀ t : ℝ, wavSqFunSq S c t = wavSqFunSq S0 c t + wavSqFunSq Spos c t := fun t ↦
    (Finset.sum_filter_add_sum_filter_not S (fun e : WavIdx ↦ e.1.1 = 0) _).symm
  have hpow : ∀ (T : Finset WavIdx) (t : ℝ), wavSqFun T c t ^ p = wavSqFunSq T c t ^ q := by
    intro T t
    rw [← wavSqFun_sq T c t, ← Real.rpow_natCast (wavSqFun T c t) 2,
      ← Real.rpow_mul (wavSqFun_nonneg T c t)]
    congr 1; dsimp [q]; ring
  have hpt_split : ∀ t : ℝ,
      wavSqFun S c t ^ p ≤ (2 : ℝ) ^ q * (wavSqFun S0 c t ^ p + wavSqFun Spos c t ^ p) := by
    intro t
    rw [hpow S t, hpow S0 t, hpow Spos t, hS_split t]
    exact real_add_rpow_le_two_rpow_mul hq0 (wavSqFunSq_nonneg S0 c t) (wavSqFunSq_nonneg Spos c t)
  -- Part A: Scale-0 bound
  have hbound_S0 : ∫ t in Set.Ico (0 : ℝ) 1, wavSqFun S0 c t ^ p ≤ C0 * I := by
    have hcard_S0 : S0.card ≤ 4 := by
      have hinj : Set.InjOn (fun e : WavIdx ↦ e.1.2) (S0 : Set WavIdx) := by
        intro e1 he1 e2 he2 h12
        have hj1 : e1.1.1 = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp he1)).2
        have hj2 : e2.1.1 = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp he2)).2
        exact Subtype.ext (Prod.ext (hj1.trans hj2.symm) h12)
      have hmaps : Set.MapsTo (fun e : WavIdx ↦ e.1.2) (S0 : Set WavIdx)
          ((Finset.range 4 : Finset ℕ) : Set ℕ) := by
        intro e he
        have hj : e.1.1 = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
        have hk : e.1.2 < 4 := by have := e.2; rwa [hj, scaleLen_zero] at this
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr hk)
      calc
        S0.card ≤ (Finset.range 4).card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = 4 := Finset.card_range 4
    have hpt_S0 : ∀ t ∈ Set.Ico (0 : ℝ) 1, wavSqFun S0 c t ^ p ≤ C0 * I := fun t _ ↦ by
      have hsq : wavSqFunSq S0 c t ≤ (320 : ℝ) ^ 2 * (3 * I) ^ (2 / p) := by
        calc
          wavSqFunSq S0 c t
              ≤ ∑ e ∈ S0, (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2 := wavSqFunSq_le_sum S0 c t
          _ ≤ ∑ _ ∈ S0, (4 * (80 * (3 * I) ^ (1 / p)) ^ 2) := by
                refine Finset.sum_le_sum fun e he ↦ ?_
                have heS : e ∈ S := (Finset.mem_filter.mp he).1
                have hj0 : e.1.1 = 0 := (Finset.mem_filter.mp he).2
                rcases e with ⟨⟨j, k⟩, hk⟩
                dsimp only at hj0
                subst hj0
                have hce := norm_coeff_scale_zero_le S c hp0 hk heS
                rw [scaleLen_zero]
                push_cast
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (by simpa using hce) 2) (by norm_num)
          _ = (S0.card : ℝ) * (4 * (80 * (3 * I) ^ (1 / p)) ^ 2) := by simp
          _ ≤ 4 * (4 * (80 * (3 * I) ^ (1 / p)) ^ 2) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_S0) (by positivity)
          _ = (320 : ℝ) ^ 2 * (3 * I) ^ (2 / p) := by
                rw [mul_pow, ← Real.rpow_natCast ((3 * I) ^ (1 / p)) 2,
                  ← Real.rpow_mul (by positivity),
                  show (1 / p) * ((2 : ℕ) : ℝ) = 2 / p by norm_num; ring]
                ring
      rw [hpow S0 t]
      calc
        wavSqFunSq S0 c t ^ q ≤ ((320 : ℝ) ^ 2 * (3 * I) ^ (2 / p)) ^ q :=
          Real.rpow_le_rpow (wavSqFunSq_nonneg S0 c t) hsq hq0.le
        _ = ((320 : ℝ) ^ 2) ^ q * ((3 * I) ^ (2 / p)) ^ q :=
              Real.mul_rpow (by positivity) (by positivity)
        _ = (320 : ℝ) ^ p * (3 * I) := by
              rw [← Real.rpow_natCast (320 : ℝ) 2, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_mul (by positivity)]
              have h1 : ((2 : ℕ) : ℝ) * q = p := by dsimp [q]; ring
              have h2 : (2 / p) * q = 1 := by dsimp [q]; field_simp [hp0.ne']
              rw [h1, h2, Real.rpow_one]
        _ = C0 * I := by dsimp [C0]; ring
    calc
      ∫ t in Set.Ico (0 : ℝ) 1, wavSqFun S0 c t ^ p
          ≤ ∫ _ in Set.Ico (0 : ℝ) 1, (C0 * I) :=
            setIntegral_mono_on (integrableOn_wavSqFun_rpow S0 c hp0)
              (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
              measurableSet_Ico hpt_S0
      _ = C0 * I := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ico]
            norm_num
  -- Part B: Positive scales bound via Fefferman-Stein + Littlewood-Paley
  have hbound_Spos : ∫ t in Set.Ico (0 : ℝ) 1, wavSqFun Spos c t ^ p ≤ Cpos * I := by
    set N : ℕ := Spos.sup (fun e ↦ e.1.1)
    set R : ℝ := 1 - 1 / (4 * (scaleLen (N + 1) : ℝ))
    have hR0 : 0 ≤ R := by
      have hL4 : (4 : ℝ) ≤ (scaleLen (N + 1) : ℝ) := by exact_mod_cast scaleLen_ge_four (N + 1)
      have : 1 / (4 * (scaleLen (N + 1) : ℝ)) ≤ 1 / 16 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      dsimp [R]; linarith
    have hR1 : R < 1 := by
      have hpos : (0 : ℝ) < 1 / (4 * (scaleLen (N + 1) : ℝ)) := by
        have := scaleLen_pos (N + 1); positivity
      dsimp [R]; linarith
    let f : ℕ → AddCircle (1 : ℝ) → ℝ≥0∞ := fun j ω ↦
      if j < N then ENNReal.ofReal (radialSliceFun j F ω ^ q) else 0
    have hf_meas : ∀ j : ℕ, AEMeasurable (fun ω ↦ ‖f j ω‖ₑ) unitCircleMeasure := by
      intro j
      simp only [eNorm_eq_self]
      dsimp only [f]
      split_ifs with hj
      · have hcont_A := continuous_radialSliceFun j S c
        exact ((hcont_A.rpow_const fun _ ↦ Or.inr hq0.le).measurable.ennreal_ofReal).aemeasurable
      · exact measurable_const.aemeasurable
    -- Pointwise domination of wavSqFunSq Spos c t by Finset.range N maximal sum
    have hpt_Spos : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ENNReal.ofReal (wavSqFun Spos c t ^ p) ≤
          ENNReal.ofReal ((2 * K) ^ q) *
            ((∑' j : ℕ, TauCeti.uncenteredMaximalFunction unitCircleMeasure (f j)
                ((t / 2 : ℝ) : AddCircle (1 : ℝ)) ^ (4 / p)) ^ q +
             (∑' j : ℕ, TauCeti.uncenteredMaximalFunction unitCircleMeasure (f j)
                ((-(t / 2) : ℝ) : AddCircle (1 : ℝ)) ^ (4 / p)) ^ q) := by
      intro t ht
      have hbi : Spos = (Finset.range N).biUnion (fun j ↦ Spos.filter (fun e ↦ e.1.1 = j + 1)) := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro he
          have hne : e.1.1 ≠ 0 := (Finset.mem_filter.mp he).2
          have hle : e.1.1 ≤ N := Finset.le_sup (f := fun x : WavIdx ↦ x.1.1) he
          exact ⟨e.1.1 - 1, by omega, he, by omega⟩
        · rintro ⟨_, _, he, _⟩; exact he
      have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ)
          (fun j ↦ Spos.filter (fun e ↦ e.1.1 = j + 1)) := by
        intro j1 _ j2 _ hne
        refine Finset.disjoint_left.mpr fun e h1 h2 ↦ hne ?_
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
      have hsum_j : ∀ j ∈ Finset.range N,
          ENNReal.ofReal (∑ e ∈ Spos.filter (fun e ↦ e.1.1 = j + 1),
            (wavInterval e).indicator (fun _ ↦ (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) t) ≤
          ENNReal.ofReal K *
            (TauCeti.uncenteredMaximalFunction unitCircleMeasure (f j)
                ((t / 2 : ℝ) : AddCircle (1 : ℝ)) ^ (4 / p) +
             TauCeti.uncenteredMaximalFunction unitCircleMeasure (f j)
                ((-(t / 2) : ℝ) : AddCircle (1 : ℝ)) ^ (4 / p)) := by
        intro j hj
        have hjN : j < N := Finset.mem_range.mp hj
        set Sj := Spos.filter (fun e ↦ e.1.1 = j + 1)
        by_cases hex : ∃ e ∈ Sj, t ∈ wavInterval e
        · obtain ⟨e0, he0_Sj, ht0⟩ := hex
          have huniq : ∀ e ∈ Sj, e ≠ e0 → t ∉ wavInterval e := by
            intro e he hne hte
            have hj1 : e.1.1 = j + 1 := (Finset.mem_filter.mp he).2
            have hj0 : e0.1.1 = j + 1 := (Finset.mem_filter.mp he0_Sj).2
            have hL_pos : (0 : ℝ) < (scaleLen (j + 1) : ℝ) :=
              Nat.cast_pos.mpr (scaleLen_pos (j + 1))
            rw [wavInterval_def, hj1, Set.mem_Ico] at hte
            rw [wavInterval_def, hj0, Set.mem_Ico] at ht0
            have h1 : (e.1.2 : ℝ) < (e0.1.2 : ℝ) + 1 := by
              have := hte.1.trans_lt ht0.2
              exact (div_lt_div_iff_of_pos_right hL_pos).mp this
            have h2 : (e0.1.2 : ℝ) < (e.1.2 : ℝ) + 1 := by
              have := ht0.1.trans_lt hte.2
              exact (div_lt_div_iff_of_pos_right hL_pos).mp this
            have hk_eq : e.1.2 = e0.1.2 := by
              have h1n : e.1.2 < e0.1.2 + 1 := by exact_mod_cast h1
              have h2n : e0.1.2 < e.1.2 + 1 := by exact_mod_cast h2
              omega
            exact hne (Subtype.ext (Prod.ext (hj1.trans hj0.symm) hk_eq))
          have hsingle : ∑ e ∈ Sj,
              (wavInterval e).indicator (fun _ ↦ (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) t =
              (scaleLen e0.1.1 : ℝ) * ‖c e0‖ ^ 2 := by
            rw [Finset.sum_eq_single e0]
            · exact Set.indicator_of_mem ht0 _
            · intro e he hne; exact Set.indicator_of_notMem (huniq e he hne) _
            · intro hnot; exact absurd he0_Sj hnot
          rw [hsingle]
          have he0_S : e0 ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp he0_Sj).1).1
          have hj0 : e0.1.1 = j + 1 := (Finset.mem_filter.mp he0_Sj).2
          rcases e0 with ⟨⟨j', k⟩, hk⟩
          dsimp only at hj0
          subst hj0
          have hbd := hK S c j k hk he0_S t ht0
          have hfj : f j = fun ω ↦ ENNReal.ofReal (radialSliceFun j F ω ^ q) := by
            funext ω; simp [f, hjN]
          have h2q : 2 / q = 4 / p := by dsimp [q]; field_simp [hp0.ne']; ring
          simpa only [hfj, h2q] using hbd
        · push Not at hex
          have hzero : ∑ e ∈ Sj,
              (wavInterval e).indicator (fun _ ↦ (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) t = 0 :=
            Finset.sum_eq_zero fun e he ↦ Set.indicator_of_notMem (hex e he) _
          rw [hzero, ENNReal.ofReal_zero]
          exact bot_le
      have hsq_enn : ENNReal.ofReal (wavSqFunSq Spos c t) ≤
          ENNReal.ofReal K *
            ((∑' j : ℕ, TauCeti.uncenteredMaximalFunction unitCircleMeasure (f j)
                ((t / 2 : ℝ) : AddCircle (1 : ℝ)) ^ (4 / p)) +
             (∑' j : ℕ, TauCeti.uncenteredMaximalFunction unitCircleMeasure (f j)
                ((-(t / 2) : ℝ) : AddCircle (1 : ℝ)) ^ (4 / p))) := by
        have hsum_split : wavSqFunSq Spos c t =
            ∑ j ∈ Finset.range N, ∑ e ∈ Spos.filter (fun e ↦ e.1.1 = j + 1),
              (wavInterval e).indicator (fun _ ↦ (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) t := by
          have h1 : wavSqFunSq Spos c t =
              ∑ e ∈ (Finset.range N).biUnion (fun j ↦ Spos.filter (fun e ↦ e.1.1 = j + 1)),
                (wavInterval e).indicator (fun _ ↦ (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) t := by
            rw [← hbi]; rfl
          exact h1.trans (Finset.sum_biUnion hdisj)
        rw [hsum_split, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) t]
        calc
          ∑ j ∈ Finset.range N, ENNReal.ofReal (∑ e ∈ Spos.filter (fun e ↦ e.1.1 = j + 1),
              (wavInterval e).indicator (fun _ ↦ (scaleLen e.1.1 : ℝ) * ‖c e‖ ^ 2) t)
              ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal K *
                  (TauCeti.uncenteredMaximalFunction unitCircleMeasure (f j)
                      ((t / 2 : ℝ) : AddCircle (1 : ℝ)) ^ (4 / p) +
                   TauCeti.uncenteredMaximalFunction unitCircleMeasure (f j)
                      ((-(t / 2) : ℝ) : AddCircle (1 : ℝ)) ^ (4 / p)) :=
                Finset.sum_le_sum hsum_j
          _ = ENNReal.ofReal K *
                ((∑ j ∈ Finset.range N, TauCeti.uncenteredMaximalFunction unitCircleMeasure (f j)
                    ((t / 2 : ℝ) : AddCircle (1 : ℝ)) ^ (4 / p)) +
                 (∑ j ∈ Finset.range N, TauCeti.uncenteredMaximalFunction unitCircleMeasure (f j)
                    ((-(t / 2) : ℝ) : AddCircle (1 : ℝ)) ^ (4 / p))) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ ≤ ENNReal.ofReal K *
                ((∑' j : ℕ, TauCeti.uncenteredMaximalFunction unitCircleMeasure (f j)
                    ((t / 2 : ℝ) : AddCircle (1 : ℝ)) ^ (4 / p)) +
                 (∑' j : ℕ, TauCeti.uncenteredMaximalFunction unitCircleMeasure (f j)
                    ((-(t / 2) : ℝ) : AddCircle (1 : ℝ)) ^ (4 / p))) :=
                mul_le_mul_right (add_le_add (sum_le_tsum _) (sum_le_tsum _)) _
      have hrpow := ENNReal.rpow_le_rpow hsq_enn hq0.le
      rw [ENNReal.ofReal_rpow_of_nonneg (wavSqFunSq_nonneg Spos c t) hq0.le,
        ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
        ENNReal.ofReal_rpow_of_nonneg hK_pos.le hq0.le] at hrpow
      rw [hpow Spos t]
      calc
        ENNReal.ofReal (wavSqFunSq Spos c t ^ q)
            ≤ ENNReal.ofReal (K ^ q) *
                (ENNReal.ofReal ((2 : ℝ) ^ q) *
                  ((∑' j : ℕ, TauCeti.uncenteredMaximalFunction unitCircleMeasure (f j)
                      ((t / 2 : ℝ) : AddCircle (1 : ℝ)) ^ (4 / p)) ^ q +
                   (∑' j : ℕ, TauCeti.uncenteredMaximalFunction unitCircleMeasure (f j)
                      ((-(t / 2) : ℝ) : AddCircle (1 : ℝ)) ^ (4 / p)) ^ q)) :=
              hrpow.trans (mul_le_mul_right (add_rpow_le_two_rpow_mul hq0 _ _) _)
        _ = ENNReal.ofReal ((2 * K) ^ q) *
              ((∑' j : ℕ, TauCeti.uncenteredMaximalFunction unitCircleMeasure (f j)
                  ((t / 2 : ℝ) : AddCircle (1 : ℝ)) ^ (4 / p)) ^ q +
               (∑' j : ℕ, TauCeti.uncenteredMaximalFunction unitCircleMeasure (f j)
                  ((-(t / 2) : ℝ) : AddCircle (1 : ℝ)) ^ (4 / p)) ^ q) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm (K ^ q),
                ← Real.mul_rpow zero_le_two hK_pos.le]
    -- Apply Fefferman-Stein and bound RHS by gFun R F ^ p
    let G : AddCircle (1 : ℝ) → ℝ≥0∞ := fun θ ↦
      (∑' j : ℕ, TauCeti.uncenteredMaximalFunction unitCircleMeasure (f j) θ ^ (4 / p)) ^ q
    have hG_meas : Measurable G :=
      (Measurable.tsum fun j ↦
        (TauCeti.measurable_uncenteredMaximalFunction unitCircleMeasure (f j)).pow_const
          (4 / p)).pow_const q
    have hFS := hCfs f hf_meas
    have hexp_eq : (2 : ℝ) / (4 / p) = q := by dsimp [q]; field_simp [hp0.ne']; ring
    rw [hexp_eq] at hFS
    have hrhs_pt : ∀ θ : AddCircle (1 : ℝ),
        (∑' j : ℕ, ‖f j θ‖ₑ ^ (4 / p)) ^ q ≤ ENNReal.ofReal (gFun R F θ ^ p) := by
      intro θ
      have htsum_eq : ∑' j : ℕ, ‖f j θ‖ₑ ^ (4 / p) =
          ∑ j ∈ Finset.range N, ENNReal.ofReal (radialSliceFun j F θ ^ 2) := by
        rw [tsum_eq_sum (s := Finset.range N)]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjN : j < N := Finset.mem_range.mp hj
          simp only [eNorm_eq_self, f, hjN, ↓reduceIte]
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (radialSliceFun_nonneg j F θ) q)
              (by positivity),
            ← Real.rpow_mul (radialSliceFun_nonneg j F θ),
            show q * (4 / p) = (2 : ℕ) by dsimp [q]; field_simp [hp0.ne']; norm_num,
            Real.rpow_natCast]
        · intro j hj
          have hnot : ¬j < N := by simpa [Finset.mem_range] using hj
          simp only [eNorm_eq_self, f, hnot, ↓reduceIte]
          exact ENNReal.zero_rpow_of_pos (by positivity)
      have hsum_le_g : ∑ j ∈ Finset.range N, radialSliceFun j F θ ^ 2 ≤ gFunSq R F θ := by
        have hdF_cont : Continuous (deriv F) := (differentiable_deriv_wavSum S c).continuous
        have hint_g : IntegrableOn
            (fun r : ℝ ↦ (1 - r) * ‖deriv F ((r : ℂ) * circleChar θ)‖ ^ 2)
            (Set.Ioc (0 : ℝ) R) volume :=
          ((continuous_const.sub continuous_id).mul
            ((hdF_cont.comp ((Complex.continuous_ofReal.comp continuous_id).mul
              continuous_const)).norm.pow 2)).continuousOn.integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        have hsq_eq : ∀ j ∈ Finset.range N,
            radialSliceFun j F θ ^ 2 =
              ∫ r in radialSlice j, (1 - r) * ‖deriv F ((r : ℂ) * circleChar θ)‖ ^ 2 := by
          intro j hj
          have hjN : j < N := Finset.mem_range.mp hj
          exact Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioc fun r hr ↦
            mul_nonneg (sub_nonneg.mpr ((radialSlice_subset_Ioc hjN hr).2.trans hR1.le))
              (sq_nonneg _))
        have hmeas : ∀ j ∈ Finset.range N, MeasurableSet (radialSlice j) :=
          fun _ _ ↦ measurableSet_Ioc
        rw [Finset.sum_congr rfl hsq_eq, ← integral_biUnion_finset (Finset.range N) hmeas
          (fun _ _ _ _ hne ↦ radialSlice_pairwise_disjoint hne)
          (fun j hj ↦ hint_g.mono_set (radialSlice_subset_Ioc (Finset.mem_range.mp hj)))]
        refine setIntegral_mono_set hint_g ?_
          (Eventually.of_forall fun r hr ↦ by
            obtain ⟨j, hj, hrj⟩ := Set.mem_iUnion₂.mp hr
            exact radialSlice_subset_Ioc (Finset.mem_range.mp hj) hrj)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact mul_nonneg (sub_nonneg.mpr (hr.2.trans hR1.le)) (sq_nonneg _)
      rw [htsum_eq, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
        ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hq0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hgpow : gFun R F θ ^ p = gFunSq R F θ ^ q := by
        rw [gFun_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (gFunSq_nonneg hR1.le F θ)]
        congr 1; dsimp [q]; ring
      rw [hgpow]
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_le_g hq0.le
    have hint_gF : Integrable (fun θ : AddCircle (1 : ℝ) ↦ gFun R F θ ^ p) unitCircleMeasure :=
      (((continuous_gFunSq (differentiable_wavSum S c).differentiableOn hR0 hR1).sqrt).rpow_const
        fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hLP := hClp (R₀ := 2) (by norm_num) (differentiable_wavSum S c).differentiableOn hR0 hR1
    have hmeas_half : Measurable (fun t : ℝ ↦ G ((t / 2 : ℝ) : AddCircle (1 : ℝ))) :=
      hG_meas.comp ((AddCircle.continuous_mk' 1).measurable.comp (measurable_id.div_const 2))
    have hlint : ENNReal.ofReal (∫ t in Set.Ico (0 : ℝ) 1, wavSqFun Spos c t ^ p) ≤
        ENNReal.ofReal (Cpos * I) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_wavSqFun_rpow Spos c hp0)
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (wavSqFun_nonneg _ _ _) p)]
      calc
        ∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (wavSqFun Spos c t ^ p)
            ≤ ∫⁻ t in Set.Ico (0 : ℝ) 1,
                ENNReal.ofReal ((2 * K) ^ q) *
                  (G ((t / 2 : ℝ) : AddCircle (1 : ℝ)) +
                   G ((-(t / 2) : ℝ) : AddCircle (1 : ℝ))) :=
              setLIntegral_mono' measurableSet_Ico hpt_Spos
        _ = ENNReal.ofReal ((2 * K) ^ q) *
              ((∫⁻ t in Set.Ico (0 : ℝ) 1, G ((t / 2 : ℝ) : AddCircle (1 : ℝ))) +
               (∫⁻ t in Set.Ico (0 : ℝ) 1, G ((-(t / 2) : ℝ) : AddCircle (1 : ℝ)))) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_add_left hmeas_half]
        _ ≤ ENNReal.ofReal ((2 * K) ^ q) *
              (2 * ∫⁻ θ, G θ ∂unitCircleMeasure + 2 * ∫⁻ θ, G θ ∂unitCircleMeasure) :=
              mul_le_mul_right (add_le_add (lintegral_Ico_comp_half_le hG_meas)
                (lintegral_Ico_comp_neg_half_le hG_meas)) _
        _ = ENNReal.ofReal ((2 * K) ^ q) * (4 * ∫⁻ θ, G θ ∂unitCircleMeasure) := by
              congr 1; rw [← add_mul]; norm_num
        _ ≤ ENNReal.ofReal ((2 * K) ^ q) *
              (4 * ((Cfs : ℝ≥0∞) ^ (2 : ℝ) *
                ∫⁻ θ, (∑' j : ℕ, ‖f j θ‖ₑ ^ (4 / p)) ^ q ∂unitCircleMeasure)) :=
              mul_le_mul_right (mul_le_mul_right hFS 4) _
        _ ≤ ENNReal.ofReal ((2 * K) ^ q) *
              (4 * ((Cfs : ℝ≥0∞) ^ (2 : ℝ) *
                ∫⁻ θ, ENNReal.ofReal (gFun R F θ ^ p) ∂unitCircleMeasure)) :=
              mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (lintegral_mono hrhs_pt) _) 4) _
        _ = ENNReal.ofReal ((2 * K) ^ q) *
              (4 * ((Cfs : ℝ≥0∞) ^ (2 : ℝ) *
                ENNReal.ofReal (∫ θ, gFun R F θ ^ p ∂unitCircleMeasure))) := by
              rw [ofReal_integral_eq_lintegral_ofReal hint_gF
                (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (gFun_nonneg _ _ _) p)]
        _ ≤ ENNReal.ofReal ((2 * K) ^ q) *
              (4 * ((Cfs : ℝ≥0∞) ^ (2 : ℝ) * ENNReal.ofReal (Clp * I))) :=
              mul_le_mul_right (mul_le_mul_right
                (mul_le_mul_right (ENNReal.ofReal_le_ofReal hLP) _) 4) _
        _ = ENNReal.ofReal (Cpos * I) := by
              have hCfs2 : (Cfs : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal ((Cfs : ℝ) ^ 2) := by
                rw [ENNReal.rpow_two, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal,
                  NNReal.coe_pow]
              rw [hCfs2, ← ENNReal.ofReal_ofNat 4,
                ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by norm_num),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; dsimp [Cpos]; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint
  -- Combine S0 and Spos
  calc
    ∫ t in Set.Ico (0 : ℝ) 1, wavSqFun S c t ^ p
        ≤ ∫ t in Set.Ico (0 : ℝ) 1,
            (2 : ℝ) ^ q * (wavSqFun S0 c t ^ p + wavSqFun Spos c t ^ p) :=
          setIntegral_mono_on (integrableOn_wavSqFun_rpow S c hp0)
            (((integrableOn_wavSqFun_rpow S0 c hp0).add
              (integrableOn_wavSqFun_rpow Spos c hp0)).const_mul _)
            measurableSet_Ico fun t _ ↦ hpt_split t
    _ = (2 : ℝ) ^ q * ((∫ t in Set.Ico (0 : ℝ) 1, wavSqFun S0 c t ^ p) +
          ∫ t in Set.Ico (0 : ℝ) 1, wavSqFun Spos c t ^ p) := by
          rw [integral_const_mul, integral_add (integrableOn_wavSqFun_rpow S0 c hp0)
            (integrableOn_wavSqFun_rpow Spos c hp0)]
    _ ≤ (2 : ℝ) ^ q * (C0 * I + Cpos * I) :=
          mul_le_mul_of_nonneg_left (add_le_add hbound_S0 hbound_Spos) (by positivity)
    _ = C * I := by dsimp [C]; ring

end MainUpperBound

end PolydiscHardyUpper
