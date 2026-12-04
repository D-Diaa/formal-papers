module

public import PaperLib.Probability.RandomMatrixUniversality.JointLocalBoot

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Stochastic Grid Bootstrap for the Strong Local Semicircle Law

This module proves the finite-step stochastic fluctuation-averaging bootstrap on the canonical 2D
spectral net `eGrid N × etaSeq N` for standard real symmetric Wigner ensembles with uniform finite
moments:

1. **Continuity, measurability, and grid helpers** (`continuous_rowFluct`,
   `measurableSet_isLdiGood`, `measurableSet_isGridLdiGood`, `abs_le_of_mem_eGrid`,
   `norm_mul_minorFluct_le_psi`).
2. **Deterministic sharp vertical bootstrap** (`sharp_vertical_bootstrap_on_line`): combines
   `EdgeResolventAlgebra.semicircle_vertical_bootstrap`, `norm_semicircleResidual_le_sharp`, and
   `norm_sub_le_of_sharpResidualBound` along `etaSeq N`.
3. **Markov + grid fluctuation-averaging step** (`fluctAvg_grid_markov_bound`) and
   **`M`-step stochastic grid bootstrap** (`strong_grid_bootstrap`,
   `strong_grid_bootstrap_exterior`): yields high-probability strong local law and exterior
   `2 B / ‖D‖` bounds on `eGrid N × etaSeq N`, uniformly over all standard real Wigner ensembles
   sharing a moment sequence `μ`.

## Main declarations

* `ProbabilityTheory.continuous_rowFluct`, `ProbabilityTheory.measurableSet_isLdiGood`,
  `ProbabilityTheory.measurableSet_isGridLdiGood`: continuity and measurability of grid events.
* `ProbabilityTheory.sharp_vertical_bootstrap_on_line`: deterministic sharp vertical bootstrap.
* `ProbabilityTheory.fluctAvg_grid_markov_bound`: Markov union bound for grid fluctuation averaging.
* `ProbabilityTheory.strong_grid_bootstrap`, `ProbabilityTheory.strong_grid_bootstrap_exterior`:
  `M`-step stochastic strong local law bootstrap on `eGrid N × etaSeq N`.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Continuity, Measurability, and Grid Helpers -/

section GridMeasurability

/-- Continuity of `x ↦ rowLinearSum N x T z i k` for `z.im ≠ 0`. -/
theorem continuous_rowLinearSum {N : ℕ} (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0)
    (i k : Fin N) :
    Continuous (fun x : UpperTri N → ℝ ↦ rowLinearSum N x T z i k) := by
  simp_rw [rowLinearSum_def]
  refine continuous_finsetSum _ fun a _ ↦ ?_
  have h1 : Continuous (fun x : UpperTri N → ℝ ↦ symmMatrixOfUpper N x i a) :=
    (continuous_apply a).comp ((continuous_apply i).comp (continuous_symmMatrixOfUpper N))
  exact h1.mul (continuous_minorRes_apply (insert i T) hz a k)

/-- Continuity of `x ↦ schurQuadFluct N x T z i` for `z.im ≠ 0`. -/
theorem continuous_schurQuadFluct {N : ℕ} (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0)
    (i : Fin N) :
    Continuous (fun x : UpperTri N → ℝ ↦ schurQuadFluct N x T z i) := by
  simp_rw [schurQuadFluct_def]
  refine (continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦ ?_).sub
    (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
      continuous_minorRes_apply (insert i T) hz a a))
  have h1 : Continuous (fun x : UpperTri N → ℝ ↦ symmMatrixOfUpper N x i a) :=
    (continuous_apply a).comp ((continuous_apply i).comp (continuous_symmMatrixOfUpper N))
  have h2 : Continuous (fun x : UpperTri N → ℝ ↦ symmMatrixOfUpper N x b i) :=
    (continuous_apply i).comp ((continuous_apply b).comp (continuous_symmMatrixOfUpper N))
  exact (h1.mul (continuous_minorRes_apply (insert i T) hz a b)).mul h2

/-- Continuity of `x ↦ jeRowFluct N x z i` for `z.im ≠ 0`. -/
theorem continuous_rowFluct {N : ℕ} {z : ℂ} (hz : z.im ≠ 0) (i : Fin N) :
    Continuous (fun x : UpperTri N → ℝ ↦ jeRowFluct N x z i) := by
  simp_rw [jeRowFluct_def]
  have h1 : Continuous (fun x : UpperTri N → ℝ ↦ symmMatrixOfUpper N x i i) :=
    (continuous_apply i).comp ((continuous_apply i).comp (continuous_symmMatrixOfUpper N))
  exact h1.sub (continuous_schurQuadFluct ∅ hz i)

/-- Measurability of the single-point LDI good event `{x | IsLdiGood N x z K t}` for `z.im ≠ 0`. -/
theorem measurableSet_isLdiGood {N : ℕ} {z : ℂ} (hz : z.im ≠ 0) (K : ℕ) (t : ℝ) :
    MeasurableSet {x : UpperTri N → ℝ | IsLdiGood N x z K t} := by
  have heq : {x : UpperTri N → ℝ | IsLdiGood N x z K t} =
      (⋂ i : Fin N, {x | |x (upperTriIdx i i)| ≤ t / Real.sqrt N}) ∩
      (⋂ T : Finset (Fin N), ⋂ (_ : T.card ≤ K), ⋂ i : Fin N, ⋂ (_ : i ∉ T),
        ⋂ k : Fin N, ⋂ (_ : k ∉ insert i T),
          {x | ‖rowLinearSum N x T z i k‖ ≤
            t * Real.sqrt ((Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z k k).im /
              ((N : ℝ) * z.im))}) ∩
      (⋂ T : Finset (Fin N), ⋂ (_ : T.card ≤ K), ⋂ i : Fin N, ⋂ (_ : i ∉ T),
          {x | ‖schurQuadFluct N x T z i‖ ≤
            t * Real.sqrt (((N : ℝ)⁻¹ *
                ∑ a : Fin N, (Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a).im) /
              ((N : ℝ) * z.im))}) := by
    ext x
    simp only [Set.mem_ofPred_eq, isLdiGood_def, Set.mem_inter_iff, Set.mem_iInter]
    tauto
  rw [heq]
  refine (MeasurableSet.inter ?_ ?_).inter ?_
  · refine MeasurableSet.iInter fun i ↦ ?_
    exact measurableSet_le ((continuous_apply (upperTriIdx i i)).abs.measurable) measurable_const
  · refine MeasurableSet.iInter fun T ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hlhs : Continuous (fun x : UpperTri N → ℝ ↦ ‖rowLinearSum N x T z i k‖) :=
      (continuous_rowLinearSum T hz i k).norm
    have hrhs : Continuous (fun x : UpperTri N → ℝ ↦
        t * Real.sqrt ((Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z k k).im /
          ((N : ℝ) * z.im))) :=
      continuous_const.mul (Real.continuous_sqrt.comp
        ((Complex.continuous_im.comp (continuous_minorRes_apply (insert i T) hz k k)).div_const _))
    exact measurableSet_le hlhs.measurable hrhs.measurable
  · refine MeasurableSet.iInter fun T ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hlhs : Continuous (fun x : UpperTri N → ℝ ↦ ‖schurQuadFluct N x T z i‖) :=
      (continuous_schurQuadFluct T hz i).norm
    have hrhs : Continuous (fun x : UpperTri N → ℝ ↦
        t * Real.sqrt (((N : ℝ)⁻¹ *
            ∑ a : Fin N, (Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a).im) /
          ((N : ℝ) * z.im))) :=
      continuous_const.mul (Real.continuous_sqrt.comp
        ((continuous_const.mul (continuous_finsetSum _ fun a _ ↦
          Complex.continuous_im.comp (continuous_minorRes_apply (insert i T) hz a a))).div_const _))
    exact measurableSet_le hlhs.measurable hrhs.measurable

/-- Measurability of the global 2D-grid LDI good event `{x | IsGridLdiGood N x K t}`. -/
theorem measurableSet_isGridLdiGood {N : ℕ} (hN : 1 ≤ N) (K : ℕ) (t : ℝ) :
    MeasurableSet {x : UpperTri N → ℝ | IsGridLdiGood N x K t} := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have heq : {x : UpperTri N → ℝ | IsGridLdiGood N x K t} =
      ⋂ E ∈ eGrid N, ⋂ j : Fin (10 * N ^ 4 + 1),
        {x | IsLdiGood N x ((E : ℂ) + (etaSeq N j : ℂ) * I) K t} := by
    ext x
    simp only [Set.mem_ofPred_eq, isGridLdiGood_def, Set.mem_iInter]
  rw [heq]
  refine Finset.measurableSet_biInter _ fun E _ ↦ MeasurableSet.iInter fun j ↦ ?_
  have hz : ((E : ℂ) + (etaSeq N j : ℂ) * I).im ≠ 0 := by
    have hpos : 0 < etaSeq N j := (Real.rpow_pos_of_pos hNpos _).trans_le (etaSeq_bounds hN j).1
    simpa using hpos.ne'
  exact measurableSet_isLdiGood hz K t

/-- Every horizontal grid point `E ∈ eGrid N` satisfies `|E| ≤ N`. -/
theorem abs_le_of_mem_eGrid {N : ℕ} (hN : 1 ≤ N) {E : ℝ} (hE : E ∈ eGrid N) :
    |E| ≤ (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [eGrid_def, Finset.mem_image] at hE
  obtain ⟨m, hm, rfl⟩ := hE
  rw [Finset.mem_Icc] at hm
  have hm_lo : -((N : ℝ) * (N : ℝ) ^ 4) ≤ (m : ℝ) := by
    have h := Int.cast_le (R := ℝ).mpr hm.1; push_cast at h; linarith
  have hm_hi : (m : ℝ) ≤ (N : ℝ) * (N : ℝ) ^ 4 := by
    have h := Int.cast_le (R := ℝ).mpr hm.2; push_cast at h; linarith
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 4)]
    linarith
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 4)]
    linarith

/-- For any `C > 0`, `α > 0`, `ε > 0`, there exists `N₀ ≥ 1` such that `C * N ^ (-α) ≤ ε` for all
`N ≥ N₀`. -/
theorem exists_nat_ge_mul_rpow_neg_le {C α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ (-α) ≤ ε := by
  have htend : Filter.Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ (-α)) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_zero] using h1.const_mul C
  have hev := htend.eventually (gt_mem_nhds hε)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  exact ⟨max N₀ 1, le_max_right _ _, fun N hN ↦ (hN₀ N ((le_max_left _ _).trans hN)).le⟩

/-- Pointwise minor-fluctuation bound required by `fluctuation_averaging_real_wigner`:
on `IsLdiGood N x z (2 * p + 1) t` with `‖m_A - m_sc‖ ≤ Λ`, for every `T` with `T.card ≤ 2 * p`
and `i ∉ T`, we have `‖m_sc * (H_{ii} - schurQuadFluct N x T z i)‖ ≤ Ψ`. -/
theorem norm_mul_minorFluct_le_psi {N : ℕ} (hN : 1 ≤ N) {x : UpperTri N → ℝ} {z : ℂ}
    (hz : 0 < z.im) {p : ℕ} {t Λ : ℝ} (ht : 1 ≤ t) (hΛ_nn : 0 ≤ Λ)
    (hldi : IsLdiGood N x z (2 * p + 1) t)
    (hm_close : ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
        resolventTransform (semicircleReal 0 1) z‖ ≤ Λ)
    {T : Finset (Fin N)} (hT : T.card ≤ 2 * p) {i : Fin N} (hi : i ∉ T) :
    let m := resolventTransform (semicircleReal 0 1) z
    ‖m * (symmMatrixOfUpper N x i i - schurQuadFluct N x T z i)‖ ≤
      46 * t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
      46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * z.im) + t / Real.sqrt (N : ℝ) := by
  intro m
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden_pos : 0 < (N : ℝ) * z.im := by positivity
  have hA := isHermitian_symmMatrixOfUpper N x
  have hm_im_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hm_le1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  have hldi_un := (isLdiGood_def N x z (2 * p + 1) t).mp hldi
  set mA : ℂ := ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace
  set u : ℝ := 46 * t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im))
  set v : ℝ := 46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * z.im)
  set w : ℝ := t / Real.sqrt (N : ℝ)
  rw [mul_sub]
  refine (norm_sub_le _ _).trans ?_
  have hdiag : ‖m * symmMatrixOfUpper N x i i‖ ≤ w := by
    rw [norm_mul, symmMatrixOfUpper_def, Complex.norm_real, Real.norm_eq_abs]
    calc ‖m‖ * |x (upperTriIdx i i)| ≤ 1 * (t / Real.sqrt (N : ℝ)) :=
          mul_le_mul hm_le1 (hldi_un.1 i) (abs_nonneg _) zero_le_one
      _ = w := by simp [w]
  have hquad : ‖m * schurQuadFluct N x T z i‖ ≤ u + v := by
    rw [norm_mul]
    have hq := hldi_un.2.2 T (by omega) i hi
    set mTi : ℂ :=
      ((N : ℂ)⁻¹) * ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a
    have hmTi_im_eq : mTi.im = (N : ℝ)⁻¹ *
        ∑ a : Fin N, (Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a).im := by
      dsimp only [mTi]
      have hcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.im_ofReal_mul, Complex.im_sum]
    have htr_le : ‖mA - mTi‖ ≤ (2 * p + 1 : ℝ) / ((N : ℝ) * z.im) := by
      have h0 := norm_minorRes_trace_sub_empty_le hA hz (insert i T)
      have hcard : ((insert i T).card : ℝ) ≤ (2 * p + 1 : ℝ) := by
        rw [Finset.card_insert_of_notMem hi]; exact_mod_cast Nat.succ_le_succ hT
      have heq : mA - mTi = ((N : ℂ)⁻¹) * (((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
          ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a) := by
        dsimp only [mA, mTi]; ring
      rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
              ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a‖
          ≤ (N : ℝ)⁻¹ * (((insert i T).card : ℝ) / z.im) :=
            mul_le_mul_of_nonneg_left h0 (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ((2 * p + 1 : ℝ) / z.im) := by gcongr
        _ = (2 * p + 1 : ℝ) / ((N : ℝ) * z.im) := by field_simp [hNpos.ne', hz.ne']
    have hmTi_im_le : mTi.im ≤ m.im + Λ + (2 * p + 1 : ℝ) / ((N : ℝ) * z.im) := by
      have hdiff_im : mTi.im - m.im ≤ ‖mTi - m‖ :=
        (le_abs_self _).trans (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (mTi - m))
      have htri : ‖mTi - m‖ ≤ ‖mA - mTi‖ + ‖mA - m‖ := by
        have : mTi - m = (mA - m) - (mA - mTi) := by ring
        rw [this]; linarith [norm_sub_le (mA - m) (mA - mTi)]
      linarith
    rw [← hmTi_im_eq] at hq
    have hdiv_le : mTi.im / ((N : ℝ) * z.im) ≤
        (m.im + Λ) / ((N : ℝ) * z.im) + (2 * p + 1 : ℝ) / ((N : ℝ) * z.im) ^ 2 := by
      calc mTi.im / ((N : ℝ) * z.im)
          ≤ (m.im + Λ + (2 * p + 1 : ℝ) / ((N : ℝ) * z.im)) / ((N : ℝ) * z.im) :=
            div_le_div_of_nonneg_right hmTi_im_le hden_pos.le
        _ = (m.im + Λ) / ((N : ℝ) * z.im) + (2 * p + 1 : ℝ) / ((N : ℝ) * z.im) ^ 2 := by
            field_simp [hden_pos.ne']
    have hsq_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
      fun a b ha hb ↦ by
        rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
        nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
    have hsq1 : Real.sqrt (mTi.im / ((N : ℝ) * z.im)) ≤
        Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) + (2 * p + 1 : ℝ) / ((N : ℝ) * z.im) := by
      have h1 := (Real.sqrt_le_sqrt hdiv_le).trans (hsq_add _ _ (by positivity) (by positivity))
      have h2 : Real.sqrt ((2 * p + 1 : ℝ) / ((N : ℝ) * z.im) ^ 2) ≤
          (2 * p + 1 : ℝ) / ((N : ℝ) * z.im) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hden_pos.le]
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        have hp1 : (1 : ℝ) ≤ (2 * p + 1 : ℝ) := by
          have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p; linarith
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 * p + 1 : ℝ)),
          Real.sqrt_nonneg (2 * p + 1 : ℝ)]
      linarith
    have htq : t * Real.sqrt (mTi.im / ((N : ℝ) * z.im)) ≤ u + v := by
      have h1 := mul_le_mul_of_nonneg_left hsq1 (by linarith : 0 ≤ t)
      have hu1 : t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) ≤ u := by
        dsimp only [u]; nlinarith [Real.sqrt_nonneg ((m.im + Λ) / ((N : ℝ) * z.im))]
      have hv1 : t * ((2 * p + 1 : ℝ) / ((N : ℝ) * z.im)) ≤ v := by
        dsimp only [v]; rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hden_pos.le
        have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        nlinarith
      linarith [show t * (Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
          (2 * p + 1 : ℝ) / ((N : ℝ) * z.im)) =
        t * Real.sqrt ((m.im + Λ) / ((N : ℝ) * z.im)) +
          t * ((2 * p + 1 : ℝ) / ((N : ℝ) * z.im)) by ring]
    calc ‖m‖ * ‖schurQuadFluct N x T z i‖
        ≤ 1 * (u + v) := mul_le_mul hm_le1 (hq.trans htq) (norm_nonneg _) zero_le_one
      _ = u + v := one_mul _
  linarith

end GridMeasurability

/-! ### Section 2: Deterministic Sharp Vertical Bootstrap on `etaSeq N` -/

section DeterministicSharpVertical

/-- Monotonicity of `sharpResidualBound` in its prefactor `A`. -/
theorem sharpResidualBound_mono_A {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im)
    {A₁ A₂ Λ : ℝ} (hA₁ : 0 ≤ A₁) (hA : A₁ ≤ A₂) (hΛ : 0 ≤ Λ) :
    sharpResidualBound N z A₁ Λ ≤ sharpResidualBound N z A₂ Λ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hm_im : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im :=
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le
  rw [sharpResidualBound_def, sharpResidualBound_def]
  have h1 : A₁ * (((resolventTransform (semicircleReal 0 1) z).im + Λ) / ((N : ℝ) * z.im) +
      (N : ℝ)⁻¹) ≤
      A₂ * (((resolventTransform (semicircleReal 0 1) z).im + Λ) / ((N : ℝ) * z.im) +
      (N : ℝ)⁻¹) :=
    mul_le_mul_of_nonneg_right hA (by positivity)
  have h2 : A₁ ^ 2 / ((N : ℝ) * z.im) ^ 2 ≤ A₂ ^ 2 / ((N : ℝ) * z.im) ^ 2 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hA₁ hA 2) (by positivity)
  linarith

/-- **Deterministic sharp vertical bootstrap along `etaSeq N`**: given LDI good, previous error
`Λ j`, small `Ψ j ≤ 1/4`, and averaged fluctuation bound `≤ t * Ψ_j ^ 2` along the vertical column
`{E + i etaSeq N j}`, yields both the exterior `2 B / ‖D‖` bound and the contracted bound
`70 * A / (N η) + 7 * √(A * Λ / (N η))` at every level `j`. -/
theorem sharp_vertical_bootstrap_on_line {N : ℕ} (hN : 1024 ≤ N) {x : UpperTri N → ℝ}
    {E : ℝ} {p : ℕ} {t A : ℝ} (ht : 1 ≤ t)
    (hA_ge : 90000 * t ^ 3 * (t + (2 * p + 2 : ℝ)) ≤ A)
    (Λ : Fin (10 * N ^ 4 + 1) → ℝ)
    (hΛ_nn : ∀ j, 0 ≤ Λ j) (hΛ_hi : ∀ j, Λ j ≤ 1 / 4)
    (hΛ_mono : ∀ (k : ℕ) (hk : k + 1 ≤ 10 * N ^ 4),
      Λ ⟨k, by omega⟩ ≤ Λ ⟨k + 1, by omega⟩)
    (hldi : ∀ j : Fin (10 * N ^ 4 + 1),
      IsLdiGood N x ((E : ℂ) + (etaSeq N j : ℂ) * I) 1 t)
    (hm_prev : ∀ j : Fin (10 * N ^ 4 + 1),
      ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x -
          ((E : ℂ) + (etaSeq N j : ℂ) * I) • 1)⁻¹).trace -
        resolventTransform (semicircleReal 0 1) ((E : ℂ) + (etaSeq N j : ℂ) * I)‖ ≤ Λ j)
    (hΨ_small : ∀ j : Fin (10 * N ^ 4 + 1),
      let z := (E : ℂ) + (etaSeq N j : ℂ) * I
      46 * t * Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + Λ j) /
          ((N : ℝ) * etaSeq N j)) +
        46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * etaSeq N j) + t / Real.sqrt (N : ℝ) ≤ 1 / 4)
    (hfluct : ∀ j : Fin (10 * N ^ 4 + 1),
      let z := (E : ℂ) + (etaSeq N j : ℂ) * I
      ‖resolventTransform (semicircleReal 0 1) z *
          ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x z i)‖ ≤
        t * (46 * t * Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + Λ j) /
            ((N : ℝ) * etaSeq N j)) +
          46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * etaSeq N j) + t / Real.sqrt (N : ℝ)) ^ 2) :
    ∀ j : Fin (10 * N ^ 4 + 1),
      let z := (E : ℂ) + (etaSeq N j : ℂ) * I
      let mA := ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace
      let B := sharpResidualBound N z A (Λ j)
      (6 * Real.sqrt B < ‖semicircleStabilityDenom 0 1 z‖ →
        ‖mA - resolventTransform (semicircleReal 0 1) z‖ ≤
          2 * B / ‖semicircleStabilityDenom 0 1 z‖) ∧
      ‖mA - resolventTransform (semicircleReal 0 1) z‖ ≤
        70 * A / ((N : ℝ) * etaSeq N j) +
          7 * Real.sqrt (A * Λ j / ((N : ℝ) * etaSeq N j)) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hA_ge1 : 1 ≤ A := by
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ ht
    nlinarith
  have hA_pos : 0 < A := by linarith
  have hA_mat := isHermitian_symmMatrixOfUpper N x
  let z : Fin (10 * N ^ 4 + 1) → ℂ := fun j ↦ (E : ℂ) + (etaSeq N j : ℂ) * I
  let mA : Fin (10 * N ^ 4 + 1) → ℂ :=
    fun j ↦ ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z j • 1)⁻¹).trace
  let B : Fin (10 * N ^ 4 + 1) → ℝ := fun j ↦ sharpResidualBound N (z j) A (Λ j)
  have hη_pos : ∀ j, 0 < etaSeq N j := fun j ↦
    (Real.rpow_pos_of_pos hNpos _).trans_le (etaSeq_bounds hN1 j).1
  have hz_im : ∀ j, (z j).im = etaSeq N j := fun j ↦ by simp [z]
  have hB_pos : ∀ j, 0 < B j := fun j ↦
    sharpResidualBound_pos hN1 (by rw [hz_im]; exact hη_pos j) hA_pos (hΛ_nn j)
  have hB_mono : ∀ (k : ℕ) (hk : k + 1 ≤ 10 * N ^ 4),
      B ⟨k, by omega⟩ ≤ B ⟨k + 1, by omega⟩ := fun k hk ↦
    sharpResidualBound_mono_im hN1 (hη_pos _) (etaSeq_anti_and_step hN1 k hk).1 hA_pos
      (hΛ_nn _) (hΛ_mono k hk)
  have hres : ∀ j, ‖semicircleResidual 0 1 (z j) (mA j)‖ ≤ B j := fun j ↦ by
    have h0 := norm_semicircleResidual_le_sharp (p := p) hN1 (by rw [hz_im]; exact hη_pos j)
      (by rw [hz_im]; exact (etaSeq_bounds hN1 j).2) ht (hΛ_nn j) (hΛ_hi j) (hldi j)
      (hm_prev j) (by rw [hz_im]; exact hΨ_small j) (by rw [hz_im]; exact hfluct j)
    have hA_raw_nn : 0 ≤ 90000 * t ^ 3 * (t + (2 * p + 2 : ℝ)) := by
      have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p; positivity
    exact h0.trans (sharpResidualBound_mono_A hN1 (by rw [hz_im]; exact hη_pos j) hA_raw_nn hA_ge
      (hΛ_nn j))
  have hinit : ‖mA ⟨0, Nat.zero_lt_succ _⟩ -
        resolventTransform (semicircleReal 0 1) (z ⟨0, Nat.zero_lt_succ _⟩)‖ ≤
      ‖semicircleStabilityDenom 0 1 (z ⟨0, Nat.zero_lt_succ _⟩)‖ / 2 := by
    have h0 := hm_prev ⟨0, Nat.zero_lt_succ _⟩
    have hΛ0 := hΛ_hi ⟨0, Nat.zero_lt_succ _⟩
    have hD0 := (im_le_norm_semicircleStabilityDenom
      (z := z ⟨0, Nat.zero_lt_succ _⟩) (by rw [hz_im]; exact hη_pos _)).2
    rw [hz_im, etaSeq_zero hN1] at hD0
    linarith
  have hstep : ∀ (k : ℕ) (hk : k + 1 ≤ 10 * N ^ 4),
      ‖mA ⟨k + 1, by omega⟩ - mA ⟨k, by omega⟩‖ +
        ‖resolventTransform (semicircleReal 0 1) (z ⟨k + 1, by omega⟩) -
          resolventTransform (semicircleReal 0 1) (z ⟨k, by omega⟩)‖ ≤
        Real.sqrt (B ⟨k + 1, by omega⟩) := fun k hk ↦ by
    let k0 : Fin (10 * N ^ 4 + 1) := ⟨k, by omega⟩
    let k1 : Fin (10 * N ^ 4 + 1) := ⟨k + 1, by omega⟩
    have hdz : ‖z k1 - z k0‖ = etaSeq N k0 - etaSeq N k1 := by
      have hsub : z k1 - z k0 = (((etaSeq N k1 - etaSeq N k0 : ℝ) : ℂ) * I) := by
        dsimp only [z]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (etaSeq_anti_and_step hN1 k hk).1)]
    have hdiff_le : ‖z k1 - z k0‖ / (etaSeq N k1 * etaSeq N k0) ≤
        (N : ℝ) ^ (-(12 : ℝ) / 5) := by
      rw [hdz]
      have h1 := (etaSeq_anti_and_step hN1 k hk).2
      have hlo0 := (etaSeq_bounds hN1 k0).1
      have hlo1 := (etaSeq_bounds hN1 k1).1
      have hpos_r : 0 < (N : ℝ) ^ (-(4 : ℝ) / 5) := Real.rpow_pos_of_pos hNpos _
      have hprod : (N : ℝ) ^ (-(8 : ℝ) / 5) ≤ etaSeq N k1 * etaSeq N k0 := by
        calc (N : ℝ) ^ (-(8 : ℝ) / 5)
            = (N : ℝ) ^ (-(4 : ℝ) / 5) * (N : ℝ) ^ (-(4 : ℝ) / 5) := by
              rw [← Real.rpow_add hNpos]; congr 1; norm_num
          _ ≤ etaSeq N k1 * etaSeq N k0 :=
              mul_le_mul hlo1 hlo0 hpos_r.le (hpos_r.le.trans hlo1)
      have hN4_inv : ((N : ℝ) ^ 4)⁻¹ = (N : ℝ) ^ (-(4 : ℝ)) := by
        rw [Real.rpow_neg hNpos.le]; norm_cast
      calc (etaSeq N k0 - etaSeq N k1) / (etaSeq N k1 * etaSeq N k0)
          ≤ ((N : ℝ) ^ 4)⁻¹ / (N : ℝ) ^ (-(8 : ℝ) / 5) :=
            div_le_div₀ (by positivity) h1 (Real.rpow_pos_of_pos hNpos _) hprod
        _ = (N : ℝ) ^ (-(12 : ℝ) / 5) := by
            rw [hN4_inv, ← Real.rpow_sub hNpos]; congr 1; norm_num
    have hm_lip : ‖resolventTransform (semicircleReal 0 1) (z k1) -
        resolventTransform (semicircleReal 0 1) (z k0)‖ ≤ (N : ℝ) ^ (-(12 : ℝ) / 5) := by
      have h0 := je_norm_resTrans_semi_sub_le
        (z := z k1) (w := z k0) (by rw [hz_im]; exact hη_pos k1) (by rw [hz_im]; exact hη_pos k0)
      rw [hz_im, hz_im] at h0
      exact h0.trans hdiff_le
    have hmA_lip : ‖mA k1 - mA k0‖ ≤ (N : ℝ) ^ (-(12 : ℝ) / 5) := by
      have hdiff : mA k1 - mA k0 = ((N : ℂ)⁻¹) * ∑ i : Fin N,
          ((symmMatrixOfUpper N x - z k1 • 1)⁻¹ i i -
            (symmMatrixOfUpper N x - z k0 • 1)⁻¹ i i) := by
        dsimp only [mA]; rw [← mul_sub, Matrix.trace, Matrix.trace, ← Finset.sum_sub_distrib]; rfl
      rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, ((symmMatrixOfUpper N x - z k1 • 1)⁻¹ i i -
              (symmMatrixOfUpper N x - z k0 • 1)⁻¹ i i)‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(symmMatrixOfUpper N x - z k1 • 1)⁻¹ i i -
              (symmMatrixOfUpper N x - z k0 • 1)⁻¹ i i‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, ‖z k1 - z k0‖ / (etaSeq N k1 * etaSeq N k0) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
            have h := hA_mat.norm_minorRes_sub_parameter_le (T := ∅)
              (by rw [hz_im]; exact (hη_pos k1).ne') (by rw [hz_im]; exact (hη_pos k0).ne') i i
            simp only [Matrix.jMinRes_empty, hz_im, abs_of_pos (hη_pos k1),
              abs_of_pos (hη_pos k0)] at h
            exact h.trans_eq (by rw [div_eq_mul_inv, mul_inv]; ring)
        _ = ‖z k1 - z k0‖ / (etaSeq N k1 * etaSeq N k0) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNpos.ne']
        _ ≤ (N : ℝ) ^ (-(12 : ℝ) / 5) := hdiff_le
    have hB_ge : (N : ℝ)⁻¹ ≤ B k1 := by
      dsimp only [B]; rw [sharpResidualBound_def]
      have hm_im : 0 ≤ (resolventTransform (semicircleReal 0 1) (z k1)).im :=
        (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _)
          (by rw [hz_im]; exact hη_pos k1)).le
      have h1 : (N : ℝ)⁻¹ ≤ A * (N : ℝ)⁻¹ := by nlinarith [inv_pos.mpr hNpos]
      have h2 : 0 ≤ A * (((resolventTransform (semicircleReal 0 1) (z k1)).im + Λ k1) /
          ((N : ℝ) * (z k1).im)) := by rw [hz_im]; have := hη_pos k1; have := hΛ_nn k1; positivity
      have h3 : 0 ≤ A ^ 2 / ((N : ℝ) * (z k1).im) ^ 2 := by positivity
      linarith [show A * (((resolventTransform (semicircleReal 0 1) (z k1)).im + Λ k1) /
          ((N : ℝ) * (z k1).im) + (N : ℝ)⁻¹) =
        A * (((resolventTransform (semicircleReal 0 1) (z k1)).im + Λ k1) /
          ((N : ℝ) * (z k1).im)) + A * (N : ℝ)⁻¹ by ring]
    have hsqrt_ge : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ Real.sqrt (B k1) := by
      calc (N : ℝ) ^ (-(1 : ℝ) / 2)
          = Real.sqrt (N : ℝ)⁻¹ := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_mul hNpos.le]
            congr 1; norm_num
        _ ≤ Real.sqrt (B k1) := Real.sqrt_le_sqrt hB_ge
    have h2_le : 2 * (N : ℝ) ^ (-(12 : ℝ) / 5) ≤ (N : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
      have h1 : (2 : ℝ) ≤ (N : ℝ) ^ ((19 : ℝ) / 10) :=
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ ((19 : ℝ) / 10) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ (N : ℝ) ^ ((19 : ℝ) / 10) :=
              Real.rpow_le_rpow (by norm_num) hN2 (by norm_num)
      calc 2 * (N : ℝ) ^ (-(12 : ℝ) / 5)
          ≤ (N : ℝ) ^ ((19 : ℝ) / 10) * (N : ℝ) ^ (-(12 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hNpos _).le
        _ = (N : ℝ) ^ (-(1 : ℝ) / 2) := by rw [← Real.rpow_add hNpos]; congr 1; norm_num
    linarith
  have hboot := semicircle_vertical_bootstrap (E := E) (etaSeq N) hη_pos
    (fun k hk ↦ (etaSeq_anti_and_step hN1 k hk).1) mA B hB_pos hB_mono hres hinit hstep
  intro j
  refine ⟨(hboot j).1, ?_⟩
  have hsub := norm_sub_le_of_sharpResidualBound hN1 (by rw [hz_im]; exact hη_pos j) hA_pos
    (hΛ_nn j) (hboot j).1 (hboot j).2
  simpa only [hz_im] using hsub

end DeterministicSharpVertical

/-! ### Section 3: Markov + Grid Fluctuation-Averaging Step -/

section GridFluctAvgMarkov

/-- Integrability of `‖m_sc(z) * N⁻¹ ∑_i jeRowFluct N x z i‖ ^ (2 * p)` under `Measure.pi ν`. -/
private lemma integrable_norm_avgRowFluct_pow {N : ℕ} (hN : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : IsStandardRealWignerFamily N ν c₂ μ)
    {z : ℂ} (hz_lo : (N : ℝ)⁻¹ ≤ z.im) {p : ℕ} (hp : 1 ≤ p) :
    Integrable (fun x : UpperTri N → ℝ ↦
      ‖resolventTransform (semicircleReal 0 1) z *
        ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x z i)‖ ^ (2 * p)) (Measure.pi ν) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hz_pos : 0 < z.im := (inv_pos.mpr hNpos).trans_le hz_lo
  have hm_le1 : ‖resolventTransform (semicircleReal 0 1) z‖ ≤ 1 :=
    norm_resolventTransform_semicircleReal_zero_one_le_one hz_pos
  have hcont : Continuous (fun x : UpperTri N → ℝ ↦
      ‖resolventTransform (semicircleReal 0 1) z *
        ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x z i)‖ ^ (2 * p)) :=
    ((continuous_const.mul (continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦ continuous_rowFluct hz_pos.ne' i))).norm).pow (2 * p)
  have hES_int := (integral_entrySum_pow_le hN hW (by omega : 1 ≤ 4 * p)).1
  refine (hES_int.const_mul ((3 * (N : ℝ)) ^ (2 * p))).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have hrow : ∀ i : Fin N, ‖jeRowFluct N x z i‖ ≤ 3 * (N : ℝ) * entrySum N x ^ 2 := fun i ↦ by
    rw [jeRowFluct_def]
    exact norm_diag_sub_schurQuadFluct_le_entrySum hN x ∅ hz_lo i
  have havg : ‖resolventTransform (semicircleReal 0 1) z *
      ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x z i)‖ ≤ 3 * (N : ℝ) * entrySum N x ^ 2 := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : (N : ℝ)⁻¹ * ‖∑ i : Fin N, jeRowFluct N x z i‖ ≤ 3 * (N : ℝ) * entrySum N x ^ 2 := by
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, jeRowFluct N x z i‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖jeRowFluct N x z i‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (3 * (N : ℝ) * entrySum N x ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrow i) (by positivity)
        _ = 3 * (N : ℝ) * entrySum N x ^ 2 := by simp [hNpos.ne']
    calc ‖resolventTransform (semicircleReal 0 1) z‖ *
            ((N : ℝ)⁻¹ * ‖∑ i : Fin N, jeRowFluct N x z i‖)
        ≤ 1 * (3 * (N : ℝ) * entrySum N x ^ 2) :=
          mul_le_mul hm_le1 hsum (by positivity) zero_le_one
      _ = 3 * (N : ℝ) * entrySum N x ^ 2 := one_mul _
  calc ‖resolventTransform (semicircleReal 0 1) z *
          ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x z i)‖ ^ (2 * p)
      ≤ (3 * (N : ℝ) * entrySum N x ^ 2) ^ (2 * p) :=
        pow_le_pow_left₀ (norm_nonneg _) havg (2 * p)
    _ = (3 * (N : ℝ)) ^ (2 * p) * entrySum N x ^ (4 * p) := by
        rw [mul_pow, ← pow_mul]; congr 2; ring

/-- Cardinality upper bound for the 2D spectral grid `eGrid N ×ˢ Finset.univ`. -/
private lemma card_grid_le {N : ℕ} (hN : 1 ≤ N) :
    (((eGrid N ×ˢ (Finset.univ : Finset (Fin (10 * N ^ 4 + 1)))).card : ℝ)) ≤
      33 * (N : ℝ) ^ 9 := by
  have heGrid_card : (eGrid N).card ≤ 2 * N ^ 5 + 1 := by
    rw [eGrid_def]
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]
    have h1 : ((N : ℤ) * (N : ℤ) ^ 4 + 1 - -(N : ℤ) * (N : ℤ) ^ 4) =
        ((2 * N ^ 5 + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [h1, Int.toNat_natCast]
  have h1 : (eGrid N ×ˢ (Finset.univ : Finset (Fin (10 * N ^ 4 + 1)))).card =
      (eGrid N).card * (10 * N ^ 4 + 1) := by
    simp [Finset.card_product]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1
  have hN5 : (1 : ℝ) ≤ (N : ℝ) ^ 5 := one_le_pow₀ hN1
  have hcard_r : ((eGrid N).card : ℝ) ≤ 2 * (N : ℝ) ^ 5 + 1 := by exact_mod_cast heGrid_card
  rw [h1, Nat.cast_mul]
  push_cast
  calc ((eGrid N).card : ℝ) * (10 * (N : ℝ) ^ 4 + 1)
      ≤ (3 * (N : ℝ) ^ 5) * (11 * (N : ℝ) ^ 4) := by nlinarith
    _ = 33 * (N : ℝ) ^ 9 := by ring

/-- **Markov + union bound for grid fluctuation averaging**: on a measurable event `Ω` where
`IsGridLdiGood N x (2 * p + 1) t` and `‖m_A - m_sc‖ ≤ Λ j` hold on the 2D grid, the averaged
fluctuation bound `‖m_sc * N⁻¹ ∑_i rowFluct_i‖ ≤ t * Ψ(E, j)^2` holds simultaneously across all
`(E, j) ∈ eGrid N × Fin (10 * N^4 + 1)` outside a set of probability at most
`33 N^9 * (fluctAvgMainConst p / t^{2p} +`
`fluctAvgTailConst p μ * N^{fluctAvgTailExp p + 2p} * q^{1/(4p)})`. -/
theorem fluctAvg_grid_markov_bound {N : ℕ} (hN : 1024 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : IsStandardRealWignerFamily N ν c₂ μ)
    {p : ℕ} (hp : 1 ≤ p) {t : ℝ} (ht : 1 ≤ t)
    (Λ : Fin (10 * N ^ 4 + 1) → ℝ)
    (hΛ_nn : ∀ j, 0 ≤ Λ j) (hΛ_hi : ∀ j, Λ j ≤ 1 / 4)
    (hΨ_small : ∀ E ∈ eGrid N, ∀ j : Fin (10 * N ^ 4 + 1),
      let z := (E : ℂ) + (etaSeq N j : ℂ) * I
      46 * t * Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + Λ j) /
          ((N : ℝ) * etaSeq N j)) +
        46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * etaSeq N j) + t / Real.sqrt (N : ℝ) ≤ 1 / 4)
    {Ω : Set (UpperTri N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ_ldi : ∀ x ∈ Ω, IsGridLdiGood N x (2 * p + 1) t)
    (hΩ_close : ∀ x ∈ Ω, ∀ E ∈ eGrid N, ∀ j : Fin (10 * N ^ 4 + 1),
      ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x -
          ((E : ℂ) + (etaSeq N j : ℂ) * I) • 1)⁻¹).trace -
        resolventTransform (semicircleReal 0 1) ((E : ℂ) + (etaSeq N j : ℂ) * I)‖ ≤ Λ j) :
    let Ω_fluct : Set (UpperTri N → ℝ) := {x | ∀ E ∈ eGrid N, ∀ j : Fin (10 * N ^ 4 + 1),
      let z := (E : ℂ) + (etaSeq N j : ℂ) * I
      ‖resolventTransform (semicircleReal 0 1) z *
          ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x z i)‖ ≤
        t * (46 * t * Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + Λ j) /
            ((N : ℝ) * etaSeq N j)) +
          46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * etaSeq N j) +
            t / Real.sqrt (N : ℝ)) ^ 2}
    MeasurableSet Ω_fluct ∧
      (Measure.pi ν).real Ω_fluctᶜ ≤
        33 * (N : ℝ) ^ 9 *
          (fluctAvgMainConst p / t ^ (2 * p) +
            fluctAvgTailConst p μ * (N : ℝ) ^ (fluctAvgTailExp p + 2 * p) *
              ((Measure.pi ν).real Ωᶜ) ^ ((4 * p : ℝ)⁻¹)) := by
  intro Ω_fluct
  have hprob : ∀ q, IsProbabilityMeasure (ν q) := by
    rw [isStandardRealWignerFamily_def] at hW; exact hW.1
  have hpi_ne_top : ∀ S : Set (UpperTri N → ℝ), (Measure.pi ν) S ≠ ⊤ := fun S ↦ by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (Set.subset_univ S)).trans_eq ?_)
    rw [Measure.pi_univ]
    exact Finset.prod_eq_one fun q _ ↦ (hprob q).measure_univ
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hmeas : MeasurableSet Ω_fluct := by
    have heq : Ω_fluct = ⋂ E ∈ eGrid N, ⋂ j : Fin (10 * N ^ 4 + 1),
        {x : UpperTri N → ℝ |
          let z := (E : ℂ) + (etaSeq N j : ℂ) * I
          ‖resolventTransform (semicircleReal 0 1) z *
              ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x z i)‖ ≤
            t * (46 * t * Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + Λ j) /
                ((N : ℝ) * etaSeq N j)) +
              46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * etaSeq N j) +
                t / Real.sqrt (N : ℝ)) ^ 2} := by
      ext x; simp only [Ω_fluct, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq]
    refine Finset.measurableSet_biInter _ fun E _ ↦ MeasurableSet.iInter fun j ↦ ?_
    have hη_pos : 0 < etaSeq N j :=
      (Real.rpow_pos_of_pos hNpos _).trans_le (etaSeq_bounds hN1 j).1
    have hz_ne : ((E : ℂ) + (etaSeq N j : ℂ) * I).im ≠ 0 := by simpa using hη_pos.ne'
    have hf_cont : Continuous (fun x : UpperTri N → ℝ ↦
        ‖resolventTransform (semicircleReal 0 1) ((E : ℂ) + (etaSeq N j : ℂ) * I) *
          ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x ((E : ℂ) + (etaSeq N j : ℂ) * I) i)‖) :=
      (continuous_const.mul (continuous_const.mul
        (continuous_finsetSum _ fun i _ ↦ continuous_rowFluct hz_ne i))).norm
    exact measurableSet_le hf_cont.measurable measurable_const
  refine ⟨hmeas, ?_⟩
  let Gset : Finset (ℝ × Fin (10 * N ^ 4 + 1)) := eGrid N ×ˢ Finset.univ
  let badPt : ℝ × Fin (10 * N ^ 4 + 1) → Set (UpperTri N → ℝ) := fun pt ↦
    let z := (pt.1 : ℂ) + (etaSeq N pt.2 : ℂ) * I
    {x | t * (46 * t * Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + Λ pt.2) /
            ((N : ℝ) * etaSeq N pt.2)) +
          46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * etaSeq N pt.2) +
            t / Real.sqrt (N : ℝ)) ^ 2 <
        ‖resolventTransform (semicircleReal 0 1) z *
            ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x z i)‖}
  have hsub : Ω_fluctᶜ ⊆ ⋃ pt ∈ Gset, badPt pt := by
    intro x hx
    simp only [Ω_fluct, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨E, hE, j, hlt⟩ := hx
    exact Set.mem_biUnion (x := (E, j)) (Finset.mem_product.mpr ⟨hE, Finset.mem_univ j⟩) hlt
  set q : ℝ := (Measure.pi ν).real Ωᶜ
  set ptBound : ℝ := fluctAvgMainConst p / t ^ (2 * p) +
    fluctAvgTailConst p μ * (N : ℝ) ^ (fluctAvgTailExp p + 2 * p) * q ^ ((4 * p : ℝ)⁻¹)
  have hpt : ∀ pt ∈ Gset, (Measure.pi ν).real (badPt pt) ≤ ptBound := fun pt hpt_mem ↦ by
    obtain ⟨hE, _⟩ := Finset.mem_product.mp hpt_mem
    let E := pt.1
    let j := pt.2
    let z : ℂ := (E : ℂ) + (etaSeq N j : ℂ) * I
    have hz_im : z.im = etaSeq N j := by simp [z]
    have hz_re : z.re = E := by simp [z]
    have hη_lo : (N : ℝ) ^ (-(4 : ℝ) / 5) ≤ etaSeq N j := (etaSeq_bounds hN1 j).1
    have hη_hi : etaSeq N j ≤ 10 := (etaSeq_bounds hN1 j).2
    have hη_pos : 0 < etaSeq N j := (Real.rpow_pos_of_pos hNpos _).trans_le hη_lo
    have hz_lo : (N : ℝ)⁻¹ ≤ z.im := by
      rw [hz_im]
      calc (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 : ℝ)) := (Real.rpow_neg_one (N : ℝ)).symm
        _ ≤ (N : ℝ) ^ (-(4 : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
        _ ≤ etaSeq N j := hη_lo
    have hz_hi : z.im ≤ 10 := by rw [hz_im]; exact hη_hi
    have hre : |z.re| ≤ (N : ℝ) := by rw [hz_re]; exact abs_le_of_mem_eGrid hN1 hE
    set m := resolventTransform (semicircleReal 0 1) z
    set Ψ : ℝ := 46 * t * Real.sqrt ((m.im + Λ j) / ((N : ℝ) * etaSeq N j)) +
      46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * etaSeq N j) + t / Real.sqrt (N : ℝ)
    have hΨ_lo : (Real.sqrt (N : ℝ))⁻¹ ≤ Ψ := by
      have h1 : (Real.sqrt (N : ℝ))⁻¹ ≤ t / Real.sqrt (N : ℝ) := by
        rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr (Real.sqrt_pos.mpr hNpos)]
      have h2 : 0 ≤ 46 * t * Real.sqrt ((m.im + Λ j) / ((N : ℝ) * etaSeq N j)) +
          46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * etaSeq N j) := by
        have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        positivity
      dsimp only [Ψ]; linarith
    have hΨ_hi : Ψ ≤ 1 := (hΨ_small E hE j).trans (by norm_num)
    have hΨ_pos : 0 < Ψ := (inv_pos.mpr (Real.sqrt_pos.mpr hNpos)).trans_le hΨ_lo
    have hsmall_mb : Λ j + t / Real.sqrt (N : ℝ) +
        t * Real.sqrt ((m.im + Λ j) / ((N : ℝ) * z.im)) +
        2 * t * ((2 * p : ℕ) + 2 : ℝ) / ((N : ℝ) * z.im) ≤ 1 / 2 := by
      rw [hz_im]
      have h1 : t * Real.sqrt ((m.im + Λ j) / ((N : ℝ) * etaSeq N j)) ≤
          46 * t * Real.sqrt ((m.im + Λ j) / ((N : ℝ) * etaSeq N j)) := by
        nlinarith [Real.sqrt_nonneg ((m.im + Λ j) / ((N : ℝ) * etaSeq N j))]
      have h2 : 2 * t * ((2 * p : ℕ) + 2 : ℝ) / ((N : ℝ) * etaSeq N j) ≤
          46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * etaSeq N j) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
        push_cast; nlinarith
      linarith [hΛ_hi j, hΨ_small E hE j]
    have hΩ_diag : ∀ x ∈ Ω, ∀ T : Finset (Fin N), T.card ≤ 2 * p → ∀ i : Fin N, i ∉ T →
        (2 / 3 : ℝ) * ‖m‖ ≤ ‖Matrix.jMinRes (symmMatrixOfUpper N x) T z i i‖ :=
      fun x hx T hT i hi ↦ by
        have hldi_z := (isGridLdiGood_def N x (2 * p + 1) t).mp (hΩ_ldi x hx) E hE j
        have hmb := minorRes_bounds_of_isLdiGood hN1 (by rw [hz_im]; exact hη_pos) hz_hi ht
          (hΛ_nn j) hldi_z (hΩ_close x hx E hE j) hsmall_mb hT
        exact (hmb.1 i hi).1
    have hΩ_off : ∀ x ∈ Ω, ∀ T : Finset (Fin N), T.card ≤ 2 * p → ∀ a : Fin N, a ∉ T →
        ∀ b : Fin N, b ∉ T → a ≠ b →
          ‖Matrix.jMinRes (symmMatrixOfUpper N x) T z a b‖ ≤ ‖m‖ * Ψ :=
      fun x hx T hT a ha b hb hab ↦ by
        have hldi_z := (isGridLdiGood_def N x (2 * p + 1) t).mp (hΩ_ldi x hx) E hE j
        have hmb := minorRes_bounds_of_isLdiGood hN1 (by rw [hz_im]; exact hη_pos) hz_hi ht
          (hΛ_nn j) hldi_z (hΩ_close x hx E hE j) hsmall_mb hT
        have hnb : b ∉ insert a T := by
          rw [Finset.mem_insert]; push Not; exact ⟨hab.symm, hb⟩
        have h0 := hmb.2 a ha b hnb
        rw [hz_im] at h0
        have hsq_le : Real.sqrt ((2 * p : ℕ) + 2 : ℝ) ≤ (2 * p + 2 : ℝ) := by
          have hp2 : (1 : ℝ) ≤ (2 * p + 2 : ℝ) := by
            have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p; linarith
          push_cast
          nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 * p + 2 : ℝ)),
            Real.sqrt_nonneg (2 * p + 2 : ℝ)]
        have h1 : 46 * t * (Real.sqrt ((m.im + Λ j) / ((N : ℝ) * etaSeq N j)) +
            (t + Real.sqrt ((2 * p : ℕ) + 2 : ℝ)) / ((N : ℝ) * etaSeq N j)) ≤ Ψ := by
          have hdiv : (t + Real.sqrt ((2 * p : ℕ) + 2 : ℝ)) / ((N : ℝ) * etaSeq N j) ≤
              (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * etaSeq N j) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          have hmul := mul_le_mul_of_nonneg_left
            (add_le_add_left hdiv (Real.sqrt ((m.im + Λ j) / ((N : ℝ) * etaSeq N j))))
            (by linarith : 0 ≤ 46 * t)
          have hw_nn : 0 ≤ t / Real.sqrt (N : ℝ) := by positivity
          dsimp only [Ψ]
          linarith [show 46 * t * (Real.sqrt ((m.im + Λ j) / ((N : ℝ) * etaSeq N j)) +
              (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * etaSeq N j)) =
            46 * t * Real.sqrt ((m.im + Λ j) / ((N : ℝ) * etaSeq N j)) +
              46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * etaSeq N j) by ring]
        calc ‖Matrix.jMinRes (symmMatrixOfUpper N x) T z a b‖
            ≤ 46 * t * ‖m‖ * (Real.sqrt ((m.im + Λ j) / ((N : ℝ) * etaSeq N j)) +
                (t + Real.sqrt ((2 * p : ℕ) + 2 : ℝ)) / ((N : ℝ) * etaSeq N j)) := h0
          _ = ‖m‖ * (46 * t * (Real.sqrt ((m.im + Λ j) / ((N : ℝ) * etaSeq N j)) +
                (t + Real.sqrt ((2 * p : ℕ) + 2 : ℝ)) / ((N : ℝ) * etaSeq N j))) := by ring
          _ ≤ ‖m‖ * Ψ := mul_le_mul_of_nonneg_left h1 (norm_nonneg m)
    have hΩ_fluct : ∀ x ∈ Ω, ∀ T : Finset (Fin N), T.card ≤ 2 * p → ∀ i : Fin N, i ∉ T →
        ‖m * (symmMatrixOfUpper N x i i - schurQuadFluct N x T z i)‖ ≤ Ψ :=
      fun x hx T hT i hi ↦ by
        have hldi_z := (isGridLdiGood_def N x (2 * p + 1) t).mp (hΩ_ldi x hx) E hE j
        have h0 := norm_mul_minorFluct_le_psi hN1 (by rw [hz_im]; exact hη_pos) ht (hΛ_nn j)
          hldi_z (hΩ_close x hx E hE j) hT hi
        dsimp only [Ψ]
        rw [hz_im] at h0
        exact h0
    have hmom := fluctuation_averaging_real_wigner hN1 hW hz_lo hz_hi hre hp hΨ_lo hΨ_hi
      hΩ_meas hΩ_diag hΩ_off hΩ_fluct
    let f : (UpperTri N → ℝ) → ℝ := fun x ↦
      ‖m * ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x z i)‖ ^ (2 * p)
    have hf_int : Integrable f (Measure.pi ν) :=
      integrable_norm_avgRowFluct_pow hN1 hW hz_lo hp
    set thr : ℝ := (t * Ψ ^ 2) ^ (2 * p)
    have hthr_pos : 0 < thr := by positivity
    have hsub_pt : badPt pt ⊆ {x | thr ≤ f x} := fun x hx ↦ by
      have hle : t * Ψ ^ 2 ≤ ‖m * ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x z i)‖ := le_of_lt hx
      exact pow_le_pow_left₀ (by positivity : 0 ≤ t * Ψ ^ 2) hle (2 * p)
    have hmarkov : thr * (Measure.pi ν).real (badPt pt) ≤ ∫ x, f x ∂(Measure.pi ν) := by
      have h1 := mul_meas_ge_le_integral_of_nonneg (μ := Measure.pi ν) (f := f)
        (ae_of_all _ fun x ↦ by dsimp only [f]; positivity) hf_int thr
      exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub_pt (hpi_ne_top _)) hthr_pos.le).trans
        h1
    have hthr_eq : thr = t ^ (2 * p) * Ψ ^ (4 * p) := by
      dsimp only [thr]; rw [mul_pow, ← pow_mul]; congr 2; ring
    have hΨ4p_ge : ((N : ℝ) ^ (2 * p))⁻¹ ≤ Ψ ^ (4 * p) := by
      have h1 := pow_le_pow_left₀ (by positivity) hΨ_lo (4 * p)
      have h2 : ((Real.sqrt (N : ℝ))⁻¹) ^ (4 * p) = ((N : ℝ) ^ (2 * p))⁻¹ := by
        rw [inv_pow, show 4 * p = 2 * (2 * p) by ring, pow_mul, Real.sq_sqrt hNpos.le]
      rwa [h2] at h1
    have hthr_ge : ((N : ℝ) ^ (2 * p))⁻¹ ≤ thr := by
      rw [hthr_eq]
      have ht_ge : 1 ≤ t ^ (2 * p) := one_le_pow₀ ht
      calc ((N : ℝ) ^ (2 * p))⁻¹ = 1 * ((N : ℝ) ^ (2 * p))⁻¹ := (one_mul _).symm
        _ ≤ t ^ (2 * p) * Ψ ^ (4 * p) := mul_le_mul ht_ge hΨ4p_ge (by positivity) (by positivity)
    have htail_nn : 0 ≤ fluctAvgTailConst p μ * (N : ℝ) ^ (fluctAvgTailExp p) *
        q ^ ((4 * p : ℝ)⁻¹) := by
      have hμ0 : 0 ≤ μ (8 * p * (4 * p + 2)) := by
        rw [isStandardRealWignerFamily_def] at hW
        exact (hW.2.2.2.2 (8 * p * (4 * p + 2)) (by nlinarith)).1.le
      have hC := (fluctAvgTailConst_pos hp hμ0).le
      have hq_nn : 0 ≤ q := measureReal_nonneg
      positivity
    rw [← le_div_iff₀' hthr_pos] at hmarkov
    refine hmarkov.trans ((div_le_div_of_nonneg_right hmom hthr_pos.le).trans ?_)
    rw [add_div]
    have hterm1 : fluctAvgMainConst p * Ψ ^ (4 * p) / thr = fluctAvgMainConst p / t ^ (2 * p) := by
      rw [hthr_eq]
      field_simp [(pow_pos hΨ_pos (4 * p)).ne', (pow_pos (by linarith : 0 < t) (2 * p)).ne']
    have hterm2 : fluctAvgTailConst p μ * (N : ℝ) ^ (fluctAvgTailExp p) * q ^ ((4 * p : ℝ)⁻¹) /
        thr ≤ fluctAvgTailConst p μ * (N : ℝ) ^ (fluctAvgTailExp p + 2 * p) *
          q ^ ((4 * p : ℝ)⁻¹) := by
      have hinv_le : thr⁻¹ ≤ (N : ℝ) ^ (2 * p) := by
        calc thr⁻¹ ≤ (((N : ℝ) ^ (2 * p))⁻¹)⁻¹ := inv_anti₀ (by positivity) hthr_ge
          _ = (N : ℝ) ^ (2 * p) := inv_inv _
      rw [div_eq_mul_inv]
      calc fluctAvgTailConst p μ * (N : ℝ) ^ (fluctAvgTailExp p) * q ^ ((4 * p : ℝ)⁻¹) * thr⁻¹
          ≤ fluctAvgTailConst p μ * (N : ℝ) ^ (fluctAvgTailExp p) * q ^ ((4 * p : ℝ)⁻¹) *
              (N : ℝ) ^ (2 * p) := mul_le_mul_of_nonneg_left hinv_le htail_nn
        _ = fluctAvgTailConst p μ * (N : ℝ) ^ (fluctAvgTailExp p + 2 * p) *
              q ^ ((4 * p : ℝ)⁻¹) := by rw [pow_add]; ring
    rw [hterm1]
    exact add_le_add (le_refl _) hterm2
  have hptBound_nn : 0 ≤ ptBound := by
    have hμ0 : 0 ≤ μ (8 * p * (4 * p + 2)) := by
      rw [isStandardRealWignerFamily_def] at hW
      exact (hW.2.2.2.2 (8 * p * (4 * p + 2)) (by nlinarith)).1.le
    have h1 := (fluctAvgMainConst_pos hp).le
    have h2 := (fluctAvgTailConst_pos hp hμ0).le
    have hq_nn : 0 ≤ q := measureReal_nonneg
    dsimp only [ptBound]; positivity
  calc (Measure.pi ν).real Ω_fluctᶜ
      ≤ (Measure.pi ν).real (⋃ pt ∈ Gset, badPt pt) := measureReal_mono hsub (hpi_ne_top _)
    _ ≤ ∑ pt ∈ Gset, (Measure.pi ν).real (badPt pt) := measureReal_biUnion_le_sum _ _ _
    _ ≤ ∑ _pt ∈ Gset, ptBound := Finset.sum_le_sum hpt
    _ = (Gset.card : ℝ) * ptBound := by simp
    _ ≤ (33 * (N : ℝ) ^ 9) * ptBound := mul_le_mul_of_nonneg_right (card_grid_le hN1) hptBound_nn

end GridFluctAvgMarkov

/-! ### Section 4: `M`-Step Stochastic Bootstrap on `eGrid N × etaSeq N` -/

section StochasticGridBootstrap

/-- Base case (`M = 0`, exponent `1/4`) of the stochastic 2D-grid bootstrap: directly wraps
`weakLocalLaw_on_grid` and `measureReal_not_isGridLdiGood_le` with `t = N^δ`. -/
private lemma strong_grid_bootstrap_base (μ : ℕ → ℝ) {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_hi : δ ≤ 1 / 160) (D K_min : ℕ) :
    ∃ (N₀ : ℕ) (C_err C_prob : ℝ), 1024 ≤ N₀ ∧ 0 < C_err ∧ 0 ≤ C_prob ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∃ Ω : Set (UpperTri N → ℝ), MeasurableSet Ω ∧
          (∀ x ∈ Ω, IsGridLdiGood N x K_min ((N : ℝ) ^ δ) ∧
            ∀ E ∈ eGrid N, ∀ j : Fin (10 * N ^ 4 + 1),
              ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x -
                  ((E : ℂ) + (etaSeq N j : ℂ) * I) • 1)⁻¹).trace -
                resolventTransform (semicircleReal 0 1) ((E : ℂ) + (etaSeq N j : ℂ) * I)‖ ≤
              C_err * (N : ℝ) ^ (4 * δ) / ((N : ℝ) * etaSeq N j) ^ (bootstrapExp 0)) ∧
          (∀ (ν : UpperTri N → Measure ℝ) (c₂ : ℝ), IsStandardRealWignerFamily N ν c₂ μ →
            (Measure.pi ν).real Ωᶜ ≤ C_prob / (N : ℝ) ^ D) := by
  let q : ℕ := Nat.ceil (((D : ℝ) + (K_min : ℝ) + 11) / (2 * δ)) + 1
  have hq_pos : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le _)
  have hq_exp : (D : ℝ) + (K_min : ℝ) + 11 ≤ 2 * (q : ℝ) * δ := by
    have h1 : ((D : ℝ) + (K_min : ℝ) + 11) / (2 * δ) ≤ (q : ℝ) := by
      have hc := Nat.le_ceil (((D : ℝ) + (K_min : ℝ) + 11) / (2 * δ))
      have hq_cast : (q : ℝ) = (Nat.ceil (((D : ℝ) + (K_min : ℝ) + 11) / (2 * δ)) : ℝ) + 1 := by
        dsimp only [q]; push_cast; ring
      linarith
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp h1
    linarith
  obtain ⟨N_sm, _, hN_sm⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := 7 * Real.sqrt 14) (α := 15 / 320) (ε := 1 / 8) (by norm_num) (by norm_num)
  refine ⟨max (max 1024 (K_min + 2)) N_sm, 27, 33 * |ldiUnionConst K_min q μ|,
    le_trans (le_max_left _ _) (le_max_left _ _), by norm_num, by positivity, ?_⟩
  intro N hN
  have hN1024 : 1024 ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN
  have hNK : K_min + 2 ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN
  have hNsm : N_sm ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  set t : ℝ := (N : ℝ) ^ δ
  have ht : 1 ≤ t := Real.one_le_rpow hN_ge1 hδ_pos.le
  have ht_pos : 0 < t := by linarith
  refine ⟨{x | IsGridLdiGood N x K_min t}, measurableSet_isGridLdiGood hN1 K_min t, ?_, ?_⟩
  · intro x hx
    refine ⟨hx, fun E hE j ↦ ?_⟩
    have ht_small : 7 * Real.sqrt (14 * t / (N : ℝ) ^ ((1 : ℝ) / 10)) ≤ 1 / 8 := by
      have h1 : 14 * t / (N : ℝ) ^ ((1 : ℝ) / 10) ≤ 14 * (N : ℝ) ^ (-(15 : ℝ) / 160) := by
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        dsimp only [t]
        rw [← Real.rpow_sub hNpos]
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      have h2 : 7 * Real.sqrt (14 * t / (N : ℝ) ^ ((1 : ℝ) / 10)) ≤
          7 * Real.sqrt 14 * (N : ℝ) ^ (-(15 : ℝ) / 320) := by
        calc 7 * Real.sqrt (14 * t / (N : ℝ) ^ ((1 : ℝ) / 10))
            ≤ 7 * Real.sqrt (14 * (N : ℝ) ^ (-(15 : ℝ) / 160)) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (by norm_num)
          _ = 7 * (Real.sqrt 14 * Real.sqrt ((N : ℝ) ^ (-(15 : ℝ) / 160))) := by
              rw [Real.sqrt_mul (by norm_num)]
          _ = 7 * Real.sqrt 14 * (N : ℝ) ^ (-(15 : ℝ) / 320) := by
              rw [Real.sqrt_eq_rpow ((N : ℝ) ^ (-(15 : ℝ) / 160)), ← Real.rpow_mul hNpos.le,
                ← mul_assoc]
              have hexp : (-(15 : ℝ) / 160) * (1 / 2 : ℝ) = -(15 : ℝ) / 320 := by norm_num
              rw [hexp]
      exact h2.trans (by simpa only [neg_div] using hN_sm N hNsm)
    have hweak := (weakLocalLaw_on_grid hN1024 ht ht_small hx E hE j).2
    have hη_pos : 0 < etaSeq N j :=
      (Real.rpow_pos_of_pos hNpos _).trans_le (etaSeq_bounds hN1 j).1
    have hden_pos : 0 < (N : ℝ) * etaSeq N j := mul_pos hNpos hη_pos
    have h4δ : t ^ (4 : ℕ) = (N : ℝ) ^ (4 * δ) := by
      dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; ring
    have h7_le : 7 * Real.sqrt 14 * Real.sqrt t ≤ 27 * (N : ℝ) ^ (4 * δ) := by
      have hsq14 : 7 * Real.sqrt 14 ≤ 27 := by
        have h1 : Real.sqrt 14 ≤ 27 / 7 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith
      have hsqt : Real.sqrt t ≤ t ^ (4 : ℕ) := by
        have h1 : Real.sqrt t ≤ t := by
          rw [Real.sqrt_le_left ht_pos.le]; nlinarith
        have h2 : t ≤ t ^ (4 : ℕ) := by
          calc t = t ^ (1 : ℕ) := (pow_one t).symm
            _ ≤ t ^ (4 : ℕ) := pow_le_pow_right₀ ht (by norm_num)
        exact h1.trans h2
      rw [← h4δ]
      exact mul_le_mul hsq14 hsqt (Real.sqrt_nonneg _) (by norm_num)
    have hrew : 7 * Real.sqrt (14 * t / Real.sqrt ((N : ℝ) * etaSeq N j)) =
        7 * Real.sqrt 14 * Real.sqrt t / ((N : ℝ) * etaSeq N j) ^ (bootstrapExp 0) := by
      rw [bootstrapExp_zero, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_eq_rpow (Real.sqrt _), Real.sqrt_eq_rpow ((N : ℝ) * etaSeq N j),
        ← Real.rpow_mul hden_pos.le, ← mul_div_assoc, ← mul_assoc]
      have hexp : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
      rw [hexp]
    refine hweak.trans ?_
    rw [hrew]
    exact div_le_div_of_nonneg_right h7_le (Real.rpow_pos_of_pos hden_pos _).le
  · intro ν c₂ hW
    have hprob_bd := measureReal_not_isGridLdiGood_le hW hNK hq_pos ht_pos
    have hpow_ge : (N : ℝ) ^ (D + (K_min + 11)) ≤ t ^ (2 * q) := by
      dsimp only [t]
      rw [← Real.rpow_natCast (N : ℝ), ← Real.rpow_natCast ((N : ℝ) ^ δ),
        ← Real.rpow_mul hNpos.le]
      refine Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_
      push_cast; linarith
    have hle_abs : ldiUnionConst K_min q μ ≤ |ldiUnionConst K_min q μ| := le_abs_self _
    have h1 : 33 * ldiUnionConst K_min q μ * (N : ℝ) ^ (K_min + 11) / t ^ (2 * q) ≤
        33 * |ldiUnionConst K_min q μ| * (N : ℝ) ^ (K_min + 11) / t ^ (2 * q) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_abs (by norm_num))
          (by positivity)) (by positivity)
    have h2 : 33 * |ldiUnionConst K_min q μ| * (N : ℝ) ^ (K_min + 11) / t ^ (2 * q) ≤
        33 * |ldiUnionConst K_min q μ| / (N : ℝ) ^ D := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 33 * |ldiUnionConst K_min q μ| * (N : ℝ) ^ (K_min + 11) * (N : ℝ) ^ D
          = 33 * |ldiUnionConst K_min q μ| * (N : ℝ) ^ (D + (K_min + 11)) := by
            rw [pow_add]; ring
        _ ≤ 33 * |ldiUnionConst K_min q μ| * t ^ (2 * q) :=
            mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    exact hprob_bd.trans (h1.trans h2)

/-- Helper: algebraic bound showing `Λ j ≤ 1/4` and `Ψ(E, j) ≤ 1/4` on the 2D grid for `N`
sufficiently large. -/
private lemma grid_lambda_and_psi_small {N p : ℕ} (hN : 1024 ≤ N) {δ α C_prev : ℝ}
    (hδ_pos : 0 < δ) (hδ_hi : δ ≤ 1 / 160) (hα_lo : 1 / 4 ≤ α) (hC_pos : 0 < C_prev)
    (hN_Λ : C_prev * (N : ℝ) ^ (-(1 : ℝ) / 40) ≤ 1 / 4)
    (hN_Ψ : (92 + 46 * (2 * (p : ℝ) + 3) + 1) * (N : ℝ) ^ (-(1 : ℝ) / 20) ≤ 1 / 4) :
    let t := (N : ℝ) ^ δ
    let Λ : Fin (10 * N ^ 4 + 1) → ℝ :=
      fun j ↦ C_prev * (N : ℝ) ^ (4 * δ) / ((N : ℝ) * etaSeq N j) ^ α
    (∀ j, Λ j ≤ 1 / 4) ∧
    (∀ E ∈ eGrid N, ∀ j : Fin (10 * N ^ 4 + 1),
      let z := (E : ℂ) + (etaSeq N j : ℂ) * I
      46 * t * Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + Λ j) /
          ((N : ℝ) * etaSeq N j)) +
        46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * etaSeq N j) +
          t / Real.sqrt (N : ℝ) ≤ 1 / 4) := by
  intro t Λ
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNη_ge : ∀ j, (N : ℝ) ^ ((1 : ℝ) / 5) ≤ (N : ℝ) * etaSeq N j := fun j ↦ by
    calc (N : ℝ) ^ ((1 : ℝ) / 5)
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(4 : ℝ) / 5) := by
          rw [← Real.rpow_add hNpos]; congr 1; norm_num
      _ = (N : ℝ) * (N : ℝ) ^ (-(4 : ℝ) / 5) := by rw [Real.rpow_one]
      _ ≤ (N : ℝ) * etaSeq N j := mul_le_mul_of_nonneg_left (etaSeq_bounds hN1 j).1 hNpos.le
  have hΛ_le : ∀ j, Λ j ≤ 1 / 4 := fun j ↦ by
    have hden : (N : ℝ) ^ ((1 : ℝ) / 20) ≤ ((N : ℝ) * etaSeq N j) ^ α := by
      calc (N : ℝ) ^ ((1 : ℝ) / 20)
          = ((N : ℝ) ^ ((1 : ℝ) / 5)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_mul hNpos.le]; congr 1; norm_num
        _ ≤ ((N : ℝ) ^ ((1 : ℝ) / 5)) ^ α :=
            Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hN_ge1 (by norm_num)) hα_lo
        _ ≤ ((N : ℝ) * etaSeq N j) ^ α :=
            Real.rpow_le_rpow (Real.rpow_pos_of_pos hNpos _).le (hNη_ge j) (by linarith)
    have h1 : Λ j ≤ C_prev * (N : ℝ) ^ (-(1 : ℝ) / 40) := by
      dsimp only [Λ]
      calc C_prev * (N : ℝ) ^ (4 * δ) / ((N : ℝ) * etaSeq N j) ^ α
          ≤ C_prev * (N : ℝ) ^ (4 * δ) / (N : ℝ) ^ ((1 : ℝ) / 20) :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hNpos _) hden
        _ = C_prev * (N : ℝ) ^ (4 * δ - 1 / 20) := by
            rw [mul_div_assoc, ← Real.rpow_sub hNpos]
        _ ≤ C_prev * (N : ℝ) ^ (-(1 : ℝ) / 40) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) hC_pos.le
    exact h1.trans hN_Λ
  refine ⟨hΛ_le, fun E _ j ↦ ?_⟩
  let z : ℂ := (E : ℂ) + (etaSeq N j : ℂ) * I
  have hη_pos : 0 < etaSeq N j :=
    (Real.rpow_pos_of_pos hNpos _).trans_le (etaSeq_bounds hN1 j).1
  have hz_pos : 0 < z.im := by simpa [z] using hη_pos
  have hm_im_le1 : (resolventTransform (semicircleReal 0 1) z).im ≤ 1 :=
    (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
      (norm_resolventTransform_semicircleReal_zero_one_le_one hz_pos))
  have ht1 : 1 ≤ t := Real.one_le_rpow hN_ge1 hδ_pos.le
  have hterm1 : 46 * t * Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + Λ j) /
      ((N : ℝ) * etaSeq N j)) ≤ 92 * (N : ℝ) ^ (-(1 : ℝ) / 20) := by
    have hnum : (resolventTransform (semicircleReal 0 1) z).im + Λ j ≤ 4 := by
      linarith [hΛ_le j]
    have hfrac : ((resolventTransform (semicircleReal 0 1) z).im + Λ j) /
        ((N : ℝ) * etaSeq N j) ≤ 4 / (N : ℝ) ^ ((1 : ℝ) / 5) :=
      div_le_div₀ (by norm_num) hnum (Real.rpow_pos_of_pos hNpos _) (hNη_ge j)
    have hsq : Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + Λ j) /
        ((N : ℝ) * etaSeq N j)) ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 10) := by
      calc Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + Λ j) /
              ((N : ℝ) * etaSeq N j))
          ≤ Real.sqrt (4 / (N : ℝ) ^ ((1 : ℝ) / 5)) := Real.sqrt_le_sqrt hfrac
        _ = 2 / (N : ℝ) ^ ((1 : ℝ) / 10) := by
            rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
              Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
            congr 2; norm_num
        _ = 2 * (N : ℝ) ^ (-(1 : ℝ) / 10) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hNpos.le]; congr 2; norm_num
    calc 46 * t * Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + Λ j) /
            ((N : ℝ) * etaSeq N j))
        ≤ 46 * t * (2 * (N : ℝ) ^ (-(1 : ℝ) / 10)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 92 * (N : ℝ) ^ (δ + -(1 : ℝ) / 10) := by
          dsimp only [t]; rw [Real.rpow_add hNpos]; ring
      _ ≤ 92 * (N : ℝ) ^ (-(1 : ℝ) / 20) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) (by norm_num)
  have hterm2 : 46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * etaSeq N j) ≤
      46 * (2 * (p : ℝ) + 3) * (N : ℝ) ^ (-(1 : ℝ) / 20) := by
    have htp : t + (2 * p + 2 : ℝ) ≤ (2 * (p : ℝ) + 3) * t := by
      have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p; nlinarith
    have hnum : 46 * t * (t + (2 * p + 2 : ℝ)) ≤ 46 * (2 * (p : ℝ) + 3) * (N : ℝ) ^ (2 * δ) := by
      have ht2 : t * t = (N : ℝ) ^ (2 * δ) := by
        dsimp only [t]; rw [← Real.rpow_add hNpos]; congr 1; ring
      have h1 := mul_le_mul_of_nonneg_left htp (by positivity : 0 ≤ 46 * t)
      calc 46 * t * (t + (2 * p + 2 : ℝ))
          ≤ 46 * t * ((2 * (p : ℝ) + 3) * t) := h1
        _ = 46 * (2 * (p : ℝ) + 3) * (t * t) := by ring
        _ = 46 * (2 * (p : ℝ) + 3) * (N : ℝ) ^ (2 * δ) := by rw [ht2]
    calc 46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * etaSeq N j)
        ≤ 46 * (2 * (p : ℝ) + 3) * (N : ℝ) ^ (2 * δ) / (N : ℝ) ^ ((1 : ℝ) / 5) :=
          div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos hNpos _) (hNη_ge j)
      _ = 46 * (2 * (p : ℝ) + 3) * (N : ℝ) ^ (2 * δ - 1 / 5) := by
          rw [mul_div_assoc, ← Real.rpow_sub hNpos]
      _ ≤ 46 * (2 * (p : ℝ) + 3) * (N : ℝ) ^ (-(1 : ℝ) / 20) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) (by positivity)
  have hterm3 : t / Real.sqrt (N : ℝ) ≤ 1 * (N : ℝ) ^ (-(1 : ℝ) / 20) := by
    rw [one_mul, Real.sqrt_eq_rpow]
    dsimp only [t]
    rw [← Real.rpow_sub hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  linarith [show (92 + 46 * (2 * (p : ℝ) + 3) + 1) * (N : ℝ) ^ (-(1 : ℝ) / 20) =
    92 * (N : ℝ) ^ (-(1 : ℝ) / 20) +
      46 * (2 * (p : ℝ) + 3) * (N : ℝ) ^ (-(1 : ℝ) / 20) +
      1 * (N : ℝ) ^ (-(1 : ℝ) / 20) by ring]

/-- **Single stochastic fluctuation-averaging bootstrap step** (`α → (1 + α) / 2`):
takes any prior strong-grid estimate at exponent `α ∈ [1/4, 1]` universally quantified over
`(D', K')`, and produces an improved estimate at exponent `(1 + α) / 2` together with the exterior
`2 B / ‖D‖` bound with `B = sharpResidualBound N z (C_A * N^(4δ)) (C_prev * N^(4δ) / (N η)^α)`. -/
theorem strong_grid_bootstrap_step (μ : ℕ → ℝ) {δ α : ℝ} (hδ_pos : 0 < δ) (hδ_hi : δ ≤ 1 / 160)
    (hα_lo : 1 / 4 ≤ α) (hα_hi : α ≤ 1) (D K_min : ℕ)
    (hprev : ∀ (D' K' : ℕ),
      ∃ (N₀ : ℕ) (C_err C_prob : ℝ), 1024 ≤ N₀ ∧ 0 < C_err ∧ 0 ≤ C_prob ∧
        ∀ (N : ℕ), N₀ ≤ N →
          ∃ Ω : Set (UpperTri N → ℝ), MeasurableSet Ω ∧
            (∀ x ∈ Ω, IsGridLdiGood N x K' ((N : ℝ) ^ δ) ∧
              ∀ E ∈ eGrid N, ∀ j : Fin (10 * N ^ 4 + 1),
                ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x -
                    ((E : ℂ) + (etaSeq N j : ℂ) * I) • 1)⁻¹).trace -
                  resolventTransform (semicircleReal 0 1) ((E : ℂ) + (etaSeq N j : ℂ) * I)‖ ≤
                C_err * (N : ℝ) ^ (4 * δ) / ((N : ℝ) * etaSeq N j) ^ α) ∧
            (∀ (ν : UpperTri N → Measure ℝ) (c₂ : ℝ), IsStandardRealWignerFamily N ν c₂ μ →
              (Measure.pi ν).real Ωᶜ ≤ C_prob / (N : ℝ) ^ D')) :
    ∃ (N₀ : ℕ) (C_A C_prev C_next C_prob : ℝ),
      1024 ≤ N₀ ∧ 0 < C_A ∧ 0 < C_prev ∧ 0 < C_next ∧ 0 ≤ C_prob ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∃ Ω : Set (UpperTri N → ℝ), MeasurableSet Ω ∧
          (∀ x ∈ Ω, IsGridLdiGood N x K_min ((N : ℝ) ^ δ) ∧
            ∀ E ∈ eGrid N, ∀ j : Fin (10 * N ^ 4 + 1),
              let z := (E : ℂ) + (etaSeq N j : ℂ) * I
              let mA := ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace
              let Λ := C_prev * (N : ℝ) ^ (4 * δ) / ((N : ℝ) * etaSeq N j) ^ α
              let B := sharpResidualBound N z (C_A * (N : ℝ) ^ (4 * δ)) Λ
              (6 * Real.sqrt B < ‖semicircleStabilityDenom 0 1 z‖ →
                ‖mA - resolventTransform (semicircleReal 0 1) z‖ ≤
                  2 * B / ‖semicircleStabilityDenom 0 1 z‖) ∧
              ‖mA - resolventTransform (semicircleReal 0 1) z‖ ≤
                C_next * (N : ℝ) ^ (4 * δ) / ((N : ℝ) * etaSeq N j) ^ ((1 + α) / 2)) ∧
          (∀ (ν : UpperTri N → Measure ℝ) (c₂ : ℝ), IsStandardRealWignerFamily N ν c₂ μ →
            (Measure.pi ν).real Ωᶜ ≤ C_prob / (N : ℝ) ^ D) := by
  let p : ℕ := Nat.ceil (((D : ℝ) + 9) / (2 * δ)) + 1
  have hp : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le _)
  have hp_exp : (D : ℝ) + 9 ≤ 2 * (p : ℝ) * δ := by
    have h1 : ((D : ℝ) + 9) / (2 * δ) ≤ (p : ℝ) := by
      have hc := Nat.le_ceil (((D : ℝ) + 9) / (2 * δ))
      have hp_cast : (p : ℝ) = (Nat.ceil (((D : ℝ) + 9) / (2 * δ)) : ℝ) + 1 := by
        dsimp only [p]; push_cast; ring
      linarith
    linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * δ)).mp h1]
  let D_prev : ℕ := 4 * p * (D + fluctAvgTailExp p + 2 * p + 9)
  let K_prev : ℕ := max K_min (2 * p + 1)
  obtain ⟨N_prev, C_prev, C_prob_prev, hN_prev1024, hC_prev_pos, hC_prob_prev_nn, hΩ_prev_ex⟩ :=
    hprev D_prev K_prev
  obtain ⟨N_Λ, _, hN_Λ⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := C_prev) (α := 1 / 40) (ε := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨N_Ψ, _, hN_Ψ⟩ := exists_nat_ge_mul_rpow_neg_le
    (C := 92 + 46 * (2 * (p : ℝ) + 3) + 1) (α := 1 / 20) (ε := 1 / 4) (by norm_num) (by norm_num)
  set C_A : ℝ := 90000 * (2 * (p : ℝ) + 3)
  set C_next : ℝ := 70 * C_A + 7 * Real.sqrt (C_A * C_prev)
  set C_prob : ℝ := C_prob_prev + 33 * fluctAvgMainConst p +
    33 * |fluctAvgTailConst p μ| * C_prob_prev ^ ((4 * p : ℝ)⁻¹)
  have hC_A_pos : 0 < C_A := by dsimp only [C_A]; positivity
  have hC_next_pos : 0 < C_next := by
    dsimp only [C_next]; have := Real.sqrt_nonneg (C_A * C_prev); linarith
  have hC_prob_nn : 0 ≤ C_prob := by
    have h1 := (fluctAvgMainConst_pos hp).le
    have h2 : 0 ≤ C_prob_prev ^ ((4 * p : ℝ)⁻¹) := Real.rpow_nonneg hC_prob_prev_nn _
    dsimp only [C_prob]; positivity
  refine ⟨max N_prev (max N_Λ N_Ψ), C_A, C_prev, C_next, C_prob,
    hN_prev1024.trans (le_max_left _ _), hC_A_pos, hC_prev_pos, hC_next_pos, hC_prob_nn, ?_⟩
  intro N hN
  have hN_p : N_prev ≤ N := (le_max_left _ _).trans hN
  have hN1024 : 1024 ≤ N := hN_prev1024.trans hN_p
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  obtain ⟨Ω_prev, hΩ_prev_meas, hΩ_prev_good, hΩ_prev_prob⟩ := hΩ_prev_ex N hN_p
  set t : ℝ := (N : ℝ) ^ δ
  have ht : 1 ≤ t := Real.one_le_rpow hN_ge1 hδ_pos.le
  let Λ : Fin (10 * N ^ 4 + 1) → ℝ :=
    fun j ↦ C_prev * (N : ℝ) ^ (4 * δ) / ((N : ℝ) * etaSeq N j) ^ α
  have hΛ_nn : ∀ j, 0 ≤ Λ j := fun j ↦ by
    have hη_pos : 0 < etaSeq N j :=
      (Real.rpow_pos_of_pos hNpos _).trans_le (etaSeq_bounds hN1 j).1
    dsimp only [Λ]; positivity
  have ⟨hΛ_hi, hΨ_small⟩ := grid_lambda_and_psi_small (p := p) hN1024 hδ_pos hδ_hi hα_lo
    hC_prev_pos
    (by simpa only [neg_div] using hN_Λ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
    (by simpa only [neg_div] using hN_Ψ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
  have hΛ_mono : ∀ (k : ℕ) (hk : k + 1 ≤ 10 * N ^ 4),
      Λ ⟨k, by omega⟩ ≤ Λ ⟨k + 1, by omega⟩ := fun k hk ↦ by
    have hη_pos : 0 < etaSeq N ⟨k + 1, by omega⟩ :=
      (Real.rpow_pos_of_pos hNpos _).trans_le (etaSeq_bounds hN1 _).1
    refine div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) _) ?_
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (etaSeq_anti_and_step hN1 k hk).1 hNpos.le) (by linarith)
  let Ω_fluct : Set (UpperTri N → ℝ) := {x | ∀ E ∈ eGrid N, ∀ j : Fin (10 * N ^ 4 + 1),
    let z := (E : ℂ) + (etaSeq N j : ℂ) * I
    ‖resolventTransform (semicircleReal 0 1) z *
        ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x z i)‖ ≤
      t * (46 * t * Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + Λ j) /
          ((N : ℝ) * etaSeq N j)) +
        46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * etaSeq N j) +
          t / Real.sqrt (N : ℝ)) ^ 2}
  have hΩ_fluct_meas : MeasurableSet Ω_fluct := by
    have heq : Ω_fluct = ⋂ E ∈ eGrid N, ⋂ j : Fin (10 * N ^ 4 + 1),
        {x : UpperTri N → ℝ |
          let z := (E : ℂ) + (etaSeq N j : ℂ) * I
          ‖resolventTransform (semicircleReal 0 1) z *
              ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x z i)‖ ≤
            t * (46 * t * Real.sqrt (((resolventTransform (semicircleReal 0 1) z).im + Λ j) /
                ((N : ℝ) * etaSeq N j)) +
              46 * t * (t + (2 * p + 2 : ℝ)) / ((N : ℝ) * etaSeq N j) +
                t / Real.sqrt (N : ℝ)) ^ 2} := by
      ext x; simp only [Ω_fluct, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq]
    refine Finset.measurableSet_biInter _ fun E _ ↦ MeasurableSet.iInter fun j ↦ ?_
    have hη_pos : 0 < etaSeq N j :=
      (Real.rpow_pos_of_pos hNpos _).trans_le (etaSeq_bounds hN1 j).1
    have hz_ne : ((E : ℂ) + (etaSeq N j : ℂ) * I).im ≠ 0 := by simpa using hη_pos.ne'
    have hf_cont : Continuous (fun x : UpperTri N → ℝ ↦
        ‖resolventTransform (semicircleReal 0 1) ((E : ℂ) + (etaSeq N j : ℂ) * I) *
          ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x ((E : ℂ) + (etaSeq N j : ℂ) * I) i)‖) :=
      (continuous_const.mul (continuous_const.mul
        (continuous_finsetSum _ fun i _ ↦ continuous_rowFluct hz_ne i))).norm
    exact measurableSet_le hf_cont.measurable measurable_const
  refine ⟨Ω_prev ∩ Ω_fluct, hΩ_prev_meas.inter hΩ_fluct_meas, ?_, ?_⟩
  · intro x ⟨hx_prev, hx_fluct⟩
    have hldi_Kprev := (hΩ_prev_good x hx_prev).1
    have hldi_Kmin : IsGridLdiGood N x K_min t := by
      rw [isGridLdiGood_def] at hldi_Kprev ⊢
      intro E hE j
      have h0 := (isLdiGood_def N x _ K_prev t).mp (hldi_Kprev E hE j)
      rw [isLdiGood_def]
      have hle : K_min ≤ K_prev := le_max_left _ _
      exact ⟨h0.1, fun T hT ↦ h0.2.1 T (hT.trans hle), fun T hT ↦ h0.2.2 T (hT.trans hle)⟩
    refine ⟨hldi_Kmin, fun E hE ↦ ?_⟩
    have hA_ge : 90000 * t ^ 3 * (t + (2 * p + 2 : ℝ)) ≤ C_A * (N : ℝ) ^ (4 * δ) := by
      have ht4 : t ^ 3 * t = (N : ℝ) ^ (4 * δ) := by
        dsimp only [t]
        rw [← pow_succ, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; ring
      have htp : t + (2 * p + 2 : ℝ) ≤ (2 * (p : ℝ) + 3) * t := by
        have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p; nlinarith
      dsimp only [C_A]
      have h1 := mul_le_mul_of_nonneg_left htp (by positivity : 0 ≤ 90000 * t ^ 3)
      calc 90000 * t ^ 3 * (t + (2 * p + 2 : ℝ))
          ≤ 90000 * t ^ 3 * ((2 * (p : ℝ) + 3) * t) := h1
        _ = 90000 * (2 * (p : ℝ) + 3) * (t ^ 3 * t) := by ring
        _ = 90000 * (2 * (p : ℝ) + 3) * (N : ℝ) ^ (4 * δ) := by rw [ht4]
    have hldi1 : ∀ j, IsLdiGood N x ((E : ℂ) + (etaSeq N j : ℂ) * I) 1 t := fun j ↦ by
      have h0 := (isLdiGood_def N x _ K_prev t).mp
        ((isGridLdiGood_def N x K_prev t).mp hldi_Kprev E hE j)
      rw [isLdiGood_def]
      have h1K : 1 ≤ K_prev := le_trans (by omega : 1 ≤ 2 * p + 1) (le_max_right _ _)
      exact ⟨h0.1, fun T hT ↦ h0.2.1 T (hT.trans h1K), fun T hT ↦ h0.2.2 T (hT.trans h1K)⟩
    have hline := sharp_vertical_bootstrap_on_line hN1024 (E := E) ht hA_ge Λ hΛ_nn hΛ_hi
      hΛ_mono hldi1 (fun j ↦ (hΩ_prev_good x hx_prev).2 E hE j) (hΨ_small E hE) (hx_fluct E hE)
    intro j
    refine ⟨(hline j).1, (hline j).2.trans ?_⟩
    set u : ℝ := (N : ℝ) * etaSeq N j
    have hu_ge1 : 1 ≤ u := by
      dsimp only [u]
      calc (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) := Real.one_le_rpow hN_ge1 (by norm_num)
        _ = (N : ℝ) * (N : ℝ) ^ (-(4 : ℝ) / 5) := by
            rw [← Real.rpow_one_add' hNpos.le (by norm_num)]; congr 1; norm_num
        _ ≤ (N : ℝ) * etaSeq N j := mul_le_mul_of_nonneg_left (etaSeq_bounds hN1 j).1 hNpos.le
    have hu_pos : 0 < u := by linarith
    have ht1 : 70 * (C_A * (N : ℝ) ^ (4 * δ)) / u ≤
        70 * C_A * (N : ℝ) ^ (4 * δ) / u ^ ((1 + α) / 2) := by
      have hup : u ^ ((1 + α) / 2) ≤ u := by
        calc u ^ ((1 + α) / 2) ≤ u ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hu_ge1 (by linarith)
          _ = u := Real.rpow_one u
      rw [← mul_assoc 70 C_A]
      exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hu_pos _) hup
    have ht2 : 7 * Real.sqrt (C_A * (N : ℝ) ^ (4 * δ) * Λ j / u) =
        7 * Real.sqrt (C_A * C_prev) * (N : ℝ) ^ (4 * δ) / u ^ ((1 + α) / 2) := by
      have hrew : C_A * (N : ℝ) ^ (4 * δ) * Λ j / u =
          (C_A * C_prev) * ((N : ℝ) ^ (4 * δ)) ^ 2 / u ^ (1 + α) := by
        rw [Real.rpow_add hu_pos, Real.rpow_one]
        dsimp only [Λ, u]
        have hu_ne : (N : ℝ) * etaSeq N j ≠ 0 := hu_pos.ne'
        have hua_ne : ((N : ℝ) * etaSeq N j) ^ α ≠ 0 := (Real.rpow_pos_of_pos hu_pos α).ne'
        field_simp [hu_ne, hua_ne]
      rw [hrew, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (Real.rpow_pos_of_pos hNpos _).le,
        Real.sqrt_eq_rpow (u ^ (1 + α)), ← Real.rpow_mul hu_pos.le]
      have hexp : (1 + α) * (1 / 2 : ℝ) = (1 + α) / 2 := by ring
      rw [hexp]; ring
    dsimp only [C_next]
    linarith [show (70 * C_A + 7 * Real.sqrt (C_A * C_prev)) * (N : ℝ) ^ (4 * δ) /
        u ^ ((1 + α) / 2) =
      70 * C_A * (N : ℝ) ^ (4 * δ) / u ^ ((1 + α) / 2) +
        7 * Real.sqrt (C_A * C_prev) * (N : ℝ) ^ (4 * δ) / u ^ ((1 + α) / 2) by ring]
  · intro ν c₂ hW
    have hprob : ∀ q, IsProbabilityMeasure (ν q) := by
      rw [isStandardRealWignerFamily_def] at hW; exact hW.1
    have hldi_2p1 : ∀ x ∈ Ω_prev, IsGridLdiGood N x (2 * p + 1) t := fun x hx ↦ by
      have h0 := (hΩ_prev_good x hx).1
      rw [isGridLdiGood_def] at h0 ⊢
      intro E hE j
      have h1 := (isLdiGood_def N x _ K_prev t).mp (h0 E hE j)
      rw [isLdiGood_def]
      have hle : 2 * p + 1 ≤ K_prev := le_max_right _ _
      exact ⟨h1.1, fun T hT ↦ h1.2.1 T (hT.trans hle), fun T hT ↦ h1.2.2 T (hT.trans hle)⟩
    have hfluct_bd := (fluctAvg_grid_markov_bound hN1024 hW hp ht Λ hΛ_nn hΛ_hi hΨ_small
      hΩ_prev_meas hldi_2p1 (fun x hx ↦ (hΩ_prev_good x hx).2)).2
    have hprev_bd := hΩ_prev_prob ν c₂ hW
    have hunion : (Measure.pi ν).real (Ω_prev ∩ Ω_fluct)ᶜ ≤
        (Measure.pi ν).real Ω_prevᶜ + (Measure.pi ν).real Ω_fluctᶜ := by
      rw [Set.compl_inter]
      exact measureReal_union_le _ _
    have hp1 : (Measure.pi ν).real Ω_prevᶜ ≤ C_prob_prev / (N : ℝ) ^ D := by
      refine hprev_bd.trans (div_le_div_of_nonneg_left hC_prob_prev_nn (by positivity) ?_)
      refine pow_le_pow_right₀ hN_ge1 ?_
      dsimp only [D_prev]; nlinarith
    have hp2 : 33 * (N : ℝ) ^ 9 * (fluctAvgMainConst p / t ^ (2 * p)) ≤
        33 * fluctAvgMainConst p / (N : ℝ) ^ D := by
      have hpow : (N : ℝ) ^ (D + 9) ≤ t ^ (2 * p) := by
        dsimp only [t]
        rw [← Real.rpow_natCast (N : ℝ), ← Real.rpow_natCast ((N : ℝ) ^ δ),
          ← Real.rpow_mul hNpos.le]
        refine Real.rpow_le_rpow_of_exponent_le hN_ge1 ?_
        push_cast; linarith
      have hC_nn := (fluctAvgMainConst_pos hp).le
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      calc 33 * (N : ℝ) ^ 9 * fluctAvgMainConst p * (N : ℝ) ^ D
          = 33 * fluctAvgMainConst p * (N : ℝ) ^ (D + 9) := by rw [pow_add]; ring
        _ ≤ 33 * fluctAvgMainConst p * t ^ (2 * p) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    have hp3 : 33 * (N : ℝ) ^ 9 * (fluctAvgTailConst p μ * (N : ℝ) ^ (fluctAvgTailExp p + 2 * p) *
        ((Measure.pi ν).real Ω_prevᶜ) ^ ((4 * p : ℝ)⁻¹)) ≤
        33 * |fluctAvgTailConst p μ| * C_prob_prev ^ ((4 * p : ℝ)⁻¹) / (N : ℝ) ^ D := by
      have hμ0 : 0 ≤ μ (8 * p * (4 * p + 2)) := by
        rw [isStandardRealWignerFamily_def] at hW
        exact (hW.2.2.2.2 (8 * p * (4 * p + 2)) (by nlinarith)).1.le
      have htail_nn := (fluctAvgTailConst_pos hp hμ0).le
      have hq_rpow : ((Measure.pi ν).real Ω_prevᶜ) ^ ((4 * p : ℝ)⁻¹) ≤
          C_prob_prev ^ ((4 * p : ℝ)⁻¹) / (N : ℝ) ^ (D + fluctAvgTailExp p + 2 * p + 9) := by
        have h1 := Real.rpow_le_rpow measureReal_nonneg hprev_bd (by positivity : 0 ≤ (4 * p : ℝ)⁻¹)
        rw [Real.div_rpow hC_prob_prev_nn (by positivity)] at h1
        have hden : ((N : ℝ) ^ D_prev) ^ ((4 * p : ℝ)⁻¹) =
            (N : ℝ) ^ (D + fluctAvgTailExp p + 2 * p + 9) := by
          rw [← Real.rpow_natCast (N : ℝ) D_prev, ← Real.rpow_mul hNpos.le,
            ← Real.rpow_natCast (N : ℝ)]
          congr 1
          dsimp only [D_prev]
          have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
          push_cast; field_simp [hp_ne]
        rwa [hden] at h1
      have habs : fluctAvgTailConst p μ ≤ |fluctAvgTailConst p μ| := le_abs_self _
      calc 33 * (N : ℝ) ^ 9 * (fluctAvgTailConst p μ * (N : ℝ) ^ (fluctAvgTailExp p + 2 * p) *
              ((Measure.pi ν).real Ω_prevᶜ) ^ ((4 * p : ℝ)⁻¹))
          ≤ 33 * (N : ℝ) ^ 9 * (fluctAvgTailConst p μ * (N : ℝ) ^ (fluctAvgTailExp p + 2 * p) *
              (C_prob_prev ^ ((4 * p : ℝ)⁻¹) /
                (N : ℝ) ^ (D + fluctAvgTailExp p + 2 * p + 9))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_rpow (by positivity))
              (by positivity)
        _ = 33 * fluctAvgTailConst p μ * C_prob_prev ^ ((4 * p : ℝ)⁻¹) / (N : ℝ) ^ D := by
            have hpow : (N : ℝ) ^ (D + fluctAvgTailExp p + 2 * p + 9) =
                (N : ℝ) ^ D * ((N : ℝ) ^ 9 * (N : ℝ) ^ (fluctAvgTailExp p + 2 * p)) := by
              rw [show D + fluctAvgTailExp p + 2 * p + 9 = D + (9 + (fluctAvgTailExp p + 2 * p)) by
                omega, pow_add, pow_add]
            rw [hpow]
            field_simp [hNpos.ne']
        _ ≤ 33 * |fluctAvgTailConst p μ| * C_prob_prev ^ ((4 * p : ℝ)⁻¹) / (N : ℝ) ^ D :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by norm_num))
                (Real.rpow_nonneg hC_prob_prev_nn _)) (by positivity)
    have hfluct_add :
        33 * (N : ℝ) ^ 9 * (fluctAvgMainConst p / t ^ (2 * p) +
          fluctAvgTailConst p μ * (N : ℝ) ^ (fluctAvgTailExp p + 2 * p) *
            ((Measure.pi ν).real Ω_prevᶜ) ^ ((4 * p : ℝ)⁻¹)) =
        33 * (N : ℝ) ^ 9 * (fluctAvgMainConst p / t ^ (2 * p)) +
        33 * (N : ℝ) ^ 9 * (fluctAvgTailConst p μ * (N : ℝ) ^ (fluctAvgTailExp p + 2 * p) *
          ((Measure.pi ν).real Ω_prevᶜ) ^ ((4 * p : ℝ)⁻¹)) := by ring
    have hsplit : C_prob / (N : ℝ) ^ D = C_prob_prev / (N : ℝ) ^ D +
        33 * fluctAvgMainConst p / (N : ℝ) ^ D +
        33 * |fluctAvgTailConst p μ| * C_prob_prev ^ ((4 * p : ℝ)⁻¹) / (N : ℝ) ^ D := by
      dsimp only [C_prob]; ring
    linarith

/-- **`M`-step stochastic strong local law bootstrap on `eGrid N × etaSeq N`**: for every `μ`,
`0 < δ ≤ 1/160`, `M : ℕ`, and `D K_min : ℕ`, yields uniform constants `(N₀, C_err, C_prob)` and
measurable events `Ω` (independent of `ν, c₂`) on which `IsGridLdiGood N x K_min (N^δ)` and
`‖m_A - m_sc‖ ≤ C_err * N^(4δ) / (N η)^(bootstrapExp M)` hold across the entire 2D grid, with
`P(Ωᶜ) ≤ C_prob / N^D` uniformly over all standard real Wigner families with moment bound `μ`. -/
theorem strong_grid_bootstrap (μ : ℕ → ℝ) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_hi : δ ≤ 1 / 160)
    (M : ℕ) :
    ∀ (D K_min : ℕ),
      ∃ (N₀ : ℕ) (C_err C_prob : ℝ), 1024 ≤ N₀ ∧ 0 < C_err ∧ 0 ≤ C_prob ∧
        ∀ (N : ℕ), N₀ ≤ N →
          ∃ Ω : Set (UpperTri N → ℝ), MeasurableSet Ω ∧
            (∀ x ∈ Ω, IsGridLdiGood N x K_min ((N : ℝ) ^ δ) ∧
              ∀ E ∈ eGrid N, ∀ j : Fin (10 * N ^ 4 + 1),
                ‖((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x -
                    ((E : ℂ) + (etaSeq N j : ℂ) * I) • 1)⁻¹).trace -
                  resolventTransform (semicircleReal 0 1) ((E : ℂ) + (etaSeq N j : ℂ) * I)‖ ≤
                C_err * (N : ℝ) ^ (4 * δ) / ((N : ℝ) * etaSeq N j) ^ (bootstrapExp M)) ∧
            (∀ (ν : UpperTri N → Measure ℝ) (c₂ : ℝ), IsStandardRealWignerFamily N ν c₂ μ →
              (Measure.pi ν).real Ωᶜ ≤ C_prob / (N : ℝ) ^ D) := by
  induction M with
  | zero => exact strong_grid_bootstrap_base μ hδ_pos hδ_hi
  | succ M ih =>
    intro D K_min
    obtain ⟨N₀, _, _, C_next, C_prob, hN₀, _, _, hC_next, hC_prob, hΩ⟩ :=
      strong_grid_bootstrap_step μ hδ_pos hδ_hi (bootstrapExp_bounds M).1 (bootstrapExp_bounds M).2
        D K_min ih
    refine ⟨N₀, C_next, C_prob, hN₀, hC_next, hC_prob, fun N hN ↦ ?_⟩
    obtain ⟨Ω, hmeas, hgood, hprob⟩ := hΩ N hN
    refine ⟨Ω, hmeas, fun x hx ↦ ⟨(hgood x hx).1, fun E hE j ↦ ?_⟩, hprob⟩
    rw [bootstrapExp_succ]
    exact ((hgood x hx).2 E hE j).2

/-- **Exterior `2 B / ‖D‖` bootstrap on `eGrid N × etaSeq N`**: one additional bootstrap step on top
of `strong_grid_bootstrap M`, providing the sharp exterior bound
`6 √B < ‖D‖ → ‖m_A - m_sc‖ ≤ 2 B / ‖D‖` with `B = sharpResidualBound N z (C_A N^(4δ)) Λ` where
`Λ = C_prev N^(4δ) / (N η)^(bootstrapExp M)`. -/
theorem strong_grid_bootstrap_exterior (μ : ℕ → ℝ) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_hi : δ ≤ 1 / 160)
    (M D K_min : ℕ) :
    ∃ (N₀ : ℕ) (C_A C_prev C_next C_prob : ℝ),
      1024 ≤ N₀ ∧ 0 < C_A ∧ 0 < C_prev ∧ 0 < C_next ∧ 0 ≤ C_prob ∧
      ∀ (N : ℕ), N₀ ≤ N →
        ∃ Ω : Set (UpperTri N → ℝ), MeasurableSet Ω ∧
          (∀ x ∈ Ω, IsGridLdiGood N x K_min ((N : ℝ) ^ δ) ∧
            ∀ E ∈ eGrid N, ∀ j : Fin (10 * N ^ 4 + 1),
              let z := (E : ℂ) + (etaSeq N j : ℂ) * I
              let mA := ((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace
              let Λ := C_prev * (N : ℝ) ^ (4 * δ) / ((N : ℝ) * etaSeq N j) ^ (bootstrapExp M)
              let B := sharpResidualBound N z (C_A * (N : ℝ) ^ (4 * δ)) Λ
              (6 * Real.sqrt B < ‖semicircleStabilityDenom 0 1 z‖ →
                ‖mA - resolventTransform (semicircleReal 0 1) z‖ ≤
                  2 * B / ‖semicircleStabilityDenom 0 1 z‖) ∧
              ‖mA - resolventTransform (semicircleReal 0 1) z‖ ≤
                C_next * (N : ℝ) ^ (4 * δ) / ((N : ℝ) * etaSeq N j) ^ (bootstrapExp (M + 1))) ∧
          (∀ (ν : UpperTri N → Measure ℝ) (c₂ : ℝ), IsStandardRealWignerFamily N ν c₂ μ →
            (Measure.pi ν).real Ωᶜ ≤ C_prob / (N : ℝ) ^ D) := by
  simpa only [bootstrapExp_succ] using
    strong_grid_bootstrap_step μ hδ_pos hδ_hi (bootstrapExp_bounds M).1 (bootstrapExp_bounds M).2
      D K_min (strong_grid_bootstrap μ hδ_pos hδ_hi M)

end StochasticGridBootstrap

end ProbabilityTheory

end


