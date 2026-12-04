/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BlockShiftBound

import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockRigidity
import PaperLib.Probability.RandomMatrixUniversality.WallRepulsion

/-!
# Total-Variation Block-Shift Equivalence for Conditional GOE Gibbs Measures

Proves `abs_integral_goeCondBlock_shift_sub_le` and Link 2 (`exists_N0_goeCondBlock_shiftTV_le`)
comparing `𝔼_{σ_{y₁}^{(a',K)}}[f]` and `𝔼_{σ_{y₀}^{(a,K)}}[f(· + Δ)]` for rigid
quantile anchors `y₀, y₁` shifted by `m = a' - a = O(N^{4τ})` with `Δ = m / (N ρ₀)`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 5. Total-variation comparison and `exists_N0_goeCondBlock_shiftTV_le` -/

private lemma measurableSet_blockChamber_tv {K : ℕ} {a b : ℝ} :
    MeasurableSet (blockChamber K a b) := by
  have heq : blockChamber K a b =
      (⋂ p : {ij : Fin K × Fin K // ij.1 < ij.2},
        {u : Fin K → ℝ | u p.1.1 < u p.1.2}) ∩
      (⋂ j : Fin K, {u : Fin K → ℝ | a < u j ∧ u j < b}) := by
    ext u
    simp only [blockChamber_def, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun p ↦ h1 p.2, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun _ _ h ↦ h1 ⟨(_, _), h⟩, h2⟩⟩
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun p ↦
      measurableSet_lt (measurable_pi_apply p.1.1) (measurable_pi_apply p.1.2)
  · refine MeasurableSet.iInter fun j ↦ MeasurableSet.inter
      (measurableSet_lt measurable_const (measurable_pi_apply j))
      (measurableSet_lt (measurable_pi_apply j) measurable_const)

private lemma measurable_condBlockWeight {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y : BlockExt N a K → ℝ) : Measurable (condBlockWeight ha hN y) := by
  have heq :
      condBlockWeight ha hN y = fun u ↦ ENNReal.ofReal (condBlockWeightReal ha hN y u) :=
    funext (condBlockWeight_eq_ofReal_condBlockWeightReal ha hN y)
  rw [heq]
  exact (continuous_condBlockWeightReal ha hN y).measurable.ennreal_ofReal

private lemma lintegral_goeCondBlock_one {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} {A : Set (Fin K → ℝ)} (hA : MeasurableSet A) :
    goeCondBlockMeasure ha hN y A =
      (condBlockZ ha hN y)⁻¹ *
        ∫⁻ u in A ∩ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
          condBlockWeight ha hN y u ∂volume := by
  let ch := blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  have hch : MeasurableSet ch := measurableSet_blockChamber_tv
  rw [goeCondBlockMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    withDensity_apply _ hA, Measure.restrict_restrict hA]

private lemma integral_goeCondBlock_indicator_weight_eq {N a K : ℕ} (ha : 1 ≤ a)
    (hN : a + K < N) {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {A : Set (Fin K → ℝ)} (hA : MeasurableSet A) (f : (Fin K → ℝ) → ℝ) :
    ∫ u in A, f u ∂(goeCondBlockMeasure ha hN y) =
      ∫ u in A ∩ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
        f u * ((condBlockWeight ha hN y u).toReal / (condBlockZ ha hN y).toReal) ∂volume := by
  let ch := blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  have hch : MeasurableSet ch := measurableSet_blockChamber_tv
  have hw_meas : Measurable (condBlockWeight ha hN y) := measurable_condBlockWeight ha hN y
  have hw_lt : ∀ᵐ u ∂(volume.restrict (A ∩ ch)), condBlockWeight ha hN y u < ⊤ :=
    ae_of_all _ fun u ↦ by
      by_cases hu : u ∈ ch
      · rw [condBlockWeight_eq_exp_neg_potential ha hN hy hu]; exact ENNReal.ofReal_lt_top
      · rw [condBlockWeight_of_not_mem ha hN hu]; exact ENNReal.zero_lt_top
  rw [goeCondBlockMeasure_def, Measure.restrict_smul, integral_smul_measure,
    restrict_withDensity hA, Measure.restrict_restrict hA,
    integral_withDensity_eq_integral_toReal_smul₀ hw_meas.aemeasurable hw_lt, ← integral_smul]
  refine setIntegral_congr_fun (hA.inter hch) fun u _ ↦ ?_
  rw [ENNReal.toReal_inv, smul_eq_mul, smul_eq_mul]
  ring

private lemma real_exp_two_mul_le_one_add_three_mul {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 20) :
    Real.exp (2 * η) ≤ 1 + 3 * η := by
  have h1 : 1 - 2 * η ≤ Real.exp (-2 * η) := by
    linarith [Real.add_one_le_exp (-2 * η)]
  have h2 : 0 < 1 - 2 * η := by linarith
  have hexp_pos : 0 < Real.exp (-2 * η) := Real.exp_pos _
  have hinv : Real.exp (2 * η) = (Real.exp (-2 * η))⁻¹ := by
    rw [show (-2 * η : ℝ) = -(2 * η) by ring, Real.exp_neg, inv_inv]
  rw [hinv]
  calc (Real.exp (-2 * η))⁻¹ ≤ (1 - 2 * η)⁻¹ := inv_anti₀ h2 h1
    _ ≤ 1 + 3 * η := by
      rw [inv_eq_one_div, div_le_iff₀ h2]
      nlinarith

theorem abs_integral_goeCondBlock_shift_sub_le
    {N a a' K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (ha' : 1 ≤ a') (hN' : a' + K < N)
    {y₀ : BlockExt N a K → ℝ} {y₁ : BlockExt N a' K → ℝ}
    (hy₀ : y₀ ∈ extWeylChamber N a K) (hy₁ : y₁ ∈ extWeylChamber N a' K)
    {Δ C_pot η δ M_bd : ℝ} (hη_nn : 0 ≤ η) (hη_le : η ≤ 1 / 20) (hδ_nn : 0 ≤ δ)
    (hM_nn : 0 ≤ M_bd)
    {A₀ : Set (Fin K → ℝ)} (hA₀_meas : MeasurableSet A₀)
    (hA₀_sub : A₀ ⊆ blockChamber K (y₀ (blockLeftIdx ha hN)) (y₀ (blockRightIdx hN)))
    (hsh_sub : (fun u : Fin K → ℝ ↦ fun j ↦ u j + Δ) '' A₀ ⊆
      blockChamber K (y₁ (blockLeftIdx ha' hN')) (y₁ (blockRightIdx hN')))
    (hpot : ∀ u ∈ A₀,
      |condBlockPotential (le_of_lt hN') y₁ (fun j ↦ u j + Δ) -
        condBlockPotential (le_of_lt hN) y₀ u - C_pot| ≤ η)
    (hbad0 : (goeCondBlockMeasure ha hN y₀).real A₀ᶜ ≤ δ)
    (hbad1 : (goeCondBlockMeasure ha' hN' y₁).real
      ((fun u : Fin K → ℝ ↦ fun j ↦ u j + Δ) '' A₀)ᶜ ≤ δ)
    {f : (Fin K → ℝ) → ℝ} (hf_meas : Measurable f) (hf_bd : ∀ u, |f u| ≤ M_bd) :
    |(∫ u, f u ∂(goeCondBlockMeasure ha' hN' y₁)) -
      (∫ u, f (fun j ↦ u j + Δ) ∂(goeCondBlockMeasure ha hN y₀))| ≤
      M_bd * (14 * η + 8 * δ) := by
  let σ₀ := goeCondBlockMeasure ha hN y₀
  let σ₁ := goeCondBlockMeasure ha' hN' y₁
  have _ : IsProbabilityMeasure σ₀ := isProbabilityMeasure_goeCondBlockMeasure ha hN hy₀
  have _ : IsProbabilityMeasure σ₁ := isProbabilityMeasure_goeCondBlockMeasure ha' hN' hy₁
  let T : (Fin K → ℝ) → (Fin K → ℝ) := fun u ↦ u + fun _ ↦ Δ
  have hT_eq : ∀ u : Fin K → ℝ, T u = fun j ↦ u j + Δ := fun _ ↦ rfl
  let f₀ : (Fin K → ℝ) → ℝ := fun u ↦ f (T u)
  have hf₀_meas : Measurable f₀ :=
    hf_meas.comp (measurable_id.add measurable_const)
  have hf_int₁ : Integrable f σ₁ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable M_bd
      (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hf_bd u)
  have hf₀_int₀ : Integrable f₀ σ₀ :=
    Integrable.of_bound hf₀_meas.aestronglyMeasurable M_bd
      (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hf_bd (T u))
  by_cases hδ_big : 1 / 4 ≤ δ
  · have h1 : |∫ u, f u ∂σ₁| ≤ M_bd := by
      calc |∫ u, f u ∂σ₁| = ‖∫ u, f u ∂σ₁‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ u, ‖f u‖ ∂σ₁ := norm_integral_le_integral_norm _
        _ ≤ ∫ _u, M_bd ∂σ₁ := integral_mono hf_int₁.norm (integrable_const M_bd)
            (fun u ↦ by simpa [Real.norm_eq_abs] using hf_bd u)
        _ = M_bd := by simp
    have h0 : |∫ u, f₀ u ∂σ₀| ≤ M_bd := by
      calc |∫ u, f₀ u ∂σ₀| = ‖∫ u, f₀ u ∂σ₀‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ u, ‖f₀ u‖ ∂σ₀ := norm_integral_le_integral_norm _
        _ ≤ ∫ _u, M_bd ∂σ₀ := integral_mono hf₀_int₀.norm (integrable_const M_bd)
            (fun u ↦ by simpa [Real.norm_eq_abs] using hf_bd (T u))
        _ = M_bd := by simp
    calc |(∫ u, f u ∂σ₁) - (∫ u, f₀ u ∂σ₀)|
        ≤ |∫ u, f u ∂σ₁| + |∫ u, f₀ u ∂σ₀| := abs_sub _ _
      _ ≤ M_bd + M_bd := add_le_add h1 h0
      _ ≤ M_bd * (14 * η + 8 * δ) := by nlinarith
  have hδ_lt : δ < 1 / 4 := lt_of_not_ge hδ_big
  let A₁ : Set (Fin K → ℝ) := T '' A₀
  have hA₁_pre : A₁ = (fun v : Fin K → ℝ ↦ fun j ↦ v j - Δ) ⁻¹' A₀ := by
    ext v
    simp only [A₁, mem_image, mem_preimage, hT_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      convert hu using 1; ext j; ring
    · intro hv
      refine ⟨fun j ↦ v j - Δ, hv, ?_⟩
      ext j; ring
  have hA₁_meas : MeasurableSet A₁ := by
    rw [hA₁_pre]
    exact hA₀_meas.preimage (continuous_id.sub continuous_const).measurable
  let ch₀ := blockChamber K (y₀ (blockLeftIdx ha hN)) (y₀ (blockRightIdx hN))
  let ch₁ := blockChamber K (y₁ (blockLeftIdx ha' hN')) (y₁ (blockRightIdx hN'))
  have hA₀_inter : A₀ ∩ ch₀ = A₀ := inter_eq_left.mpr hA₀_sub
  have hA₁_inter : A₁ ∩ ch₁ = A₁ := inter_eq_left.mpr hsh_sub
  obtain ⟨hZ₀_pos, hZ₀_ne⟩ := condBlockZ_pos_and_ne_top ha hN hy₀
  obtain ⟨hZ₁_pos, hZ₁_ne⟩ := condBlockZ_pos_and_ne_top ha' hN' hy₁
  let Z₀ := (condBlockZ ha hN y₀).toReal
  let Z₁ := (condBlockZ ha' hN' y₁).toReal
  have hZ₀_real : 0 < Z₀ := ENNReal.toReal_pos hZ₀_pos.ne' hZ₀_ne
  have hZ₁_real : 0 < Z₁ := ENNReal.toReal_pos hZ₁_pos.ne' hZ₁_ne
  let I₀ : ℝ≥0∞ := ∫⁻ u in A₀, condBlockWeight ha hN y₀ u ∂volume
  let I₁ : ℝ≥0∞ := ∫⁻ v in A₁, condBlockWeight ha' hN' y₁ v ∂volume
  have hσ₀_A₀ : σ₀ A₀ = (condBlockZ ha hN y₀)⁻¹ * I₀ := by
    rw [lintegral_goeCondBlock_one ha hN hA₀_meas, hA₀_inter]
  have hσ₁_A₁ : σ₁ A₁ = (condBlockZ ha' hN' y₁)⁻¹ * I₁ := by
    rw [lintegral_goeCondBlock_one ha' hN' hA₁_meas, hA₁_inter]
  have hI₀_le : I₀ ≤ condBlockZ ha hN y₀ := by
    dsimp only [I₀]; rw [condBlockZ_def]
    exact lintegral_mono_set hA₀_sub
  have hI₁_le : I₁ ≤ condBlockZ ha' hN' y₁ := by
    dsimp only [I₁]; rw [condBlockZ_def]
    exact lintegral_mono_set hsh_sub
  have hI₀_ne : I₀ ≠ ⊤ := ne_top_of_le_ne_top hZ₀_ne hI₀_le
  have hI₁_ne : I₁ ≠ ⊤ := ne_top_of_le_ne_top hZ₁_ne hI₁_le
  have hσ₀_compl : σ₀.real A₀ + σ₀.real A₀ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hA₀_meas.compl, union_compl_self,
      Measure.real_def, measure_univ, ENNReal.toReal_one]
  have hσ₁_compl : σ₁.real A₁ + σ₁.real A₁ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hA₁_meas.compl, union_compl_self,
      Measure.real_def, measure_univ, ENNReal.toReal_one]
  have hσ₀_lb : 1 - δ ≤ I₀.toReal / Z₀ := by
    have h1 : σ₀.real A₀ = I₀.toReal / Z₀ := by
      rw [Measure.real_def, hσ₀_A₀, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
    linarith [h1, hσ₀_compl, hbad0]
  have hσ₀_ub : I₀.toReal / Z₀ ≤ 1 := by
    have h1 : σ₀.real A₀ = I₀.toReal / Z₀ := by
      rw [Measure.real_def, hσ₀_A₀, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
    have h2 : σ₀.real A₀ ≤ 1 :=
      (measureReal_mono (subset_univ A₀) (μ := σ₀)).trans_eq
        (by rw [Measure.real_def, measure_univ, ENNReal.toReal_one])
    linarith
  have hσ₁_lb : 1 - δ ≤ I₁.toReal / Z₁ := by
    have h1 : σ₁.real A₁ = I₁.toReal / Z₁ := by
      rw [Measure.real_def, hσ₁_A₁, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
    have hbad1' : σ₁.real A₁ᶜ ≤ δ := hbad1
    linarith [h1, hσ₁_compl, hbad1']
  have hσ₁_ub : I₁.toReal / Z₁ ≤ 1 := by
    have h1 : σ₁.real A₁ = I₁.toReal / Z₁ := by
      rw [Measure.real_def, hσ₁_A₁, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
    have h2 : σ₁.real A₁ ≤ 1 :=
      (measureReal_mono (subset_univ A₁) (μ := σ₁)).trans_eq
        (by rw [Measure.real_def, measure_univ, ENNReal.toReal_one])
    linarith
  have hmp : MeasurePreserving T volume volume :=
    measurePreserving_add_right volume (fun _ ↦ Δ)
  have hT_ind : ∀ u : Fin K → ℝ,
      A₁.indicator (condBlockWeight ha' hN' y₁) (T u) =
        A₀.indicator (fun x ↦ condBlockWeight ha' hN' y₁ (T x)) u := fun u ↦ by
    by_cases hu : u ∈ A₀
    · have hTu : T u ∈ A₁ := ⟨u, hu, rfl⟩
      rw [indicator_of_mem hTu, indicator_of_mem hu]
    · have hTu : T u ∉ A₁ := by
        rintro ⟨v, hv, hveq⟩
        have : u = v := by
          ext j
          have := congrFun hveq j
          dsimp only [T] at this
          simp only [Pi.add_apply] at this
          linarith
        exact hu (this ▸ hv)
      rw [indicator_of_notMem hTu, indicator_of_notMem hu]
  have hI₁_shift : I₁ = ∫⁻ u in A₀, condBlockWeight ha' hN' y₁ (T u) ∂volume := by
    dsimp only [I₁]
    rw [← lintegral_indicator hA₁_meas, ← lintegral_indicator hA₀_meas]
    have hmeas : Measurable (A₁.indicator (condBlockWeight ha' hN' y₁)) :=
      (measurable_condBlockWeight ha' hN' y₁).indicator hA₁_meas
    rw [← hmp.lintegral_comp hmeas]
    congr 1; funext u; exact hT_ind u
  have hI_cmp_lo : ENNReal.ofReal (Real.exp (-C_pot - η)) * I₀ ≤ I₁ := by
    rw [hI₁_shift, ← lintegral_const_mul _ (measurable_condBlockWeight ha hN y₀)]
    refine setLIntegral_mono' hA₀_meas fun u hu ↦ ?_
    have hu0 : u ∈ ch₀ := hA₀_sub hu
    have hu1 : T u ∈ ch₁ := hsh_sub ⟨u, hu, rfl⟩
    rw [condBlockWeight_eq_exp_neg_potential ha hN hy₀ hu0,
      condBlockWeight_eq_exp_neg_potential ha' hN' hy₁ hu1,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hpot' : |condBlockPotential (le_of_lt hN') y₁ (T u) -
        condBlockPotential (le_of_lt hN) y₀ u - C_pot| ≤ η := hpot u hu
    have := (abs_le.mp hpot').2
    linarith
  have hI_cmp_hi : I₁ ≤ ENNReal.ofReal (Real.exp (-C_pot + η)) * I₀ := by
    rw [hI₁_shift, ← lintegral_const_mul _ (measurable_condBlockWeight ha hN y₀)]
    refine setLIntegral_mono' hA₀_meas fun u hu ↦ ?_
    have hu0 : u ∈ ch₀ := hA₀_sub hu
    have hu1 : T u ∈ ch₁ := hsh_sub ⟨u, hu, rfl⟩
    rw [condBlockWeight_eq_exp_neg_potential ha hN hy₀ hu0,
      condBlockWeight_eq_exp_neg_potential ha' hN' hy₁ hu1,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hpot' : |condBlockPotential (le_of_lt hN') y₁ (T u) -
        condBlockPotential (le_of_lt hN) y₀ u - C_pot| ≤ η := hpot u hu
    have := (abs_le.mp hpot').1
    linarith
  have hI_real_lo : Real.exp (-C_pot - η) * I₀.toReal ≤ I₁.toReal := by
    have h1 := ENNReal.toReal_mono hI₁_ne hI_cmp_lo
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
    exact h1
  have hI_real_ub : I₁.toReal ≤ Real.exp (-C_pot + η) * I₀.toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI₀_ne) hI_cmp_hi
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
    exact h1
  let R : ℝ := Real.exp (-C_pot) * Z₀ / Z₁
  have hR_pos : 0 < R := by positivity
  have hR_lo : (1 - δ) * Real.exp (-η) ≤ R := by
    have h1 : (1 - δ) * Z₁ ≤ I₁.toReal := by
      have := (le_div_iff₀ hZ₁_real).mp hσ₁_lb; exact this
    have h2 : I₀.toReal ≤ Z₀ := by
      have := (div_le_iff₀ hZ₀_real).mp hσ₀_ub; linarith
    have h3 : (1 - δ) * Z₁ ≤ Real.exp (-C_pot + η) * Z₀ := by
      calc (1 - δ) * Z₁ ≤ I₁.toReal := h1
        _ ≤ Real.exp (-C_pot + η) * I₀.toReal := hI_real_ub
        _ ≤ Real.exp (-C_pot + η) * Z₀ := by gcongr
    have h4 : Real.exp (-C_pot + η) = Real.exp (-C_pot) * Real.exp η := Real.exp_add _ _
    rw [h4] at h3
    calc (1 - δ) * Real.exp (-η)
        = ((1 - δ) * Z₁) * (Real.exp η)⁻¹ / Z₁ := by
          rw [Real.exp_neg]; field_simp [hZ₁_real.ne']
      _ ≤ (Real.exp (-C_pot) * Real.exp η * Z₀) * (Real.exp η)⁻¹ / Z₁ := by
          gcongr
      _ = R := by
          dsimp only [R]; field_simp [(Real.exp_pos η).ne']
  have hR_ub : R ≤ Real.exp η / (1 - δ) := by
    have h1 : (1 - δ) * Z₀ ≤ I₀.toReal := (le_div_iff₀ hZ₀_real).mp hσ₀_lb
    have h2 : I₁.toReal ≤ Z₁ := by
      have := (div_le_iff₀ hZ₁_real).mp hσ₁_ub; linarith
    have h3 : Real.exp (-C_pot - η) * ((1 - δ) * Z₀) ≤ Z₁ := by
      calc Real.exp (-C_pot - η) * ((1 - δ) * Z₀)
          ≤ Real.exp (-C_pot - η) * I₀.toReal := by gcongr
        _ ≤ I₁.toReal := hI_real_lo
        _ ≤ Z₁ := h2
    have h4 : Real.exp (-C_pot - η) = Real.exp (-C_pot) * Real.exp (-η) := by
      rw [sub_eq_add_neg, Real.exp_add]
    rw [h4] at h3
    have h1δ_pos : 0 < 1 - δ := by linarith
    calc R = Real.exp (-C_pot) * Z₀ / Z₁ := rfl
      _ = (Real.exp (-C_pot) * Real.exp (-η) * ((1 - δ) * Z₀)) /
          (Z₁ * (1 - δ) * Real.exp (-η)) := by
          field_simp [hZ₁_real.ne', h1δ_pos.ne', (Real.exp_pos (-η)).ne']
      _ ≤ Z₁ / (Z₁ * (1 - δ) * Real.exp (-η)) := by gcongr
      _ = Real.exp η / (1 - δ) := by
          rw [Real.exp_neg]; field_simp [hZ₁_real.ne', h1δ_pos.ne']
  let α : ℝ := 4 * η + 2 * δ
  have hα_nn : 0 ≤ α := by dsimp only [α]; linarith
  have hexp_2η : Real.exp (2 * η) ≤ 1 + 3 * η :=
    real_exp_two_mul_le_one_add_three_mul hη_nn hη_le
  have hexp_neg2η : 1 - 2 * η ≤ Real.exp (-2 * η) := by
    linarith [Real.add_one_le_exp (-2 * η)]
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hα_hi : Real.exp (2 * η) / (1 - δ) ≤ 1 + α := by
    rw [div_le_iff₀ h1δ_pos]
    calc Real.exp (2 * η) ≤ 1 + 3 * η := hexp_2η
      _ ≤ (1 + α) * (1 - δ) := by dsimp only [α]; nlinarith
  have hα_lo : 1 - α ≤ (1 - δ) * Real.exp (-2 * η) := by
    calc 1 - α = 1 - (4 * η + 2 * δ) := rfl
      _ ≤ (1 - δ) * (1 - 2 * η) := by nlinarith
      _ ≤ (1 - δ) * Real.exp (-2 * η) := by gcongr
  have hint_split₁ :
      ∫ u, f u ∂σ₁ = (∫ u in A₁, f u ∂σ₁) + (∫ u in A₁ᶜ, f u ∂σ₁) :=
    (integral_add_compl hA₁_meas hf_int₁).symm
  have hint_split₀ :
      ∫ u, f₀ u ∂σ₀ =
        (∫ u in A₀, f₀ u ∂σ₀) + (∫ u in A₀ᶜ, f₀ u ∂σ₀) :=
    (integral_add_compl hA₀_meas hf₀_int₀).symm
  have htail₁ : |∫ u in A₁ᶜ, f u ∂σ₁| ≤ M_bd * δ := by
    have hbad1' : σ₁.real A₁ᶜ ≤ δ := hbad1
    calc |∫ u in A₁ᶜ, f u ∂σ₁|
        = ‖∫ u in A₁ᶜ, f u ∂σ₁‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in A₁ᶜ, ‖f u‖ ∂σ₁ := norm_integral_le_integral_norm _
      _ ≤ ∫ _u in A₁ᶜ, M_bd ∂σ₁ := setIntegral_mono_on hf_int₁.norm.integrableOn
          (integrable_const M_bd).integrableOn hA₁_meas.compl
          (fun u _ ↦ by simpa [Real.norm_eq_abs] using hf_bd u)
      _ = M_bd * σ₁.real A₁ᶜ := by simp [Measure.real_def, mul_comm]
      _ ≤ M_bd * δ := mul_le_mul_of_nonneg_left hbad1' hM_nn
  have htail₀ : |∫ u in A₀ᶜ, f₀ u ∂σ₀| ≤ M_bd * δ := by
    calc |∫ u in A₀ᶜ, f₀ u ∂σ₀|
        = ‖∫ u in A₀ᶜ, f₀ u ∂σ₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in A₀ᶜ, ‖f₀ u‖ ∂σ₀ := norm_integral_le_integral_norm _
      _ ≤ ∫ _u in A₀ᶜ, M_bd ∂σ₀ := setIntegral_mono_on hf₀_int₀.norm.integrableOn
          (integrable_const M_bd).integrableOn hA₀_meas.compl
          (fun u _ ↦ by simpa [Real.norm_eq_abs] using hf_bd (T u))
      _ = M_bd * σ₀.real A₀ᶜ := by simp [Measure.real_def, mul_comm]
      _ ≤ M_bd * δ := by gcongr
  let w₀ : (Fin K → ℝ) → ℝ := fun u ↦ (condBlockWeight ha hN y₀ u).toReal / Z₀
  let w₁ : (Fin K → ℝ) → ℝ := fun v ↦ (condBlockWeight ha' hN' y₁ v).toReal / Z₁
  have hw₀_nn : ∀ u, 0 ≤ w₀ u := fun u ↦ div_nonneg ENNReal.toReal_nonneg hZ₀_real.le
  have hw₀_int : IntegrableOn w₀ A₀ volume := by
    have hm : Measurable w₀ :=
      ((measurable_condBlockWeight ha hN y₀).ennreal_toReal).div_const _
    have hlint : ∫⁻ u in A₀, ‖w₀ u‖ₑ ∂volume < ⊤ := by
      have hcongr :
          ∫⁻ u in A₀, ‖w₀ u‖ₑ ∂volume = (condBlockZ ha hN y₀)⁻¹ * I₀ := by
        rw [← lintegral_const_mul _ (measurable_condBlockWeight ha hN y₀)]
        refine setLIntegral_congr_fun hA₀_meas fun u hu ↦ ?_
        have hu0 : u ∈ ch₀ := hA₀_sub hu
        have hcw_ne : condBlockWeight ha hN y₀ u ≠ ⊤ := by
          rw [condBlockWeight_eq_exp_neg_potential ha hN hy₀ hu0]
          exact ENNReal.ofReal_ne_top
        simp only [w₀, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hZ₀_real.le)]
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hZ₀_real.le),
          ENNReal.ofReal_inv_of_pos hZ₀_real, ENNReal.ofReal_toReal hZ₀_ne,
          ENNReal.ofReal_toReal hcw_ne]
      rw [hcongr]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hZ₀_pos) hI₀_ne.lt_top
    exact ⟨hm.aestronglyMeasurable.restrict, hlint⟩
  have hmain₁ : ∫ v in A₁, f v ∂σ₁ = ∫ u in A₀, f₀ u * w₁ (T u) ∂volume := by
    rw [integral_goeCondBlock_indicator_weight_eq ha' hN' hy₁ hA₁_meas f, hA₁_inter,
      ← integral_indicator hA₁_meas,
      ← hmp.integral_comp (MeasurableEquiv.addRight (fun _ : Fin K ↦ Δ)).measurableEmbedding
        (A₁.indicator fun v ↦ f v * w₁ v),
      ← integral_indicator hA₀_meas]
    congr 1; funext u
    by_cases hu : u ∈ A₀
    · have hTu : T u ∈ A₁ := ⟨u, hu, rfl⟩
      rw [indicator_of_mem hTu, indicator_of_mem hu]
    · have hTu : T u ∉ A₁ := by
        rintro ⟨v, hv, hveq⟩
        have : u = v := by
          ext j; have := congrFun hveq j
          dsimp only [T] at this; simp only [Pi.add_apply] at this; linarith
        exact hu (this ▸ hv)
      rw [indicator_of_notMem hTu, indicator_of_notMem hu]
  have hmain₀ : ∫ u in A₀, f₀ u ∂σ₀ = ∫ u in A₀, f₀ u * w₀ u ∂volume := by
    rw [integral_goeCondBlock_indicator_weight_eq ha hN hy₀ hA₀_meas f₀, hA₀_inter]
  have hf₀w₀_int : IntegrableOn (fun u ↦ f₀ u * w₀ u) A₀ volume :=
    hw₀_int.bdd_mul (c := M_bd) hf₀_meas.aestronglyMeasurable.restrict
      (ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hf_bd (T u))
  have hf₀w₁_int : IntegrableOn (fun u ↦ f₀ u * w₁ (T u)) A₀ volume := by
    have h1 : IntegrableOn (fun v ↦ f v * w₁ v) A₁ volume := by
      have hm : Measurable w₁ :=
        ((measurable_condBlockWeight ha' hN' y₁).ennreal_toReal).div_const _
      have hw₁_int : IntegrableOn w₁ A₁ volume := by
        have hlint : ∫⁻ v in A₁, ‖w₁ v‖ₑ ∂volume < ⊤ := by
          have hcongr : ∫⁻ v in A₁, ‖w₁ v‖ₑ ∂volume =
              (condBlockZ ha' hN' y₁)⁻¹ * I₁ := by
            rw [← lintegral_const_mul _ (measurable_condBlockWeight ha' hN' y₁)]
            refine setLIntegral_congr_fun hA₁_meas fun v hv ↦ ?_
            have hv1 : v ∈ ch₁ := hsh_sub hv
            have hcw_ne : condBlockWeight ha' hN' y₁ v ≠ ⊤ := by
              rw [condBlockWeight_eq_exp_neg_potential ha' hN' hy₁ hv1]
              exact ENNReal.ofReal_ne_top
            simp only [w₁, Real.eNorm_eq_ofReal_abs,
              abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hZ₁_real.le)]
            rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hZ₁_real.le),
              ENNReal.ofReal_inv_of_pos hZ₁_real, ENNReal.ofReal_toReal hZ₁_ne,
              ENNReal.ofReal_toReal hcw_ne]
          rw [hcongr]
          exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hZ₁_pos) hI₁_ne.lt_top
        exact ⟨hm.aestronglyMeasurable.restrict, hlint⟩
      exact hw₁_int.bdd_mul hf_meas.aestronglyMeasurable.restrict
        (ae_of_all _ fun v ↦ by simpa [Real.norm_eq_abs] using hf_bd v)
    rw [← integrable_indicator_iff hA₀_meas]
    have hcomp :=
      (hmp.integrable_comp_emb
        (MeasurableEquiv.addRight (fun _ : Fin K ↦ Δ)).measurableEmbedding
        (g := A₁.indicator fun v ↦ f v * w₁ v)).mpr
        ((integrable_indicator_iff hA₁_meas).mpr h1)
    refine hcomp.congr (ae_of_all _ fun u ↦ ?_)
    change A₁.indicator (fun v ↦ f v * w₁ v) (T u) =
      A₀.indicator (fun x ↦ f₀ x * w₁ (T x)) u
    by_cases hu : u ∈ A₀
    · have hTu : T u ∈ A₁ := ⟨u, hu, rfl⟩
      rw [indicator_of_mem hTu, indicator_of_mem hu]
    · have hTu : T u ∉ A₁ := by
        rintro ⟨v, hv, hveq⟩
        have : u = v := by
          ext j; have := congrFun hveq j
          dsimp only [T] at this; simp only [Pi.add_apply] at this; linarith
        exact hu (this ▸ hv)
      rw [indicator_of_notMem hTu, indicator_of_notMem hu]
  have hpt_diff : ∀ u ∈ A₀,
      |f₀ u * w₁ (T u) - f₀ u * w₀ u| ≤ M_bd * α * w₀ u := fun u hu ↦ by
    have hu0 : u ∈ ch₀ := hA₀_sub hu
    have hu1 : T u ∈ ch₁ := hsh_sub ⟨u, hu, rfl⟩
    have hw₀_u : w₀ u = Real.exp (-condBlockPotential (le_of_lt hN) y₀ u) / Z₀ := by
      dsimp only [w₀]
      rw [condBlockWeight_eq_exp_neg_potential ha hN hy₀ hu0,
        ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have hw₁_u : w₁ (T u) =
        Real.exp (-condBlockPotential (le_of_lt hN') y₁ (T u)) / Z₁ := by
      dsimp only [w₁]
      rw [condBlockWeight_eq_exp_neg_potential ha' hN' hy₁ hu1,
        ENNReal.toReal_ofReal (Real.exp_pos _).le]
    let r : ℝ := Real.exp (-(condBlockPotential (le_of_lt hN') y₁ (T u) -
        condBlockPotential (le_of_lt hN) y₀ u - C_pot)) * R
    have hw₁_eq : w₁ (T u) = r * w₀ u := by
      rw [hw₁_u, hw₀_u]
      dsimp only [r, R]
      have hexp : Real.exp (-(condBlockPotential (le_of_lt hN') y₁ (T u) -
          condBlockPotential (le_of_lt hN) y₀ u - C_pot)) * Real.exp (-C_pot) *
          Real.exp (-condBlockPotential (le_of_lt hN) y₀ u) =
          Real.exp (-condBlockPotential (le_of_lt hN') y₁ (T u)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-condBlockPotential (le_of_lt hN') y₁ (T u)) / Z₁
          = (Real.exp (-(condBlockPotential (le_of_lt hN') y₁ (T u) -
              condBlockPotential (le_of_lt hN) y₀ u - C_pot)) * Real.exp (-C_pot) *
              Real.exp (-condBlockPotential (le_of_lt hN) y₀ u)) / Z₁ := by rw [hexp]
        _ = r * (Real.exp (-condBlockPotential (le_of_lt hN) y₀ u) / Z₀) := by
            dsimp only [r, R]; field_simp [hZ₀_real.ne', hZ₁_real.ne']
    have hpot_u : |condBlockPotential (le_of_lt hN') y₁ (T u) -
        condBlockPotential (le_of_lt hN) y₀ u - C_pot| ≤ η := hpot u hu
    have hr_lo : 1 - α ≤ r := by
      have h1 : -η ≤ -(condBlockPotential (le_of_lt hN') y₁ (T u) -
          condBlockPotential (le_of_lt hN) y₀ u - C_pot) := by
        linarith [(abs_le.mp hpot_u).2]
      calc 1 - α ≤ (1 - δ) * Real.exp (-2 * η) := hα_lo
        _ = (1 - δ) * Real.exp (-η) * Real.exp (-η) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-η) * R := by
          rw [mul_comm (Real.exp (-η)) R]; gcongr
        _ ≤ r := by
          dsimp only [r]; gcongr
    have hr_ub : r ≤ 1 + α := by
      have h1 : -(condBlockPotential (le_of_lt hN') y₁ (T u) -
          condBlockPotential (le_of_lt hN) y₀ u - C_pot) ≤ η := by
        linarith [(abs_le.mp hpot_u).1]
      calc r ≤ Real.exp η * R := by dsimp only [r]; gcongr
        _ ≤ Real.exp η * (Real.exp η / (1 - δ)) := by gcongr
        _ = Real.exp (2 * η) / (1 - δ) := by
          rw [mul_div_assoc', ← Real.exp_add]; ring_nf
        _ ≤ 1 + α := hα_hi
    have hr_abs : |r - 1| ≤ α := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |f₀ u * w₁ (T u) - f₀ u * w₀ u|
        = |f₀ u * (r - 1) * w₀ u| := by rw [hw₁_eq]; ring_nf
      _ = |f₀ u| * |r - 1| * |w₀ u| := by rw [abs_mul, abs_mul]
      _ = |f₀ u| * |r - 1| * w₀ u := by rw [abs_of_nonneg (hw₀_nn u)]
      _ ≤ M_bd * α * w₀ u := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul (hf_bd (T u)) hr_abs (abs_nonneg _) hM_nn) (hw₀_nn u)
  have hint_w₀ : ∫ u in A₀, w₀ u ∂volume ≤ 1 := by
    have h1 := integral_goeCondBlock_indicator_weight_eq ha hN hy₀ hA₀_meas (fun _ ↦ 1)
    rw [hA₀_inter] at h1
    have h2 : ∫ u in A₀, (1 : ℝ) * w₀ u ∂volume = ∫ u in A₀, w₀ u ∂volume := by
      simp
    rw [← h2, ← h1]
    simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    have := measureReal_mono (subset_univ A₀) (μ := σ₀)
    simpa [Measure.real_def] using this
  have hmain_diff :
      |(∫ v in A₁, f v ∂σ₁) - (∫ u in A₀, f₀ u ∂σ₀)| ≤ M_bd * α := by
    rw [hmain₁, hmain₀, ← integral_sub hf₀w₁_int hf₀w₀_int]
    calc |∫ u in A₀, (f₀ u * w₁ (T u) - f₀ u * w₀ u) ∂volume|
        = ‖∫ u in A₀, (f₀ u * w₁ (T u) - f₀ u * w₀ u) ∂volume‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in A₀, ‖f₀ u * w₁ (T u) - f₀ u * w₀ u‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in A₀, M_bd * α * w₀ u ∂volume := by
          refine setIntegral_mono_on (hf₀w₁_int.sub hf₀w₀_int).norm
            (hw₀_int.const_mul (M_bd * α)) hA₀_meas fun u hu ↦ ?_
          simpa [Real.norm_eq_abs] using hpt_diff u hu
      _ = M_bd * α * ∫ u in A₀, w₀ u ∂volume := integral_const_mul _ _
      _ ≤ M_bd * α * 1 := by gcongr
      _ = M_bd * α := mul_one _
  calc |(∫ u, f u ∂σ₁) - (∫ u, f₀ u ∂σ₀)|
      = |((∫ u in A₁, f u ∂σ₁) - (∫ u in A₀, f₀ u ∂σ₀)) +
          ((∫ u in A₁ᶜ, f u ∂σ₁) - (∫ u in A₀ᶜ, f₀ u ∂σ₀))| := by
          rw [hint_split₁, hint_split₀]; ring_nf
    _ ≤ |(∫ u in A₁, f u ∂σ₁) - (∫ u in A₀, f₀ u ∂σ₀)| +
        (|∫ u in A₁ᶜ, f u ∂σ₁| + |∫ u in A₀ᶜ, f₀ u ∂σ₀|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
    _ ≤ M_bd * α + (M_bd * δ + M_bd * δ) :=
        add_le_add hmain_diff (add_le_add htail₁ htail₀)
    _ = M_bd * (4 * η + 4 * δ) := by dsimp only [α]; ring
    _ ≤ M_bd * (14 * η + 8 * δ) := by gcongr <;> linarith

private lemma classicalIncLoc_mem_extRigidEvent {N a K : ℕ} (_hN1 : 1 ≤ N) (τ : ℝ) :
    (fun r : BlockExt N a K ↦ classicalIncLoc N r.1) ∈ extRigidEvent N a K τ := by
  rw [extRigidEvent_def, extWeylChamber_def]
  refine ⟨fun p q hpq ↦ strictMono_classicalIncLoc N hpq, fun r ↦ ?_⟩
  rw [sub_self, abs_zero]
  exact rigidityTol_nonneg N τ r.1

private lemma goeCondBlockMeasure_blockChamber_compl_eq_zero {N a K : ℕ} (ha : 1 ≤ a)
    (hN : a + K < N) {y : BlockExt N a K → ℝ} :
    (goeCondBlockMeasure ha hN y).real
      (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))ᶜ = 0 := by
  let ch := blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  have hch : MeasurableSet ch := measurableSet_blockChamber_tv
  rw [Measure.real_def, goeCondBlockMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    withDensity_apply _ hch.compl, Measure.restrict_restrict hch.compl, compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure, mul_zero, ENNReal.toReal_zero]

private lemma exists_shiftPotConst_symm_le {E κ' τ C_m C_E : ℝ}
    (hE : E ∈ Ioo (-2 : ℝ) 2) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000) (hCm : 0 ≤ C_m) (hCE : 0 ≤ C_E) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ (N a a' K : ℕ) (ha : 1 ≤ a) (hN : a + K < N)
      (ha' : 1 ≤ a') (hN' : a' + K < N), 1 ≤ K → N₀ ≤ N →
      κ' * (N : ℝ) ≤ (a : ℝ) + 1 → ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
      κ' * (N : ℝ) ≤ (a' : ℝ) + 1 → ((a' + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
      (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
      (|(((a' : ℤ) - (a : ℤ) : ℤ) : ℝ)|) ≤ C_m * (N : ℝ) ^ (4 * τ) →
      (∀ j : Fin K,
        |classicalIncLoc N (blockIdx (le_of_lt hN) j) - E| ≤
          C_E * (N : ℝ) ^ (-(3 / 4 : ℝ))) →
      |shiftPotConst ha hN ha' hN' E + shiftPotConst ha' hN' ha hN E| ≤
        (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
  let ρ₀ := stdSemicircleDensity E
  have hρ₀ : 0 < ρ₀ := stdSemicircleDensity_pos_iff.mpr hE
  let κ₀ : ℝ := min (κ' / 2) (min (2 + E) (2 - E))
  have hκ₀_pos : 0 < κ₀ := by
    have h1 : 0 < κ' / 2 := by linarith [hκ'.1]
    have h2 : 0 < 2 + E := by linarith [hE.1]
    have h3 : 0 < 2 - E := by linarith [hE.2]
    exact lt_min h1 (lt_min h2 h3)
  have hκ₀_le : κ₀ ≤ κ' / 2 := min_le_left _ _
  have hκ₀ : κ₀ ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨hκ₀_pos, hκ₀_le.trans_lt (by linarith [hκ'.2])⟩
  have hE_mem : E ∈ Icc (-2 + κ₀ / 2) (2 - κ₀ / 2) := by
    have h1 : κ₀ ≤ 2 + E := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : κ₀ ≤ 2 - E := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  let L_ρ : ℝ := 1 / (Real.pi * Real.sqrt ((κ₀ / 2) * (4 - κ₀ / 2)))
  let C_sp : ℝ := 2 * Real.pi / Real.sqrt κ₀
  let C_lin : ℝ := L_ρ * C_sp / ρ₀
  let C_cc : ℝ := (C_m / (2 * ρ₀)) * C_lin * C_m * (C_E + C_sp * C_m) + 1
  have hCcc_pos : 0 < C_cc := by
    have h1 : 0 < (κ₀ / 2) * (4 - κ₀ / 2) := by nlinarith [hκ₀.1, hκ₀.2]
    have hLρ : 0 < L_ρ := by dsimp only [L_ρ]; positivity
    have hCsp : 0 < C_sp := by dsimp only [C_sp]; positivity
    have hClin : 0 < C_lin := by dsimp only [C_lin]; positivity
    dsimp only [C_cc]; positivity
  obtain ⟨N₀₁, hN₀₁_4, hN₀₁⟩ := exists_nat_rpow_neg_le_tv
    (show (0 : ℝ) < 1 by norm_num) (α := (-1 : ℝ)) (by norm_num)
    (show (0 : ℝ) < κ₀ / 2 by positivity)
  obtain ⟨N₀₂, hN₀₂_4, hN₀₂⟩ := exists_nat_rpow_neg_le_tv
    (show (0 : ℝ) < 1 by norm_num) (α := -(1 / 2 : ℝ)) (by norm_num)
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N₀₃, hN₀₃_4, hN₀₃⟩ := exists_nat_rpow_neg_le_tv hCcc_pos
    (α := -(5 / 4 : ℝ) + 8 * τ) (by linarith) (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max N₀₁ (max N₀₂ N₀₃), le_trans hN₀₁_4 (le_max_left _ _),
    fun N a a' K ha hN ha' hN' hK1 hN_ge ha_lo haK_hi ha'_lo ha'K_hi hK_ub hm_bd hj_E ↦ ?_⟩
  have hN4 : 4 ≤ N := (le_trans hN₀₁_4 (le_max_left _ _)).trans hN_ge
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1_le_N : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNκ₀ : 2 ≤ κ₀ * (N : ℝ) := by
    have h := hN₀₁ N ((le_max_left _ _).trans hN_ge)
    rw [one_mul, Real.rpow_neg_one, inv_eq_one_div, div_le_iff₀ hN_pos] at h
    linarith
  let m : ℤ := (a' : ℤ) - (a : ℤ)
  let Δ : ℝ := (m : ℝ) / ((N : ℝ) * ρ₀)
  have hC_ext_cancel : shiftPotConst ha hN ha' hN' E + shiftPotConst ha' hN' ha hN E =
      (N : ℝ) / 4 * ∑ j : Fin K,
        (2 * Δ * (classicalIncLoc N (blockIdx (le_of_lt hN) j) -
          classicalIncLoc N (blockIdx (le_of_lt hN') j) + Δ)) := by
    simp only [shiftPotConst_def]
    have hm_neg : (a : ℤ) - (a' : ℤ) = -m := by omega
    have hΔ_neg :
        (((a : ℤ) - (a' : ℤ) : ℤ) : ℝ) / ((N : ℝ) * stdSemicircleDensity E) = -Δ := by
      rw [hm_neg, Int.cast_neg, neg_div]
    rw [hΔ_neg]
    have hsum_add :
        (∑ j : Fin K, (2 * Δ * classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ ^ 2)) +
        (∑ j : Fin K, (2 * (-Δ) * classicalIncLoc N (blockIdx (le_of_lt hN') j) + (-Δ) ^ 2)) =
        ∑ j : Fin K, (2 * Δ * (classicalIncLoc N (blockIdx (le_of_lt hN) j) -
          classicalIncLoc N (blockIdx (le_of_lt hN') j) + Δ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    calc _ = ((N : ℝ) / 4 *
              (∑ j : Fin K, (2 * Δ * classicalIncLoc N (blockIdx (le_of_lt hN) j) + Δ ^ 2)) +
            (N : ℝ) / 4 *
              (∑ j : Fin K, (2 * (-Δ) * classicalIncLoc N (blockIdx (le_of_lt hN') j) +
                (-Δ) ^ 2))) := by ring
      _ = (N : ℝ) / 4 * _ := by rw [← mul_add, hsum_add]
  rw [hC_ext_cancel]
  have hpt : ∀ j : Fin K,
      |classicalIncLoc N (blockIdx (le_of_lt hN) j) -
          classicalIncLoc N (blockIdx (le_of_lt hN') j) + Δ| ≤
        C_lin * (C_m * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) *
          ((C_E + C_sp * C_m) * (N : ℝ) ^ (-(3 / 4 : ℝ))) := fun j ↦ by
    have hj_L : κ₀ * (N : ℝ) ≤ ((blockIdx (le_of_lt hN) j).val + 1 : ℝ) := by
      rw [blockIdx_def]; dsimp
      have : κ₀ * (N : ℝ) ≤ κ' * (N : ℝ) := by
        gcongr; exact hκ₀_le.trans (by linarith [hκ'.1])
      have : (a : ℝ) + 1 ≤ (a + j.val : ℕ) + 1 := by push_cast; linarith
      linarith
    have hj_R : ((blockIdx (le_of_lt hN) j).val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
      rw [blockIdx_def]; dsimp
      have hj_lt : ((a + j.val : ℕ) : ℝ) + 1 ≤ ((a + K : ℕ) : ℝ) := by
        exact_mod_cast (by omega : a + j.val + 1 ≤ a + K)
      have hκ_le : (1 - κ') * (N : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
        gcongr; exact hκ₀_le.trans (by linarith [hκ'.1])
      linarith
    have hj'_L : κ₀ * (N : ℝ) ≤ ((blockIdx (le_of_lt hN') j).val + 1 : ℝ) := by
      rw [blockIdx_def]; dsimp
      have : κ₀ * (N : ℝ) ≤ κ' * (N : ℝ) := by
        gcongr; exact hκ₀_le.trans (by linarith [hκ'.1])
      have : (a' : ℝ) + 1 ≤ (a' + j.val : ℕ) + 1 := by push_cast; linarith
      linarith
    have hj'_R : ((blockIdx (le_of_lt hN') j).val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
      rw [blockIdx_def]; dsimp
      have hj_lt : ((a' + j.val : ℕ) : ℝ) + 1 ≤ ((a' + K : ℕ) : ℝ) := by
        exact_mod_cast (by omega : a' + j.val + 1 ≤ a' + K)
      have hκ_le : (1 - κ') * (N : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
        gcongr; exact hκ₀_le.trans (by linarith [hκ'.1])
      linarith
    have hm_eq : ((blockIdx (le_of_lt hN') j).val : ℤ) =
        ((blockIdx (le_of_lt hN) j).val : ℤ) + m := by
      rw [blockIdx_def, blockIdx_def]; dsimp; omega
    have hsh := abs_classicalIncLoc_shift_sub_le hN1 hκ₀ hNκ₀ hE_mem hm_eq
      hj_L hj_R hj'_L hj'_R
    have heq : classicalIncLoc N (blockIdx (le_of_lt hN) j) -
        classicalIncLoc N (blockIdx (le_of_lt hN') j) + Δ =
        -(classicalIncLoc N (blockIdx (le_of_lt hN') j) -
          classicalIncLoc N (blockIdx (le_of_lt hN) j) - Δ) := by ring
    rw [heq, abs_neg]
    have hm_div : |(m : ℝ)| / (N : ℝ) ≤ C_m * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
      calc |(m : ℝ)| / (N : ℝ) ≤ (C_m * (N : ℝ) ^ (4 * τ)) / (N : ℝ) := by gcongr
        _ = C_m * ((N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
        _ = C_m * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
    have hN_4τ : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤ (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h1_le_N (by linarith)
    have hC_nn : 0 ≤ C_lin * (C_m * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) := by
      have h1 : 0 < (κ₀ / 2) * (4 - κ₀ / 2) := by nlinarith [hκ₀.1, hκ₀.2]
      have hLρ : 0 < L_ρ := by dsimp only [L_ρ]; positivity
      have hCsp : 0 < C_sp := by dsimp only [C_sp]; positivity
      have hClin : 0 < C_lin := by dsimp only [C_lin]; positivity
      positivity
    have hCsp_nn : 0 ≤ C_sp := by dsimp only [C_sp]; positivity
    calc _ ≤ C_lin * (|(m : ℝ)| / (N : ℝ)) *
            (|classicalIncLoc N (blockIdx (le_of_lt hN) j) - E| +
              C_sp * (|(m : ℝ)| / (N : ℝ))) := hsh
      _ ≤ C_lin * (C_m * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) *
            (C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)) +
              C_sp * (C_m * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ))) := by
          gcongr; exact hj_E j
      _ ≤ C_lin * (C_m * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) *
            (C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)) +
              C_sp * (C_m * (N : ℝ) ^ (-(3 / 4 : ℝ)))) := by gcongr
      _ = _ := by ring
  have hΔ_bd : |Δ| ≤ (C_m / ρ₀) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
    calc |Δ| = |(m : ℝ)| / ((N : ℝ) * ρ₀) := by
          dsimp only [Δ]; rw [abs_div, abs_of_pos (mul_pos hN_pos hρ₀)]
      _ ≤ (C_m * (N : ℝ) ^ (4 * τ)) / ((N : ℝ) * ρ₀) := by gcongr
      _ = (C_m / ρ₀) * ((N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
      _ = (C_m / ρ₀) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
  have hpow : (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) *
      (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      (N : ℝ) ^ (-(5 / 4 : ℝ) + 8 * τ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
    calc (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) *
          (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) *
            (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
          rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((1 : ℝ) + 1 / 4 + (-(1 : ℝ) + 4 * τ) + (-(1 : ℝ) + 4 * τ) +
            -(3 / 4 : ℝ)) := by
          simp only [← Real.rpow_add hN_pos]
      _ ≤ (N : ℝ) ^ ((-(5 / 4 : ℝ) + 8 * τ) + -(1 / 5 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h1_le_N (by linarith)
      _ = (N : ℝ) ^ (-(5 / 4 : ℝ) + 8 * τ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) :=
          Real.rpow_add hN_pos _ _
  calc |(N : ℝ) / 4 * ∑ j : Fin K,
          (2 * Δ * (classicalIncLoc N (blockIdx (le_of_lt hN) j) -
            classicalIncLoc N (blockIdx (le_of_lt hN') j) + Δ))|
      = (N : ℝ) / 4 * |∑ j : Fin K,
          (2 * Δ * (classicalIncLoc N (blockIdx (le_of_lt hN) j) -
            classicalIncLoc N (blockIdx (le_of_lt hN') j) + Δ))| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (N : ℝ) / 4 * ∑ j : Fin K,
          |2 * Δ * (classicalIncLoc N (blockIdx (le_of_lt hN) j) -
            classicalIncLoc N (blockIdx (le_of_lt hN') j) + Δ)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (N : ℝ) / 4 * ∑ _j : Fin K,
          (2 * ((C_m / ρ₀) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) *
            (C_lin * (C_m * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) *
              ((C_E + C_sp * C_m) * (N : ℝ) ^ (-(3 / 4 : ℝ))))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hΔ_bd two_pos.le) (hpt j) (abs_nonneg _)
          (by positivity)
    _ ≤ (N : ℝ) / 4 * ((N : ℝ) ^ (1 / 4 : ℝ) *
          (2 * ((C_m / ρ₀) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) *
            (C_lin * (C_m * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) *
              ((C_E + C_sp * C_m) * (N : ℝ) ^ (-(3 / 4 : ℝ)))))) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        gcongr
    _ = ((C_m / (2 * ρ₀)) * C_lin * C_m * (C_E + C_sp * C_m)) *
          ((N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) *
            (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by ring
    _ ≤ ((C_m / (2 * ρ₀)) * C_lin * C_m * (C_E + C_sp * C_m)) *
          (N : ℝ) ^ (-(5 / 4 : ℝ) + 8 * τ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
        calc ((C_m / (2 * ρ₀)) * C_lin * C_m * (C_E + C_sp * C_m)) *
              ((N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) *
                (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) * (N : ℝ) ^ (-(3 / 4 : ℝ)))
            ≤ ((C_m / (2 * ρ₀)) * C_lin * C_m * (C_E + C_sp * C_m)) *
                ((N : ℝ) ^ (-(5 / 4 : ℝ) + 8 * τ) * (N : ℝ) ^ (-(1 / 5 : ℝ))) := by gcongr
          _ = ((C_m / (2 * ρ₀)) * C_lin * C_m * (C_E + C_sp * C_m)) *
                (N : ℝ) ^ (-(5 / 4 : ℝ) + 8 * τ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by ring
    _ ≤ C_cc * (N : ℝ) ^ (-(5 / 4 : ℝ) + 8 * τ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
        have hcc_le : (C_m / (2 * ρ₀)) * C_lin * C_m * (C_E + C_sp * C_m) ≤ C_cc := by
          dsimp only [C_cc]; linarith
        gcongr
    _ ≤ 1 * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
        exact hN₀₃ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN_ge))
    _ = (N : ℝ) ^ (-(1 / 5 : ℝ)) := one_mul _

private lemma goeCondBlockMeasure_goodSet_compl_le {N a K : ℕ}
    (ha : 1 ≤ a) (hK1 : 1 ≤ K) (hN : a + K < N) {κ' τ : ℝ}
    (y : BlockExt N a K → ℝ) (hy : y ∈ extWeylChamber N a K)
    (h_rig : (goeCondBlockMeasure ha hN y).real
      {u : Fin K → ℝ | ∃ j : Fin K,
        3 * bulkRigidityScale N κ' τ <
          |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} ≤
      (N : ℝ) ^ (-(95 : ℝ)))
    (h_wall : (goeCondBlockMeasure ha hN y).real
      {u : Fin K → ℝ |
        u ⟨0, hK1⟩ - y (blockLeftIdx ha hN) < (N : ℝ) ^ (-(3 / 2 : ℝ)) ∨
        y (blockRightIdx hN) - u ⟨K - 1, Nat.sub_lt hK1 zero_lt_one⟩ <
          (N : ℝ) ^ (-(3 / 2 : ℝ))} ≤
      9 * (N : ℝ) ^ (-(1 / 5 : ℝ))) :
    let ch := blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
    let rig : Set (Fin K → ℝ) := {u | ∀ j : Fin K,
      |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤ 3 * bulkRigidityScale N κ' τ}
    let wall : Set (Fin K → ℝ) := {u |
      (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ u ⟨0, hK1⟩ - y (blockLeftIdx ha hN) ∧
      (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        y (blockRightIdx hN) - u ⟨K - 1, Nat.sub_lt hK1 zero_lt_one⟩}
    (goeCondBlockMeasure ha hN y).real (ch ∩ (rig ∩ wall))ᶜ ≤
      (N : ℝ) ^ (-(95 : ℝ)) + 9 * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
  intro ch rig wall
  have h1 : (goeCondBlockMeasure ha hN y).real chᶜ = 0 :=
    goeCondBlockMeasure_blockChamber_compl_eq_zero ha hN
  have h2 : (goeCondBlockMeasure ha hN y).real rigᶜ ≤ (N : ℝ) ^ (-(95 : ℝ)) := by
    have hcompl : rigᶜ = {u : Fin K → ℝ | ∃ j : Fin K,
        3 * bulkRigidityScale N κ' τ <
          |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)|} := by
      ext u; simp [rig]
    rwa [hcompl]
  have h3 : (goeCondBlockMeasure ha hN y).real wallᶜ ≤ 9 * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
    have hcompl : wallᶜ = {u : Fin K → ℝ |
        u ⟨0, hK1⟩ - y (blockLeftIdx ha hN) < (N : ℝ) ^ (-(3 / 2 : ℝ)) ∨
        y (blockRightIdx hN) - u ⟨K - 1, Nat.sub_lt hK1 zero_lt_one⟩ <
          (N : ℝ) ^ (-(3 / 2 : ℝ))} := by
      ext u; simp only [wall, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le]
    rwa [hcompl]
  have hsub : (ch ∩ (rig ∩ wall))ᶜ ⊆ chᶜ ∪ (rigᶜ ∪ wallᶜ) := by
    intro u hu
    simp only [mem_compl_iff, mem_inter_iff, not_and] at hu
    simp only [mem_union, mem_compl_iff]
    tauto
  have _ := isProbabilityMeasure_goeCondBlockMeasure ha hN hy
  have hu1 : (goeCondBlockMeasure ha hN y).real (chᶜ ∪ (rigᶜ ∪ wallᶜ)) ≤
      (goeCondBlockMeasure ha hN y).real chᶜ +
        (goeCondBlockMeasure ha hN y).real (rigᶜ ∪ wallᶜ) :=
    measureReal_union_le chᶜ (rigᶜ ∪ wallᶜ)
  have hu2 : (goeCondBlockMeasure ha hN y).real (rigᶜ ∪ wallᶜ) ≤
      (goeCondBlockMeasure ha hN y).real rigᶜ +
        (goeCondBlockMeasure ha hN y).real wallᶜ :=
    measureReal_union_le rigᶜ wallᶜ
  have hm := measureReal_mono (μ := goeCondBlockMeasure ha hN y) hsub
  linarith [hm, hu1, hu2, h1, h2, h3]

private lemma goeCondBlockMeasure_shifted_goodSet_compl_le {N a a' K : ℕ}
    (ha : 1 ≤ a) (hN : a + K < N) (ha' : 1 ≤ a') (hN' : a' + K < N)
    (y₀ : BlockExt N a K → ℝ) (y₁ : BlockExt N a' K → ℝ)
    (hy₀ : y₀ ∈ extWeylChamber N a K) (hy₁ : y₁ ∈ extWeylChamber N a' K)
    {A₀ A₁_good : Set (Fin K → ℝ)}
    (hA₀_meas : MeasurableSet A₀) (hA₁g_meas : MeasurableSet A₁_good)
    (hA₀_sub : A₀ ⊆ blockChamber K (y₀ (blockLeftIdx ha hN)) (y₀ (blockRightIdx hN)))
    (hA₁g_sub : A₁_good ⊆
      blockChamber K (y₁ (blockLeftIdx ha' hN')) (y₁ (blockRightIdx hN')))
    {Δ C_pot C_pot' η δ₀ : ℝ}
    (hη_nn : 0 ≤ η) (hη_le : η ≤ 1 / 20)
    (hδ₀_nn : 0 ≤ δ₀) (hδ₀_le : δ₀ ≤ 1 / 2)
    (hbad_A₀ : (goeCondBlockMeasure ha hN y₀).real A₀ᶜ ≤ δ₀)
    (hbad_A₁g : (goeCondBlockMeasure ha' hN' y₁).real A₁_goodᶜ ≤ δ₀)
    (hfwd : ∀ u ∈ A₀, (fun j ↦ u j + Δ) ∈
        blockChamber K (y₁ (blockLeftIdx ha' hN')) (y₁ (blockRightIdx hN')) ∧
      |condBlockPotential (le_of_lt hN') y₁ (fun j ↦ u j + Δ) -
        condBlockPotential (le_of_lt hN) y₀ u - C_pot| ≤ η)
    (hbwd : ∀ w ∈ A₁_good, (fun j ↦ w j - Δ) ∈
        blockChamber K (y₀ (blockLeftIdx ha hN)) (y₀ (blockRightIdx hN)) ∧
      |condBlockPotential (le_of_lt hN) y₀ (fun j ↦ w j - Δ) -
        condBlockPotential (le_of_lt hN') y₁ w - C_pot'| ≤ η)
    (hC_symm : |C_pot + C_pot'| ≤ η) :
    let A₁ : Set (Fin K → ℝ) := (fun u : Fin K → ℝ ↦ fun j ↦ u j + Δ) '' A₀
    A₁ ⊆ blockChamber K (y₁ (blockLeftIdx ha' hN')) (y₁ (blockRightIdx hN')) ∧
    MeasurableSet A₁ ∧
    (goeCondBlockMeasure ha' hN' y₁).real A₁ᶜ ≤ 2 * δ₀ + 3 * η := by
  intro A₁
  have hA₁_sub : A₁ ⊆
      blockChamber K (y₁ (blockLeftIdx ha' hN')) (y₁ (blockRightIdx hN')) := by
    rintro _ ⟨u, hu, rfl⟩; exact (hfwd u hu).1
  have hA₁_pre : A₁ = (fun v : Fin K → ℝ ↦ fun j ↦ v j - Δ) ⁻¹' A₀ := by
    ext v; simp only [A₁, mem_image, mem_preimage]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rwa [show (fun j ↦ (u j + Δ) - Δ) = u by ext j; ring]
    · intro hv; refine ⟨fun j ↦ v j - Δ, hv, ?_⟩; ext j; ring
  have hA₁_meas : MeasurableSet A₁ := by
    rw [hA₁_pre]
    exact hA₀_meas.preimage (continuous_id.sub continuous_const).measurable
  refine ⟨hA₁_sub, hA₁_meas, ?_⟩
  let σ₀ := goeCondBlockMeasure ha hN y₀
  let σ₁ := goeCondBlockMeasure ha' hN' y₁
  have _ : IsProbabilityMeasure σ₀ := isProbabilityMeasure_goeCondBlockMeasure ha hN hy₀
  have _ : IsProbabilityMeasure σ₁ := isProbabilityMeasure_goeCondBlockMeasure ha' hN' hy₁
  obtain ⟨hZ₀_pos, hZ₀_ne⟩ := condBlockZ_pos_and_ne_top ha hN hy₀
  obtain ⟨hZ₁_pos, hZ₁_ne⟩ := condBlockZ_pos_and_ne_top ha' hN' hy₁
  let Z₀ := (condBlockZ ha hN y₀).toReal
  let Z₁ := (condBlockZ ha' hN' y₁).toReal
  have hZ₀_real : 0 < Z₀ := ENNReal.toReal_pos hZ₀_pos.ne' hZ₀_ne
  have hZ₁_real : 0 < Z₁ := ENNReal.toReal_pos hZ₁_pos.ne' hZ₁_ne
  let I₀ : ℝ≥0∞ := ∫⁻ u in A₀, condBlockWeight ha hN y₀ u ∂volume
  let I₁ : ℝ≥0∞ := ∫⁻ v in A₁, condBlockWeight ha' hN' y₁ v ∂volume
  let J₁ : ℝ≥0∞ := ∫⁻ w in A₁_good, condBlockWeight ha' hN' y₁ w ∂volume
  have hσ₀_A₀ : σ₀ A₀ = (condBlockZ ha hN y₀)⁻¹ * I₀ := by
    rw [lintegral_goeCondBlock_one ha hN hA₀_meas, inter_eq_left.mpr hA₀_sub]
  have hσ₁_A₁ : σ₁ A₁ = (condBlockZ ha' hN' y₁)⁻¹ * I₁ := by
    rw [lintegral_goeCondBlock_one ha' hN' hA₁_meas, inter_eq_left.mpr hA₁_sub]
  have hσ₁_A₁g : σ₁ A₁_good = (condBlockZ ha' hN' y₁)⁻¹ * J₁ := by
    rw [lintegral_goeCondBlock_one ha' hN' hA₁g_meas, inter_eq_left.mpr hA₁g_sub]
  have hI₀_ne : I₀ ≠ ⊤ := ne_top_of_le_ne_top hZ₀_ne (by
    dsimp only [I₀]; rw [condBlockZ_def]; exact lintegral_mono_set hA₀_sub)
  have hI₁_ne : I₁ ≠ ⊤ := ne_top_of_le_ne_top hZ₁_ne (by
    dsimp only [I₁]; rw [condBlockZ_def]; exact lintegral_mono_set hA₁_sub)
  have hJ₁_ne : J₁ ≠ ⊤ := ne_top_of_le_ne_top hZ₁_ne (by
    dsimp only [J₁]; rw [condBlockZ_def]; exact lintegral_mono_set hA₁g_sub)
  have hσ₀_compl : σ₀.real A₀ + σ₀.real A₀ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hA₀_meas.compl, union_compl_self,
      Measure.real_def, measure_univ, ENNReal.toReal_one]
  have hσ₁_compl : σ₁.real A₁ + σ₁.real A₁ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hA₁_meas.compl, union_compl_self,
      Measure.real_def, measure_univ, ENNReal.toReal_one]
  have hσ₁g_compl : σ₁.real A₁_good + σ₁.real A₁_goodᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hA₁g_meas.compl, union_compl_self,
      Measure.real_def, measure_univ, ENNReal.toReal_one]
  have hI₀_lb : (1 - δ₀) * Z₀ ≤ I₀.toReal := by
    have h1 : σ₀.real A₀ = I₀.toReal / Z₀ := by
      rw [Measure.real_def, hσ₀_A₀, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
    exact (le_div_iff₀ hZ₀_real).mp (by linarith [h1, hσ₀_compl, hbad_A₀])
  have hJ₁_lb : (1 - δ₀) * Z₁ ≤ J₁.toReal := by
    have h1 : σ₁.real A₁_good = J₁.toReal / Z₁ := by
      rw [Measure.real_def, hσ₁_A₁g, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
    exact (le_div_iff₀ hZ₁_real).mp (by linarith [h1, hσ₁g_compl, hbad_A₁g])
  let T : (Fin K → ℝ) → (Fin K → ℝ) := fun u ↦ u + fun _ ↦ Δ
  have hmp : MeasurePreserving T volume volume :=
    measurePreserving_add_right volume (fun _ ↦ Δ)
  have hI₁_shift : I₁ = ∫⁻ u in A₀, condBlockWeight ha' hN' y₁ (T u) ∂volume := by
    dsimp only [I₁]
    rw [← lintegral_indicator hA₁_meas, ← lintegral_indicator hA₀_meas]
    rw [← hmp.lintegral_comp ((measurable_condBlockWeight ha' hN' y₁).indicator hA₁_meas)]
    congr 1; funext u
    by_cases hu : u ∈ A₀
    · have hTu : T u ∈ A₁ := ⟨u, hu, rfl⟩
      rw [indicator_of_mem hTu, indicator_of_mem hu]
    · have hTu : T u ∉ A₁ := by
        rintro ⟨v, hv, hveq⟩
        have : u = v := by
          ext j; have := congrFun hveq j
          dsimp only [T] at this; simp only [Pi.add_apply] at this; linarith
        exact hu (this ▸ hv)
      rw [indicator_of_notMem hTu, indicator_of_notMem hu]
  have hI₁_lb : Real.exp (-C_pot - η) * I₀.toReal ≤ I₁.toReal := by
    have hcmp : ENNReal.ofReal (Real.exp (-C_pot - η)) * I₀ ≤ I₁ := by
      rw [hI₁_shift, ← lintegral_const_mul _ (measurable_condBlockWeight ha hN y₀)]
      refine setLIntegral_mono' hA₀_meas fun u hu ↦ ?_
      have hTu_eq : T u = fun j ↦ u j + Δ := rfl
      have hu0 := hA₀_sub hu
      have hu1 := (hfwd u hu).1
      rw [hTu_eq, condBlockWeight_eq_exp_neg_potential ha hN hy₀ hu0,
        condBlockWeight_eq_exp_neg_potential ha' hN' hy₁ hu1,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hfwd u hu).2).2])
    have h1 := ENNReal.toReal_mono hI₁_ne hcmp
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
  let T_neg : (Fin K → ℝ) → (Fin K → ℝ) := fun w ↦ w + fun _ ↦ -Δ
  have hmp_neg : MeasurePreserving T_neg volume volume :=
    measurePreserving_add_right volume (fun _ ↦ -Δ)
  let B₀ : Set (Fin K → ℝ) := T_neg '' A₁_good
  have hB₀_sub :
      B₀ ⊆ blockChamber K (y₀ (blockLeftIdx ha hN)) (y₀ (blockRightIdx hN)) := by
    rintro _ ⟨w, hw, rfl⟩
    have h := (hbwd w hw).1
    rwa [show T_neg w = fun j ↦ w j - Δ by
      ext j; dsimp only [T_neg]; simp only [Pi.add_apply]; ring]
  have hB₀_pre : B₀ = T ⁻¹' A₁_good := by
    ext u; simp only [B₀, mem_image, mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [show T (T_neg w) = w by
        ext j; dsimp only [T, T_neg]; simp only [Pi.add_apply]; ring]
    · intro hu; refine ⟨T u, hu, ?_⟩
      ext j; dsimp only [T, T_neg]; simp only [Pi.add_apply]; ring
  have hB₀_meas : MeasurableSet B₀ := by
    rw [hB₀_pre]; exact hA₁g_meas.preimage (measurable_id.add measurable_const)
  have hJ₁_ub : J₁.toReal ≤ Real.exp (-C_pot + 2 * η) * Z₀ := by
    let K₀ : ℝ≥0∞ := ∫⁻ u in B₀, condBlockWeight ha hN y₀ u ∂volume
    have hK₀_le : K₀ ≤ condBlockZ ha hN y₀ := by
      dsimp only [K₀]; rw [condBlockZ_def]; exact lintegral_mono_set hB₀_sub
    have hK₀_ne : K₀ ≠ ⊤ := ne_top_of_le_ne_top hZ₀_ne hK₀_le
    have hJ₁_cmp : J₁ ≤ ENNReal.ofReal (Real.exp (-C_pot + 2 * η)) * K₀ := by
      dsimp only [J₁, K₀]
      rw [← lintegral_const_mul _ (measurable_condBlockWeight ha hN y₀),
        ← lintegral_indicator hB₀_meas,
        ← hmp_neg.lintegral_comp
          (((measurable_condBlockWeight ha hN y₀).const_mul _).indicator hB₀_meas),
        ← lintegral_indicator hA₁g_meas]
      refine lintegral_mono fun w ↦ ?_
      by_cases hw : w ∈ A₁_good
      · have hTw : T_neg w ∈ B₀ := ⟨w, hw, rfl⟩
        rw [indicator_of_mem hw, indicator_of_mem hTw]
        have hTneg_eq : T_neg w = fun j ↦ w j - Δ := by
          ext j; dsimp only [T_neg]; simp only [Pi.add_apply]; ring
        have hu0 : T_neg w ∈
            blockChamber K (y₀ (blockLeftIdx ha hN)) (y₀ (blockRightIdx hN)) := by
          rw [hTneg_eq]; exact (hbwd w hw).1
        have hw1 := hA₁g_sub hw
        rw [condBlockWeight_eq_exp_neg_potential ha' hN' hy₁ hw1,
          condBlockWeight_eq_exp_neg_potential ha hN hy₀ hu0,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        rw [hTneg_eq]
        have h1 := (abs_le.mp (hbwd w hw).2).2
        have h2 := (abs_le.mp hC_symm).2
        linarith
      · have hTw : T_neg w ∉ B₀ := by
          rintro ⟨v, hv, hveq⟩
          have : w = v := by
            ext j; have := congrFun hveq j
            dsimp only [T_neg] at this; simp only [Pi.add_apply] at this; linarith
          exact hw (this ▸ hv)
        rw [indicator_of_notMem hw, indicator_of_notMem hTw]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK₀_ne) hJ₁_cmp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
    have hK₀_real : K₀.toReal ≤ Z₀ := ENNReal.toReal_mono hZ₀_ne hK₀_le
    calc J₁.toReal ≤ Real.exp (-C_pot + 2 * η) * K₀.toReal := h1
      _ ≤ Real.exp (-C_pot + 2 * η) * Z₀ := by gcongr
  have hδ₀_pos : 0 ≤ 1 - δ₀ := by linarith
  have hσ₁_A₁_lb : (1 - δ₀) ^ 2 * Real.exp (-3 * η) ≤ σ₁.real A₁ := by
    have hnum : (1 - δ₀) * Real.exp (-C_pot - η) * Z₀ ≤ I₁.toReal := by
      calc (1 - δ₀) * Real.exp (-C_pot - η) * Z₀
          = Real.exp (-C_pot - η) * ((1 - δ₀) * Z₀) := by ring
        _ ≤ Real.exp (-C_pot - η) * I₀.toReal := by gcongr
        _ ≤ I₁.toReal := hI₁_lb
    have hden : (1 - δ₀) * Z₁ ≤ Real.exp (-C_pot + 2 * η) * Z₀ :=
      hJ₁_lb.trans hJ₁_ub
    have hZ_rel : (1 - δ₀) ^ 2 * Real.exp (-3 * η) * Z₁ ≤ I₁.toReal := by
      have h1 : (1 - δ₀) ^ 2 * Real.exp (-3 * η) * Z₁ =
          (1 - δ₀) * Real.exp (-C_pot - η) *
            (Real.exp (C_pot - 2 * η) * ((1 - δ₀) * Z₁)) := by
        have hexp : Real.exp (-C_pot - η) * Real.exp (C_pot - 2 * η) =
            Real.exp (-3 * η) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (1 - δ₀) ^ 2 * Real.exp (-3 * η) * Z₁
            = (1 - δ₀) * (Real.exp (-C_pot - η) * Real.exp (C_pot - 2 * η)) *
                ((1 - δ₀) * Z₁) := by rw [hexp]; ring
          _ = _ := by ring
      have h2 : Real.exp (C_pot - 2 * η) * ((1 - δ₀) * Z₁) ≤ Z₀ := by
        calc Real.exp (C_pot - 2 * η) * ((1 - δ₀) * Z₁)
            ≤ Real.exp (C_pot - 2 * η) * (Real.exp (-C_pot + 2 * η) * Z₀) := by gcongr
          _ = Z₀ := by rw [← mul_assoc, ← Real.exp_add]; simp
      rw [h1]
      calc (1 - δ₀) * Real.exp (-C_pot - η) *
              (Real.exp (C_pot - 2 * η) * ((1 - δ₀) * Z₁))
          ≤ (1 - δ₀) * Real.exp (-C_pot - η) * Z₀ := by gcongr
        _ ≤ I₁.toReal := hnum
    have hσ₁_eq : σ₁.real A₁ = I₁.toReal / Z₁ := by
      rw [Measure.real_def, hσ₁_A₁, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
    rw [hσ₁_eq, le_div_iff₀ hZ₁_real]
    exact hZ_rel
  have hexp3 : 1 - 3 * η ≤ Real.exp (-3 * η) := by
    linarith [Real.add_one_le_exp (-3 * η)]
  have hpoly : 1 - (2 * δ₀ + 3 * η) ≤ (1 - δ₀) ^ 2 * Real.exp (-3 * η) := by
    calc 1 - (2 * δ₀ + 3 * η)
        ≤ (1 - δ₀) ^ 2 * (1 - 3 * η) := by
          have h3η : 3 * η ≤ 1 := by linarith
          nlinarith [sq_nonneg δ₀, mul_nonneg hδ₀_nn hη_nn,
            mul_nonneg (sq_nonneg δ₀) (show 0 ≤ 1 - 3 * η by linarith)]
      _ ≤ (1 - δ₀) ^ 2 * Real.exp (-3 * η) := by gcongr
  linarith [hσ₁_compl, hσ₁_A₁_lb, hpoly]

theorem exists_N0_goeCondBlock_shiftTV_le {E κ' τ C_m C_E M_bd ε : ℝ}
    (hE : E ∈ Ioo (-2 : ℝ) 2) (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000) (hCm : 0 ≤ C_m) (hCE : 0 ≤ C_E)
    (hM_nn : 0 ≤ M_bd) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ (N a a' K : ℕ) (ha : 1 ≤ a) (hN : a + K < N)
      (ha' : 1 ≤ a') (hN' : a' + K < N), 1 ≤ K → N₀ ≤ N →
      κ' * (N : ℝ) ≤ (a : ℝ) + 1 → ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
      κ' * (N : ℝ) ≤ (a' : ℝ) + 1 → ((a' + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
      (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) →
      (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
      (|(((a' : ℤ) - (a : ℤ) : ℤ) : ℝ)|) ≤ C_m * (N : ℝ) ^ (4 * τ) →
      (∀ j : Fin K,
        |classicalIncLoc N (blockIdx (le_of_lt hN) j) - E| ≤
          C_E * (N : ℝ) ^ (-(3 / 4 : ℝ))) →
      let y₀ : BlockExt N a K → ℝ := fun r ↦ classicalIncLoc N r.1
      let y₁ : BlockExt N a' K → ℝ := fun r' ↦ classicalIncLoc N r'.1
      let Δ : ℝ := (((a' : ℤ) - (a : ℤ) : ℤ) : ℝ) / ((N : ℝ) * stdSemicircleDensity E)
      ∀ f : (Fin K → ℝ) → ℝ, Measurable f → (∀ u, |f u| ≤ M_bd) →
        |(∫ u, f u ∂(goeCondBlockMeasure ha' hN' y₁)) -
          (∫ u, f (fun j ↦ u j + Δ) ∂(goeCondBlockMeasure ha hN y₀))| ≤ ε := by
  let κ₀ : ℝ := min (κ' / 2) (min (2 + E) (2 - E))
  have hκ₀_pos : 0 < κ₀ := by
    have h1 : 0 < κ' / 2 := by linarith [hκ'.1]
    have h2 : 0 < 2 + E := by linarith [hE.1]
    have h3 : 0 < 2 - E := by linarith [hE.2]
    exact lt_min h1 (lt_min h2 h3)
  let C_sp : ℝ := 2 * Real.pi / Real.sqrt κ₀
  let C_E' : ℝ := C_E + C_sp * C_m
  have hCsp_nn : 0 ≤ C_sp := by dsimp only [C_sp]; positivity
  have hCE' : 0 ≤ C_E' := by dsimp only [C_E']; positivity
  obtain ⟨N₀₁, hN₀₁_4, hN₀₁⟩ := exists_shifted_potential_const_bound
    hE hκ' hτ_pos hτ_le hCm hCE
  obtain ⟨N₀₂, hN₀₂_4, hN₀₂⟩ := exists_shifted_potential_const_bound
    hE hκ' hτ_pos hτ_le hCm hCE'
  obtain ⟨N₀₃, hN₀₃_4, hN₀₃⟩ := exists_shiftPotConst_symm_le
    hE hκ' hτ_pos hτ_le hCm hCE
  obtain ⟨N₀₄, hN₀₄⟩ :=
    uniform_condBlock_rigidity hκ' hτ_pos (hτ_le.trans (by norm_num))
  obtain ⟨N₀₅, hN₀₅_4, hN₀₅⟩ :=
    goeCondBlockMeasure_wallGap_compl_le hκ' hτ_pos (hτ_le.trans (by norm_num))
  obtain ⟨N₀₆, hN₀₆_4, hN₀₆⟩ := exists_nat_rpow_neg_le_tv
    (show (0 : ℝ) < 1 by norm_num) (α := -(1 / 5 : ℝ)) (by norm_num)
    (show (0 : ℝ) < 1 / 20 by norm_num)
  obtain ⟨N₀₇, hN₀₇_4, hN₀₇⟩ := exists_nat_rpow_neg_le_tv
    (show (0 : ℝ) < 1 by norm_num) (α := -(1 : ℝ)) (by norm_num)
    (show (0 : ℝ) < κ₀ / 2 by positivity)
  obtain ⟨N₀₈, hN₀₈_4, hN₀₈⟩ := exists_nat_rpow_neg_le_tv
    (show (0 : ℝ) < 198 * (M_bd + 1) by positivity) (α := -(1 / 5 : ℝ)) (by norm_num) hε
  let N₀ := max N₀₁ (max N₀₂ (max N₀₃ (max N₀₄
    (max N₀₅ (max N₀₆ (max N₀₇ N₀₈))))))
  refine ⟨max 4 N₀, le_max_left _ _, ?_⟩
  intro N a a' K ha hN ha' hN' hK1 hN_ge ha_lo haK_hi ha'_lo ha'K_hi hK_lb hK_ub
    hm_bd hj_E y₀ y₁ Δ f hf_meas hf_bd
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN_ge
  have hN_mem : N₀ ≤ N := (le_max_right _ _).trans hN_ge
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have h1_le_N : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hκ₀_le : κ₀ ≤ κ' / 2 := min_le_left _ _
  have hκ₀ : κ₀ ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨hκ₀_pos, hκ₀_le.trans_lt (by linarith [hκ'.2])⟩
  have hNκ₀ : 2 ≤ κ₀ * (N : ℝ) := by
    have h := hN₀₇ N ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hN_mem)))))))
    rw [one_mul, Real.rpow_neg_one, inv_eq_one_div, div_le_iff₀ hN_pos] at h
    linarith
  have hj'_E : ∀ j : Fin K,
      |classicalIncLoc N (blockIdx (le_of_lt hN') j) - E| ≤
        C_E' * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    intro j
    have hj_L : κ₀ * (N : ℝ) ≤ ((blockIdx (le_of_lt hN) j).val + 1 : ℝ) := by
      rw [blockIdx_def]; dsimp
      have : κ₀ * (N : ℝ) ≤ κ' * (N : ℝ) := by
        gcongr; exact hκ₀_le.trans (by linarith [hκ'.1])
      have : (a : ℝ) + 1 ≤ (a + j.val : ℕ) + 1 := by push_cast; linarith
      linarith
    have hj_R : ((blockIdx (le_of_lt hN) j).val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
      rw [blockIdx_def]; dsimp
      have hj_lt : ((a + j.val : ℕ) : ℝ) + 1 ≤ ((a + K : ℕ) : ℝ) := by
        exact_mod_cast (by omega : a + j.val + 1 ≤ a + K)
      have hκ_le : (1 - κ') * (N : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
        gcongr; exact hκ₀_le.trans (by linarith [hκ'.1])
      linarith
    have hj'_L : κ₀ * (N : ℝ) ≤ ((blockIdx (le_of_lt hN') j).val + 1 : ℝ) := by
      rw [blockIdx_def]; dsimp
      have : κ₀ * (N : ℝ) ≤ κ' * (N : ℝ) := by
        gcongr; exact hκ₀_le.trans (by linarith [hκ'.1])
      have : (a' : ℝ) + 1 ≤ (a' + j.val : ℕ) + 1 := by push_cast; linarith
      linarith
    have hj'_R : ((blockIdx (le_of_lt hN') j).val + 1 : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
      rw [blockIdx_def]; dsimp
      have hj_lt : ((a' + j.val : ℕ) : ℝ) + 1 ≤ ((a' + K : ℕ) : ℝ) := by
        exact_mod_cast (by omega : a' + j.val + 1 ≤ a' + K)
      have hκ_le : (1 - κ') * (N : ℝ) ≤ (1 - κ₀) * (N : ℝ) := by
        gcongr; exact hκ₀_le.trans (by linarith [hκ'.1])
      linarith
    have hsp : |classicalIncLoc N (blockIdx (le_of_lt hN') j) -
        classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤
        C_sp * (C_m * (N : ℝ) ^ (-(3 / 4 : ℝ))) := by
      let m : ℤ := (a' : ℤ) - (a : ℤ)
      rcases le_total (blockIdx (le_of_lt hN) j) (blockIdx (le_of_lt hN') j) with hle | hle
      · have hdiff : (blockIdx (le_of_lt hN') j).val - (blockIdx (le_of_lt hN) j).val =
            m.natAbs := by
          have hle_val : (blockIdx (le_of_lt hN) j).val ≤
              (blockIdx (le_of_lt hN') j).val := hle
          rw [blockIdx_def, blockIdx_def] at hle_val ⊢; dsimp at hle_val ⊢
          omega
        have h1 := classicalIncLoc_sub_le_bulk hN1 hκ₀ hle hj_L hj'_R
        have h2 : (((blockIdx (le_of_lt hN') j).val -
            (blockIdx (le_of_lt hN) j).val : ℕ) : ℝ) = |(m : ℝ)| := by
          rw [hdiff, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
        rw [abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle))]
        calc _ ≤ C_sp * (|(m : ℝ)| / (N : ℝ)) := by
              simpa [C_sp, h2, mul_div_assoc] using h1
          _ ≤ C_sp * ((C_m * (N : ℝ) ^ (4 * τ)) / (N : ℝ)) := by gcongr
          _ = C_sp * C_m * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc C_m,
                ← Real.rpow_add hN_pos, ← mul_assoc]
              congr 2; ring
          _ ≤ C_sp * C_m * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le h1_le_N (by linarith)) (by positivity)
          _ = _ := by ring
      · have hdiff : (blockIdx (le_of_lt hN) j).val - (blockIdx (le_of_lt hN') j).val =
            m.natAbs := by
          have hle_val : (blockIdx (le_of_lt hN') j).val ≤
              (blockIdx (le_of_lt hN) j).val := hle
          rw [blockIdx_def, blockIdx_def] at hle_val ⊢; dsimp at hle_val ⊢
          omega
        have h1 := classicalIncLoc_sub_le_bulk hN1 hκ₀ hle hj'_L hj_R
        have h2 : (((blockIdx (le_of_lt hN) j).val -
            (blockIdx (le_of_lt hN') j).val : ℕ) : ℝ) = |(m : ℝ)| := by
          rw [hdiff, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
        rw [abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle))]
        calc _ ≤ C_sp * (|(m : ℝ)| / (N : ℝ)) := by
              simpa [C_sp, h2, mul_div_assoc] using h1
          _ ≤ C_sp * ((C_m * (N : ℝ) ^ (4 * τ)) / (N : ℝ)) := by gcongr
          _ = C_sp * C_m * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc C_m,
                ← Real.rpow_add hN_pos, ← mul_assoc]
              congr 2; ring
          _ ≤ C_sp * C_m * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le h1_le_N (by linarith)) (by positivity)
          _ = _ := by ring
    calc |classicalIncLoc N (blockIdx (le_of_lt hN') j) - E|
        = |(classicalIncLoc N (blockIdx (le_of_lt hN') j) -
            classicalIncLoc N (blockIdx (le_of_lt hN) j)) +
            (classicalIncLoc N (blockIdx (le_of_lt hN) j) - E)| := by ring_nf
      _ ≤ |classicalIncLoc N (blockIdx (le_of_lt hN') j) -
            classicalIncLoc N (blockIdx (le_of_lt hN) j)| +
          |classicalIncLoc N (blockIdx (le_of_lt hN) j) - E| := abs_add_le _ _
      _ ≤ C_sp * (C_m * (N : ℝ) ^ (-(3 / 4 : ℝ))) + C_E * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
          add_le_add hsp (hj_E j)
      _ = C_E' * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by dsimp only [C_E']; ring
  have hy₀_rig : y₀ ∈ extRigidEvent N a K τ := classicalIncLoc_mem_extRigidEvent hN1 τ
  have hy₁_rig : y₁ ∈ extRigidEvent N a' K τ := classicalIncLoc_mem_extRigidEvent hN1 τ
  have hy₀ : y₀ ∈ extWeylChamber N a K := by
    rw [extRigidEvent_def] at hy₀_rig; exact hy₀_rig.1
  have hy₁ : y₁ ∈ extWeylChamber N a' K := by
    rw [extRigidEvent_def] at hy₁_rig; exact hy₁_rig.1
  let ch₀ := blockChamber K (y₀ (blockLeftIdx ha hN)) (y₀ (blockRightIdx hN))
  let ch₁ := blockChamber K (y₁ (blockLeftIdx ha' hN')) (y₁ (blockRightIdx hN'))
  let rig₀ : Set (Fin K → ℝ) := {u | ∀ j : Fin K,
    |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤ 3 * bulkRigidityScale N κ' τ}
  let rig₁ : Set (Fin K → ℝ) := {w | ∀ j : Fin K,
    |w j - classicalIncLoc N (blockIdx (le_of_lt hN') j)| ≤ 3 * bulkRigidityScale N κ' τ}
  let wall₀ : Set (Fin K → ℝ) := {u |
    (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ u ⟨0, hK1⟩ - y₀ (blockLeftIdx ha hN) ∧
    (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      y₀ (blockRightIdx hN) - u ⟨K - 1, Nat.sub_lt hK1 zero_lt_one⟩}
  let wall₁ : Set (Fin K → ℝ) := {w |
    (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ w ⟨0, hK1⟩ - y₁ (blockLeftIdx ha' hN') ∧
    (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      y₁ (blockRightIdx hN') - w ⟨K - 1, Nat.sub_lt hK1 zero_lt_one⟩}
  let A₀ : Set (Fin K → ℝ) := ch₀ ∩ (rig₀ ∩ wall₀)
  let A₁_good : Set (Fin K → ℝ) := ch₁ ∩ (rig₁ ∩ wall₁)
  have hrig₀_meas : MeasurableSet rig₀ := by
    have heq : rig₀ = ⋂ j : Fin K, {u : Fin K → ℝ |
        |u j - classicalIncLoc N (blockIdx (le_of_lt hN) j)| ≤
          3 * bulkRigidityScale N κ' τ} := by
      ext u; simp [rig₀]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le
      (continuous_abs.measurable.comp ((measurable_pi_apply j).sub_const _)) measurable_const
  have hrig₁_meas : MeasurableSet rig₁ := by
    have heq : rig₁ = ⋂ j : Fin K, {w : Fin K → ℝ |
        |w j - classicalIncLoc N (blockIdx (le_of_lt hN') j)| ≤
          3 * bulkRigidityScale N κ' τ} := by
      ext w; simp [rig₁]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le
      (continuous_abs.measurable.comp ((measurable_pi_apply j).sub_const _)) measurable_const
  have hwall₀_meas : MeasurableSet wall₀ := MeasurableSet.inter
    (measurableSet_le measurable_const ((measurable_pi_apply _).sub_const _))
    (measurableSet_le measurable_const (measurable_const.sub (measurable_pi_apply _)))
  have hwall₁_meas : MeasurableSet wall₁ := MeasurableSet.inter
    (measurableSet_le measurable_const ((measurable_pi_apply _).sub_const _))
    (measurableSet_le measurable_const (measurable_const.sub (measurable_pi_apply _)))
  have hA₀_meas : MeasurableSet A₀ :=
    measurableSet_blockChamber_tv.inter (hrig₀_meas.inter hwall₀_meas)
  have hA₁g_meas : MeasurableSet A₁_good :=
    measurableSet_blockChamber_tv.inter (hrig₁_meas.inter hwall₁_meas)
  let δ₀ : ℝ := (N : ℝ) ^ (-(95 : ℝ)) + 9 * (N : ℝ) ^ (-(1 / 5 : ℝ))
  have hδ₀_nn : 0 ≤ δ₀ := by positivity
  have hδ₀_le : δ₀ ≤ 10 * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
    have h1 : (N : ℝ) ^ (-(95 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h1_le_N (by norm_num)
    dsimp only [δ₀]; linarith
  have hbad_A₀ : (goeCondBlockMeasure ha hN y₀).real A₀ᶜ ≤ δ₀ :=
    goeCondBlockMeasure_goodSet_compl_le ha hK1 hN y₀ hy₀
      (hN₀₄ N a K ha hN ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hN_mem))))
        ha_lo (by push_cast at haK_hi; exact haK_hi) hK_ub y₀ hy₀_rig)
      (hN₀₅ N a K ha hK1 hN ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        hN_mem))))) ha_lo (by push_cast at haK_hi; exact haK_hi) hK_lb hK_ub y₀ hy₀_rig)
  have hbad_A₁g : (goeCondBlockMeasure ha' hN' y₁).real A₁_goodᶜ ≤ δ₀ :=
    goeCondBlockMeasure_goodSet_compl_le ha' hK1 hN' y₁ hy₁
      (hN₀₄ N a' K ha' hN' ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hN_mem))))
        ha'_lo (by push_cast at ha'K_hi; exact ha'K_hi) hK_ub y₁ hy₁_rig)
      (hN₀₅ N a' K ha' hK1 hN' ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        hN_mem))))) ha'_lo (by push_cast at ha'K_hi; exact ha'K_hi) hK_lb hK_ub y₁ hy₁_rig)
  let η : ℝ := (N : ℝ) ^ (-(1 / 5 : ℝ))
  have hη_nn : 0 ≤ η := by positivity
  have hη_le : η ≤ 1 / 20 := by
    have h := hN₀₆ N ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hN_mem))))))
    dsimp only [η]
    rw [one_mul] at h
    convert h using 2
  have hδ₀_half : δ₀ ≤ 1 / 2 := by
    have : δ₀ ≤ 10 * (1 / 20 : ℝ) := hδ₀_le.trans (by linarith)
    linarith
  let C_pot : ℝ := shiftPotConst ha hN ha' hN' E
  let C_pot' : ℝ := shiftPotConst ha' hN' ha hN E
  have hfwd : ∀ u ∈ A₀, (fun j ↦ u j + Δ) ∈ ch₁ ∧
      |condBlockPotential (le_of_lt hN') y₁ (fun j ↦ u j + Δ) -
        condBlockPotential (le_of_lt hN) y₀ u - C_pot| ≤ η := fun u hu ↦
    hN₀₁ N a a' K ha hN ha' hN' hK1 ((le_max_left _ _).trans hN_mem)
      ha_lo haK_hi ha'_lo ha'K_hi hK_lb hK_ub hm_bd hj_E u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
  have hm_bd' : (|(((a : ℤ) - (a' : ℤ) : ℤ) : ℝ)|) ≤ C_m * (N : ℝ) ^ (4 * τ) := by
    have : (((a : ℤ) - (a' : ℤ) : ℤ) : ℝ) = -(((a' : ℤ) - (a : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    rwa [this, abs_neg]
  have hbwd : ∀ w ∈ A₁_good, (fun j ↦ w j - Δ) ∈ ch₀ ∧
      |condBlockPotential (le_of_lt hN) y₀ (fun j ↦ w j - Δ) -
        condBlockPotential (le_of_lt hN') y₁ w - C_pot'| ≤ η := fun w hw ↦ by
    have hneg_eq : (fun j ↦ w j + (((a : ℤ) - (a' : ℤ) : ℤ) : ℝ) /
        ((N : ℝ) * stdSemicircleDensity E)) = (fun j ↦ w j - Δ) := by
      ext j; dsimp only [Δ]; push_cast; ring
    have hbw := hN₀₂ N a' a K ha' hN' ha hN hK1
      ((le_max_left _ _).trans ((le_max_right _ _).trans hN_mem))
      ha'_lo ha'K_hi ha_lo haK_hi hK_lb hK_ub hm_bd' hj'_E w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    dsimp only at hbw
    rw [hneg_eq] at hbw
    exact hbw
  have hC_symm : |C_pot + C_pot'| ≤ η :=
    hN₀₃ N a a' K ha hN ha' hN' hK1 ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hN_mem))) ha_lo haK_hi ha'_lo ha'K_hi hK_ub hm_bd hj_E
  obtain ⟨hA₁_sub, hA₁_meas, hbad_A₁⟩ :=
    goeCondBlockMeasure_shifted_goodSet_compl_le ha hN ha' hN' y₀ y₁ hy₀ hy₁
      hA₀_meas hA₁g_meas inter_subset_left inter_subset_left
      hη_nn hη_le hδ₀_nn hδ₀_half hbad_A₀ hbad_A₁g hfwd hbwd hC_symm
  have hbad₀' : (goeCondBlockMeasure ha hN y₀).real A₀ᶜ ≤ 2 * δ₀ + 3 * η := by
    linarith [hbad_A₀]
  have hδ_nn : 0 ≤ 2 * δ₀ + 3 * η := by positivity
  have hmain := abs_integral_goeCondBlock_shift_sub_le ha hN ha' hN' hy₀ hy₁
    hη_nn hη_le hδ_nn hM_nn hA₀_meas inter_subset_left hA₁_sub
    (fun u hu ↦ (hfwd u hu).2) hbad₀' hbad_A₁ hf_meas hf_bd
  have hbound : M_bd * (14 * η + 8 * (2 * δ₀ + 3 * η)) ≤ ε := by
    calc M_bd * (14 * η + 8 * (2 * δ₀ + 3 * η))
        ≤ (M_bd + 1) * (14 * η + 8 * (2 * (10 * η) + 3 * η)) := by gcongr; linarith
      _ = 198 * (M_bd + 1) * η := by ring
      _ ≤ ε := hN₀₈ N ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hN_mem)))))))
  exact hmain.trans hbound

end ProbabilityTheory
