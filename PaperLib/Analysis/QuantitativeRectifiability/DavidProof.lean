module

public import PaperLib.Analysis.QuantitativeRectifiability.GoodLambda
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Final Good-`λ` Integration for the David–Semmes Littlewood–Paley Forward Theorem

This module integrates the finite-scale good-`λ` distributional inequality
`MeasureTheory.ur_squareFunction_goodLambda` against `2 t dt` via the layer-cake formula, combines
it with the strong-type `(2, 2)` bound for the centered Hardy–Littlewood maximal operator
`MeasureTheory.IsADRegularSetWith.maximalFunction_L2_bound`, and passes to the supremum over all
finite scale sets `S : Finset ℤ` to obtain the complete proof
`MeasureTheory.davidSemmes_littlewoodPaley_of_ur_proof` of the David–Semmes discrete
Littlewood–Paley forward theorem (1991, 1993).
-/

namespace MeasureTheory

open scoped ENNReal NNReal

section DavidSemmesForwardProof

/-- Scaled `L²` layer-cake identity: for any nonnegative a.e.-measurable function `h` and `c > 0`,
`∫⁻ t in (0, ∞), μ {x | c * t < h x} * (2 t) dt = c⁻² * ∫⁻ x, (h x)² dμ`. -/
private theorem lintegral_meas_mul_lt_mul_two {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {h : α → ℝ} (h_nn : 0 ≤ᵐ[μ] h) (h_meas : AEMeasurable h μ)
    {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | c * t < h x} * ENNReal.ofReal (2 * t) =
      ENNReal.ofReal ((c⁻¹) ^ 2) * ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ := by
  let h' : α → ℝ := fun x ↦ c⁻¹ * h x
  have h'_nn : 0 ≤ᵐ[μ] h' := h_nn.mono fun x hx ↦ mul_nonneg (inv_nonneg.mpr hc.le) hx
  have h'_meas : AEMeasurable h' μ := h_meas.const_mul c⁻¹
  have hg_int : ∀ t > (0 : ℝ), IntervalIntegrable (fun s : ℝ ↦ 2 * s) volume 0 t :=
    fun _ _ ↦ (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hg_nn : ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ 2 * s :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ by linarith [Set.mem_Ioi.mp hs]
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul μ h'_nn h'_meas hg_int hg_nn
  have hset : ∀ t : ℝ, {x | t < h' x} = {x | c * t < h x} := fun t ↦ by
    ext x; dsimp only [h', Set.mem_ofPred_eq]; constructor
    · intro hlt
      have h1 := mul_lt_mul_of_pos_left hlt hc
      rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h1
    · intro hlt
      have h1 := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hc)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h1
  have hcomp : ∀ x : α, ∫ s in (0 : ℝ)..h' x, (2 : ℝ) * s = h' x ^ 2 := fun x ↦ by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  calc ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | c * t < h x} * ENNReal.ofReal (2 * t)
      = ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t < h' x} * ENNReal.ofReal (2 * t) :=
        lintegral_congr fun t ↦ by rw [hset t]
    _ = ∫⁻ x, ENNReal.ofReal (∫ s in (0 : ℝ)..h' x, (2 : ℝ) * s) ∂μ := hlayer.symm
    _ = ∫⁻ x, ENNReal.ofReal ((c⁻¹) ^ 2) * ENNReal.ofReal (h x ^ 2) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        rw [hcomp x]
        dsimp only [h']
        rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    _ = ENNReal.ofReal ((c⁻¹) ^ 2) * ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Complete proof under standard Lean axioms of the David–Semmes discrete Littlewood–Paley
forward theorem
(`MeasureTheory.davidSemmes_littlewoodPaley_of_ur`). -/
public theorem davidSemmes_littlewoodPaley_of_ur_proof {m d : ℕ} (hd : 1 ≤ d) (_hdm : d ≤ m)
    {C θ : ℝ} (hC : 0 < C) (hθ : 0 < θ) {M : ℝ≥0} (hM : 0 < (M : ℝ))
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsSmoothCompactOddKernel ψ) :
    ∃ C_LP : ℝ, 0 < C_LP ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin m))⦄, IsUniformlyRectifiableSetWith d C θ M E →
        ∀ ⦃f : EuclideanSpace ℝ (Fin m) → ℝ⦄, MemLp f 2 (μH[d].restrict E) →
          (∑' k : ℤ, ∫⁻ x in E,
            ENNReal.ofReal
              ((∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2) ∂μH[d]) ≤
            ENNReal.ofReal C_LP * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[d] := by
  obtain ⟨η, δ, γ, hη_pos, hη_lt, hδ_pos, hγ_pos, hjump, hgood⟩ :=
    ur_squareFunction_goodLambda hd hC hθ hM hψ
  obtain ⟨C_M, hCM_pos, hmax_L2⟩ :=
    IsADRegularSetWith.maximalFunction_L2_bound (m := m) hd hC
  let C_LP : ℝ := (2 / η) * ((1 + δ) ^ 2 / γ ^ 2) * C_M
  refine ⟨C_LP, by dsimp [C_LP]; positivity, fun E hUR f hf ↦ ?_⟩
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S ↦ ?_
  have hE : IsADRegularSetWith d C E := hUR.isADRegularSetWith
  let μ : Measure (EuclideanSpace ℝ (Fin m)) := μH[d].restrict E
  have hloc_E : IsLocallyFiniteMeasure μ := hE.isLocallyFiniteMeasure_restrict
  have : SigmaFinite μ := inferInstance
  let Q : ℤ → EuclideanSpace ℝ (Fin m) → ℝ := fun k x ↦
    ∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]
  let g : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ Real.sqrt (∑ k ∈ S, Q k x ^ 2)
  have hg_cont : Continuous g := continuous_finiteScale_squareFunction hd hC hE hψ hf S
  have hg_nn : 0 ≤ᵐ[μ] g := ae_of_all _ fun _ ↦ Real.sqrt_nonneg _
  have hg_sq : ∀ x, g x ^ 2 = ∑ k ∈ S, Q k x ^ 2 := fun x ↦
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let I : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ
  have hsum_eq_I :
      ∑ k ∈ S, ∫⁻ x in E, ENNReal.ofReal (Q k x ^ 2) ∂μH[d] = I := by
    dsimp only [I]
    have heq : (fun x ↦ ENNReal.ofReal (g x ^ 2)) =
        fun x ↦ ∑ k ∈ S, ENNReal.ofReal (Q k x ^ 2) := by
      ext x; rw [hg_sq x, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    rw [heq, lintegral_finsetSum S (f := fun k x ↦ ENNReal.ofReal (Q k x ^ 2)) fun k _ ↦
      ENNReal.measurable_ofReal.comp
        ((continuous_dyadicKernel_integral hd hC hE hψ hf k).pow 2).measurable]
  rw [hsum_eq_I]
  have hI_lt_top : I < ⊤ := by
    dsimp only [I]
    simpa only [hg_sq] using finiteScale_squareFunction_lintegral_lt_top hd hC hE hψ hf S
  -- Maximal function measurability, finiteness a.e., and real-valued version `m_real`.
  let Mf : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := TauCeti.maximalFunction μ f
  have hM_meas : Measurable Mf := by
    let fm := hf.aestronglyMeasurable.mk f
    have heq : Mf = TauCeti.maximalFunction μ fm := by
      ext x
      exact TauCeti.maximalFunction_congr_ae
        (hf.aestronglyMeasurable.ae_eq_mk.mono fun y hy ↦ by rw [hy])
    rw [heq]
    exact TauCeti.measurable_maximalFunction_of_sFinite
      hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.eNorm.aemeasurable
  have hM_L2 : ∫⁻ x, Mf x ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal C_M * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[d] :=
    hmax_L2 hE hf
  have hM_L2_lt_top : ∫⁻ x, Mf x ^ (2 : ℝ) ∂μ < ⊤ := by
    refine hM_L2.trans_lt ?_
    rw [lintegral_ofReal_sq_eq_ofReal_integral_sq hf]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hM_ae_ne_top : ∀ᵐ x ∂μ, Mf x ≠ ⊤ := by
    filter_upwards [ae_lt_top (hM_meas.pow_const (2 : ℝ)) hM_L2_lt_top.ne] with x hx htop
    rw [htop, ENNReal.top_rpow_of_pos zero_lt_two] at hx
    exact lt_irrefl ⊤ hx
  let m_real : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ (Mf x).toReal
  have hm_meas : Measurable m_real := hM_meas.ennreal_toReal
  have hm_nn : 0 ≤ᵐ[μ] m_real := ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg
  have hm_L2_eq : ∫⁻ x, ENNReal.ofReal (m_real x ^ 2) ∂μ = ∫⁻ x, Mf x ^ (2 : ℝ) ∂μ := by
    refine lintegral_congr_ae (hM_ae_ne_top.mono fun x hx ↦ ?_)
    dsimp only [m_real]
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx, ENNReal.rpow_two]
  -- Pointwise distributional inequality for all `t > 0`.
  have hdist : ∀ t : ℝ, 0 < t →
      μ {x | (1 + δ) * t < g x} ≤
        ENNReal.ofReal (1 - η) * μ {x | t < g x} + μ {x | γ * t < m_real x} := fun t ht ↦ by
    have hμ_set : ∀ P : EuclideanSpace ℝ (Fin m) → Prop,
        μ {x | P x} = μH[d] {x ∈ E | P x} := fun P ↦ by
      dsimp only [μ]
      rw [Measure.restrict_apply' hE.isClosed.measurableSet]
      congr 1; ext x; exact and_comm
    have hsplit : {x ∈ E | (1 + δ) * t < g x} ⊆
        {x ∈ E | (1 + δ) * t < g x ∧ Mf x ≤ ENNReal.ofReal (γ * t)} ∪
          {x ∈ E | ENNReal.ofReal (γ * t) < Mf x} := by
      intro x ⟨hxE, hxg⟩
      rcases le_or_gt (Mf x) (ENNReal.ofReal (γ * t)) with hle | hgt
      · exact Or.inl ⟨hxE, hxg, hle⟩
      · exact Or.inr ⟨hxE, hgt⟩
    have hM_le_m : μ {x | ENNReal.ofReal (γ * t) < Mf x} ≤ μ {x | γ * t < m_real x} := by
      have hsub : {x | ENNReal.ofReal (γ * t) < Mf x} ⊆
          {x | γ * t < m_real x} ∪ {x | Mf x = ⊤} := by
        intro x hx
        by_cases htop : Mf x = ⊤
        · exact Or.inr htop
        · refine Or.inl ?_
          dsimp only [Set.mem_ofPred_eq, m_real] at hx ⊢
          have hpos_m : 0 < (Mf x).toReal :=
            ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt bot_le hx)) htop
          rwa [← ENNReal.ofReal_toReal htop, ENNReal.ofReal_lt_ofReal_iff hpos_m] at hx
      have htop_zero : μ {x | Mf x = ⊤} = 0 := by
        simpa only [Classical.not_not] using ae_iff.mp hM_ae_ne_top
      calc μ {x | ENNReal.ofReal (γ * t) < Mf x}
          ≤ μ ({x | γ * t < m_real x} ∪ {x | Mf x = ⊤}) := measure_mono hsub
        _ ≤ μ {x | γ * t < m_real x} + μ {x | Mf x = ⊤} := measure_union_le _ _
        _ = μ {x | γ * t < m_real x} := by rw [htop_zero, add_zero]
    calc μ {x | (1 + δ) * t < g x}
        = μH[d] {x ∈ E | (1 + δ) * t < g x} := hμ_set _
      _ ≤ μH[d] {x ∈ E | (1 + δ) * t < g x ∧ Mf x ≤ ENNReal.ofReal (γ * t)} +
            μH[d] {x ∈ E | ENNReal.ofReal (γ * t) < Mf x} :=
          (measure_mono hsplit).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (1 - η) * μH[d] {x ∈ E | t < g x} +
            μ {x | γ * t < m_real x} := by
          rw [← hμ_set (fun x ↦ ENNReal.ofReal (γ * t) < Mf x)]
          exact add_le_add (hgood hUR hf S ht) hM_le_m
      _ = ENNReal.ofReal (1 - η) * μ {x | t < g x} + μ {x | γ * t < m_real x} := by
          rw [hμ_set (fun x ↦ t < g x)]
  -- Integrate the distributional inequality against `2 t dt` over `(0, ∞)`.
  have hB_meas : Measurable (fun t : ℝ ↦
      ENNReal.ofReal (1 - η) * (μ {x | t < g x} * ENNReal.ofReal (2 * t))) := by
    have hanti : Antitone (fun t : ℝ ↦ μ {x | t < g x}) := fun a b hab ↦
      measure_mono fun x hx ↦ lt_of_le_of_lt hab hx
    exact measurable_const.mul
      (hanti.measurable.mul (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)))
  have hint_ineq :
      ENNReal.ofReal (((1 + δ)⁻¹) ^ 2) * I ≤
        ENNReal.ofReal (1 - η) * I +
          ENNReal.ofReal ((γ⁻¹) ^ 2) * ∫⁻ x, Mf x ^ (2 : ℝ) ∂μ := by
    have h1 := lintegral_meas_mul_lt_mul_two μ hg_nn hg_cont.measurable.aemeasurable
      (by linarith : 0 < 1 + δ)
    have h2 := lintegral_meas_mul_lt_mul_two μ hg_nn hg_cont.measurable.aemeasurable zero_lt_one
    have h3 := lintegral_meas_mul_lt_mul_two μ hm_nn hm_meas.aemeasurable hγ_pos
    simp only [one_mul, inv_one, one_pow, ENNReal.ofReal_one, one_mul] at h2
    calc ENNReal.ofReal (((1 + δ)⁻¹) ^ 2) * I
        = ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | (1 + δ) * t < g x} * ENNReal.ofReal (2 * t) := h1.symm
      _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
            (ENNReal.ofReal (1 - η) * (μ {x | t < g x} * ENNReal.ofReal (2 * t)) +
              μ {x | γ * t < m_real x} * ENNReal.ofReal (2 * t)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
          calc μ {x | (1 + δ) * t < g x} * ENNReal.ofReal (2 * t)
              ≤ (ENNReal.ofReal (1 - η) * μ {x | t < g x} + μ {x | γ * t < m_real x}) *
                  ENNReal.ofReal (2 * t) := mul_le_mul_left (hdist t ht) _
            _ = ENNReal.ofReal (1 - η) * (μ {x | t < g x} * ENNReal.ofReal (2 * t)) +
                  μ {x | γ * t < m_real x} * ENNReal.ofReal (2 * t) := by
                rw [add_mul, mul_assoc]
      _ = (∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (1 - η) * (μ {x | t < g x} * ENNReal.ofReal (2 * t))) +
          (∫⁻ t in Set.Ioi (0 : ℝ), μ {x | γ * t < m_real x} * ENNReal.ofReal (2 * t)) :=
          lintegral_add_left hB_meas _
      _ = ENNReal.ofReal (1 - η) * I +
            ENNReal.ofReal ((γ⁻¹) ^ 2) * ∫⁻ x, Mf x ^ (2 : ℝ) ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h2, h3, hm_L2_eq]
  -- Multiply by `(1 + δ)²`, absorb `(1 - η / 2) * I`, and divide by `η / 2`.
  have hI_absorb :
      I ≤ ENNReal.ofReal (1 - η / 2) * I +
        ENNReal.ofReal ((1 + δ) ^ 2 / γ ^ 2) * ∫⁻ x, Mf x ^ (2 : ℝ) ∂μ := by
    have hmul := mul_le_mul_right hint_ineq (ENNReal.ofReal ((1 + δ) ^ 2))
    have hlhs : ENNReal.ofReal ((1 + δ) ^ 2) * (ENNReal.ofReal (((1 + δ)⁻¹) ^ 2) * I) = I := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
      have h1 : (1 + δ) ^ 2 * ((1 + δ)⁻¹) ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
      rw [h1, ENNReal.ofReal_one, one_mul]
    rw [hlhs, mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _)] at hmul
    have hdiv : (1 + δ) ^ 2 * (γ⁻¹) ^ 2 = (1 + δ) ^ 2 / γ ^ 2 := by
      rw [div_eq_mul_inv, inv_pow]
    rw [hdiv] at hmul
    exact hmul.trans (add_le_add_left
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hjump) I) _)
  have hI_eta :
      ENNReal.ofReal (η / 2) * I ≤
        ENNReal.ofReal ((1 + δ) ^ 2 / γ ^ 2) * ∫⁻ x, Mf x ^ (2 : ℝ) ∂μ := by
    have hsplit_I : ENNReal.ofReal (η / 2) * I + ENNReal.ofReal (1 - η / 2) * I = I := by
      rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      have h1 : η / 2 + (1 - η / 2) = 1 := by ring
      rw [h1, ENNReal.ofReal_one, one_mul]
    have hle : ENNReal.ofReal (η / 2) * I + ENNReal.ofReal (1 - η / 2) * I ≤
        ENNReal.ofReal ((1 + δ) ^ 2 / γ ^ 2) * ∫⁻ x, Mf x ^ (2 : ℝ) ∂μ +
          ENNReal.ofReal (1 - η / 2) * I := by
      rw [hsplit_I, add_comm]
      exact hI_absorb
    exact (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_lt_top.ne)).mp hle
  have hI_final := mul_le_mul_right hI_eta (ENNReal.ofReal (2 / η))
  have hcancel_eta : ENNReal.ofReal (2 / η) * (ENNReal.ofReal (η / 2) * I) = I := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have h1 : (2 / η) * (η / 2) = 1 := by field_simp [hη_pos.ne']
    rw [h1, ENNReal.ofReal_one, one_mul]
  rw [hcancel_eta] at hI_final
  calc I ≤ ENNReal.ofReal (2 / η) *
            (ENNReal.ofReal ((1 + δ) ^ 2 / γ ^ 2) * ∫⁻ x, Mf x ^ (2 : ℝ) ∂μ) := hI_final
    _ ≤ ENNReal.ofReal (2 / η) *
          (ENNReal.ofReal ((1 + δ) ^ 2 / γ ^ 2) *
            (ENNReal.ofReal C_M * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[d])) :=
        mul_le_mul_right (mul_le_mul_right hM_L2 _) _
    _ = ENNReal.ofReal C_LP * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[d] := by
        dsimp only [C_LP]
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]

end DavidSemmesForwardProof

end MeasureTheory
