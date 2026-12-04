module

public import PaperLib.Probability.AffineTermStructure.RiccatiLevy.BondGenerator
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Representation
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Limits
import TauCeti.Analysis.CompletelyMonotone.Limits
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Bernstein Immigration Recovery and Complete Monotonicity of Second Differences

This module formalizes:
from the right-differentiability and right-continuity of the discounted bond cumulant mechanisms
`(bondGenF R P, bondGenR R P)`, we establish the Bernstein property and Lévy–Khintchine
representation of `bondGenF R P` up to its value at `0` (`exists_imm_levyKhintchine_of_bondGenF`),
and prove via Hausdorff–Bernstein–Widder measure support separation and state translation that the
negative second forward differences `bondNegDiff2 (bondGenR R P) η` are continuous on `[0, ∞)` and
completely monotone on `(0, ∞)` for every step `η > 0`
(`isContinuousCompletelyMonotoneOnIoi_bondNegDiff2_bondGenR`).

## Main declarations

* `ProbabilityTheory.bondNegDiff2`, `ProbabilityTheory.continuousOn_bondNegDiff2`,
  `ProbabilityTheory.bondNegDiff2_two_mul`.
* `ProbabilityTheory.exists_imm_levyKhintchine_of_bondGenF`.
* `ProbabilityTheory.isContinuousCompletelyMonotoneOnIoi_bondNegDiff2_bondGenR`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Negative Second Forward Differences -/

/-- Negative second forward difference `-(g(λ + 2η) - 2g(λ + η) + g(λ))` with step `η`. -/
def bondNegDiff2 (g : ℝ → ℝ) (η lam : ℝ) : ℝ :=
  -(g (lam + 2 * η) - 2 * g (lam + η) + g lam)

lemma bondNegDiff2_def (g : ℝ → ℝ) (η lam : ℝ) :
    bondNegDiff2 g η lam = -(g (lam + 2 * η) - 2 * g (lam + η) + g lam) := rfl

@[simp]
lemma bondNegDiff2_zero (g : ℝ → ℝ) (lam : ℝ) :
    bondNegDiff2 g 0 lam = 0 := by
  rw [bondNegDiff2_def, mul_zero, add_zero]
  ring

/-- Continuity on `[0, ∞)` is preserved by `bondNegDiff2` for nonnegative steps `η ≥ 0`. -/
lemma continuousOn_bondNegDiff2 {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    {η : ℝ} (hη : 0 ≤ η) :
    ContinuousOn (bondNegDiff2 g η) (Ici 0) := by
  have hc2 : ContinuousOn (fun lam : ℝ ↦ g (lam + 2 * η)) (Ici 0) :=
    hg.comp (continuous_id.add continuous_const).continuousOn
      fun lam hlam ↦ mem_Ici.mpr (add_nonneg hlam (by positivity))
  have hc1 : ContinuousOn (fun lam : ℝ ↦ g (lam + η)) (Ici 0) :=
    hg.comp (continuous_id.add continuous_const).continuousOn
      fun lam hlam ↦ mem_Ici.mpr (add_nonneg hlam hη)
  exact ((hc2.sub (continuousOn_const.mul hc1)).add hg).neg

/-- Step-doubling decomposition for `bondNegDiff2`. -/
lemma bondNegDiff2_two_mul (g : ℝ → ℝ) (η lam : ℝ) :
    bondNegDiff2 g (2 * η) lam =
      bondNegDiff2 g η (lam + 2 * η) + 2 * bondNegDiff2 g η (lam + η) +
        bondNegDiff2 g η lam := by
  have h1 : lam + 2 * (2 * η) = (lam + 2 * η) + 2 * η := by ring
  have h2 : (lam + 2 * η) + η = (lam + η) + 2 * η := by ring
  have h3 : (lam + η) + η = lam + 2 * η := by ring
  dsimp only [bondNegDiff2]
  rw [h1, h2, h3]
  ring

/-! ### 2. Bernstein Property and Lévy–Khintchine Recovery of `bondGenF` -/

private lemma isBernsteinFunction_one_sub_laplace_div {ν : Measure ℝ≥0} [IsFiniteMeasure ν]
    (hν1 : ν.real univ ≤ 1) {h : ℝ} (hh : 0 < h) :
    TauCeti.IsBernsteinFunction (fun lam : ℝ ↦ (1 - TauCeti.laplaceTransform ν lam) / h) := by
  let c_nn : ℝ≥0 := ⟨1 / h, by positivity⟩
  let μ : Measure ℝ≥0 := (c_nn : ℝ≥0∞) • ν.restrict {0}ᶜ
  have hμ0 : μ {0} = 0 := by
    rw [_root_.smul_apply, Measure.restrict_apply (measurableSet_singleton 0),
      inter_compl_self, measure_empty, smul_zero]
  have hmin_ν : Integrable (fun z : ℝ≥0 ↦ min 1 (z : ℝ)) (ν.restrict {0}ᶜ) :=
    Integrable.of_bound (continuous_const.min NNReal.continuous_coe).aestronglyMeasurable 1
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (le_min zero_le_one z.coe_nonneg)]
        exact min_le_left 1 _)
  have hμ : TauCeti.IsBernsteinLevyMeasure μ :=
    TauCeti.isBernsteinLevyMeasure_iff.mpr ⟨hμ0, hmin_ν.smul_measure ENNReal.coe_ne_top⟩
  let a : ℝ := (1 - ν.real univ) / h
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hν1) hh.le
  refine (TauCeti.isBernsteinFunction_bernsteinLevyKhintchineExponent hμ ha le_rfl).congr
    fun lam hlam ↦ ?_
  have hexp_int : Integrable (fun z : ℝ≥0 ↦ Real.exp (-(lam * (z : ℝ)))) ν :=
    Integrable.of_bound
      (Real.continuous_exp.comp
        ((continuous_const.mul NNReal.continuous_coe).neg)).aestronglyMeasurable
      1 (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam z.coe_nonneg)))
  have hsub_int : Integrable (fun z : ℝ≥0 ↦ 1 - Real.exp (-(lam * (z : ℝ)))) ν :=
    (integrable_const (1 : ℝ)).sub hexp_int
  have h0_int : ∫ z : ℝ≥0 in {0}, (1 - Real.exp (-(lam * (z : ℝ)))) ∂ν = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      rw [mem_singleton_iff.mp hz, NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, sub_self]
  have hcompl_eq : ∫ z : ℝ≥0 in {0}ᶜ, (1 - Real.exp (-(lam * (z : ℝ)))) ∂ν =
      ν.real univ - TauCeti.laplaceTransform ν lam := by
    have hsplit := integral_add_compl (measurableSet_singleton (0 : ℝ≥0)) hsub_int
    rw [h0_int, zero_add, integral_sub (integrable_const (1 : ℝ)) hexp_int,
      integral_const, smul_eq_mul, mul_one, ← TauCeti.laplaceTransform_apply] at hsplit
    exact hsplit
  rw [TauCeti.bernsteinLevyKhintchineExponent_apply, TauCeti.bernsteinLevyJumpExponent_apply,
    zero_mul, add_zero]
  have hμ_def : μ = (c_nn : ℝ≥0∞) • ν.restrict {0}ᶜ := rfl
  have hc_coe : (c_nn : ℝ) = 1 / h := rfl
  rw [hμ_def, integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul, hc_coe, hcompl_eq]
  dsimp only [a]
  ring

/-- Bernstein Lévy–Khintchine representation of `bondGenF R P` up to its endpoint value
`bondGenF R P 0`. -/
theorem exists_imm_levyKhintchine_of_bondGenF
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x)) :
    ∃ (b_F : ℝ) (immM : Measure ℝ), 0 ≤ b_F ∧ IsSubordinatorLevyMeasure immM ∧
      ∀ lam ≥ 0, bondGenF R P lam =
        bondGenF R P 0 + (b_F * lam + ∫ y in Ioi 0, (1 - Real.exp (-lam * y)) ∂immM) := by
  let h_seq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hh_pos : ∀ n, 0 < h_seq n := fun n ↦ one_div_pos.mpr (Nat.cast_add_one_pos n)
  have hh_gt0 : Tendsto h_seq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hh_pos)
  let ν_seq (n : ℕ) : Measure ℝ≥0 :=
    (bondDiscMeasure R P (h_seq n).toNNReal 0).map (fun ω ↦ (R (h_seq n).toNNReal ω).toNNReal)
  have hlap_ν : ∀ (n : ℕ) {lam : ℝ}, 0 ≤ lam →
      TauCeti.laplaceTransform (ν_seq n) lam =
        Real.exp (-bondPhi R P (h_seq n).toNNReal lam) := fun n lam hlam ↦ by
    let t_n : ℝ≥0 := (h_seq n).toNNReal
    have _ : IsFiniteMeasure (bondDiscMeasure R P t_n 0) :=
      isFiniteMeasure_bondDiscMeasure hM le_rfl t_n
    have hm_to : Measurable (fun ω : Ω ↦ (R t_n ω).toNNReal) :=
      continuous_real_toNNReal.measurable.comp
        (((hM.stronglyAdapted t_n).mono (ℱ.le _)).measurable)
    have hν_def : ν_seq n = (bondDiscMeasure R P t_n 0).map (fun ω ↦ (R t_n ω).toNNReal) := rfl
    rw [TauCeti.laplaceTransform_apply, hν_def,
      integral_map hm_to.aemeasurable (by fun_prop),
      integral_bondDiscMeasure hM le_rfl t_n]
    have h0 := integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart le_rfl t_n hlam
    rw [mul_zero, sub_zero] at h0
    rw [← h0]
    refine integral_congr_ae ((hM.ae_nonneg le_rfl).mono fun ω hω ↦ ?_)
    dsimp only
    rw [Real.coe_toNNReal _ (hω t_n), ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  let F_seq (n : ℕ) (lam : ℝ) : ℝ := (1 - TauCeti.laplaceTransform (ν_seq n) lam) / h_seq n
  have hF_bern : ∀ n, TauCeti.IsBernsteinFunction (F_seq n) := fun n ↦ by
    let t_n : ℝ≥0 := (h_seq n).toNNReal
    have _ : IsFiniteMeasure (bondDiscMeasure R P t_n 0) :=
      isFiniteMeasure_bondDiscMeasure hM le_rfl t_n
    have _ : IsFiniteMeasure (ν_seq n) := Measure.isFiniteMeasure_map _ _
    have hν1 : (ν_seq n).real univ ≤ 1 := by
      rw [← TauCeti.laplaceTransform_zero, hlap_ν n le_rfl, Real.exp_le_one_iff, neg_nonpos]
      exact bondPhi_nonneg hM hA_c1 hB_c1 hA0 hB0 hmart t_n le_rfl
    exact isBernsteinFunction_one_sub_laplace_div hν1 (hh_pos n)
  have hF_lim : ∀ lam : ℝ, 0 < lam →
      Tendsto (fun n ↦ F_seq n lam) atTop (𝓝 (bondGenF R P lam)) := fun lam hlam ↦ by
    have hd_phi := hasDerivWithinAt_bondPhi_zero hM hstoch hfeller_decay
      hA_c1 hB_c1 hA0 hB0 hmart hlam.le
    have hd_comp : HasDerivWithinAt
        (fun t : ℝ ↦ 1 - Real.exp (-bondPhi R P t.toNNReal lam))
        (bondGenF R P lam) (Ici 0) 0 := by
      have hexp := hd_phi.neg.exp
      dsimp only [Pi.neg_apply] at hexp
      rw [Real.toNNReal_zero, bondPhi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam.le,
        neg_zero, Real.exp_zero] at hexp
      exact (hexp.const_sub 1).congr_deriv (by ring)
    have hsl := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hd_comp.mono Ioi_subset_Ici_self)
    refine (hsl.comp hh_gt0).congr fun n ↦ ?_
    dsimp only [Function.comp_apply, F_seq]
    rw [slope_def_module, sub_zero, Real.toNNReal_zero,
      bondPhi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam.le, neg_zero, Real.exp_zero,
      sub_self, sub_zero, smul_eq_mul, inv_mul_eq_div, hlap_ν n hlam.le]
  have hc_F := continuousOn_bondGenF hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
  have hbern_F : TauCeti.IsBernsteinFunction (bondGenF R P) :=
    TauCeti.isBernsteinFunction_of_tendsto (Eventually.of_forall hF_bern) hF_lim
      (hc_F 0 self_mem_Ici)
  obtain ⟨a_F, b_F, m_nn, _ha_F, hb_F, hm_nn, heq_F⟩ :=
    hbern_F.exists_eqOn_bernsteinLevyKhintchineExponent
  let immM : Measure ℝ := m_nn.map ((↑) : ℝ≥0 → ℝ)
  have himm_def : immM = m_nn.map ((↑) : ℝ≥0 → ℝ) := rfl
  have himm_Iic : immM (Iic 0) = 0 := by
    rw [himm_def, Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Iic]
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Iic 0 = {0} := by
      ext z
      simp only [mem_preimage, mem_Iic, mem_singleton_iff]
      exact ⟨fun h ↦ NNReal.eq (le_antisymm h z.coe_nonneg), fun h ↦ by simp [h]⟩
    rw [hpre, hm_nn.measure_singleton_zero]
  have hrest_imm : immM.restrict (Ioi 0) = immM := by
    refine Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ?_)
    have hcompl : {a : ℝ | a ∉ Ioi 0} = Iic 0 := by
      ext a
      simp
    rw [hcompl]
    exact himm_Iic
  have hsub_imm : IsSubordinatorLevyMeasure immM := by
    refine isSubordinatorLevyMeasure_iff_Ioi.mpr ⟨himm_Iic, ?_⟩
    rw [hrest_imm, himm_def, lintegral_map (by fun_prop) NNReal.continuous_coe.measurable]
    refine (lintegral_congr fun z ↦ ?_).trans_lt hm_nn.integrable_min_one.hasFiniteIntegral
    rw [Real.eNorm_eq_ofReal (le_min zero_le_one z.coe_nonneg)]
  have ha0 : a_F = bondGenF R P 0 := by
    have h0 := heq_F (mem_Ici.mpr le_rfl)
    rw [TauCeti.bernsteinLevyKhintchineExponent_apply, mul_zero, add_zero,
      TauCeti.bernsteinLevyJumpExponent_zero, add_zero] at h0
    exact h0.symm
  refine ⟨b_F, immM, hb_F, hsub_imm, fun lam hlam ↦ ?_⟩
  have hval := heq_F (mem_Ici.mpr hlam)
  rw [TauCeti.bernsteinLevyKhintchineExponent_apply, ha0] at hval
  have hjump : ∫ y in Ioi 0, (1 - Real.exp (-lam * y)) ∂immM =
      TauCeti.bernsteinLevyJumpExponent m_nn lam := by
    rw [hrest_imm, himm_def,
      integral_map NNReal.continuous_coe.measurable.aemeasurable (by fun_prop),
      TauCeti.bernsteinLevyJumpExponent_apply]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only
      rw [← neg_mul])
  rw [hval, hjump, add_assoc]

/-! ### 3. Complete Monotonicity of Second Differences of `bondGenR` -/

/-- For every step `η > 0`, the negative second forward difference
`bondNegDiff2 (bondGenR R P) η` is continuous on `[0, ∞)` and completely monotone on `(0, ∞)`. -/
theorem isContinuousCompletelyMonotoneOnIoi_bondNegDiff2_bondGenR
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hM : IsNonnegCadlagMarkovFamily ℱ P R)
    (hstoch : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun t : ℝ≥0 ↦ (P x) {ω : Ω | ε < |R t ω - x|}) (𝓝[>] 0) (𝓝 0))
    (hfeller_decay : ∀ (t : ℝ≥0) ⦃lam : ℝ⦄, 0 < lam →
      Tendsto (fun x : ℝ ↦ ∫ ω, Real.exp (-lam * R t ω) ∂(P x)) atTop (𝓝 0))
    {A B : ℝ → ℝ} (hA_c1 : ContDiffOn ℝ 1 A (Ici 0)) (hB_c1 : ContDiffOn ℝ 1 B (Ici 0))
    (hA0 : A 0 = 0) (hB0 : B 0 = 0)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0, Martingale (discountedBondProcess R A B T) ℱ (P x))
    {η : ℝ} (hη : 0 < η) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (bondNegDiff2 (bondGenR R P) η) := by
  have hc_F := continuousOn_bondGenF hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
  have hc_R := continuousOn_bondGenR hM hstoch hfeller_decay hA_c1 hB_c1 hA0 hB0 hmart
  let h_seq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hh_pos : ∀ n, 0 < h_seq n := fun n ↦ one_div_pos.mpr (Nat.cast_add_one_pos n)
  have hh_gt0 : Tendsto h_seq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hh_pos)
  let G (x lam : ℝ) : ℝ :=
    Real.exp (-(lam * x)) *
      (bondNegDiff2 (bondGenF R P) η lam + x * bondNegDiff2 (bondGenR R P) η lam)
  have hG_cm : ∀ x : ℝ, 0 ≤ x → TauCeti.IsContinuousCompletelyMonotoneOnIoi (G x) :=
    fun x hx ↦ by
      let ν_nx (n : ℕ) : Measure ℝ≥0 :=
        (bondDiscMeasure R P (h_seq n).toNNReal x).map (fun ω ↦ (R (h_seq n).toNNReal ω).toNNReal)
      let w_nx (n : ℕ) (z : ℝ≥0) : ℝ :=
        (Real.exp (2 * η * x) / h_seq n) * (Real.exp (-η * (z : ℝ)) - Real.exp (-η * x)) ^ 2
      let ρ_nx (n : ℕ) : Measure ℝ≥0 :=
        (ν_nx n).withDensity (fun z ↦ ENNReal.ofReal (w_nx n z))
      have hρ_fin : ∀ n, IsFiniteMeasure (ρ_nx n) := fun n ↦ by
        let t_n : ℝ≥0 := (h_seq n).toNNReal
        have _ : IsFiniteMeasure (bondDiscMeasure R P t_n x) :=
          isFiniteMeasure_bondDiscMeasure hM hx t_n
        have _ : IsFiniteMeasure (ν_nx n) := Measure.isFiniteMeasure_map _ _
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        have hle : ∀ z : ℝ≥0, ENNReal.ofReal (w_nx n z) ≤
            ENNReal.ofReal (Real.exp (2 * η * x) / h_seq n) := fun z ↦ by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [w_nx]
          have he1 : 0 < Real.exp (-η * (z : ℝ)) ∧ Real.exp (-η * (z : ℝ)) ≤ 1 :=
            ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith [z.coe_nonneg])⟩
          have he2 : 0 < Real.exp (-η * x) ∧ Real.exp (-η * x) ≤ 1 :=
            ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith)⟩
          have hsq1 : (Real.exp (-η * (z : ℝ)) - Real.exp (-η * x)) ^ 2 ≤ 1 := by
            nlinarith [he1.1, he1.2, he2.1, he2.2]
          exact mul_le_of_le_one_right (div_nonneg (Real.exp_pos _).le (hh_pos n).le) hsq1
        exact (lintegral_mono hle).trans_lt (by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
      have hlap_ρ : ∀ (n : ℕ) {lam : ℝ}, 0 < lam →
          TauCeti.laplaceTransform (ρ_nx n) lam = Real.exp (2 * η * x) *
            ((Real.exp (-bondPhi R P (h_seq n).toNNReal (lam + 2 * η) -
                bondPsi R P (h_seq n).toNNReal (lam + 2 * η) * x) -
              2 * Real.exp (-η * x) * Real.exp (-bondPhi R P (h_seq n).toNNReal (lam + η) -
                bondPsi R P (h_seq n).toNNReal (lam + η) * x) +
              Real.exp (-2 * η * x) * Real.exp (-bondPhi R P (h_seq n).toNNReal lam -
                bondPsi R P (h_seq n).toNNReal lam * x)) / h_seq n) := fun n lam hlam ↦ by
        let _ := hM.isProbabilityMeasure hx
        let t_n : ℝ≥0 := (h_seq n).toNNReal
        have _ : IsFiniteMeasure (bondDiscMeasure R P t_n x) :=
          isFiniteMeasure_bondDiscMeasure hM hx t_n
        have hw_m : Measurable (fun z : ℝ≥0 ↦ ENNReal.ofReal (w_nx n z)) := by
          dsimp only [w_nx]
          fun_prop
        have hm_to : Measurable (fun ω : Ω ↦ (R t_n ω).toNNReal) :=
          continuous_real_toNNReal.measurable.comp
            (((hM.stronglyAdapted t_n).mono (ℱ.le _)).measurable)
        rw [TauCeti.laplaceTransform_apply]
        dsimp only [ρ_nx]
        rw [integral_withDensity_eq_integral_toReal_smul hw_m
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
          integral_map hm_to.aemeasurable (by
            have hc : Continuous (fun z : ℝ≥0 ↦
                (ENNReal.ofReal (w_nx n z)).toReal * Real.exp (-(lam * (z : ℝ)))) := by
              have hceq : ∀ z : ℝ≥0, (ENNReal.ofReal (w_nx n z)).toReal = w_nx n z :=
                fun z ↦ ENNReal.toReal_ofReal (by
                  dsimp only [w_nx]
                  positivity)
              simp_rw [hceq]
              dsimp only [w_nx]
              fun_prop
            exact hc.aestronglyMeasurable),
          integral_bondDiscMeasure hM hx t_n]
        have hadp_I := (MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous
          hM.stronglyAdapted
          (fun ω ↦ (hM.isCadlag ω).isRightContinuous)).stronglyAdapted_timeIntegral
        have hint_v : ∀ v : ℝ, 0 ≤ v → Integrable
            (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..(t_n : ℝ), R s.toNNReal ω) - v * R t_n ω))
            (P x) := fun v hv ↦
          Integrable.of_bound
            (Real.continuous_exp.comp_stronglyMeasurable
              (((hadp_I t_n).mono (ℱ.le _)).neg.sub
                (((hM.stronglyAdapted t_n).mono (ℱ.le _)).const_mul v))).aestronglyMeasurable
            1 ((hM.ae_nonneg hx).mono fun ω hω ↦ by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
              have hI := intervalIntegral.integral_nonneg (μ := volume) t_n.coe_nonneg
                fun s _ ↦ hω s.toNNReal
              linarith [mul_nonneg hv (hω t_n)])
        have hae_exp : (fun ω ↦ Real.exp (-(∫ s in (0 : ℝ)..(t_n : ℝ), R s.toNNReal ω)) *
            ((ENNReal.ofReal (w_nx n (R t_n ω).toNNReal)).toReal •
              Real.exp (-(lam * ((R t_n ω).toNNReal : ℝ))))) =ᵐ[P x]
            fun ω ↦ (Real.exp (2 * η * x) / h_seq n) *
              ((Real.exp (-(∫ s in (0 : ℝ)..(t_n : ℝ), R s.toNNReal ω) - (lam + 2 * η) * R t_n ω) -
                2 * Real.exp (-η * x) *
                  Real.exp (-(∫ s in (0 : ℝ)..(t_n : ℝ), R s.toNNReal ω) - (lam + η) * R t_n ω)) +
                Real.exp (-2 * η * x) *
                  Real.exp (-(∫ s in (0 : ℝ)..(t_n : ℝ), R s.toNNReal ω) - lam * R t_n ω)) :=
          (hM.ae_nonneg hx).mono fun ω hω ↦ by
            dsimp only [w_nx]
            rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity), Real.coe_toNNReal _ (hω t_n)]
            have hexp_sq : (Real.exp (-η * R t_n ω) - Real.exp (-η * x)) ^ 2 =
                Real.exp (-2 * η * R t_n ω) - 2 * Real.exp (-η * x) * Real.exp (-η * R t_n ω) +
                  Real.exp (-2 * η * x) := by
              have hsq1 : Real.exp (-η * R t_n ω) ^ 2 = Real.exp (-2 * η * R t_n ω) := by
                rw [sq, ← Real.exp_add]
                exact congrArg Real.exp (by ring)
              have hsq2 : Real.exp (-η * x) ^ 2 = Real.exp (-2 * η * x) := by
                rw [sq, ← Real.exp_add]
                exact congrArg Real.exp (by ring)
              linear_combination hsq1 + hsq2
            rw [hexp_sq]
            have hm1 : Real.exp (-(∫ s in (0 : ℝ)..(t_n : ℝ), R s.toNNReal ω)) *
                Real.exp (-2 * η * R t_n ω) * Real.exp (-(lam * R t_n ω)) =
                Real.exp (-(∫ s in (0 : ℝ)..(t_n : ℝ), R s.toNNReal ω) -
                  (lam + 2 * η) * R t_n ω) := by
              rw [← Real.exp_add, ← Real.exp_add]
              exact congrArg Real.exp (by ring)
            have hm2 : Real.exp (-(∫ s in (0 : ℝ)..(t_n : ℝ), R s.toNNReal ω)) *
                Real.exp (-η * R t_n ω) * Real.exp (-(lam * R t_n ω)) =
                Real.exp (-(∫ s in (0 : ℝ)..(t_n : ℝ), R s.toNNReal ω) -
                  (lam + η) * R t_n ω) := by
              rw [← Real.exp_add, ← Real.exp_add]
              exact congrArg Real.exp (by ring)
            have hm3 : Real.exp (-(∫ s in (0 : ℝ)..(t_n : ℝ), R s.toNNReal ω)) *
                Real.exp (-(lam * R t_n ω)) =
                Real.exp (-(∫ s in (0 : ℝ)..(t_n : ℝ), R s.toNNReal ω) - lam * R t_n ω) := by
              rw [← Real.exp_add]
              exact congrArg Real.exp (by ring)
            linear_combination (Real.exp (2 * η * x) / h_seq n) * hm1 -
              (Real.exp (2 * η * x) / h_seq n) * 2 * Real.exp (-η * x) * hm2 +
              (Real.exp (2 * η * x) / h_seq n) * Real.exp (-2 * η * x) * hm3
        have hi2 := hint_v (lam + 2 * η) (by positivity)
        have hi1 : Integrable (fun ω ↦ 2 * Real.exp (-η * x) *
            Real.exp (-(∫ s in (0 : ℝ)..(t_n : ℝ), R s.toNNReal ω) - (lam + η) * R t_n ω)) (P x) :=
          (hint_v (lam + η) (by positivity)).const_mul _
        have hi0 : Integrable (fun ω ↦ Real.exp (-2 * η * x) *
            Real.exp (-(∫ s in (0 : ℝ)..(t_n : ℝ), R s.toNNReal ω) - lam * R t_n ω)) (P x) :=
          (hint_v lam hlam.le).const_mul _
        have hisub : Integrable (fun ω ↦
            Real.exp (-(∫ s in (0 : ℝ)..(t_n : ℝ), R s.toNNReal ω) - (lam + 2 * η) * R t_n ω) -
              2 * Real.exp (-η * x) *
                Real.exp (-(∫ s in (0 : ℝ)..(t_n : ℝ), R s.toNNReal ω) - (lam + η) * R t_n ω))
            (P x) := hi2.sub hi1
        rw [integral_congr_ae hae_exp, integral_const_mul, integral_add hisub hi0,
          integral_sub hi2 hi1, integral_const_mul, integral_const_mul,
          integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart hx t_n (by positivity),
          integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart hx t_n (by positivity),
          integral_exp_disc_eq_bond hM hA_c1 hB_c1 hA0 hB0 hmart hx t_n hlam.le]
        ring
      have hlim_G : ∀ lam : ℝ, 0 < lam →
          Tendsto (fun n ↦ TauCeti.laplaceTransform (ρ_nx n) lam) atTop (𝓝 (G x lam)) :=
        fun lam hlam ↦ by
          have hd_term : ∀ v : ℝ, 0 < v → HasDerivWithinAt
              (fun t : ℝ ↦ Real.exp (-bondPhi R P t.toNNReal v - bondPsi R P t.toNNReal v * x))
              (-(bondGenF R P v + bondGenR R P v * x) * Real.exp (-v * x)) (Ici 0) 0 :=
            fun v hv ↦ by
              have hp1 := hasDerivWithinAt_bondPhi_zero hM hstoch hfeller_decay
                hA_c1 hB_c1 hA0 hB0 hmart hv.le
              have hp2 := hasDerivWithinAt_bondPsi_zero hM hstoch hfeller_decay
                hA_c1 hB_c1 hA0 hB0 hmart hv.le
              have hexp := (hp1.neg.sub (hp2.mul_const x)).exp
              dsimp only [Pi.sub_apply, Pi.neg_apply] at hexp
              rw [Real.toNNReal_zero, bondPhi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hv.le,
                bondPsi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hv.le, neg_zero, zero_sub, ← neg_mul]
                at hexp
              exact hexp.congr_deriv (by ring)
          let H_t (t : ℝ) : ℝ :=
            Real.exp (-bondPhi R P t.toNNReal (lam + 2 * η) -
                bondPsi R P t.toNNReal (lam + 2 * η) * x) -
              2 * Real.exp (-η * x) * Real.exp (-bondPhi R P t.toNNReal (lam + η) -
                bondPsi R P t.toNNReal (lam + η) * x) +
              Real.exp (-2 * η * x) * Real.exp (-bondPhi R P t.toNNReal lam -
                bondPsi R P t.toNNReal lam * x)
          have hH0 : H_t 0 = 0 := by
            dsimp only [H_t]
            rw [Real.toNNReal_zero,
              bondPhi_zero hM hA_c1 hB_c1 hA0 hB0 hmart (by positivity),
              bondPsi_zero hM hA_c1 hB_c1 hA0 hB0 hmart (by positivity),
              bondPhi_zero hM hA_c1 hB_c1 hA0 hB0 hmart (by positivity),
              bondPsi_zero hM hA_c1 hB_c1 hA0 hB0 hmart (by positivity),
              bondPhi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam.le,
              bondPsi_zero hM hA_c1 hB_c1 hA0 hB0 hmart hlam.le, neg_zero]
            have he1 : Real.exp (-η * x) * Real.exp (0 - (lam + η) * x) =
                Real.exp (0 - (lam + 2 * η) * x) := by
              rw [← Real.exp_add]
              exact congrArg Real.exp (by ring)
            have he2 : Real.exp (-2 * η * x) * Real.exp (0 - lam * x) =
                Real.exp (0 - (lam + 2 * η) * x) := by
              rw [← Real.exp_add]
              exact congrArg Real.exp (by ring)
            linear_combination -2 * he1 + he2
          have hd_H : HasDerivWithinAt (fun t : ℝ ↦ Real.exp (2 * η * x) * H_t t)
              (G x lam) (Ici 0) 0 := by
            have hd2 := hd_term (lam + 2 * η) (by positivity)
            have hd1 := (hd_term (lam + η) (by positivity)).const_mul (2 * Real.exp (-η * x))
            have hd0 := (hd_term lam hlam).const_mul (Real.exp (-2 * η * x))
            have hd_all := ((hd2.sub hd1).add hd0).const_mul (Real.exp (2 * η * x))
            refine (hd_all.congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
            dsimp only [G, bondNegDiff2]
            have hc2 : Real.exp (2 * η * x) * Real.exp (-(lam + 2 * η) * x) =
                Real.exp (-(lam * x)) := by
              rw [← Real.exp_add]
              exact congrArg Real.exp (by ring)
            have hc1 : Real.exp (2 * η * x) * Real.exp (-η * x) * Real.exp (-(lam + η) * x) =
                Real.exp (-(lam * x)) := by
              rw [← Real.exp_add, ← Real.exp_add]
              exact congrArg Real.exp (by ring)
            have hc0 : Real.exp (2 * η * x) * Real.exp (-2 * η * x) * Real.exp (-lam * x) =
                Real.exp (-(lam * x)) := by
              rw [← Real.exp_add, ← Real.exp_add]
              exact congrArg Real.exp (by ring)
            linear_combination
              (-(bondGenF R P (lam + 2 * η) + bondGenR R P (lam + 2 * η) * x)) * hc2 +
              2 * (bondGenF R P (lam + η) + bondGenR R P (lam + η) * x) * hc1 -
              (bondGenF R P lam + bondGenR R P lam * x) * hc0
          have hsl := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
            (hd_H.mono Ioi_subset_Ici_self)
          refine (hsl.comp hh_gt0).congr fun n ↦ ?_
          dsimp only [Function.comp_apply]
          rw [slope_def_module, sub_zero, hH0, mul_zero, sub_zero, smul_eq_mul,
            inv_mul_eq_div, mul_div_assoc, ← hlap_ρ n hlam]
      have hG_c0 : ContinuousWithinAt (G x) (Ici 0) 0 := by
        have hc_G : ContinuousOn (G x) (Ici 0) :=
          (Real.continuous_exp.comp
            ((continuous_id.mul continuous_const).neg)).continuousOn.mul
            ((continuousOn_bondNegDiff2 hc_F hη.le).add
              (continuousOn_const.mul (continuousOn_bondNegDiff2 hc_R hη.le)))
        exact hc_G 0 self_mem_Ici
      exact TauCeti.isContinuousCompletelyMonotoneOnIoi_of_tendsto
        (Eventually.of_forall fun n ↦
          let _ := hρ_fin n
          (TauCeti.isContinuousCompletelyMonotoneOnIoi_laplaceTransform
            (ρ_nx n)).isCompletelyMonotoneOnIoi)
        hlim_G hG_c0
  let σ (x : ℝ) : Measure ℝ≥0 := TauCeti.bernsteinMeasure (G x)
  have hsupp : ∀ {x : ℝ} (hx : 0 < x), σ x (Iio ⟨x, hx.le⟩) = 0 := fun {x} hx ↦ by
    have hε_null : ∀ {ε : ℝ} (hε : 0 < ε) (hεx : ε < x),
        σ x (Iio ⟨x - ε, (sub_pos.mpr hεx).le⟩) = 0 := fun {ε} hε hεx ↦ by
      let c_ε : ℝ≥0 := ⟨ε, hε.le⟩
      let c_sub : ℝ≥0 := ⟨x - ε, (sub_pos.mpr hεx).le⟩
      let c_x : ℝ≥0 := ⟨x, hx.le⟩
      let f₁ (lam : ℝ) : ℝ := (c_ε : ℝ) * G x lam
      let f₂_0 (lam : ℝ) : ℝ := Real.exp (-(lam * (c_x : ℝ))) * G 0 lam
      let f₂ (lam : ℝ) : ℝ := (c_sub : ℝ) * f₂_0 lam
      let f₃_0 (lam : ℝ) : ℝ := Real.exp (-(lam * (c_sub : ℝ))) * G ε lam
      let f₃ (lam : ℝ) : ℝ := (c_x : ℝ) * f₃_0 lam
      have hf₁_cm : TauCeti.IsContinuousCompletelyMonotoneOnIoi f₁ :=
        ((TauCeti.representsLaplace_bernsteinMeasure
          (hG_cm x hx.le)).smul c_ε).isContinuousCompletelyMonotoneOnIoi
      have hf₂_0_cm : TauCeti.IsContinuousCompletelyMonotoneOnIoi f₂_0 :=
        ((TauCeti.representsLaplace_bernsteinMeasure
          (hG_cm 0 le_rfl)).exp_neg_mul_mul c_x).isContinuousCompletelyMonotoneOnIoi
      have hf₂_cm : TauCeti.IsContinuousCompletelyMonotoneOnIoi f₂ :=
        ((TauCeti.representsLaplace_bernsteinMeasure
          hf₂_0_cm).smul c_sub).isContinuousCompletelyMonotoneOnIoi
      have hf_eq : f₁ + f₂ = f₃ := by
        funext lam
        have hc_ε : (c_ε : ℝ) = ε := rfl
        have hc_sub : (c_sub : ℝ) = x - ε := rfl
        have hc_x : (c_x : ℝ) = x := rfl
        dsimp only [Pi.add_apply, f₁, f₂, f₂_0, f₃, f₃_0, G]
        rw [hc_ε, hc_sub, hc_x, mul_zero, neg_zero, Real.exp_zero, one_mul, zero_mul, add_zero]
        have hexp_add : Real.exp (-(lam * (x - ε))) * Real.exp (-(lam * ε)) =
            Real.exp (-(lam * x)) := by
          rw [← Real.exp_add]
          exact congrArg Real.exp (by ring)
        linear_combination -x * (bondNegDiff2 (bondGenF R P) η lam +
          ε * bondNegDiff2 (bondGenR R P) η lam) * hexp_add
      have hbm := congrArg TauCeti.bernsteinMeasure hf_eq
      rw [TauCeti.bernsteinMeasure_add hf₁_cm hf₂_cm,
        TauCeti.bernsteinMeasure_const_mul c_ε,
        TauCeti.bernsteinMeasure_const_mul c_sub,
        TauCeti.bernsteinMeasure_exp_neg_mul_mul (hG_cm 0 le_rfl) c_x,
        TauCeti.bernsteinMeasure_const_mul c_x,
        TauCeti.bernsteinMeasure_exp_neg_mul_mul (hG_cm ε hε.le) c_sub] at hbm
      have heval := congrArg (fun μ : Measure ℝ≥0 ↦ μ (Iio c_sub)) hbm
      rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, _root_.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul,
        Measure.map_apply (f := fun z : ℝ≥0 ↦ z + c_sub) (by fun_prop) measurableSet_Iio]
        at heval
      have hpre_empty : (fun z : ℝ≥0 ↦ z + c_sub) ⁻¹' Iio c_sub = ∅ := by
        ext z
        simp
      rw [hpre_empty, measure_empty, mul_zero] at heval
      have h1_zero : (c_ε : ℝ≥0∞) * σ x (Iio c_sub) = 0 :=
        nonpos_iff_eq_zero.mp ((le_self_add).trans_eq heval)
      have hcε_ne : (c_ε : ℝ≥0∞) ≠ 0 :=
        ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp hε.ne')
      exact (mul_eq_zero.mp h1_zero).resolve_left hcε_ne
    let ε_k (k : ℕ) : ℝ := x / ((k : ℝ) + 2)
    have hεk_pos : ∀ k, 0 < ε_k k := fun k ↦ div_pos hx (by positivity)
    have hεk_lt : ∀ k, ε_k k < x :=
      fun k ↦ div_lt_self hx (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hcov : Iio (⟨x, hx.le⟩ : ℝ≥0) ⊆
        ⋃ k : ℕ, Iio (⟨x - ε_k k, (sub_pos.mpr (hεk_lt k)).le⟩ : ℝ≥0) := fun z hz ↦ by
      have hz_lt : (z : ℝ) < x := NNReal.coe_lt_coe.mpr hz
      obtain ⟨k, hk⟩ := exists_nat_gt (x / (x - (z : ℝ)))
      refine mem_iUnion.mpr ⟨k, ?_⟩
      rw [mem_Iio]
      change (z : ℝ) < x - ε_k k
      have hpos_d : 0 < x - (z : ℝ) := sub_pos.mpr hz_lt
      have hk2 : x / (x - (z : ℝ)) < (k : ℝ) + 2 := by linarith
      have hdiv : ε_k k < x - (z : ℝ) := by
        dsimp only [ε_k]
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ hpos_d).mp hk2
        linarith
      linarith
    exact measure_mono_null hcov (measure_iUnion_null fun k ↦ hε_null (hεk_pos k) (hεk_lt k))
  let x_n (n : ℕ) : ℝ := (n : ℝ) + 1
  have hxn_pos : ∀ n, 0 < x_n n := fun n ↦ Nat.cast_add_one_pos n
  let inv_n (n : ℕ) : ℝ≥0 := ⟨(x_n n)⁻¹, by positivity⟩
  let c_seq (n : ℕ) : ℝ≥0 := ⟨x_n n, (hxn_pos n).le⟩
  let τ_n (n : ℕ) : Measure ℝ≥0 :=
    (inv_n n : ℝ≥0∞) • (σ (x_n n)).map (fun z : ℝ≥0 ↦ z - c_seq n)
  have hτ_fin : ∀ n, IsFiniteMeasure (τ_n n) := fun n ↦ by
    have _ : IsFiniteMeasure ((σ (x_n n)).map (fun z : ℝ≥0 ↦ z - c_seq n)) :=
      Measure.isFiniteMeasure_map _ _
    refine ⟨?_⟩
    rw [_root_.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  have hlap_τ : ∀ (n : ℕ) {lam : ℝ}, 0 < lam →
      TauCeti.laplaceTransform (τ_n n) lam =
        bondNegDiff2 (bondGenF R P) η lam / x_n n + bondNegDiff2 (bondGenR R P) η lam :=
    fun n lam hlam ↦ by
      let c_n : ℝ≥0 := c_seq n
      have hc_coe : (c_n : ℝ) = x_n n := rfl
      have hinv_coe : (inv_n n : ℝ) = (x_n n)⁻¹ := rfl
      have hm_sub : Measurable (fun z : ℝ≥0 ↦ z - c_n) :=
        (continuous_id.sub continuous_const).measurable
      have hae_ge : ∀ᵐ z ∂(σ (x_n n)), c_n ≤ z := by
        rw [ae_iff]
        have hc : {z : ℝ≥0 | ¬ c_n ≤ z} = Iio c_n := by
          ext z
          simp
        rw [hc]
        exact hsupp (hxn_pos n)
      have hmul_exp : Real.exp (-(lam * x_n n)) *
          ∫ z : ℝ≥0, Real.exp (-(lam * (((z - c_n : ℝ≥0) : ℝ)))) ∂(σ (x_n n)) =
          G (x_n n) lam := by
        rw [← integral_const_mul,
          ← TauCeti.laplaceTransform_bernsteinMeasure (hG_cm (x_n n) (hxn_pos n).le) hlam.le,
          TauCeti.laplaceTransform_apply]
        refine integral_congr_ae (hae_ge.mono fun z hz ↦ ?_)
        dsimp only
        rw [NNReal.coe_sub hz, hc_coe, ← Real.exp_add]
        exact congrArg Real.exp (by ring)
      dsimp only [G] at hmul_exp
      have hcan := mul_left_cancel₀ (Real.exp_pos (-(lam * x_n n))).ne' hmul_exp
      have hτ_def : τ_n n = (inv_n n : ℝ≥0∞) • (σ (x_n n)).map (fun z : ℝ≥0 ↦ z - c_n) := rfl
      rw [hτ_def, TauCeti.laplaceTransform_smul_measure, ENNReal.coe_toReal, hinv_coe,
        TauCeti.laplaceTransform_apply,
        integral_map hm_sub.aemeasurable (by fun_prop),
        hcan]
      have hne : x_n n ≠ 0 := (hxn_pos n).ne'
      field_simp [hne]
  have hlim_R : ∀ lam : ℝ, 0 < lam →
      Tendsto (fun n ↦ TauCeti.laplaceTransform (τ_n n) lam) atTop
        (𝓝 (bondNegDiff2 (bondGenR R P) η lam)) := fun lam hlam ↦ by
    have hdiv0 : Tendsto (fun n : ℕ ↦ bondNegDiff2 (bondGenF R P) η lam * (1 / ((n : ℝ) + 1)))
        atTop (𝓝 (bondNegDiff2 (bondGenF R P) η lam * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
    rw [mul_zero] at hdiv0
    have hsum := hdiv0.add (tendsto_const_nhds (x := bondNegDiff2 (bondGenR R P) η lam))
    rw [zero_add] at hsum
    refine hsum.congr fun n ↦ ?_
    rw [hlap_τ n hlam]
    dsimp only [x_n]
    ring
  exact TauCeti.isContinuousCompletelyMonotoneOnIoi_of_tendsto
    (Eventually.of_forall fun n ↦
      let _ := hτ_fin n
      (TauCeti.isContinuousCompletelyMonotoneOnIoi_laplaceTransform
        (τ_n n)).isCompletelyMonotoneOnIoi)
    hlim_R ((continuousOn_bondNegDiff2 hc_R hη.le) 0 self_mem_Ici)

end ProbabilityTheory

end
