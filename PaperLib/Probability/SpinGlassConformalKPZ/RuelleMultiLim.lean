module

public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleMultiTail

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Vector-Leaf Ruelle Cascade Laplace and Log-Ratio Iterated Limits

Generalizes `ruelle_laplace_iteratedLim` and `ruelle_log_ratio_iteratedLim` to vector-valued
Gaussian increments `RuelleVecState k B M`, and derives the separated `(∏ 2 cosh) * exp`
log-ratio `IteratedLim k` identity needed for mixed `p`-spin Guerra interpolation.
-/

@[expose] public section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Limiting Laplace transform along `IteratedLim k` -/

section VecLaplaceLimit

private lemma paretoWeight_rpow_eq_vec (α γ : ℝ) {B : ℕ} (hB : 1 ≤ B) {u : ℝ} (hu : 0 < u) :
    paretoWeight α B u ^ γ = paretoWeight (α / γ) B u := by
  have hBp : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  simp only [paretoWeight_def]
  rw [← Real.rpow_mul (mul_pos hBp hu).le]
  congr 1
  rw [div_div_eq_mul_div]
  ring

private lemma topWeight_succ_pos_and_lt_vec {k : ℕ} {m : Fin (k + 1) → ℝ}
    (hm : StrictRuelleWeights m) :
    0 < m 0 / topWeight k (fun r ↦ m r.succ) ∧
      m 0 / topWeight k (fun r ↦ m r.succ) < 1 := by
  have hm0 : 0 < m 0 := (hm.1 0).1
  have hm_top : m 0 < topWeight k (fun r ↦ m r.succ) := by
    cases k with
    | zero => rw [topWeight_zero]; exact (hm.1 0).2
    | succ k' => exact hm.2 (Fin.succ_pos 0)
  have htop_pos : 0 < topWeight k (fun r ↦ m r.succ) := lt_trans hm0 hm_top
  exact ⟨div_pos hm0 htop_pos, (div_lt_one htop_pos).mpr hm_top⟩

private lemma ruelleVec_outer_integrable {k M : ℕ} (m : Fin (k + 1) → ℝ)
    (a : Fin (k + 1) → Fin M → ℝ) {G : (Fin M → ℝ) → ℝ} {A' : ℝ} {C : Fin M → ℝ}
    (hm : StrictRuelleWeights m)
    (hG_φ : AdmissibleVecLeaf
      (cascadeVecExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G) A' C)
    (x : Fin M → ℝ) {t : ℝ} (ht : 0 < t) (b₀ : ℕ) (hb₀ : 1 ≤ b₀) :
    Integrable (fun p : ℝ × (Fin M → ℝ) ↦
      Real.exp (-(t * paretoWeight (m 0) b₀ p.1 *
        cascadeVecExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G
          (fun j ↦ x j + a 0 j * p.2 j)) ^
        topWeight k (fun r ↦ m r.succ) * ruelleTau k (fun r ↦ m r.succ)))
      (unitIntervalMeasure.prod (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1)) := by
  let m' : Fin k → ℝ := fun r ↦ m r.succ
  let a' : Fin k → Fin M → ℝ := fun r ↦ a r.succ
  have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
  set γ : ℝ := topWeight k m'
  set τ' : ℝ := ruelleTau k m'
  have hτ'_pos : 0 < τ' := ruelleTau_pos hm'
  have hmeas : Measurable (fun p : ℝ × (Fin M → ℝ) ↦
      Real.exp (-(t * paretoWeight (m 0) b₀ p.1 *
        cascadeVecExp m' a' G (fun j ↦ x j + a 0 j * p.2 j)) ^ γ * τ')) := by
    have hw : Measurable (fun p : ℝ × (Fin M → ℝ) ↦ paretoWeight (m 0) b₀ p.1) :=
      (measurable_const.mul measurable_fst).pow_const (-1 / m 0)
    have hshift : Measurable (fun p : ℝ × (Fin M → ℝ) ↦ fun j : Fin M ↦ x j + a 0 j * p.2 j) :=
      measurable_pi_iff.mpr fun j ↦
        measurable_const.add (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))
    have hz : Measurable (fun p : ℝ × (Fin M → ℝ) ↦
        cascadeVecExp m' a' G (fun j ↦ x j + a 0 j * p.2 j)) :=
      hG_φ.1.measurable.comp hshift
    exact Real.measurable_exp.comp
      (((((measurable_const.mul hw).mul hz).pow_const γ).neg).mul measurable_const)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  have h1 : ∀ᵐ p ∂(unitIntervalMeasure.prod (Measure.pi fun _ : Fin M ↦ gaussianReal 0 1)),
      p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [h1] with p hp
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have hw := paretoWeight_pos (α := m 0) hb₀ hp.1
  have hφ := admissibleVecLeaf_pos hG_φ (fun j ↦ x j + a 0 j * p.2 j)
  have hnn : 0 ≤ (t * paretoWeight (m 0) b₀ p.1 *
      cascadeVecExp m' a' G (fun j ↦ x j + a 0 j * p.2 j)) ^ γ * τ' :=
    mul_nonneg (Real.rpow_nonneg (mul_nonneg (mul_nonneg ht.le hw.le) hφ.le) _) hτ'_pos.le
  rw [neg_mul]
  linarith

private lemma ruelleVec_laplace_outer_step {k M : ℕ} (m : Fin (k + 1) → ℝ)
    (a : Fin (k + 1) → Fin M → ℝ) {G : (Fin M → ℝ) → ℝ} {A' : ℝ} {C : Fin M → ℝ}
    (hm : StrictRuelleWeights m)
    (hG_φ : AdmissibleVecLeaf
      (cascadeVecExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G) A' C)
    (x : Fin M → ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun b₀ : ℕ ↦
      (∫ u : ℝ, (∫ z : Fin M → ℝ,
        Real.exp (-(t * paretoWeight (m 0) b₀ u *
          cascadeVecExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G
            (fun j ↦ x j + a 0 j * z j)) ^
          topWeight k (fun r ↦ m r.succ) * ruelleTau k (fun r ↦ m r.succ))
        ∂(Measure.pi fun _ : Fin M ↦ gaussianReal 0 1)) ∂unitIntervalMeasure) ^ b₀)
      atTop (𝓝 (Real.exp (-(t * cascadeVecExp m a G x) ^ topWeight (k + 1) m *
        ruelleTau (k + 1) m))) := by
  let γM : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
  let m' : Fin k → ℝ := fun r ↦ m r.succ
  let a' : Fin k → Fin M → ℝ := fun r ↦ a r.succ
  have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
  have hm0 : 0 < m 0 := (hm.1 0).1
  set γ : ℝ := topWeight k m'
  have hγ_pos : 0 < γ := topWeight_pos hm'
  set τ' : ℝ := ruelleTau k m'
  have hτ'_pos : 0 < τ' := ruelleTau_pos hm'
  set α : ℝ := m 0 / γ
  obtain ⟨hα0, hα1⟩ := topWeight_succ_pos_and_lt_vec hm
  let φ := cascadeVecExp m' a' G
  let I_fn : ℕ → ℝ := fun b₀ ↦
    ∫ u : ℝ, (∫ z : Fin M → ℝ,
      Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (fun j ↦ x j + a 0 j * z j)) ^ γ * τ')
      ∂γM) ∂unitIntervalMeasure
  let W : (Fin M → ℝ) → ℝ := fun z ↦ (t * φ (fun j ↦ x j + a 0 j * z j)) ^ γ * τ'
  have hW_pos (z : Fin M → ℝ) : 0 < W z :=
    mul_pos (Real.rpow_pos_of_pos
      (mul_pos ht (admissibleVecLeaf_pos hG_φ (fun j ↦ x j + a 0 j * z j))) _) hτ'_pos
  have hW_rpow (z : Fin M → ℝ) :
      W z ^ α = t ^ m 0 * τ' ^ α * φ (fun j ↦ x j + a 0 j * z j) ^ m 0 := by
    have hφ := admissibleVecLeaf_pos hG_φ (fun j ↦ x j + a 0 j * z j)
    dsimp only [W]
    rw [Real.mul_rpow (Real.rpow_nonneg (mul_pos ht hφ).le _) hτ'_pos.le,
      ← Real.rpow_mul (mul_pos ht hφ).le, Real.mul_rpow ht.le hφ.le]
    have hγα : γ * α = m 0 := by dsimp only [α]; field_simp [hγ_pos.ne']
    rw [hγα]; ring
  have hW_dom : Integrable (fun z : Fin M → ℝ ↦ Real.Gamma (1 - α) * W z ^ α) γM := by
    have hφ_int : Integrable (fun z : Fin M → ℝ ↦ φ (fun j ↦ x j + a 0 j * z j) ^ m 0) γM := by
      have hc : Continuous (fun z : Fin M → ℝ ↦ φ (fun j ↦ x j + a 0 j * z j) ^ m 0) :=
        (hG_φ.1.comp (continuous_pi fun j ↦ continuous_const.add
          (continuous_const.mul (continuous_apply j)))).rpow_const
          fun z ↦ Or.inl (admissibleVecLeaf_pos hG_φ (fun j ↦ x j + a 0 j * z j)).ne'
      refine ((integrable_exp_sum_abs_gaussianPi (fun j ↦ m 0 * C j * |a 0 j|)).const_mul
        (Real.exp (m 0 * A' + ∑ j : Fin M, (m 0 * C j) * |x j|))).mono'
        hc.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      have hφz := admissibleVecLeaf_pos hG_φ (fun j ↦ x j + a 0 j * z j)
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hφz _)]
      have h1 := Real.rpow_le_rpow hφz.le
        (hG_φ.2.2 (fun j ↦ x j + a 0 j * z j)).2 hm0.le
      rw [← Real.exp_mul] at h1
      have htri (j : Fin M) : |x j + a 0 j * z j| ≤ |x j| + |a 0 j| * |z j| :=
        (abs_add_le _ _).trans (by rw [abs_mul])
      have hex : (A' + ∑ j : Fin M, C j * |x j + a 0 j * z j|) * m 0 ≤
          (m 0 * A' + ∑ j : Fin M, (m 0 * C j) * |x j|) +
            ∑ j : Fin M, (m 0 * C j * |a 0 j|) * |z j| := by
        have hsum : ∑ j : Fin M, C j * |x j + a 0 j * z j| ≤
            (∑ j : Fin M, C j * |x j|) + ∑ j : Fin M, C j * (|a 0 j| * |z j|) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (htri j) (hG_φ.2.1 j)
        have hmul := mul_le_mul_of_nonneg_left hsum hm0.le
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum] at hmul
        have hrew0 : (A' + ∑ j : Fin M, C j * |x j + a 0 j * z j|) * m 0 =
            m 0 * A' + ∑ j : Fin M, m 0 * (C j * |x j + a 0 j * z j|) := by
          rw [add_mul, mul_comm A' (m 0), mul_comm _ (m 0), Finset.mul_sum]
        have hrew1 : ∑ j : Fin M, m 0 * (C j * |x j|) =
            ∑ j : Fin M, (m 0 * C j) * |x j| :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        have hrew2 : ∑ j : Fin M, m 0 * (C j * (|a 0 j| * |z j|)) =
            ∑ j : Fin M, (m 0 * C j * |a 0 j|) * |z j| :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        linarith
      exact h1.trans ((Real.exp_le_exp.mpr hex).trans_eq (Real.exp_add _ _))
    have heq : (fun z : Fin M → ℝ ↦ Real.Gamma (1 - α) * W z ^ α) =
        fun z ↦ (Real.Gamma (1 - α) * t ^ m 0 * τ' ^ α) *
          φ (fun j ↦ x j + a 0 j * z j) ^ m 0 := by
      ext z; rw [hW_rpow]; ring
    rw [heq]
    exact hφ_int.const_mul _
  have hF_int (b₀ : ℕ) (hb₀ : 1 ≤ b₀) :=
    ruelleVec_outer_integrable m a hm hG_φ x ht b₀ hb₀
  have h_sub_u (b₀ : ℕ) (hb₀ : 1 ≤ b₀) (z : Fin M → ℝ) :
      (1 - ∫ u : ℝ,
        Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (fun j ↦ x j + a 0 j * z j)) ^ γ * τ')
        ∂unitIntervalMeasure) =
        ∫ u in Set.Ioo (0 : ℝ) 1, (1 - Real.exp (-W z * paretoWeight α b₀ u)) := by
    have hz_meas : Measurable (fun u : ℝ ↦
        Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (fun j ↦ x j + a 0 j * z j)) ^ γ * τ')) := by
      have hw : Measurable (fun u : ℝ ↦ paretoWeight (m 0) b₀ u) :=
        (measurable_const.mul measurable_id).pow_const (-1 / m 0)
      exact Real.measurable_exp.comp
        (((((measurable_const.mul hw).mul measurable_const).pow_const γ).neg).mul
          measurable_const)
    have hz_int : Integrable (fun u : ℝ ↦
        Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (fun j ↦ x j + a 0 j * z j)) ^ γ * τ'))
        unitIntervalMeasure := by
      refine Integrable.of_bound hz_meas.aestronglyMeasurable 1
        (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have hw := paretoWeight_pos (α := m 0) hb₀ hu.1
      have hφ := admissibleVecLeaf_pos hG_φ (fun j ↦ x j + a 0 j * z j)
      have hnn : 0 ≤ (t * paretoWeight (m 0) b₀ u * φ (fun j ↦ x j + a 0 j * z j)) ^ γ * τ' :=
        mul_nonneg (Real.rpow_nonneg (mul_nonneg (mul_nonneg ht.le hw.le) hφ.le) _) hτ'_pos.le
      rw [neg_mul]
      linarith
    have hsub_eq : 1 - ∫ u : ℝ,
        Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (fun j ↦ x j + a 0 j * z j)) ^ γ * τ')
        ∂unitIntervalMeasure =
        ∫ u : ℝ, (1 - Real.exp (-(t * paretoWeight (m 0) b₀ u *
          φ (fun j ↦ x j + a 0 j * z j)) ^ γ * τ'))
        ∂unitIntervalMeasure := by
      rw [integral_sub (integrable_const (1 : ℝ)) hz_int, integral_const, probReal_univ, one_smul]
    rw [hsub_eq]
    simp only [unitIntervalMeasure_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hw := paretoWeight_pos (α := m 0) hb₀ hu.1
    have hφ := admissibleVecLeaf_pos hG_φ (fun j ↦ x j + a 0 j * z j)
    have hmul_eq : (t * paretoWeight (m 0) b₀ u * φ (fun j ↦ x j + a 0 j * z j)) ^ γ * τ' =
        W z * paretoWeight α b₀ u := by
      rw [show t * paretoWeight (m 0) b₀ u * φ (fun j ↦ x j + a 0 j * z j) =
            (t * φ (fun j ↦ x j + a 0 j * z j)) * paretoWeight (m 0) b₀ u by ring,
        Real.mul_rpow (mul_pos ht hφ).le hw.le, paretoWeight_rpow_eq_vec (m 0) γ hb₀ hu.1]
      dsimp only [W, α]; ring
    rw [neg_mul, hmul_eq, ← neg_mul]
  have hF_rew (b₀ : ℕ) (hb₀ : 1 ≤ b₀) :
      (b₀ : ℝ) * (1 - I_fn b₀) =
        ∫ z : Fin M → ℝ, ((b₀ : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
          (1 - Real.exp (-W z * paretoWeight α b₀ u))) ∂γM := by
    have hI_eq : I_fn b₀ =
        ∫ z : Fin M → ℝ, (∫ u : ℝ,
          Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (fun j ↦ x j + a 0 j * z j)) ^ γ * τ')
          ∂unitIntervalMeasure) ∂γM := by
      dsimp only [I_fn]
      rw [← integral_prod _ (hF_int b₀ hb₀), integral_prod_symm _ (hF_int b₀ hb₀)]
    have h1_eq : (1 : ℝ) - I_fn b₀ =
        ∫ z : Fin M → ℝ, (1 - ∫ u : ℝ,
          Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (fun j ↦ x j + a 0 j * z j)) ^ γ * τ')
          ∂unitIntervalMeasure) ∂γM := by
      rw [hI_eq, integral_sub (integrable_const (1 : ℝ)) (hF_int b₀ hb₀).integral_prod_right,
        integral_const, probReal_univ, one_smul]
    have hcm : (b₀ : ℝ) * ∫ z : Fin M → ℝ, (1 - ∫ u : ℝ,
          Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (fun j ↦ x j + a 0 j * z j)) ^ γ * τ')
          ∂unitIntervalMeasure) ∂γM =
        ∫ z : Fin M → ℝ, (b₀ : ℝ) * (1 - ∫ u : ℝ,
          Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (fun j ↦ x j + a 0 j * z j)) ^ γ * τ')
          ∂unitIntervalMeasure) ∂γM :=
      (integral_const_mul (b₀ : ℝ) _).symm
    have hfn_eq : (fun z : Fin M → ℝ ↦ (b₀ : ℝ) * (1 - ∫ u : ℝ,
          Real.exp (-(t * paretoWeight (m 0) b₀ u * φ (fun j ↦ x j + a 0 j * z j)) ^ γ * τ')
          ∂unitIntervalMeasure)) =
        fun z : Fin M → ℝ ↦ (b₀ : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
          (1 - Real.exp (-W z * paretoWeight α b₀ u)) :=
      funext fun z ↦ congrArg ((b₀ : ℝ) * ·) (h_sub_u b₀ hb₀ z)
    rw [h1_eq, hcm, hfn_eq]
  let f_z : ℕ → (Fin M → ℝ) → ℝ := fun n z ↦
    ((n + 1 : ℕ) : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
      (1 - Real.exp (-W z * paretoWeight α (n + 1) u))
  have hf_z_meas (n : ℕ) : AEStronglyMeasurable (f_z n) γM := by
    have h1 := (hF_int (n + 1) (by omega)).integral_prod_right
    have heq : f_z n =ᵐ[γM] fun z ↦
        ((n + 1 : ℕ) : ℝ) * (1 - ∫ u : ℝ,
          Real.exp (-(t * paretoWeight (m 0) (n + 1) u *
            φ (fun j ↦ x j + a 0 j * z j)) ^ γ * τ')
          ∂unitIntervalMeasure) := by
      refine ae_of_all _ fun z ↦ ?_
      dsimp only [f_z]
      rw [h_sub_u (n + 1) (by omega) z]
    exact (((integrable_const (1 : ℝ)).sub h1).const_mul
      ((n + 1 : ℕ) : ℝ)).aestronglyMeasurable.congr heq.symm
  have hf_z_bound (n : ℕ) :
      ∀ᵐ z ∂γM, ‖f_z n z‖ ≤ Real.Gamma (1 - α) * W z ^ α := by
    refine ae_of_all _ fun z ↦ ?_
    have hnn : 0 ≤ f_z n z := by
      refine mul_nonneg (Nat.cast_nonneg _) (setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_)
      have hw := paretoWeight_pos (α := α) (by omega : 1 ≤ n + 1) hu.1
      linarith [Real.exp_le_one_iff.mpr (by nlinarith [hW_pos z] :
        -W z * paretoWeight α (n + 1) u ≤ 0)]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact pareto_zero_moment_le hα0 hα1 (by omega : 1 ≤ n + 1) (hW_pos z).le
  have hf_z_lim : ∀ᵐ z ∂γM,
      Tendsto (fun n : ℕ ↦ f_z n z) atTop (𝓝 (Real.Gamma (1 - α) * W z ^ α)) :=
    ae_of_all _ fun z ↦
      (tendsto_pareto_zero_moment hα0 hα1 (hW_pos z).le).comp (tendsto_add_atTop_nat 1)
  have hdom := tendsto_integral_of_dominated_convergence _ hf_z_meas hW_dom hf_z_bound hf_z_lim
  have hlim_val :
      ∫ z : Fin M → ℝ, Real.Gamma (1 - α) * W z ^ α ∂γM =
        (t * cascadeVecExp m a G x) ^ topWeight (k + 1) m * ruelleTau (k + 1) m := by
    have heq : (fun z : Fin M → ℝ ↦ Real.Gamma (1 - α) * W z ^ α) =
        fun z ↦ (Real.Gamma (1 - α) * τ' ^ α * t ^ m 0) * φ (fun j ↦ x j + a 0 j * z j) ^ m 0 := by
      ext z; rw [hW_rpow]; ring
    rw [heq, integral_const_mul]
    have hcas_nn : 0 ≤ ∫ z : Fin M → ℝ, φ (fun j ↦ x j + a 0 j * z j) ^ m 0 ∂γM :=
      integral_nonneg fun z ↦
        Real.rpow_nonneg (admissibleVecLeaf_pos hG_φ (fun j ↦ x j + a 0 j * z j)).le _
    have hcas_eq : cascadeVecExp m a G x ^ m 0 =
        ∫ z : Fin M → ℝ, φ (fun j ↦ x j + a 0 j * z j) ^ m 0 ∂γM := by
      have hcas_def : cascadeVecExp m a G x =
          (∫ z : Fin M → ℝ, φ (fun j ↦ x j + a 0 j * z j) ^ m 0 ∂γM) ^ (1 / m 0) := by
        rw [cascadeVecExp_succ]
      rw [hcas_def, ← Real.rpow_mul hcas_nn, one_div_mul_cancel hm0.ne', Real.rpow_one]
    have hcas_pos : 0 ≤ cascadeVecExp m a G x := Real.rpow_nonneg hcas_nn _
    rw [← hcas_eq]
    simp only [topWeight_succ, ruelleTau_succ]
    rw [Real.mul_rpow ht.le hcas_pos]
    dsimp only [α, τ', m']
    ring
  rw [hlim_val] at hdom
  have hten_b : Tendsto (fun b₀ : ℕ ↦ (b₀ : ℝ) * (1 - I_fn b₀)) atTop
      (𝓝 ((t * cascadeVecExp m a G x) ^ topWeight (k + 1) m * ruelleTau (k + 1) m)) := by
    rw [Metric.tendsto_atTop] at hdom ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hdom ε hε
    refine ⟨N + 1, fun b₀ hb₀ ↦ ?_⟩
    have hbm : N ≤ b₀ - 1 := by omega
    have hfeq : (fun z : Fin M → ℝ ↦ (b₀ : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
          (1 - Real.exp (-W z * paretoWeight α b₀ u))) = f_z (b₀ - 1) :=
      funext fun z ↦ by
        dsimp only [f_z]
        rw [show b₀ - 1 + 1 = b₀ by omega]
    have hdist_eq : dist ((b₀ : ℝ) * (1 - I_fn b₀))
          ((t * cascadeVecExp m a G x) ^ topWeight (k + 1) m * ruelleTau (k + 1) m) =
        dist (∫ z : Fin M → ℝ, f_z (b₀ - 1) z ∂γM)
          ((t * cascadeVecExp m a G x) ^ topWeight (k + 1) m * ruelleTau (k + 1) m) := by
      rw [hF_rew b₀ (by omega), hfeq]
    rw [hdist_eq]
    exact hN (b₀ - 1) hbm
  have hexp_lim := tendsto_one_sub_div_pow_sub hten_b 0
  rw [← neg_mul] at hexp_lim
  refine hexp_lim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with b₀ hb₀
  have hb0p : (b₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : 1 - (b₀ : ℝ) * (1 - I_fn b₀) / (b₀ : ℝ) = I_fn b₀ := by
    field_simp [hb0p]; ring
  rw [Nat.sub_zero, hdiv]

private lemma ruelleVec_laplace_inner_step {k M : ℕ} (m : Fin (k + 1) → ℝ)
    (a : Fin (k + 1) → Fin M → ℝ) {G : (Fin M → ℝ) → ℝ} {A A' : ℝ} {C : Fin M → ℝ}
    (hm : StrictRuelleWeights m) (hG : AdmissibleVecLeaf G A C)
    (hG_φ : AdmissibleVecLeaf
      (cascadeVecExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G) A' C)
    (x : Fin M → ℝ) {t : ℝ} (ht : 0 < t) (b₀ : ℕ) (hb₀ : 1 ≤ b₀)
    (hIH : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ z : Fin M → ℝ,
      IteratedLim k
        (fun bTail ↦ ∫ ω' : RuelleVecState k bTail M,
          Real.exp (-(t * paretoWeight (m 0) b₀ u) *
            ruelleVecTreeZ (fun r ↦ m r.succ) (fun r ↦ a r.succ) bTail G
              (fun j ↦ x j + a 0 j * z j) ω')
          ∂ruelleVecMeasure k bTail M)
        (Real.exp (-(t * paretoWeight (m 0) b₀ u *
          cascadeVecExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G
            (fun j ↦ x j + a 0 j * z j)) ^
          topWeight k (fun r ↦ m r.succ) * ruelleTau k (fun r ↦ m r.succ)))) :
    IteratedLim k
      (fun bTail ↦ ∫ ω : RuelleVecState (k + 1) (Fin.cons b₀ bTail) M,
        Real.exp (-t * ruelleVecTreeZ m a (Fin.cons b₀ bTail) G x ω)
        ∂ruelleVecMeasure (k + 1) (Fin.cons b₀ bTail) M)
      ((∫ u : ℝ, (∫ z : Fin M → ℝ,
        Real.exp (-(t * paretoWeight (m 0) b₀ u *
          cascadeVecExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G
            (fun j ↦ x j + a 0 j * z j)) ^
          topWeight k (fun r ↦ m r.succ) * ruelleTau k (fun r ↦ m r.succ))
        ∂(Measure.pi fun _ : Fin M ↦ gaussianReal 0 1)) ∂unitIntervalMeasure) ^ b₀) := by
  let γM : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M ↦ gaussianReal 0 1
  let m' : Fin k → ℝ := fun r ↦ m r.succ
  let a' : Fin k → Fin M → ℝ := fun r ↦ a r.succ
  have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
  set γ : ℝ := topWeight k m'
  set τ' : ℝ := ruelleTau k m'
  let φ := cascadeVecExp m' a' G
  have hw_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < t * paretoWeight (m 0) b₀ u :=
    fun u hu ↦ mul_pos ht (paretoWeight_pos (α := m 0) hb₀ hu.1)
  let f_sub : (Fin k → ℕ) → ℝ × (Fin M → ℝ) → ℝ := fun bTail p ↦
    ∫ ω' : RuelleVecState k bTail M,
      Real.exp (-(t * paretoWeight (m 0) b₀ p.1) *
        ruelleVecTreeZ m' a' bTail G (fun j ↦ x j + a 0 j * p.2 j) ω')
      ∂ruelleVecMeasure k bTail M
  let g_lim : ℝ × (Fin M → ℝ) → ℝ := fun p ↦
    Real.exp (-(t * paretoWeight (m 0) b₀ p.1 * φ (fun j ↦ x j + a 0 j * p.2 j)) ^ γ * τ')
  have h_assoc_int : ∀ bTail : Fin k → ℕ, (∀ r, 1 ≤ bTail r) →
      Integrable (fun q : (ℝ × (Fin M → ℝ)) × RuelleVecState k bTail M ↦
        Real.exp (-t * paretoWeight (m 0) b₀ q.1.1 *
          ruelleVecTreeZ m' a' bTail G (fun j ↦ x j + a 0 j * q.1.2 j) q.2))
        ((unitIntervalMeasure.prod γM).prod (ruelleVecMeasure k bTail M)) := by
    intro bTail hbTail
    have hw : Measurable (fun q : (ℝ × (Fin M → ℝ)) × RuelleVecState k bTail M ↦
        paretoWeight (m 0) b₀ q.1.1) :=
      (measurable_const.mul (measurable_fst.comp measurable_fst)).pow_const (-1 / m 0)
    have hshift : Measurable (fun q : (ℝ × (Fin M → ℝ)) × RuelleVecState k bTail M ↦
        fun j : Fin M ↦ x j + a 0 j * q.1.2 j) :=
      measurable_pi_iff.mpr fun j ↦
        measurable_const.add
          (measurable_const.mul ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)))
    have harg : Measurable (fun q : (ℝ × (Fin M → ℝ)) × RuelleVecState k bTail M ↦
        (fun j : Fin M ↦ x j + a 0 j * q.1.2 j, q.2)) :=
      hshift.prodMk measurable_snd
    have hZ : Measurable (fun q : (ℝ × (Fin M → ℝ)) × RuelleVecState k bTail M ↦
        ruelleVecTreeZ m' a' bTail G (fun j ↦ x j + a 0 j * q.1.2 j) q.2) :=
      (measurable_ruelleVecTreeZ_pair m' a' bTail hG.1).comp harg
    have hm_fn : Measurable (fun q : (ℝ × (Fin M → ℝ)) × RuelleVecState k bTail M ↦
        Real.exp (-t * paretoWeight (m 0) b₀ q.1.1 *
          ruelleVecTreeZ m' a' bTail G (fun j ↦ x j + a 0 j * q.1.2 j) q.2)) :=
      Real.measurable_exp.comp ((measurable_const.mul hw).mul hZ)
    refine Integrable.of_bound hm_fn.aestronglyMeasurable 1 ?_
    have h1 : ∀ᵐ q ∂((unitIntervalMeasure.prod γM).prod (ruelleVecMeasure k bTail M)),
        q.1.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo))
    have h2 : ∀ᵐ q ∂((unitIntervalMeasure.prod γM).prod (ruelleVecMeasure k bTail M)),
        RuelleVecGood q.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_ruelleVecGood bTail)
    filter_upwards [h1, h2] with q hq1 hq2
    have hwq := paretoWeight_pos (α := m 0) hb₀ hq1.1
    have hzq := ruelleVecTreeZ_pos_of_good m' a' bTail (admissibleVecLeaf_pos hG) hbTail
      (fun j ↦ x j + a 0 j * q.1.2 j) hq2
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [mul_pos hwq hzq]
  have hf_sub_eq : ∀ bTail : Fin k → ℕ, f_sub bTail = fun p : ℝ × (Fin M → ℝ) ↦
      ∫ ω' : RuelleVecState k bTail M,
        Real.exp (-t * paretoWeight (m 0) b₀ p.1 *
          ruelleVecTreeZ m' a' bTail G (fun j ↦ x j + a 0 j * p.2 j) ω')
        ∂ruelleVecMeasure k bTail M := by
    intro bTail; ext p; dsimp only [f_sub]
    refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
    ring_nf
  have hmeas_bTail : ∀ bTail : Fin k → ℕ, (∀ r, 1 ≤ bTail r) →
      AEStronglyMeasurable (f_sub bTail) (unitIntervalMeasure.prod γM) := by
    intro bTail hbTail
    rw [hf_sub_eq bTail]
    exact (h_assoc_int bTail hbTail).integral_prod_left.aestronglyMeasurable
  have hbound_bTail : ∀ bTail : Fin k → ℕ, (∀ r, 1 ≤ bTail r) →
      ∀ᵐ p ∂(unitIntervalMeasure.prod γM), ‖f_sub bTail p‖ ≤ 1 := by
    intro bTail hbTail
    have h1 : ∀ᵐ p ∂(unitIntervalMeasure.prod γM), p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h1] with p hp
    have hnn : 0 ≤ f_sub bTail p := integral_nonneg fun ω' ↦ (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hint := integrable_ruelleVec_exp_neg m' a' bTail hG.1 (admissibleVecLeaf_pos hG) hbTail
      (fun j ↦ x j + a 0 j * p.2 j) (hw_pos p.1 hp).le
    refine (integral_mono_ae hint (integrable_const_ruelleVec bTail 1) ?_).trans_eq ?_
    · filter_upwards [ae_ruelleVecTreeZ_pos m' a' bTail (admissibleVecLeaf_pos hG) hbTail
        (fun j ↦ x j + a 0 j * p.2 j)] with ω' hω'
      rw [Real.exp_le_one_iff]
      nlinarith [hw_pos p.1 hp]
    · exact integral_const_ruelleVec bTail 1
  have hae_lim : ∀ᵐ p ∂(unitIntervalMeasure.prod γM),
      IteratedLim k (fun bTail ↦ f_sub bTail p) (g_lim p) := by
    have h1 : ∀ᵐ p ∂(unitIntervalMeasure.prod γM), p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h1] with p hp
    exact hIH p.1 hp p.2
  have hiter_prod := iteratedLim_integral_of_dominated hmeas_bTail
    (integrable_const (1 : ℝ)) hbound_bTail hae_lim
  have hiter_pow := iteratedLim_pow b₀ hiter_prod
  have h_lim_eq : ∫ p : ℝ × (Fin M → ℝ), g_lim p ∂(unitIntervalMeasure.prod γM) =
      ∫ u : ℝ, (∫ z : Fin M → ℝ, g_lim (u, z) ∂γM) ∂unitIntervalMeasure :=
    integral_prod _ (ruelleVec_outer_integrable m a hm hG_φ x ht b₀ hb₀)
  rw [h_lim_eq] at hiter_pow
  refine iteratedLim_congr (fun bTail hbTail ↦ ?_) hiter_pow
  have hb_cons : PosBranching (Fin.cons b₀ bTail) := Fin.cases hb₀ hbTail
  have heq_LHS := ruelleVec_exp_neg_succ_eq m a (Fin.cons b₀ bTail)
    hG.1 (admissibleVecLeaf_pos hG) hb_cons x ht.le
  have hsucc_eq : Fin.cons b₀ bTail ∘ Fin.succ = bTail := by ext r; simp
  rw [Fin.cons_zero, hsucc_eq] at heq_LHS
  have hprod_eq :
      (∫ p : ℝ × (Fin M → ℝ), f_sub bTail p ∂(unitIntervalMeasure.prod γM)) =
      ∫ u : ℝ, ∫ z : Fin M → ℝ, ∫ ω' : RuelleVecState k bTail M,
        Real.exp (-t * paretoWeight (m 0) b₀ u *
          ruelleVecTreeZ m' a' bTail G (fun j ↦ x j + a 0 j * z j) ω')
        ∂ruelleVecMeasure k bTail M ∂γM ∂unitIntervalMeasure := by
    rw [hf_sub_eq bTail, integral_prod _ (h_assoc_int bTail hbTail).integral_prod_left]
  rw [← hprod_eq] at heq_LHS
  exact heq_LHS.symm

private lemma ruelleVec_laplace_iteratedLim_pos :
    ∀ {k M : ℕ} (m : Fin k → ℝ) (a : Fin k → Fin M → ℝ)
      {G : (Fin M → ℝ) → ℝ} {A : ℝ} {C : Fin M → ℝ},
      StrictRuelleWeights m → AdmissibleVecLeaf G A C →
      ∀ (x : Fin M → ℝ) {t : ℝ}, 0 < t →
        IteratedLim k
          (fun B ↦ ∫ ω : RuelleVecState k B M, Real.exp (-t * ruelleVecTreeZ m a B G x ω)
            ∂ruelleVecMeasure k B M)
          (Real.exp (-(t * cascadeVecExp m a G x) ^ topWeight k m * ruelleTau k m))
  | 0, _, _, _, G, _, _, _, _, x, t, _ => by
      simp only [IteratedLim, ruelleVecMeasure, ruelleVecTreeZ, cascadeVecExp, topWeight, ruelleTau,
        Real.rpow_one, mul_one]
      rw [integral_dirac _ (0 : RuelleVecState 0 _ _)]
      ring_nf
  | k + 1, M, m, a, G, A, C, hm, hG, x, t, ht => by
      let m' : Fin k → ℝ := fun r ↦ m r.succ
      let a' : Fin k → Fin M → ℝ := fun r ↦ a r.succ
      have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
      obtain ⟨A', hG_φ⟩ := admissibleVecLeaf_cascadeVecExp m' a' G
        (fun r ↦ ⟨(hm'.1 r).1, (hm'.1 r).2.le⟩) hG
      refine ⟨_, ruelleVec_laplace_outer_step m a hm hG_φ x ht, fun b₀ hb₀ ↦ ?_⟩
      refine ruelleVec_laplace_inner_step m a hm hG hG_φ x ht b₀ hb₀ fun u hu z ↦ ?_
      exact ruelleVec_laplace_iteratedLim_pos m' a' hm' hG (fun j ↦ x j + a 0 j * z j)
        (mul_pos ht (paretoWeight_pos (α := m 0) hb₀ hu.1))

/-- Limiting Laplace transform of the finite-`B` vector-leaf Ruelle cascade weight along
`IteratedLim k`. -/
theorem ruelleVec_laplace_iteratedLim {k M : ℕ} (m : Fin k → ℝ) (a : Fin k → Fin M → ℝ)
    {G : (Fin M → ℝ) → ℝ} {A : ℝ} {C : Fin M → ℝ}
    (hm : StrictRuelleWeights m) (hG : AdmissibleVecLeaf G A C) (x : Fin M → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    IteratedLim k
      (fun B ↦ ∫ ω : RuelleVecState k B M, Real.exp (-t * ruelleVecTreeZ m a B G x ω)
        ∂ruelleVecMeasure k B M)
      (Real.exp (-(t * cascadeVecExp m a G x) ^ topWeight k m * ruelleTau k m)) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · have hlim : IteratedLim k (fun _ : Fin k → ℕ ↦ (1 : ℝ))
        (Real.exp (-(0 * cascadeVecExp m a G x) ^ topWeight k m * ruelleTau k m)) := by
      simpa [Real.zero_rpow (topWeight_pos hm).ne'] using iteratedLim_const k (1 : ℝ)
    exact iteratedLim_congr (fun B _ ↦ by simp) hlim
  · exact ruelleVec_laplace_iteratedLim_pos m a hm hG x htpos

end VecLaplaceLimit

/-! ### Frullani log-ratio limit along `IteratedLim k` -/

section VecLogRatioLimit

private lemma frullani_scaled_rpow_integral_vec {γ τ L₁ L₂ : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    ∫ s in Set.Ioi (0 : ℝ),
      (Real.exp (-(s * L₂) ^ γ * τ) - Real.exp (-(s * L₁) ^ γ * τ)) / s =
      Real.log L₁ - Real.log L₂ := by
  let φ : ℝ → ℝ := fun s ↦ τ * s ^ γ
  let g : ℝ → ℝ := fun u ↦ (Real.exp (-u * L₂ ^ γ) - Real.exp (-u * L₁ ^ γ)) / u
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, φ]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact mul_pos hτ (Real.rpow_pos_of_pos hs _)
    · intro hu
      refine ⟨(u / τ) ^ (1 / γ), Real.rpow_pos_of_pos (div_pos hu hτ) _, ?_⟩
      rw [← Real.rpow_mul (div_pos hu hτ).le, one_div_mul_cancel hγ.ne', Real.rpow_one]
      field_simp [hτ.ne']
  have hinj : Set.InjOn φ (Set.Ioi 0) := by
    intro s hs t ht hst
    dsimp only [φ] at hst
    have hpow : s ^ γ = t ^ γ := mul_left_cancel₀ hτ.ne' hst
    have hpow' := congr_arg (fun z : ℝ ↦ z ^ (1 / γ)) hpow
    rw [← Real.rpow_mul (le_of_lt hs), ← Real.rpow_mul (le_of_lt ht),
      mul_one_div_cancel hγ.ne', Real.rpow_one, Real.rpow_one] at hpow'
    exact hpow'
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (τ * γ * s ^ (γ - 1)) (Set.Ioi 0) s := by
    intro s hs
    have hs0 : (s : ℝ) ≠ 0 := ne_of_gt hs
    have hd := (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hs0)).const_mul τ
    exact hd.hasDerivWithinAt.congr_deriv (by ring)
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [himg] at hcv
  have hfrul :=
    frullani_integral_exp (Real.rpow_pos_of_pos hL₁ γ) (Real.rpow_pos_of_pos hL₂ γ)
  have hright :
      ∫ s in Set.Ioi (0 : ℝ), |τ * γ * s ^ (γ - 1)| • g (φ s) =
        γ * ∫ s in Set.Ioi (0 : ℝ),
          (Real.exp (-(s * L₂) ^ γ * τ) - Real.exp (-(s * L₁) ^ γ * τ)) / s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := hs
    have hnn : 0 ≤ τ * γ * s ^ (γ - 1) :=
      mul_nonneg (mul_nonneg hτ.le hγ.le) (Real.rpow_nonneg hs0.le _)
    rw [smul_eq_mul, abs_of_nonneg hnn]
    dsimp only [φ, g]
    rw [Real.mul_rpow hs0.le hL₁.le, Real.mul_rpow hs0.le hL₂.le]
    have hpow : s ^ (γ - 1) / s ^ γ = 1 / s := by
      rw [← Real.rpow_sub hs0, show γ - 1 - γ = (-1 : ℝ) by ring, Real.rpow_neg_one, one_div]
    calc (τ * γ * s ^ (γ - 1)) *
            ((Real.exp (-(τ * s ^ γ) * L₂ ^ γ) - Real.exp (-(τ * s ^ γ) * L₁ ^ γ)) /
              (τ * s ^ γ))
        = γ * (s ^ (γ - 1) / s ^ γ) *
            (Real.exp (-(s ^ γ * L₂ ^ γ) * τ) - Real.exp (-(s ^ γ * L₁ ^ γ) * τ)) := by
          field_simp [hτ.ne']
      _ = γ * ((Real.exp (-(s ^ γ * L₂ ^ γ) * τ) -
            Real.exp (-(s ^ γ * L₁ ^ γ) * τ)) / s) := by
          rw [hpow]; ring
  rw [hfrul, hright] at hcv
  have hlog : Real.log (L₁ ^ γ / L₂ ^ γ) = γ * (Real.log L₁ - Real.log L₂) := by
    have h1 : (L₁ ^ γ) ≠ 0 := (Real.rpow_pos_of_pos hL₁ γ).ne'
    have h2 : (L₂ ^ γ) ≠ 0 := (Real.rpow_pos_of_pos hL₂ γ).ne'
    rw [Real.log_div h1 h2, Real.log_rpow hL₁, Real.log_rpow hL₂]
    ring
  rw [hlog] at hcv
  exact mul_left_cancel₀ hγ.ne' hcv.symm

/-- Iterated limit of the expected log-partition difference `𝔼[log Z(G₁) - log Z(G₂)]` along
`IteratedLim k`: equal to `log (cascadeVecExp G₁) - log (cascadeVecExp G₂)`. -/
theorem ruelleVec_log_ratio_iteratedLim {k M : ℕ} (m : Fin k → ℝ) (a : Fin k → Fin M → ℝ)
    {G₁ G₂ : (Fin M → ℝ) → ℝ} {A₁ A₂ : ℝ} {C₁ C₂ : Fin M → ℝ}
    (hm : StrictRuelleWeights m) (hG₁ : AdmissibleVecLeaf G₁ A₁ C₁)
    (hG₂ : AdmissibleVecLeaf G₂ A₂ C₂) (x : Fin M → ℝ) :
    IteratedLim k
      (fun B ↦ ∫ ω : RuelleVecState k B M,
          (Real.log (ruelleVecTreeZ m a B G₁ x ω) - Real.log (ruelleVecTreeZ m a B G₂ x ω))
        ∂ruelleVecMeasure k B M)
      (Real.log (cascadeVecExp m a G₁ x) - Real.log (cascadeVecExp m a G₂ x)) := by
  obtain ⟨D₁, hD₁_nn, h₁_small⟩ := ruelleVec_one_sub_exp_le m a hm hG₁
  obtain ⟨D₂, hD₂_nn, h₂_small⟩ := ruelleVec_one_sub_exp_le m a hm hG₂
  obtain ⟨K₁, M₁, hK₁_nn, hM₁_nn, h₁_large⟩ := ruelleVec_exp_neg_le m a hm hG₁ 1 zero_le_one
  obtain ⟨K₂, M₂, hK₂_nn, hM₂_nn, h₂_large⟩ := ruelleVec_exp_neg_le m a hm hG₂ 1 zero_le_one
  set γ : ℝ := topWeight k m
  have hγ_pos : 0 < γ := topWeight_pos hm
  set τ : ℝ := ruelleTau k m
  have hτ_pos : 0 < τ := ruelleTau_pos hm
  have hm_nn : ∀ r : Fin k, 0 < m r ∧ m r ≤ 1 := fun r ↦ ⟨(hm.1 r).1, (hm.1 r).2.le⟩
  obtain ⟨A₁', hφ₁⟩ := admissibleVecLeaf_cascadeVecExp m a G₁ hm_nn hG₁
  obtain ⟨A₂', hφ₂⟩ := admissibleVecLeaf_cascadeVecExp m a G₂ hm_nn hG₂
  set L₁ : ℝ := cascadeVecExp m a G₁ x
  set L₂ : ℝ := cascadeVecExp m a G₂ x
  have hL₁_pos : 0 < L₁ := admissibleVecLeaf_pos hφ₁ x
  have hL₂_pos : 0 < L₂ := admissibleVecLeaf_pos hφ₂ x
  set c_lo : ℝ :=
    D₁ * Real.exp (∑ j : Fin M, C₁ j * |x j|) + D₂ * Real.exp (∑ j : Fin M, C₂ j * |x j|)
  have hc_lo_nn : 0 ≤ c_lo := add_nonneg (mul_nonneg hD₁_nn (Real.exp_pos _).le)
    (mul_nonneg hD₂_nn (Real.exp_pos _).le)
  set c_hi : ℝ :=
    K₁ * Real.exp (∑ j : Fin M, M₁ j * |x j|) + K₂ * Real.exp (∑ j : Fin M, M₂ j * |x j|)
  have hc_hi_nn : 0 ≤ c_hi := add_nonneg (mul_nonneg hK₁_nn (Real.exp_pos _).le)
    (mul_nonneg hK₂_nn (Real.exp_pos _).le)
  let bound : ℝ → ℝ := fun s ↦
    if s ≤ 1 then c_lo * s ^ (γ - 1) else c_hi * s ^ (-2 : ℝ)
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun s : ℝ ↦ c_lo * s ^ (γ - 1)) (Set.Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < γ - 1)).1.const_mul _
    have h2 : IntegrableOn (fun s : ℝ ↦ c_hi * s ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
      · intro hs; exact (le_or_gt s 1).imp (fun h ↦ ⟨hs, h⟩) (fun h ↦ h)
      · rintro (⟨hs, _⟩ | hs)
        · exact hs
        · linarith
    have hint1 : IntegrableOn bound (Set.Ioc 0 1) volume :=
      h1.congr_fun (fun s hs ↦ by dsimp only [bound]; simp [hs.2]) measurableSet_Ioc
    have hint2 : IntegrableOn bound (Set.Ioi 1) volume :=
      h2.congr_fun (fun s hs ↦ by dsimp only [bound]; simp [not_le.mpr hs]) measurableSet_Ioi
    rw [hsplit]
    exact hint1.union hint2
  let μ_s : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F_B : (Fin k → ℕ) → ℝ → ℝ := fun B s ↦
    (∫ ω : RuelleVecState k B M, Real.exp (-s * ruelleVecTreeZ m a B G₂ x ω)
        ∂ruelleVecMeasure k B M -
     ∫ ω : RuelleVecState k B M, Real.exp (-s * ruelleVecTreeZ m a B G₁ x ω)
        ∂ruelleVecMeasure k B M) / s
  have h_all_B : ∀ B : Fin k → ℕ, (∀ r, 1 ≤ B r) →
      ((∫ ω : RuelleVecState k B M,
          (Real.log (ruelleVecTreeZ m a B G₁ x ω) - Real.log (ruelleVecTreeZ m a B G₂ x ω))
        ∂ruelleVecMeasure k B M) = ∫ s in Set.Ioi (0 : ℝ), F_B B s) ∧
      AEStronglyMeasurable (F_B B) μ_s ∧
      ∀ᵐ s ∂μ_s, ‖F_B B s‖ ≤ bound s := by
    intro B hB
    let Z₁ := ruelleVecTreeZ m a B G₁ x
    let Z₂ := ruelleVecTreeZ m a B G₂ x
    let H : ℝ × RuelleVecState k B M → ℝ := fun q ↦
      (Real.exp (-q.1 * Z₂ q.2) - Real.exp (-q.1 * Z₁ q.2)) / q.1
    let G_dom : ℝ × RuelleVecState k B M → ℝ := fun q ↦
      if q.1 ≤ 1 then
        (1 - Real.exp (-q.1 * Z₁ q.2)) / q.1 + (1 - Real.exp (-q.1 * Z₂ q.2)) / q.1
      else
        (Real.exp (-q.1 * Z₁ q.2) + Real.exp (-q.1 * Z₂ q.2)) / q.1
    have hZ₁_meas := measurable_ruelleVecTreeZ m a B hG₁.1 x
    have hZ₂_meas := measurable_ruelleVecTreeZ m a B hG₂.1 x
    have hH_meas : Measurable H :=
      ((Real.measurable_exp.comp (measurable_fst.neg.mul (hZ₂_meas.comp measurable_snd))).sub
        (Real.measurable_exp.comp (measurable_fst.neg.mul (hZ₁_meas.comp measurable_snd)))).div
        measurable_fst
    have hG_dom_meas : Measurable G_dom := by
      have hm1 : Measurable (fun q : ℝ × RuelleVecState k B M ↦
          (1 - Real.exp (-q.1 * Z₁ q.2)) / q.1 + (1 - Real.exp (-q.1 * Z₂ q.2)) / q.1) :=
        ((measurable_const.sub (Real.measurable_exp.comp
            (measurable_fst.neg.mul (hZ₁_meas.comp measurable_snd)))).div measurable_fst).add
          ((measurable_const.sub (Real.measurable_exp.comp
            (measurable_fst.neg.mul (hZ₂_meas.comp measurable_snd)))).div measurable_fst)
      have hm2 : Measurable (fun q : ℝ × RuelleVecState k B M ↦
          (Real.exp (-q.1 * Z₁ q.2) + Real.exp (-q.1 * Z₂ q.2)) / q.1) :=
        ((Real.measurable_exp.comp (measurable_fst.neg.mul (hZ₁_meas.comp measurable_snd))).add
          (Real.measurable_exp.comp (measurable_fst.neg.mul (hZ₂_meas.comp measurable_snd)))).div
          measurable_fst
      exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hm1 hm2
    have hae_pair : ∀ᵐ q ∂(μ_s.prod (ruelleVecMeasure k B M)),
        q.1 ∈ Set.Ioi (0 : ℝ) ∧ RuelleVecGood q.2 := by
      have h1 : ∀ᵐ q ∂(μ_s.prod (ruelleVecMeasure k B M)), q.1 ∈ Set.Ioi (0 : ℝ) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      have h2 : ∀ᵐ q ∂(μ_s.prod (ruelleVecMeasure k B M)), RuelleVecGood q.2 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_ruelleVecGood B)
      exact h1.and h2
    have hs_dom_int : ∀ s ∈ Set.Ioi (0 : ℝ),
        Integrable (fun ω : RuelleVecState k B M ↦ G_dom (s, ω)) (ruelleVecMeasure k B M) ∧
          ∫ ω : RuelleVecState k B M, G_dom (s, ω) ∂ruelleVecMeasure k B M ≤ bound s := by
      intro s hs
      have hs0 : 0 < s := hs
      have hi1 :=
        integrable_ruelleVec_exp_neg m a B hG₁.1 (admissibleVecLeaf_pos hG₁) hB x hs0.le
      have hi2 :=
        integrable_ruelleVec_exp_neg m a B hG₂.1 (admissibleVecLeaf_pos hG₂) hB x hs0.le
      by_cases hs1 : s ≤ 1
      · have hi1' : Integrable (fun ω ↦ 1 - Real.exp (-s * Z₁ ω)) (ruelleVecMeasure k B M) :=
          (integrable_const_ruelleVec B 1).sub hi1
        have hi2' : Integrable (fun ω ↦ 1 - Real.exp (-s * Z₂ ω)) (ruelleVecMeasure k B M) :=
          (integrable_const_ruelleVec B 1).sub hi2
        have hint : Integrable (fun ω ↦ G_dom (s, ω)) (ruelleVecMeasure k B M) := by
          have heq : (fun ω ↦ G_dom (s, ω)) = fun ω ↦
              ((1 - Real.exp (-s * Z₁ ω)) + (1 - Real.exp (-s * Z₂ ω))) / s := by
            ext ω; dsimp only [G_dom]; simp only [hs1, ↓reduceIte]; ring
          rw [heq]
          exact (hi1'.add hi2').div_const s
        refine ⟨hint, ?_⟩
        have hval : ∫ ω, G_dom (s, ω) ∂ruelleVecMeasure k B M =
            ((∫ ω, (1 - Real.exp (-s * Z₁ ω)) ∂ruelleVecMeasure k B M) +
              (∫ ω, (1 - Real.exp (-s * Z₂ ω)) ∂ruelleVecMeasure k B M)) / s := by
          have heq : (fun ω ↦ G_dom (s, ω)) = fun ω ↦
              ((1 - Real.exp (-s * Z₁ ω)) + (1 - Real.exp (-s * Z₂ ω))) / s := by
            ext ω; dsimp only [G_dom]; simp only [hs1, ↓reduceIte]; ring
          rw [heq, integral_div, integral_add hi1' hi2']
        rw [hval]
        dsimp only [bound]
        simp only [hs1, ↓reduceIte]
        have hb1 := h₁_small B hB x hs0.le
        have hb2 := h₂_small B hB x hs0.le
        rw [div_le_iff₀ hs0]
        have hs_eq : s ^ γ = s ^ (γ - 1) * s := by
          calc s ^ γ = s ^ (γ - 1 + 1) := by ring_nf
            _ = s ^ (γ - 1) * s ^ (1 : ℝ) := Real.rpow_add hs0 _ _
            _ = s ^ (γ - 1) * s := by rw [Real.rpow_one]
        calc (∫ ω, 1 - Real.exp (-s * Z₁ ω) ∂ruelleVecMeasure k B M) +
              (∫ ω, 1 - Real.exp (-s * Z₂ ω) ∂ruelleVecMeasure k B M)
            ≤ D₁ * Real.exp (∑ j : Fin M, C₁ j * |x j|) * s ^ γ +
                D₂ * Real.exp (∑ j : Fin M, C₂ j * |x j|) * s ^ γ := by linarith
          _ = c_lo * (s ^ (γ - 1) * s) := by
              rw [hs_eq]; dsimp only [c_lo]; ring
          _ = c_lo * s ^ (γ - 1) * s := by ring
      · have hint : Integrable (fun ω ↦ G_dom (s, ω)) (ruelleVecMeasure k B M) := by
          have heq : (fun ω ↦ G_dom (s, ω)) = fun ω ↦
              (Real.exp (-s * Z₁ ω) + Real.exp (-s * Z₂ ω)) / s := by
            ext ω; dsimp only [G_dom]; simp only [hs1, ↓reduceIte]
          rw [heq]
          exact (hi1.add hi2).div_const s
        refine ⟨hint, ?_⟩
        have hval : ∫ ω, G_dom (s, ω) ∂ruelleVecMeasure k B M =
            ((∫ ω, Real.exp (-s * Z₁ ω) ∂ruelleVecMeasure k B M) +
              (∫ ω, Real.exp (-s * Z₂ ω) ∂ruelleVecMeasure k B M)) / s := by
          have heq : (fun ω ↦ G_dom (s, ω)) = fun ω ↦
              (Real.exp (-s * Z₁ ω) + Real.exp (-s * Z₂ ω)) / s := by
            ext ω; dsimp only [G_dom]; simp only [hs1, ↓reduceIte]
          rw [heq, integral_div, integral_add hi1 hi2]
        rw [hval]
        dsimp only [bound]
        simp only [hs1, ↓reduceIte]
        have hb1 := h₁_large B hB x s hs0
        have hb2 := h₂_large B hB x s hs0
        rw [div_le_iff₀ hs0]
        have hs_eq : s ^ (-1 : ℝ) = s ^ (-2 : ℝ) * s := by
          calc s ^ (-1 : ℝ) = s ^ ((-2 : ℝ) + 1) := by norm_num
            _ = s ^ (-2 : ℝ) * s ^ (1 : ℝ) := Real.rpow_add hs0 _ _
            _ = s ^ (-2 : ℝ) * s := by rw [Real.rpow_one]
        calc (∫ ω, Real.exp (-s * Z₁ ω) ∂ruelleVecMeasure k B M) +
              (∫ ω, Real.exp (-s * Z₂ ω) ∂ruelleVecMeasure k B M)
            ≤ K₁ * Real.exp (∑ j : Fin M, M₁ j * |x j|) * s ^ (-1 : ℝ) +
                K₂ * Real.exp (∑ j : Fin M, M₂ j * |x j|) * s ^ (-1 : ℝ) := by linarith
          _ = c_hi * (s ^ (-2 : ℝ) * s) := by
              rw [hs_eq]; dsimp only [c_hi]; ring
          _ = c_hi * s ^ (-2 : ℝ) * s := by ring
    have hH_int : Integrable H (μ_s.prod (ruelleVecMeasure k B M)) := by
      refine ⟨hH_meas.aestronglyMeasurable, ?_⟩
      have hdom_lint : ∫⁻ q, ‖H q‖ₑ ∂(μ_s.prod (ruelleVecMeasure k B M)) ≤
          ∫⁻ q, ENNReal.ofReal (G_dom q) ∂(μ_s.prod (ruelleVecMeasure k B M)) := by
        refine lintegral_mono_ae (hae_pair.mono fun q hq ↦ ?_)
        have hs0 : 0 < q.1 := hq.1
        have hz1 : 0 < Z₁ q.2 :=
          ruelleVecTreeZ_pos_of_good m a B (admissibleVecLeaf_pos hG₁) hB x hq.2
        have hz2 : 0 < Z₂ q.2 :=
          ruelleVecTreeZ_pos_of_good m a B (admissibleVecLeaf_pos hG₂) hB x hq.2
        have he1 : Real.exp (-q.1 * Z₁ q.2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have he2 : Real.exp (-q.1 * Z₂ q.2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hle : ‖H q‖ ≤ G_dom q := by
          rw [Real.norm_eq_abs]
          dsimp only [H, G_dom]
          rw [abs_div, abs_of_pos hs0]
          split_ifs
          · have hsub : Real.exp (-q.1 * Z₂ q.2) - Real.exp (-q.1 * Z₁ q.2) =
                (1 - Real.exp (-q.1 * Z₁ q.2)) - (1 - Real.exp (-q.1 * Z₂ q.2)) := by ring
            rw [hsub]
            have htri := abs_sub (1 - Real.exp (-q.1 * Z₁ q.2)) (1 - Real.exp (-q.1 * Z₂ q.2))
            rw [abs_of_nonneg (sub_nonneg.mpr he1),
              abs_of_nonneg (sub_nonneg.mpr he2)] at htri
            exact (div_le_div_of_nonneg_right htri hs0.le).trans_eq (add_div _ _ _)
          · refine div_le_div_of_nonneg_right ?_ hs0.le
            calc |Real.exp (-q.1 * Z₂ q.2) - Real.exp (-q.1 * Z₁ q.2)|
                ≤ |Real.exp (-q.1 * Z₂ q.2)| + |Real.exp (-q.1 * Z₁ q.2)| := abs_sub _ _
              _ = Real.exp (-q.1 * Z₁ q.2) + Real.exp (-q.1 * Z₂ q.2) := by
                  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]; ring
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hle)
      have hG_lint :
          ∫⁻ q, ENNReal.ofReal (G_dom q) ∂(μ_s.prod (ruelleVecMeasure k B M)) < ⊤ := by
        have hprod :
            ∫⁻ q : ℝ × RuelleVecState k B M, ENNReal.ofReal (G_dom q)
              ∂(μ_s.prod (ruelleVecMeasure k B M)) =
              ∫⁻ s : ℝ, ∫⁻ ω : RuelleVecState k B M, ENNReal.ofReal (G_dom (s, ω))
                ∂ruelleVecMeasure k B M ∂μ_s :=
          lintegral_prod _ (ENNReal.measurable_ofReal.comp hG_dom_meas).aemeasurable
        rw [hprod]
        have h_inner : ∀ s ∈ Set.Ioi (0 : ℝ),
            (∫⁻ ω : RuelleVecState k B M, ENNReal.ofReal (G_dom (s, ω))
              ∂ruelleVecMeasure k B M) ≤ ENNReal.ofReal (bound s) := by
          intro s hs
          have hs0 : 0 < s := hs
          have ⟨hint_s, hle_s⟩ := hs_dom_int s hs
          have hae_nn : ∀ᵐ ω ∂ruelleVecMeasure k B M, 0 ≤ G_dom (s, ω) := by
            filter_upwards [ae_ruelleVecGood B] with ω hω
            have hz1 := ruelleVecTreeZ_pos_of_good m a B (admissibleVecLeaf_pos hG₁) hB x hω
            have hz2 := ruelleVecTreeZ_pos_of_good m a B (admissibleVecLeaf_pos hG₂) hB x hω
            dsimp only [G_dom]
            split_ifs
            · have h1 := Real.exp_le_one_iff.mpr (by nlinarith : -s * Z₁ ω ≤ 0)
              have h2 := Real.exp_le_one_iff.mpr (by nlinarith : -s * Z₂ ω ≤ 0)
              exact add_nonneg (div_nonneg (sub_nonneg.mpr h1) hs0.le)
                (div_nonneg (sub_nonneg.mpr h2) hs0.le)
            · positivity
          rw [← ofReal_integral_eq_lintegral_ofReal hint_s hae_nn]
          exact ENNReal.ofReal_le_ofReal hle_s
        have h_mono : ∫⁻ s in Set.Ioi (0 : ℝ),
            ∫⁻ ω : RuelleVecState k B M, ENNReal.ofReal (G_dom (s, ω))
              ∂ruelleVecMeasure k B M ≤
            ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (bound s) :=
          lintegral_mono_ae (μ := volume.restrict (Set.Ioi 0))
            (ae_restrict_of_forall_mem measurableSet_Ioi h_inner)
        have h_fin : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (bound s) < ⊤ := by
          have hnn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ bound s := by
            intro s hs
            have hs0 : 0 < s := hs
            dsimp only [bound]
            split_ifs
            · exact mul_nonneg hc_lo_nn (Real.rpow_nonneg hs0.le _)
            · exact mul_nonneg hc_hi_nn (Real.rpow_nonneg hs0.le _)
          rw [← ofReal_integral_eq_lintegral_ofReal hbound_int
            (ae_restrict_of_forall_mem measurableSet_Ioi hnn)]
          exact ENNReal.ofReal_lt_top
        exact h_mono.trans_lt h_fin
      exact hdom_lint.trans_lt hG_lint
    have hlog_eq :
        ∫ ω : RuelleVecState k B M, (Real.log (Z₁ ω) - Real.log (Z₂ ω))
            ∂ruelleVecMeasure k B M =
          ∫ ω : RuelleVecState k B M,
            (∫ s in Set.Ioi (0 : ℝ), H (s, ω)) ∂ruelleVecMeasure k B M := by
      refine integral_congr_ae ((ae_ruelleVecGood B).mono fun ω hω ↦ ?_)
      have hz1 : 0 < Z₁ ω := ruelleVecTreeZ_pos_of_good m a B (admissibleVecLeaf_pos hG₁) hB x hω
      have hz2 : 0 < Z₂ ω := ruelleVecTreeZ_pos_of_good m a B (admissibleVecLeaf_pos hG₂) hB x hω
      dsimp only
      rw [← Real.log_div hz1.ne' hz2.ne', ← frullani_integral_exp hz1 hz2]
    have hFubini :
        ∫ ω : RuelleVecState k B M, (∫ s in Set.Ioi (0 : ℝ), H (s, ω))
            ∂ruelleVecMeasure k B M =
          ∫ s in Set.Ioi (0 : ℝ),
            (∫ ω : RuelleVecState k B M, H (s, ω) ∂ruelleVecMeasure k B M) := by
      rw [← integral_prod_symm _ hH_int, integral_prod _ hH_int]
    have hcongr_s : ∀ s ∈ Set.Ioi (0 : ℝ),
        (∫ ω : RuelleVecState k B M, H (s, ω) ∂ruelleVecMeasure k B M) = F_B B s := by
      intro s hs
      have hs0 : 0 < s := hs
      have hi1 :=
        integrable_ruelleVec_exp_neg m a B hG₁.1 (admissibleVecLeaf_pos hG₁) hB x hs0.le
      have hi2 :=
        integrable_ruelleVec_exp_neg m a B hG₂.1 (admissibleVecLeaf_pos hG₂) hB x hs0.le
      dsimp only [H, F_B]
      rw [integral_div, integral_sub hi2 hi1]
    have hlog_eq_s :
        ∫ ω : RuelleVecState k B M, (Real.log (Z₁ ω) - Real.log (Z₂ ω))
            ∂ruelleVecMeasure k B M =
          ∫ s in Set.Ioi (0 : ℝ), F_B B s := by
      rw [hlog_eq, hFubini]
      exact setIntegral_congr_fun measurableSet_Ioi hcongr_s
    have hmeas_B : AEStronglyMeasurable (F_B B) μ_s :=
      hH_int.integral_prod_left.aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioi hcongr_s)
    have hbound_B : ∀ᵐ s ∂μ_s, ‖F_B B s‖ ≤ bound s := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
      have hs0 : 0 < s := hs
      have ⟨hint_G, hG_le⟩ := hs_dom_int s hs
      have hint_H :
          Integrable (fun ω : RuelleVecState k B M ↦ H (s, ω)) (ruelleVecMeasure k B M) := by
        have hi1 :=
          integrable_ruelleVec_exp_neg m a B hG₁.1 (admissibleVecLeaf_pos hG₁) hB x hs0.le
        have hi2 :=
          integrable_ruelleVec_exp_neg m a B hG₂.1 (admissibleVecLeaf_pos hG₂) hB x hs0.le
        dsimp only [H]
        exact (hi2.sub hi1).div_const s
      rw [← hcongr_s s hs]
      refine (norm_integral_le_integral_norm _).trans
        ((integral_mono_ae hint_H.norm hint_G ?_).trans hG_le)
      filter_upwards [ae_ruelleVecGood B] with ω hω
      have hz1 := ruelleVecTreeZ_pos_of_good m a B (admissibleVecLeaf_pos hG₁) hB x hω
      have hz2 := ruelleVecTreeZ_pos_of_good m a B (admissibleVecLeaf_pos hG₂) hB x hω
      have he1 : Real.exp (-s * Z₁ ω) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have he2 : Real.exp (-s * Z₂ ω) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [Real.norm_eq_abs]
      dsimp only [H, G_dom]
      rw [abs_div, abs_of_pos hs0]
      split_ifs
      · have hsub : Real.exp (-s * Z₂ ω) - Real.exp (-s * Z₁ ω) =
            (1 - Real.exp (-s * Z₁ ω)) - (1 - Real.exp (-s * Z₂ ω)) := by ring
        rw [hsub]
        have htri := abs_sub (1 - Real.exp (-s * Z₁ ω)) (1 - Real.exp (-s * Z₂ ω))
        rw [abs_of_nonneg (sub_nonneg.mpr he1),
          abs_of_nonneg (sub_nonneg.mpr he2)] at htri
        exact (div_le_div_of_nonneg_right htri hs0.le).trans_eq (add_div _ _ _)
      · refine div_le_div_of_nonneg_right ?_ hs0.le
        calc |Real.exp (-s * Z₂ ω) - Real.exp (-s * Z₁ ω)|
            ≤ |Real.exp (-s * Z₂ ω)| + |Real.exp (-s * Z₁ ω)| := abs_sub _ _
          _ = Real.exp (-s * Z₁ ω) + Real.exp (-s * Z₂ ω) := by
              rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]; ring
    exact ⟨hlog_eq_s, hmeas_B, hbound_B⟩
  let F_lim : ℝ → ℝ := fun s ↦
    (Real.exp (-(s * L₂) ^ γ * τ) - Real.exp (-(s * L₁) ^ γ * τ)) / s
  have hae_lim : ∀ᵐ s ∂μ_s, IteratedLim k (fun B ↦ F_B B s) (F_lim s) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_
    have hs0 : 0 < s := hs
    have hlim1 := ruelleVec_laplace_iteratedLim m a hm hG₁ x hs0.le
    have hlim2 := ruelleVec_laplace_iteratedLim m a hm hG₂ x hs0.le
    have hsub := iteratedLim_sub hlim2 hlim1
    have hmul := iteratedLim_const_mul (s⁻¹) hsub
    have hmul' : IteratedLim k (fun B ↦ s⁻¹ *
        (∫ ω : RuelleVecState k B M, Real.exp (-s * ruelleVecTreeZ m a B G₂ x ω)
            ∂ruelleVecMeasure k B M -
         ∫ ω : RuelleVecState k B M, Real.exp (-s * ruelleVecTreeZ m a B G₁ x ω)
            ∂ruelleVecMeasure k B M))
        (F_lim s) := by
      simpa only [F_lim, L₁, L₂, γ, τ, div_eq_mul_inv, mul_comm] using hmul
    exact iteratedLim_congr (fun B _ ↦ by dsimp only [F_B]; ring) hmul'
  have hiter_s := iteratedLim_integral_of_dominated
    (fun B hB ↦ (h_all_B B hB).2.1) hbound_int
    (fun B hB ↦ (h_all_B B hB).2.2) hae_lim
  have hval := frullani_scaled_rpow_integral_vec hγ_pos hτ_pos hL₁_pos hL₂_pos
  have hiter_s' : IteratedLim k (fun b ↦ ∫ s in Set.Ioi (0 : ℝ), F_B b s)
      (Real.log L₁ - Real.log L₂) := by
    simpa only [μ_s, F_lim, hval] using hiter_s
  exact iteratedLim_congr (fun B hB ↦ (h_all_B B hB).1.symm) hiter_s'

end VecLogRatioLimit

/-! ### Separated `(∏ 2 cosh) * exp` log-ratio `IteratedLim k` specialization -/

section TwoCoshExpLim

lemma admissibleVecLeaf_two_cosh_exp (N : ℕ) :
    AdmissibleVecLeaf
      (fun z : Fin (N + 1) → ℝ ↦
        (∏ i : Fin N, 2 * Real.cosh (z (Fin.castSucc i))) * Real.exp (z (Fin.last N)))
      ((N : ℝ) * Real.log 2) (fun _ ↦ 1) := by
  have hcont : Continuous (fun z : Fin (N + 1) → ℝ ↦
      (∏ i : Fin N, 2 * Real.cosh (z (Fin.castSucc i))) * Real.exp (z (Fin.last N))) := by
    fun_prop
  refine ⟨hcont, fun _ ↦ zero_le_one, fun z ↦ ⟨?_, ?_⟩⟩
  · have hcosh_lo (u : ℝ) : Real.exp (-|u|) ≤ 2 * Real.cosh u := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (-|u|) ≤ Real.exp (-u) :=
        Real.exp_le_exp.mpr (neg_le_neg (le_abs_self u))
      linarith [Real.exp_pos u]
    have hprod_lo :
        Real.exp (-∑ i : Fin N, |z (Fin.castSucc i)|) ≤
          ∏ i : Fin N, 2 * Real.cosh (z (Fin.castSucc i)) := by
      calc Real.exp (-∑ i : Fin N, |z (Fin.castSucc i)|)
          = ∏ i : Fin N, Real.exp (-|z (Fin.castSucc i)|) := by
            simp_rw [← Finset.sum_neg_distrib, Real.exp_sum]
        _ ≤ ∏ i : Fin N, 2 * Real.cosh (z (Fin.castSucc i)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ hcosh_lo _
    have hexp_lo : Real.exp (-|z (Fin.last N)|) ≤ Real.exp (z (Fin.last N)) :=
      Real.exp_le_exp.mpr (neg_abs_le _)
    have hNlog : 0 ≤ (N : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by norm_num))
    calc Real.exp (-((N : ℝ) * Real.log 2) - ∑ j : Fin (N + 1), 1 * |z j|)
        ≤ Real.exp (-(∑ i : Fin N, |z (Fin.castSucc i)|) + (-|z (Fin.last N)|)) := by
          refine Real.exp_le_exp.mpr ?_
          rw [Fin.sum_univ_castSucc]
          simp only [one_mul]
          linarith
      _ = Real.exp (-∑ i : Fin N, |z (Fin.castSucc i)|) * Real.exp (-|z (Fin.last N)|) :=
          Real.exp_add _ _
      _ ≤ (∏ i : Fin N, 2 * Real.cosh (z (Fin.castSucc i))) * Real.exp (z (Fin.last N)) :=
          mul_le_mul hprod_lo hexp_lo (Real.exp_pos _).le
            (Finset.prod_nonneg fun _ _ ↦ by positivity)
  · have hcosh_hi (u : ℝ) : 2 * Real.cosh u ≤ 2 * Real.exp |u| := by
      rw [Real.cosh_eq]
      have h1 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
      have h2 : Real.exp (-u) ≤ Real.exp |u| := Real.exp_le_exp.mpr (neg_le_abs u)
      linarith
    have hprod_hi :
        ∏ i : Fin N, 2 * Real.cosh (z (Fin.castSucc i)) ≤
          (2 : ℝ) ^ N * Real.exp (∑ i : Fin N, |z (Fin.castSucc i)|) := by
      calc ∏ i : Fin N, 2 * Real.cosh (z (Fin.castSucc i))
          ≤ ∏ i : Fin N, (2 * Real.exp |z (Fin.castSucc i)|) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hcosh_hi _
        _ = (2 : ℝ) ^ N * Real.exp (∑ i : Fin N, |z (Fin.castSucc i)|) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Real.exp_sum]
    have hpow_eq : (2 : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log 2) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
    have hexp_hi : Real.exp (z (Fin.last N)) ≤ Real.exp |z (Fin.last N)| :=
      Real.exp_le_exp.mpr (le_abs_self _)
    calc (∏ i : Fin N, 2 * Real.cosh (z (Fin.castSucc i))) * Real.exp (z (Fin.last N))
        ≤ ((2 : ℝ) ^ N * Real.exp (∑ i : Fin N, |z (Fin.castSucc i)|)) *
            Real.exp |z (Fin.last N)| :=
          mul_le_mul hprod_hi hexp_hi (Real.exp_pos _).le (by positivity)
      _ = Real.exp ((N : ℝ) * Real.log 2 + ∑ j : Fin (N + 1), 1 * |z j|) := by
          rw [hpow_eq, mul_assoc, ← Real.exp_add, ← Real.exp_add, Fin.sum_univ_castSucc]
          congr 1
          simp only [one_mul]

lemma admissibleVecLeaf_const_one (M : ℕ) :
    AdmissibleVecLeaf (fun _ : Fin M → ℝ ↦ (1 : ℝ)) 0 (fun _ ↦ 0) :=
  ⟨continuous_const, fun _ ↦ le_rfl, fun _ ↦ by simp⟩

lemma cascadeVecExp_const_one :
    ∀ {k M : ℕ} (m : Fin k → ℝ) (a : Fin k → Fin M → ℝ) (x : Fin M → ℝ),
      (∀ r : Fin k, 0 < m r ∧ m r ≤ 1) →
      cascadeVecExp m a (fun _ ↦ 1) x = 1
  | 0, _, _, _, _, _ => by simp [cascadeVecExp_zero]
  | _ + 1, M, m, a, x, hm => by
      have hm0 : 0 < m 0 := (hm 0).1
      have hsub : ∀ z : Fin M → ℝ,
          cascadeVecExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) (fun _ ↦ 1) z = 1 :=
        fun z ↦ cascadeVecExp_const_one _ _ z (fun r ↦ hm r.succ)
      rw [cascadeVecExp_succ]
      simp [hsub, Real.one_rpow, integral_const, probReal_univ]

/-- Log-ratio `IteratedLim k` for the separated `(∏_{i<N} 2 cosh) * exp` leaf weight,
factoring into the sum of single-site `cascadeExp` logarithms plus the energy shift. -/
theorem ruelleVec_log_ratio_two_cosh_exp_iteratedLim {k N : ℕ} (m a b : Fin k → ℝ)
    (hm : StrictRuelleWeights m) (x : Fin N → ℝ) (y : ℝ) :
    IteratedLim k
      (fun B ↦ ∫ ω : RuelleVecState k B (N + 1),
          (Real.log (ruelleVecTreeZ m (fun r j ↦ Fin.lastCases (b r) (fun _ ↦ a r) j) B
            (fun z ↦ (∏ i : Fin N, 2 * Real.cosh (z (Fin.castSucc i))) *
              Real.exp (z (Fin.last N)))
            (Fin.lastCases y x) ω) -
            Real.log (ruelleTotalZ m B (vecStateWeight ω)))
        ∂ruelleVecMeasure k B (N + 1))
      ((∑ i : Fin N, Real.log (cascadeExp m a (fun u ↦ 2 * Real.cosh u) (x i))) +
        Real.log (cascadeExp m b Real.exp y)) := by
  have hm_nn : ∀ r : Fin k, 0 < m r ∧ m r ≤ 1 := fun r ↦ ⟨(hm.1 r).1, (hm.1 r).2.le⟩
  let inc : Fin k → Fin (N + 1) → ℝ := fun r j ↦ Fin.lastCases (b r) (fun _ ↦ a r) j
  let G₁ : (Fin (N + 1) → ℝ) → ℝ := fun z ↦
    (∏ i : Fin N, 2 * Real.cosh (z (Fin.castSucc i))) * Real.exp (z (Fin.last N))
  have hlim := ruelleVec_log_ratio_iteratedLim m inc hm
    (admissibleVecLeaf_two_cosh_exp N) (admissibleVecLeaf_const_one (N + 1))
    (Fin.lastCases y x)
  have hcas_eq :
      Real.log (cascadeVecExp m inc G₁ (Fin.lastCases y x)) -
        Real.log (cascadeVecExp m inc (fun _ ↦ 1) (Fin.lastCases y x)) =
        (∑ i : Fin N, Real.log (cascadeExp m a (fun u ↦ 2 * Real.cosh u) (x i))) +
          Real.log (cascadeExp m b Real.exp y) := by
    rw [cascadeVecExp_two_cosh_exp m a b hm_nn x y,
      cascadeVecExp_const_one m inc (Fin.lastCases y x) hm_nn, Real.log_one, sub_zero]
    obtain ⟨Aφ, hφ_adm⟩ := admissibleLeaf_cascadeExp m a (fun u ↦ 2 * Real.cosh u) hm_nn
      admissibleLeaf_two_cosh
    obtain ⟨Aψ, hψ_adm⟩ := admissibleLeaf_cascadeExp m b Real.exp hm_nn admissibleLeaf_exp
    have hφ_pos (u : ℝ) : 0 < cascadeExp m a (fun u ↦ 2 * Real.cosh u) u :=
      admissibleLeaf_pos hφ_adm u
    have hψ_pos : 0 < cascadeExp m b Real.exp y := admissibleLeaf_pos hψ_adm y
    rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hφ_pos _).ne') hψ_pos.ne',
      Real.log_prod fun i _ ↦ (hφ_pos _).ne']
  rw [hcas_eq] at hlim
  refine iteratedLim_congr (fun B _ ↦ ?_) hlim
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [ruelleVecTreeZ_const_one]

end TwoCoshExpLim

end ProbabilityTheory
