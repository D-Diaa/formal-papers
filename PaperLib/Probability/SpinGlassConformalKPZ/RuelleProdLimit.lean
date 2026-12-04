module

public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleProdExp

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Vector-Valued Product Ruelle Cascade Laplace and Log-Ratio Iterated Limits

Establishes the limiting Laplace transform `ruelleProd_laplace_iteratedLim` to `cascadeExpVec`,
the Frullani log-ratio limit `ruelleProd_log_ratio_iteratedLim` along `IteratedLim k`, and its
specialization `ruelleProd_two_cosh_log_ratio_iteratedLim` for truncated mixed $p$-spin
external-field terms.
-/

@[expose] public section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Limiting Laplace transform along `IteratedLim k` -/

section ProdLaplaceLimit

private lemma paretoWeight_rpow_eq' (α γ : ℝ) {B : ℕ} (hB : 1 ≤ B) {u : ℝ} (hu : 0 < u) :
    paretoWeight α B u ^ γ = paretoWeight (α / γ) B u := by
  have hBp : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  simp only [paretoWeight_def]
  rw [← Real.rpow_mul (mul_pos hBp hu).le]
  congr 1
  rw [div_div_eq_mul_div]
  ring

private lemma topWeight_succ_pos_and_lt' {k : ℕ} {m : Fin (k + 1) → ℝ}
    (hm : StrictRuelleWeights m) :
    0 < m 0 / topWeight k (fun r ↦ m r.succ) ∧
      m 0 / topWeight k (fun r ↦ m r.succ) < 1 := by
  have hm0 : 0 < m 0 := (hm.1 0).1
  have hm_top : m 0 < topWeight k (fun r ↦ m r.succ) := by
    cases k with
    | zero => rw [topWeight_zero]; exact (hm.1 0).2
    | succ _ => exact hm.2 (Fin.succ_pos 0)
  have htop_pos : 0 < topWeight k (fun r ↦ m r.succ) := lt_trans hm0 hm_top
  exact ⟨div_pos hm0 htop_pos, (div_lt_one htop_pos).mpr hm_top⟩

private lemma prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow ha0 (Finset.prod_nonneg hs0), ih hs0]

private lemma ruelleProd_outer_integrable (N : ℕ) {k : ℕ} (m a : Fin (k + 1) → ℝ)
    {G : ℝ → ℝ} {C A' : ℝ} (hm : StrictRuelleWeights m)
    (hG_φ : AdmissibleLeaf (cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G) A' C)
    (x : Fin N → ℝ) (t : ℝ) (ht : 0 < t) (b₀ : ℕ) (hb₀ : 1 ≤ b₀) :
    Integrable (fun p : ℝ × (Fin N → ℝ) ↦
      Real.exp (-(t * paretoWeight (m 0) b₀ p.1 *
        ∏ i : Fin N, cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G (x i + a 0 * p.2 i)) ^
        topWeight k (fun r ↦ m r.succ) * ruelleTau k (fun r ↦ m r.succ)))
      (unitIntervalMeasure.prod (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)) := by
  let m' : Fin k → ℝ := fun r ↦ m r.succ
  let a' : Fin k → ℝ := fun r ↦ a r.succ
  have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
  set γ : ℝ := topWeight k m'
  set τ' : ℝ := ruelleTau k m'
  have hτ'_pos : 0 < τ' := ruelleTau_pos hm'
  have hmeas : Measurable (fun p : ℝ × (Fin N → ℝ) ↦
      Real.exp (-(t * paretoWeight (m 0) b₀ p.1 *
        ∏ i : Fin N, cascadeExp m' a' G (x i + a 0 * p.2 i)) ^ γ * τ')) := by
    have hw : Measurable (fun p : ℝ × (Fin N → ℝ) ↦ paretoWeight (m 0) b₀ p.1) :=
      (measurable_const.mul measurable_fst).pow_const (-1 / m 0)
    have hz : Measurable (fun p : ℝ × (Fin N → ℝ) ↦
        ∏ i : Fin N, cascadeExp m' a' G (x i + a 0 * p.2 i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦
        hG_φ.1.measurable.comp
          (measurable_const.add (measurable_const.mul
            ((measurable_pi_apply i).comp measurable_snd)))
    exact Real.measurable_exp.comp
      (((((measurable_const.mul hw).mul hz).pow_const γ).neg).mul measurable_const)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  have h1 : ∀ᵐ p ∂(unitIntervalMeasure.prod (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)),
      p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [h1] with p hp
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have hw := paretoWeight_pos (α := m 0) hb₀ hp.1
  have hφ : 0 ≤ ∏ i : Fin N, cascadeExp m' a' G (x i + a 0 * p.2 i) :=
    Finset.prod_nonneg fun i _ ↦ (admissibleLeaf_pos hG_φ _).le
  have hnn : 0 ≤ (t * paretoWeight (m 0) b₀ p.1 *
      ∏ i : Fin N, cascadeExp m' a' G (x i + a 0 * p.2 i)) ^ γ * τ' :=
    mul_nonneg (Real.rpow_nonneg (mul_nonneg (mul_nonneg ht.le hw.le) hφ) _) hτ'_pos.le
  rw [neg_mul]
  linarith

private lemma ruelleProd_laplace_outer_step (N : ℕ) {k : ℕ} (m a : Fin (k + 1) → ℝ)
    {G : ℝ → ℝ} {C A' : ℝ} (hm : StrictRuelleWeights m)
    (hG_φ : AdmissibleLeaf (cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G) A' C)
    (x : Fin N → ℝ) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun b₀ : ℕ ↦
      (∫ u : ℝ, (∫ z : Fin N → ℝ,
        Real.exp (-(t * paretoWeight (m 0) b₀ u *
          ∏ i : Fin N, cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G
            (x i + a 0 * z i)) ^
          topWeight k (fun r ↦ m r.succ) * ruelleTau k (fun r ↦ m r.succ))
        ∂(Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)) ∂unitIntervalMeasure) ^ b₀)
      atTop (𝓝 (Real.exp (-(t * ∏ i : Fin N, cascadeExp m a G (x i)) ^ topWeight (k + 1) m *
        ruelleTau (k + 1) m))) := by
  let m' : Fin k → ℝ := fun r ↦ m r.succ
  let a' : Fin k → ℝ := fun r ↦ a r.succ
  have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
  have hm0 : 0 < m 0 := (hm.1 0).1
  set γ : ℝ := topWeight k m'
  have hγ_pos : 0 < γ := topWeight_pos hm'
  set τ' : ℝ := ruelleTau k m'
  have hτ'_pos : 0 < τ' := ruelleTau_pos hm'
  set α : ℝ := m 0 / γ
  obtain ⟨hα0, hα1⟩ := topWeight_succ_pos_and_lt' hm
  let μG : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  let φ := cascadeExp m' a' G
  let Φ : (Fin N → ℝ) → ℝ := fun y ↦ ∏ i : Fin N, φ (y i)
  have hΦ_pos (y : Fin N → ℝ) : 0 < Φ y :=
    Finset.prod_pos fun i _ ↦ admissibleLeaf_pos hG_φ (y i)
  let I_fn : ℕ → ℝ := fun b₀ ↦
    ∫ u : ℝ, (∫ z : Fin N → ℝ,
      Real.exp (-(t * paretoWeight (m 0) b₀ u * Φ (fun i ↦ x i + a 0 * z i)) ^ γ * τ')
      ∂μG) ∂unitIntervalMeasure
  let W : (Fin N → ℝ) → ℝ := fun z ↦ (t * Φ (fun i ↦ x i + a 0 * z i)) ^ γ * τ'
  have hW_pos (z : Fin N → ℝ) : 0 < W z :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos ht (hΦ_pos _)) _) hτ'_pos
  have hW_rpow (z : Fin N → ℝ) :
      W z ^ α = t ^ m 0 * τ' ^ α * Φ (fun i ↦ x i + a 0 * z i) ^ m 0 := by
    have hφ := hΦ_pos (fun i ↦ x i + a 0 * z i)
    dsimp only [W]
    rw [Real.mul_rpow (Real.rpow_nonneg (mul_pos ht hφ).le _) hτ'_pos.le,
      ← Real.rpow_mul (mul_pos ht hφ).le, Real.mul_rpow ht.le hφ.le]
    have hγα : γ * α = m 0 := by dsimp only [α]; field_simp [hγ_pos.ne']
    rw [hγα]; ring
  have hW_dom : Integrable (fun z : Fin N → ℝ ↦ Real.Gamma (1 - α) * W z ^ α) μG := by
    have hΦ_int :
        Integrable (fun z : Fin N → ℝ ↦ Φ (fun i ↦ x i + a 0 * z i) ^ m 0) μG := by
      have hc : Continuous (fun z : Fin N → ℝ ↦ Φ (fun i ↦ x i + a 0 * z i) ^ m 0) :=
        (continuous_finsetProd Finset.univ fun i _ ↦
          hG_φ.1.comp (continuous_const.add (continuous_const.mul (continuous_apply i)))
          ).rpow_const fun z ↦ Or.inl (hΦ_pos (fun i ↦ x i + a 0 * z i)).ne'
      refine ((prod_exp_abs_integrable N (m 0 * C * |a 0|)).const_mul
        (Real.exp (m 0 * ((N : ℝ) * A' + C * ∑ i : Fin N, |x i|)))).mono'
        hc.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      have hΦz := hΦ_pos (fun i ↦ x i + a 0 * z i)
      rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hΦz _)]
      have hΦ_le : Φ (fun i ↦ x i + a 0 * z i) ≤
          Real.exp ((N : ℝ) * A' + C * ∑ i : Fin N, |x i + a 0 * z i|) := by
        calc Φ (fun i ↦ x i + a 0 * z i)
            ≤ ∏ i : Fin N, Real.exp (A' + C * |x i + a 0 * z i|) :=
              Finset.prod_le_prod₀ (fun i _ ↦ (admissibleLeaf_pos hG_φ _).le)
                fun i _ ↦ (hG_φ.2.2 _).2
          _ = Real.exp (∑ i : Fin N, (A' + C * |x i + a 0 * z i|)) := (Real.exp_sum _ _).symm
          _ = Real.exp ((N : ℝ) * A' + C * ∑ i : Fin N, |x i + a 0 * z i|) := by
              congr 1
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, Finset.mul_sum]
      have h1 := Real.rpow_le_rpow hΦz.le hΦ_le hm0.le
      rw [← Real.exp_mul] at h1
      have hsum_tri : ∑ i : Fin N, |x i + a 0 * z i| ≤
          ∑ i : Fin N, |x i| + |a 0| * ∑ i : Fin N, |z i| := by
        calc ∑ i : Fin N, |x i + a 0 * z i|
            ≤ ∑ i : Fin N, (|x i| + |a 0| * |z i|) :=
              Finset.sum_le_sum fun i _ ↦ (abs_add_le _ _).trans (by rw [abs_mul])
          _ = ∑ i : Fin N, |x i| + |a 0| * ∑ i : Fin N, |z i| := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
      have hex : ((N : ℝ) * A' + C * ∑ i : Fin N, |x i + a 0 * z i|) * m 0 ≤
          (m 0 * ((N : ℝ) * A' + C * ∑ i : Fin N, |x i|)) +
            m 0 * C * |a 0| * ∑ i : Fin N, |z i| := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_tri hG_φ.2.1) hm0.le
        linarith
      exact h1.trans ((Real.exp_le_exp.mpr hex).trans_eq (Real.exp_add _ _))
    have heq : (fun z : Fin N → ℝ ↦ Real.Gamma (1 - α) * W z ^ α) =
        fun z ↦ (Real.Gamma (1 - α) * t ^ m 0 * τ' ^ α) *
          Φ (fun i ↦ x i + a 0 * z i) ^ m 0 := by
      ext z; rw [hW_rpow]; ring
    rw [heq]
    exact hΦ_int.const_mul _
  have hF_int (b₀ : ℕ) (hb₀ : 1 ≤ b₀) :=
    ruelleProd_outer_integrable N m a hm hG_φ x t ht b₀ hb₀
  have h_sub_u (b₀ : ℕ) (hb₀ : 1 ≤ b₀) (z : Fin N → ℝ) :
      (1 - ∫ u : ℝ, Real.exp (-(t * paretoWeight (m 0) b₀ u *
          Φ (fun i ↦ x i + a 0 * z i)) ^ γ * τ')
        ∂unitIntervalMeasure) =
        ∫ u in Set.Ioo (0 : ℝ) 1, (1 - Real.exp (-W z * paretoWeight α b₀ u)) := by
    have hz_meas : Measurable (fun u : ℝ ↦
        Real.exp (-(t * paretoWeight (m 0) b₀ u *
          Φ (fun i ↦ x i + a 0 * z i)) ^ γ * τ')) := by
      have hw : Measurable (fun u : ℝ ↦ paretoWeight (m 0) b₀ u) :=
        (measurable_const.mul measurable_id).pow_const (-1 / m 0)
      exact Real.measurable_exp.comp
        (((((measurable_const.mul hw).mul measurable_const).pow_const γ).neg).mul
          measurable_const)
    have hz_int : Integrable (fun u : ℝ ↦
        Real.exp (-(t * paretoWeight (m 0) b₀ u * Φ (fun i ↦ x i + a 0 * z i)) ^ γ * τ'))
        unitIntervalMeasure := by
      refine Integrable.of_bound hz_meas.aestronglyMeasurable 1
        (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have hw := paretoWeight_pos (α := m 0) hb₀ hu.1
      have hφ := hΦ_pos (fun i ↦ x i + a 0 * z i)
      have hnn : 0 ≤ (t * paretoWeight (m 0) b₀ u *
          Φ (fun i ↦ x i + a 0 * z i)) ^ γ * τ' :=
        mul_nonneg (Real.rpow_nonneg (mul_nonneg (mul_nonneg ht.le hw.le) hφ.le) _) hτ'_pos.le
      rw [neg_mul]
      linarith
    have hsub_eq : 1 - ∫ u : ℝ,
        Real.exp (-(t * paretoWeight (m 0) b₀ u * Φ (fun i ↦ x i + a 0 * z i)) ^ γ * τ')
        ∂unitIntervalMeasure =
        ∫ u : ℝ, (1 - Real.exp (-(t * paretoWeight (m 0) b₀ u *
          Φ (fun i ↦ x i + a 0 * z i)) ^ γ * τ'))
        ∂unitIntervalMeasure := by
      rw [integral_sub (integrable_const (1 : ℝ)) hz_int, integral_const, probReal_univ, one_smul]
    rw [hsub_eq]
    simp only [unitIntervalMeasure_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hw := paretoWeight_pos (α := m 0) hb₀ hu.1
    have hφ := hΦ_pos (fun i ↦ x i + a 0 * z i)
    have hmul_eq : (t * paretoWeight (m 0) b₀ u * Φ (fun i ↦ x i + a 0 * z i)) ^ γ * τ' =
        W z * paretoWeight α b₀ u := by
      rw [show t * paretoWeight (m 0) b₀ u * Φ (fun i ↦ x i + a 0 * z i) =
            (t * Φ (fun i ↦ x i + a 0 * z i)) * paretoWeight (m 0) b₀ u by ring,
        Real.mul_rpow (mul_pos ht hφ).le hw.le, paretoWeight_rpow_eq' (m 0) γ hb₀ hu.1]
      dsimp only [W, α]; ring
    rw [neg_mul, hmul_eq, ← neg_mul]
  have hF_rew (b₀ : ℕ) (hb₀ : 1 ≤ b₀) :
      (b₀ : ℝ) * (1 - I_fn b₀) =
        ∫ z : Fin N → ℝ, ((b₀ : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
          (1 - Real.exp (-W z * paretoWeight α b₀ u))) ∂μG := by
    have hI_eq : I_fn b₀ =
        ∫ z : Fin N → ℝ, (∫ u : ℝ,
          Real.exp (-(t * paretoWeight (m 0) b₀ u * Φ (fun i ↦ x i + a 0 * z i)) ^ γ * τ')
          ∂unitIntervalMeasure) ∂μG := by
      dsimp only [I_fn]
      rw [← integral_prod _ (hF_int b₀ hb₀), integral_prod_symm _ (hF_int b₀ hb₀)]
    have h1_eq : (1 : ℝ) - I_fn b₀ =
        ∫ z : Fin N → ℝ, (1 - ∫ u : ℝ,
          Real.exp (-(t * paretoWeight (m 0) b₀ u * Φ (fun i ↦ x i + a 0 * z i)) ^ γ * τ')
          ∂unitIntervalMeasure) ∂μG := by
      rw [hI_eq, integral_sub (integrable_const (1 : ℝ)) (hF_int b₀ hb₀).integral_prod_right,
        integral_const, probReal_univ, one_smul]
    have hcm : (b₀ : ℝ) * ∫ z : Fin N → ℝ, (1 - ∫ u : ℝ,
          Real.exp (-(t * paretoWeight (m 0) b₀ u * Φ (fun i ↦ x i + a 0 * z i)) ^ γ * τ')
          ∂unitIntervalMeasure) ∂μG =
        ∫ z : Fin N → ℝ, (b₀ : ℝ) * (1 - ∫ u : ℝ,
          Real.exp (-(t * paretoWeight (m 0) b₀ u * Φ (fun i ↦ x i + a 0 * z i)) ^ γ * τ')
          ∂unitIntervalMeasure) ∂μG :=
      (integral_const_mul (b₀ : ℝ) _).symm
    have hfn_eq : (fun z : Fin N → ℝ ↦ (b₀ : ℝ) * (1 - ∫ u : ℝ,
          Real.exp (-(t * paretoWeight (m 0) b₀ u * Φ (fun i ↦ x i + a 0 * z i)) ^ γ * τ')
          ∂unitIntervalMeasure)) =
        fun z : Fin N → ℝ ↦ (b₀ : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
          (1 - Real.exp (-W z * paretoWeight α b₀ u)) :=
      funext fun z ↦ congrArg ((b₀ : ℝ) * ·) (h_sub_u b₀ hb₀ z)
    rw [h1_eq, hcm, hfn_eq]
  let f_z : ℕ → (Fin N → ℝ) → ℝ := fun n z ↦
    ((n + 1 : ℕ) : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
      (1 - Real.exp (-W z * paretoWeight α (n + 1) u))
  have hf_z_meas (n : ℕ) : AEStronglyMeasurable (f_z n) μG := by
    have h1 := (hF_int (n + 1) (by omega)).integral_prod_right
    have heq : f_z n =ᵐ[μG] fun z ↦
        ((n + 1 : ℕ) : ℝ) * (1 - ∫ u : ℝ,
          Real.exp (-(t * paretoWeight (m 0) (n + 1) u *
            Φ (fun i ↦ x i + a 0 * z i)) ^ γ * τ')
          ∂unitIntervalMeasure) := by
      refine ae_of_all _ fun z ↦ ?_
      dsimp only [f_z]
      rw [h_sub_u (n + 1) (by omega) z]
    exact (((integrable_const (1 : ℝ)).sub h1).const_mul
      ((n + 1 : ℕ) : ℝ)).aestronglyMeasurable.congr heq.symm
  have hf_z_bound (n : ℕ) :
      ∀ᵐ z ∂μG, ‖f_z n z‖ ≤ Real.Gamma (1 - α) * W z ^ α := by
    refine ae_of_all _ fun z ↦ ?_
    have hnn : 0 ≤ f_z n z := by
      refine mul_nonneg (Nat.cast_nonneg _) (setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_)
      have hw := paretoWeight_pos (α := α) (by omega : 1 ≤ n + 1) hu.1
      linarith [Real.exp_le_one_iff.mpr (by nlinarith [hW_pos z] :
        -W z * paretoWeight α (n + 1) u ≤ 0)]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact pareto_zero_moment_le hα0 hα1 (by omega : 1 ≤ n + 1) (hW_pos z).le
  have hf_z_lim : ∀ᵐ z ∂μG,
      Tendsto (fun n : ℕ ↦ f_z n z) atTop (𝓝 (Real.Gamma (1 - α) * W z ^ α)) := by
    refine ae_of_all _ fun z ↦ ?_
    exact (tendsto_pareto_zero_moment hα0 hα1 (hW_pos z).le).comp (tendsto_add_atTop_nat 1)
  have hdom := tendsto_integral_of_dominated_convergence _ hf_z_meas hW_dom hf_z_bound hf_z_lim
  have hlim_val :
      ∫ z : Fin N → ℝ, Real.Gamma (1 - α) * W z ^ α ∂μG =
        (t * ∏ i : Fin N, cascadeExp m a G (x i)) ^ topWeight (k + 1) m *
          ruelleTau (k + 1) m := by
    have heq : (fun z : Fin N → ℝ ↦ Real.Gamma (1 - α) * W z ^ α) =
        fun z ↦ (Real.Gamma (1 - α) * τ' ^ α * t ^ m 0) *
          ∏ i : Fin N, φ (x i + a 0 * z i) ^ m 0 := by
      ext z
      rw [hW_rpow]
      dsimp only [Φ]
      rw [prod_rpow_eq Finset.univ _ (m 0) (fun i _ ↦ (admissibleLeaf_pos hG_φ _).le)]
      ring
    rw [heq, integral_const_mul,
      MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun i (zi : ℝ) ↦ φ (x i + a 0 * zi) ^ m 0)]
    have hcas_eq (i : Fin N) : cascadeExp m a G (x i) ^ m 0 =
        ∫ zi : ℝ, φ (x i + a 0 * zi) ^ m 0 ∂gaussianReal 0 1 := by
      have hcas_nn : 0 ≤ ∫ zi : ℝ, φ (x i + a 0 * zi) ^ m 0 ∂gaussianReal 0 1 :=
        integral_nonneg fun zi ↦ Real.rpow_nonneg (admissibleLeaf_pos hG_φ _).le _
      have hcas_def : cascadeExp m a G (x i) =
          (∫ zi : ℝ, φ (x i + a 0 * zi) ^ m 0 ∂gaussianReal 0 1) ^ (1 / m 0) := rfl
      rw [hcas_def, ← Real.rpow_mul hcas_nn, one_div_mul_cancel hm0.ne', Real.rpow_one]
    simp_rw [← hcas_eq]
    have hcas_nn (i : Fin N) : 0 ≤ cascadeExp m a G (x i) :=
      Real.rpow_nonneg (integral_nonneg fun zi ↦
        Real.rpow_nonneg (admissibleLeaf_pos hG_φ _).le _) _
    rw [← prod_rpow_eq Finset.univ _ (m 0) (fun i _ ↦ hcas_nn i)]
    simp only [topWeight_succ, ruelleTau_succ]
    rw [Real.mul_rpow ht.le (Finset.prod_nonneg fun i _ ↦ hcas_nn i)]
    dsimp only [α, τ', m']
    ring
  rw [hlim_val] at hdom
  have hten_b : Tendsto (fun b₀ : ℕ ↦ (b₀ : ℝ) * (1 - I_fn b₀)) atTop
      (𝓝 ((t * ∏ i : Fin N, cascadeExp m a G (x i)) ^ topWeight (k + 1) m *
        ruelleTau (k + 1) m)) := by
    rw [Metric.tendsto_atTop] at hdom ⊢
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := hdom ε hε
    refine ⟨M₀ + 1, fun b₀ hb₀ ↦ ?_⟩
    have hbm : M₀ ≤ b₀ - 1 := by omega
    have hfeq : (fun z : Fin N → ℝ ↦ (b₀ : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1,
          (1 - Real.exp (-W z * paretoWeight α b₀ u))) = f_z (b₀ - 1) :=
      funext fun z ↦ by
        dsimp only [f_z]
        rw [show b₀ - 1 + 1 = b₀ by omega]
    have hdist_eq : dist ((b₀ : ℝ) * (1 - I_fn b₀))
          ((t * ∏ i : Fin N, cascadeExp m a G (x i)) ^ topWeight (k + 1) m *
            ruelleTau (k + 1) m) =
        dist (∫ z : Fin N → ℝ, f_z (b₀ - 1) z ∂μG)
          ((t * ∏ i : Fin N, cascadeExp m a G (x i)) ^ topWeight (k + 1) m *
            ruelleTau (k + 1) m) := by
      rw [hF_rew b₀ (by omega), hfeq]
    rw [hdist_eq]
    exact hM₀ (b₀ - 1) hbm
  have hexp_lim := tendsto_one_sub_div_pow_sub hten_b 0
  rw [← neg_mul] at hexp_lim
  refine hexp_lim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with b₀ hb₀
  have hb0p : (b₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : 1 - (b₀ : ℝ) * (1 - I_fn b₀) / (b₀ : ℝ) = I_fn b₀ := by
    field_simp [hb0p]; ring
  rw [Nat.sub_zero, hdiv]

private lemma ruelleProd_laplace_inner_step (N : ℕ) {k : ℕ} (m a : Fin (k + 1) → ℝ)
    {G : ℝ → ℝ} {A C A' : ℝ} (hm : StrictRuelleWeights m) (hG : AdmissibleLeaf G A C)
    (hG_φ : AdmissibleLeaf (cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G) A' C)
    (x : Fin N → ℝ) (t : ℝ) (ht : 0 < t) (b₀ : ℕ) (hb₀ : 1 ≤ b₀)
    (hIH : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ z : Fin N → ℝ,
      IteratedLim k
        (fun bTail ↦ ∫ ω' : RuelleProdState N k bTail,
          Real.exp (-(t * paretoWeight (m 0) b₀ u) *
            ruelleTreeZProd N (fun r ↦ m r.succ) (fun r ↦ a r.succ) bTail G
              (fun i ↦ x i + a 0 * z i) ω'.1 ω'.2)
          ∂ruelleProdMeasure N k bTail)
        (Real.exp (-(t * paretoWeight (m 0) b₀ u *
          ∏ i : Fin N, cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G
            (x i + a 0 * z i)) ^
          topWeight k (fun r ↦ m r.succ) * ruelleTau k (fun r ↦ m r.succ)))) :
    IteratedLim k
      (fun bTail ↦ ∫ ω : RuelleProdState N (k + 1) (Fin.cons b₀ bTail),
        Real.exp (-t * ruelleTreeZProd N m a (Fin.cons b₀ bTail) G x ω.1 ω.2)
        ∂ruelleProdMeasure N (k + 1) (Fin.cons b₀ bTail))
      ((∫ u : ℝ, (∫ z : Fin N → ℝ,
        Real.exp (-(t * paretoWeight (m 0) b₀ u *
          ∏ i : Fin N, cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ) G
            (x i + a 0 * z i)) ^
          topWeight k (fun r ↦ m r.succ) * ruelleTau k (fun r ↦ m r.succ))
        ∂(Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)) ∂unitIntervalMeasure) ^ b₀) := by
  let m' : Fin k → ℝ := fun r ↦ m r.succ
  let a' : Fin k → ℝ := fun r ↦ a r.succ
  have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
  set γ : ℝ := topWeight k m'
  set τ' : ℝ := ruelleTau k m'
  let μG : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  let φ := cascadeExp m' a' G
  have hw_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < t * paretoWeight (m 0) b₀ u :=
    fun u hu ↦ mul_pos ht (paretoWeight_pos (α := m 0) hb₀ hu.1)
  let f_sub : (Fin k → ℕ) → ℝ × (Fin N → ℝ) → ℝ := fun bTail p ↦
    ∫ ω' : RuelleProdState N k bTail,
      Real.exp (-(t * paretoWeight (m 0) b₀ p.1) *
        ruelleTreeZProd N m' a' bTail G (fun i ↦ x i + a 0 * p.2 i) ω'.1 ω'.2)
      ∂ruelleProdMeasure N k bTail
  let g_lim : ℝ × (Fin N → ℝ) → ℝ := fun p ↦
    Real.exp (-(t * paretoWeight (m 0) b₀ p.1 *
      ∏ i : Fin N, φ (x i + a 0 * p.2 i)) ^ γ * τ')
  have h_assoc_int : ∀ bTail : Fin k → ℕ, (∀ r, 1 ≤ bTail r) →
      Integrable (fun q : (ℝ × (Fin N → ℝ)) × RuelleProdState N k bTail ↦
        Real.exp (-t * paretoWeight (m 0) b₀ q.1.1 *
          ruelleTreeZProd N m' a' bTail G (fun i ↦ x i + a 0 * q.1.2 i) q.2.1 q.2.2))
        ((unitIntervalMeasure.prod μG).prod (ruelleProdMeasure N k bTail)) := by
    intro bTail hbTail
    have hw : Measurable (fun q : (ℝ × (Fin N → ℝ)) × RuelleProdState N k bTail ↦
        paretoWeight (m 0) b₀ q.1.1) :=
      (measurable_const.mul (measurable_fst.comp measurable_fst)).pow_const (-1 / m 0)
    have harg : Measurable (fun q : (ℝ × (Fin N → ℝ)) × RuelleProdState N k bTail ↦
        ((fun i : Fin N ↦ x i + a 0 * q.1.2 i), q.2)) := by
      refine (measurable_pi_iff.mpr fun i ↦ ?_).prodMk measurable_snd
      exact measurable_const.add
        (measurable_const.mul ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))
    have hZ : Measurable (fun q : (ℝ × (Fin N → ℝ)) × RuelleProdState N k bTail ↦
        ruelleTreeZProd N m' a' bTail G (fun i ↦ x i + a 0 * q.1.2 i) q.2.1 q.2.2) :=
      (measurable_ruelleTreeZProd_pair N m' a' bTail hG.1).comp harg
    have hm_fn : Measurable (fun q : (ℝ × (Fin N → ℝ)) × RuelleProdState N k bTail ↦
        Real.exp (-t * paretoWeight (m 0) b₀ q.1.1 *
          ruelleTreeZProd N m' a' bTail G (fun i ↦ x i + a 0 * q.1.2 i) q.2.1 q.2.2)) :=
      Real.measurable_exp.comp ((measurable_const.mul hw).mul hZ)
    refine Integrable.of_bound hm_fn.aestronglyMeasurable 1 ?_
    have h1 : ∀ᵐ q ∂((unitIntervalMeasure.prod μG).prod (ruelleProdMeasure N k bTail)),
        q.1.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo))
    have h2 : ∀ᵐ q ∂((unitIntervalMeasure.prod μG).prod (ruelleProdMeasure N k bTail)),
        RuelleProdGood q.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_ruelleProdGood N bTail)
    filter_upwards [h1, h2] with q hq1 hq2
    have hwq := paretoWeight_pos (α := m 0) hb₀ hq1.1
    have hzq := ruelleTreeZProd_pos_of_good N m' a' bTail (admissibleLeaf_pos hG) hbTail
      (fun i ↦ x i + a 0 * q.1.2 i) hq2 q.2.2
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [mul_pos hwq hzq]
  have hf_sub_eq : ∀ bTail : Fin k → ℕ, f_sub bTail = fun p : ℝ × (Fin N → ℝ) ↦
      ∫ ω' : RuelleProdState N k bTail,
        Real.exp (-t * paretoWeight (m 0) b₀ p.1 *
          ruelleTreeZProd N m' a' bTail G (fun i ↦ x i + a 0 * p.2 i) ω'.1 ω'.2)
        ∂ruelleProdMeasure N k bTail := by
    intro bTail; ext p; dsimp only [f_sub]
    refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
    simp only [neg_mul]
  have hmeas_bTail : ∀ bTail : Fin k → ℕ, (∀ r, 1 ≤ bTail r) →
      AEStronglyMeasurable (f_sub bTail) (unitIntervalMeasure.prod μG) := by
    intro bTail hbTail
    rw [hf_sub_eq bTail]
    exact (h_assoc_int bTail hbTail).integral_prod_left.aestronglyMeasurable
  have hbound_bTail : ∀ bTail : Fin k → ℕ, (∀ r, 1 ≤ bTail r) →
      ∀ᵐ p ∂(unitIntervalMeasure.prod μG), ‖f_sub bTail p‖ ≤ 1 := by
    intro bTail hbTail
    have h1 : ∀ᵐ p ∂(unitIntervalMeasure.prod μG), p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h1] with p hp
    have hnn : 0 ≤ f_sub bTail p := integral_nonneg fun ω' ↦ (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hint := integrable_ruelleTreeZProd_exp_neg m' a' bTail hG.1 (admissibleLeaf_pos hG) hbTail
      (fun i ↦ x i + a 0 * p.2 i) (hw_pos p.1 hp).le
    refine (integral_mono_ae hint (integrable_const_ruelleProd N bTail 1) ?_).trans_eq ?_
    · filter_upwards [ae_ruelleTreeZProd_pos N m' a' bTail (admissibleLeaf_pos hG) hbTail
        (fun i ↦ x i + a 0 * p.2 i)] with ω' hω'
      rw [Real.exp_le_one_iff]
      nlinarith [hw_pos p.1 hp]
    · exact integral_const_ruelleProd N bTail 1
  have hae_lim : ∀ᵐ p ∂(unitIntervalMeasure.prod μG),
      IteratedLim k (fun bTail ↦ f_sub bTail p) (g_lim p) := by
    have h1 : ∀ᵐ p ∂(unitIntervalMeasure.prod μG), p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h1] with p hp
    exact hIH p.1 hp p.2
  have hiter_prod := iteratedLim_integral_of_dominated hmeas_bTail
    (integrable_const (1 : ℝ)) hbound_bTail hae_lim
  have hiter_pow := iteratedLim_pow b₀ hiter_prod
  have h_lim_eq : ∫ p : ℝ × (Fin N → ℝ), g_lim p ∂(unitIntervalMeasure.prod μG) =
      ∫ u : ℝ, (∫ z : Fin N → ℝ, g_lim (u, z) ∂μG) ∂unitIntervalMeasure :=
    integral_prod _ (ruelleProd_outer_integrable N m a hm hG_φ x t ht b₀ hb₀)
  rw [h_lim_eq] at hiter_pow
  refine iteratedLim_congr (fun bTail hbTail ↦ ?_) hiter_pow
  have hb_cons : PosBranching (Fin.cons b₀ bTail) := Fin.cases hb₀ hbTail
  have heq_LHS := ruelleProd_exp_neg_succ_eq m a (Fin.cons b₀ bTail)
    hG.1 (admissibleLeaf_pos hG) hb_cons x ht.le
  have hsucc_eq : Fin.cons b₀ bTail ∘ Fin.succ = bTail := by ext r; simp
  rw [Fin.cons_zero, hsucc_eq] at heq_LHS
  have hprod_eq :
      (∫ p : ℝ × (Fin N → ℝ), f_sub bTail p ∂(unitIntervalMeasure.prod μG)) =
      ∫ u : ℝ, ∫ z : Fin N → ℝ, ∫ ω' : RuelleProdState N k bTail,
        Real.exp (-t * paretoWeight (m 0) b₀ u *
          ruelleTreeZProd N m' a' bTail G (fun i ↦ x i + a 0 * z i) ω'.1 ω'.2)
        ∂ruelleProdMeasure N k bTail ∂μG ∂unitIntervalMeasure := by
    rw [hf_sub_eq bTail, integral_prod _ (h_assoc_int bTail hbTail).integral_prod_left]
  rw [← hprod_eq] at heq_LHS
  exact heq_LHS.symm

private lemma ruelleProd_laplace_iteratedLim_pos (N : ℕ) :
    ∀ {k : ℕ} (m a : Fin k → ℝ) {G : ℝ → ℝ} {A C : ℝ},
      StrictRuelleWeights m → AdmissibleLeaf G A C →
        ∀ (x : Fin N → ℝ) (t : ℝ), 0 < t →
        IteratedLim k
          (fun B ↦ ∫ ω : RuelleProdState N k B,
            Real.exp (-t * ruelleTreeZProd N m a B G x ω.1 ω.2)
            ∂ruelleProdMeasure N k B)
          (Real.exp (-(t * cascadeExpVec N m a G x) ^ topWeight k m * ruelleTau k m))
  | 0, m, a, G, _, _, _, _, x, t, _ => by
      simp only [IteratedLim, ruelleTreeZProd_zero, cascadeExpVec_zero, topWeight_zero,
        ruelleTau_zero, Real.rpow_one, mul_one]
      rw [integral_const_ruelleProd]
      ring_nf
  | k + 1, m, a, G, A, C, hm, hG, x, t, ht => by
      let m' : Fin k → ℝ := fun r ↦ m r.succ
      let a' : Fin k → ℝ := fun r ↦ a r.succ
      have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
      have hm_nn : ∀ r : Fin k, 0 < m' r ∧ m' r ≤ 1 :=
        fun r ↦ ⟨(hm'.1 r).1, (hm'.1 r).2.le⟩
      have hm0_nn : ∀ r : Fin (k + 1), 0 < m r ∧ m r ≤ 1 :=
        fun r ↦ ⟨(hm.1 r).1, (hm.1 r).2.le⟩
      obtain ⟨A', hG_φ⟩ := admissibleLeaf_cascadeExp m' a' G hm_nn hG
      have hfac : cascadeExpVec N m a G x = ∏ i : Fin N, cascadeExp m a G (x i) :=
        cascadeExpVec_eq_prod N m a hm0_nn hG x
      rw [hfac]
      refine ⟨_, ruelleProd_laplace_outer_step N m a hm hG_φ x t ht, fun b₀ hb₀ ↦ ?_⟩
      refine ruelleProd_laplace_inner_step N m a hm hG hG_φ x t ht b₀ hb₀ fun u hu z ↦ ?_
      have hsub := ruelleProd_laplace_iteratedLim_pos N m' a' hm' hG (fun i ↦ x i + a 0 * z i)
        (t * paretoWeight (m 0) b₀ u) (mul_pos ht (paretoWeight_pos (α := m 0) hb₀ hu.1))
      have hfac_sub :
          cascadeExpVec N m' a' G (fun i ↦ x i + a 0 * z i) =
            ∏ i : Fin N, cascadeExp m' a' G (x i + a 0 * z i) :=
        cascadeExpVec_eq_prod N m' a' hm_nn hG (fun i ↦ x i + a 0 * z i)
      rwa [hfac_sub] at hsub

/-- Limiting Laplace transform of the finite-`B` product Ruelle cascade along `IteratedLim k`. -/
theorem ruelleProd_laplace_iteratedLim (N : ℕ) {k : ℕ} (m a : Fin k → ℝ)
    {G : ℝ → ℝ} {A C : ℝ} (hm : StrictRuelleWeights m) (hG : AdmissibleLeaf G A C)
    (x : Fin N → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    IteratedLim k
      (fun B ↦ ∫ ω : RuelleProdState N k B,
        Real.exp (-t * ruelleTreeZProd N m a B G x ω.1 ω.2)
        ∂ruelleProdMeasure N k B)
      (Real.exp (-(t * cascadeExpVec N m a G x) ^ topWeight k m * ruelleTau k m)) := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · have hlim : IteratedLim k (fun _ : Fin k → ℕ ↦ (1 : ℝ))
        (Real.exp (-(0 * cascadeExpVec N m a G x) ^ topWeight k m * ruelleTau k m)) := by
      simpa [Real.zero_rpow (topWeight_pos hm).ne'] using iteratedLim_const k (1 : ℝ)
    exact iteratedLim_congr (fun B _ ↦ by
      simp) hlim
  · exact ruelleProd_laplace_iteratedLim_pos N m a hm hG x t htpos

end ProdLaplaceLimit

/-! ### Frullani log-ratio limit and mixed $p$-spin specialization -/

section ProdLogRatioLimit

private lemma frullani_scaled_rpow_integral' {γ τ L₁ L₂ : ℝ}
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

/-- Iterated limit of `𝔼[log ruelleTreeZProd(G₁) - log ruelleTreeZProd(G₂)]` along
`IteratedLim k`: equal to `log (cascadeExpVec G₁) - log (cascadeExpVec G₂)`. -/
theorem ruelleProd_log_ratio_iteratedLim (N : ℕ) {k : ℕ} (m a : Fin k → ℝ)
    {G₁ G₂ : ℝ → ℝ} {A₁ C₁ A₂ C₂ : ℝ} (hm : StrictRuelleWeights m)
    (hG₁ : AdmissibleLeaf G₁ A₁ C₁) (hG₂ : AdmissibleLeaf G₂ A₂ C₂)
    (x : Fin N → ℝ) :
    IteratedLim k
      (fun B ↦ ∫ ω : RuelleProdState N k B,
          (Real.log (ruelleTreeZProd N m a B G₁ x ω.1 ω.2) -
            Real.log (ruelleTreeZProd N m a B G₂ x ω.1 ω.2))
        ∂ruelleProdMeasure N k B)
      (Real.log (cascadeExpVec N m a G₁ x) - Real.log (cascadeExpVec N m a G₂ x)) := by
  obtain ⟨D₁, hD₁_nn, h₁_small⟩ := ruelleProd_one_sub_exp_le N m a hm hG₁
  obtain ⟨D₂, hD₂_nn, h₂_small⟩ := ruelleProd_one_sub_exp_le N m a hm hG₂
  obtain ⟨K₁, M₁, hK₁_nn, hM₁_nn, h₁_large⟩ :=
    ruelleProd_exp_neg_le N m a hm hG₁ 1 zero_le_one
  obtain ⟨K₂, M₂, hK₂_nn, hM₂_nn, h₂_large⟩ :=
    ruelleProd_exp_neg_le N m a hm hG₂ 1 zero_le_one
  set γ : ℝ := topWeight k m
  have hγ_pos : 0 < γ := topWeight_pos hm
  set τ : ℝ := ruelleTau k m
  have hτ_pos : 0 < τ := ruelleTau_pos hm
  have hm_nn : ∀ r : Fin k, 0 < m r ∧ m r ≤ 1 := fun r ↦ ⟨(hm.1 r).1, (hm.1 r).2.le⟩
  obtain ⟨A₁', hφ₁⟩ := admissibleLeaf_cascadeExp m a G₁ hm_nn hG₁
  obtain ⟨A₂', hφ₂⟩ := admissibleLeaf_cascadeExp m a G₂ hm_nn hG₂
  set L₁ : ℝ := cascadeExpVec N m a G₁ x
  set L₂ : ℝ := cascadeExpVec N m a G₂ x
  have hL₁_pos : 0 < L₁ := by
    dsimp only [L₁]
    rw [cascadeExpVec_eq_prod N m a hm_nn hG₁ x]
    exact Finset.prod_pos fun i _ ↦ admissibleLeaf_pos hφ₁ (x i)
  have hL₂_pos : 0 < L₂ := by
    dsimp only [L₂]
    rw [cascadeExpVec_eq_prod N m a hm_nn hG₂ x]
    exact Finset.prod_pos fun i _ ↦ admissibleLeaf_pos hφ₂ (x i)
  set c_lo : ℝ :=
    D₁ * Real.exp (C₁ * ∑ i : Fin N, |x i|) + D₂ * Real.exp (C₂ * ∑ i : Fin N, |x i|)
  have hc_lo_nn : 0 ≤ c_lo := add_nonneg (mul_nonneg hD₁_nn (Real.exp_pos _).le)
    (mul_nonneg hD₂_nn (Real.exp_pos _).le)
  set c_hi : ℝ :=
    K₁ * Real.exp (M₁ * ∑ i : Fin N, |x i|) + K₂ * Real.exp (M₂ * ∑ i : Fin N, |x i|)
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
    (∫ ω : RuelleProdState N k B, Real.exp (-s * ruelleTreeZProd N m a B G₂ x ω.1 ω.2)
        ∂ruelleProdMeasure N k B -
     ∫ ω : RuelleProdState N k B, Real.exp (-s * ruelleTreeZProd N m a B G₁ x ω.1 ω.2)
        ∂ruelleProdMeasure N k B) / s
  have h_all_B : ∀ B : Fin k → ℕ, (∀ r, 1 ≤ B r) →
      ((∫ ω : RuelleProdState N k B,
          (Real.log (ruelleTreeZProd N m a B G₁ x ω.1 ω.2) -
            Real.log (ruelleTreeZProd N m a B G₂ x ω.1 ω.2))
        ∂ruelleProdMeasure N k B) = ∫ s in Set.Ioi (0 : ℝ), F_B B s) ∧
      AEStronglyMeasurable (F_B B) μ_s ∧
      ∀ᵐ s ∂μ_s, ‖F_B B s‖ ≤ bound s := by
    intro B hB
    let Z₁ : RuelleProdState N k B → ℝ := fun ω ↦ ruelleTreeZProd N m a B G₁ x ω.1 ω.2
    let Z₂ : RuelleProdState N k B → ℝ := fun ω ↦ ruelleTreeZProd N m a B G₂ x ω.1 ω.2
    let H : ℝ × RuelleProdState N k B → ℝ := fun q ↦
      (Real.exp (-q.1 * Z₂ q.2) - Real.exp (-q.1 * Z₁ q.2)) / q.1
    let G_dom : ℝ × RuelleProdState N k B → ℝ := fun q ↦
      if q.1 ≤ 1 then
        (1 - Real.exp (-q.1 * Z₁ q.2)) / q.1 + (1 - Real.exp (-q.1 * Z₂ q.2)) / q.1
      else
        (Real.exp (-q.1 * Z₁ q.2) + Real.exp (-q.1 * Z₂ q.2)) / q.1
    have hZ₁_meas : Measurable Z₁ := measurable_ruelleTreeZProd N m a B hG₁.1 x
    have hZ₂_meas : Measurable Z₂ := measurable_ruelleTreeZProd N m a B hG₂.1 x
    have hH_meas : Measurable H :=
      ((Real.measurable_exp.comp (measurable_fst.neg.mul (hZ₂_meas.comp measurable_snd))).sub
        (Real.measurable_exp.comp (measurable_fst.neg.mul (hZ₁_meas.comp measurable_snd)))).div
        measurable_fst
    have hG_dom_meas : Measurable G_dom := by
      have hm1 : Measurable (fun q : ℝ × RuelleProdState N k B ↦
          (1 - Real.exp (-q.1 * Z₁ q.2)) / q.1 + (1 - Real.exp (-q.1 * Z₂ q.2)) / q.1) :=
        ((measurable_const.sub (Real.measurable_exp.comp
            (measurable_fst.neg.mul (hZ₁_meas.comp measurable_snd)))).div measurable_fst).add
          ((measurable_const.sub (Real.measurable_exp.comp
            (measurable_fst.neg.mul (hZ₂_meas.comp measurable_snd)))).div measurable_fst)
      have hm2 : Measurable (fun q : ℝ × RuelleProdState N k B ↦
          (Real.exp (-q.1 * Z₁ q.2) + Real.exp (-q.1 * Z₂ q.2)) / q.1) :=
        ((Real.measurable_exp.comp (measurable_fst.neg.mul (hZ₁_meas.comp measurable_snd))).add
          (Real.measurable_exp.comp (measurable_fst.neg.mul (hZ₂_meas.comp measurable_snd)))).div
          measurable_fst
      exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hm1 hm2
    have hae_pair : ∀ᵐ q ∂(μ_s.prod (ruelleProdMeasure N k B)),
        q.1 ∈ Set.Ioi (0 : ℝ) ∧ RuelleProdGood q.2 := by
      have h1 : ∀ᵐ q ∂(μ_s.prod (ruelleProdMeasure N k B)), q.1 ∈ Set.Ioi (0 : ℝ) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      have h2 : ∀ᵐ q ∂(μ_s.prod (ruelleProdMeasure N k B)), RuelleProdGood q.2 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_ruelleProdGood N B)
      exact h1.and h2
    have hs_dom_int : ∀ s ∈ Set.Ioi (0 : ℝ),
        Integrable (fun ω : RuelleProdState N k B ↦ G_dom (s, ω)) (ruelleProdMeasure N k B) ∧
          ∫ ω : RuelleProdState N k B, G_dom (s, ω) ∂ruelleProdMeasure N k B ≤ bound s := by
      intro s hs
      have hs0 : 0 < s := hs
      have hi1 := integrable_ruelleTreeZProd_exp_neg m a B hG₁.1 (admissibleLeaf_pos hG₁)
        hB x hs0.le
      have hi2 := integrable_ruelleTreeZProd_exp_neg m a B hG₂.1 (admissibleLeaf_pos hG₂)
        hB x hs0.le
      by_cases hs1 : s ≤ 1
      · have hi1' :
            Integrable (fun ω ↦ 1 - Real.exp (-s * Z₁ ω)) (ruelleProdMeasure N k B) :=
          (integrable_const_ruelleProd N B 1).sub hi1
        have hi2' : Integrable (fun ω ↦ 1 - Real.exp (-s * Z₂ ω)) (ruelleProdMeasure N k B) :=
          (integrable_const_ruelleProd N B 1).sub hi2
        have hint : Integrable (fun ω ↦ G_dom (s, ω)) (ruelleProdMeasure N k B) := by
          have heq : (fun ω ↦ G_dom (s, ω)) = fun ω ↦
              ((1 - Real.exp (-s * Z₁ ω)) + (1 - Real.exp (-s * Z₂ ω))) / s := by
            ext ω; dsimp only [G_dom]; simp only [hs1, ↓reduceIte]; ring
          rw [heq]
          exact (hi1'.add hi2').div_const s
        refine ⟨hint, ?_⟩
        have hval : ∫ ω, G_dom (s, ω) ∂ruelleProdMeasure N k B =
            ((∫ ω, (1 - Real.exp (-s * Z₁ ω)) ∂ruelleProdMeasure N k B) +
              (∫ ω, (1 - Real.exp (-s * Z₂ ω)) ∂ruelleProdMeasure N k B)) / s := by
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
        calc (∫ ω, 1 - Real.exp (-s * Z₁ ω) ∂ruelleProdMeasure N k B) +
              (∫ ω, 1 - Real.exp (-s * Z₂ ω) ∂ruelleProdMeasure N k B)
            ≤ D₁ * Real.exp (C₁ * ∑ i : Fin N, |x i|) * s ^ γ +
                D₂ * Real.exp (C₂ * ∑ i : Fin N, |x i|) * s ^ γ := by linarith
          _ = c_lo * (s ^ (γ - 1) * s) := by rw [hs_eq]; dsimp only [c_lo]; ring
          _ = c_lo * s ^ (γ - 1) * s := by ring
      · have hint : Integrable (fun ω ↦ G_dom (s, ω)) (ruelleProdMeasure N k B) := by
          have heq : (fun ω ↦ G_dom (s, ω)) = fun ω ↦
              (Real.exp (-s * Z₁ ω) + Real.exp (-s * Z₂ ω)) / s := by
            ext ω; dsimp only [G_dom]; simp only [hs1, ↓reduceIte]
          rw [heq]
          exact (hi1.add hi2).div_const s
        refine ⟨hint, ?_⟩
        have hval : ∫ ω, G_dom (s, ω) ∂ruelleProdMeasure N k B =
            ((∫ ω, Real.exp (-s * Z₁ ω) ∂ruelleProdMeasure N k B) +
              (∫ ω, Real.exp (-s * Z₂ ω) ∂ruelleProdMeasure N k B)) / s := by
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
        calc (∫ ω, Real.exp (-s * Z₁ ω) ∂ruelleProdMeasure N k B) +
              (∫ ω, Real.exp (-s * Z₂ ω) ∂ruelleProdMeasure N k B)
            ≤ K₁ * Real.exp (M₁ * ∑ i : Fin N, |x i|) * s ^ (-1 : ℝ) +
                K₂ * Real.exp (M₂ * ∑ i : Fin N, |x i|) * s ^ (-1 : ℝ) := by linarith
          _ = c_hi * (s ^ (-2 : ℝ) * s) := by rw [hs_eq]; dsimp only [c_hi]; ring
          _ = c_hi * s ^ (-2 : ℝ) * s := by ring
    have hH_int : Integrable H (μ_s.prod (ruelleProdMeasure N k B)) := by
      refine ⟨hH_meas.aestronglyMeasurable, ?_⟩
      have hdom_lint : ∫⁻ q, ‖H q‖ₑ ∂(μ_s.prod (ruelleProdMeasure N k B)) ≤
          ∫⁻ q, ENNReal.ofReal (G_dom q) ∂(μ_s.prod (ruelleProdMeasure N k B)) := by
        refine lintegral_mono_ae (hae_pair.mono fun q hq ↦ ?_)
        have hs0 : 0 < q.1 := hq.1
        have hz1 : 0 < Z₁ q.2 :=
          ruelleTreeZProd_pos_of_good N m a B (admissibleLeaf_pos hG₁) hB x hq.2 q.2.2
        have hz2 : 0 < Z₂ q.2 :=
          ruelleTreeZProd_pos_of_good N m a B (admissibleLeaf_pos hG₂) hB x hq.2 q.2.2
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
          ∫⁻ q, ENNReal.ofReal (G_dom q) ∂(μ_s.prod (ruelleProdMeasure N k B)) < ⊤ := by
        have hprod :
            ∫⁻ q : ℝ × RuelleProdState N k B, ENNReal.ofReal (G_dom q)
              ∂(μ_s.prod (ruelleProdMeasure N k B)) =
              ∫⁻ s : ℝ, ∫⁻ ω : RuelleProdState N k B, ENNReal.ofReal (G_dom (s, ω))
                ∂ruelleProdMeasure N k B ∂μ_s :=
          lintegral_prod _ (ENNReal.measurable_ofReal.comp hG_dom_meas).aemeasurable
        rw [hprod]
        have h_inner : ∀ s ∈ Set.Ioi (0 : ℝ),
            (∫⁻ ω : RuelleProdState N k B, ENNReal.ofReal (G_dom (s, ω))
              ∂ruelleProdMeasure N k B) ≤ ENNReal.ofReal (bound s) := by
          intro s hs
          have hs0 : 0 < s := hs
          have ⟨hint_s, hle_s⟩ := hs_dom_int s hs
          have hae_nn : ∀ᵐ ω ∂ruelleProdMeasure N k B, 0 ≤ G_dom (s, ω) := by
            filter_upwards [ae_ruelleProdGood N B] with ω hω
            have hz1 :=
              ruelleTreeZProd_pos_of_good N m a B (admissibleLeaf_pos hG₁) hB x hω ω.2
            have hz2 :=
              ruelleTreeZProd_pos_of_good N m a B (admissibleLeaf_pos hG₂) hB x hω ω.2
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
            ∫⁻ ω : RuelleProdState N k B, ENNReal.ofReal (G_dom (s, ω))
              ∂ruelleProdMeasure N k B ≤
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
        ∫ ω : RuelleProdState N k B,
          (Real.log (Z₁ ω) - Real.log (Z₂ ω)) ∂ruelleProdMeasure N k B =
          ∫ ω : RuelleProdState N k B,
            (∫ s in Set.Ioi (0 : ℝ), H (s, ω)) ∂ruelleProdMeasure N k B := by
      refine integral_congr_ae ((ae_ruelleProdGood N B).mono fun ω hω ↦ ?_)
      have hz1 : 0 < Z₁ ω :=
        ruelleTreeZProd_pos_of_good N m a B (admissibleLeaf_pos hG₁) hB x hω ω.2
      have hz2 : 0 < Z₂ ω :=
        ruelleTreeZProd_pos_of_good N m a B (admissibleLeaf_pos hG₂) hB x hω ω.2
      dsimp only
      rw [← Real.log_div hz1.ne' hz2.ne', ← frullani_integral_exp hz1 hz2]
    have hFubini :
        ∫ ω : RuelleProdState N k B,
            (∫ s in Set.Ioi (0 : ℝ), H (s, ω)) ∂ruelleProdMeasure N k B =
          ∫ s in Set.Ioi (0 : ℝ),
            (∫ ω : RuelleProdState N k B, H (s, ω) ∂ruelleProdMeasure N k B) := by
      rw [← integral_prod_symm _ hH_int, integral_prod _ hH_int]
    have hcongr_s : ∀ s ∈ Set.Ioi (0 : ℝ),
        (∫ ω : RuelleProdState N k B, H (s, ω) ∂ruelleProdMeasure N k B) = F_B B s := by
      intro s hs
      have hs0 : 0 < s := hs
      have hi1 := integrable_ruelleTreeZProd_exp_neg m a B hG₁.1 (admissibleLeaf_pos hG₁)
        hB x hs0.le
      have hi2 := integrable_ruelleTreeZProd_exp_neg m a B hG₂.1 (admissibleLeaf_pos hG₂)
        hB x hs0.le
      dsimp only [H, F_B]
      rw [integral_div, integral_sub hi2 hi1]
    have hlog_eq_s :
        ∫ ω : RuelleProdState N k B,
          (Real.log (Z₁ ω) - Real.log (Z₂ ω)) ∂ruelleProdMeasure N k B =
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
      have hint_H : Integrable (fun ω : RuelleProdState N k B ↦ H (s, ω))
          (ruelleProdMeasure N k B) := by
        have hi1 := integrable_ruelleTreeZProd_exp_neg m a B hG₁.1 (admissibleLeaf_pos hG₁)
          hB x hs0.le
        have hi2 := integrable_ruelleTreeZProd_exp_neg m a B hG₂.1 (admissibleLeaf_pos hG₂)
          hB x hs0.le
        dsimp only [H]
        exact (hi2.sub hi1).div_const s
      rw [← hcongr_s s hs]
      refine (norm_integral_le_integral_norm _).trans
        ((integral_mono_ae hint_H.norm hint_G ?_).trans hG_le)
      filter_upwards [ae_ruelleProdGood N B] with ω hω
      have hz1 := ruelleTreeZProd_pos_of_good N m a B (admissibleLeaf_pos hG₁) hB x hω ω.2
      have hz2 := ruelleTreeZProd_pos_of_good N m a B (admissibleLeaf_pos hG₂) hB x hω ω.2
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
    have hlim1 := ruelleProd_laplace_iteratedLim N m a hm hG₁ x s hs0.le
    have hlim2 := ruelleProd_laplace_iteratedLim N m a hm hG₂ x s hs0.le
    have hsub := iteratedLim_sub hlim2 hlim1
    have hmul := iteratedLim_const_mul (s⁻¹) hsub
    have hmul' : IteratedLim k (fun B ↦ s⁻¹ *
        (∫ ω : RuelleProdState N k B, Real.exp (-s * ruelleTreeZProd N m a B G₂ x ω.1 ω.2)
            ∂ruelleProdMeasure N k B -
         ∫ ω : RuelleProdState N k B, Real.exp (-s * ruelleTreeZProd N m a B G₁ x ω.1 ω.2)
            ∂ruelleProdMeasure N k B))
        (F_lim s) := by
      simpa only [F_lim, L₁, L₂, γ, τ, div_eq_mul_inv, mul_comm] using hmul
    exact iteratedLim_congr (fun B _ ↦ by dsimp only [F_B]; ring) hmul'
  have hiter_s := iteratedLim_integral_of_dominated
    (fun B hB ↦ (h_all_B B hB).2.1) hbound_int
    (fun B hB ↦ (h_all_B B hB).2.2) hae_lim
  have hval := frullani_scaled_rpow_integral' hγ_pos hτ_pos hL₁_pos hL₂_pos
  have hiter_s' : IteratedLim k (fun b ↦ ∫ s in Set.Ioi (0 : ℝ), F_B b s)
      (Real.log L₁ - Real.log L₂) := by
    simpa only [μ_s, F_lim, hval] using hiter_s
  exact iteratedLim_congr (fun B hB ↦ (h_all_B B hB).1.symm) hiter_s'

private lemma cascadeExp_one_eq_local :
    ∀ {k : ℕ} (m a : Fin k → ℝ), (∀ r : Fin k, 0 < m r ∧ m r ≤ 1) → ∀ x : ℝ,
      cascadeExp m a (fun _ ↦ (1 : ℝ)) x = 1
  | 0, _, _, _, _ => by simp [cascadeExp_zero]
  | _ + 1, m, a, hm, x => by
    rw [cascadeExp_succ]
    have hinner (z : ℝ) :
        (cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ)
          (fun _ ↦ (1 : ℝ)) (x + a 0 * z)) ^ (m 0) = 1 := by
      rw [cascadeExp_one_eq_local _ _ (fun r ↦ hm r.succ) _, Real.one_rpow]
    simp_rw [hinner]
    rw [integral_const, probReal_univ, one_smul, Real.one_rpow]

/-- Specialization of `ruelleProd_log_ratio_iteratedLim` to the truncated mixed $p$-spin
external-field term `G₁ y = 2 * cosh y`, `G₂ y = 1` at constant field `h`. -/
theorem ruelleProd_two_cosh_log_ratio_iteratedLim (N : ℕ) (β : ℕ → ℝ) (K : ℕ) (h : ℝ)
    {k : ℕ} {m : Fin k → ℝ} {q : Fin (k + 1) → ℝ}
    (hm : StrictRuelleWeights m) (hq : Monotone q) (hq0 : 0 ≤ q 0) :
    IteratedLim k
      (fun B ↦ ∫ ω : RuelleProdState N k B,
          (Real.log (ruelleTreeZProd N m (pspinInc β K q) B
              (fun y ↦ 2 * Real.cosh y) (fun _ ↦ h) ω.1 ω.2) -
            Real.log (ruelleTreeZProd N m (pspinInc β K q) B
              (fun _ ↦ 1) (fun _ ↦ h) ω.1 ω.2))
        ∂ruelleProdMeasure N k B)
      ((N : ℝ) * stepOpCascade k m
        (fun p ↦ pSpinCovDeriv (βTrunc K β) (q p.succ) -
          pSpinCovDeriv (βTrunc K β) (q p.castSucc)) h) := by
  have hm_nn : ∀ r : Fin k, 0 < m r ∧ m r ≤ 1 := fun r ↦ ⟨(hm.1 r).1, (hm.1 r).2.le⟩
  have h1 := ruelleProd_log_ratio_iteratedLim N m (pspinInc β K q) hm
    admissibleLeaf_two_cosh admissibleLeaf_one (fun _ ↦ h)
  obtain ⟨A', hφ₁⟩ := admissibleLeaf_cascadeExp m (pspinInc β K q)
    (fun y ↦ 2 * Real.cosh y) hm_nn admissibleLeaf_two_cosh
  have hL1_eq : cascadeExpVec N m (pspinInc β K q) (fun y ↦ 2 * Real.cosh y) (fun _ ↦ h) =
      (cascadeExp m (pspinInc β K q) (fun y ↦ 2 * Real.cosh y) h) ^ N := by
    rw [cascadeExpVec_eq_prod N m (pspinInc β K q) hm_nn admissibleLeaf_two_cosh,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hL2_eq : cascadeExpVec N m (pspinInc β K q) (fun _ ↦ (1 : ℝ)) (fun _ ↦ h) = 1 := by
    rw [cascadeExpVec_eq_prod N m (pspinInc β K q) hm_nn admissibleLeaf_one]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    exact cascadeExp_one_eq_local m (pspinInc β K q) hm_nn h
  have hL1_pos : 0 < cascadeExp m (pspinInc β K q) (fun y ↦ 2 * Real.cosh y) h :=
    admissibleLeaf_pos hφ₁ h
  have hlim_eq :
      Real.log (cascadeExpVec N m (pspinInc β K q) (fun y ↦ 2 * Real.cosh y) (fun _ ↦ h)) -
        Real.log (cascadeExpVec N m (pspinInc β K q) (fun _ ↦ 1) (fun _ ↦ h)) =
      (N : ℝ) * stepOpCascade k m
        (fun p ↦ pSpinCovDeriv (βTrunc K β) (q p.succ) -
          pSpinCovDeriv (βTrunc K β) (q p.castSucc)) h := by
    rw [hL1_eq, hL2_eq, Real.log_one, sub_zero, Real.log_pow,
      log_cascadeExp_two_cosh m (pspinInc β K q) hm_nn (fun _ ↦ Real.sqrt_nonneg _) h]
    congr 2
    ext p
    have hnn : 0 ≤ pSpinCovDeriv (βTrunc K β) (q p.succ) -
        pSpinCovDeriv (βTrunc K β) (q p.castSucc) :=
      sub_nonneg.mpr (pSpinCovDeriv_βTrunc_mono β K
        (hq0.trans (hq (Fin.zero_le _))) (hq (Fin.castSucc_le_succ p)))
    rw [pspinInc_def, Real.sq_sqrt hnn]
  rwa [hlim_eq] at h1

end ProdLogRatioLimit

end ProbabilityTheory
