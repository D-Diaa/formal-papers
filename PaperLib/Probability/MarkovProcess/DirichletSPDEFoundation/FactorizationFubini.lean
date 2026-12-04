module

public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.SingularMildBdg

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.CylindricalGirsanovKL
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.StochasticFactorization
import PaperLib.Probability.VariationalSPDE.CylindricalElem
import PaperLib.Probability.VariationalSPDE.CylindricalStop
import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coordinate $L^2(P)$ Stochastic Fubini Identity for Singular Mild Convolutions

Unconditional proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
coordinate-wise $L^2(P)$ stochastic Fubini identity connecting the Abel–Riemann–Liouville
factorization operator applied to a singular mild stochastic convolution with the mild Wiener
integral along each eigenbasis direction.

## Main declarations

- `PaperLib.ProbabilityTheory.factorizationOp_inner_eq_wienerIntegral`: for `0 < t ≤ T`,
  `1 / p < α < η₀ / 2`, `p ≥ 2`, the `k`-th eigenbasis inner product of
  `(sin(α π)/π) • factorizationOp` applied to a masked singular mild convolution agrees `P`-a.s.
  with the `k`-th mild Hilbert–Schmidt Wiener integral.
-/

public section

noncomputable section

universe u v

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace PaperLib.ProbabilityTheory

section FactorizationFubini

private lemma factorizationFubini_kernel_r {α γ t : ℝ} (hα_pos : 0 < α) (hα_lt1 : α < 1)
    (_hγ : 0 ≤ γ) (_ht0 : 0 < t) :
    let w : ℝ → ℝ := fun r ↦ (t - r) ^ (α - 1) * Real.exp (-γ * (t - r))
    ∀ u ∈ Ioo (0 : ℝ) t,
      ∫⁻ r in Ioo 0 t, ENNReal.ofReal (w r *
        (if r.toNNReal > u.toNNReal then (r - u) ^ (-α) *
          Real.exp (-γ * (r - u)) else 0)) =
        ENNReal.ofReal ((Real.pi / Real.sin (α * Real.pi)) *
          Real.exp (-γ * (t - u))) := by
  intro w u hu
  let F_r : ℝ → ℝ := fun r ↦ w r *
    (if r.toNNReal > u.toNNReal then (r - u) ^ (-α) *
      Real.exp (-γ * (r - u)) else 0)
  have hF_eq : ∀ r ∈ Ioo 0 t,
      ENNReal.ofReal (F_r r) =
        (Ioo u t).indicator (fun r ↦ ENNReal.ofReal ((t - r) ^ (α - 1) *
          (r - u) ^ (-α) * Real.exp (-γ * (t - u)))) r := by
    intro r hr
    by_cases hur : r ∈ Ioo u t
    · have hur_nn : u.toNNReal < r.toNNReal := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u hu.1.le, Real.coe_toNNReal r hr.1.le]
        exact hur.1
      rw [Set.indicator_of_mem hur]
      dsimp [F_r, w]; simp only [hur_nn, ↓reduceIte]; congr 1
      have hexp : Real.exp (-γ * (t - r)) * Real.exp (-γ * (r - u)) =
          Real.exp (-γ * (t - u)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ((t - r) ^ (α - 1) * Real.exp (-γ * (t - r))) *
            ((r - u) ^ (-α) * Real.exp (-γ * (r - u)))
          = (t - r) ^ (α - 1) * (r - u) ^ (-α) *
              (Real.exp (-γ * (t - r)) * Real.exp (-γ * (r - u))) := by ring
        _ = _ := by rw [hexp]
    · have hnlt : ¬ u.toNNReal < r.toNNReal := fun h ↦ by
        have hur1 : u < r := by
          rw [← Real.coe_toNNReal u hu.1.le, ← Real.coe_toNNReal r hr.1.le]
          exact NNReal.coe_lt_coe.mpr h
        exact hur ⟨hur1, hr.2⟩
      rw [Set.indicator_of_notMem hur]; simp only [F_r, gt_iff_lt, hnlt, ↓reduceIte, mul_zero,
        ENNReal.ofReal_zero]
  have hset_eq : (volume.restrict (Ioo 0 t)).restrict (Ioo u t) =
      volume.restrict (Ioo u t) :=
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hu.1.le)
  rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono hF_eq),
    lintegral_indicator measurableSet_Ioo, hset_eq]
  have hexp_nn : 0 ≤ Real.exp (-γ * (t - u)) := (Real.exp_pos _).le
  have hm_pow : Measurable (fun r : ℝ ↦ ENNReal.ofReal ((t - r) ^ (α - 1) * (r - u) ^ (-α))) :=
    (((measurable_const.sub measurable_id).pow_const (α - 1)).mul
      ((measurable_id.sub measurable_const).pow_const (-α))).ennreal_ofReal
  have hsplit : ∫⁻ r in Ioo u t, ENNReal.ofReal ((t - r) ^ (α - 1) *
      (r - u) ^ (-α) * Real.exp (-γ * (t - u))) =
      ENNReal.ofReal (Real.exp (-γ * (t - u))) *
        ∫⁻ r in Ioo u t, ENNReal.ofReal ((t - r) ^ (α - 1) * (r - u) ^ (-α)) := by
    rw [← lintegral_const_mul _ hm_pow]
    refine lintegral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    dsimp only; rw [← ENNReal.ofReal_mul hexp_nn, mul_comm]
  rw [hsplit]
  have hint_ut : IntegrableOn (fun r ↦ (t - r) ^ (α - 1) * (r - u) ^ (-α))
      (Ioo u t) volume := by
    let m : ℝ := (u + t) / 2
    have hum : u < m := by dsimp [m]; linarith [hu.2]
    have hmt : m < t := by dsimp [m]; linarith [hu.2]
    have hsub_u : Ioo u t ⊆ Ioc u m ∪ Ioo m t := fun r hr ↦ by
      rcases le_or_gt r m with hrm | hrm
      · exact Or.inl ⟨hr.1, hrm⟩
      · exact Or.inr ⟨hrm, hr.2⟩
    have h1 : IntegrableOn (fun r ↦ (t - r) ^ (α - 1) * (r - u) ^ (-α)) (Ioc u m) volume := by
      have hm1 : IntegrableOn (fun r : ℝ ↦ (r - u) ^ (-α)) (Ioc u m) volume := by
        have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := m - u)
          (by linarith : -1 < -α)).comp_sub_right u
        rw [zero_add, sub_add_cancel] at hi
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hum.le).mp hi
      have hsm : AEStronglyMeasurable (fun r ↦ (t - r) ^ (α - 1) * (r - u) ^ (-α))
          (volume.restrict (Ioc u m)) :=
        (((measurable_const.sub measurable_id).pow_const (α - 1)).mul
          ((measurable_id.sub measurable_const).pow_const (-α))).aestronglyMeasurable
      refine (hm1.const_mul ((t - m) ^ (α - 1))).mono' hsm
        ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ ?_)
      have h1_le : (t - r) ^ (α - 1) ≤ (t - m) ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hr.2]) (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hr.2]) _)
        (Real.rpow_nonneg (by linarith [hr.1]) _))]
      exact mul_le_mul_of_nonneg_right h1_le (Real.rpow_nonneg (by linarith [hr.1]) _)
    have h2 : IntegrableOn (fun r ↦ (t - r) ^ (α - 1) * (r - u) ^ (-α)) (Ioo m t) volume := by
      have hm2 : IntegrableOn (fun r : ℝ ↦ (t - r) ^ (α - 1)) (Ioo m t) volume := by
        have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - m)
          (by linarith : -1 < α - 1)).comp_sub_left t
        rw [sub_zero, sub_sub_cancel] at hi
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hmt.le).mp hi.symm).mono_set
          Ioo_subset_Ioc_self
      have hsm : AEStronglyMeasurable (fun r ↦ (t - r) ^ (α - 1) * (r - u) ^ (-α))
          (volume.restrict (Ioo m t)) :=
        (((measurable_const.sub measurable_id).pow_const (α - 1)).mul
          ((measurable_id.sub measurable_const).pow_const (-α))).aestronglyMeasurable
      refine (hm2.const_mul ((m - u) ^ (-α))).mono' hsm
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
      have h2_le : (r - u) ^ (-α) ≤ (m - u) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hr.1]) (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hr.2]) _)
        (Real.rpow_nonneg (by linarith [hr.1]) _)), mul_comm ((m - u) ^ (-α))]
      exact mul_le_mul_of_nonneg_left h2_le (Real.rpow_nonneg (by linarith [hr.2]) _)
    exact (h1.union h2).mono_set hsub_u
  rw [← ofReal_integral_eq_lintegral_ofReal hint_ut
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _)
        (Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _)),
    integral_rpow_sub_mul_rpow_eq_pi_div_sin ⟨hα_pos, hα_lt1⟩ hu.2,
    ← ENNReal.ofReal_mul hexp_nn, mul_comm]

private lemma factorizationFubini_term2_outer_eq {α γ t C_g E : ℝ}
    (hα_pos : 0 < α) (hα_lt1 : α < 1) (hγ : 0 ≤ γ) (_ht0 : 0 < t)
    (_hCg_nn : 0 ≤ C_g) (hE_nn : 0 ≤ E)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ r ∈ Ioo (0 : ℝ) t, 0 ≤ w r)
    {K_u : ℝ → ℝ → ℝ}
    (hK_u_nn : ∀ r u, 0 ≤ K_u r u) (hK_u_meas : Measurable (fun q : ℝ × ℝ ↦ K_u q.1 q.2))
    (hK_eq : ∀ r u, K_u r u = if u < r then (r - u) ^ (-α) * Real.exp (-γ * (r - u)) else 0)
    {g₀ : ℝ → ℝ} (hg₀_meas : Measurable g₀) (hg₀_nn : ∀ u, 0 ≤ g₀ u) (hg₀_le : ∀ u, g₀ u ≤ C_g)
    (hE_def : E = ∫ u in Ioo 0 t, Real.exp (-2 * γ * (t - u)) * g₀ u)
    (hkernel_r : ∀ u ∈ Ioo (0 : ℝ) t,
      ∫⁻ r in Ioo 0 t, ENNReal.ofReal (w r *
        (if r.toNNReal > u.toNNReal then (r - u) ^ (-α) *
          Real.exp (-γ * (r - u)) else 0)) =
        ENNReal.ofReal ((Real.pi / Real.sin (α * Real.pi)) * Real.exp (-γ * (t - u))))
    (hpos_outer : Integrable (fun r ↦ w r * ∫ u in Ioo 0 t,
      K_u r u * Real.exp (-γ * (t - u)) * g₀ u) (volume.restrict (Ioo 0 t))) :
    ∫ r in Ioo 0 t, w r * ∫ u in Ioo 0 t, K_u r u * Real.exp (-γ * (t - u)) * g₀ u =
      (Real.pi / Real.sin (α * Real.pi)) * E := by
  let μt := volume.restrict (Ioo (0 : ℝ) t)
  have hnn_outer : 0 ≤ᵐ[μt] fun r ↦ w r * ∫ u in Ioo 0 t,
      K_u r u * Real.exp (-γ * (t - u)) * g₀ u :=
    (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
      mul_nonneg (hw_nn r hr) (setIntegral_nonneg measurableSet_Ioo fun u _ ↦
        mul_nonneg (mul_nonneg (hK_u_nn r u) (Real.exp_pos _).le) (hg₀_nn u))
  have hENN_outer : ENNReal.ofReal (∫ r in Ioo 0 t, w r * ∫ u in Ioo 0 t,
      K_u r u * Real.exp (-γ * (t - u)) * g₀ u) =
      ENNReal.ofReal ((Real.pi / Real.sin (α * Real.pi)) * E) := by
    rw [ofReal_integral_eq_lintegral_ofReal hpos_outer hnn_outer]
    let K_ru : ℝ × ℝ → ℝ := fun q ↦
      w q.1 * K_u q.1 q.2 * Real.exp (-γ * (t - q.2)) * g₀ q.2
    have hK_meas : Measurable K_ru :=
      (((hw_meas.comp measurable_fst).mul hK_u_meas).mul
        (Real.measurable_exp.comp (measurable_const.mul
          (measurable_const.sub measurable_snd)))).mul (hg₀_meas.comp measurable_snd)
    have hStep1 : (∫⁻ r in Ioo 0 t, ENNReal.ofReal (w r * ∫ u in Ioo 0 t,
        K_u r u * Real.exp (-γ * (t - u)) * g₀ u)) =
        ∫⁻ r in Ioo 0 t, (∫⁻ u in Ioo 0 t, ENNReal.ofReal (K_ru (r, u))) := by
      refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
      have hint_u : Integrable (fun u ↦ K_u r u * Real.exp (-γ * (t - u)) * g₀ u) μt := by
        have h1 : IntegrableOn (fun u : ℝ ↦ (r - u) ^ (-α)) (Ioo 0 r) volume := by
          have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r)
            (by linarith : -1 < -α)).comp_sub_left r
          rw [sub_self, sub_zero] at hi
          exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mp hi.symm).mono_set
            Ioo_subset_Ioc_self
        have h1' : Integrable (fun u : ℝ ↦ if u < r then (r - u) ^ (-α) else 0) μt := by
          refine ((h1.integrable_indicator measurableSet_Ioo).integrableOn.mono_set
            (subset_univ _)).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
          by_cases hur : u < r
          · rw [Set.indicator_of_mem (⟨hu.1, hur⟩ : u ∈ Ioo 0 r)]; simp [hur]
          · rw [Set.indicator_of_notMem (fun h : u ∈ Ioo 0 r ↦ hur h.2)]; simp [hur]
        have hsm : AEStronglyMeasurable
            (fun u ↦ K_u r u * Real.exp (-γ * (t - u)) * g₀ u) μt :=
          ((hK_u_meas.comp (measurable_const.prodMk measurable_id)).mul
            (Real.measurable_exp.comp (measurable_const.mul
              (measurable_const.sub measurable_id))) |>.mul hg₀_meas).aestronglyMeasurable
        refine (h1'.const_mul C_g).mono' hsm
          ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ?_)
        by_cases hur : u < r
        · have he1 : Real.exp (-γ * (r - u)) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (sub_nonneg.mpr hur.le))
          have he2 : Real.exp (-γ * (t - u)) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (sub_nonneg.mpr hu.2.le))
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hK_u_nn r u) (Real.exp_pos _).le)
            (hg₀_nn u)), hK_eq r u]
          simp only [hur, ↓reduceIte]
          calc (r - u) ^ (-α) * Real.exp (-γ * (r - u)) * Real.exp (-γ * (t - u)) * g₀ u
              ≤ ((r - u) ^ (-α) * 1) * 1 * C_g :=
                mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left he1
                  (Real.rpow_nonneg (sub_nonneg.mpr hur.le) _)) he2 (Real.exp_pos _).le
                  (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hur.le) _) zero_le_one))
                  (hg₀_le u) (hg₀_nn u) (by positivity)
            _ = _ := by ring
        · rw [hK_eq r u]; simp [hur]
      have hnn_u : 0 ≤ᵐ[μt] fun u ↦ K_u r u * Real.exp (-γ * (t - u)) * g₀ u :=
        Eventually.of_forall fun u ↦
          mul_nonneg (mul_nonneg (hK_u_nn r u) (Real.exp_pos _).le) (hg₀_nn u)
      have hm_u : Measurable (fun u : ℝ ↦
          ENNReal.ofReal (K_u r u * Real.exp (-γ * (t - u)) * g₀ u)) :=
        (((hK_u_meas.comp (measurable_const.prodMk measurable_id)).mul
          (Real.measurable_exp.comp (measurable_const.mul
            (measurable_const.sub measurable_id)))).mul hg₀_meas).ennreal_ofReal
      dsimp only
      rw [ENNReal.ofReal_mul (hw_nn r hr), ofReal_integral_eq_lintegral_ofReal hint_u hnn_u,
        ← lintegral_const_mul _ hm_u]
      refine lintegral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only; rw [← ENNReal.ofReal_mul (hw_nn r hr)]
      congr 1; dsimp [K_ru]; ring
    rw [hStep1, ← lintegral_prod _ hK_meas.ennreal_ofReal.aemeasurable,
      lintegral_prod_symm _ hK_meas.ennreal_ofReal.aemeasurable]
    have hStep2 : (∫⁻ u in Ioo 0 t, (∫⁻ r in Ioo 0 t, ENNReal.ofReal (K_ru (r, u)))) =
        ENNReal.ofReal (Real.pi / Real.sin (α * Real.pi)) * ENNReal.ofReal E := by
      have hE_int : Integrable (fun u ↦ Real.exp (-2 * γ * (t - u)) * g₀ u) μt := by
        refine ((integrable_const C_g).mono'
          ((Real.measurable_exp.comp (measurable_const.mul
            (measurable_const.sub measurable_id))).mul hg₀_meas).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ?_))
        have he : Real.exp (-2 * γ * (t - u)) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hγ) (sub_nonneg.mpr hu.2.le))
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg₀_nn u))]
        exact (mul_le_mul he (hg₀_le u) (hg₀_nn u) zero_le_one).trans_eq (one_mul C_g)
      have hE_enn_meas : Measurable (fun u : ℝ ↦
          ENNReal.ofReal (Real.exp (-2 * γ * (t - u)) * g₀ u)) :=
        ((Real.measurable_exp.comp (measurable_const.mul
          (measurable_const.sub measurable_id))).mul hg₀_meas).ennreal_ofReal
      rw [hE_def, ofReal_integral_eq_lintegral_ofReal hE_int
          (Eventually.of_forall fun u ↦ mul_nonneg (Real.exp_pos _).le (hg₀_nn u)),
        ← lintegral_const_mul _ hE_enn_meas]
      refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ?_)
      dsimp only
      have hm_ru : ∀ r ∈ Ioo 0 t,
          ENNReal.ofReal (K_ru (r, u)) =
            ENNReal.ofReal (Real.exp (-γ * (t - u)) * g₀ u) *
              ENNReal.ofReal (w r * (if r.toNNReal > u.toNNReal then (r - u) ^ (-α) *
                Real.exp (-γ * (r - u)) else 0)) := fun r hr ↦ by
        have hnn1 : 0 ≤ Real.exp (-γ * (t - u)) * g₀ u :=
          mul_nonneg (Real.exp_pos _).le (hg₀_nn u)
        rw [← ENNReal.ofReal_mul hnn1]
        congr 1
        have hlt_iff : u.toNNReal < r.toNNReal ↔ u < r := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u hu.1.le, Real.coe_toNNReal r hr.1.le]
        dsimp [K_ru]; rw [hK_eq r u]; simp only [gt_iff_lt, hlt_iff]; ring
      have hm_r : Measurable (fun r : ℝ ↦ ENNReal.ofReal (w r * (if r.toNNReal > u.toNNReal then
          (r - u) ^ (-α) * Real.exp (-γ * (r - u)) else 0))) :=
        (hw_meas.mul (Measurable.ite
          (measurableSet_lt measurable_const continuous_real_toNNReal.measurable)
          (((measurable_id.sub measurable_const).pow_const (-α)).mul
            (Real.measurable_exp.comp (measurable_const.mul
              (measurable_id.sub measurable_const)))) measurable_const)).ennreal_ofReal
      rw [lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono hm_ru),
        lintegral_const_mul _ hm_r, hkernel_r u hu]
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (hg₀_nn u)),
        ← ENNReal.ofReal_mul (by
          have hsin : 0 < Real.sin (α * Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (mul_pos hα_pos Real.pi_pos)
              (mul_lt_of_lt_one_left Real.pi_pos hα_lt1)
          positivity)]
      congr 1
      have hexp2 : Real.exp (-γ * (t - u)) * Real.exp (-γ * (t - u)) =
          Real.exp (-2 * γ * (t - u)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-γ * (t - u)) * g₀ u *
            ((Real.pi / Real.sin (α * Real.pi)) * Real.exp (-γ * (t - u)))
          = (Real.pi / Real.sin (α * Real.pi)) *
              ((Real.exp (-γ * (t - u)) * Real.exp (-γ * (t - u))) * g₀ u) := by ring
        _ = _ := by rw [hexp2]
    rw [hStep2, ← ENNReal.ofReal_mul (by
      have hsin : 0 < Real.sin (α * Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos hα_pos Real.pi_pos)
          (mul_lt_of_lt_one_left Real.pi_pos hα_lt1)
      positivity)]
  have hnn1 : 0 ≤ ∫ r in Ioo 0 t, w r * ∫ u in Ioo 0 t,
      K_u r u * Real.exp (-γ * (t - u)) * g₀ u :=
    integral_nonneg_of_ae hnn_outer
  have hnn2 : 0 ≤ (Real.pi / Real.sin (α * Real.pi)) * E := by
    have hsin : 0 < Real.sin (α * Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hα_pos Real.pi_pos)
        (mul_lt_of_lt_one_left Real.pi_pos hα_lt1)
    exact mul_nonneg (by positivity) hE_nn
  exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hENN_outer

private lemma factorizationFubini_term1_eq {Ω : Type v} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α γ t c_α C_g E : ℝ} (hα_pos : 0 < α) (hα_lt1 : α < 1)
    (hγ : 0 ≤ γ) (_hCg_nn : 0 ≤ C_g) (hE_nn : 0 ≤ E)
    (hpi_sin : c_α * (Real.pi / Real.sin (α * Real.pi)) = 1)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ r ∈ Ioo (0 : ℝ) t, 0 ≤ w r)
    {f : ℝ → Ω → ℝ} {f_cut : ℝ × Ω → ℝ} (hf_cut_sm : StronglyMeasurable f_cut)
    (hf_cut_eq : ∀ (ω : Ω) {r : ℝ}, r ∈ Ioo 0 t → f_cut (r, ω) = f r ω)
    (hwf_int_signed : ∀ ω, Integrable (fun r ↦ w r * f r ω) (volume.restrict (Ioo (0 : ℝ) t)))
    (hLHS_abs_sq : Integrable (fun ω ↦ (∫ r in Ioo 0 t, ‖w r * f r ω‖) ^ 2) P)
    (hBr_int_of_mem : ∀ r ∈ Ioo (0 : ℝ) t,
      IntegrableOn (fun u : ℝ ↦ if u < r then (r - u) ^ (-2 * α) else 0) (Ioo 0 t) volume)
    {K_u : ℝ → ℝ → ℝ}
    (hK_u_nn : ∀ r u, 0 ≤ K_u r u) (hK_u_meas : Measurable (fun q : ℝ × ℝ ↦ K_u q.1 q.2))
    (hK_eq : ∀ r u, K_u r u = if u < r then (r - u) ^ (-α) * Real.exp (-γ * (r - u)) else 0)
    {g₀ : ℝ → ℝ} (hg₀_meas : Measurable g₀) (hg₀_nn : ∀ u, 0 ≤ g₀ u) (hg₀_le : ∀ u, g₀ u ≤ C_g)
    (hE_def : E = ∫ u in Ioo 0 t, Real.exp (-2 * γ * (t - u)) * g₀ u)
    (hkernel_r : ∀ u ∈ Ioo (0 : ℝ) t,
      ∫⁻ r in Ioo 0 t, ENNReal.ofReal (w r *
        (if r.toNNReal > u.toNNReal then (r - u) ^ (-α) *
          Real.exp (-γ * (r - u)) else 0)) =
        ENNReal.ofReal ((Real.pi / Real.sin (α * Real.pi)) * Real.exp (-γ * (t - u))))
    (hcov_r : ∀ r₁ ∈ Ioo (0 : ℝ) t, ∀ r₂ ∈ Ioo (0 : ℝ) t,
      ∫ ω, (w r₁ * f r₁ ω) * (w r₂ * f r₂ ω) ∂P =
        w r₁ * w r₂ * ∫ u in Ioo 0 t, K_u r₁ u * K_u r₂ u * g₀ u) :
    ∫ ω, (c_α * ∫ r in Ioo 0 t, w r * f r ω) ^ 2 ∂P = E := by
  let μt := volume.restrict (Ioo (0 : ℝ) t)
  let μt2 := μt.prod μt
  let LHS : Ω → ℝ := fun ω ↦ c_α * ∫ r in Ioo 0 t, w r * f r ω
  have hswap1 : Integrable (fun q : Ω × ℝ × ℝ ↦
      (w q.2.1 * f q.2.1 q.1) * (w q.2.2 * f q.2.2 q.1)) (P.prod μt2) := by
    rw [integrable_prod_iff]
    · refine ⟨Eventually.of_forall fun ω ↦ ?_, ?_⟩
      · exact (hwf_int_signed ω).mul_prod (hwf_int_signed ω)
      · have heq : (fun ω ↦ ∫ p : ℝ × ℝ, ‖(w p.1 * f p.1 ω) * (w p.2 * f p.2 ω)‖ ∂μt2) =
            fun ω ↦ (∫ r in Ioo 0 t, ‖w r * f r ω‖) ^ 2 := by
          ext ω
          have hnorm_split : (fun p : ℝ × ℝ ↦ ‖(w p.1 * f p.1 ω) * (w p.2 * f p.2 ω)‖) =
              fun p : ℝ × ℝ ↦ ‖w p.1 * f p.1 ω‖ * ‖w p.2 * f p.2 ω‖ := by
            ext p; rw [norm_mul]
          rw [hnorm_split,
            integral_prod_mul (fun r ↦ ‖w r * f r ω‖) (fun r ↦ ‖w r * f r ω‖), sq]
        rw [heq]; exact hLHS_abs_sq
    · have hsm_cut : AEStronglyMeasurable (fun q : Ω × ℝ × ℝ ↦
          (w q.2.1 * f_cut (q.2.1, q.1)) * (w q.2.2 * f_cut (q.2.2, q.1))) (P.prod μt2) := by
        have hm1 : AEStronglyMeasurable (fun q : Ω × ℝ × ℝ ↦ w q.2.1 * f_cut (q.2.1, q.1))
            (P.prod μt2) :=
          ((hw_meas.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable).mul
            (hf_cut_sm.comp_measurable
              ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun q : Ω × ℝ × ℝ ↦ w q.2.2 * f_cut (q.2.2, q.1))
            (P.prod μt2) :=
          ((hw_meas.comp (measurable_snd.comp measurable_snd)).aestronglyMeasurable).mul
            (hf_cut_sm.comp_measurable
              ((measurable_snd.comp measurable_snd).prodMk measurable_fst)).aestronglyMeasurable
        exact hm1.mul hm2
      have hae1 : ∀ᵐ q : Ω × ℝ × ℝ ∂(P.prod μt2), q.2.1 ∈ Ioo 0 t :=
        QuasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
          (ae_restrict_mem measurableSet_Ioo)
      have hae2 : ∀ᵐ q : Ω × ℝ × ℝ ∂(P.prod μt2), q.2.2 ∈ Ioo 0 t :=
        QuasiMeasurePreserving.ae
          (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)
          (ae_restrict_mem measurableSet_Ioo)
      refine hsm_cut.congr (hae1.mp (hae2.mono fun q hq2 hq1 ↦ ?_))
      dsimp only; rw [hf_cut_eq q.1 hq1, hf_cut_eq q.1 hq2]
  have hprod_2 : Integrable (fun q : (ℝ × ℝ) × Ω ↦
      (w q.1.1 * f q.1.1 q.2) * (w q.1.2 * f q.1.2 q.2)) (μt2.prod P) :=
    (Measure.measurePreserving_swap (μ := μt2) (ν := P)).integrable_comp
      hswap1.aestronglyMeasurable |>.mpr hswap1
  have hLHS2_eq : ∫ ω, LHS ω ^ 2 ∂P =
      c_α ^ 2 * ∫ p : ℝ × ℝ, w p.1 * w p.2 *
        (∫ u in Ioo 0 t, K_u p.1 u * K_u p.2 u * g₀ u) ∂μt2 := by
    have heq : (fun ω ↦ LHS ω ^ 2) = fun ω ↦
        c_α ^ 2 * ∫ p : ℝ × ℝ, (w p.1 * f p.1 ω) * (w p.2 * f p.2 ω) ∂μt2 := by
      ext ω; dsimp [LHS]
      rw [mul_pow, sq (∫ r in Ioo 0 t, w r * f r ω),
        ← integral_prod_mul (fun r ↦ w r * f r ω) (fun r ↦ w r * f r ω)]
    rw [heq, integral_const_mul, ← integral_prod_symm _ hprod_2, integral_prod _ hprod_2]
    congr 1
    have hae_p1 : ∀ᵐ p : ℝ × ℝ ∂μt2, p.1 ∈ Ioo 0 t :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioo)
    have hae_p2 : ∀ᵐ p : ℝ × ℝ ∂μt2, p.2 ∈ Ioo 0 t :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioo)
    refine integral_congr_ae (hae_p1.mp (hae_p2.mono fun p hp2 hp1 ↦ hcov_r p.1 hp1 p.2 hp2))
  rw [hLHS2_eq]
  have hpos_p : Integrable (fun p : ℝ × ℝ ↦
      w p.1 * w p.2 * ∫ u in Ioo 0 t, K_u p.1 u * K_u p.2 u * g₀ u) μt2 := by
    refine hprod_2.integral_prod_left.congr ?_
    have hae_p1 : ∀ᵐ p : ℝ × ℝ ∂μt2, p.1 ∈ Ioo 0 t :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioo)
    have hae_p2 : ∀ᵐ p : ℝ × ℝ ∂μt2, p.2 ∈ Ioo 0 t :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioo)
    exact hae_p1.mp (hae_p2.mono fun p hp2 hp1 ↦ hcov_r p.1 hp1 p.2 hp2)
  have hnn_p : 0 ≤ᵐ[μt2] fun p : ℝ × ℝ ↦
      w p.1 * w p.2 * ∫ u in Ioo 0 t, K_u p.1 u * K_u p.2 u * g₀ u := by
    have hae_p1 : ∀ᵐ p : ℝ × ℝ ∂μt2, p.1 ∈ Ioo 0 t :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioo)
    have hae_p2 : ∀ᵐ p : ℝ × ℝ ∂μt2, p.2 ∈ Ioo 0 t :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioo)
    exact hae_p1.mp (hae_p2.mono fun p hp2 hp1 ↦
      mul_nonneg (mul_nonneg (hw_nn p.1 hp1) (hw_nn p.2 hp2))
        (setIntegral_nonneg measurableSet_Ioo fun u _ ↦
          mul_nonneg (mul_nonneg (hK_u_nn p.1 u) (hK_u_nn p.2 u)) (hg₀_nn u)))
  have hENN_p : ENNReal.ofReal (∫ p : ℝ × ℝ, w p.1 * w p.2 *
        (∫ u in Ioo 0 t, K_u p.1 u * K_u p.2 u * g₀ u) ∂μt2) =
      ENNReal.ofReal ((Real.pi / Real.sin (α * Real.pi)) ^ 2 * E) := by
    rw [ofReal_integral_eq_lintegral_ofReal hpos_p hnn_p]
    let K_rru : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
      w q.1.1 * K_u q.1.1 q.2 * (w q.1.2 * K_u q.1.2 q.2) * g₀ q.2
    have hK_rru_meas : Measurable K_rru :=
      ((((hw_meas.comp (measurable_fst.comp measurable_fst)).mul
          (hK_u_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
        ((hw_meas.comp (measurable_snd.comp measurable_fst)).mul
          (hK_u_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).mul
        (hg₀_meas.comp measurable_snd))
    have hStep1 : (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (w p.1 * w p.2 *
          ∫ u in Ioo 0 t, K_u p.1 u * K_u p.2 u * g₀ u) ∂μt2) =
        ∫⁻ p : ℝ × ℝ, (∫⁻ u in Ioo 0 t, ENNReal.ofReal (K_rru (p, u))) ∂μt2 := by
      have hae_p1 : ∀ᵐ p : ℝ × ℝ ∂μt2, p.1 ∈ Ioo 0 t :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem measurableSet_Ioo)
      have hae_p2 : ∀ᵐ p : ℝ × ℝ ∂μt2, p.2 ∈ Ioo 0 t :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
          (ae_restrict_mem measurableSet_Ioo)
      refine lintegral_congr_ae (hae_p1.mp (hae_p2.mono fun p hp2 hp1 ↦ ?_))
      have hint_u : Integrable (fun u ↦ K_u p.1 u * K_u p.2 u * g₀ u) μt := by
        let B12 : ℝ → ℝ := fun u ↦
          ((if u < p.1 then (p.1 - u) ^ (-2 * α) else 0) +
           (if u < p.2 then (p.2 - u) ^ (-2 * α) else 0)) / 2
        have hB12_int : Integrable B12 μt :=
          ((hBr_int_of_mem p.1 hp1).add (hBr_int_of_mem p.2 hp2)).div_const 2
        have hsm : AEStronglyMeasurable (fun u ↦ K_u p.1 u * K_u p.2 u * g₀ u) μt :=
          (((hK_u_meas.comp (measurable_const.prodMk measurable_id)).mul
            (hK_u_meas.comp (measurable_const.prodMk measurable_id))).mul
            hg₀_meas).aestronglyMeasurable
        refine (hB12_int.mul_const C_g).mono' hsm ((ae_restrict_mem measurableSet_Ioo).mono
          fun u _ ↦ ?_)
        have hK_le : ∀ r, K_u r u ^ 2 ≤ if u < r then (r - u) ^ (-2 * α) else 0 := fun r ↦ by
          rw [hK_eq r u]; by_cases hur : u < r
          · simp only [hur, ↓reduceIte, mul_pow]
            have he : Real.exp (-γ * (r - u)) ^ 2 ≤ 1 := by
              rw [← Real.exp_nat_mul, Real.exp_le_one_iff]
              simp only [Nat.cast_ofNat]; nlinarith [hγ, hur]
            have hr2 : ((r - u) ^ (-α)) ^ 2 = (r - u) ^ (-2 * α) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hur.le)]; ring_nf
            rw [hr2]
            exact mul_le_of_le_one_right (Real.rpow_nonneg (sub_nonneg.mpr hur.le) _) he
          · simp [hur]
        have hK12 : K_u p.1 u * K_u p.2 u ≤ B12 u := by
          dsimp [B12]; nlinarith [sq_nonneg (K_u p.1 u - K_u p.2 u), hK_le p.1, hK_le p.2]
        have hB12_nn : 0 ≤ B12 u := by
          dsimp [B12]
          have hnn : ∀ r, 0 ≤ if u < r then (r - u) ^ (-2 * α) else 0 := fun r ↦ by
            split_ifs <;> positivity
          linarith [hnn p.1, hnn p.2]
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hK_u_nn p.1 u) (hK_u_nn p.2 u))
            (hg₀_nn u))]
        exact mul_le_mul hK12 (hg₀_le u) (hg₀_nn u) hB12_nn
      have hnn_u : 0 ≤ᵐ[μt] fun u ↦ K_u p.1 u * K_u p.2 u * g₀ u :=
        Eventually.of_forall fun u ↦
          mul_nonneg (mul_nonneg (hK_u_nn p.1 u) (hK_u_nn p.2 u)) (hg₀_nn u)
      have hw12_nn : 0 ≤ w p.1 * w p.2 := mul_nonneg (hw_nn p.1 hp1) (hw_nn p.2 hp2)
      have hm_u : Measurable (fun u : ℝ ↦
          ENNReal.ofReal (K_u p.1 u * K_u p.2 u * g₀ u)) :=
        (((hK_u_meas.comp (measurable_const.prodMk measurable_id)).mul
          (hK_u_meas.comp (measurable_const.prodMk measurable_id))).mul hg₀_meas).ennreal_ofReal
      dsimp only
      rw [ENNReal.ofReal_mul hw12_nn, ofReal_integral_eq_lintegral_ofReal hint_u hnn_u,
        ← lintegral_const_mul _ hm_u]
      refine lintegral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only; rw [← ENNReal.ofReal_mul hw12_nn]
      congr 1; dsimp [K_rru]; ring
    rw [hStep1, ← lintegral_prod _ hK_rru_meas.ennreal_ofReal.aemeasurable,
      lintegral_prod_symm _ hK_rru_meas.ennreal_ofReal.aemeasurable]
    have hStep2 : (∫⁻ u in Ioo 0 t, (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (K_rru (p, u)) ∂μt2)) =
        ENNReal.ofReal ((Real.pi / Real.sin (α * Real.pi)) ^ 2 * E) := by
      have hE_int : Integrable (fun u ↦ Real.exp (-2 * γ * (t - u)) * g₀ u) μt := by
        refine ((integrable_const C_g).mono'
          ((Real.measurable_exp.comp (measurable_const.mul
            (measurable_const.sub measurable_id))).mul hg₀_meas).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ?_))
        have he : Real.exp (-2 * γ * (t - u)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hγ, hu.2])
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg₀_nn u))]
        exact (mul_le_mul he (hg₀_le u) (hg₀_nn u) zero_le_one).trans_eq (one_mul C_g)
      have hsin_pos : 0 < Real.sin (α * Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos hα_pos Real.pi_pos)
          (mul_lt_of_lt_one_left Real.pi_pos hα_lt1)
      have hE_enn_meas : Measurable (fun u : ℝ ↦
          ENNReal.ofReal (Real.exp (-2 * γ * (t - u)) * g₀ u)) :=
        ((Real.measurable_exp.comp (measurable_const.mul
          (measurable_const.sub measurable_id))).mul hg₀_meas).ennreal_ofReal
      rw [hE_def, ENNReal.ofReal_mul (sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hE_int
          (Eventually.of_forall fun u ↦ mul_nonneg (Real.exp_pos _).le (hg₀_nn u)),
        ← lintegral_const_mul _ hE_enn_meas]
      refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ?_)
      dsimp only
      let h_u : ℝ → ℝ := fun r ↦ w r * (if r.toNNReal > u.toNNReal then (r - u) ^ (-α) *
        Real.exp (-γ * (r - u)) else 0)
      have hm_hu : Measurable h_u :=
        hw_meas.mul (Measurable.ite
          (measurableSet_lt measurable_const continuous_real_toNNReal.measurable)
          (((measurable_id.sub measurable_const).pow_const (-α)).mul
            (Real.measurable_exp.comp (measurable_const.mul
              (measurable_id.sub measurable_const)))) measurable_const)
      have h_u_nn : ∀ r ∈ Ioo 0 t, 0 ≤ h_u r := fun r hr ↦ by
        dsimp [h_u]; refine mul_nonneg (hw_nn r hr) ?_; split_ifs with hur
        · have hur_le : u ≤ r := by
            rw [← Real.coe_toNNReal u hu.1.le, ← Real.coe_toNNReal r hr.1.le]
            exact NNReal.coe_le_coe.mpr hur.le
          exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hur_le) _) (Real.exp_pos _).le
        · exact le_rfl
      have hm_pru : ∀ᵐ p : ℝ × ℝ ∂μt2,
          ENNReal.ofReal (K_rru (p, u)) =
            ENNReal.ofReal (g₀ u) * (ENNReal.ofReal (h_u p.1) * ENNReal.ofReal (h_u p.2)) := by
        have hae_p1 : ∀ᵐ p : ℝ × ℝ ∂μt2, p.1 ∈ Ioo 0 t :=
          QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
            (ae_restrict_mem measurableSet_Ioo)
        have hae_p2 : ∀ᵐ p : ℝ × ℝ ∂μt2, p.2 ∈ Ioo 0 t :=
          QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
            (ae_restrict_mem measurableSet_Ioo)
        refine hae_p1.mp (hae_p2.mono fun p hp2 hp1 ↦ ?_)
        rw [← ENNReal.ofReal_mul (h_u_nn p.1 hp1), ← ENNReal.ofReal_mul (hg₀_nn u)]
        congr 1
        have h1 : u.toNNReal < p.1.toNNReal ↔ u < p.1 := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u hu.1.le, Real.coe_toNNReal p.1 hp1.1.le]
        have h2 : u.toNNReal < p.2.toNNReal ↔ u < p.2 := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u hu.1.le, Real.coe_toNNReal p.2 hp2.1.le]
        dsimp [K_rru, h_u]; rw [hK_eq p.1 u, hK_eq p.2 u]; simp only [gt_iff_lt, h1, h2]; ring
      have hprod_hu :
          (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (h_u p.1) * ENNReal.ofReal (h_u p.2) ∂μt2) =
            (∫⁻ r₁ in Ioo 0 t, ENNReal.ofReal (h_u r₁)) *
            (∫⁻ r₂ in Ioo 0 t, ENNReal.ofReal (h_u r₂)) := by
        dsimp only [μt2]
        exact lintegral_prod_mul hm_hu.ennreal_ofReal.aemeasurable hm_hu.ennreal_ofReal.aemeasurable
      have hm_prod_hu : Measurable
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (h_u p.1) * ENNReal.ofReal (h_u p.2)) :=
        (hm_hu.comp measurable_fst).ennreal_ofReal.mul (hm_hu.comp measurable_snd).ennreal_ofReal
      rw [lintegral_congr_ae hm_pru, lintegral_const_mul _ hm_prod_hu, hprod_hu, hkernel_r u hu]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (hg₀_nn u),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hexp2 : Real.exp (-γ * (t - u)) * Real.exp (-γ * (t - u)) =
          Real.exp (-2 * γ * (t - u)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← hexp2]; ring
    exact hStep2
  have hr_real : ∫ p : ℝ × ℝ, w p.1 * w p.2 *
        (∫ u in Ioo 0 t, K_u p.1 u * K_u p.2 u * g₀ u) ∂μt2 =
      (Real.pi / Real.sin (α * Real.pi)) ^ 2 * E := by
    have hnn1 : 0 ≤ ∫ p : ℝ × ℝ, w p.1 * w p.2 *
        (∫ u in Ioo 0 t, K_u p.1 u * K_u p.2 u * g₀ u) ∂μt2 :=
      integral_nonneg_of_ae hnn_p
    have hsin_pos : 0 < Real.sin (α * Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hα_pos Real.pi_pos)
        (mul_lt_of_lt_one_left Real.pi_pos hα_lt1)
    have hnn2 : 0 ≤ (Real.pi / Real.sin (α * Real.pi)) ^ 2 * E := mul_nonneg (sq_nonneg _) hE_nn
    exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hENN_p
  rw [hr_real]
  calc c_α ^ 2 * ((Real.pi / Real.sin (α * Real.pi)) ^ 2 * E)
      = (c_α * (Real.pi / Real.sin (α * Real.pi))) ^ 2 * E := by ring
    _ = E := by rw [hpi_sin]; ring

private lemma factorizationOp_inner_eq_setIntegral {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {α lam t p : ℝ} (hlam : 0 ≤ lam) (ht0 : 0 < t)
    {Z : ℝ≥0 → H}
    (hZ_meas : AEStronglyMeasurable (fun r : ℝ ↦ Z r.toNNReal) (volume.restrict (Ioo 0 t)))
    (hZ_lp : IntegrableOn (fun r : ℝ ↦ ‖Z r.toNNReal‖ ^ p) (Ioo 0 t) volume)
    (hα_low : 1 / p < α) (hp : 1 < p) (k : ℕ) :
    ⟪(Real.sin (α * Real.pi) / Real.pi) •
        factorizationOp b ev hev α lam (fun s ↦ Z s.toNNReal) t, b k⟫_ℝ =
      (Real.sin (α * Real.pi) / Real.pi) * ∫ r in Ioo 0 t,
        ((t - r) ^ (α - 1) * Real.exp (-(ev k + lam) * (t - r))) * ⟪Z r.toNNReal, b k⟫_ℝ := by
  let μt := volume.restrict (Ioo (0 : ℝ) t)
  obtain ⟨hint_ub, _⟩ := integrableOn_rpow_sub_mul_norm_and_le hp hα_low ht0 hZ_meas hZ_lp
  let φ : ℝ → H := fun r ↦ (t - r) ^ (α - 1) • Real.exp (-lam * (t - r)) •
    b.spectralSemigroupOp ev hev (t - r) (Z r.toNNReal)
  have hφ_int : Integrable φ μt := by
    have hsm_op : AEStronglyMeasurable
        (fun r : ℝ ↦ b.spectralSemigroupOp ev hev (t - r) (Z r.toNNReal)) μt :=
      (continuous_spectralSemigroupOp_joint b ev hev).comp_aestronglyMeasurable
        ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hZ_meas)
    have hsm_φ : AEStronglyMeasurable φ μt :=
      (((measurable_const.sub measurable_id).pow_const (α - 1)).aestronglyMeasurable.smul
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).aestronglyMeasurable.smul
          hsm_op))
    refine hint_ub.mono' hsm_φ ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
    have hexp1 : Real.exp (-lam * (t - r)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hlam, hr.2])
    have hop : ‖b.spectralSemigroupOp ev hev (t - r) (Z r.toNNReal)‖ ≤ ‖Z r.toNNReal‖ :=
      (b.spectralSemigroupOp ev hev (t - r)).le_opNorm (Z r.toNNReal) |>.trans
        (mul_le_of_le_one_left (norm_nonneg _) (b.norm_spectralSemigroupOp_le_one ev hev _))
    dsimp [φ]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc (t - r) ^ (α - 1) * (Real.exp (-lam * (t - r)) *
          ‖b.spectralSemigroupOp ev hev (t - r) (Z r.toNNReal)‖)
        ≤ (t - r) ^ (α - 1) * (1 * ‖Z r.toNNReal‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hexp1 hop (norm_nonneg _) zero_le_one)
            (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _)
      _ = _ := by ring
  have hcomm := (innerSL ℝ (b k)).integral_comp_comm hφ_int
  have hφ_inner : ∫ r in Ioo 0 t,
        ((t - r) ^ (α - 1) * Real.exp (-(ev k + lam) * (t - r))) * ⟪Z r.toNNReal, b k⟫_ℝ =
      ∫ r in Ioo 0 t, (innerSL ℝ (b k)) (φ r) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    dsimp [φ]
    simp only [inner_smul_right]
    have hsa :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (b.isSelfAdjoint_spectralSemigroupOp ev hev (t - r))
    have hsa_eq :
        ⟪b k, b.spectralSemigroupOp ev hev (t - r) (Z r.toNNReal)⟫_ℝ =
          ⟪b.spectralSemigroupOp ev hev (t - r) (b k), Z r.toNNReal⟫_ℝ :=
      (hsa (b k) (Z r.toNNReal)).symm
    have hspec : b.spectralSemigroupOp ev hev (t - r) (b k) =
        Real.exp (-ev k * (t - r)) • b k := by
      rw [b.spectralSemigroupOp_apply_basis, max_eq_left (sub_nonneg.mpr hr.2.le)]
    rw [hsa_eq, hspec, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_comm (b k) (Z r.toNNReal)]
    have hexp : Real.exp (-(ev k + lam) * (t - r)) =
        Real.exp (-lam * (t - r)) * Real.exp (-ev k * (t - r)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [real_inner_smul_left, factorizationOp_apply, real_inner_comm (b k),
    ← innerSL_apply_apply ℝ (b k), ← hcomm, ← hφ_inner]

/-- Coordinate-wise $L^2(P)$ stochastic Fubini identity for singular mild stochastic convolutions:
for `0 < t ≤ T` and `1 / p < α < η₀ / 2` with `p ≥ 2`, the `k`-th eigenbasis inner product of
`(sin(α π)/π) • factorizationOp b ev hev α lam (fun s ↦ Z_mask s.toNNReal ω) t` agrees
`P`-almost surely with the `k`-th mild cylindrical Hilbert–Schmidt Wiener integral. -/
theorem factorizationOp_inner_eq_wienerIntegral {H H₀ : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀) {p : ℝ} (hp : 2 ≤ p)
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β P)
    {α lam T : ℝ} (hα_low : 1 / p < α) (hα_high : α < η₀ / 2) (hlam : 0 ≤ lam) (hT : 0 < T)
    {Φ Φ_mask : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {M_Φ : Ω → ℝ} {Z₀ Z_mask : ℝ≥0 → Ω → H}
    (hprog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ s ω (e₀ j)))
    (hΦm_prog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ_mask s ω (e₀ j)))
    (hM_nn : ∀ ω, 0 ≤ M_Φ ω)
    (hΦm_bd : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → ‖Φ_mask s ω‖ ≤ M_Φ ω)
    (hM_sq_int : Integrable (fun ω ↦ M_Φ ω ^ 2) P)
    (hΦm_ae : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, Φ_mask s ω = if (s : ℝ) ≤ T then Φ s ω else 0)
    (hZ₀_conv : IsSingularMildStochasticConv ℱ P β b ev e₀ α lam
      (fun s ω ↦ if (s : ℝ) ≤ T then Φ s ω else 0) Z₀)
    (hZm_prog : IsStronglyProgressiveOn ℱ T.toNNReal Z_mask)
    (hZm_s_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ Z_mask s.toNNReal ω)
      (volume.restrict (Ioo 0 T)))
    (hZm_int_all : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖Z_mask s.toNNReal ω‖ ^ p) (Ioo 0 T) volume)
    (hZm_prod_int : Integrable (fun q : ℝ × Ω ↦ ‖Z_mask q.1.toNNReal q.2‖ ^ p)
      ((volume.restrict (Ioo 0 T)).prod P))
    (hZm_ae_eq : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, Z_mask s ω = Z₀ s ω)
    {t : ℝ≥0} (ht0 : 0 < (t : ℝ)) (htT : (t : ℝ) ≤ T) (k : ℕ) :
    ∃ J : ℝ≥0 → Ω → ℝ,
      IsCylindricalHSWienerIntegral ℱ P β b t
        (fun s ω ↦ Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ))) •
          innerSL ℝ ((if (s : ℝ) ≤ T then Φ s ω else 0) (e₀ k))) J ∧
      ∀ᵐ ω ∂P,
        ⟪(Real.sin (α * Real.pi) / Real.pi) •
            factorizationOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at α lam
              (fun s ↦ Z_mask s.toNNReal ω) (t : ℝ), b k⟫_ℝ = J t ω := by
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hgap := (isSpectralEmbedding_iff.mp hemb).1
  have hev := hgap.nonneg_at
  have hη₀_lt1 : η₀ < 1 := (hasSpectralSummabilityGap_iff ev c η₀).mp hgap |>.2.2.1
  have hM₀_pos : 0 < M₀ := (isSpectralEmbedding_iff.mp hemb).2.2.1
  have hα_pos : 0 < α := lt_trans (by positivity) hα_low
  have hα_lt1 : α < 1 := by linarith
  have h2α_lt1 : 2 * α < 1 := by linarith
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  have ht_le_T : t ≤ T.toNNReal := NNReal.coe_le_coe.mp (htT.trans_eq hT_coe.symm)
  let v : ℝ≥0 → Ω → H := fun s ω ↦ if 0 < (s : ℝ) then Φ_mask s ω (e₀ k) else 0
  have hv_prog : IsStronglyProgressiveOn ℱ T.toNNReal v := fun u hu ↦ by
    let mU : MeasurableSpace (Iic u × Ω) := Subtype.instMeasurableSpace.prod (ℱ u)
    have hset : @MeasurableSet (Iic u × Ω) mU {q : Iic u × Ω | 0 < (q.1.1 : ℝ)} :=
      ((NNReal.continuous_coe.measurable.comp continuous_subtype_val.measurable).comp
        (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ u))) measurableSet_Ioi
    exact StronglyMeasurable.ite hset (hΦm_prog k u hu) stronglyMeasurable_const
  have hv_bd : ∀ s ≤ T.toNNReal, ∀ ω, ‖v s ω‖ ≤ M_Φ ω * M₀ := fun s hs ω ↦ by
    by_cases hs0 : 0 < (s : ℝ)
    · simp only [v, hs0, ↓reduceIte]
      have hsT : (s : ℝ) ≤ T := (NNReal.coe_le_coe.mpr hs).trans_eq hT_coe
      calc ‖Φ_mask s ω (e₀ k)‖ ≤ ‖Φ_mask s ω‖ * ‖e₀ k‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_Φ ω * M₀ := mul_le_mul (hΦm_bd s ω hs0 hsT)
            ((isSpectralEmbedding_iff.mp hemb).2.2.2.2 k) (norm_nonneg _) (hM_nn ω)
    · simp only [v, hs0, ↓reduceIte, norm_zero]
      exact mul_nonneg (hM_nn ω) hM₀_pos.le
  have hscalar_prog : ∀ (sc : ℝ≥0 → ℝ), Measurable sc →
      IsStronglyProgressiveOn ℱ t (fun s ω ↦ sc s • innerSL ℝ (v s ω)) := fun sc hsc u hu ↦ by
    let mU : MeasurableSpace (Iic u × Ω) := Subtype.instMeasurableSpace.prod (ℱ u)
    have hsc_sm : StronglyMeasurable[mU] (fun q : Iic u × Ω ↦ sc q.1.1) :=
      (hsc.comp (continuous_subtype_val.measurable.comp
        (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ u)))).stronglyMeasurable
    have hlin_sm : StronglyMeasurable[mU] (fun q : Iic u × Ω ↦ innerSL ℝ (v q.1.1 q.2)) :=
      (innerSL ℝ (E := H)).continuous.comp_stronglyMeasurable (hv_prog u (hu.trans ht_le_T))
    exact hsc_sm.smul hlin_sm
  let sc_t : ℝ≥0 → ℝ := fun s ↦ Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ)))
  have hsc_t_meas : Measurable sc_t :=
    Real.measurable_exp.comp
      (measurable_const.mul (measurable_const.sub NNReal.continuous_coe.measurable))
  have hsc_t_le1 : ∀ s ≤ t, |sc_t s| ≤ 1 := fun s hs ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have h1 : 0 ≤ ev k + lam := add_nonneg (hev k) hlam
    have h2 : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs)
    nlinarith
  have hex_sc : ∀ (sc : ℝ≥0 → ℝ) (B : ℝ → ℝ), Measurable sc →
      IntegrableOn B (Icc 0 (t : ℝ)) volume →
      (∀ s ∈ Icc (0 : ℝ) (t : ℝ), sc s.toNNReal ^ 2 ≤ B s) →
      ∃ J : ℝ≥0 → Ω → ℝ,
        IsCylindricalHSWienerIntegral ℱ P β b t (fun s ω ↦ sc s • innerSL ℝ (v s ω)) J ∧
        (∀ s ω, J s ω = J (min s t) ω) := fun sc B hsc hB_int hB_bd ↦ by
    have hK_prog := hscalar_prog sc hsc
    have hK_hs : ∀ s ≤ t, ∀ ω, (sc s • innerSL ℝ (v s ω)).IsHilbertSchmidt := fun s _ ω ↦
      (isHilbertSchmidt_innerSL (v s ω)).smul (sc s)
    have hK_ae : ∀ ω, IntegrableOn (fun s : ℝ ↦
        (sc s.toNNReal • innerSL ℝ (v s.toNNReal ω)).hilbertSchmidtNorm ^ 2)
        (Icc 0 (t : ℝ)) volume := fun ω ↦ by
      have hp_raw := isStronglyProgressiveOn_hilbertSchmidtNorm_sq b hK_prog hK_hs
      have hp_prog : IsStronglyProgressiveOn ℱ (t : ℝ).toNNReal (fun s ω ↦
          (sc s • innerSL ℝ (v s ω)).hilbertSchmidtNorm ^ 2) := by
        intro u hu; rw [Real.toNNReal_coe] at hu; exact hp_raw u hu
      have hsm_all := (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hp_prog).2 ω
      have hint_Ioo : IntegrableOn (fun s : ℝ ↦
          (sc s.toNNReal • innerSL ℝ (v s.toNNReal ω)).hilbertSchmidtNorm ^ 2)
          (Ioo 0 (t : ℝ)) volume := by
        refine ((hB_int.mono_set Ioo_subset_Icc_self).mul_const ((M_Φ ω * M₀) ^ 2)).mono'
          hsm_all ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
        have hs_le : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2.le
        rw [Real.norm_of_nonneg (sq_nonneg _), ContinuousLinearMap.hilbertSchmidtNorm_smul,
          mul_pow, hilbertSchmidtNorm_innerSL_sq, Real.norm_eq_abs, sq_abs]
        have hv_sq : ‖v s.toNNReal ω‖ ^ 2 ≤ (M_Φ ω * M₀) ^ 2 := by
          nlinarith [norm_nonneg (v s.toNNReal ω), hv_bd s.toNNReal (hs_le.trans ht_le_T) ω]
        exact mul_le_mul (hB_bd s ⟨hs.1.le, hs.2.le⟩) hv_sq (sq_nonneg _)
          ((sq_nonneg (sc s.toNNReal)).trans (hB_bd s ⟨hs.1.le, hs.2.le⟩))
      exact (hint_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm).congr_set_ae Ioc_ae_eq_Icc.symm
    have hK_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) (t : ℝ),
        (sc s.toNNReal • innerSL ℝ (v s.toNNReal ω)).hilbertSchmidtNorm ^ 2) P := by
      have hsm : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ s in Icc (0 : ℝ) (t : ℝ),
          (sc s.toNNReal • innerSL ℝ (v s.toNNReal ω)).hilbertSchmidtNorm ^ 2) :=
        (isStronglyProgressiveOn_hilbertSchmidtNorm_sq b hK_prog
          hK_hs).stronglyMeasurable_setIntegral_Icc le_rfl
      refine (hM_sq_int.const_mul ((∫ s in Icc (0 : ℝ) (t : ℝ), B s) * M₀ ^ 2)).mono'
        (hsm.mono (ℱ.le t)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
      have hmono := setIntegral_mono_on (hK_ae ω) (hB_int.mul_const ((M_Φ ω * M₀) ^ 2))
        measurableSet_Icc fun s hs ↦ by
        have hs_le : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
        rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, mul_pow, hilbertSchmidtNorm_innerSL_sq,
          Real.norm_eq_abs, sq_abs]
        have hv_sq : ‖v s.toNNReal ω‖ ^ 2 ≤ (M_Φ ω * M₀) ^ 2 := by
          nlinarith [norm_nonneg (v s.toNNReal ω), hv_bd s.toNNReal (hs_le.trans ht_le_T) ω]
        exact mul_le_mul (hB_bd s hs) hv_sq (sq_nonneg _)
          ((sq_nonneg (sc s.toNNReal)).trans (hB_bd s hs))
      rw [integral_mul_const] at hmono
      refine hmono.trans_eq ?_; ring
    obtain ⟨J, hJ, _, _, hJ_stop⟩ := hβ.exists_isCylindricalHSWienerIntegral b t hK_prog hK_hs
      (Eventually.of_forall hK_ae) hK_int
    exact ⟨J, hJ, hJ_stop⟩
  obtain ⟨J_k, hJk_v, _⟩ := hex_sc sc_t (fun _ ↦ 1) hsc_t_meas
    (integrableOn_const (C := (1 : ℝ)) (hs := isCompact_Icc.measure_lt_top.ne)) fun s hs ↦ by
      have hs_le : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
      nlinarith [hsc_t_le1 s.toNNReal hs_le, abs_nonneg (sc_t s.toNNReal), sq_abs (sc_t s.toNNReal)]
  have hJk_orig : IsCylindricalHSWienerIntegral ℱ P β b t
      (fun s ω ↦ Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ))) •
        innerSL ℝ ((if (s : ℝ) ≤ T then Φ s ω else 0) (e₀ k))) J_k := by
    let Φ_orig : ℝ≥0 → Ω → (H →L[ℝ] ℝ) := fun s ω ↦
      Real.exp (-(ev k + lam) * ((t : ℝ) - (s : ℝ))) •
        innerSL ℝ ((if (s : ℝ) ≤ T then Φ s ω else 0) (e₀ k))
    have hΦ_prog : IsStronglyProgressiveOn ℱ t Φ_orig := fun u hu ↦ by
      let mU : MeasurableSpace (Iic u × Ω) := Subtype.instMeasurableSpace.prod (ℱ u)
      have hsc_sm : StronglyMeasurable[mU] (fun q : Iic u × Ω ↦ sc_t q.1.1) :=
        (hsc_t_meas.comp (continuous_subtype_val.measurable.comp
          (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ u)))).stronglyMeasurable
      have hΦ_sm : StronglyMeasurable[mU]
          (fun q : Iic u × Ω ↦ (if (q.1 : ℝ) ≤ T then Φ q.1.1 q.2 else 0) (e₀ k)) := by
        have huT : u ≤ T.toNNReal := hu.trans ht_le_T
        rw [show (fun q : Iic u × Ω ↦ (if (q.1 : ℝ) ≤ T then Φ q.1.1 q.2 else 0) (e₀ k)) =
            (fun q : Iic u × Ω ↦ Φ q.1.1 q.2 (e₀ k)) from funext fun q ↦ by
          have hq : (q.1 : ℝ) ≤ T := (NNReal.coe_le_coe.mpr (q.1.2.trans huT)).trans_eq hT_coe
          simp only [hq, ↓reduceIte]]
        exact hprog k u huT
      exact hsc_sm.smul ((innerSL ℝ (E := H)).continuous.comp_stronglyMeasurable hΦ_sm)
    have hΦ_hs : ∀ s ≤ t, ∀ ω, (Φ_orig s ω).IsHilbertSchmidt := fun s _ ω ↦
      (isHilbertSchmidt_innerSL ((if (s : ℝ) ≤ T then Φ s ω else 0) (e₀ k))).smul (sc_t s)
    have hne0 : ∀ᵐ s : ℝ ∂(volume.restrict (Icc 0 (t : ℝ))), s ≠ 0 :=
      ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
    have hae_v_orig : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Icc 0 (t : ℝ))),
        sc_t s.toNNReal • innerSL ℝ (v s.toNNReal ω) = Φ_orig s.toNNReal ω := by
      filter_upwards [hΦm_ae] with ω hω
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with s hs hs0
      have hs_pos : 0 < (s.toNNReal : ℝ) := by
        rw [Real.coe_toNNReal s hs.1]; exact lt_of_le_of_ne hs.1 hs0.symm
      simp only [v, hs_pos, ↓reduceIte, hω s.toNNReal, Φ_orig, sc_t]
    exact hJk_v.congr_integrand_ae hΦ_prog hΦ_hs hae_v_orig
  have hv_prod_sm : AEStronglyMeasurable (fun q : ℝ × Ω ↦ ‖v q.1.toNNReal q.2‖ ^ 2)
      ((volume.restrict (Ioo 0 (t : ℝ))).prod P) := by
    have hv_prod := (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hv_prog).1
      |>.mono_measure
        (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right htT) le_rfl) le_rfl)
    exact ((continuous_norm.pow 2).comp_aestronglyMeasurable hv_prod)
  have hC_prod_int : Integrable (fun q : ℝ × Ω ↦ M₀ ^ 2 * M_Φ q.2 ^ 2)
      ((volume.restrict (Ioo 0 (t : ℝ))).prod P) := by
    rw [integrable_prod_iff]
    · exact ⟨Eventually.of_forall fun _ ↦ hM_sq_int.const_mul _,
        integrableOn_const (C := ∫ y, ‖M₀ ^ 2 * M_Φ y ^ 2‖ ∂P) (hs := measure_Ioo_lt_top.ne)⟩
    · exact (hM_sq_int.const_mul (M₀ ^ 2)).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
  have hv_sq_prod : Integrable (fun q : ℝ × Ω ↦ ‖v q.1.toNNReal q.2‖ ^ 2)
      ((volume.restrict (Ioo 0 (t : ℝ))).prod P) := by
    refine hC_prod_int.mono' hv_prod_sm ?_
    have hae_q : ∀ᵐ q : ℝ × Ω ∂((volume.restrict (Ioo 0 (t : ℝ))).prod P),
        q.1 ∈ Ioo 0 (t : ℝ) :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioo)
    refine hae_q.mono fun q hq ↦ ?_
    have hqT : q.1.toNNReal ≤ T.toNNReal :=
      Real.toNNReal_le_iff_le_coe.mpr ((hq.2.le.trans htT).trans_eq hT_coe.symm)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hbd := hv_bd q.1.toNNReal hqT q.2
    nlinarith [norm_nonneg (v q.1.toNNReal q.2), mul_nonneg (hM_nn q.2) hM₀_pos.le]
  let g : ℝ → ℝ := fun u ↦ ∫ ω, ‖v u.toNNReal ω‖ ^ 2 ∂P
  have hg_int : IntegrableOn g (Ioo 0 (t : ℝ)) volume := hv_sq_prod.integral_prod_left
  set C_g : ℝ := ∫ ω, M₀ ^ 2 * M_Φ ω ^ 2 ∂P
  have hCg_nn : 0 ≤ C_g := integral_nonneg fun ω ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  let g_raw := hg_int.aestronglyMeasurable.aemeasurable.mk g
  let g₀ : ℝ → ℝ := fun u ↦ min C_g (max 0 (g_raw u))
  have hg₀_meas : Measurable g₀ :=
    measurable_const.min
      (measurable_const.max hg_int.aestronglyMeasurable.aemeasurable.measurable_mk)
  have hg₀_nn : ∀ u, 0 ≤ g₀ u := fun u ↦ le_min hCg_nn (le_max_left _ _)
  have hg₀_le : ∀ u, g₀ u ≤ C_g := fun u ↦ min_le_left _ _
  have hg₀_ae : g =ᵐ[volume.restrict (Ioo 0 (t : ℝ))] g₀ := by
    have hmk := hg_int.aestronglyMeasurable.aemeasurable.ae_eq_mk
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hmk] with u hu hgu
    have huT : u.toNNReal ≤ T.toNNReal :=
      Real.toNNReal_le_iff_le_coe.mpr ((hu.2.le.trans htT).trans_eq hT_coe.symm)
    have hgnn : 0 ≤ g u := integral_nonneg fun _ ↦ sq_nonneg _
    have hgle : g u ≤ C_g := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hM_sq_int.const_mul _) (Eventually.of_forall fun ω ↦ ?_)
      have hbd := hv_bd u.toNNReal huT ω
      nlinarith [norm_nonneg (v u.toNNReal ω), mul_nonneg (hM_nn ω) hM₀_pos.le]
    dsimp only [g₀, g_raw]; rw [← hgu, max_eq_right hgnn, min_eq_right hgle]
  let E : ℝ := ∫ u in Ioo 0 (t : ℝ), Real.exp (-2 * (ev k + lam) * ((t : ℝ) - u)) * g₀ u
  have hE_nn : 0 ≤ E :=
    setIntegral_nonneg measurableSet_Ioo fun u _ ↦ mul_nonneg (Real.exp_pos _).le (hg₀_nn u)
  have hTerm3 : ∫ ω, J_k t ω ^ 2 ∂P = E := by
    have hiso := hJk_v.integral_norm_sq_eq le_rfl
    have heq_s : (fun ω ↦ ∫ s in Icc (0 : ℝ) (t : ℝ),
        (sc_t s.toNNReal • innerSL ℝ (v s.toNNReal ω)).hilbertSchmidtNorm ^ 2) =
        fun ω ↦ ∫ s in Ioo 0 (t : ℝ), Real.exp (-2 * (ev k + lam) * ((t : ℝ) - s)) *
          ‖v s.toNNReal ω‖ ^ 2 := by
      ext ω
      rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, mul_pow, hilbertSchmidtNorm_innerSL_sq,
        Real.norm_eq_abs, sq_abs]
      rw [show sc_t s.toNNReal ^ 2 = Real.exp (-2 * (ev k + lam) * ((t : ℝ) - s)) from by
        dsimp [sc_t]; rw [max_eq_left hs.1.le, ← Real.exp_nat_mul]
        simp only [Nat.cast_ofNat]; congr 1; ring]
    have hprod_int_E : Integrable (fun q : ℝ × Ω ↦
        Real.exp (-2 * (ev k + lam) * ((t : ℝ) - q.1)) * ‖v q.1.toNNReal q.2‖ ^ 2)
        ((volume.restrict (Ioo 0 (t : ℝ))).prod P) := by
      have hm : AEStronglyMeasurable (fun q : ℝ × Ω ↦
          Real.exp (-2 * (ev k + lam) * ((t : ℝ) - q.1)) * ‖v q.1.toNNReal q.2‖ ^ 2)
          ((volume.restrict (Ioo 0 (t : ℝ))).prod P) :=
        ((Real.measurable_exp.comp
          (measurable_const.mul (measurable_const.sub measurable_fst))).aestronglyMeasurable).mul
          hv_prod_sm
      refine hv_sq_prod.mono' hm ?_
      have hae_q : ∀ᵐ q : ℝ × Ω ∂((volume.restrict (Ioo 0 (t : ℝ))).prod P),
          q.1 ∈ Ioo 0 (t : ℝ) :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem measurableSet_Ioo)
      refine hae_q.mono fun q hq ↦ ?_
      have hexp_le : Real.exp (-2 * (ev k + lam) * ((t : ℝ) - q.1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlam, hq.2])
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) hexp_le
    calc ∫ ω, J_k t ω ^ 2 ∂P
        = ∫ ω, ‖J_k t ω‖ ^ 2 ∂P := by congr 1; ext ω; simp [Real.norm_eq_abs, sq_abs]
      _ = ∫ ω, (∫ s in Ioo 0 (t : ℝ), Real.exp (-2 * (ev k + lam) * ((t : ℝ) - s)) *
            ‖v s.toNNReal ω‖ ^ 2) ∂P := by rw [hiso, heq_s]
      _ = ∫ s in Ioo 0 (t : ℝ), Real.exp (-2 * (ev k + lam) * ((t : ℝ) - s)) * g s := by
          rw [← integral_prod_symm _ hprod_int_E, integral_prod _ hprod_int_E]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          dsimp only; rw [integral_const_mul]
      _ = E := by
          refine integral_congr_ae (hg₀_ae.mono fun u hu ↦ by dsimp only; rw [hu])
  have hex_Jr : ∀ r ∈ Ioo (0 : ℝ) (t : ℝ), ∃ Jr : ℝ≥0 → Ω → ℝ,
      IsCylindricalHSWienerIntegral ℱ P β b t (fun s ω ↦
        (if s < r.toNNReal then (r - (s : ℝ)) ^ (-α) *
          Real.exp (-(ev k + lam) * (r - (s : ℝ))) else 0) • innerSL ℝ (v s ω)) Jr ∧
      (∀ᵐ ω ∂P, ⟪Z_mask r.toNNReal ω, b k⟫_ℝ = Jr t ω) := fun r hr ↦ by
    let sc_r : ℝ≥0 → ℝ := fun s ↦
      if s < r.toNNReal then (r - (s : ℝ)) ^ (-α) * Real.exp (-(ev k + lam) * (r - (s : ℝ))) else 0
    have hsc_r_meas : Measurable sc_r := by
      have h1 : Measurable (fun s : ℝ≥0 ↦
          (r - (s : ℝ)) ^ (-α) * Real.exp (-(ev k + lam) * (r - (s : ℝ)))) :=
        ((measurable_const.sub NNReal.continuous_coe.measurable).pow_const (-α)).mul
          (Real.measurable_exp.comp
            (measurable_const.mul (measurable_const.sub NNReal.continuous_coe.measurable)))
      exact Measurable.ite measurableSet_Iio h1 measurable_const
    let Br : ℝ → ℝ := fun s ↦ if s < r then (r - s) ^ (-2 * α) else 0
    have hBr_int : IntegrableOn Br (Icc 0 (t : ℝ)) volume := by
      have h1 : IntegrableOn (fun s : ℝ ↦ (r - s) ^ (-2 * α)) (Ioc 0 r) volume := by
        have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r)
          (by linarith : -1 < -2 * α)).comp_sub_left r
        rw [sub_self, sub_zero] at hi
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mp hi.symm
      have h1_icc : IntegrableOn (fun s : ℝ ↦ (r - s) ^ (-2 * α)) (Icc 0 r) volume :=
        h1.congr_set_ae Ioc_ae_eq_Icc.symm
      refine ((h1_icc.integrable_indicator measurableSet_Icc).integrableOn.mono_set
        (subset_univ _)).congr_fun (fun s hsm ↦ ?_) measurableSet_Icc
      rw [Set.indicator_apply]
      by_cases hmem : s ∈ Icc (0 : ℝ) r <;> by_cases hsr : s < r
      · simp [Br, hmem, hsr]
      · have hreq : s = r := le_antisymm hmem.2 (not_lt.mp hsr)
        subst hreq; simp [Br, hmem, Real.zero_rpow (by linarith : -(2 * α) ≠ 0)]
      · exact False.elim (hmem ⟨hsm.1, hsr.le⟩)
      · simp [Br, hmem, hsr]
    have hBr_bd : ∀ s ∈ Icc (0 : ℝ) (t : ℝ), sc_r s.toNNReal ^ 2 ≤ Br s := fun s hs ↦ by
      have hsc_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1
      have hrc_coe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.1.le
      have hlt_iff : s.toNNReal < r.toNNReal ↔ s < r := by
        rw [← NNReal.coe_lt_coe, hsc_coe, hrc_coe]
      by_cases hsr : s < r
      · have hlt : s.toNNReal < r.toNNReal := hlt_iff.mpr hsr
        simp only [sc_r, Br, hlt, hsr, ↓reduceIte, hsc_coe]
        have hexp1 : Real.exp (-(ev k + lam) * (r - s)) ^ 2 ≤ 1 := by
          rw [← Real.exp_nat_mul, Real.exp_le_one_iff]
          simp only [Nat.cast_ofNat]
          nlinarith [hev k, hlam, hsr]
        have hrpow2 : ((r - s) ^ (-α)) ^ 2 = (r - s) ^ (-2 * α) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hsr.le)]; ring_nf
        rw [mul_pow, hrpow2]
        exact mul_le_of_le_one_right (Real.rpow_nonneg (sub_nonneg.mpr hsr.le) _) hexp1
      · have hnlt : ¬ s.toNNReal < r.toNNReal := mt hlt_iff.mp hsr
        simp [sc_r, Br, hnlt, hsr]
    obtain ⟨Jr, hJr, _⟩ := hex_sc sc_r Br hsc_r_meas hBr_int hBr_bd
    have hr_le_t : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hr.2.le
    have hJr_t_eq : ∀ᵐ ω ∂P, Jr r.toNNReal ω = Jr t ω := by
      have hstop_meas : ∀ u ≤ t, MeasurableSet[ℱ u] {ω | r.toNNReal ≤ u} := fun u _ ↦ by
        by_cases h : r.toNNReal ≤ u
        · rw [show {ω : Ω | r.toNNReal ≤ u} = Set.univ from by ext; simp [h]]
          exact @MeasurableSet.univ _ (ℱ u)
        · rw [show {ω : Ω | r.toNNReal ≤ u} = ∅ from by ext; simp [h]]
          exact @MeasurableSet.empty _ (ℱ u)
      have hJr_s := hJr.stopped hβ (fun _ ↦ hr_le_t) hstop_meas
      have hcongr : ∀ s ≤ t, ∀ ω,
          (if s ≤ r.toNNReal then sc_r s • innerSL ℝ (v s ω) else 0) =
            sc_r s • innerSL ℝ (v s ω) := fun s _ ω ↦ by
        by_cases hsr : s ≤ r.toNNReal
        · simp [hsr]
        · have hnlt : ¬ s < r.toNNReal := fun h ↦ hsr h.le
          simp [hsr, sc_r, hnlt]
      have hae := (hJr_s.congr_integrand hcongr).ae_forall_eq_of_ae_eq hβ hJr
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [hae] with ω hω
      have ht_eq := hω t le_rfl
      simpa [min_eq_right hr_le_t] using ht_eq
    obtain ⟨Jr₀, hJr₀, hJr₀_ae⟩ := (isSingularMildStochasticConv_iff.mp hZ₀_conv).2.2 r.toNNReal k
    have hJr_r_eq : ∀ᵐ ω ∂P, Jr r.toNNReal ω = Jr₀ r.toNNReal ω := by
      have hJr_sub := isCylindricalHSWienerIntegral_mono_horizon hr_le_t hJr
      have hae_int : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Icc 0 (r.toNNReal : ℝ))),
          sc_r s.toNNReal • innerSL ℝ (v s.toNNReal ω) =
            (if s.toNNReal < r.toNNReal then
              (((r.toNNReal : ℝ) - (s.toNNReal : ℝ)) ^ (-α) *
                Real.exp (-(ev k + lam) * ((r.toNNReal : ℝ) - (s.toNNReal : ℝ)))) •
              innerSL ℝ ((if (s.toNNReal : ℝ) ≤ T then Φ s.toNNReal ω else 0) (e₀ k))
            else 0) := by
        have hne0 : ∀ᵐ s : ℝ ∂(volume.restrict (Icc 0 (r.toNNReal : ℝ))), s ≠ 0 :=
          ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
        have hrc : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.1.le
        filter_upwards [hΦm_ae] with ω hω
        filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with s hs hs0
        have hs_pos : 0 < (s.toNNReal : ℝ) := by
          rw [Real.coe_toNNReal s hs.1]; exact lt_of_le_of_ne hs.1 hs0.symm
        by_cases hlt : s.toNNReal < r.toNNReal
        · simp only [sc_r, hlt, ↓reduceIte, v, hs_pos, hω s.toNNReal, hrc]
        · simp [sc_r, hlt]
      have hae := hJr_sub.ae_forall_eq_of_ae_eq hβ hJr₀ hae_int
      exact hae.mono fun ω hω ↦ hω r.toNNReal le_rfl
    refine ⟨Jr, hJr, ?_⟩
    filter_upwards [hZm_ae_eq, hJr₀_ae, hJr_r_eq, hJr_t_eq] with ω hωZ hω0 hωr hωt
    rw [hωZ r.toNNReal, hω0, ← hωr, hωt]
  let f : ℝ → Ω → ℝ := fun r ω ↦ ⟪Z_mask r.toNNReal ω, b k⟫_ℝ
  let w : ℝ → ℝ := fun r ↦ ((t : ℝ) - r) ^ (α - 1) * Real.exp (-(ev k + lam) * ((t : ℝ) - r))
  set c_α : ℝ := Real.sin (α * Real.pi) / Real.pi
  let LHS : Ω → ℝ := fun ω ↦ c_α * ∫ r in Ioo 0 (t : ℝ), w r * f r ω
  let RHS : Ω → ℝ := fun ω ↦ J_k t ω
  have hpi_sin : c_α * (Real.pi / Real.sin (α * Real.pi)) = 1 := by
    have hsin_pos : 0 < Real.sin (α * Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hα_pos Real.pi_pos)
        (mul_lt_of_lt_one_left Real.pi_pos hα_lt1)
    dsimp [c_α]; field_simp [hsin_pos.ne', Real.pi_ne_zero]
  let f_cut : ℝ × Ω → ℝ := fun q ↦ ⟪b k, Z_mask (min q.1.toNNReal T.toNNReal) q.2⟫_ℝ
  have hf_cut_sm : StronglyMeasurable f_cut := by
    let ψ : ℝ × Ω → Iic T.toNNReal × Ω :=
      fun q ↦ (⟨min q.1.toNNReal T.toNNReal, min_le_right _ _⟩, q.2)
    have hψ_meas : @Measurable (ℝ × Ω) (Iic T.toNNReal × Ω)
        ((inferInstance : MeasurableSpace ℝ).prod mΩ)
        (Subtype.instMeasurableSpace.prod mΩ) ψ :=
      @Measurable.prodMk (ℝ × Ω) ((inferInstance : MeasurableSpace ℝ).prod mΩ)
        (Iic T.toNNReal) Ω Subtype.instMeasurableSpace mΩ _ _
        (((continuous_real_toNNReal.measurable.min measurable_const).comp
          (@measurable_fst ℝ Ω _ mΩ)).subtype_mk) (@measurable_snd ℝ Ω _ mΩ)
    have hZm : StronglyMeasurable[Subtype.instMeasurableSpace.prod mΩ]
        (fun q : Iic T.toNNReal × Ω ↦ Z_mask q.1.1 q.2) :=
      (hZm_prog T.toNNReal le_rfl).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T.toNNReal))
    exact (innerSL ℝ (b k)).continuous.comp_stronglyMeasurable (hZm.comp_measurable hψ_meas)
  let μt := volume.restrict (Ioo (0 : ℝ) (t : ℝ))
  have hf_prod_sm : AEStronglyMeasurable (fun q : ℝ × Ω ↦ f q.1 q.2) (μt.prod P) := by
    have hZm_sm := (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hZm_prog).1
      |>.mono_measure
        (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right htT) le_rfl) le_rfl)
    exact ((innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable hZm_sm).congr
      (Eventually.of_forall fun q ↦ real_inner_comm _ _)
  have hf_s_sm : ∀ ω, AEStronglyMeasurable (fun r ↦ f r ω) μt := fun ω ↦
    ((innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable
      ((hZm_s_meas ω).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right htT) le_rfl))).congr
      (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  have hw_meas : Measurable w :=
    ((measurable_const.sub measurable_id).pow_const (α - 1)).mul
      (Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub measurable_id)))
  have hw_nn : ∀ r ∈ Ioo (0 : ℝ) (t : ℝ), 0 ≤ w r := fun r hr ↦
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _) (Real.exp_pos _).le
  have hf_cut_eq : ∀ (ω : Ω) {r : ℝ}, r ∈ Ioo (0 : ℝ) (t : ℝ) → f_cut (r, ω) = f r ω :=
    fun ω r hr ↦ by
      have hle : r.toNNReal ≤ T.toNNReal :=
        Real.toNNReal_le_iff_le_coe.mpr ((hr.2.le.trans htT).trans_eq hT_coe.symm)
      dsimp only [f_cut, f]; rw [min_eq_left hle, real_inner_comm]
  have hw_cut_signed : StronglyMeasurable (fun q : ℝ × Ω ↦ w q.1 * f_cut q) :=
    (hw_meas.comp measurable_fst).stronglyMeasurable.mul hf_cut_sm
  have hint_f_sm : AEStronglyMeasurable (fun ω ↦ ∫ r in Ioo 0 (t : ℝ), w r * f r ω) P :=
    (MeasureTheory.StronglyMeasurable.integral_prod_left'
      (μ := μt) hw_cut_signed).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
        rw [hf_cut_eq ω hr])
  have hint_abs_sm : AEStronglyMeasurable (fun ω ↦ ∫ r in Ioo 0 (t : ℝ), ‖w r * f r ω‖) P :=
    (MeasureTheory.StronglyMeasurable.integral_prod_left'
      (μ := μt) hw_cut_signed.norm).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
        rw [hf_cut_eq ω hr])
  have hwf_int_ω : ∀ ω, IntegrableOn (fun r ↦ ‖w r * f r ω‖) (Ioo 0 (t : ℝ)) volume ∧
      (∫ r in Ioo 0 (t : ℝ), ‖w r * f r ω‖) ^ p ≤
        (2 * (∫ r in Ioo 0 (t : ℝ), ((t : ℝ) - r) ^ ((p / (p - 1)) * (α - 1))) ^
          ((p - 1) / p)) ^ p * ∫ r in Ioo 0 (t : ℝ), ‖Z_mask r.toNNReal ω‖ ^ p := by
    intro ω
    have hZm_s_t : AEStronglyMeasurable (fun r : ℝ ↦ Z_mask r.toNNReal ω) μt :=
      (hZm_s_meas ω).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right htT) le_rfl)
    have hZm_lp_t : IntegrableOn (fun r : ℝ ↦ ‖Z_mask r.toNNReal ω‖ ^ p)
        (Ioo 0 (t : ℝ)) volume :=
      (hZm_int_all ω).mono_set (Ioo_subset_Ioo_right htT)
    obtain ⟨hint_ub, hle_ub⟩ := integrableOn_rpow_sub_mul_norm_and_le (by linarith : 1 < p)
      hα_low ht0 hZm_s_t hZm_lp_t
    have hsm_wf : AEStronglyMeasurable (fun r ↦ ‖w r * f r ω‖) μt :=
      (hw_meas.aestronglyMeasurable.mul (hf_s_sm ω)).norm
    have hbk : ‖b k‖ = 1 := b.orthonormal.norm_eq_one k
    have hbd_ae : ∀ᵐ r ∂μt, ‖‖w r * f r ω‖‖ ≤ ((t : ℝ) - r) ^ (α - 1) * ‖Z_mask r.toNNReal ω‖ :=
      (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hw_nn r hr)]
        have hexp1 : Real.exp (-(ev k + lam) * ((t : ℝ) - r)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlam, hr.2])
        have hfn : |f r ω| ≤ ‖Z_mask r.toNNReal ω‖ := by
          simpa [f, hbk] using abs_real_inner_le_norm (Z_mask r.toNNReal ω) (b k)
        calc w r * |f r ω|
            ≤ ((t : ℝ) - r) ^ (α - 1) * 1 * ‖Z_mask r.toNNReal ω‖ := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hexp1
                (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _)) hfn (abs_nonneg _)
                (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _) zero_le_one)
          _ = _ := by ring
    refine ⟨hint_ub.mono' hsm_wf hbd_ae, ?_⟩
    have hmono := setIntegral_mono_on (hint_ub.mono' hsm_wf hbd_ae) hint_ub measurableSet_Ioo
      fun r hr ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn r hr)]
        have hexp1 : Real.exp (-(ev k + lam) * ((t : ℝ) - r)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hev k, hlam, hr.2])
        have hfn : |f r ω| ≤ ‖Z_mask r.toNNReal ω‖ := by
          simpa [f, hbk] using abs_real_inner_le_norm (Z_mask r.toNNReal ω) (b k)
        calc w r * |f r ω|
            ≤ ((t : ℝ) - r) ^ (α - 1) * 1 * ‖Z_mask r.toNNReal ω‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp1
                (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _)) hfn (abs_nonneg _)
                (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _) zero_le_one)
          _ = _ := by ring
    have hp_nn : 0 ≤ (p : ℝ) := by linarith
    calc (∫ r in Ioo 0 (t : ℝ), ‖w r * f r ω‖) ^ p
        ≤ (∫ r in Ioo 0 (t : ℝ), ((t : ℝ) - r) ^ (α - 1) * ‖Z_mask r.toNNReal ω‖) ^ p :=
          Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _)
            hmono hp_nn
      _ ≤ _ := hle_ub
  have hwf_int_signed : ∀ ω, Integrable (fun r ↦ w r * f r ω) μt := fun ω ↦
    Integrable.mono (hwf_int_ω ω).1 (hw_meas.aestronglyMeasurable.mul (hf_s_sm ω))
      (Eventually.of_forall fun r ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)])
  have hLHS_abs_lp : Integrable (fun ω ↦ (∫ r in Ioo 0 (t : ℝ), ‖w r * f r ω‖) ^ p) P := by
    let C_lp : ℝ := (2 * (∫ r in Ioo 0 (t : ℝ), ((t : ℝ) - r) ^ ((p / (p - 1)) * (α - 1))) ^
      ((p - 1) / p)) ^ p
    have hZ_t_prod : Integrable (fun q : ℝ × Ω ↦ ‖Z_mask q.1.toNNReal q.2‖ ^ p) (μt.prod P) :=
      hZm_prod_int.mono_measure
        (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right htT) le_rfl) le_rfl)
    have hZ_int_P := hZ_t_prod.integral_prod_right
    have hsm_int : AEStronglyMeasurable (fun ω ↦ (∫ r in Ioo 0 (t : ℝ), ‖w r * f r ω‖) ^ p) P :=
      (hint_abs_sm.aemeasurable.pow_const p).aestronglyMeasurable
    refine (hZ_int_P.const_mul C_lp).mono' hsm_int (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _) _)]
    exact (hwf_int_ω ω).2
  have hLHS_abs_sq : Integrable (fun ω ↦ (∫ r in Ioo 0 (t : ℝ), ‖w r * f r ω‖) ^ 2) P :=
    integrable_sq_of_nonneg_integrable_rpow
      (fun ω ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _) hp hint_abs_sm
      hLHS_abs_lp
  have hLHS_sq_int : Integrable (fun ω ↦ LHS ω ^ 2) P := by
    have hLHS_sm : AEStronglyMeasurable LHS P := hint_f_sm.const_mul c_α
    refine (hLHS_abs_sq.const_mul (c_α ^ 2)).mono' (hLHS_sm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : |LHS ω| ≤ |c_α| * ∫ r in Ioo 0 (t : ℝ), ‖w r * f r ω‖ := by
      rw [show LHS ω = c_α * ∫ r in Ioo 0 (t : ℝ), w r * f r ω from rfl, abs_mul]
      exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg _)
    calc LHS ω ^ 2 = |LHS ω| ^ 2 := (sq_abs _).symm
      _ ≤ (|c_α| * ∫ r in Ioo 0 (t : ℝ), ‖w r * f r ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = c_α ^ 2 * (∫ r in Ioo 0 (t : ℝ), ‖w r * f r ω‖) ^ 2 := by rw [mul_pow, sq_abs]
  have hRHS_sq_int : Integrable (fun ω ↦ RHS ω ^ 2) P := by
    have h := (IsCylindricalHSWienerIntegral.memLp_and_integral_norm_rpow_le_bdg hβ le_rfl hJk_v
      (by norm_num : (0 : ℝ) < 2)
      (by simpa using hJk_v.integrable_integral_hilbertSchmidtNorm_sq)).2.2.1
    simpa [RHS, Real.norm_eq_abs, sq_abs] using h
  have hkernel_r : ∀ u ∈ Ioo (0 : ℝ) (t : ℝ),
      ∫⁻ r in Ioo 0 (t : ℝ), ENNReal.ofReal (w r *
        (if r.toNNReal > u.toNNReal then (r - u) ^ (-α) *
          Real.exp (-(ev k + lam) * (r - u)) else 0)) =
        ENNReal.ofReal ((Real.pi / Real.sin (α * Real.pi)) *
          Real.exp (-(ev k + lam) * ((t : ℝ) - u))) :=
    factorizationFubini_kernel_r hα_pos hα_lt1 (add_nonneg (hev k) hlam) ht0
  have hBr_int_of_mem : ∀ r ∈ Ioo (0 : ℝ) (t : ℝ),
      IntegrableOn (fun u : ℝ ↦ if u < r then (r - u) ^ (-2 * α) else 0)
        (Ioo 0 (t : ℝ)) volume := fun r hr ↦ by
    have h1 : IntegrableOn (fun u : ℝ ↦ (r - u) ^ (-2 * α)) (Ioo 0 r) volume := by
      have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r)
        (by linarith : -1 < -2 * α)).comp_sub_left r
      rw [sub_self, sub_zero] at hi
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mp hi.symm).mono_set
        Ioo_subset_Ioc_self
    refine ((h1.integrable_indicator measurableSet_Ioo).integrableOn.mono_set
      (subset_univ _)).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    rw [Set.indicator_apply]
    by_cases hum : u ∈ Ioo 0 r <;> by_cases hur : u < r
    · simp [hum, hur]
    · exact False.elim (hur hum.2)
    · exact False.elim (hum ⟨hu.1, hur⟩)
    · simp [hum, hur]
  let K_u : ℝ → ℝ → ℝ := fun r u ↦
    if u < r then (r - u) ^ (-α) * Real.exp (-(ev k + lam) * (r - u)) else 0
  have hK_u_nn : ∀ r u, 0 ≤ K_u r u := fun r u ↦ by
    dsimp [K_u]; split_ifs with h
    · exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr h.le) _) (Real.exp_pos _).le
    · exact le_rfl
  have hK_u_meas : Measurable (fun q : ℝ × ℝ ↦ K_u q.1 q.2) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (((measurable_fst.sub measurable_snd).pow_const (-α)).mul
        (Real.measurable_exp.comp (measurable_const.mul (measurable_fst.sub measurable_snd))))
      measurable_const
  have hcov_r : ∀ r₁ ∈ Ioo (0 : ℝ) (t : ℝ), ∀ r₂ ∈ Ioo (0 : ℝ) (t : ℝ),
      ∫ ω, (w r₁ * f r₁ ω) * (w r₂ * f r₂ ω) ∂P =
        w r₁ * w r₂ * ∫ u in Ioo 0 (t : ℝ), K_u r₁ u * K_u r₂ u * g₀ u := fun r₁ hr₁ r₂ hr₂ ↦ by
    obtain ⟨Jr₁, hJr₁, hJr₁_eq⟩ := hex_Jr r₁ hr₁
    obtain ⟨Jr₂, hJr₂, hJr₂_eq⟩ := hex_Jr r₂ hr₂
    have hae_fJ : (fun ω ↦ (w r₁ * f r₁ ω) * (w r₂ * f r₂ ω)) =ᵐ[P]
        fun ω ↦ (w r₁ * w r₂) * (Jr₁ t ω * Jr₂ t ω) := by
      filter_upwards [hJr₁_eq, hJr₂_eq] with ω h1 h2
      dsimp only [f]; rw [h1, h2]; ring
    rw [integral_congr_ae hae_fJ, integral_const_mul,
      IsCylindricalHSWienerIntegral.integral_mul_eq_innerSL hβ b t hJr₁ hJr₂]
    congr 1
    let B12 : ℝ → ℝ := fun u ↦
      ((if u < r₁ then (r₁ - u) ^ (-2 * α) else 0) +
       (if u < r₂ then (r₂ - u) ^ (-2 * α) else 0)) / 2
    have hB12_int : IntegrableOn B12 (Ioo 0 (t : ℝ)) volume :=
      ((hBr_int_of_mem r₁ hr₁).add (hBr_int_of_mem r₂ hr₂)).div_const 2
    have hBC_int : Integrable (fun q : ℝ × Ω ↦ B12 q.1 * (M₀ ^ 2 * M_Φ q.2 ^ 2)) (μt.prod P) := by
      rw [integrable_prod_iff]
      · refine ⟨Eventually.of_forall fun u ↦ by
            dsimp only; exact (hM_sq_int.const_mul (M₀ ^ 2)).const_mul (B12 u), ?_⟩
        simpa only [integral_const_mul, norm_mul] using hB12_int.norm.mul_const _
      · exact (hB12_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul
          ((hM_sq_int.const_mul (M₀ ^ 2)).aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)
    have hsm_u : AEStronglyMeasurable (fun q : ℝ × Ω ↦
        K_u r₁ q.1 * K_u r₂ q.1 * ‖v q.1.toNNReal q.2‖ ^ 2) (μt.prod P) :=
      (((hK_u_meas.comp (measurable_const.prodMk measurable_id)).mul
        (hK_u_meas.comp (measurable_const.prodMk measurable_id))).comp
          measurable_fst).aestronglyMeasurable.mul hv_prod_sm
    have hprod_u : Integrable (fun q : ℝ × Ω ↦
        K_u r₁ q.1 * K_u r₂ q.1 * ‖v q.1.toNNReal q.2‖ ^ 2) (μt.prod P) := by
      refine hBC_int.mono' hsm_u ?_
      have hae_q : ∀ᵐ q : ℝ × Ω ∂(μt.prod P), q.1 ∈ Ioo 0 (t : ℝ) :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem measurableSet_Ioo)
      refine hae_q.mono fun q hq ↦ ?_
      have hqT : q.1.toNNReal ≤ T.toNNReal :=
        Real.toNNReal_le_iff_le_coe.mpr ((hq.2.le.trans htT).trans_eq hT_coe.symm)
      have hvsq : ‖v q.1.toNNReal q.2‖ ^ 2 ≤ M₀ ^ 2 * M_Φ q.2 ^ 2 := by
        have hbd := hv_bd q.1.toNNReal hqT q.2
        nlinarith [norm_nonneg (v q.1.toNNReal q.2), mul_nonneg (hM_nn q.2) hM₀_pos.le]
      have hK_le : ∀ r, K_u r q.1 ^ 2 ≤ if q.1 < r then (r - q.1) ^ (-2 * α) else 0 := fun r ↦ by
        dsimp [K_u]; by_cases hqr : q.1 < r
        · simp only [hqr, ↓reduceIte, mul_pow]
          have he : Real.exp (-(ev k + lam) * (r - q.1)) ^ 2 ≤ 1 := by
            rw [← Real.exp_nat_mul, Real.exp_le_one_iff]
            simp only [Nat.cast_ofNat]
            nlinarith [hev k, hlam, hqr]
          have hr2 : ((r - q.1) ^ (-α)) ^ 2 = (r - q.1) ^ (-2 * α) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hqr.le)]; ring_nf
          rw [hr2]
          exact mul_le_of_le_one_right (Real.rpow_nonneg (sub_nonneg.mpr hqr.le) _) he
        · simp [hqr]
      have hK12_le : K_u r₁ q.1 * K_u r₂ q.1 ≤ B12 q.1 := by
        dsimp [B12]
        nlinarith [sq_nonneg (K_u r₁ q.1 - K_u r₂ q.1), hK_le r₁, hK_le r₂]
      have hB12_nn : 0 ≤ B12 q.1 := by
        dsimp [B12]
        have hnn : ∀ r, 0 ≤ if q.1 < r then (r - q.1) ^ (-2 * α) else 0 := fun r ↦ by
          split_ifs with h <;> positivity
        linarith [hnn r₁, hnn r₂]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hK_u_nn r₁ q.1) (hK_u_nn r₂ q.1))
          (sq_nonneg _))]
      exact mul_le_mul hK12_le hvsq (sq_nonneg _) hB12_nn
    have heq_in : (fun ω ↦ ∫ s in Icc (0 : ℝ) (t : ℝ),
        (if s.toNNReal < r₁.toNNReal then (r₁ - (s.toNNReal : ℝ)) ^ (-α) *
          Real.exp (-(ev k + lam) * (r₁ - (s.toNNReal : ℝ))) else 0) *
        (if s.toNNReal < r₂.toNNReal then (r₂ - (s.toNNReal : ℝ)) ^ (-α) *
          Real.exp (-(ev k + lam) * (r₂ - (s.toNNReal : ℝ))) else 0) *
        ‖v s.toNNReal ω‖ ^ 2) =
        fun ω ↦ ∫ s in Ioo 0 (t : ℝ), K_u r₁ s * K_u r₂ s * ‖v s.toNNReal ω‖ ^ 2 := by
      ext ω
      rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
      have h1c : (r₁.toNNReal : ℝ) = r₁ := Real.coe_toNNReal r₁ hr₁.1.le
      have h2c : (r₂.toNNReal : ℝ) = r₂ := Real.coe_toNNReal r₂ hr₂.1.le
      have h1_iff : s.toNNReal < r₁.toNNReal ↔ s < r₁ := by rw [← NNReal.coe_lt_coe, hsc, h1c]
      have h2_iff : s.toNNReal < r₂.toNNReal ↔ s < r₂ := by rw [← NNReal.coe_lt_coe, hsc, h2c]
      simp only [K_u, hsc, h1_iff, h2_iff]
    rw [heq_in, ← integral_prod_symm _ hprod_u, integral_prod _ hprod_u]
    refine integral_congr_ae (hg₀_ae.mono fun u hu ↦ ?_)
    dsimp only; rw [integral_const_mul]; dsimp [g] at hu; rw [hu]
  have hRHS_sm : AEStronglyMeasurable RHS P :=
    ((hJk_v.hasContinuousSupMoment.stronglyAdapted le_rfl).mono (ℱ.le t)).aestronglyMeasurable
  have hTerm2 : ∫ ω, LHS ω * RHS ω ∂P = E := by
    have hswap_int : Integrable (fun q : Ω × ℝ ↦ (w q.2 * f q.2 q.1) * RHS q.1) (P.prod μt) := by
      rw [integrable_prod_iff]
      · refine ⟨Eventually.of_forall fun ω ↦ ?_, ?_⟩
        · have h1 := (hwf_int_ω ω).1
          refine (h1.mul_const |RHS ω|).mono
            ((hw_meas.aestronglyMeasurable.mul (hf_s_sm ω)).mul_const (RHS ω))
            (Eventually.of_forall fun r ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul,
            Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)), Real.norm_eq_abs]
        · have hm_int : AEStronglyMeasurable
              (fun ω ↦ |RHS ω| * ∫ r in Ioo 0 (t : ℝ), ‖w r * f r ω‖) P :=
            (continuous_abs.comp_aestronglyMeasurable hRHS_sm).mul hint_abs_sm
          have hbd_int : Integrable (fun ω ↦ |RHS ω| * ∫ r in Ioo 0 (t : ℝ), ‖w r * f r ω‖) P := by
            refine ((hRHS_sq_int.add hLHS_abs_sq).div_const 2).mono' hm_int
              (Eventually.of_forall fun ω ↦ ?_)
            simp only [Pi.add_apply, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _)
              (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _))]
            nlinarith [sq_nonneg (|RHS ω| - ∫ r in Ioo 0 (t : ℝ), ‖w r * f r ω‖), sq_abs (RHS ω)]
          have heq_r : ∀ ω,
              (∫ r : ℝ, ‖(w (ω, r).2 * f (ω, r).2 (ω, r).1) * RHS (ω, r).1‖ ∂μt) =
                |RHS ω| * ∫ r in Ioo 0 (t : ℝ), ‖w r * f r ω‖ := fun ω ↦ by
            dsimp only
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm _ |RHS ω|]
          refine hbd_int.mono' (hm_int.congr (Eventually.of_forall fun ω ↦ (heq_r ω).symm))
            (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), heq_r ω]
      · have hsm_cut : AEStronglyMeasurable
            (fun q : Ω × ℝ ↦ (w q.2 * f_cut (q.2, q.1)) * RHS q.1) (P.prod μt) :=
          ((hw_meas.comp measurable_snd).aestronglyMeasurable.mul
            (hf_cut_sm.comp_measurable measurable_swap).aestronglyMeasurable).mul
            (hRHS_sm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
        have hae_q2 : ∀ᵐ q : Ω × ℝ ∂(P.prod μt), q.2 ∈ Ioo 0 (t : ℝ) :=
          QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
            (ae_restrict_mem measurableSet_Ioo)
        refine hsm_cut.congr (hae_q2.mono fun q hq ↦ ?_)
        have hle : q.2.toNNReal ≤ T.toNNReal :=
          Real.toNNReal_le_iff_le_coe.mpr ((hq.2.le.trans htT).trans_eq hT_coe.symm)
        dsimp only [f_cut, f]; rw [min_eq_left hle, real_inner_comm]
    have hprod_wfR : Integrable (fun q : ℝ × Ω ↦ (w q.1 * f q.1 q.2) * RHS q.2) (μt.prod P) :=
      (Measure.measurePreserving_swap (μ := μt) (ν := P)).integrable_comp
        hswap_int.aestronglyMeasurable |>.mpr hswap_int
    have hinner_r : ∀ r ∈ Ioo 0 (t : ℝ),
        ∫ ω, (w r * f r ω) * RHS ω ∂P =
          w r * ∫ u in Ioo 0 (t : ℝ), K_u r u * Real.exp (-(ev k + lam) * ((t : ℝ) - u)) * g₀ u :=
      fun r hr ↦ by
        obtain ⟨Jr, hJr, hJr_eq⟩ := hex_Jr r hr
        have hae_fJ : (fun ω ↦ (w r * f r ω) * RHS ω) =ᵐ[P] fun ω ↦ w r * (Jr t ω * J_k t ω) :=
          hJr_eq.mono fun ω hω ↦ by dsimp only [f, RHS]; rw [hω]; ring
        rw [integral_congr_ae hae_fJ, integral_const_mul,
          IsCylindricalHSWienerIntegral.integral_mul_eq_innerSL hβ b t hJr hJk_v]
        congr 1
        have hprod_u : Integrable (fun q : ℝ × Ω ↦
            K_u r q.1 * Real.exp (-(ev k + lam) * ((t : ℝ) - q.1)) * ‖v q.1.toNNReal q.2‖ ^ 2)
            (μt.prod P) := by
          let B : ℝ → ℝ := fun u ↦ if u < r then (r - u) ^ (-α) else 0
          have hB_int : IntegrableOn B (Ioo 0 (t : ℝ)) volume := by
            have h1 : IntegrableOn (fun u : ℝ ↦ (r - u) ^ (-α)) (Ioo 0 r) volume := by
              have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r)
                (by linarith : -1 < -α)).comp_sub_left r
              rw [sub_self, sub_zero] at hi
              exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mp hi.symm).mono_set
                Ioo_subset_Ioc_self
            refine ((h1.integrable_indicator measurableSet_Ioo).integrableOn.mono_set
              (subset_univ _)).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
            by_cases hur : u < r
            · have hmem : u ∈ Ioo 0 r := ⟨hu.1, hur⟩
              dsimp only [B]
              rw [Set.indicator_of_mem hmem]
              simp only [hur, ↓reduceIte]
            · have hnmem : u ∉ Ioo 0 r := fun h ↦ hur h.2
              dsimp only [B]
              rw [Set.indicator_of_notMem hnmem]
              simp only [hur, ↓reduceIte]
          have hBC_int : Integrable (fun q : ℝ × Ω ↦ B q.1 * (M₀ ^ 2 * M_Φ q.2 ^ 2))
              (μt.prod P) := by
            rw [integrable_prod_iff]
            · refine ⟨Eventually.of_forall fun u ↦ ?_, ?_⟩
              · dsimp only
                exact (hM_sq_int.const_mul (M₀ ^ 2)).const_mul (B u)
              · simpa only [integral_const_mul, norm_mul] using hB_int.norm.mul_const _
            · exact (hB_int.aestronglyMeasurable.comp_quasiMeasurePreserving
                Measure.quasiMeasurePreserving_fst).mul
                ((hM_sq_int.const_mul (M₀ ^ 2)).aestronglyMeasurable.comp_quasiMeasurePreserving
                  Measure.quasiMeasurePreserving_snd)
          have hsm_u : AEStronglyMeasurable (fun q : ℝ × Ω ↦
              K_u r q.1 * Real.exp (-(ev k + lam) * ((t : ℝ) - q.1)) *
                ‖v q.1.toNNReal q.2‖ ^ 2) (μt.prod P) :=
            ((hK_u_meas.comp (measurable_const.prodMk measurable_fst)).mul
              (Real.measurable_exp.comp (measurable_const.mul
                (measurable_const.sub measurable_fst)))).aestronglyMeasurable.mul hv_prod_sm
          refine hBC_int.mono' hsm_u ?_
          have hae_q : ∀ᵐ q : ℝ × Ω ∂(μt.prod P), q.1 ∈ Ioo 0 (t : ℝ) :=
            QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
              (ae_restrict_mem measurableSet_Ioo)
          refine hae_q.mono fun q hq ↦ ?_
          have hqT : q.1.toNNReal ≤ T.toNNReal :=
            Real.toNNReal_le_iff_le_coe.mpr ((hq.2.le.trans htT).trans_eq hT_coe.symm)
          have hvsq : ‖v q.1.toNNReal q.2‖ ^ 2 ≤ M₀ ^ 2 * M_Φ q.2 ^ 2 := by
            have hbd := hv_bd q.1.toNNReal hqT q.2
            nlinarith [norm_nonneg (v q.1.toNNReal q.2), mul_nonneg (hM_nn q.2) hM₀_pos.le]
          by_cases hqr : q.1 < r
          · have hev_lam : 0 ≤ ev k + lam := add_nonneg (hev k) hlam
            have he1 : Real.exp (-(ev k + lam) * (r - q.1)) ≤ 1 :=
              Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hev_lam) (sub_nonneg.mpr hqr.le))
            have he2 : Real.exp (-(ev k + lam) * ((t : ℝ) - q.1)) ≤ 1 :=
              Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hev_lam) (sub_nonneg.mpr hq.2.le))
            rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hK_u_nn r q.1) (Real.exp_pos _).le)
                (sq_nonneg _))]
            have hKq : K_u r q.1 = (r - q.1) ^ (-α) * Real.exp (-(ev k + lam) * (r - q.1)) := by
              dsimp [K_u]; simp only [hqr, ↓reduceIte]
            have hBq : B q.1 = (r - q.1) ^ (-α) := by
              dsimp [B]; simp only [hqr, ↓reduceIte]
            rw [hKq, hBq]
            have hfac : (r - q.1) ^ (-α) * Real.exp (-(ev k + lam) * (r - q.1)) *
                Real.exp (-(ev k + lam) * ((t : ℝ) - q.1)) ≤ (r - q.1) ^ (-α) := by
              calc (r - q.1) ^ (-α) * Real.exp (-(ev k + lam) * (r - q.1)) *
                    Real.exp (-(ev k + lam) * ((t : ℝ) - q.1))
                  ≤ ((r - q.1) ^ (-α) * 1) * 1 :=
                    mul_le_mul (mul_le_mul_of_nonneg_left he1
                      (Real.rpow_nonneg (sub_nonneg.mpr hqr.le) _)) he2 (Real.exp_pos _).le
                      (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hqr.le) _) zero_le_one)
                _ = _ := by ring
            exact mul_le_mul hfac hvsq (sq_nonneg _) (Real.rpow_nonneg (sub_nonneg.mpr hqr.le) _)
          · have hKq : K_u r q.1 = 0 := by dsimp [K_u]; simp only [hqr, ↓reduceIte]
            have hBq : B q.1 = 0 := by dsimp [B]; simp only [hqr, ↓reduceIte]
            simp [hKq, hBq]
        have heq_in : (fun ω ↦ ∫ s in Icc (0 : ℝ) (t : ℝ),
            (if s.toNNReal < r.toNNReal then (r - (s.toNNReal : ℝ)) ^ (-α) *
              Real.exp (-(ev k + lam) * (r - (s.toNNReal : ℝ))) else 0) *
              sc_t s.toNNReal * ‖v s.toNNReal ω‖ ^ 2) =
            fun ω ↦ ∫ s in Ioo 0 (t : ℝ), K_u r s *
              Real.exp (-(ev k + lam) * ((t : ℝ) - s)) * ‖v s.toNNReal ω‖ ^ 2 := by
          ext ω
          rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          have hsc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
          have hrc : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr.1.le
          have hlt_iff : s.toNNReal < r.toNNReal ↔ s < r := by rw [← NNReal.coe_lt_coe, hsc, hrc]
          simp only [K_u, sc_t, hsc, hlt_iff]
        rw [heq_in, ← integral_prod_symm _ hprod_u, integral_prod _ hprod_u]
        refine integral_congr_ae (hg₀_ae.mono fun u hu ↦ ?_)
        dsimp only
        rw [integral_const_mul]; dsimp [g] at hu; rw [hu]
    have hLHS_RHS_eq : ∫ ω, LHS ω * RHS ω ∂P =
        c_α * ∫ r in Ioo 0 (t : ℝ), w r * ∫ u in Ioo 0 (t : ℝ),
          K_u r u * Real.exp (-(ev k + lam) * ((t : ℝ) - u)) * g₀ u := by
      have heq1 : (fun ω ↦ LHS ω * RHS ω) =
          fun ω ↦ c_α * ∫ r in Ioo 0 (t : ℝ), (w r * f r ω) * RHS ω := by
        ext ω; dsimp [LHS]; rw [mul_assoc, ← integral_mul_const]
      rw [heq1, integral_const_mul, ← integral_prod_symm _ hprod_wfR, integral_prod _ hprod_wfR]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ hinner_r r hr
    rw [hLHS_RHS_eq]
    have hpos_outer : Integrable (fun r ↦ w r * ∫ u in Ioo 0 (t : ℝ),
        K_u r u * Real.exp (-(ev k + lam) * ((t : ℝ) - u)) * g₀ u) μt :=
      hprod_wfR.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
        hinner_r r hr)
    have hr_real := factorizationFubini_term2_outer_eq hα_pos hα_lt1 (add_nonneg (hev k) hlam)
      ht0 hCg_nn hE_nn hw_meas hw_nn hK_u_nn hK_u_meas (fun _ _ ↦ rfl) hg₀_meas hg₀_nn
      hg₀_le rfl hkernel_r hpos_outer
    rw [hr_real, ← mul_assoc, hpi_sin, one_mul]
  have hTerm1 : ∫ ω, LHS ω ^ 2 ∂P = E :=
    factorizationFubini_term1_eq hα_pos hα_lt1 (add_nonneg (hev k) hlam) hCg_nn hE_nn hpi_sin
      hw_meas hw_nn hf_cut_sm hf_cut_eq hwf_int_signed hLHS_abs_sq hBr_int_of_mem
      hK_u_nn hK_u_meas (fun _ _ ↦ rfl) hg₀_meas hg₀_nn hg₀_le rfl hkernel_r hcov_r
  have hprod_LR_int : Integrable (fun ω ↦ LHS ω * RHS ω) P := by
    have hLHS_sm : AEStronglyMeasurable LHS P := hint_f_sm.const_mul c_α
    refine ((hLHS_sq_int.add hRHS_sq_int).div_const 2).mono' (hLHS_sm.mul hRHS_sm)
      (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
    have hsq := sq_nonneg (|LHS ω| - |RHS ω|)
    rw [sub_sq, sq_abs, sq_abs] at hsq
    linarith
  have hdiff_aux : ∀ (a b : Ω → ℝ),
      Integrable (fun ω ↦ a ω ^ 2) P → Integrable (fun ω ↦ b ω ^ 2) P →
      Integrable (fun ω ↦ a ω * b ω) P →
      Integrable (fun ω ↦ (a ω - b ω) ^ 2) P ∧
        ∫ ω, (a ω - b ω) ^ 2 ∂P = ∫ ω, a ω ^ 2 ∂P - 2 * ∫ ω, a ω * b ω ∂P + ∫ ω, b ω ^ 2 ∂P :=
    fun a b ha hb hab ↦ by
      have hsub : Integrable (fun ω ↦ a ω ^ 2 - 2 * (a ω * b ω)) P :=
        ha.sub (hab.const_mul 2)
      have hadd : Integrable (fun ω ↦ (a ω ^ 2 - 2 * (a ω * b ω)) + b ω ^ 2) P := hsub.add hb
      have halg : (fun ω ↦ (a ω - b ω) ^ 2) = fun ω ↦ (a ω ^ 2 - 2 * (a ω * b ω)) + b ω ^ 2 :=
        funext fun ω ↦ by ring
      refine ⟨halg ▸ hadd, ?_⟩
      rw [halg, integral_add hsub hb, integral_sub ha (hab.const_mul 2), integral_const_mul]
  obtain ⟨hdiff_sq_int, hdiff_sq_eq⟩ := hdiff_aux LHS RHS hLHS_sq_int hRHS_sq_int hprod_LR_int
  have hdiff_sq_zero : ∫ ω, (LHS ω - RHS ω) ^ 2 ∂P = 0 := by
    rw [hdiff_sq_eq, hTerm1, hTerm2, hTerm3]; ring
  have hae_sq_zero : (fun ω ↦ (LHS ω - RHS ω) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hdiff_sq_int).mp hdiff_sq_zero
  have hae_LR : LHS =ᵐ[P] RHS := hae_sq_zero.mono fun ω hω ↦
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using hω))
  refine ⟨J_k, hJk_orig, hae_LR.mono fun ω hω ↦ ?_⟩
  have hω' : J_k t ω = LHS ω := hω.symm
  rw [hω']; dsimp only [LHS, c_α, w, f]
  exact factorizationOp_inner_eq_setIntegral b hev hlam ht0 (Z := fun s ↦ Z_mask s ω)
    ((hZm_s_meas ω).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right htT) le_rfl))
    ((hZm_int_all ω).mono_set (Ioo_subset_Ioo_right htT)) hα_low (by linarith : 1 < p) k

end FactorizationFubini
end PaperLib.ProbabilityTheory
end
