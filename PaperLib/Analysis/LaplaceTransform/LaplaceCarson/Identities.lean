module

public import PaperLib.Analysis.LaplaceTransform.LaplaceCarson.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Laplace–Carson Identities and Inclusion–Exclusion Survival Formulas

This module establishes the Tonelli Laplace–Carson identities in one, two, and $n$ dimensions,
expressing unilateral, bivariate, and multivariate Laplace–Stieltjes transforms as
frequency-product multiples of the Laplace transforms of cumulative distribution functions on
$(0, \infty)^n$, together with orthant inclusion–exclusion and survival-function identities.

## Main declarations

- `MeasureTheory.integrableOn_measureReal_Iic_pi_mul_exp`,
  `MeasureTheory.laplaceStieltjesPi_eq_mul_laplace`: $n$-dimensional CDF Laplace integrability and
  Laplace–Carson identity.
- `MeasureTheory.measureReal_univ_pi_Ioi_eq_sum`,
  `MeasureTheory.measureReal_univ_pi_Ioi_eq_inclusionExclusion`,
  `MeasureTheory.integral_prod_one_sub_exp_eq_survival`: orthant inclusion–exclusion and
  $n$-dimensional survival Laplace–Carson identity.
- `MeasureTheory.integrableOn_measureReal_Iic_mul_exp`,
  `MeasureTheory.integrableOn_measureReal_Ioi_mul_exp`,
  `ProbabilityTheory.laplaceStieltjes_eq_mul_laplace_Ioi`,
  `ProbabilityTheory.laplaceStieltjes_eq_mul_laplace_Ici`,
  `ProbabilityTheory.sub_laplaceStieltjes_div_eq_laplace_survival`,
  `ProbabilityTheory.one_sub_laplaceStieltjes_div_eq_laplace_survival`:
  1D Laplace–Carson identities.
- `MeasureTheory.integrableOn_measureReal_Iic_prod_mul_exp`,
  `MeasureTheory.integrableOn_measureReal_Ioi_prod_mul_exp`,
  `MeasureTheory.laplaceStieltjesBiv_eq_mul_laplace`,
  `MeasureTheory.laplaceStieltjesBiv_eq_survival`: 2D Laplace–Carson and survival identities.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal Finset BigOperators

namespace MeasureTheory

private lemma ae_map_pi_nonneg_of_finTwoArrow {H : Measure (ℝ × ℝ)}
    (hH : ∀ᵐ p ∂H, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    ∀ᵐ q ∂(H.map (MeasurableEquiv.finTwoArrow (α := ℝ)).symm), ∀ i : Fin 2, 0 ≤ q i := by
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  have hmem : ∀ᵐ q ∂(H.map e.symm), q ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) :=
    (ae_map_iff e.symm.measurable.aemeasurable
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)).mpr
      (hH.mono fun p hp i _ ↦ by fin_cases i <;> simp [e, hp.1, hp.2])
  exact hmem.mono fun q hq i ↦ hq i (Set.mem_univ i)

private lemma integral_Ioi_mul_exp_Ici_eq {s y : ℝ} (hs : 0 < s) (hy : 0 ≤ y) :
    ∫ t in Set.Ioi (0 : ℝ), Set.indicator (Set.Ici y) (fun u ↦ s * Real.exp (-(s * u))) t =
      Real.exp (-(s * y)) := by
  have hint : IntegrableOn (fun u ↦ s * Real.exp (-(s * u))) (Set.Ioi 0) :=
    ((exp_neg_integrableOn_Ioi 0 hs).const_mul s).congr
      (Eventually.of_forall fun u ↦ by simp [neg_mul])
  rw [setIntegral_indicator measurableSet_Ici]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici y = Set.Ici y ∩ Set.Ioi (0 : ℝ) := Set.inter_comm _ _
  have hcongr : Set.Ici y ∩ Set.Ioi (0 : ℝ) =ᵐ[volume] Set.Ioi y := by
    rcases eq_or_lt_of_le hy with rfl | hpos
    · rw [Set.inter_eq_right.mpr Set.Ioi_subset_Ici_self]
    · rw [Set.inter_eq_left.mpr (Set.Ici_subset_Ioi.mpr hpos)]
      exact Ioi_ae_eq_Ici.symm
  rw [hinter, setIntegral_congr_set hcongr, integral_const_mul]
  simp_rw [← neg_mul]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs) y]
  field_simp [hs.ne']

private lemma integral_Ioi_mul_exp_Iio_eq {s y : ℝ} (hs : 0 < s) (hy : 0 ≤ y) :
    ∫ t in Set.Ioi (0 : ℝ), Set.indicator (Set.Iio y) (fun u ↦ s * Real.exp (-(s * u))) t =
      1 - Real.exp (-(s * y)) := by
  have hint : IntegrableOn (fun u ↦ s * Real.exp (-(s * u))) (Set.Ioi 0) :=
    ((exp_neg_integrableOn_Ioi 0 hs).const_mul s).congr
      (Eventually.of_forall fun u ↦ by simp [neg_mul])
  rw [setIntegral_indicator measurableSet_Iio]
  have hsum := integral_Ioi_mul_exp_Ici_eq hs hy
  rw [setIntegral_indicator measurableSet_Ici] at hsum
  have hdisj : Disjoint (Set.Ioi (0 : ℝ) ∩ Set.Iio y) (Set.Ioi (0 : ℝ) ∩ Set.Ici y) :=
    (Set.Iio_disjoint_Ici le_rfl).mono Set.inter_subset_right Set.inter_subset_right
  have hunion : (Set.Ioi (0 : ℝ) ∩ Set.Iio y) ∪ (Set.Ioi (0 : ℝ) ∩ Set.Ici y) =
      Set.Ioi (0 : ℝ) := by
    rw [← Set.inter_union_distrib_left, Set.Iio_union_Ici, Set.inter_univ]
  have htot : ∫ t in Set.Ioi (0 : ℝ), s * Real.exp (-(s * t)) = 1 := by
    rw [integral_const_mul]
    simp_rw [← neg_mul]
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0]
    simp [hs.ne']
  have hadd := setIntegral_union hdisj (measurableSet_Ioi.inter measurableSet_Ici)
    (hint.mono_set Set.inter_subset_left) (hint.mono_set Set.inter_subset_left)
  rw [hunion, htot, hsum] at hadd
  linarith

private lemma tonelli_pi_laplace_kernel {n : ℕ} (H : Measure (Fin n → ℝ)) [IsFiniteMeasure H]
    (hH : ∀ᵐ y ∂H, ∀ i, 0 ≤ y i) (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (rel : ℝ → ℝ → Prop)
    (hrel_meas : MeasurableSet {p : ℝ × ℝ | rel p.1 p.2})
    (g : Fin n → ℝ → ℝ)
    (hg_meas : ∀ i, Measurable (g i))
    (hg_bd : ∀ i y, 0 ≤ y → 0 ≤ g i y ∧ g i y ≤ 1)
    (hg_int : ∀ i y, 0 ≤ y →
      ∫ t in Set.Ioi (0 : ℝ),
        Set.indicator {u : ℝ | rel u y} (fun u ↦ s i * Real.exp (-(s i * u))) t = g i y) :
    IntegrableOn (fun x : Fin n → ℝ ↦
        H.real {y : Fin n → ℝ | ∀ i, rel (x i) (y i)} * Real.exp (-(∑ i : Fin n, s i * x i)))
      (Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ))) volume ∧
      ∫ y : Fin n → ℝ, ∏ i : Fin n, g i (y i) ∂H =
        (∏ i : Fin n, s i) *
          ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
            H.real {y : Fin n → ℝ | ∀ i, rel (x i) (y i)} *
              Real.exp (-(∑ i : Fin n, s i * x i)) := by
  let P : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ))
  let V : Measure (Fin n → ℝ) := volume.restrict P
  have hV_pi : V = Measure.pi (fun _ : Fin n ↦ volume.restrict (Set.Ioi (0 : ℝ))) := by
    change (volume : Measure (Fin n → ℝ)).restrict P = _
    rw [volume_pi]
    exact Measure.restrict_pi_pi (fun _ : Fin n ↦ volume) (fun _ : Fin n ↦ Set.Ioi (0 : ℝ))
  have hS_meas : MeasurableSet
      {q : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i : Fin n, rel (q.1 i) (q.2 i)} := by
    have heq : {q : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i : Fin n, rel (q.1 i) (q.2 i)} =
        ⋂ i : Fin n, (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ (q.1 i, q.2 i)) ⁻¹'
          {p : ℝ × ℝ | rel p.1 p.2} := by
      ext q
      simp
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ hrel_meas.preimage ?_
    exact (measurable_pi_apply i).comp measurable_fst |>.prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hH_meas_set : Measurable fun x : Fin n → ℝ ↦
      H {y : Fin n → ℝ | ∀ i, rel (x i) (y i)} := by
    have hfun : (fun x : Fin n → ℝ ↦ H {y : Fin n → ℝ | ∀ i, rel (x i) (y i)}) =
        fun x ↦ ∫⁻ y, ({q : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i, rel (q.1 i) (q.2 i)}).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂H := by
      ext x
      have hset : (fun y ↦ ({q : (Fin n → ℝ) × (Fin n → ℝ) |
            ∀ i, rel (q.1 i) (q.2 i)}).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
          ({y : Fin n → ℝ | ∀ i, rel (x i) (y i)}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext y
        by_cases h : ∀ i, rel (x i) (y i)
        · simp [h]
        · simp [h]
      have hmx : MeasurableSet {y : Fin n → ℝ | ∀ i, rel (x i) (y i)} :=
        hS_meas.preimage (measurable_const.prodMk measurable_id)
      rw [hset, lintegral_indicator hmx]
      simp
    rw [hfun]
    exact Measurable.lintegral_prod_right' (measurable_const.indicator hS_meas)
  have hH_meas_real : Measurable fun x : Fin n → ℝ ↦
      H.real {y : Fin n → ℝ | ∀ i, rel (x i) (y i)} :=
    hH_meas_set.ennreal_toReal
  have hexp_int : IntegrableOn (fun x : Fin n → ℝ ↦ Real.exp (-(∑ i : Fin n, s i * x i)))
      P volume := by
    change Integrable (fun x : Fin n → ℝ ↦ Real.exp (-(∑ i : Fin n, s i * x i))) V
    rw [hV_pi]
    have hprod : (fun x : Fin n → ℝ ↦ Real.exp (-(∑ i : Fin n, s i * x i))) =
        fun x ↦ ∏ i : Fin n, Real.exp (-(s i * x i)) := by
      ext x
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    rw [hprod]
    have hexp_i (i : Fin n) :
        Integrable (fun x : ℝ ↦ Real.exp (-(s i * x))) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (exp_neg_integrableOn_Ioi 0 (hs i)).congr (Eventually.of_forall fun x ↦ by simp [neg_mul])
    exact Integrable.fin_nat_prod hexp_i
  have hRHS_int : IntegrableOn (fun x : Fin n → ℝ ↦
      H.real {y : Fin n → ℝ | ∀ i, rel (x i) (y i)} * Real.exp (-(∑ i : Fin n, s i * x i)))
      P volume := by
    refine (hexp_int.const_mul (H.real Set.univ)).mono'
      ((hH_meas_real.aestronglyMeasurable.restrict).mul
        (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    filter_upwards with x
    simp_rw [Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (measureReal_mono (Set.subset_univ _)) (Real.exp_pos _).le
  let K : (Fin n → ℝ) → (Fin n → ℝ) → ℝ≥0∞ := fun x y ↦
    ({q : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i, rel (q.1 i) (q.2 i)}).indicator
      (fun q ↦ ENNReal.ofReal ((∏ i : Fin n, s i) * Real.exp (-(∑ i : Fin n, s i * q.1 i))))
      (x, y)
  have hK_cont : Continuous fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (∏ i : Fin n, s i) * Real.exp (-(∑ i : Fin n, s i * q.1 i)) := by fun_prop
  have hK_meas : Measurable (Function.uncurry K) :=
    hK_cont.measurable.ennreal_ofReal.indicator hS_meas
  have h_prod_nonneg : 0 ≤ ∏ i : Fin n, s i := Finset.prod_nonneg fun i _ ↦ (hs i).le
  have hlhs_y (y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i) :
      ∫⁻ x, K x y ∂V = ENNReal.ofReal (∏ i : Fin n, g i (y i)) := by
    let φ : Fin n → ℝ → ℝ := fun i t ↦
      Set.indicator {u : ℝ | rel u (y i)} (fun u ↦ s i * Real.exp (-(s i * u))) t
    have hφ_int (i : Fin n) : Integrable (φ i) (volume.restrict (Set.Ioi 0)) := by
      have hi : Integrable (fun u ↦ s i * Real.exp (-(s i * u))) (volume.restrict (Set.Ioi 0)) :=
        ((exp_neg_integrableOn_Ioi 0 (hs i)).const_mul (s i)).congr
          (Eventually.of_forall fun u ↦ by simp [neg_mul])
      exact hi.indicator (hrel_meas.preimage (measurable_id.prodMk measurable_const))
    have hK_eq (x : Fin n → ℝ) :
        K x y = ENNReal.ofReal (∏ i : Fin n, φ i (x i)) := by
      by_cases hx : ∀ i : Fin n, rel (x i) (y i)
      · have hprod : (∏ i : Fin n, φ i (x i)) =
            (∏ i : Fin n, s i) * Real.exp (-(∑ i : Fin n, s i * x i)) := by
          have h1 : ∀ i, φ i (x i) = s i * Real.exp (-(s i * x i)) := fun i ↦
            Set.indicator_of_mem (hx i) _
          simp_rw [h1, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
        have hmem : (x, y) ∈ {q : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i, rel (q.1 i) (q.2 i)} := hx
        dsimp only [K]
        rw [Set.indicator_of_mem hmem, hprod]
      · obtain ⟨i₀, hi₀⟩ : ∃ i, ¬ rel (x i) (y i) := by
          by_contra hc
          exact hx fun i ↦ by by_contra hi; exact hc ⟨i, hi⟩
        have hnot : (x, y) ∉
            {q : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i, rel (q.1 i) (q.2 i)} := hx
        have hzero : ∏ i : Fin n, φ i (x i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
        dsimp only [K]
        rw [Set.indicator_of_notMem hnot, hzero, ENNReal.ofReal_zero]
    simp_rw [hK_eq]
    have hV_int : Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, φ i (x i)) V := by
      rw [hV_pi]
      exact Integrable.fin_nat_prod hφ_int
    rw [← ofReal_integral_eq_lintegral_ofReal hV_int (Eventually.of_forall fun x ↦
      Finset.prod_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦
        mul_nonneg (hs i).le (Real.exp_pos _).le) _)]
    rw [hV_pi, integral_fin_nat_prod_eq_prod φ]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ hg_int i (y i) (hy i)
  have hrhs_x (x : Fin n → ℝ) :
      ∫⁻ y, K x y ∂H =
        H {y : Fin n → ℝ | ∀ i, rel (x i) (y i)} *
          ENNReal.ofReal ((∏ i : Fin n, s i) * Real.exp (-(∑ i : Fin n, s i * x i))) := by
    have hmx : MeasurableSet {y : Fin n → ℝ | ∀ i, rel (x i) (y i)} :=
      hS_meas.preimage (measurable_const.prodMk measurable_id)
    have hK_eq : (fun y ↦ K x y) = ({y : Fin n → ℝ | ∀ i, rel (x i) (y i)}).indicator
        (fun _ ↦ ENNReal.ofReal ((∏ i : Fin n, s i) * Real.exp (-(∑ i : Fin n, s i * x i)))) := by
      ext y
      by_cases hxy : ∀ i, rel (x i) (y i)
      · simp [K, hxy]
      · simp [K, hxy]
    rw [hK_eq, lintegral_indicator hmx, lintegral_const, Measure.restrict_apply_univ, mul_comm]
  have hswap := lintegral_lintegral_swap (μ := V) (ν := H) hK_meas.aemeasurable
  have hlhs_int : ∫⁻ y, ∫⁻ x, K x y ∂V ∂H =
      ENNReal.ofReal (∫ y : Fin n → ℝ, ∏ i : Fin n, g i (y i) ∂H) := by
    have hcongr : (fun y ↦ ∫⁻ x, K x y ∂V) =ᵐ[H]
        fun y ↦ ENNReal.ofReal (∏ i : Fin n, g i (y i)) :=
      hH.mono fun y hy ↦ hlhs_y y hy
    rw [lintegral_congr_ae hcongr]
    have hg_prod_meas : Measurable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, g i (y i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hg_meas i).comp (measurable_pi_apply i)
    have hg_prod_int : Integrable (fun y : Fin n → ℝ ↦ ∏ i : Fin n, g i (y i)) H := by
      refine (integrable_const (1 : ℝ)).mono' hg_prod_meas.aestronglyMeasurable ?_
      filter_upwards [hH] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (hg_bd i (y i) (hy i)).1)]
      exact Finset.prod_le_one₀ (fun i _ ↦ (hg_bd i (y i) (hy i)).1)
        fun i _ ↦ (hg_bd i (y i) (hy i)).2
    have hg_prod_nn : 0 ≤ᵐ[H] fun y : Fin n → ℝ ↦ ∏ i : Fin n, g i (y i) :=
      hH.mono fun y hy ↦ Finset.prod_nonneg fun i _ ↦ (hg_bd i (y i) (hy i)).1
    exact (ofReal_integral_eq_lintegral_ofReal hg_prod_int hg_prod_nn).symm
  have hrhs_int : ∫⁻ x, ∫⁻ y, K x y ∂H ∂V =
      ENNReal.ofReal ((∏ i : Fin n, s i) *
        ∫ x in P, H.real {y : Fin n → ℝ | ∀ i, rel (x i) (y i)} *
          Real.exp (-(∑ i : Fin n, s i * x i))) := by
    simp_rw [hrhs_x]
    have hcongr : (fun x : Fin n → ℝ ↦ H {y : Fin n → ℝ | ∀ i, rel (x i) (y i)} *
          ENNReal.ofReal ((∏ i : Fin n, s i) * Real.exp (-(∑ i : Fin n, s i * x i)))) =
        fun x ↦ ENNReal.ofReal ((∏ i : Fin n, s i) *
          (H.real {y : Fin n → ℝ | ∀ i, rel (x i) (y i)} *
            Real.exp (-(∑ i : Fin n, s i * x i)))) := by
      ext x
      rw [← ofReal_measureReal, ← ENNReal.ofReal_mul measureReal_nonneg]
      congr 1
      ring
    rw [hcongr]
    have hconst_int : Integrable (fun x : Fin n → ℝ ↦ (∏ i : Fin n, s i) *
        (H.real {y : Fin n → ℝ | ∀ i, rel (x i) (y i)} *
          Real.exp (-(∑ i : Fin n, s i * x i)))) V := hRHS_int.const_mul _
    have hconst_nn : ∀ x : Fin n → ℝ, 0 ≤ (∏ i : Fin n, s i) *
        (H.real {y : Fin n → ℝ | ∀ i, rel (x i) (y i)} *
          Real.exp (-(∑ i : Fin n, s i * x i))) := fun x ↦
      mul_nonneg h_prod_nonneg (mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
    rw [← ofReal_integral_eq_lintegral_ofReal hconst_int (Eventually.of_forall hconst_nn),
      integral_const_mul]
  have heq_enn : ENNReal.ofReal (∫ y : Fin n → ℝ, ∏ i : Fin n, g i (y i) ∂H) =
      ENNReal.ofReal ((∏ i : Fin n, s i) *
        ∫ x in P, H.real {y : Fin n → ℝ | ∀ i, rel (x i) (y i)} *
          Real.exp (-(∑ i : Fin n, s i * x i))) := by
    rw [← hlhs_int, ← hrhs_int, hswap]
  have hlhs_nn : 0 ≤ ∫ y : Fin n → ℝ, ∏ i : Fin n, g i (y i) ∂H :=
    integral_nonneg_of_ae (hH.mono fun y hy ↦
      Finset.prod_nonneg fun i _ ↦ (hg_bd i (y i) (hy i)).1)
  have hrhs_nn : 0 ≤ (∏ i : Fin n, s i) *
      ∫ x in P, H.real {y : Fin n → ℝ | ∀ i, rel (x i) (y i)} *
        Real.exp (-(∑ i : Fin n, s i * x i)) :=
    mul_nonneg h_prod_nonneg (integral_nonneg fun x ↦
      mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
  exact ⟨hRHS_int, (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp heq_enn⟩

/-- Integrability of `x ↦ H.real (Set.Iic x) * Real.exp (-(∑ i, s i * x i))` on `(0, ∞)^n`
for any finite measure `H` on `Fin n → ℝ` and `s i > 0`. -/
theorem integrableOn_measureReal_Iic_pi_mul_exp {n : ℕ} (H : Measure (Fin n → ℝ))
    [IsFiniteMeasure H] {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) :
    IntegrableOn (fun x : Fin n → ℝ ↦ H.real (Set.Iic x) * Real.exp (-(∑ i : Fin n, s i * x i)))
      (Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ))) volume := by
  let P : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ))
  let V : Measure (Fin n → ℝ) := volume.restrict P
  have hV_pi : V = Measure.pi (fun _ : Fin n ↦ volume.restrict (Set.Ioi (0 : ℝ))) := by
    change (volume : Measure (Fin n → ℝ)).restrict P = _
    rw [volume_pi]
    exact Measure.restrict_pi_pi (fun _ : Fin n ↦ volume) (fun _ : Fin n ↦ Set.Ioi (0 : ℝ))
  have hexp_int : IntegrableOn (fun x : Fin n → ℝ ↦ Real.exp (-(∑ i : Fin n, s i * x i)))
      P volume := by
    change Integrable (fun x : Fin n → ℝ ↦ Real.exp (-(∑ i : Fin n, s i * x i))) V
    rw [hV_pi]
    have hprod : (fun x : Fin n → ℝ ↦ Real.exp (-(∑ i : Fin n, s i * x i))) =
        fun x ↦ ∏ i : Fin n, Real.exp (-(s i * x i)) := by
      ext x
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    rw [hprod]
    have hexp_i (i : Fin n) :
        Integrable (fun x : ℝ ↦ Real.exp (-(s i * x))) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (exp_neg_integrableOn_Ioi 0 (hs i)).congr (Eventually.of_forall fun x ↦ by simp [neg_mul])
    exact Integrable.fin_nat_prod hexp_i
  refine (hexp_int.const_mul (H.real Set.univ)).mono'
    (((measurable_measureReal_Iic_pi H).aestronglyMeasurable.restrict).mul
      (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards with x
  simp_rw [Real.norm_eq_abs]
  rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (measureReal_mono (Set.subset_univ _)) (Real.exp_pos _).le

/-- **$n$-dimensional Laplace–Carson identity**: for any finite measure `H` on `Fin n → ℝ`
concentrated on `[0, ∞)^n` and positive frequencies `s i > 0`, `laplaceStieltjesPi H s` equals
`(∏ i, s i)` times the multivariate Laplace integral of the CDF `H.real (Set.Iic x)` over
`(0, ∞)^n`. -/
theorem laplaceStieltjesPi_eq_mul_laplace {n : ℕ} {H : Measure (Fin n → ℝ)} [IsFiniteMeasure H]
    (hH : ∀ᵐ x ∂H, ∀ i, 0 ≤ x i) {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) :
    laplaceStieltjesPi H s = (∏ i : Fin n, s i) *
      ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
        H.real (Set.Iic x) * Real.exp (-(∑ i : Fin n, s i * x i)) := by
  have ht := (tonelli_pi_laplace_kernel H hH s hs (fun t y ↦ y ≤ t)
    (measurableSet_le measurable_snd measurable_fst)
    (fun i y ↦ Real.exp (-(s i * y))) (fun i ↦ by fun_prop)
    (fun i y hy ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [hs i])⟩)
    (fun i y hy ↦ integral_Ioi_mul_exp_Ici_eq (hs i) hy)).2
  have hprod : (fun y : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-(s i * y i))) =
      fun y ↦ Real.exp (-(∑ i : Fin n, s i * y i)) := by
    ext y
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hset (x : Fin n → ℝ) : {y : Fin n → ℝ | ∀ i, y i ≤ x i} = Set.Iic x := by
    ext y
    rfl
  simp_rw [hprod, hset] at ht
  rw [laplaceStieltjesPi_eq_integral hH, ht]

/-- **Inclusion–exclusion formula for orthant survival probabilities (sum form)** on `Fin n → ℝ`:
for any finite measure `H` on `Fin n → ℝ` and `x : Fin n → ℝ`,
`H.real (Set.univ.pi fun i ↦ Set.Ioi (x i)) = ∑ I, (-1) ^ I.card * H.real {y | ∀ i ∈ I, y i ≤ x i}`.
-/
theorem measureReal_univ_pi_Ioi_eq_sum {n : ℕ} (H : Measure (Fin n → ℝ)) [IsFiniteMeasure H]
    (x : Fin n → ℝ) :
    H.real (Set.univ.pi fun i ↦ Set.Ioi (x i)) =
      ∑ I : Finset (Fin n), (-1 : ℝ) ^ I.card * H.real {y : Fin n → ℝ | ∀ i ∈ I, y i ≤ x i} := by
  let f : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦
    Set.indicator {z : Fin n → ℝ | z i ≤ x i} (fun _ ↦ (1 : ℝ)) y
  have hprod (y : Fin n → ℝ) :
      Set.indicator (Set.univ.pi fun i ↦ Set.Ioi (x i)) (fun _ ↦ (1 : ℝ)) y =
        ∏ i : Fin n, (1 - f i y) := by
    by_cases hy : y ∈ Set.univ.pi fun i ↦ Set.Ioi (x i)
    · have hy' : ∀ i, x i < y i := fun i ↦ hy i (Set.mem_univ i)
      rw [Set.indicator_of_mem hy]
      symm
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp [f, not_le.mpr (hy' i)]
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_univ_pi, Set.mem_Ioi, not_forall, not_lt] at hy
      rcases hy with ⟨i₀, hi₀⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [f, hi₀]
  have hexpand (y : Fin n → ℝ) :
      (∏ i : Fin n, (1 - f i y)) =
        ∑ I : Finset (Fin n), (-1 : ℝ) ^ I.card *
          Set.indicator {z : Fin n → ℝ | ∀ i ∈ I, z i ≤ x i} (fun _ ↦ (1 : ℝ)) y := by
    have hadd : (∏ i : Fin n, (1 - f i y)) = ∏ i ∈ Finset.univ, ((-f i y) + (1 : ℝ)) :=
      Finset.prod_congr rfl fun i _ ↦ sub_eq_neg_add _ _
    rw [hadd, Finset.prod_add]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    simp only [Finset.prod_const_one, mul_one, Finset.prod_neg]
    congr 1
    by_cases hI : ∀ i ∈ I, y i ≤ x i
    · rw [Set.indicator_of_mem hI]
      exact Finset.prod_eq_one fun i hi ↦ Set.indicator_of_mem (hI i hi) _
    · rw [Set.indicator_of_notMem hI]
      push Not at hI
      rcases hI with ⟨i₀, hi₀, hnot⟩
      refine Finset.prod_eq_zero hi₀ ?_
      exact Set.indicator_of_notMem (show y ∉ {z : Fin n → ℝ | z i₀ ≤ x i₀} from not_le.mpr hnot) _
  have hI_meas (I : Finset (Fin n)) :
      MeasurableSet {z : Fin n → ℝ | ∀ i ∈ I, z i ≤ x i} := by
    rw [show {z : Fin n → ℝ | ∀ i ∈ I, z i ≤ x i} =
        ⋂ i ∈ (I : Set (Fin n)), {z : Fin n → ℝ | z i ≤ x i} from by ext z; simp]
    exact MeasurableSet.biInter (Finset.countable_toSet I) fun i _ ↦
      measurableSet_le (measurable_pi_apply i) measurable_const
  have hint_term (I : Finset (Fin n)) :
      Integrable (fun y : Fin n → ℝ ↦ (-1 : ℝ) ^ I.card *
        Set.indicator {z : Fin n → ℝ | ∀ i ∈ I, z i ≤ x i} (fun _ ↦ (1 : ℝ)) y) H :=
    ((integrable_const (1 : ℝ)).indicator (hI_meas I)).const_mul _
  have hL : H.real (Set.univ.pi fun i ↦ Set.Ioi (x i)) =
      ∫ y, Set.indicator (Set.univ.pi fun i ↦ Set.Ioi (x i)) (fun _ ↦ (1 : ℝ)) y ∂H := by
    rw [integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)]
    simp
  have hR (I : Finset (Fin n)) :
      H.real {y : Fin n → ℝ | ∀ i ∈ I, y i ≤ x i} =
        ∫ y, Set.indicator {z : Fin n → ℝ | ∀ i ∈ I, z i ≤ x i} (fun _ ↦ (1 : ℝ)) y ∂H := by
    rw [integral_indicator (hI_meas I)]
    simp
  rw [hL]
  simp_rw [hprod, hexpand]
  rw [integral_finsetSum _ fun I _ ↦ hint_term I]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [integral_const_mul, ← hR I]

/-- **Inclusion–exclusion formula for orthant survival probabilities (grouped cardinality form)**
on `Fin n → ℝ` for `[IsProbabilityMeasure H]`. -/
theorem measureReal_univ_pi_Ioi_eq_inclusionExclusion {n : ℕ} (H : Measure (Fin n → ℝ))
    [IsProbabilityMeasure H] (x : Fin n → ℝ) :
    H.real (Set.univ.pi fun i ↦ Set.Ioi (x i)) =
      1 + ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          H.real {y : Fin n → ℝ | ∀ i ∈ I, y i ≤ x i} := by
  rw [measureReal_univ_pi_Ioi_eq_sum]
  have hfib : (∑ I : Finset (Fin n),
      (-1 : ℝ) ^ I.card * H.real {y : Fin n → ℝ | ∀ i ∈ I, y i ≤ x i}) =
      ∑ k ∈ Finset.range (n + 1), ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (-1 : ℝ) ^ I.card * H.real {y : Fin n → ℝ | ∀ i ∈ I, y i ≤ x i} := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
      (fun I _ ↦ Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le (Finset.card_le_univ I)))]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr (by ext I; simp) fun _ _ ↦ rfl
  rw [hfib, Finset.sum_range_succ']
  have h0 : (∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard 0,
      (-1 : ℝ) ^ I.card * H.real {y : Fin n → ℝ | ∀ i ∈ I, y i ≤ x i}) = 1 := by
    simp
  have hrest : (∑ k ∈ Finset.range n,
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1),
        (-1 : ℝ) ^ I.card * H.real {y : Fin n → ℝ | ∀ i ∈ I, y i ≤ x i}) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ k *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          H.real {y : Fin n → ℝ | ∀ i ∈ I, y i ≤ x i} := by
    have hIcc : Finset.Icc 1 n = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, hn⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hk⟩ ↦ by subst hk; omega⟩
    rw [hIcc, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [(Finset.mem_powersetCard.mp hI).2]
  rw [h0, hrest, add_comm]

/-- **$n$-dimensional survival Laplace–Carson identity**: for `[IsFiniteMeasure H]` on `Fin n → ℝ`
concentrated on `[0, ∞)^n` and `∀ i, 0 < s i`, integrating `∏ i, (1 - exp(-(s i * x i)))`
equals `(∏ i, s i)` times the Laplace integral of `H.real (Set.univ.pi fun i ↦ Set.Ioi (x i))`
over `(0, ∞)^n`. -/
theorem integral_prod_one_sub_exp_eq_survival {n : ℕ} {H : Measure (Fin n → ℝ)}
    [IsFiniteMeasure H] (hH : ∀ᵐ x ∂H, ∀ i, 0 ≤ x i) {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) :
    ∫ x : Fin n → ℝ, (∏ i : Fin n, (1 - Real.exp (-(s i * x i)))) ∂H =
      (∏ i : Fin n, s i) *
        ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
          H.real (Set.univ.pi fun i ↦ Set.Ioi (x i)) * Real.exp (-(∑ i : Fin n, s i * x i)) := by
  have ht := (tonelli_pi_laplace_kernel H hH s hs (fun t y ↦ t < y)
    (measurableSet_lt measurable_fst measurable_snd)
    (fun i y ↦ 1 - Real.exp (-(s i * y))) (fun i ↦ by fun_prop)
    (fun i y hy ↦ ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hs i])),
      by linarith [(Real.exp_pos (-(s i * y))).le]⟩)
    (fun i y hy ↦ integral_Ioi_mul_exp_Iio_eq (hs i) hy)).2
  have hset (x : Fin n → ℝ) : {y : Fin n → ℝ | ∀ i, x i < y i} =
      Set.univ.pi fun i ↦ Set.Ioi (x i) := by
    ext y
    simp
  simp_rw [hset] at ht
  exact ht

/-- Integrability of `x ↦ μ.real (Set.Iic x) * Real.exp (-(s * x))` on `(0, ∞)` for any
finite measure `μ` and `s > 0`. -/
theorem integrableOn_measureReal_Iic_mul_exp (μ : Measure ℝ) [IsFiniteMeasure μ]
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ μ.real (Set.Iic x) * Real.exp (-(s * x))) (Set.Ioi 0) volume := by
  have hm : Measurable (fun x : ℝ ↦ μ.real (Set.Iic x)) :=
    Monotone.measurable fun a b hab ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hab)
  have hexp : IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x))) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hs).congr (Eventually.of_forall fun x ↦ by simp [neg_mul])
  refine (hexp.const_mul (μ.real Set.univ)).mono'
    ((hm.aestronglyMeasurable.restrict).mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards with x
  simp_rw [Real.norm_eq_abs]
  rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (measureReal_mono (Set.subset_univ _)) (Real.exp_pos _).le

/-- Integrability of `x ↦ μ.real (Set.Ioi x) * Real.exp (-(s * x))` on `(0, ∞)` for any
finite measure `μ` and `s > 0`. -/
theorem integrableOn_measureReal_Ioi_mul_exp (μ : Measure ℝ) [IsFiniteMeasure μ]
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ μ.real (Set.Ioi x) * Real.exp (-(s * x))) (Set.Ioi 0) volume := by
  have hm : Measurable (fun x : ℝ ↦ μ.real (Set.Ioi x)) :=
    Antitone.measurable fun a b hab ↦ measureReal_mono (Set.Ioi_subset_Ioi hab)
  have hexp : IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x))) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hs).congr (Eventually.of_forall fun x ↦ by simp [neg_mul])
  refine (hexp.const_mul (μ.real Set.univ)).mono'
    ((hm.aestronglyMeasurable.restrict).mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards with x
  simp_rw [Real.norm_eq_abs]
  rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (measureReal_mono (Set.subset_univ _)) (Real.exp_pos _).le

end MeasureTheory

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-- **1D Laplace–Carson identity on `(0, ∞)`**: for `[IsFiniteMeasure μ]` concentrated on
`[0, ∞)` and `s > 0`,
`laplaceStieltjes μ s = s * ∫ x in Set.Ioi 0, μ.real (Set.Iic x) * exp (-(s * x))`. -/
theorem laplaceStieltjes_eq_mul_laplace_Ioi {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {s : ℝ} (hs : 0 < s) :
    laplaceStieltjes μ s =
      s * ∫ x in Set.Ioi (0 : ℝ), μ.real (Set.Iic x) * Real.exp (-(s * x)) := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let H : Measure (Fin 1 → ℝ) := μ.map e.symm
  have hH_nn : ∀ᵐ q ∂H, ∀ i : Fin 1, 0 ≤ q i :=
    (ae_map_iff e.symm.measurable.aemeasurable
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)).mpr
      (hμ.mono fun x hx i _ ↦ by simpa [e] using hx) |>.mono fun q hq i ↦ hq i (Set.mem_univ i)
  have ht := laplaceStieltjesPi_eq_mul_laplace hH_nn (s := fun _ ↦ s) (fun _ ↦ hs)
  have hL : laplaceStieltjesPi H (fun _ ↦ s) = laplaceStieltjes μ s := by
    rw [laplaceStieltjesPi_eq_integral hH_nn, laplaceStieltjes_eq_integral hμ,
      integral_map e.symm.measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    simp [e]
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hpre_Ioi : e.symm ⁻¹' (Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioi (0 : ℝ))) = Set.Ioi (0 : ℝ) := by
    ext x
    simp [e]
  have hIic_map (x : ℝ) : H.real (Set.Iic (e.symm x)) = μ.real (Set.Iic x) := by
    rw [measureReal_def, Measure.map_apply e.symm.measurable measurableSet_Iic, ← measureReal_def]
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_Iic, e, MeasurableEquiv.funUnique_symm_apply]
    exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩
  have hR : (∫ x in Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioi (0 : ℝ)),
        H.real (Set.Iic x) * Real.exp (-(∑ i : Fin 1, s * x i))) =
      ∫ x in Set.Ioi (0 : ℝ), μ.real (Set.Iic x) * Real.exp (-(s * x)) := by
    rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun x ↦ H.real (Set.Iic x) * Real.exp (-(∑ i : Fin 1, s * x i))) _, hpre_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [hIic_map x]
    simp [e]
  rw [hL, hR] at ht
  simpa using ht

/-- **1D Laplace–Carson identity on `[0, ∞)`** for `[IsFiniteMeasure μ]` concentrated on
`[0, ∞)` and `s > 0`. -/
theorem laplaceStieltjes_eq_mul_laplace_Ici {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {s : ℝ} (hs : 0 < s) :
    laplaceStieltjes μ s =
      s * ∫ x in Set.Ici (0 : ℝ), μ.real (Set.Iic x) * Real.exp (-(s * x)) := by
  rw [laplaceStieltjes_eq_mul_laplace_Ioi hμ hs, setIntegral_congr_set Ioi_ae_eq_Ici]

/-- **1D survival Laplace–Carson identity** for any finite measure `μ` concentrated on `[0, ∞)`
and `s > 0`. -/
theorem sub_laplaceStieltjes_div_eq_laplace_survival {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {s : ℝ} (hs : 0 < s) :
    (μ.real (Set.Ici 0) - laplaceStieltjes μ s) / s =
      ∫ x in Set.Ioi (0 : ℝ), μ.real (Set.Ioi x) * Real.exp (-(s * x)) := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let H : Measure (Fin 1 → ℝ) := μ.map e.symm
  have hH_nn : ∀ᵐ q ∂H, ∀ i : Fin 1, 0 ≤ q i :=
    (ae_map_iff e.symm.measurable.aemeasurable
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)).mpr
      (hμ.mono fun x hx i _ ↦ by simpa [e] using hx) |>.mono fun q hq i ↦ hq i (Set.mem_univ i)
  have ht := integral_prod_one_sub_exp_eq_survival hH_nn (s := fun _ ↦ s) (fun _ ↦ hs)
  have hL : (∫ x : Fin 1 → ℝ, (∏ i : Fin 1, (1 - Real.exp (-(s * x i)))) ∂H) =
      μ.real (Set.Ici 0) - laplaceStieltjes μ s := by
    rw [integral_map e.symm.measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    have hcongr : (fun x : ℝ ↦ ∏ i : Fin 1, (1 - Real.exp (-(s * e.symm x i)))) =
        fun x ↦ 1 - Real.exp (-(s * x)) := by
      ext x
      simp [e]
    rw [hcongr]
    have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-(s * x))) μ := by
      have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-(s * x))) μ :=
        (Continuous.aestronglyMeasurable (by fun_prop))
      refine (integrable_const (1 : ℝ)).mono' hm ?_
      filter_upwards [hμ] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith
    rw [integral_sub (integrable_const _) hint_exp, integral_const, smul_eq_mul, mul_one,
      ← laplaceStieltjes_eq_integral hμ s]
    have hμ' : ∀ᵐ x ∂μ, x ∈ Set.Ici (0 : ℝ) := hμ
    have hr := Measure.restrict_eq_self_of_ae_mem hμ'
    have huniv : μ.real Set.univ = μ.real (Set.Ici 0) := by
      rw [measureReal_def, measureReal_def]
      conv_lhs => rw [← hr, Measure.restrict_apply_univ]
    rw [huniv]
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hpre_Ioi : e.symm ⁻¹' (Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioi (0 : ℝ))) = Set.Ioi (0 : ℝ) := by
    ext x
    simp [e]
  have hIoi_map (x : ℝ) :
      H.real (Set.univ.pi fun i ↦ Set.Ioi (e.symm x i)) = μ.real (Set.Ioi x) := by
    rw [measureReal_def, Measure.map_apply e.symm.measurable
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi), ← measureReal_def]
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioi, e,
      MeasurableEquiv.funUnique_symm_apply]
    exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩
  have hR : (∫ x in Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioi (0 : ℝ)),
        H.real (Set.univ.pi fun i ↦ Set.Ioi (x i)) * Real.exp (-(∑ i : Fin 1, s * x i))) =
      ∫ x in Set.Ioi (0 : ℝ), μ.real (Set.Ioi x) * Real.exp (-(s * x)) := by
    rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun x ↦ H.real (Set.univ.pi fun i ↦ Set.Ioi (x i)) * Real.exp (-(∑ i : Fin 1, s * x i))) _,
      hpre_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [hIoi_map x]
    simp [e]
  rw [hL, hR] at ht
  simp only [Finset.prod_const, Finset.card_fin, pow_one] at ht
  exact (div_eq_iff hs.ne').mpr (ht.trans (mul_comm _ _))

/-- **1D survival Laplace–Carson identity for probability measures** concentrated on `[0, ∞)`
and `s > 0`. -/
theorem one_sub_laplaceStieltjes_div_eq_laplace_survival {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {s : ℝ} (hs : 0 < s) :
    (1 - laplaceStieltjes μ s) / s =
      ∫ x in Set.Ioi (0 : ℝ), μ.real (Set.Ioi x) * Real.exp (-(s * x)) := by
  have hμ' : ∀ᵐ x ∂μ, x ∈ Set.Ici (0 : ℝ) := hμ
  have hr := Measure.restrict_eq_self_of_ae_mem hμ'
  have h1 : μ.real (Set.Ici 0) = 1 := by
    rw [measureReal_def, ← Measure.restrict_apply_univ, hr, measure_univ, ENNReal.toReal_one]
  rw [← h1]
  exact sub_laplaceStieltjes_div_eq_laplace_survival hμ hs

end ProbabilityTheory

namespace MeasureTheory

/-- Integrability of `p ↦ H.real (Set.Iic p.1 ×ˢ Set.Iic p.2) * Real.exp (-(s * p.1 + t * p.2))`
on `(0, ∞) × (0, ∞)` for `[IsFiniteMeasure H]` and `s, t > 0`. -/
theorem integrableOn_measureReal_Iic_prod_mul_exp (H : Measure (ℝ × ℝ)) [IsFiniteMeasure H]
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IntegrableOn (fun p : ℝ × ℝ ↦
        H.real (Set.Iic p.1 ×ˢ Set.Iic p.2) * Real.exp (-(s * p.1 + t * p.2)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) volume := by
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  let H' : Measure (Fin 2 → ℝ) := H.map e.symm
  have hm_pi : Measurable (fun q : Fin 2 → ℝ ↦ H'.real (Set.Iic q)) :=
    measurable_measureReal_Iic_pi H'
  have hm : Measurable (fun p : ℝ × ℝ ↦ H.real (Set.Iic p.1 ×ˢ Set.Iic p.2)) := by
    have heq : (fun p : ℝ × ℝ ↦ H.real (Set.Iic p.1 ×ˢ Set.Iic p.2)) =
        fun p ↦ H'.real (Set.Iic (e.symm p)) := by
      ext p
      dsimp only [H']
      simp_rw [measureReal_def]
      rw [Measure.map_apply e.symm.measurable measurableSet_Iic]
      congr 2
      ext q
      simp [e, Pi.le_def, Fin.forall_fin_two, Prod.le_def]
    rw [heq]
    exact hm_pi.comp e.symm.measurable
  have hexp : IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (-(s * p.1 + t * p.2)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (-(s * x))) (volume.restrict (Set.Ioi 0)) :=
      (exp_neg_integrableOn_Ioi 0 hs).congr (Eventually.of_forall fun x ↦ by simp [neg_mul])
    have h2 : Integrable (fun y : ℝ ↦ Real.exp (-(t * y))) (volume.restrict (Set.Ioi 0)) :=
      (exp_neg_integrableOn_Ioi 0 ht).congr (Eventually.of_forall fun y ↦ by simp [neg_mul])
    exact (h1.mul_prod h2).congr (Eventually.of_forall fun p ↦ by
      dsimp only
      rw [← Real.exp_add]
      congr 1
      ring)
  refine (hexp.const_mul (H.real Set.univ)).mono'
    ((hm.aestronglyMeasurable.restrict).mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards with p
  simp_rw [Real.norm_eq_abs]
  rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (measureReal_mono (Set.subset_univ _)) (Real.exp_pos _).le

/-- Integrability of `p ↦ H.real (Set.Ioi p.1 ×ˢ Set.Ioi p.2) * Real.exp (-(s * p.1 + t * p.2))`
on `(0, ∞) × (0, ∞)` for `[IsFiniteMeasure H]` and `s, t > 0`. -/
theorem integrableOn_measureReal_Ioi_prod_mul_exp (H : Measure (ℝ × ℝ)) [IsFiniteMeasure H]
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IntegrableOn (fun p : ℝ × ℝ ↦
        H.real (Set.Ioi p.1 ×ˢ Set.Ioi p.2) * Real.exp (-(s * p.1 + t * p.2)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) volume := by
  have hS_meas : MeasurableSet
      {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1.1 < q.2.1 ∧ q.1.2 < q.2.2} :=
    (measurableSet_lt (measurable_fst.comp measurable_fst)
      (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd))
  have hm : Measurable (fun p : ℝ × ℝ ↦ H.real (Set.Ioi p.1 ×ˢ Set.Ioi p.2)) := by
    have hm_set : Measurable fun p : ℝ × ℝ ↦ H (Set.Ioi p.1 ×ˢ Set.Ioi p.2) := by
      have hfun : (fun p : ℝ × ℝ ↦ H (Set.Ioi p.1 ×ˢ Set.Ioi p.2)) =
          fun p ↦ ∫⁻ q, ({r : (ℝ × ℝ) × (ℝ × ℝ) | r.1.1 < r.2.1 ∧ r.1.2 < r.2.2}).indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (p, q) ∂H := by
        ext p
        have hset : (fun q ↦ ({r : (ℝ × ℝ) × (ℝ × ℝ) |
              r.1.1 < r.2.1 ∧ r.1.2 < r.2.2}).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, q)) =
            (Set.Ioi p.1 ×ˢ Set.Ioi p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext q
          by_cases h : p.1 < q.1 ∧ p.2 < q.2
          · simp [h]
          · simp [h]
        rw [hset, lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi)]
        simp
      rw [hfun]
      exact Measurable.lintegral_prod_right' (measurable_const.indicator hS_meas)
    exact hm_set.ennreal_toReal
  have hexp : IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (-(s * p.1 + t * p.2)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have h1 : Integrable (fun x : ℝ ↦ Real.exp (-(s * x))) (volume.restrict (Set.Ioi 0)) :=
      (exp_neg_integrableOn_Ioi 0 hs).congr (Eventually.of_forall fun x ↦ by simp [neg_mul])
    have h2 : Integrable (fun y : ℝ ↦ Real.exp (-(t * y))) (volume.restrict (Set.Ioi 0)) :=
      (exp_neg_integrableOn_Ioi 0 ht).congr (Eventually.of_forall fun y ↦ by simp [neg_mul])
    exact (h1.mul_prod h2).congr (Eventually.of_forall fun p ↦ by
      dsimp only
      rw [← Real.exp_add]
      congr 1
      ring)
  refine (hexp.const_mul (H.real Set.univ)).mono'
    ((hm.aestronglyMeasurable.restrict).mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards with p
  simp_rw [Real.norm_eq_abs]
  rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (measureReal_mono (Set.subset_univ _)) (Real.exp_pos _).le

/-- **2D Laplace–Carson identity**: for `[IsFiniteMeasure H]` on `ℝ × ℝ` concentrated on
`[0, ∞)^2` and `s, t > 0`, `laplaceStieltjesBiv H s t` equals `(s * t)` times the bivariate
Laplace integral of `H.real (Set.Iic p.1 ×ˢ Set.Iic p.2)` over `(0, ∞)^2`. -/
theorem laplaceStieltjesBiv_eq_mul_laplace {H : Measure (ℝ × ℝ)} [IsFiniteMeasure H]
    (hH : ∀ᵐ p ∂H, 0 ≤ p.1 ∧ 0 ≤ p.2) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    laplaceStieltjesBiv H s t = (s * t) *
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        H.real (Set.Iic p.1 ×ˢ Set.Iic p.2) * Real.exp (-(s * p.1 + t * p.2)) := by
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  let H' : Measure (Fin 2 → ℝ) := H.map e.symm
  have hH_nn : ∀ᵐ q ∂H', ∀ i : Fin 2, 0 ≤ q i := ae_map_pi_nonneg_of_finTwoArrow hH
  have hst := laplaceStieltjesPi_eq_mul_laplace hH_nn (s := ![s, t])
    (Fin.forall_fin_two.mpr ⟨hs, ht⟩)
  have hL : laplaceStieltjesPi H' ![s, t] = laplaceStieltjesBiv H s t := by
    rw [laplaceStieltjesPi_eq_integral hH_nn, laplaceStieltjesBiv_eq_integral hH,
      integral_map e.symm.measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp [e, Fin.sum_univ_two]
  have hmp : MeasurePreserving e.symm volume volume := (volume_preserving_finTwoArrow ℝ).symm
  have hpre : e.symm ⁻¹' (Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ))) =
      Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioi, Set.mem_prod, e,
      MeasurableEquiv.finTwoArrow_symm_apply]
    exact Fin.forall_fin_two
  have hIic_map (p : ℝ × ℝ) :
      H'.real (Set.Iic (e.symm p)) = H.real (Set.Iic p.1 ×ˢ Set.Iic p.2) := by
    rw [measureReal_def, Measure.map_apply e.symm.measurable measurableSet_Iic, ← measureReal_def]
    congr 1
    ext q
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_prod, e,
      MeasurableEquiv.finTwoArrow_symm_apply]
    exact Fin.forall_fin_two
  have hR : (∫ q in Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
        H'.real (Set.Iic q) * Real.exp (-(∑ i : Fin 2, ![s, t] i * q i))) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        H.real (Set.Iic p.1 ×ˢ Set.Iic p.2) * Real.exp (-(s * p.1 + t * p.2)) := by
    rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun q ↦ H'.real (Set.Iic q) * Real.exp (-(∑ i : Fin 2, ![s, t] i * q i))) _, hpre]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun p _ ↦ ?_
    rw [hIic_map p]
    simp [e, Fin.sum_univ_two]
  rw [hL, hR, Fin.prod_univ_two] at hst
  exact hst

/-- **2D survival Laplace–Carson identity**: for a probability measure `H` on `ℝ × ℝ` concentrated
on `[0, ∞)^2` and `s ≥ 0`, `t ≥ 0`, `laplaceStieltjesBiv H s t` is expressed in terms of the
survival transform and the two marginal Laplace–Stieltjes transforms. -/
theorem laplaceStieltjesBiv_eq_survival {H : Measure (ℝ × ℝ)} [IsProbabilityMeasure H]
    (hH : ∀ᵐ p ∂H, 0 ≤ p.1 ∧ 0 ≤ p.2) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    laplaceStieltjesBiv H s t = (s * t) *
        (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
          H.real (Set.Ioi p.1 ×ˢ Set.Ioi p.2) * Real.exp (-(s * p.1 + t * p.2))) -
      1 + PaperLib.ProbabilityTheory.laplaceStieltjes (H.map Prod.fst) s +
        PaperLib.ProbabilityTheory.laplaceStieltjes (H.map Prod.snd) t := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hfst : PaperLib.ProbabilityTheory.laplaceStieltjes (H.map Prod.fst) 0 = 1 := by
      have h1 : ∀ᵐ x ∂(H.map Prod.fst), x ∈ Set.Ici (0 : ℝ) :=
        (ae_map_iff measurable_fst.aemeasurable measurableSet_Ici).mpr (hH.mono fun _ hp ↦ hp.1)
      have hr := Measure.restrict_eq_self_of_ae_mem h1
      rw [PaperLib.ProbabilityTheory.laplaceStieltjes_at_zero_eq_measureReal, measureReal_def,
        ← Measure.restrict_apply_univ, hr, measure_univ, ENNReal.toReal_one]
    rw [laplaceStieltjesBiv_zero_left hH t, hfst]
    ring
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hsnd : PaperLib.ProbabilityTheory.laplaceStieltjes (H.map Prod.snd) 0 = 1 := by
      have h2 : ∀ᵐ y ∂(H.map Prod.snd), y ∈ Set.Ici (0 : ℝ) :=
        (ae_map_iff measurable_snd.aemeasurable measurableSet_Ici).mpr (hH.mono fun _ hp ↦ hp.2)
      have hr := Measure.restrict_eq_self_of_ae_mem h2
      rw [PaperLib.ProbabilityTheory.laplaceStieltjes_at_zero_eq_measureReal, measureReal_def,
        ← Measure.restrict_apply_univ, hr, measure_univ, ENNReal.toReal_one]
    rw [laplaceStieltjesBiv_zero_right hH s, hsnd]
    ring
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  let H' : Measure (Fin 2 → ℝ) := H.map e.symm
  have hH_nn : ∀ᵐ q ∂H', ∀ i : Fin 2, 0 ≤ q i := ae_map_pi_nonneg_of_finTwoArrow hH
  have hsurv := integral_prod_one_sub_exp_eq_survival hH_nn (s := ![s, t])
    (Fin.forall_fin_two.mpr ⟨hs_pos, ht_pos⟩)
  have hmp : MeasurePreserving e.symm volume volume := (volume_preserving_finTwoArrow ℝ).symm
  have hpre : e.symm ⁻¹' (Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ))) =
      Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioi, Set.mem_prod, e,
      MeasurableEquiv.finTwoArrow_symm_apply]
    exact Fin.forall_fin_two
  have hIoi_map (p : ℝ × ℝ) :
      H'.real (Set.univ.pi fun i ↦ Set.Ioi (e.symm p i)) = H.real (Set.Ioi p.1 ×ˢ Set.Ioi p.2) := by
    rw [measureReal_def, Measure.map_apply e.symm.measurable
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi), ← measureReal_def]
    congr 1
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioi, Set.mem_prod, e,
      MeasurableEquiv.finTwoArrow_symm_apply]
    exact Fin.forall_fin_two
  have hR : (∫ q in Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
        H'.real (Set.univ.pi fun i ↦ Set.Ioi (q i)) * Real.exp (-(∑ i : Fin 2, ![s, t] i * q i))) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
        H.real (Set.Ioi p.1 ×ˢ Set.Ioi p.2) * Real.exp (-(s * p.1 + t * p.2)) := by
    rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding
      (fun q ↦ H'.real (Set.univ.pi fun i ↦ Set.Ioi (q i)) *
        Real.exp (-(∑ i : Fin 2, ![s, t] i * q i))) _, hpre]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun p _ ↦ ?_
    rw [hIoi_map p]
    simp [e, Fin.sum_univ_two]
  have hint_fst : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(s * p.1))) H := by
    refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hH] with p hp
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [hp.1]
  have hint_snd : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(t * p.2))) H := by
    refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hH] with p hp
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [hp.2]
  have hint_both : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(s * p.1 + t * p.2))) H := by
    refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hH] with p hp
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [hp.1, hp.2]
  have hL : (∫ q : Fin 2 → ℝ, (∏ i : Fin 2, (1 - Real.exp (-(![s, t] i * q i)))) ∂H') =
      1 - PaperLib.ProbabilityTheory.laplaceStieltjes (H.map Prod.fst) s -
        PaperLib.ProbabilityTheory.laplaceStieltjes (H.map Prod.snd) t +
        laplaceStieltjesBiv H s t := by
    rw [integral_map e.symm.measurable.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    have hcongr : (fun p : ℝ × ℝ ↦ ∏ i : Fin 2, (1 - Real.exp (-(![s, t] i * e.symm p i)))) =
        fun p : ℝ × ℝ ↦ ((1 - Real.exp (-(s * p.1))) - Real.exp (-(t * p.2))) +
          Real.exp (-(s * p.1 + t * p.2)) := by
      ext p
      simp only [Fin.prod_univ_two, e, MeasurableEquiv.finTwoArrow_symm_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.cons_zero, Fin.cons_one]
      have hexp : Real.exp (-(s * p.1)) * Real.exp (-(t * p.2)) =
          Real.exp (-(s * p.1 + t * p.2)) := by
        rw [← Real.exp_add, neg_add]
      linear_combination hexp
    rw [hcongr]
    let f₁ : ℝ × ℝ → ℝ := fun _ ↦ 1
    let f₂ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-(s * p.1))
    let f₃ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-(t * p.2))
    let f₄ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-(s * p.1 + t * p.2))
    have hint12 : Integrable (fun p : ℝ × ℝ ↦ f₁ p - f₂ p) H :=
      (integrable_const (1 : ℝ)).sub hint_fst
    have hint123 : Integrable (fun p : ℝ × ℝ ↦ (f₁ p - f₂ p) - f₃ p) H := hint12.sub hint_snd
    change ∫ p : ℝ × ℝ, ((f₁ p - f₂ p) - f₃ p) + f₄ p ∂H = _
    rw [integral_add hint123 hint_both, integral_sub hint12 hint_snd,
      integral_sub (integrable_const (1 : ℝ)) hint_fst]
    have h0 : ∫ p : ℝ × ℝ, f₁ p ∂H = 1 := by
      simp [f₁]
    have h1 :
        ∫ p : ℝ × ℝ, f₂ p ∂H =
          PaperLib.ProbabilityTheory.laplaceStieltjes (H.map Prod.fst) s := by
      have hfst : ∀ᵐ x ∂(H.map Prod.fst), 0 ≤ x :=
        (ae_map_iff measurable_fst.aemeasurable measurableSet_Ici).mpr (hH.mono fun _ hp ↦ hp.1)
      dsimp only [f₂]
      rw [ProbabilityTheory.laplaceStieltjes_eq_integral hfst,
        integral_map measurable_fst.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    have h2 :
        ∫ p : ℝ × ℝ, f₃ p ∂H =
          PaperLib.ProbabilityTheory.laplaceStieltjes (H.map Prod.snd) t := by
      have hsnd : ∀ᵐ y ∂(H.map Prod.snd), 0 ≤ y :=
        (ae_map_iff measurable_snd.aemeasurable measurableSet_Ici).mpr (hH.mono fun _ hp ↦ hp.2)
      dsimp only [f₃]
      rw [ProbabilityTheory.laplaceStieltjes_eq_integral hsnd,
        integral_map measurable_snd.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    have h3 : ∫ p : ℝ × ℝ, f₄ p ∂H = laplaceStieltjesBiv H s t :=
      (laplaceStieltjesBiv_eq_integral hH s t).symm
    rw [h0, h1, h2, h3]
  rw [hL, hR, Fin.prod_univ_two] at hsurv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsurv
  linarith

end MeasureTheory

end
