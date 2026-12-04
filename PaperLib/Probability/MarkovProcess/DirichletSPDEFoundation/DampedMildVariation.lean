module

public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.MildMomentFactorization

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.CylindricalGirsanovKL
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.MildConvolutionFactorization
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.SingularMildBdg
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.SingularMildKernel
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.StochasticFactorization
import PaperLib.Probability.StochasticPartialDifferentialEquation.ConvolutionCompactness
import PaperLib.Probability.VariationalSPDE.CylindricalElem
import PaperLib.Probability.VariationalSPDE.CylindricalStop
import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Damped Variation-of-Constants Identity for Feedback-Coupled Hilbert SPDEs

Unconditional proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
exponentially damped mild variation-of-constants formula connecting a Burgers weak mild solution and
a feedback-coupled mild solution on the same filtered probability space.

## Main results

- `PaperLib.ProbabilityTheory.mildDifference_variationOfConstants`: exact $\lambda$-damped
  mild variation-of-constants equation both at fixed $t \ge 0$ almost surely and uniformly on
  $[0, T]$.

## References

- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed.,
  Cambridge University Press, 2014, DOI `10.1017/CBO9781107295513`.
-/

public section

noncomputable section

universe u v

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace PaperLib.ProbabilityTheory

private lemma integrableOn_norm_rpow_of_le {E : Type*} [NormedAddCommGroup E] {T p C : ℝ}
    (hp : 0 ≤ p) {f : ℝ → E} (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hbd : ∀ s ∈ Ioo (0 : ℝ) T, ‖f s‖ ≤ C) :
    IntegrableOn (fun s ↦ ‖f s‖ ^ p) (Ioo 0 T) volume :=
  (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C ^ p)).mono'
    (hf.norm.aemeasurable.pow_const p).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hbd s hs) hp)

private lemma integrableOn_rpow_sub_const {r C ϑ : ℝ} (hr : 0 ≤ r) (hϑ : ϑ < 1) :
    IntegrableOn (fun s ↦ C * (r - s) ^ (-ϑ)) (Ioo 0 r) volume := by
  have hi := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r)
    (by linarith : -1 < -ϑ)).comp_sub_left r).symm
  rw [sub_self, sub_zero] at hi
  exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp hi).mono_set
    Ioo_subset_Ioc_self).const_mul C

private lemma integrableOn_one_sub_exp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t lam : ℝ} (hlam : 0 ≤ lam) {g : ℝ → E} (hg : IntegrableOn g (Ioo 0 t) volume) :
    IntegrableOn (fun s ↦ (1 - Real.exp (-lam * (t - s))) • g s) (Ioo 0 t) volume :=
  hg.norm.mono' ((by fun_prop : Measurable fun s : ℝ ↦
      1 - Real.exp (-lam * (t - s))).aestronglyMeasurable.smul hg.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      rw [norm_smul, Real.norm_of_nonneg
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])))]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [Real.exp_pos (-lam * (t - s))]))

private lemma integrableOn_spectralSemigroup_of_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) {r T C : ℝ} (hrT : r ≤ T) {g : ℝ → H}
    (hg_sm : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hg_bd : ∀ s ∈ Ioo (0 : ℝ) T, ‖g s‖ ≤ C) :
    IntegrableOn (fun s ↦ b.spectralSemigroupOp ev hev (r - s) (g s)) (Ioo 0 r) volume :=
  (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C)).mono'
    ((continuous_spectralSemigroupOp_joint b ev hev).comp_aestronglyMeasurable
      ((by fun_prop : Measurable fun s : ℝ ↦ r - s).aestronglyMeasurable.prodMk
        (hg_sm.mono_set (Ioo_subset_Ioo_right hrT))))
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (b.norm_spectralSemigroupOp_le_one ev hev _) (norm_nonneg _))).trans
        (by rw [one_mul]; exact hg_bd s ⟨hs.1, hs.2.trans_le hrT⟩))

private lemma aestronglyMeasurable_comp_uncurry_Ioo {Ω H : Type*} [NormedAddCommGroup H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {T : ℝ} {f : ℝ → H → H} (hf : Measurable (Function.uncurry f))
    {X : ℝ≥0 → Ω → H} (hX_cont : ∀ ω, Continuous (fun s : ℝ≥0 ↦ X s ω)) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ ↦ f s (X s.toNNReal ω)) (volume.restrict (Ioo 0 T)) :=
  have _ : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  (hf.comp (measurable_id.prodMk
    ((hX_cont ω).comp continuous_real_toNNReal).measurable)).stronglyMeasurable.aestronglyMeasurable

private lemma aestronglyMeasurable_spectralWeightedSemigroup_Ioo {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    {ϑ q T : ℝ} (hϑ : 0 ≤ ϑ) (hqT : q ≤ T) {f : ℝ → H}
    (hf_m : AEStronglyMeasurable f (volume.restrict (Ioo 0 T))) :
    AEStronglyMeasurable (fun s ↦ if hs : s < q then
      b.spectralWeightedSemigroup ev hev ϑ (q - s) (sub_pos.mpr hs) (f s) else 0)
      (volume.restrict (Ioo 0 q)) := by
  let G : ℕ → ℝ → H := fun N s ↦
    ∑ k ∈ Finset.range N, ((ev k) ^ ϑ * Real.exp (-ev k * (q - s)) * b.repr (f s) k) • b k
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := G) (fun N ↦
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ((Measurable.aestronglyMeasurable
      (by fun_prop)).mul (((innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable
        (hf_m.mono_set (Ioo_subset_Ioo_right hqT))).congr (Eventually.of_forall fun s ↦ by
          simp [innerSL_apply_apply, b.repr_apply_apply]))).smul aestronglyMeasurable_const) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  simp only [hs.2, ↓reduceDIte]; refine (b.tendsto_galerkinProj _).congr fun N ↦ ?_
  dsimp only [G]; rw [b.galerkinProj_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [b.repr_spectralWeightedSemigroup_of_nonneg ev hev hϑ (q - s) (sub_pos.mpr hs.2) _ k]

private lemma integrableOn_spectralWeightedSemigroup_of_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) {ϑ r T C : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hr0 : 0 ≤ r) (hrT : r ≤ T)
    {f : ℝ → H} (hf_sm : AEStronglyMeasurable f (volume.restrict (Ioo 0 T)))
    (hf_bd : ∀ s ∈ Ioo (0 : ℝ) T, ‖f s‖ ≤ C) :
    IntegrableOn (fun s ↦ if hs : s < r then
      b.spectralWeightedSemigroup ev hev ϑ (r - s) (sub_pos.mpr hs) (f s) else 0)
      (Ioo 0 r) volume := by
  refine (integrableOn_rpow_sub_const (C := (ϑ / Real.exp 1) ^ ϑ * C) hr0 hϑ.2).mono'
    (aestronglyMeasurable_spectralWeightedSemigroup_Ioo b hev hϑ.1.le hrT hf_sm)
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
  have hsr := sub_pos.mpr hs.2; simp only [hs.2, ↓reduceDIte]
  exact (((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_spectralWeightedSemigroup_le_exact b hev hϑ hsr) (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (hf_bd s ⟨hs.1, hs.2.trans_le hrT⟩)
      (mul_nonneg (Real.rpow_nonneg (div_nonneg hϑ.1.le (Real.exp_pos _).le) _)
        (Real.rpow_nonneg hsr.le _)))).trans_eq (by ring)

section VariationOfConstants

private lemma integral_lam_exp_Ioo {lam a b : ℝ} (hab : a ≤ b) :
    ∫ r in Ioo a b, lam * Real.exp (-lam * (b - r)) = 1 - Real.exp (-lam * (b - a)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun r ↦ Real.exp (-lam * (b - r))) (lam * Real.exp (-lam * (b - x))) x :=
    fun x _ ↦ ((Real.hasDerivAt_exp _).comp x
      (by simpa using ((hasDerivAt_const x b).sub (hasDerivAt_id x)).const_mul (-lam))).congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun r : ℝ ↦ lam * Real.exp (-lam * (b - r))).intervalIntegrable a b)]
  simp

private lemma setIntegral_Ioo_lam_exp_mul_setIntegral_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {t lam : ℝ} (hlam : 0 < lam)
    {F : ℝ → E} (hF_int : IntegrableOn F (Ioo 0 t) volume) :
    ∫ r in Ioo (0 : ℝ) t, (lam * Real.exp (-lam * (t - r))) • (∫ s in Ioo (0 : ℝ) r, F s) =
      ∫ s in Ioo (0 : ℝ) t, (1 - Real.exp (-lam * (t - s))) • F s := by
  let μt := volume.restrict (Ioo (0 : ℝ) t)
  let w : ℝ → ℝ := fun r ↦ lam * Real.exp (-lam * (t - r))
  let G : ℝ × ℝ → E := fun q ↦ if q.2 < q.1 then w q.1 • F q.2 else 0
  have hw_le : ∀ r ∈ Ioo 0 t, |w r| ≤ lam := fun r hr ↦ by
    rw [abs_of_pos (mul_pos hlam (Real.exp_pos _))]
    exact mul_le_of_le_one_right hlam.le (Real.exp_le_one_iff.mpr (by nlinarith [hr.2]))
  have hG_sm : AEStronglyMeasurable G (μt.prod μt) :=
    (((by fun_prop : Measurable w).comp measurable_fst).aestronglyMeasurable.smul
      (hF_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).indicator
      (measurableSet_lt measurable_snd measurable_fst) |>.congr (Eventually.of_forall fun q ↦ by
        by_cases h : q.2 < q.1 <;> simp [G, Set.indicator, h])
  have hG_int : Integrable G (μt.prod μt) :=
    ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := lam)).mul_prod hF_int.norm).mono'
      hG_sm (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo) |>.mono
        fun q hq1 ↦ by
          dsimp [G]; split_ifs
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hw_le q.1 hq1) (norm_nonneg _)
          · rw [norm_zero]; exact mul_nonneg hlam.le (norm_nonneg _))
  have hLHS : (∫ r in Ioo (0 : ℝ) t, w r • ∫ s in Ioo (0 : ℝ) r, F s) = ∫ q, G q ∂(μt.prod μt) := by
    rw [integral_prod _ hG_int]; refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have heq : (Ioo (0 : ℝ) r).indicator (fun s ↦ w r • F s) =
        (Ioo (0 : ℝ) t).indicator (fun s ↦ G (r, s)) := by
      ext s; by_cases hs1 : 0 < s <;> by_cases hsr : s < r
      · simp [G, Set.indicator, hs1, hsr, hsr.trans_le hr.2.le]
      all_goals simp [G, Set.indicator, hs1, hsr]
    rw [← integral_smul, ← integral_indicator measurableSet_Ioo, heq,
      integral_indicator measurableSet_Ioo]
  have hRHS : ∫ q, G q ∂(μt.prod μt) =
      ∫ s in Ioo (0 : ℝ) t, (1 - Real.exp (-lam * (t - s))) • F s := by
    rw [integral_prod_symm _ hG_int]; refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have heq : (Ioo s t).indicator (fun r ↦ w r • F s) =
        (Ioo (0 : ℝ) t).indicator (fun r ↦ G (r, s)) := by
      ext r; by_cases hsr : s < r <;> by_cases hrt : r < t
      · simp [G, Set.indicator, hsr, hrt, hs.1.trans hsr]
      all_goals simp [G, Set.indicator, hsr, hrt]
    have hind : ∫ r, G (r, s) ∂μt = ∫ r in Ioo s t, w r • F s := by
      rw [← integral_indicator measurableSet_Ioo (μ := volume) (s := Ioo 0 t), ← heq,
        integral_indicator measurableSet_Ioo]
    rw [hind, integral_smul_const, integral_lam_exp_Ioo hs.2.le]
  exact hLHS.trans hRHS

private lemma eqOn_Icc_of_rat_lmc {H : Type*} [TopologicalSpace H] [T2Space H]
    {T : ℝ} (hT : 0 < T) {f g : ℝ → H}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hrat : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ T → f (q : ℝ) = g (q : ℝ)) :
    ∀ t ∈ Icc 0 T, f t = g t := fun t ht ↦ by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simpa using hrat 0 (by simp) (by simpa using hT.le)
  · have hex : ∀ n : ℕ, ∃ q : ℚ,
        max 0 (t - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < t :=
      fun n ↦ exists_rat_btwn (max_lt ht_pos (sub_lt_self t (by positivity)))
    choose q hq1 hq2 using hex
    have hq_mem : ∀ n : ℕ, (q n : ℝ) ∈ Icc 0 T := fun n ↦
      ⟨(le_max_left _ _).trans (hq1 n).le, (hq2 n).le.trans ht.2⟩
    have hlo : Tendsto (fun n : ℕ ↦ t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
      simpa only [one_div, sub_zero] using
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hq_nhds : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝[Icc 0 T] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
          (fun n ↦ (le_max_right _ _).trans (hq1 n).le) (fun n ↦ (hq2 n).le))
        (Eventually.of_forall hq_mem)
    exact tendsto_nhds_unique ((hf t ht).tendsto.comp hq_nhds)
      (((hg t ht).tendsto.comp hq_nhds).congr fun n ↦ (hrat (q n) (hq_mem n).1 (hq_mem n).2).symm)

private lemma feedback_mild_eq_ae_forall_Icc {Ω H H₀ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {hev : ∀ k, 0 ≤ ev k}
    (htend : Tendsto ev atTop atTop) {e₀ : ℕ → H₀} {ϑ M_g T : ℝ}
    (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hT : 0 < T)
    {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    {h : ℝ≥0 → Ω → H} {x₀ : H} {Y I : ℝ≥0 → Ω → H}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hb_lg : HasLinearGrowth M_g bDrift) (hF_lg : HasLinearGrowth M_g FDrift)
    (hh_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ h t ω))
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    (hY_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω))
    (hI_conv : IsMildStochasticConv ℱ P β b ev e₀ 0 (fun s ω ↦ σ (s : ℝ) (Y s ω)) I)
    (hY_eq : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, Y t ω = b.spectralSemigroupOp ev hev (t : ℝ) x₀ +
      (∫ s in Ioo (0 : ℝ) (t : ℝ), b.spectralSemigroupOp ev hev ((t : ℝ) - s)
        (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) +
      burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y s.toNNReal ω)) (t : ℝ) + I t ω) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
      Y t.toNNReal ω = b.spectralSemigroupOp ev hev t x₀ +
        factorizationOp b ev hev 1 0 (fun s ↦ bDrift s (Y s.toNNReal ω) + h s.toNNReal ω) t +
        burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y s.toNNReal ω)) t + I t.toNNReal ω := by
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let p : ℝ := 1 / (1 - ϑ) + 1
  have hp : 1 / (1 - ϑ) < p := by dsimp [p]; linarith
  have hp1 : 1 < p := ((one_lt_div (sub_pos.mpr hϑ.2)).mpr (by linarith [hϑ.1])).trans hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq_all : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ T → Y (q : ℝ).toNNReal ω =
      b.spectralSemigroupOp ev hev (q : ℝ) x₀ +
      factorizationOp b ev hev 1 0 (fun s ↦ bDrift s (Y s.toNNReal ω) + h s.toNNReal ω) (q : ℝ) +
      burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y s.toNNReal ω)) (q : ℝ) +
      I (q : ℝ).toNNReal ω := by
    rw [ae_all_iff]; intro q; filter_upwards [hY_eq (q : ℝ).toNNReal] with ω hω hq0 _
    rw [Real.coe_toNNReal _ hq0] at hω
    simpa only [factorizationOp_one_eq, neg_zero, zero_mul, Real.exp_zero, one_smul] using hω
  filter_upwards [hq_all] with ω hω
  have hcomp : IsCompact (Iic T.toNNReal) := by simpa only [← Icc_bot] using isCompact_Icc
  have hsup : ∀ {Z : ℝ≥0 → H}, Continuous Z → ∃ C : ℝ, ∀ s ∈ Ioo 0 T, ‖Z s.toNNReal‖ ≤ C :=
    fun hZc ↦ ⟨_, fun s hs ↦ le_csSup (hcomp.image hZc.norm).bddAbove
      ⟨s.toNNReal, Real.toNNReal_le_toNNReal hs.2.le, rfl⟩⟩
  obtain ⟨CY, hCY_bd⟩ := hsup (hY_cont ω); obtain ⟨Ch, hCh_bd⟩ := hsup (hh_cont ω)
  have hb_sm := (aestronglyMeasurable_comp_uncurry_Ioo (T := T) hb_meas hY_cont ω).add
    ((hh_cont ω).comp continuous_real_toNNReal).aestronglyMeasurable
  have hb_int := integrableOn_norm_rpow_of_le hp0.le (C := M_g * (1 + CY) + Ch) hb_sm fun s hs ↦
      (norm_add_le _ _).trans (add_le_add (((hasLinearGrowth_iff.mp hb_lg).2 s hs.1 _).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hCY_bd s hs))
          (hasLinearGrowth_iff.mp hb_lg).1.le)) (hCh_bd s hs))
  have hF_int := integrableOn_norm_rpow_of_le hp0.le (C := M_g * (1 + CY))
    (aestronglyMeasurable_comp_uncurry_Ioo (T := T) hF_meas hY_cont ω) fun s hs ↦
      ((hasLinearGrowth_iff.mp hF_lg).2 s hs.1 _).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (hCY_bd s hs)) (hasLinearGrowth_iff.mp hF_lg).1.le)
  have hsg_cont : ContinuousOn (fun t : ℝ ↦ b.spectralSemigroupOp ev hev t x₀) (Icc 0 T) :=
    ((continuous_spectralSemigroupOp_joint b ev hev).comp
      (continuous_id.prodMk continuous_const)).continuousOn
  have hb_cont := continuousOn_factorizationOp b hev htend (p := p) (η := 1) (T := T) (lam := 0)
    hp1 (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp1) le_rfl hT le_rfl hb_sm hb_int
  have hF_cont := continuousOn_burgersConvOp b hev htend hϑ hp hT le_rfl
    (aestronglyMeasurable_comp_uncurry_Ioo hF_meas hY_cont ω) hF_int
  exact eqOn_Icc_of_rat_lmc hT (((hY_cont ω).comp continuous_real_toNNReal).continuousOn)
    (((hsg_cont.add hb_cont).add hF_cont).add
      ((((isMildStochasticConv_iff.mp hI_conv).2.1 ω).comp
        continuous_real_toNNReal).continuousOn)) hω

private lemma spectralSemigroupOp_comp_spectralWeightedSemigroup {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k) {ϑ s t : ℝ}
    (hϑ : 0 ≤ ϑ) (hs : 0 ≤ s) (ht : 0 < t) (x : H) :
    b.spectralSemigroupOp ev hev s (b.spectralWeightedSemigroup ev hev ϑ t ht x) =
      b.spectralWeightedSemigroup ev hev ϑ (s + t) (add_pos_of_nonneg_of_pos hs ht) x := by
  apply b.repr.injective; ext k
  rw [b.repr_spectralSemigroupOp, b.repr_spectralWeightedSemigroup_of_nonneg ev hev hϑ,
    b.repr_spectralWeightedSemigroup_of_nonneg ev hev hϑ, max_eq_left hs]
  have hexp : Real.exp (-ev k * s) * Real.exp (-ev k * t) = Real.exp (-ev k * (s + t)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-ev k * s) * (ev k ^ ϑ * Real.exp (-ev k * t) * b.repr x k)
      = ev k ^ ϑ * (Real.exp (-ev k * s) * Real.exp (-ev k * t)) * b.repr x k := by ring
    _ = ev k ^ ϑ * Real.exp (-ev k * (s + t)) * b.repr x k := by rw [hexp]

/-- Exponentially damped shift identity for scalar cylindrical Hilbert–Schmidt Wiener
integrals with spectral exponent `ev`. -/
theorem scalar_damped_wienerIntegral_shift {Ω U : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (b : HilbertBasis ℕ ℝ U)
    {ev lam : ℝ} (hlam : 0 < lam)
    {Y : ℝ≥0 → Ω → ℝ} (hY_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω))
    {v : ℝ≥0 → Ω → U} (t : ℝ≥0)
    (hconv : ∀ r ≤ t, ∃ J : ℝ≥0 → Ω → ℝ,
      IsCylindricalHSWienerIntegral ℱ P β b r
        (fun s ω ↦ Real.exp (-ev * ((r : ℝ) - (s : ℝ))) • innerSL ℝ (v s ω)) J ∧
      (∀ᵐ ω ∂P, Y r ω = J r ω)) :
    ∃ J_lam : ℝ≥0 → Ω → ℝ,
      IsCylindricalHSWienerIntegral ℱ P β b t
        (fun s ω ↦ Real.exp (-(ev + lam) * ((t : ℝ) - (s : ℝ))) • innerSL ℝ (v s ω)) J_lam ∧
      ∀ᵐ ω ∂P, Y t ω - ∫ r in Ioo (0 : ℝ) (t : ℝ),
        lam * Real.exp (-(ev + lam) * ((t : ℝ) - r)) * Y r.toNNReal ω = J_lam t ω := by
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ t) with h0 | ht0
  · rw [← h0]; obtain ⟨J0, hJ0, hY0⟩ := hconv 0 bot_le
    refine ⟨J0, hJ0.congr_integrand (fun s hs ω ↦ ?_), hY0.mono fun ω hω ↦ by simp [hω]⟩
    have hs0 : s = 0 := le_antisymm hs bot_le; subst hs0; simp
  obtain ⟨J_t, hJ_t, _⟩ := hconv t le_rfl
  let sc_lam : ℝ≥0 → ℝ := fun s ↦ Real.exp (-lam * ((t : ℝ) - (s : ℝ)))
  have hsc_le1 : ∀ s ≤ t, |sc_lam s| ≤ 1 := fun s hs ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs))
  let Φ_lam : ℝ≥0 → Ω → (U →L[ℝ] ℝ) := fun s ω ↦
    Real.exp (-(ev + lam) * ((t : ℝ) - (s : ℝ))) • innerSL ℝ (v s ω)
  have hΦ_eq : ∀ s ω, Φ_lam s ω = sc_lam s •
      (Real.exp (-ev * ((t : ℝ) - (s : ℝ))) • innerSL ℝ (v s ω)) := fun s ω ↦ by
    dsimp [Φ_lam, sc_lam]; rw [smul_smul, ← Real.exp_add]; congr 2; ring
  have hΦ_prog : IsStronglyProgressiveOn ℱ t Φ_lam := isStronglyProgressiveOn_iff.mpr fun u hu ↦ by
    have hsc_sm : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ u)]
        (fun p : Iic u × Ω ↦ sc_lam p.1.1) :=
      ((by fun_prop : Measurable sc_lam).comp (continuous_subtype_val.measurable.comp
        (@measurable_fst (Iic u) Ω Subtype.instMeasurableSpace (ℱ u)))).stronglyMeasurable
    rw [show (fun p : Iic u × Ω ↦ Φ_lam p.1.1 p.2) = fun p : Iic u × Ω ↦ sc_lam p.1.1 •
        (Real.exp (-ev * ((t : ℝ) - (p.1.1 : ℝ))) • innerSL ℝ (v p.1.1 p.2)) from
      funext fun p ↦ hΦ_eq p.1.1 p.2]
    exact hsc_sm.smul (isStronglyProgressiveOn_iff.mp hJ_t.isStronglyProgressiveOn u hu)
  have hΦ_hs : ∀ s ≤ t, ∀ ω, (Φ_lam s ω).IsHilbertSchmidt := fun s hs ω ↦
    (hΦ_eq s ω).symm ▸ (hJ_t.isHilbertSchmidt hs ω).smul (sc_lam s)
  have hΦ_norm_le : ∀ s ≤ t, ∀ ω, (Φ_lam s ω).hilbertSchmidtNorm ^ 2 ≤
      (Real.exp (-ev * ((t : ℝ) - (s : ℝ))) • innerSL ℝ (v s ω)).hilbertSchmidtNorm ^ 2 :=
    fun s hs ω ↦ by
      rw [hΦ_eq s ω, ContinuousLinearMap.hilbertSchmidtNorm_smul, mul_pow, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (by nlinarith [hsc_le1 s hs, abs_nonneg (sc_lam s), sq_abs (sc_lam s)])
  have hsp_lam : IsStronglyProgressiveOn ℱ (t : ℝ).toNNReal
      (fun s ω ↦ (Φ_lam s ω).hilbertSchmidtNorm ^ 2) := by
    simpa only [Real.toNNReal_coe] using
      isStronglyProgressiveOn_hilbertSchmidtNorm_sq b hΦ_prog hΦ_hs
  have hΦ_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ_lam s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Icc 0 (t : ℝ)) := by
    have hsm := (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) (T :=
      (t : ℝ)) hsp_lam).2
    filter_upwards [hJ_t.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
    exact IntegrableOn.congr_set_ae ((hω.congr_set_ae Ioo_ae_eq_Icc).mono' (hsm ω)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hΦ_norm_le s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2.le) ω)) Ioo_ae_eq_Icc.symm
  have hΦ_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) (t : ℝ),
      (Φ_lam s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    have hsm := ((isStronglyProgressiveOn_hilbertSchmidtNorm_sq b hΦ_prog
      hΦ_hs).stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le t)
    refine hJ_t.integrable_integral_hilbertSchmidtNorm_sq.mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hJ_t.ae_integrableOn_hilbertSchmidtNorm_sq, hΦ_ae] with ω h1 h2
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    exact setIntegral_mono_on h2 h1 measurableSet_Icc fun s hs ↦
      hΦ_norm_le s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  obtain ⟨J_lam, hJ_lam, _, _, _⟩ :=
    hβ.exists_isCylindricalHSWienerIntegral b t hΦ_prog hΦ_hs hΦ_ae hΦ_int
  have hY_all : ∀ᵐ ω ∂P, ∀ r ≤ t, Y r ω = Real.exp (ev * ((t : ℝ) - (r : ℝ))) * J_t r ω := by
    have hq : ∀ᵐ ω ∂P, ∀ q : ℚ, (q : ℝ) ≤ (t : ℝ) → Y (q : ℝ).toNNReal ω =
        Real.exp (ev * ((t : ℝ) - ((q : ℝ).toNNReal : ℝ))) * J_t (q : ℝ).toNNReal ω := by
      rw [ae_all_iff]; intro q; by_cases hqt : (q : ℝ).toNNReal ≤ t
      · obtain ⟨J_q, hJ_q, hY_q⟩ := hconv (q : ℝ).toNNReal hqt
        have hJ_sub' := ((isCylindricalHSWienerIntegral_mono_horizon hqt hJ_t).wSmul hβ
          (Real.exp (ev * ((t : ℝ) - ((q : ℝ).toNNReal : ℝ))))).congr_integrand
          (Φ₂ := fun s ω ↦ Real.exp (-ev * (((q : ℝ).toNNReal : ℝ) - (s : ℝ))) •
            innerSL ℝ (v s ω)) fun s _ ω ↦ by rw [smul_smul, ← Real.exp_add]; congr 2; ring
        have hae_J := hJ_q.ae_forall_eq_of_ae_eq hβ hJ_sub'
          (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
        filter_upwards [hY_q, hae_J] with ω h1 h2 _
        rw [h1, h2 (q : ℝ).toNNReal le_rfl, smul_eq_mul]
      · exact ae_of_all _ fun ω hle ↦ absurd (Real.toNNReal_le_iff_le_coe.mpr hle) hqt
    filter_upwards [hq] with ω hq_ω r hr
    simpa only [Function.comp_def, Pi.mul_apply, Pi.sub_apply, id_eq, Real.toNNReal_coe] using
      eqOn_Icc_of_rat_lmc (NNReal.coe_pos.mpr ht0)
        ((hY_cont ω).comp continuous_real_toNNReal).continuousOn
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
          ((hJ_t.hasContinuousSupMoment.continuousOn_path ω).comp
            continuous_real_toNNReal.continuousOn
            fun x hx ↦ Real.toNNReal_le_iff_le_coe.mpr hx.2))
        (fun q hq0 hqt ↦ by simpa [Real.coe_toNNReal _ hq0] using hq_ω q hqt)
        (r : ℝ) ⟨r.coe_nonneg, NNReal.coe_le_coe.mpr hr⟩
  let vt : ℝ≥0 → Ω → U := fun s ω ↦ Real.exp (-ev * ((t : ℝ) - (s : ℝ))) • v s ω
  have hvt_eq : ∀ s ω, (1 : ℝ) • innerSL ℝ (vt s ω) =
      Real.exp (-ev * ((t : ℝ) - (s : ℝ))) • innerSL ℝ (v s ω) := fun s ω ↦ by
    rw [one_smul]; ext x; simp [vt, innerSL_apply_apply]
  have hJ_t_v := hJ_t.congr_integrand fun s _ ω ↦ (hvt_eq s ω).symm
  let D : ℝ≥0 → Ω → ℝ := fun s ω ↦ J_t s ω - J_lam s ω
  have hD_v : IsCylindricalHSWienerIntegral ℱ P β b t
      (fun s ω ↦ (1 - sc_lam s) • innerSL ℝ (vt s ω)) D :=
    (hJ_t_v.wSub hβ (hJ_lam.congr_integrand (Φ₂ := fun s ω ↦ sc_lam s • innerSL ℝ (vt s ω))
      fun s _ ω ↦ by rw [hΦ_eq s ω, ← hvt_eq s ω, one_smul])).congr_integrand
      fun s _ ω ↦ by simp [sub_smul]
  let w : ℝ → ℝ := fun r ↦ lam * Real.exp (-lam * ((t : ℝ) - r))
  let K : Ω → ℝ := fun ω ↦ ∫ r in Ioo (0 : ℝ) (t : ℝ), w r * J_t r.toNNReal ω
  have hL_eq_Y : ∀ᵐ ω ∂P, Y t ω - ∫ r in Ioo (0 : ℝ) (t : ℝ),
      lam * Real.exp (-(ev + lam) * ((t : ℝ) - r)) * Y r.toNNReal ω = D t ω + J_lam t ω - K ω := by
    filter_upwards [hY_all] with ω hω
    rw [show Y t ω = J_t t ω by simpa using hω t le_rfl,
      (sub_add_cancel _ _ : D t ω + J_lam t ω = J_t t ω)]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [hω r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2.le), Real.coe_toNNReal r hr.1.le]
    have hexp : Real.exp (-(ev + lam) * ((t : ℝ) - r)) * Real.exp (ev * ((t : ℝ) - r)) =
        Real.exp (-lam * ((t : ℝ) - r)) := by rw [← Real.exp_add]; congr 1; ring
    dsimp [w]; rw [← hexp]; ring
  let μt := volume.restrict (Ioo (0 : ℝ) (t : ℝ))
  let g_ω : ℝ → Ω → ℝ := fun s ω ↦ ‖vt s.toNNReal ω‖ ^ 2
  have hg_ω_eq : ∀ s ≤ t, ∀ ω, g_ω (s : ℝ) ω =
      (Real.exp (-ev * ((t : ℝ) - (s : ℝ))) • innerSL ℝ (v s ω)).hilbertSchmidtNorm ^ 2 :=
    fun s _ ω ↦ by
      dsimp [g_ω]; rw [Real.toNNReal_coe, ← hvt_eq s ω, one_smul, hilbertSchmidtNorm_innerSL_sq]
  have hg_prod_int : Integrable (fun q : ℝ × Ω ↦ g_ω q.1 q.2) (μt.prod P) := by
    have hsp : IsStronglyProgressiveOn ℱ (t : ℝ).toNNReal (fun s ω ↦
        (Real.exp (-ev * ((t : ℝ) - (s : ℝ))) • innerSL ℝ (v s ω)).hilbertSchmidtNorm ^ 2) := by
      simpa only [Real.toNNReal_coe] using isStronglyProgressiveOn_hilbertSchmidtNorm_sq b
        hJ_t.isStronglyProgressiveOn (fun _ h ↦ hJ_t.isHilbertSchmidt h)
    have hsm : AEStronglyMeasurable (fun q : ℝ × Ω ↦ g_ω q.1 q.2) (μt.prod P) := by
      refine (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) (T := (t : ℝ))
        hsp).1.congr ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
        with q hq
      simpa only [g_ω, Real.coe_toNNReal _ hq.1.le, Real.toNNReal_coe] using
        (hg_ω_eq q.1.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hq.2.le) q.2).symm
    refine (integrable_prod_iff' hsm).mpr ⟨?_, ?_⟩
    · filter_upwards [hJ_t.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
      refine (hω.mono_set Ioo_subset_Icc_self).congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
      simpa only [g_ω, Real.coe_toNNReal _ hs.1.le, Real.toNNReal_coe] using
        (hg_ω_eq s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2.le) ω).symm
    · refine hJ_t.integrable_integral_hilbertSchmidtNorm_sq.congr ?_
      filter_upwards [hJ_t.ae_integrableOn_hilbertSchmidtNorm_sq] with ω _
      rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [g_ω, Real.coe_toNNReal _ hs.1.le, Real.toNNReal_coe] using
        (hg_ω_eq s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2.le) ω).symm
  let g₀ : ℝ → ℝ := fun s ↦ ∫ ω, g_ω s ω ∂P
  have hg₀_int : Integrable g₀ μt := hg_prod_int.integral_prod_left
  have hcov_Ioo : ∀ {I₁ I₂ : ℝ≥0 → Ω → ℝ} {sc₁ sc₂ : ℝ≥0 → ℝ} (h₁ h₂ : ℝ → ℝ) {r : ℝ≥0},
      r ≤ t → Measurable h₁ → Measurable h₂ →
      (∀ s ∈ Ioo (0 : ℝ) (t : ℝ), |h₁ s| ≤ 1) → (∀ s ∈ Ioo (0 : ℝ) (t : ℝ), |h₂ s| ≤ 1) →
      (∀ s ≤ t, sc₁ s * sc₂ s = (if s ≤ r then (1 : ℝ) else 0) * h₁ (s : ℝ) * h₂ (s : ℝ)) →
      IsCylindricalHSWienerIntegral ℱ P β b t (fun s ω ↦ sc₁ s • innerSL ℝ (vt s ω)) I₁ →
      IsCylindricalHSWienerIntegral ℱ P β b t (fun s ω ↦ sc₂ s • innerSL ℝ (vt s ω)) I₂ →
      ∫ ω, I₁ t ω * I₂ t ω ∂P = ∫ s in Ioo (0 : ℝ) (r : ℝ), (h₁ s * h₂ s) * g₀ s := by
    intro I₁ I₂ sc₁ sc₂ h₁ h₂ r hr hm₁ hm₂ hb₁ hb₂ hsc hI₁ hI₂
    rw [IsCylindricalHSWienerIntegral.integral_mul_eq_innerSL hβ b t hI₁ hI₂]
    have hprod : Integrable (fun q : ℝ × Ω ↦
        (if q.1.toNNReal ≤ r then h₁ q.1 * h₂ q.1 else 0) * g_ω q.1 q.2) (μt.prod P) := by
      refine hg_prod_int.mono' ((Measurable.ite ((measurableSet_Iic (a := r)).preimage
          (continuous_real_toNNReal.measurable.comp measurable_fst))
          ((hm₁.comp measurable_fst).mul (hm₂.comp measurable_fst))
          measurable_const).aestronglyMeasurable.mul hg_prod_int.aestronglyMeasurable)
        ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)).mono
          fun q hq1 ↦ by
            rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
            refine mul_le_of_le_one_left (sq_nonneg _) ?_; split_ifs
            · exact (abs_mul _ _).trans_le
                ((mul_le_mul (hb₁ _ hq1) (hb₂ _ hq1)
                  (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
            · simp)
    have hcongr_ω : ∀ ω, (∫ s in Icc (0 : ℝ) (t : ℝ),
        sc₁ s.toNNReal * sc₂ s.toNNReal * ‖vt s.toNNReal ω‖ ^ 2) =
        ∫ s in Ioo (0 : ℝ) (t : ℝ), (if s.toNNReal ≤ r then h₁ s * h₂ s else 0) * g_ω s ω :=
      fun ω ↦ by
        rw [integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have heq := hsc s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2.le)
        rw [Real.coe_toNNReal s hs.1.le] at heq; rw [heq]; dsimp [g_ω]; split_ifs <;> ring
    simp_rw [hcongr_ω]; rw [← integral_prod_symm _ hprod, integral_prod _ hprod]
    have hne : ∀ᵐ s ∂μt, s ≠ (r : ℝ) := ae_restrict_of_ae (ae_iff.mpr (by simp))
    have hind : ∫ s in Ioo (0 : ℝ) (r : ℝ), h₁ s * h₂ s * g₀ s =
        ∫ s, (Ioo (0 : ℝ) (r : ℝ)).indicator (fun s ↦ h₁ s * h₂ s * g₀ s) s ∂μt := by
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left (Ioo_subset_Ioo_right (NNReal.coe_le_coe.mpr hr))]
    refine (integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mp
      (hne.mono fun s hs hmem ↦ ?_))).trans hind.symm
    by_cases hsr : s < (r : ℝ)
    · rw [Set.indicator_of_mem (show s ∈ Ioo (0 : ℝ) (r : ℝ) from ⟨hmem.1, hsr⟩)]
      simp only [Real.toNNReal_le_iff_le_coe.mpr hsr.le, ↓reduceIte, integral_const_mul]; rfl
    · have hnot : ¬ s.toNNReal ≤ r := fun hle ↦
        (lt_of_le_of_ne (Real.toNNReal_le_iff_le_coe.mp hle) hs).not_ge (not_lt.mp hsr)
      simp only [hnot, ↓reduceIte, zero_mul, integral_zero,
        Set.indicator_of_notMem (show s ∉ Ioo (0 : ℝ) (r : ℝ) from fun h ↦ hsr h.2)]
  have hstop_ex : ∀ r ≤ t, ∃ Jr : ℝ≥0 → Ω → ℝ,
      IsCylindricalHSWienerIntegral ℱ P β b t
        (fun s ω ↦ (if s ≤ r then (1 : ℝ) else 0) • innerSL ℝ (vt s ω)) Jr ∧
      (∀ ω, J_t r ω = Jr t ω) := fun r hr ↦
    ⟨fun s ω ↦ J_t (min s r) ω, (hJ_t_v.stopped hβ (τ := fun _ ↦ r) (fun _ ↦ hr)
      (fun u _ ↦ by by_cases h : r ≤ u <;> simp [h])).congr_integrand
      (fun s _ ω ↦ by split_ifs <;> simp), fun ω ↦ by simp [min_eq_right hr]⟩
  let φ : ℝ → ℝ := fun s ↦ 1 - Real.exp (-lam * ((t : ℝ) - s))
  have hφ_m : Measurable φ := by fun_prop
  have hφ_bd : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ), |φ s| ≤ 1 := fun s hs ↦ by
    have h0 : Real.exp (-lam * ((t : ℝ) - s)) ∈ Ioc 0 1 := ⟨Real.exp_pos _,
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
        (sub_nonneg.mpr hs.2.le))⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h0.2)]; linarith [h0.1]
  let E₀ : ℝ := ∫ s in Ioo (0 : ℝ) (t : ℝ), φ s ^ 2 * g₀ s
  have hE_DD : ∫ ω, D t ω ^ 2 ∂P = E₀ := by
    simp_rw [sq]
    exact (hcov_Ioo φ φ le_rfl hφ_m hφ_m hφ_bd hφ_bd (fun s hs ↦ by simp [sc_lam, φ, hs])
      hD_v hD_v).trans (by simp only [← sq, E₀])
  have hE_DJ : ∀ {r : ℝ≥0}, r ≤ t → ∫ ω, D t ω * J_t r ω ∂P =
      ∫ s in Ioo (0 : ℝ) (r : ℝ), φ s * g₀ s := fun {r} hr ↦ by
    obtain ⟨Jr, hJr, heqr⟩ := hstop_ex r hr; simp_rw [heqr]
    simpa only [mul_one] using hcov_Ioo φ (fun _ ↦ 1) hr hφ_m measurable_const hφ_bd
      (fun _ _ ↦ by norm_num) (fun s _ ↦ by dsimp [sc_lam, φ]; split_ifs <;> ring) hD_v hJr
  have hE_JJ : ∀ {r₁ r₂ : ℝ≥0}, r₁ ≤ t → r₂ ≤ t → ∫ ω, J_t r₁ ω * J_t r₂ ω ∂P =
      ∫ s in Ioo (0 : ℝ) (min r₁ r₂ : ℝ), g₀ s := fun {r₁ r₂} hr₁ hr₂ ↦ by
    obtain ⟨J₁, hJ₁, heq₁⟩ := hstop_ex r₁ hr₁; obtain ⟨J₂, hJ₂, heq₂⟩ := hstop_ex r₂ hr₂
    simp_rw [heq₁, heq₂]
    simpa only [mul_one, one_mul, NNReal.coe_min] using hcov_Ioo (fun _ ↦ 1) (fun _ ↦ 1)
      ((min_le_left r₁ r₂).trans hr₁) measurable_const measurable_const (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ by norm_num) (fun s _ ↦ by
        by_cases h1 : s ≤ r₁ <;> by_cases h2 : s ≤ r₂ <;> simp [le_min_iff, h1, h2]) hJ₁ hJ₂
  let S_t : Ω → ℝ := fun ω ↦ sSup ((fun r : ℝ≥0 ↦ ‖J_t r ω‖) '' Iic t)
  have hS_t_sq : Integrable (fun ω ↦ S_t ω ^ 2) P := by
    simpa only [S_t, Real.norm_eq_abs, sq_abs] using
      hJ_t.hasContinuousSupMoment.memLp_sSup_norm.norm.integrable_sq
  have hcomp_t : IsCompact (Iic t) := by simpa only [← Icc_bot] using isCompact_Icc
  have hJ_le_S : ∀ ω, ∀ r ∈ Ioo (0 : ℝ) (t : ℝ), |J_t r.toNNReal ω| ≤ S_t ω := fun ω r hr ↦
    le_csSup (hcomp_t.bddAbove_image (hJ_t.hasContinuousSupMoment.continuousOn_path ω).norm)
      ⟨r.toNNReal, Real.toNNReal_le_iff_le_coe.mpr hr.2.le, rfl⟩
  have hw_meas : Measurable w := by fun_prop
  have hw_le : ∀ r ∈ Ioo (0 : ℝ) (t : ℝ), |w r| ≤ lam := fun r hr ↦ by
    rw [abs_of_pos (mul_pos hlam (Real.exp_pos _))]
    exact mul_le_of_le_one_right hlam.le (Real.exp_le_one_iff.mpr (by nlinarith [hr.2]))
  have hJ_t_prod : Integrable (fun q : ℝ × Ω ↦ J_t q.1.toNNReal q.2) (μt.prod P) :=
    (hJ_t.hasContinuousSupMoment.memLp_prod.integrable one_le_two).mono_measure
      (Measure.prod_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) le_rfl)
  have hK_prod_int : Integrable (fun q : ℝ × Ω ↦ w q.1 * J_t q.1.toNNReal q.2) (μt.prod P) :=
    (hJ_t_prod.norm.const_mul lam).mono' ((hw_meas.comp measurable_fst).aestronglyMeasurable.mul
      hJ_t_prod.aestronglyMeasurable) ((Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioo)).mono fun q hq1 ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hw_le q.1 hq1) (by rw [Real.norm_eq_abs]) (abs_nonneg _) hlam.le)
  have hK_sm : AEStronglyMeasurable K P := hK_prod_int.integral_prod_right.aestronglyMeasurable
  have hD_sq_int : Integrable (fun ω ↦ D t ω ^ 2) P := by
    have h1 : Integrable (fun ω ↦ sSup ((fun r : ℝ≥0 ↦ ‖D r ω‖) '' Iic t) ^ 2) P := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        hD_v.hasContinuousSupMoment.memLp_sSup_norm.norm.integrable_sq
    refine h1.mono' (((hD_v.hasContinuousSupMoment.stronglyAdapted le_rfl).mono
      (ℱ.le t)).measurable.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _)
      (le_csSup (hcomp_t.bddAbove_image (hD_v.hasContinuousSupMoment.continuousOn_path ω).norm)
        ⟨t, le_rfl, rfl⟩) 2
  have hK_sq_int : Integrable (fun ω ↦ K ω ^ 2) P := by
    refine (hS_t_sq.const_mul ((lam * (t : ℝ)) ^ 2)).mono'
      (hK_sm.aemeasurable.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hi : Integrable (fun r ↦ w r * J_t r.toNNReal ω) μt :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := lam * S_t ω)).mono'
        (hw_meas.aestronglyMeasurable.mul (((hJ_t.hasContinuousSupMoment.continuousOn_path ω).comp
          continuous_real_toNNReal.continuousOn fun r (hr : r ∈ Ioo (0 : ℝ) (t : ℝ)) ↦
            Real.toNNReal_le_iff_le_coe.mpr hr.2.le).aestronglyMeasurable measurableSet_Ioo))
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hw_le r hr) (hJ_le_S ω r hr) (abs_nonneg _) hlam.le)
    have hK_le : |K ω| ≤ (lam * (t : ℝ)) * S_t ω :=
      (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hi.norm
        (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := lam * S_t ω))
        measurableSet_Ioo fun r hr ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hw_le r hr) (hJ_le_S ω r hr) (abs_nonneg _) hlam.le).trans_eq (by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
              ENNReal.toReal_ofReal t.coe_nonneg]; ring))
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hK_le 2).trans_eq (by ring)
  have hD_sm : AEStronglyMeasurable (fun ω ↦ D t ω) P :=
    (((hD_v.hasContinuousSupMoment.stronglyAdapted le_rfl).mono
      (ℱ.le t)).measurable).aestronglyMeasurable
  have hDK_int : Integrable (fun ω ↦ D t ω * K ω) P :=
    ((hD_sq_int.add hK_sq_int).div_const 2).mono' (hD_sm.mul hK_sm) (Eventually.of_forall fun ω ↦ by
      have h2 := two_mul_le_add_sq |D t ω| |K ω|; rw [sq_abs, sq_abs] at h2
      rw [Real.norm_eq_abs, abs_mul]; change |D t ω| * |K ω| ≤ (D t ω ^ 2 + K ω ^ 2) / 2
      linarith)
  have hDK_prod : Integrable (fun q : ℝ × Ω ↦ w q.1 * (D t q.2 * J_t q.1.toNNReal q.2))
      (μt.prod P) :=
    ((integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := lam)).mul_prod
      ((hD_sq_int.add hS_t_sq).div_const 2)).mono'
      ((hw_meas.comp measurable_fst).aestronglyMeasurable.mul
        ((hD_sm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
          hJ_t_prod.aestronglyMeasurable))
      ((Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioo)).mono fun q hq1 ↦ by
        have h1 := two_mul_le_add_sq |D t q.2| (S_t q.2); rw [sq_abs] at h1
        have h2 : |D t q.2| * |J_t q.1.toNNReal q.2| ≤ (D t q.2 ^ 2 + S_t q.2 ^ 2) / 2 := by
          nlinarith [mul_le_mul_of_nonneg_left (hJ_le_S q.2 q.1 hq1) (abs_nonneg (D t q.2))]
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul (w q.1), abs_mul (D t q.2)]
        exact mul_le_mul (hw_le q.1 hq1) h2 (by positivity) hlam.le)
  have hKK_prod : Integrable (fun q : (ℝ × ℝ) × Ω ↦
      (w q.1.1 * w q.1.2) * (J_t q.1.1.toNNReal q.2 * J_t q.1.2.toNNReal q.2))
      ((μt.prod μt).prod P) := by
    have hcl : Integrable (fun _ : ℝ ↦ lam) μt := integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine ((hcl.mul_prod hcl).mul_prod hS_t_sq).mono'
      (((hK_prod_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        ((Measure.quasiMeasurePreserving_fst (μ := μt) (ν := μt)).prodMap
          (QuasiMeasurePreserving.id (μ := P)))).mul
        (hK_prod_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          ((Measure.quasiMeasurePreserving_snd (μ := μt) (ν := μt)).prodMap
            (QuasiMeasurePreserving.id (μ := P))))).congr (Eventually.of_forall fun q ↦ by
              simp only [Pi.mul_apply, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]
              ring)) ?_
    filter_upwards [((Measure.quasiMeasurePreserving_fst (μ := μt) (ν := μt)).comp
        (Measure.quasiMeasurePreserving_fst (μ := μt.prod μt) (ν := P))).ae
        (ae_restrict_mem measurableSet_Ioo),
      ((Measure.quasiMeasurePreserving_snd (μ := μt) (ν := μt)).comp
        (Measure.quasiMeasurePreserving_fst (μ := μt.prod μt) (ν := P))).ae
        (ae_restrict_mem measurableSet_Ioo)] with q hq1 hq2
    rw [Real.norm_eq_abs, abs_mul, abs_mul (w q.1.1), abs_mul (J_t q.1.1.toNNReal q.2), sq]
    exact mul_le_mul (mul_le_mul (hw_le q.1.1 hq1) (hw_le q.1.2 hq2) (abs_nonneg _) hlam.le)
      (mul_le_mul (hJ_le_S q.2 q.1.1 hq1) (hJ_le_S q.2 q.1.2 hq2) (abs_nonneg _)
        ((abs_nonneg _).trans (hJ_le_S q.2 q.1.1 hq1))) (by positivity) (by positivity)
  have hE_DK : ∫ ω, D t ω * K ω ∂P = E₀ := by
    simp_rw [show ∀ ω, D t ω * K ω = ∫ r in Ioo (0 : ℝ) (t : ℝ), w r * (D t ω * J_t r.toNNReal ω)
      from fun ω ↦ by
        dsimp [K]; rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring]
    rw [← integral_prod_symm _ hDK_prod, integral_prod _ hDK_prod,
      show ∫ r in Ioo (0 : ℝ) (t : ℝ), (∫ ω, w r * (D t ω * J_t r.toNNReal ω) ∂P) =
        ∫ r in Ioo (0 : ℝ) (t : ℝ), w r * ∫ s in Ioo (0 : ℝ) r, φ s * g₀ s from
        setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
          rw [integral_const_mul, hE_DJ (Real.toNNReal_le_iff_le_coe.mpr hr.2.le),
            Real.coe_toNNReal r hr.1.le]]
    have hφg : IntegrableOn (fun s ↦ φ s * g₀ s) (Ioo (0 : ℝ) (t : ℝ)) volume :=
      hg₀_int.norm.mono' (hφ_m.aestronglyMeasurable.mul hg₀_int.aestronglyMeasurable |>.congr
        (Eventually.of_forall fun _ ↦ rfl))
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (hφ_bd s hs))
    simpa only [w, smul_eq_mul, ← mul_assoc, ← sq, E₀, φ] using
      setIntegral_Ioo_lam_exp_mul_setIntegral_Ioo hlam hφg
  have hE_KK : ∫ ω, K ω ^ 2 ∂P = E₀ := by
    simp_rw [show ∀ ω, K ω ^ 2 = ∫ p : ℝ × ℝ,
        (w p.1 * w p.2) * (J_t p.1.toNNReal ω * J_t p.2.toNNReal ω) ∂(μt.prod μt) from
      fun ω ↦ by
        dsimp [K]; rw [sq, ← integral_prod_mul (fun r ↦ w r * J_t r.toNNReal ω)
          (fun r ↦ w r * J_t r.toNNReal ω)]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)]
    rw [← integral_prod_symm _ hKK_prod, integral_prod _ hKK_prod]
    let H : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
      if q.2 < q.1.1 ∧ q.2 < q.1.2 then w q.1.1 * w q.1.2 * g₀ q.2 else 0
    have hH_int : Integrable H ((μt.prod μt).prod μt) := by
      have hm : AEStronglyMeasurable H ((μt.prod μt).prod μt) :=
        ((((hw_meas.comp (measurable_fst.comp measurable_fst)).mul
          (hw_meas.comp (measurable_snd.comp measurable_fst))).aestronglyMeasurable.mul
          (hg₀_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)).indicator
          ((measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst)).inter
            (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst)))).congr
          (Eventually.of_forall fun q ↦ by
            by_cases h : q.2 < q.1.1 ∧ q.2 < q.1.2 <;> simp [H, Set.indicator, h])
      have hcl : Integrable (fun _ : ℝ ↦ lam) μt := integrableOn_const (hs := measure_Ioo_lt_top.ne)
      refine ((hcl.mul_prod hcl).mul_prod hg₀_int.norm).mono' hm ?_
      filter_upwards [((Measure.quasiMeasurePreserving_fst (μ := μt) (ν := μt)).comp
          (Measure.quasiMeasurePreserving_fst (μ := μt.prod μt) (ν := μt))).ae
          (ae_restrict_mem measurableSet_Ioo),
        ((Measure.quasiMeasurePreserving_snd (μ := μt) (ν := μt)).comp
          (Measure.quasiMeasurePreserving_fst (μ := μt.prod μt) (ν := μt))).ae
          (ae_restrict_mem measurableSet_Ioo)] with q hq1 hq2
      dsimp [H]; split_ifs
      · simp only [abs_mul]
        exact mul_le_mul (mul_le_mul (hw_le q.1.1 hq1) (hw_le q.1.2 hq2) (abs_nonneg _) hlam.le)
          le_rfl (abs_nonneg _) (by positivity)
      · rw [abs_zero]; positivity
    have hstep1 : (∫ p : ℝ × ℝ, ∫ ω, (w p.1 * w p.2) *
          (J_t p.1.toNNReal ω * J_t p.2.toNNReal ω) ∂P ∂(μt.prod μt)) =
        ∫ q, H q ∂((μt.prod μt).prod μt) := by
      rw [integral_prod _ hH_int]
      refine integral_congr_ae ((Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioo)).mp ((Measure.quasiMeasurePreserving_snd.ae
          (ae_restrict_mem measurableSet_Ioo)).mono fun p hp2 hp1 ↦ ?_))
      dsimp only
      have hm_eq : (min p.1.toNNReal p.2.toNNReal : ℝ) = min p.1 p.2 := by
        simp only [Real.coe_toNNReal p.1 hp1.1.le, Real.coe_toNNReal p.2 hp2.1.le]
      rw [integral_const_mul, hE_JJ (Real.toNNReal_le_iff_le_coe.mpr hp1.2.le)
        (Real.toNNReal_le_iff_le_coe.mpr hp2.2.le), hm_eq, ← integral_const_mul,
        ← integral_indicator measurableSet_Ioo]
      change ∫ s, (Ioo 0 (min p.1 p.2)).indicator (fun s ↦ w p.1 * w p.2 * g₀ s) s ∂volume =
        ∫ y in Ioo (0 : ℝ) (t : ℝ), H (p, y)
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Ioo (0 : ℝ) (min p.1 p.2)
      · have hs_t : s ∈ Ioo (0 : ℝ) (t : ℝ) :=
          ⟨hs.1, hs.2.trans_le ((min_le_left _ _).trans hp1.2.le)⟩
        have hm := lt_min_iff.mp hs.2
        simp [H, hs, hs_t, hm]
      · by_cases hs_t : s ∈ Ioo (0 : ℝ) (t : ℝ)
        · have hm' : ¬ (s < p.1 ∧ s < p.2) := fun h ↦ hs ⟨hs_t.1, lt_min h.1 h.2⟩
          simp [H, hs, hs_t, hm']
        · simp [hs, hs_t]
    rw [hstep1, integral_prod_symm _ hH_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    calc ∫ p : ℝ × ℝ, H (p, s) ∂(μt.prod μt)
        = ∫ p : ℝ × ℝ, ((Ioo s (t : ℝ)).indicator w p.1 *
            (Ioo s (t : ℝ)).indicator w p.2) * g₀ s ∂(μt.prod μt) := by
          refine integral_congr_ae ((Measure.quasiMeasurePreserving_fst.ae
            (ae_restrict_mem measurableSet_Ioo)).mp ((Measure.quasiMeasurePreserving_snd.ae
              (ae_restrict_mem measurableSet_Ioo)).mono fun p hp2 hp1 ↦ ?_))
          by_cases hsp1 : s < p.1 <;> by_cases hsp2 : s < p.2 <;>
            simp [H, mem_Ioo, hsp1, hsp2, hp1.2, hp2.2]
      _ = ((∫ r, (Ioo s (t : ℝ)).indicator w r ∂μt) *
            (∫ r, (Ioo s (t : ℝ)).indicator w r ∂μt)) * g₀ s := by
          rw [integral_mul_const, integral_prod_mul]
      _ = φ s ^ 2 * g₀ s := by
          have hr_eq : (∫ r, (Ioo s (t : ℝ)).indicator w r ∂μt) = φ s := by
            rw [integral_indicator measurableSet_Ioo (μ := μt),
              Measure.restrict_restrict measurableSet_Ioo,
              inter_eq_self_of_subset_left (Ioo_subset_Ioo_left hs.1.le)]
            exact integral_lam_exp_Ioo hs.2.le
          rw [hr_eq, sq]
  have hDK_sq_int : Integrable (fun ω ↦ (D t ω - K ω) ^ 2) P :=
    ((hD_sq_int.sub (hDK_int.const_mul 2)).add hK_sq_int).congr
      (Eventually.of_forall fun ω ↦ by dsimp; ring)
  have hE_diff_zero : ∫ ω, (D t ω - K ω) ^ 2 ∂P = 0 := by
    calc ∫ ω, (D t ω - K ω) ^ 2 ∂P
        = ∫ ω, (D t ω ^ 2 - 2 * (D t ω * K ω)) + K ω ^ 2 ∂P :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ by ring)
      _ = (∫ ω, D t ω ^ 2 - 2 * (D t ω * K ω) ∂P) + ∫ ω, K ω ^ 2 ∂P :=
          integral_add (hD_sq_int.sub (hDK_int.const_mul 2)) hK_sq_int
      _ = ((∫ ω, D t ω ^ 2 ∂P) - 2 * ∫ ω, D t ω * K ω ∂P) + ∫ ω, K ω ^ 2 ∂P := by
          rw [integral_sub hD_sq_int (hDK_int.const_mul 2), integral_const_mul]
      _ = 0 := by rw [hE_DD, hE_DK, hE_KK]; ring
  refine ⟨J_lam, hJ_lam, ?_⟩
  filter_upwards [hL_eq_Y, (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    hDK_sq_int).mp hE_diff_zero] with ω hL hsq
  have h0 : D t ω - K ω = 0 := sq_eq_zero_iff.mp hsq; rw [hL]; linarith

/-- Strong adaptedness of exponentially damped semigroup time-integrals for continuous
strongly adapted processes. -/
theorem stronglyAdapted_lam_exp_integral {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℝ≥0 mΩ} {S : ℝ → E →L[ℝ] E}
    (hS_cont : ContinuousOn (fun p : ℝ × E ↦ S p.1 p.2) (Ioi 0 ×ˢ univ))
    (lam : ℝ) {I₀ : ℝ≥0 → Ω → E}
    (hI₀_a : StronglyAdapted ℱ I₀) (hI₀_c : ∀ ω, Continuous (fun t : ℝ≥0 ↦ I₀ t ω)) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t] (fun ω ↦ ∫ r in Ioo (0 : ℝ) (t : ℝ),
      (lam * Real.exp (-lam * ((t : ℝ) - r))) • S ((t : ℝ) - r) (I₀ r.toNNReal ω)) := by
  let mR : MeasurableSpace ℝ := inferInstance
  let f : ℝ → Ω → E := fun r ω ↦ if 0 < r ∧ r < (t : ℝ) then
    (lam * Real.exp (-lam * ((t : ℝ) - r))) • S ((t : ℝ) - r) (I₀ r.toNNReal ω) else 0
  have hmap : @Measurable (ℝ × Ω) (Iic t × Ω) (mR.prod (ℱ t))
      (Subtype.instMeasurableSpace.prod (ℱ t))
      (fun q ↦ (⟨min t q.1.toNNReal, min_le_left _ _⟩, q.2)) :=
    ((measurable_const.min
      (continuous_real_toNNReal.measurable.comp measurable_fst)).subtype_mk).prodMk measurable_snd
  have hI_sm : StronglyMeasurable[mR.prod (ℱ t)]
      (fun q : ℝ × Ω ↦ I₀ (min t q.1.toNNReal) q.2) :=
    ((hI₀_a.isStronglyProgressive_of_continuous hI₀_c) t).comp_measurable hmap
  have hfst_m : @Measurable (ℝ × Ω) ℝ (mR.prod (ℱ t)) mR (fun q ↦ (t : ℝ) - q.1) :=
    measurable_const.sub measurable_fst
  let Sn : ℕ → ℝ × E → E := fun n p ↦ S (max p.1 (1 / ((n : ℝ) + 1))) p.2
  have hSn_cont : ∀ n : ℕ, Continuous (Sn n) := fun n ↦
    hS_cont.comp_continuous ((continuous_fst.max continuous_const).prodMk continuous_snd)
      fun p ↦ ⟨(by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans_le (le_max_right _ _),
        mem_univ _⟩
  have hIoo_m : @MeasurableSet (ℝ × Ω) (mR.prod (ℱ t)) {q : ℝ × Ω | q.1 ∈ Ioo (0 : ℝ) (t : ℝ)} :=
    measurableSet_Ioo.preimage (@measurable_fst ℝ Ω mR (ℱ t))
  have hS_sm : StronglyMeasurable[mR.prod (ℱ t)] (fun q : ℝ × Ω ↦
      if q.1 ∈ Ioo (0 : ℝ) (t : ℝ) then S ((t : ℝ) - q.1) (I₀ (min t q.1.toNNReal) q.2) else 0) :=
    stronglyMeasurable_of_tendsto atTop (f := fun n q ↦ if q.1 ∈ Ioo (0 : ℝ) (t : ℝ) then
        Sn n ((t : ℝ) - q.1, I₀ (min t q.1.toNNReal) q.2) else 0)
      (fun n ↦ ((hSn_cont n).comp_stronglyMeasurable
        (hfst_m.stronglyMeasurable.prodMk hI_sm)).ite hIoo_m stronglyMeasurable_zero)
      (tendsto_pi_nhds.mpr fun q ↦ by
        by_cases hq : q.1 ∈ Ioo (0 : ℝ) (t : ℝ)
        · simp only [hq, ↓reduceIte, Sn]
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hq.2)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          rw [max_eq_left (((one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N : ℝ) + 1)
            (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le))]
        · simp [hq])
  have hf_eq : Function.uncurry f = fun q : ℝ × Ω ↦ if q.1 ∈ Ioo (0 : ℝ) (t : ℝ) then
      (lam * Real.exp (-lam * ((t : ℝ) - q.1))) •
        S ((t : ℝ) - q.1) (I₀ (min t q.1.toNNReal) q.2) else 0 := by
    ext q; dsimp only [Function.uncurry, f]; by_cases hq : q.1 ∈ Ioo (0 : ℝ) (t : ℝ)
    · simp only [hq, ↓reduceIte, hq.1, hq.2, and_self,
        min_eq_right (Real.toNNReal_le_iff_le_coe.mpr hq.2.le)]
    · have hnot : ¬ (0 < q.1 ∧ q.1 < (t : ℝ)) := fun h ↦ hq h; simp only [hq, hnot, ↓reduceIte]
  have hbody : StronglyMeasurable[mR.prod (ℱ t)] (Function.uncurry f) := by
    rw [hf_eq]
    have hc : StronglyMeasurable[mR.prod (ℱ t)] (fun q : ℝ × Ω ↦
        lam * Real.exp (-lam * ((t : ℝ) - q.1))) :=
      (measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul hfst_m))).stronglyMeasurable
    have hmul_eq : (fun q : ℝ × Ω ↦ if q.1 ∈ Ioo (0 : ℝ) (t : ℝ) then
        (lam * Real.exp (-lam * ((t : ℝ) - q.1))) •
          S ((t : ℝ) - q.1) (I₀ (min t q.1.toNNReal) q.2) else 0) =
        fun q : ℝ × Ω ↦ (lam * Real.exp (-lam * ((t : ℝ) - q.1))) •
          (if q.1 ∈ Ioo (0 : ℝ) (t : ℝ) then
            S ((t : ℝ) - q.1) (I₀ (min t q.1.toNNReal) q.2) else 0) :=
      funext fun q ↦ by split_ifs <;> simp
    rw [hmul_eq]; exact hc.smul hS_sm
  have heq_int : (fun ω ↦ ∫ r in Ioo (0 : ℝ) (t : ℝ), (lam * Real.exp (-lam * ((t : ℝ) - r))) •
        S ((t : ℝ) - r) (I₀ r.toNNReal ω)) =
      fun ω ↦ ∫ r, f r ω ∂(volume.restrict (Ioo (0 : ℝ) (t : ℝ))) := by
    ext ω; refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_; simp [f, hr.1, hr.2]
  rw [heq_int]
  exact @MeasureTheory.StronglyMeasurable.integral_prod_left ℝ Ω E mR (ℱ t) _ _ _ _ f hbody

/-- Path continuity of exponentially damped semigroup time-integrals for continuous processes. -/
theorem continuous_lam_exp_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {S : ℝ → E →L[ℝ] E} (hS_cont : ContinuousOn (fun p : ℝ × E ↦ S p.1 p.2) (Ioi 0 ×ˢ univ))
    (hS_norm : ∀ u ≥ 0, ‖S u‖ ≤ 1) {lam : ℝ} (hlam : 0 ≤ lam) {I₀ : ℝ≥0 → E}
    (hI₀_c : Continuous I₀) :
    Continuous (fun t : ℝ≥0 ↦ ∫ r in Ioo (0 : ℝ) (t : ℝ),
      (lam * Real.exp (-lam * ((t : ℝ) - r))) • S ((t : ℝ) - r) (I₀ r.toNNReal)) := by
  have _ : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  rw [continuous_iff_continuousAt]; intro t₀
  obtain ⟨T, hT0, ht₀T⟩ : ∃ T : ℝ, 0 < T ∧ (t₀ : ℝ) < T :=
    ⟨(t₀ : ℝ) + 1, by positivity, by linarith⟩
  refine tendsto_iff_seq_tendsto.mpr fun seq hseq ↦ ?_
  have hcont_I : Continuous fun r : ℝ ↦ I₀ r.toNNReal := hI₀_c.comp continuous_real_toNNReal
  obtain ⟨C_I, hCI⟩ : ∃ C : ℝ, ∀ r ∈ Icc (0 : ℝ) T, ‖I₀ r.toNNReal‖ ≤ C :=
    ⟨_, fun r hr ↦ le_csSup ((isCompact_Icc.image hcont_I.norm).bddAbove) ⟨r, hr, rfl⟩⟩
  have hbd_nn : 0 ≤ lam * C_I := mul_nonneg hlam ((norm_nonneg _).trans (hCI 0 ⟨le_rfl, hT0.le⟩))
  let F : ℝ → ℝ → E := fun t r ↦ (Ioo (0 : ℝ) t).indicator
    (fun r ↦ (lam * Real.exp (-lam * (t - r))) • S (t - r) (I₀ r.toNNReal)) r
  have hev_T : ∀ᶠ n in atTop, (seq n : ℝ) ≤ T :=
    (((NNReal.continuous_coe.tendsto t₀).comp hseq).eventually (Iio_mem_nhds ht₀T)).mono
      fun _ h ↦ h.le
  have hF_eq : ∀ {t : ℝ}, 0 ≤ t → t ≤ T →
      (∫ r in Ioo (0 : ℝ) t, (lam * Real.exp (-lam * (t - r))) • S (t - r) (I₀ r.toNNReal)) =
      ∫ r in Ioo (0 : ℝ) T, F t r := fun {t} _ htT ↦ by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1; ext r; by_cases hr : r ∈ Ioo (0 : ℝ) t
    · simp [F, hr, hr.1, hr.2.trans_le htT]
    · by_cases hrT : r ∈ Ioo (0 : ℝ) T <;> simp [F, hr, hrT]
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) (volume.restrict (Ioo (0 : ℝ) T)) := fun t ↦ by
    let Sn : ℕ → ℝ → E := fun n r ↦
      (lam * Real.exp (-lam * (t - r))) • S (max (t - r) (1 / ((n : ℝ) + 1))) (I₀ r.toNNReal)
    have hSn_c : ∀ n : ℕ, Continuous (Sn n) := fun n ↦
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).smul
        (hS_cont.comp_continuous (((continuous_const.sub continuous_id).max continuous_const).prodMk
          hcont_I) fun _ ↦ ⟨(by positivity : (0 : ℝ) < 1 / ((n : ℝ) +
            1)).trans_le (le_max_right _ _),
            mem_univ _⟩))
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n r ↦ (Ioo 0 t).indicator (Sn n) r)
      (fun n ↦ ((hSn_c n).measurable.indicator measurableSet_Ioo).aestronglyMeasurable)
      (Eventually.of_forall fun r ↦ ?_)
    by_cases hr : r ∈ Ioo (0 : ℝ) t
    · simp only [F, Set.indicator_of_mem hr]
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hr.2)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      dsimp only [Sn]; rw [max_eq_left
        (((one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le))]
    · simp [F, Set.indicator_of_notMem hr]
  have hF_lim : ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) T)),
      Tendsto (fun n ↦ F (seq n : ℝ) r) atTop (𝓝 (F (t₀ : ℝ) r)) := by
    have hne : ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) T)), r ≠ (t₀ : ℝ) :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with r hr hne_r
    have hseq_r := (NNReal.continuous_coe.tendsto t₀).comp hseq
    rcases lt_or_gt_of_ne hne_r with hlt | hgt
    · have hev_lt : ∀ᶠ n in atTop, r < (seq n : ℝ) := hseq_r.eventually (Ioi_mem_nhds hlt)
      have hcont_t : ContinuousAt (fun t : ℝ ↦ (lam * Real.exp (-lam * (t - r))) •
          S (t - r) (I₀ r.toNNReal)) (t₀ : ℝ) :=
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).continuousAt.smul
          ((hS_cont.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
            ⟨show (t₀ : ℝ) - r ∈ Ioi 0 from sub_pos.mpr hlt, mem_univ _⟩)).comp
            ((continuous_id.sub continuous_const).prodMk continuous_const).continuousAt))
      dsimp only [F]; rw [Set.indicator_of_mem (⟨hr.1, hlt⟩ : r ∈ Ioo (0 : ℝ) (t₀ : ℝ))]
      refine (hcont_t.tendsto.comp hseq_r).congr' ?_
      filter_upwards [hev_lt] with n hn
      dsimp only [Function.comp_def]; rw [Set.indicator_of_mem (⟨hr.1,
        hn⟩ : r ∈ Ioo (0 : ℝ) (seq n : ℝ))]
    · have hev_gt : ∀ᶠ n in atTop, (seq n : ℝ) < r := hseq_r.eventually (Iio_mem_nhds hgt)
      dsimp only [F]; rw [Set.indicator_of_notMem
        (fun h ↦ hgt.not_ge h.2.le : r ∉ Ioo (0 : ℝ) (t₀ : ℝ))]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_gt] with n hn
      rw [Set.indicator_of_notMem (fun h ↦ hn.not_ge h.2.le : r ∉ Ioo (0 : ℝ) (seq n : ℝ))]
  have hF_bd : ∀ n, ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) T)), ‖F (seq n : ℝ) r‖ ≤ lam * C_I :=
    fun n ↦ (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
      dsimp only [F]; by_cases hrt : r < (seq n : ℝ)
      · rw [Set.indicator_of_mem (⟨hr.1, hrt⟩ : r ∈ Ioo (0 : ℝ) (seq n : ℝ)), norm_smul,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg hlam, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-lam * ((seq n : ℝ) - r)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam)
            (sub_nonneg.mpr hrt.le))
        have hsg := (ContinuousLinearMap.le_opNorm (S ((seq n : ℝ) - r)) (I₀ r.toNNReal)).trans
          (mul_le_mul_of_nonneg_right (hS_norm _ (sub_nonneg.mpr hrt.le)) (norm_nonneg _))
        rw [one_mul] at hsg
        exact (mul_le_mul (mul_le_of_le_one_right hlam hexp)
          (hsg.trans (hCI r ⟨hr.1.le, hr.2.le⟩)) (norm_nonneg _) hlam).trans_eq (by ring)
      · rw [Set.indicator_of_notMem (show r ∉ Ioo (0 : ℝ) (seq n : ℝ) from fun h ↦ hrt h.2),
        norm_zero]
        exact hbd_nn
  have htend := tendsto_integral_of_dominated_convergence (bound := fun _ ↦ lam * C_I)
    (fun n ↦ hF_meas (seq n : ℝ)) (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hF_bd hF_lim
  dsimp only [Function.comp_def]; rw [hF_eq t₀.coe_nonneg ht₀T.le]
  refine htend.congr' ?_; filter_upwards [hev_T] with n hn; exact (hF_eq (seq n).coe_nonneg hn).symm

private lemma sub_lam_exp_integral_semigroup_conv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) {t lam C : ℝ} (ht : 0 ≤ t) (hlam : 0 < lam)
    {g : ℝ → H} (hg_sm : AEStronglyMeasurable g (volume.restrict (Ioo 0 t)))
    (hg_bd : ∀ s ∈ Ioo (0 : ℝ) t, ‖g s‖ ≤ C) :
    (∫ s in Ioo (0 : ℝ) t, b.spectralSemigroupOp ev hev (t - s) (g s)) -
      (∫ r in Ioo (0 : ℝ) t, (lam * Real.exp (-lam * (t - r))) •
        b.spectralSemigroupOp ev hev (t - r)
          (∫ s in Ioo (0 : ℝ) r, b.spectralSemigroupOp ev hev (r - s) (g s))) =
      ∫ s in Ioo (0 : ℝ) t, Real.exp (-lam * (t - s)) •
        b.spectralSemigroupOp ev hev (t - s) (g s) := by
  have hint : ∀ {r : ℝ}, r ∈ Icc 0 t →
      IntegrableOn (fun s ↦ b.spectralSemigroupOp ev hev (r - s) (g s)) (Ioo 0 r) volume :=
    fun hr ↦ integrableOn_spectralSemigroup_of_bound b hev hr.2 hg_sm hg_bd
  have hcongr : (∫ r in Ioo (0 : ℝ) t, (lam * Real.exp (-lam * (t - r))) •
      b.spectralSemigroupOp ev hev (t - r)
        (∫ s in Ioo (0 : ℝ) r, b.spectralSemigroupOp ev hev (r - s) (g s))) =
      ∫ r in Ioo (0 : ℝ) t, (lam * Real.exp (-lam * (t - r))) •
        ∫ s in Ioo (0 : ℝ) r, b.spectralSemigroupOp ev hev (t - s) (g s) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_; congr 1
    rw [← (b.spectralSemigroupOp ev hev (t - r)).integral_comp_comm (hint ⟨hr.1.le, hr.2.le⟩)]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [← ContinuousLinearMap.comp_apply,
      ← b.spectralSemigroupOp_add ev hev (sub_nonneg.mpr hr.2.le) (sub_nonneg.mpr hs.2.le),
      show (t - r) + (r - s) = t - s by ring]
  rw [hcongr, setIntegral_Ioo_lam_exp_mul_setIntegral_Ioo hlam (hint ⟨ht, le_rfl⟩),
    ← integral_sub (hint ⟨ht, le_rfl⟩) (integrableOn_one_sub_exp_smul hlam.le (hint ⟨ht, le_rfl⟩))]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [sub_smul, one_smul, sub_sub_cancel]

/-- **Damped variation-of-constants identity for feedback-coupled Burgers SPDEs**: if `Z` is a weak
mild solution for `(b₀, F₀, σ₀, z₀)` and `Y_fb` is a feedback mild solution for
`(bDrift, FDrift, σ, fun s ω ↦ lam • (Z s ω - Y_fb s ω), x₀)` with `0 ≤ lam`, then there exists
a `lam`-damped mild stochastic convolution `I_diff` for `σ₀(Z) - σ(Y_fb)` satisfying the exact
damped mild difference equation both at every `t : ℝ≥0` almost surely and uniformly on `[0, T]`. -/
theorem mildDifference_variationOfConstants {H H₀ : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    (htend : Tendsto ev atTop atTop) (e₀ : ℕ → H₀)
    {ϑ M_g lam : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hlam : 0 ≤ lam)
    {b₀ F₀ bDrift FDrift : ℝ → H → H} {σ₀ σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb₀_meas : Measurable (Function.uncurry b₀))
    (hF₀_meas : Measurable (Function.uncurry F₀))
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hb₀_lg : HasLinearGrowth M_g b₀) (hF₀_lg : HasLinearGrowth M_g F₀)
    (hb_lg : HasLinearGrowth M_g bDrift) (hF_lg : HasLinearGrowth M_g FDrift)
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {z₀ x₀ : H} {Z Y_fb : ℝ≥0 → Ω → H}
    (hZ_sol : IsBurgersWeakMildSolution ℱ P β b ev hev e₀ ϑ b₀ F₀ σ₀ z₀ Z)
    (hY_sol : IsFeedbackBurgersMildSolution ℱ P β b ev hev e₀ ϑ bDrift FDrift σ
      (fun s ω ↦ lam • (Z s ω - Y_fb s ω)) x₀ Y_fb) :
    ∃ I_diff : ℝ≥0 → Ω → H,
      IsMildStochasticConv ℱ P β b ev e₀ lam
        (fun s ω ↦ σ₀ (s : ℝ) (Z s ω) - σ (s : ℝ) (Y_fb s ω)) I_diff ∧
      (∀ t : ℝ≥0, ∀ᵐ ω ∂P,
        Z t ω - Y_fb t ω =
          Real.exp (-lam * (t : ℝ)) • b.spectralSemigroupOp ev hev (t : ℝ) (z₀ - x₀) +
            (∫ s in Ioo (0 : ℝ) (t : ℝ), Real.exp (-lam * ((t : ℝ) - s)) •
              b.spectralSemigroupOp ev hev ((t : ℝ) - s)
                (b₀ s (Z s.toNNReal ω) - bDrift s (Y_fb s.toNNReal ω))) +
            burgersConvOp b ev hev ϑ lam
              (fun s ↦ F₀ s (Z s.toNNReal ω) - FDrift s (Y_fb s.toNNReal ω)) (t : ℝ) +
            I_diff t ω) ∧
      (∀ T > 0, ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
        Z t.toNNReal ω - Y_fb t.toNNReal ω =
          Real.exp (-lam * t) • b.spectralSemigroupOp ev hev t (z₀ - x₀) +
            (∫ s in Ioo (0 : ℝ) t, Real.exp (-lam * (t - s)) •
              b.spectralSemigroupOp ev hev (t - s)
                (b₀ s (Z s.toNNReal ω) - bDrift s (Y_fb s.toNNReal ω))) +
            burgersConvOp b ev hev ϑ lam
              (fun s ↦ F₀ s (Z s.toNNReal ω) - FDrift s (Y_fb s.toNNReal ω)) t +
            I_diff t.toNNReal ω) := by
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  obtain ⟨hβ, _, hZ_cont, I_Z, hIZ_conv, hZ_eq⟩ := isBurgersWeakMildSolution_iff.mp hZ_sol
  obtain ⟨_, _, hY_cont, I_Y, hIY_conv, hY_eq⟩ := isFeedbackBurgersMildSolution_iff.mp hY_sol
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let I₀ : ℝ≥0 → Ω → H := fun t ω ↦ I_Z t ω - I_Y t ω
  have hI₀_conv := isMildStochasticConv_sub hβ hIZ_conv hIY_conv
  obtain ⟨hI₀_a, hI₀_c, hI₀_0, hI₀_k⟩ := isMildStochasticConv_iff.mp hI₀_conv
  let I_diff : ℝ≥0 → Ω → H := fun t ω ↦ I₀ t ω - ∫ r in Ioo (0 : ℝ) (t : ℝ),
    (lam * Real.exp (-lam * ((t : ℝ) - r))) •
      b.spectralSemigroupOp ev hev ((t : ℝ) - r) (I₀ r.toNNReal ω)
  have hI_diff_conv : IsMildStochasticConv ℱ P β b ev e₀ lam
      (fun s ω ↦ σ₀ (s : ℝ) (Z s ω) - σ (s : ℝ) (Y_fb s ω)) I_diff := by
    rw [isMildStochasticConv_iff]
    refine ⟨fun t ↦ (hI₀_a t).sub (stronglyAdapted_lam_exp_integral
        (continuous_spectralSemigroupOp_joint b ev hev).continuousOn lam hI₀_a hI₀_c t),
      fun ω ↦ (hI₀_c ω).sub (continuous_lam_exp_integral
        (continuous_spectralSemigroupOp_joint b ev hev).continuousOn
        (fun u _ ↦ b.norm_spectralSemigroupOp_le_one ev hev u) hlam (hI₀_c ω)),
      fun ω ↦ by simpa [I_diff, I₀] using hI₀_0 ω, fun t k ↦ ?_⟩
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · obtain ⟨J, hJ, hae⟩ := hI₀_k t k
      exact ⟨J, hJ, hae.mono fun ω hω ↦ by simpa [I_diff] using hω⟩
    · have hconv_k : ∀ r ≤ t, ∃ J : ℝ≥0 → Ω → ℝ,
          IsCylindricalHSWienerIntegral ℱ P β b r
            (fun s ω ↦ Real.exp (-ev k * ((r : ℝ) - (s : ℝ))) •
              innerSL ℝ ((σ₀ (s : ℝ) (Z s ω) - σ (s : ℝ) (Y_fb s ω)) (e₀ k))) J ∧
          (∀ᵐ ω ∂P, ⟪I₀ r ω, b k⟫_ℝ = J r ω) := fun r _ ↦ by
        obtain ⟨J, hJ, hae⟩ := hI₀_k r k; exact ⟨J, by simpa only [add_zero] using hJ, hae⟩
      obtain ⟨J_lam, hJ_lam, hae_lam⟩ := scalar_damped_wienerIntegral_shift hβ b hlam_pos
        (fun ω ↦ ((hI₀_c ω).inner continuous_const)) t hconv_k
      refine ⟨J_lam, hJ_lam.congr_integrand (fun s _ ω ↦ rfl), ?_⟩
      filter_upwards [hae_lam] with ω hω
      have hint : IntegrableOn (fun r : ℝ ↦ (lam * Real.exp (-lam * ((t : ℝ) - r))) •
          b.spectralSemigroupOp ev hev ((t : ℝ) - r) (I₀ r.toNNReal ω))
          (Ioo (0 : ℝ) (t : ℝ)) volume :=
        (((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).smul
          ((continuous_spectralSemigroupOp_joint b ev hev).comp
            ((continuous_const.sub continuous_id).prodMk
              ((hI₀_c ω).comp continuous_real_toNNReal)))).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self)
      rw [← hω, show I_diff t ω = I₀ t ω - ∫ r in Ioo (0 : ℝ) (t : ℝ),
          (lam * Real.exp (-lam * ((t : ℝ) - r))) •
            b.spectralSemigroupOp ev hev ((t : ℝ) - r) (I₀ r.toNNReal ω) from rfl,
        inner_sub_left]; congr 1
      rw [real_inner_comm (b k) _, ← innerSL_apply_apply ℝ (b k),
        ← (innerSL ℝ (b k)).integral_comp_comm hint]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (b.isSelfAdjoint_spectralSemigroupOp ev hev ((t : ℝ) - r))
      have hsym : ⟪b k, b.spectralSemigroupOp ev hev ((t : ℝ) - r) (I₀ r.toNNReal ω)⟫_ℝ =
          ⟪b.spectralSemigroupOp ev hev ((t : ℝ) - r) (b k), I₀ r.toNNReal ω⟫_ℝ :=
        (hsa (b k) (I₀ r.toNNReal ω)).symm
      rw [innerSL_apply_apply, real_inner_smul_right, hsym, b.spectralSemigroupOp_apply_basis,
        max_eq_left (sub_nonneg.mpr hr.2.le), real_inner_smul_left, real_inner_comm (b k) _]
      have hexp : Real.exp (-(ev k + lam) * ((t : ℝ) - r)) =
          Real.exp (-lam * ((t : ℝ) - r)) * Real.exp (-ev k * ((t : ℝ) - r)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
  have hT_all : ∀ T > 0, ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
      Z t.toNNReal ω - Y_fb t.toNNReal ω =
        Real.exp (-lam * t) • b.spectralSemigroupOp ev hev t (z₀ - x₀) +
          (∫ s in Ioo (0 : ℝ) t, Real.exp (-lam * (t - s)) •
            b.spectralSemigroupOp ev hev (t - s)
              (b₀ s (Z s.toNNReal ω) - bDrift s (Y_fb s.toNNReal ω))) +
          burgersConvOp b ev hev ϑ lam
            (fun s ↦ F₀ s (Z s.toNNReal ω) - FDrift s (Y_fb s.toNNReal ω)) t +
          I_diff t.toNNReal ω := fun T hT ↦ by
    have hZ_ae := feedback_mild_eq_ae_forall_Icc htend hϑ hT hb₀_meas hF₀_meas hb₀_lg hF₀_lg
      (h := 0) (fun _ ↦ continuous_const) hβ hZ_cont hIZ_conv (fun t ↦ (hZ_eq t).mono fun ω hω ↦ by
        simpa only [Pi.zero_apply, add_zero] using hω)
    have hY_ae := feedback_mild_eq_ae_forall_Icc htend hϑ hT hb_meas hF_meas hb_lg hF_lg
      (h := fun s ω ↦ lam • (Z s ω - Y_fb s ω))
      (fun ω ↦ continuous_const.smul ((hZ_cont ω).sub (hY_cont ω))) hβ hY_cont hIY_conv hY_eq
    filter_upwards [hZ_ae, hY_ae] with ω hZω hYω
    have hZ_c := (hZ_cont ω).comp continuous_real_toNNReal
    have hY_c := (hY_cont ω).comp continuous_real_toNNReal
    obtain ⟨CZ, hCZ⟩ : ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) T, ‖Z s.toNNReal ω‖ ≤ C :=
      ⟨_, fun s hs ↦ le_csSup (isCompact_Icc.image hZ_c.norm).bddAbove ⟨s, hs, rfl⟩⟩
    obtain ⟨CY, hCY⟩ : ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) T, ‖Y_fb s.toNNReal ω‖ ≤ C :=
      ⟨_, fun s hs ↦ le_csSup (isCompact_Icc.image hY_c.norm).bddAbove ⟨s, hs, rfl⟩⟩
    have hM_pos : 0 < M_g := (hasLinearGrowth_iff.mp hb₀_lg).1
    let M_bd : ℝ := M_g * (1 + CZ) + M_g * (1 + CY)
    have hb₀_sm := aestronglyMeasurable_comp_uncurry_Ioo (T := T) hb₀_meas hZ_cont ω
    have hb₁_sm := aestronglyMeasurable_comp_uncurry_Ioo (T := T) hb_meas hY_cont ω
    have hF₀_sm := aestronglyMeasurable_comp_uncurry_Ioo (T := T) hF₀_meas hZ_cont ω
    have hF₁_sm := aestronglyMeasurable_comp_uncurry_Ioo (T := T) hF_meas hY_cont ω
    let D_ω : ℝ → H := fun s ↦ Z s.toNNReal ω - Y_fb s.toNNReal ω
    let Δb : ℝ → H := fun s ↦ b₀ s (Z s.toNNReal ω) - bDrift s (Y_fb s.toNNReal ω)
    let ΔF : ℝ → H := fun s ↦ F₀ s (Z s.toNNReal ω) - FDrift s (Y_fb s.toNNReal ω)
    have hD_sm : AEStronglyMeasurable D_ω (volume.restrict (Ioo 0 T)) :=
      (hZ_c.sub hY_c).aestronglyMeasurable
    have hD_bd : ∀ s ∈ Ioo (0 : ℝ) T, ‖D_ω s‖ ≤ CZ + CY := fun s hs ↦
      (norm_sub_le _ _).trans (add_le_add (hCZ s ⟨hs.1.le, hs.2.le⟩) (hCY s ⟨hs.1.le, hs.2.le⟩))
    have hlg_bd : ∀ {f : ℝ → H → H} {X : ℝ≥0 → Ω → H} {C : ℝ}, HasLinearGrowth M_g f →
        (∀ s ∈ Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ≤ C) →
        ∀ s ∈ Ioo (0 : ℝ) T, ‖f s (X s.toNNReal ω)‖ ≤ M_g * (1 + C) := fun hlg hX s hs ↦
      ((hasLinearGrowth_iff.mp hlg).2 s hs.1 _).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hX s ⟨hs.1.le, hs.2.le⟩)) hM_pos.le)
    have hΔb_bd : ∀ s ∈ Ioo (0 : ℝ) T, ‖Δb s‖ ≤ M_bd := fun s hs ↦
      (norm_sub_le _ _).trans (add_le_add (hlg_bd hb₀_lg hCZ s hs) (hlg_bd hb_lg hCY s hs))
    have hΔF_bd : ∀ s ∈ Ioo (0 : ℝ) T, ‖ΔF s‖ ≤ M_bd := fun s hs ↦
      (norm_sub_le _ _).trans (add_le_add (hlg_bd hF₀_lg hCZ s hs) (hlg_bd hF_lg hCY s hs))
    have hD_mild : ∀ r ∈ Icc (0 : ℝ) T, D_ω r = b.spectralSemigroupOp ev hev r (z₀ - x₀) +
        (∫ s in Ioo (0 : ℝ) r, b.spectralSemigroupOp ev hev (r - s) (Δb s)) -
        (∫ s in Ioo (0 : ℝ) r, b.spectralSemigroupOp ev hev (r - s) (lam • D_ω s)) +
        burgersConvOp b ev hev ϑ 0 ΔF r + I₀ r.toNNReal ω := fun r hr ↦ by
      have h1 := hZω r hr; have h2 := hYω r hr; simp only [Pi.zero_apply, add_zero] at h1
      have hi_b₀ := integrableOn_spectralSemigroup_of_bound b hev hr.2 hb₀_sm (hlg_bd hb₀_lg hCZ)
      have hi_b₁ := integrableOn_spectralSemigroup_of_bound b hev hr.2 hb₁_sm (hlg_bd hb_lg hCY)
      have hi_fb := integrableOn_spectralSemigroup_of_bound b hev hr.2
        (show AEStronglyMeasurable (fun s ↦ lam • D_ω s) _ from hD_sm.const_smul lam)
        fun s hs ↦ by rw [norm_smul,
          Real.norm_of_nonneg hlam]; exact mul_le_mul_of_nonneg_left (hD_bd s hs) hlam
      have hb_split : factorizationOp b ev hev 1 0 (fun s ↦ b₀ s (Z s.toNNReal ω)) r -
          factorizationOp b ev hev 1 0 (fun s ↦ bDrift s (Y_fb s.toNNReal ω) + lam • D_ω s) r =
          (∫ s in Ioo (0 : ℝ) r, b.spectralSemigroupOp ev hev (r - s) (Δb s)) -
            (∫ s in Ioo (0 : ℝ) r, b.spectralSemigroupOp ev hev (r - s) (lam • D_ω s)) := by
        rw [factorizationOp_one_eq, factorizationOp_one_eq]
        simp only [neg_zero, zero_mul, Real.exp_zero, one_smul]
        have hi_sum := integral_add hi_b₁ hi_fb
        rw [show (∫ s in Ioo (0 : ℝ) r, b.spectralSemigroupOp ev hev (r - s)
              (bDrift s (Y_fb s.toNNReal ω) + lam • D_ω s)) =
            (∫ s in Ioo (0 : ℝ) r, b.spectralSemigroupOp ev hev (r - s)
              (bDrift s (Y_fb s.toNNReal ω))) +
            (∫ s in Ioo (0 : ℝ) r, b.spectralSemigroupOp ev hev (r - s) (lam • D_ω s)) from by
              rw [← hi_sum]
              exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ map_add _ _ _,
          ← sub_sub, show (∫ s in Ioo (0 : ℝ) r,
              b.spectralSemigroupOp ev hev (r - s) (b₀ s (Z s.toNNReal ω))) -
            (∫ s in Ioo (0 : ℝ) r, b.spectralSemigroupOp ev hev (r -
              s) (bDrift s (Y_fb s.toNNReal ω))) =
            ∫ s in Ioo (0 : ℝ) r, b.spectralSemigroupOp ev hev (r - s) (Δb s) from by
              rw [← integral_sub hi_b₀ hi_b₁]
              exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (map_sub _ _ _).symm]
      have hF_split : burgersConvOp b ev hev ϑ 0 (fun s ↦ F₀ s (Z s.toNNReal ω)) r -
          burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y_fb s.toNNReal ω)) r =
          burgersConvOp b ev hev ϑ 0 ΔF r := by
        rw [burgersConvOp_apply, burgersConvOp_apply, burgersConvOp_apply]
        have hi₀ := integrableOn_spectralWeightedSemigroup_of_bound b hev hϑ hr.1 hr.2 hF₀_sm
          (hlg_bd hF₀_lg hCZ)
        have hi₁ := integrableOn_spectralWeightedSemigroup_of_bound b hev hϑ hr.1 hr.2 hF₁_sm
          (hlg_bd hF_lg hCY)
        simp only [neg_zero, zero_mul, Real.exp_zero, one_smul]
        rw [← integral_sub hi₀ hi₁]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by simp [hs.2, ΔF, map_sub]
      dsimp only [D_ω, I₀]; rw [h1, h2, map_sub]
      have hsum := congrArg (· + (I_Z r.toNNReal ω - I_Y r.toNNReal ω))
        (congrArg₂ (· + ·) hb_split hF_split)
      calc _ = (b.spectralSemigroupOp ev hev r z₀ - b.spectralSemigroupOp ev hev r x₀) +
              ((factorizationOp b ev hev 1 0 (fun s ↦ b₀ s (Z s.toNNReal ω)) r -
                factorizationOp b ev hev 1 0
                  (fun s ↦ bDrift s (Y_fb s.toNNReal ω) + lam • D_ω s) r) +
              (burgersConvOp b ev hev ϑ 0 (fun s ↦ F₀ s (Z s.toNNReal ω)) r -
                burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y_fb s.toNNReal ω)) r) +
              (I_Z r.toNNReal ω - I_Y r.toNNReal ω)) := by abel
        _ = _ := by rw [hsum]; abel
    intro t ht
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · have h0 := hD_mild t ht; dsimp only [D_ω] at h0
      simpa only [I_diff, zero_smul, map_zero, integral_zero, sub_zero, neg_zero, zero_mul,
        Real.exp_zero, one_smul] using h0
    · let w : ℝ → ℝ := fun r ↦ lam * Real.exp (-lam * (t - r))
      let P1 : ℝ → H := fun r ↦ b.spectralSemigroupOp ev hev r (z₀ - x₀)
      let P2 : ℝ → H := fun r ↦ ∫ s in Ioo (0 : ℝ) r, b.spectralSemigroupOp ev hev (r - s) (Δb s)
      let P3 : ℝ → H := fun r ↦
        ∫ s in Ioo (0 : ℝ) r, b.spectralSemigroupOp ev hev (r - s) (lam • D_ω s)
      let P4 : ℝ → H := fun r ↦ burgersConvOp b ev hev ϑ 0 ΔF r
      let P5 : ℝ → H := fun r ↦ I₀ r.toNNReal ω
      have hint_w : ∀ {P_f : ℝ → H}, ContinuousOn P_f (Icc (0 : ℝ) t) →
          IntegrableOn (fun r ↦ w r • b.spectralSemigroupOp ev hev (t - r) (P_f r))
            (Ioo (0 : ℝ) t) volume := fun hc ↦
        (((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn).smul
          ((continuous_spectralSemigroupOp_joint b ev hev).comp_continuousOn
            ((continuous_const.sub continuous_id).continuousOn.prodMk hc))).integrableOn_Icc
          |>.mono_set
          Ioo_subset_Icc_self
      let p : ℝ := 1 / (1 - ϑ) + 1
      have hpϑ : 1 / (1 - ϑ) < p := by dsimp [p]; linarith
      have hp1 : 1 < p := ((one_lt_div (sub_pos.mpr hϑ.2)).mpr (by linarith [hϑ.1])).trans hpϑ
      have hfac_cont : ∀ {g : ℝ → H} {Cg : ℝ},
          AEStronglyMeasurable g (volume.restrict (Ioo 0 t)) →
          (∀ s ∈ Ioo (0 : ℝ) t, ‖g s‖ ≤ Cg) →
          ContinuousOn (fun r ↦ ∫ s in Ioo (0 : ℝ) r, b.spectralSemigroupOp ev hev (r - s) (g s))
            (Icc (0 : ℝ) t) := fun hg_s hg_b ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · simp [Icc_self, continuousOn_singleton]
        · exact (continuousOn_factorizationOp b hev htend (p := p) (η := 1) (T := t) (lam := 0) hp1
            (by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp1) le_rfl ht_pos le_rfl hg_s
            (integrableOn_norm_rpow_of_le (zero_lt_one.trans hp1).le hg_s hg_b)).congr fun r _ ↦ by
              rw [factorizationOp_one_eq]; simp
      have hP1_c : ContinuousOn P1 (Icc (0 : ℝ) t) :=
        ((continuous_spectralSemigroupOp_joint b ev hev).comp
          (continuous_id.prodMk continuous_const)).continuousOn
      have hP2_c : ContinuousOn P2 (Icc (0 : ℝ) t) :=
        hfac_cont ((hb₀_sm.sub hb₁_sm).mono_set (Ioo_subset_Ioo_right ht.2))
          fun s hs ↦ hΔb_bd s ⟨hs.1, hs.2.trans_le ht.2⟩
      have hP3_c : ContinuousOn P3 (Icc (0 : ℝ) t) :=
        hfac_cont ((hD_sm.const_smul lam).mono_set (Ioo_subset_Ioo_right ht.2)) fun s hs ↦ by
          rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
          exact mul_le_mul_of_nonneg_left (hD_bd s ⟨hs.1, hs.2.trans_le ht.2⟩) hlam_pos.le
      have hP4_c : ContinuousOn P4 (Icc (0 : ℝ) t) := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · simp [Icc_self, continuousOn_singleton]
        · exact continuousOn_burgersConvOp b hev htend hϑ hpϑ ht_pos le_rfl
            ((hF₀_sm.sub hF₁_sm).mono_set (Ioo_subset_Ioo_right ht.2))
            (integrableOn_norm_rpow_of_le (zero_lt_one.trans hp1).le
              ((hF₀_sm.sub hF₁_sm).mono_set (Ioo_subset_Ioo_right ht.2))
              fun s hs ↦ hΔF_bd s ⟨hs.1, hs.2.trans_le ht.2⟩)
      have hi1 := hint_w hP1_c; have hi2 := hint_w hP2_c; have hi3 := hint_w hP3_c
      have hi4 := hint_w hP4_c
      have hi5 : IntegrableOn (fun r ↦ w r • b.spectralSemigroupOp ev hev (t - r) (P5 r))
          (Ioo (0 : ℝ) t) volume :=
        hint_w ((hI₀_c ω).comp continuous_real_toNNReal).continuousOn
      have h_split_D : (∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (D_ω r)) =
          (∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (P1 r)) +
          (∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (P2 r)) -
          (∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (P3 r)) +
          (∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (P4 r)) +
          (∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (P5 r)) := by
        have h12 := (integral_add hi1 hi2).symm
        have h123 := (integral_sub (hi1.add hi2) hi3).symm
        have h1234 := (integral_add ((hi1.add hi2).sub hi3) hi4).symm
        have h12345 := (integral_add (((hi1.add hi2).sub hi3).add hi4) hi5).symm
        dsimp only [Pi.add_apply, Pi.sub_apply] at h123 h1234 h12345
        rw [h12, h123, h1234, h12345]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        rw [hD_mild r ⟨hr.1.le, hr.2.le.trans ht.2⟩]
        simp only [map_add, map_sub, smul_add, smul_sub, P1, P2, P3, P4, P5]
      have h_t1 : P1 t - (∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (P1 r)) =
          Real.exp (-lam * t) • b.spectralSemigroupOp ev hev t (z₀ - x₀) := by
        have hcongr : (∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (P1 r)) =
            ∫ r in Ioo (0 : ℝ) t, w r • P1 t :=
              setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
          dsimp [P1]; rw [← ContinuousLinearMap.comp_apply,
            ← b.spectralSemigroupOp_add ev hev (sub_nonneg.mpr hr.2.le) hr.1.le, sub_add_cancel]
        rw [hcongr, integral_smul_const, integral_lam_exp_Ioo ht.1, sub_zero, sub_smul,
          one_smul]; abel
      have h_t2 : P2 t - (∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (P2 r)) =
          ∫ s in Ioo (0 : ℝ) t, Real.exp (-lam * (t - s)) •
            b.spectralSemigroupOp ev hev (t - s) (Δb s) :=
        sub_lam_exp_integral_semigroup_conv b hev ht.1 hlam_pos
          ((hb₀_sm.sub hb₁_sm).mono_set (Ioo_subset_Ioo_right ht.2))
          fun s hs ↦ hΔb_bd s ⟨hs.1, hs.2.trans_le ht.2⟩
      have h_t3 : P3 t - (∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (P3 r)) =
          ∫ s in Ioo (0 : ℝ) t, w s • b.spectralSemigroupOp ev hev (t - s) (D_ω s) := by
        refine (sub_lam_exp_integral_semigroup_conv b hev ht.1 hlam_pos
          ((hD_sm.const_smul lam).mono_set (Ioo_subset_Ioo_right ht.2)) fun s hs ↦ by
            dsimp only [Pi.smul_apply]
            rw [norm_smul, Real.norm_of_nonneg hlam]; exact mul_le_mul_of_nonneg_left
              (hD_bd s ⟨hs.1, hs.2.trans_le ht.2⟩) hlam).trans ?_
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
          dsimp [w]; rw [map_smul, smul_smul, mul_comm]
      have h_t4 : P4 t - (∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (P4 r)) =
          burgersConvOp b ev hev ϑ lam ΔF t := by
        let G_t : ℝ → H := fun s ↦ if hs : s < t then
          b.spectralWeightedSemigroup ev hev ϑ (t - s) (sub_pos.mpr hs) (ΔF s) else 0
        have hG_int : IntegrableOn G_t (Ioo 0 t) volume :=
          (integrableOn_spectralWeightedSemigroup_of_bound b hev hϑ ht.1 ht.2
            (hF₀_sm.sub hF₁_sm) hΔF_bd).congr_fun (fun _ _ ↦ rfl) measurableSet_Ioo
        have hcongr : (∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (P4 r)) =
            ∫ r in Ioo (0 : ℝ) t, w r • ∫ s in Ioo (0 : ℝ) r, G_t s := by
          refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
          congr 1; dsimp [P4]; rw [burgersConvOp_apply]
          have hΔF_sm : AEStronglyMeasurable ΔF (volume.restrict (Ioo 0 T)) := hF₀_sm.sub hF₁_sm
          have hFr := integrableOn_spectralWeightedSemigroup_of_bound b hev hϑ hr.1.le
            (hr.2.le.trans ht.2) hΔF_sm hΔF_bd
          simp only [neg_zero, zero_mul, Real.exp_zero, one_smul]
          rw [← (b.spectralSemigroupOp ev hev (t - r)).integral_comp_comm hFr]
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
          simp only [hs.2, hs.2.trans hr.2, ↓reduceDIte, G_t]
          rw [spectralSemigroupOp_comp_spectralWeightedSemigroup b hev hϑ.1.le
            (sub_nonneg.mpr hr.2.le) (sub_pos.mpr hs.2)]
          congr 1; ring_nf
        have hP4_eq : P4 t = ∫ s in Ioo (0 : ℝ) t, G_t s := by
          dsimp [P4]; rw [burgersConvOp_apply]
          exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by simp [G_t, hs.2]
        rw [hcongr, hP4_eq, setIntegral_Ioo_lam_exp_mul_setIntegral_Ioo hlam_pos hG_int,
          ← integral_sub hG_int (integrableOn_one_sub_exp_smul hlam_pos.le hG_int),
          burgersConvOp_apply]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          simp only [G_t, hs.2, ↓reduceDIte]; rw [sub_smul, one_smul, sub_sub_cancel]
      have h_t5 : P5 t - (∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (P5 r)) =
          I_diff t.toNNReal ω := by dsimp only [P5, I_diff, w]; rw [Real.coe_toNNReal t ht.1]
      have h_sub_all : D_ω t -
          (∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (D_ω r)) =
          (P1 t - ∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (P1 r)) +
          (P2 t - ∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (P2 r)) -
          (P3 t - ∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (P3 r)) +
          (P4 t - ∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (P4 r)) +
          (P5 t - ∫ r in Ioo (0 : ℝ) t, w r • b.spectralSemigroupOp ev hev (t - r) (P5 r)) := by
        rw [hD_mild t ht, h_split_D]; abel
      rw [h_t1, h_t2, h_t3, h_t4,
        h_t5] at h_sub_all; exact sub_left_inj.mp (by rw [h_sub_all]; abel)
  refine ⟨I_diff, hI_diff_conv, fun t ↦ ?_, hT_all⟩
  filter_upwards [hT_all ((t : ℝ) + 1) (by positivity)] with ω hω
  simpa only [Real.toNNReal_coe] using hω (t : ℝ) ⟨t.coe_nonneg, by linarith⟩

end VariationOfConstants

/-- Non-degenerate $\ell^2(\mathbb{N}, \mathbb{R})$ witness for
`mildDifference_variationOfConstants` with positive feedback rate `lam = 1`, nonzero initial state
difference `b 0`, nonzero solution difference, and non-vanishing stochastic forcing. -/
private theorem witness_dampedMildVariation_l2 :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : MeasurableSpace H) (_ : BorelSpace H)
      (_ : Nontrivial H) (b : HilbertBasis ℕ ℝ H),
      let ev := fun k : ℕ ↦ (((k : ℝ) + 1) * Real.pi) ^ 2
      ∃ (hemb : IsSpectralEmbedding b ev (Real.pi ^ 2) (1 / 2)
          (ContinuousLinearMap.id ℝ H) (fun k ↦ b k) 1)
        (Ω : Type) (mΩ : MeasurableSpace Ω) (_ : Nontrivial Ω)
        (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (β : ℕ → ℝ≥0 → Ω → ℝ)
        (Z Y_fb I_diff : ℝ≥0 → Ω → H),
        IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
          (fun k ↦ b k) (1 / 2) 0 0
          (fun t _ ↦ if t ≤ 1 then ContinuousLinearMap.id ℝ H else 0) (b 0) Z ∧
        IsFeedbackBurgersMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
          (fun k ↦ b k) (1 / 2) 0 0
          (fun t _ ↦ if t ≤ 1 then ContinuousLinearMap.id ℝ H else 0)
          (fun s ω ↦ (1 : ℝ) • (Z s ω - Y_fb s ω)) 0 Y_fb ∧
        IsMildStochasticConv ℱ P β b ev (fun k ↦ b k) 1
          (fun s _ ↦ (if (s : ℝ) ≤ 1 then ContinuousLinearMap.id ℝ H else 0) -
            (if (s : ℝ) ≤ 1 then ContinuousLinearMap.id ℝ H else 0)) I_diff ∧
        (∀ᵐ ω ∂P, Z 1 ω - Y_fb 1 ω ≠ 0) ∧
        (∀ ω, Z 1 ω - Y_fb 1 ω =
          Real.exp (-1) • b.spectralSemigroupOp ev
            (isSpectralEmbedding_iff.mp hemb).1.nonneg_at 1 (b 0)) := by
  obtain ⟨H, inst1, inst2, inst3, instN, b, hemb⟩ := isSpectralEmbedding_dirichlet_l2
  obtain ⟨Ω, mΩ, hNontriv, P, ℱ, β, hβ⟩ := exists_isNormalCylindricalBrownian.{0} ℕ
  have _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have _ : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  let ev : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1) * Real.pi) ^ 2
  have hev := (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
  have htend := (isSpectralEmbedding_iff.mp hemb).1.tendsto_atTop
  have hprog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ (1 : ℝ).toNNReal
      (fun _ (_ : Ω) ↦ (ContinuousLinearMap.id ℝ H) (b j)) := fun _ _ _ ↦
    stronglyMeasurable_const
  have hsymm : ∀ (s : ℝ≥0) (_ : Ω), 0 < (s : ℝ) → (s : ℝ) ≤ 1 →
      IsSymmetricOnBasis b (fun k ↦ b k) (ContinuousLinearMap.id ℝ H) := by
    intro _ _ _ _; simp [isSymmetricOnBasis_iff]
  obtain ⟨I, _, hI_conv, _⟩ :=
    mildConvFactorization_of_isSpectralEmbedding hemb (p := 8) (by norm_num) hβ
      (α := 3 / 16) (lam := 0) (T := 1) (by norm_num) (by norm_num) le_rfl one_pos
      (Φ := fun _ _ ↦ ContinuousLinearMap.id ℝ H) (M_Φ := fun _ ↦ 1)
      hprog hsymm (fun _ ↦ zero_le_one) (integrable_const _)
      (Eventually.of_forall fun _ _ _ ↦ ContinuousLinearMap.norm_id_le)
  let mH : MeasurableSpace H := borel H
  have hBorel : BorelSpace H := ⟨rfl⟩
  let σ : ℝ → H → (H →L[ℝ] H) := fun t _ ↦ if t ≤ 1 then ContinuousLinearMap.id ℝ H else 0
  let Z : ℝ≥0 → Ω → H := fun t ω ↦ b.spectralSemigroupOp ev hev (t : ℝ) (b 0) + I t ω
  let Y_fb : ℝ≥0 → Ω → H := fun t ω ↦
    (1 - Real.exp (-(t : ℝ))) • b.spectralSemigroupOp ev hev (t : ℝ) (b 0) + I t ω
  have hsg_cont : Continuous (fun t : ℝ≥0 ↦ b.spectralSemigroupOp ev hev (t : ℝ) (b 0)) :=
    ((continuous_spectralSemigroupOp_joint b ev hev).comp
      (continuous_id.prodMk continuous_const)).comp NNReal.continuous_coe
  have hZ_sol : IsBurgersWeakMildSolution ℱ P β b ev hev (fun k ↦ b k) (1 / 2) 0 0 σ (b 0) Z :=
    isBurgersWeakMildSolution_iff.mpr ⟨hβ,
      fun t ↦ stronglyMeasurable_const.add ((isMildStochasticConv_iff.mp hI_conv).1 t),
      fun ω ↦ hsg_cont.add ((isMildStochasticConv_iff.mp hI_conv).2.1 ω),
      I, hI_conv, fun t ↦ ae_of_all _ fun ω ↦ by simp [Z, burgersConvOp_apply]⟩
  have hY_sol : IsFeedbackBurgersMildSolution ℱ P β b ev hev (fun k ↦ b k) (1 / 2) 0 0 σ
      (fun s ω ↦ (1 : ℝ) • (Z s ω - Y_fb s ω)) 0 Y_fb := by
    refine isFeedbackBurgersMildSolution_iff.mpr ⟨hβ,
      fun t ↦ (stronglyMeasurable_const.smul stronglyMeasurable_const).add
        ((isMildStochasticConv_iff.mp hI_conv).1 t),
      fun ω ↦ ((continuous_const.sub (Real.continuous_exp.comp
        (NNReal.continuous_coe.neg))).smul hsg_cont).add
        ((isMildStochasticConv_iff.mp hI_conv).2.1 ω),
      I, hI_conv, fun t ↦ ae_of_all _ fun ω ↦ ?_⟩
    have hdiff : ∀ s : ℝ≥0, Z s ω - Y_fb s ω =
        Real.exp (-(s : ℝ)) • b.spectralSemigroupOp ev hev (s : ℝ) (b 0) := fun s ↦ by
      dsimp only [Z, Y_fb]; rw [add_sub_add_right_eq_sub, sub_smul, one_smul, sub_sub_cancel]
    have hint_eq : (∫ s in Ioo (0 : ℝ) (t : ℝ), b.spectralSemigroupOp ev hev ((t : ℝ) - s)
        (Z s.toNNReal ω - Y_fb s.toNNReal ω)) =
        (1 - Real.exp (-(t : ℝ))) • b.spectralSemigroupOp ev hev (t : ℝ) (b 0) := by
      have hcongr : (∫ s in Ioo (0 : ℝ) (t : ℝ), b.spectralSemigroupOp ev hev ((t : ℝ) - s)
          (Z s.toNNReal ω - Y_fb s.toNNReal ω)) =
          ∫ s in Ioo (0 : ℝ) (t : ℝ),
            Real.exp (-s) • b.spectralSemigroupOp ev hev (t : ℝ) (b 0) :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [hdiff, Real.coe_toNNReal s hs.1.le, map_smul, ← ContinuousLinearMap.comp_apply,
            ← b.spectralSemigroupOp_add ev hev (sub_nonneg.mpr hs.2.le) hs.1.le, sub_add_cancel]
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) (t : ℝ),
          HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) * Real.exp (-s)) (Real.exp (-x)) x := fun x _ ↦ by
        exact (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul (-1)).congr_deriv
          (by ring)
      have hint_sc : (∫ s in Ioo (0 : ℝ) (t : ℝ), Real.exp (-s)) = 1 - Real.exp (-(t : ℝ)) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le t.coe_nonneg,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-s)).intervalIntegrable 0 (t : ℝ))]
        simp [sub_eq_add_neg, add_comm]
      rw [hcongr, integral_smul_const, hint_sc]
    simp only [Pi.zero_apply, map_zero, burgersConvOp_apply, zero_add, one_smul, smul_zero]
    rw [hint_eq, show (∫ _ in Ioo (0 : ℝ) (t : ℝ), if _ : _ < (t : ℝ) then (0 : H) else 0) = 0
      from by simp, add_zero]
  have hzero_lg : HasLinearGrowth 1 (0 : ℝ → H → H) := hasLinearGrowth_iff.mpr
    ⟨zero_lt_one, fun _ _ x ↦ by simp only [Pi.zero_apply, norm_zero]; positivity⟩
  obtain ⟨I_diff, hIdiff_conv, _, _⟩ := mildDifference_variationOfConstants hev htend
    (fun k ↦ b k) (ϑ := 1 / 2) (M_g := 1) (lam := 1) (by norm_num) zero_le_one
    measurable_const measurable_const measurable_const measurable_const
    hzero_lg hzero_lg hzero_lg hzero_lg hZ_sol hY_sol
  have hdiff1 : ∀ ω, Z 1 ω - Y_fb 1 ω = Real.exp (-1) • b.spectralSemigroupOp ev hev 1 (b 0) :=
    fun ω ↦ by
      dsimp only [Z, Y_fb]; rw [add_sub_add_right_eq_sub, sub_smul, one_smul, sub_sub_cancel]; simp
  have hne : ∀ᵐ ω ∂P, Z 1 ω - Y_fb 1 ω ≠ 0 := ae_of_all _ fun ω ↦ by
    rw [hdiff1 ω]
    intro heq
    have h0 := congrArg (⟪·, b 0⟫_ℝ) heq
    rw [b.spectralSemigroupOp_apply_basis, max_eq_left zero_le_one, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one 0,
      one_pow, mul_one, inner_zero_left] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact (Real.exp_pos _).ne' h1
    · exact (Real.exp_pos _).ne' h2
  exact ⟨H, inst1, inst2, inst3, mH, hBorel, instN, b, hemb, Ω, mΩ, hNontriv, ℱ, P, β,
    Z, Y_fb, I_diff, hZ_sol, hY_sol, hIdiff_conv, hne, hdiff1⟩

end PaperLib.ProbabilityTheory

end
