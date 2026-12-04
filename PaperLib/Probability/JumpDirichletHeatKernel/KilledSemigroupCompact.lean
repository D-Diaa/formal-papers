module

public import PaperLib.Probability.JumpDirichletHeatKernel.KilledKernelPositivity
public import PaperLib.Probability.JumpDirichletHeatKernel.SpectralEigenvalue
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Compactness of the Killed Heat Semigroup on Bounded Open Domains

Operator-theoretic foundations for the symmetric sub-Markov killed heat semigroup
$(P_t^D)_{t > 0}$ on $L^2(D)$ for any bounded open set $D \subseteq \mathbb{R}^d$ under
`ProbabilityTheory.IsIsotropicStableExitProcess`:

* Elementary top-eigenvector existence (`ProbabilityTheory.exists_top_eigenvector_of_isCompact_pos`)
  for positive compact symmetric operators on real Hilbert spaces.
* $L^2(D)$ norm/inner-product set-integral identities, continuous-vs-a.e. equality, and
  continuity of the killed integral operator on $D$.
* Construction and compactness (`ProbabilityTheory.exists_killedL2Semigroup`) of the symmetric
  positive contraction semigroup $P_t^D : L^2(D) \to L^2(D)$ via finite-rank step-kernel
  Hilbert–Schmidt approximation on compact exhaustions of $D$.
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace ProbabilityTheory

section PositiveCompactEigenvalue

/-- Every nonzero symmetric positive compact operator on a real Hilbert space attains its
operator norm at a unit eigenvector. -/
theorem exists_top_eigenvector_of_isCompact_pos
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} (hT_symm : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hT_pos : ∀ x : H, 0 ≤ ⟪x, T x⟫) (hT_comp : IsCompactOperator T) (hT_ne : T ≠ 0) :
    0 < ‖T‖ ∧ ∃ v : H, ‖v‖ = 1 ∧ T v = ‖T‖ • v := by
  set μ : ℝ := ‖T‖
  have hμ_pos : 0 < μ := norm_pos_iff.mpr hT_ne
  have hnorm_eq : μ = ⨆ x : H, |T.rayleighQuotient x| :=
    T.norm_eq_iSup_rayleighQuotient hT_symm
  have hray_nn : ∀ x : H, 0 ≤ T.rayleighQuotient x := fun x ↦ by
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
    exact div_nonneg (by rw [RCLike.re_to_real, real_inner_comm]; exact hT_pos x) (sq_nonneg _)
  have hseq : ∀ n : ℕ, ∃ u : H, ‖u‖ = 1 ∧ μ - μ / ((n : ℝ) + 2) ≤ ⟪T u, u⟫ := by
    intro n
    have hlt : μ - μ / ((n : ℝ) + 2) < ⨆ x : H, |T.rayleighQuotient x| := by
      rw [← hnorm_eq]; linarith [div_pos hμ_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup hlt
    rw [abs_of_nonneg (hray_nn x)] at hx
    have hray_pos : 0 < T.rayleighQuotient x := by
      have hfrac : μ / ((n : ℝ) + 2) < μ := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        nlinarith
      linarith
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0, ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        map_zero, inner_zero_left, map_zero, zero_div] at hray_pos
      exact lt_irrefl 0 hray_pos
    have hxn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn_pos.le), inv_mul_cancel₀ hxn_pos.ne']
    · have hinner : ⟪T (‖x‖⁻¹ • x), ‖x‖⁻¹ • x⟫ = T.rayleighQuotient x := by
        rw [map_smul, inner_smul_left, inner_smul_right,
          ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
          RCLike.re_to_real, conj_trivial]
        field_simp [hxn_pos.ne']
      linarith
  choose u hu_norm hu_ray using hseq
  have hdiff_tendsto : Tendsto (fun n : ℕ ↦ T (u n) - μ • u n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * μ ^ 2 / ε ^ 2)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    have hsq : ‖T (u n) - μ • u n‖ ^ 2 ≤ 2 * μ ^ 2 / ((n : ℝ) + 2) := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ_pos.le, hu_norm n, mul_one,
        inner_smul_right]
      have hTu_le : ‖T (u n)‖ ^ 2 ≤ μ ^ 2 := by
        have h1 : ‖T (u n)‖ ≤ μ := by simpa [hu_norm n] using T.le_opNorm (u n)
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2 : 2 * μ * (μ - ⟪T (u n), u n⟫) ≤ 2 * μ ^ 2 / ((n : ℝ) + 2) := by
        have h2a : μ - ⟪T (u n), u n⟫ ≤ μ / ((n : ℝ) + 2) := by linarith [hu_ray n]
        calc 2 * μ * (μ - ⟪T (u n), u n⟫)
            ≤ 2 * μ * (μ / ((n : ℝ) + 2)) := mul_le_mul_of_nonneg_left h2a (by positivity)
          _ = 2 * μ ^ 2 / ((n : ℝ) + 2) := by ring
      linarith
    have hlt_sq : ‖T (u n) - μ • u n‖ ^ 2 < ε ^ 2 := by
      refine hsq.trans_lt ?_
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have hN' : 2 * μ ^ 2 / ε ^ 2 < (n : ℝ) + 2 := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN'
      linarith
    nlinarith [norm_nonneg (T (u n) - μ • u n)]
  have hcomp_cl : IsCompact (closure (T '' Metric.closedBall 0 1)) :=
    hT_comp.isCompact_closure_image_closedBall 1
  have hmem : ∀ n : ℕ, T (u n) ∈ closure (T '' Metric.closedBall 0 1) := fun n ↦
    subset_closure ⟨u n, by simp [hu_norm n], rfl⟩
  obtain ⟨w, _, φ, hφ_mono, hTw⟩ := hcomp_cl.isSeqCompact hmem
  have hdiff_sub : Tendsto (fun k ↦ T (u (φ k)) - μ • u (φ k)) atTop (𝓝 0) :=
    hdiff_tendsto.comp hφ_mono.tendsto_atTop
  have hμu : Tendsto (fun k ↦ μ • u (φ k)) atTop (𝓝 w) := by
    have hsub := hTw.sub hdiff_sub
    simpa [sub_zero] using hsub
  have hu_lim : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 (μ⁻¹ • w)) := by
    have hsm := hμu.const_smul μ⁻¹
    simpa [smul_smul, inv_mul_cancel₀ hμ_pos.ne'] using hsm
  refine ⟨hμ_pos, μ⁻¹ • w, ?_, ?_⟩
  · have hnorm_lim := hu_lim.norm
    have hconst : (fun k ↦ ‖u (φ k)‖) = fun _ ↦ (1 : ℝ) := funext fun k ↦ hu_norm (φ k)
    rw [hconst] at hnorm_lim
    exact tendsto_nhds_unique hnorm_lim tendsto_const_nhds
  · have hTu_lim : Tendsto (fun k ↦ T (u (φ k))) atTop (𝓝 (T (μ⁻¹ • w))) :=
      (T.continuous.tendsto _).comp hu_lim
    have hEq : T (μ⁻¹ • w) = w := tendsto_nhds_unique hTu_lim hTw
    rw [hEq, smul_smul, mul_inv_cancel₀ hμ_pos.ne', one_smul]

end PositiveCompactEigenvalue

section KilledL2Semigroup

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
variable {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}

/-- Squared $L^2(D)$ norm expressed as a set integral over $D$. -/
lemma l2_norm_sq_eq_setIntegral {D : Set (EuclideanSpace ℝ (Fin d))}
    (f : Lp ℝ 2 (volume.restrict D)) :
    ‖f‖ ^ 2 = ∫ x in D, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [sq])

/-- Real $L^2(D)$ inner product expressed as a set integral over $D$. -/
lemma l2_inner_eq_setIntegral {D : Set (EuclideanSpace ℝ (Fin d))}
    (f g : Lp ℝ 2 (volume.restrict D)) :
    ⟪f, g⟫ = ∫ x in D, f x * g x := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_comm])

/-- Two functions continuous on an open set $D$ that agree a.e. on $D$ agree everywhere on $D$. -/
lemma eq_of_continuousOn_of_ae_eq {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (hae : f =ᵐ[volume.restrict D] g) : ∀ x ∈ D, f x = g x := by
  intro x hx
  by_contra hne
  have hpos : 0 < |f x - g x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hcont : ContinuousAt (fun y ↦ f y - g y) x :=
    (hf.sub hg).continuousAt (hD.mem_nhds hx)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hD x hx
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp hcont (|f x - g x| / 2) (half_pos hpos)
  let r := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hB_sub : Metric.ball x r ⊆ D := (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub
  have hmeas_pos : 0 < volume (Metric.ball x r) := Metric.measure_ball_pos volume x hr_pos
  have hnull : volume (Metric.ball x r) = 0 := by
    have hsub : Metric.ball x r ⊆ {y | f y ≠ g y} ∩ D := fun y hy ↦ by
      refine ⟨?_, hB_sub hy⟩
      have hd := hr₂ (Metric.ball_subset_ball (min_le_right _ _) hy)
      rw [Real.dist_eq] at hd
      intro heq
      rw [heq, sub_self, zero_sub, abs_neg] at hd
      linarith
    have hzero : volume ({y | f y ≠ g y} ∩ D) = 0 := by
      have h1 : volume.restrict D {y | f y ≠ g y} = 0 := by
        rw [Filter.EventuallyEq, ae_iff] at hae; exact hae
      rwa [Measure.restrict_apply' hD.measurableSet] at h1
    exact measure_mono_null hsub hzero
  exact hmeas_pos.ne' hnull

/-- A nonnegative integrable function on $D$ whose support intersects $D$ in positive measure
has strictly positive integral over $D$. -/
lemma setIntegral_pos_of_pos_on_pos_measure {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : MeasurableSet D) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_int : IntegrableOn f D volume) (hf_nn : ∀ x ∈ D, 0 ≤ f x)
    (hsupp : 0 < volume (Function.support f ∩ D)) :
    0 < ∫ x in D, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem hD hf_nn) hf_int]
  exact hsupp

/-- The killed heat integral operator maps $L^1(D)$ functions to functions continuous on $D$. -/
lemma continuousOn_killedOp
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_int : IntegrableOn f D volume) :
    ContinuousOn (fun x ↦ ∫ y in D, pD D t x y * f y) D := by
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  obtain ⟨M, hM_pos, hM_bd⟩ := hsys.exists_upperBound ht
  refine continuousOn_of_dominated (μ := volume.restrict D)
    (bound := fun y ↦ M * ‖f y‖) ?_ ?_ (hf_int.norm.const_mul M) ?_
  · intro x _
    have hm : Measurable (fun y ↦ pD D t x y) :=
      hk.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact hm.aestronglyMeasurable.mul hf_int.aestronglyMeasurable
  · intro x _
    refine ae_of_all _ fun y ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (hk.nonneg ht x y)]
    exact mul_le_mul_of_nonneg_right
      ((hsys.killedFamily.le_ambient hD_open ht x y).trans (hM_bd x y)) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem hD_open.measurableSet] with y hy
    have hcont : ContinuousOn (fun x ↦ pD D t x y) D :=
      (hsys.killedFamily.continuousOn_space hD_open ht).comp
        (continuousOn_id.prodMk continuousOn_const) (fun x hx ↦ ⟨hx, hy⟩)
    exact hcont.mul continuousOn_const

private lemma killedOp_sq_integral_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict D)) :
    IntegrableOn (fun x ↦ (∫ y in D, pD D t x y * f y) ^ 2) D volume ∧
      (∫ x in D, (∫ y in D, pD D t x y * f y) ^ 2) ≤ ∫ y in D, f y ^ 2 := by
  have hfin : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_bdd.measure_lt_top]⟩
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  obtain ⟨M, hM_pos, hM_bd⟩ := hsys.exists_upperBound ht
  have hf_int : IntegrableOn f D volume := hf.integrable one_le_two
  have hf2_int : IntegrableOn (fun y ↦ f y ^ 2) D volume :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hpt_sq : ∀ x : EuclideanSpace ℝ (Fin d),
      (∫ y in D, pD D t x y * f y) ^ 2 ≤ ∫ y in D, pD D t x y * f y ^ 2 := fun x ↦ by
    have hm_p : Measurable (fun y ↦ pD D t x y) :=
      hk.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hmem1 : MemLp (fun y ↦ Real.sqrt (pD D t x y)) 2 (volume.restrict D) := by
      refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.measurable.comp
        hm_p).aestronglyMeasurable).mpr ?_
      refine (hk.integrableOn ht x).congr (ae_of_all _ fun y ↦ ?_)
      exact (Real.sq_sqrt (hk.nonneg ht x y)).symm
    have hmem2 : MemLp (fun y ↦ Real.sqrt (pD D t x y) * f y) 2 (volume.restrict D) := by
      refine (memLp_two_iff_integrable_sq ((Real.continuous_sqrt.measurable.comp
        hm_p).aestronglyMeasurable.mul hf.aestronglyMeasurable)).mpr ?_
      refine (hf2_int.const_mul M).mono'
        (((Real.continuous_sqrt.measurable.comp hm_p).aestronglyMeasurable.mul
          hf.aestronglyMeasurable).pow 2) ?_
      refine ae_of_all _ fun y ↦ ?_
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (hk.nonneg ht x y)]
      exact mul_le_mul_of_nonneg_right
        ((hsys.killedFamily.le_ambient hD_open ht x y).trans (hM_bd x y)) (sq_nonneg _)
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem1 hmem2
    have h1 : (∫ y in D, Real.sqrt (pD D t x y) * (Real.sqrt (pD D t x y) * f y)) =
        ∫ y in D, pD D t x y * f y :=
      integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; rw [← mul_assoc, Real.mul_self_sqrt (hk.nonneg ht x y)])
    have h2 : (∫ y in D, Real.sqrt (pD D t x y) ^ 2) = survivalProb (pD D) D t x volume := by
      rw [survivalProb_apply]
      exact integral_congr_ae (ae_of_all _ fun y ↦ Real.sq_sqrt (hk.nonneg ht x y))
    have h3 : (∫ y in D, (Real.sqrt (pD D t x y) * f y) ^ 2) =
        ∫ y in D, pD D t x y * f y ^ 2 :=
      integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; rw [mul_pow, Real.sq_sqrt (hk.nonneg ht x y)])
    rw [h1, h2, h3] at hcs
    exact hcs.trans (mul_le_of_le_one_left
      (integral_nonneg fun y ↦ mul_nonneg (hk.nonneg ht x y) (sq_nonneg _))
      (hk.survivalProb_le_one ht x))
  have hprod_int : Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D t xy.1 xy.2 * f xy.2 ^ 2) ((volume.restrict D).prod (volume.restrict D)) := by
    have hmeas_prod : AEStronglyMeasurable
        (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          pD D t xy.1 xy.2 * f xy.2 ^ 2)
        ((volume.restrict D).prod (volume.restrict D)) :=
      ((hk.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
        ((hf.aestronglyMeasurable.pow 2).comp_snd)
    rw [integrable_prod_iff' hmeas_prod]
    refine ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
    · exact (hk.integrableOn ht y).congr (ae_of_all _ fun x ↦ hk.symm ht y x) |>.mul_const (f y ^ 2)
    · have hmeas_swap : AEStronglyMeasurable
          (fun yx : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ‖pD D t yx.2 yx.1 * f yx.1 ^ 2‖)
          ((volume.restrict D).prod (volume.restrict D)) :=
        (((hk.measurable.comp
          (measurable_const.prodMk measurable_swap)).aestronglyMeasurable).mul
          ((hf.aestronglyMeasurable.pow 2).comp_fst)).norm
      refine hf2_int.mono' hmeas_swap.integral_prod_right' (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hfn : (fun x ↦ ‖pD D t x y * f y ^ 2‖) = fun x ↦ pD D t y x * f y ^ 2 := by
        ext x
        rw [Real.norm_of_nonneg (mul_nonneg (hk.nonneg ht x y) (sq_nonneg _)), hk.symm ht x y]
      rw [hfn, integral_mul_const]
      exact mul_le_of_le_one_left (sq_nonneg _) (hk.survivalProb_le_one ht y)
  have hrhs_int : IntegrableOn (fun x ↦ ∫ y in D, pD D t x y * f y ^ 2) D volume :=
    hprod_int.integral_prod_left
  have hlhs_meas : AEStronglyMeasurable (fun x ↦ ∫ y in D, pD D t x y * f y)
      (volume.restrict D) := by
    have hpm : AEStronglyMeasurable
        (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ pD D t xy.1 xy.2 * f xy.2)
        ((volume.restrict D).prod (volume.restrict D)) :=
      ((hk.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
        hf.aestronglyMeasurable.comp_snd
    exact hpm.integral_prod_right'
  have hlhs_int : IntegrableOn (fun x ↦ (∫ y in D, pD D t x y * f y) ^ 2) D volume := by
    refine hrhs_int.mono' (hlhs_meas.pow 2) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt_sq x
  refine ⟨hlhs_int, ?_⟩
  calc ∫ x in D, (∫ y in D, pD D t x y * f y) ^ 2
      ≤ ∫ x in D, ∫ y in D, pD D t x y * f y ^ 2 :=
        setIntegral_mono_on hlhs_int hrhs_int hD_open.measurableSet fun x _ ↦ hpt_sq x
    _ = ∫ y in D, ∫ x in D, pD D t x y * f y ^ 2 := integral_integral_swap hprod_int
    _ = ∫ y in D, survivalProb (pD D) D t y volume * f y ^ 2 := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only; rw [integral_mul_const, survivalProb_apply]
        congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ hk.symm ht x y)
    _ ≤ ∫ y in D, f y ^ 2 := by
        refine setIntegral_mono_on ?_ hf2_int hD_open.measurableSet fun y _ ↦
          mul_le_of_le_one_left (sq_nonneg _) (hk.survivalProb_le_one ht y)
        refine (hprod_int.integral_prod_right).congr (ae_of_all _ fun y ↦ ?_)
        dsimp only; rw [integral_mul_const, survivalProb_apply]
        congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ hk.symm ht x y)

private lemma memLp_killedOp
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict D)) :
    MemLp (fun x ↦ ∫ y in D, pD D t x y * f y) 2 (volume.restrict D) := by
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  have hpm : AEStronglyMeasurable
      (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ pD D t xy.1 xy.2 * f xy.2)
      ((volume.restrict D).prod (volume.restrict D)) :=
    ((hk.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
      hf.aestronglyMeasurable.comp_snd
  exact (memLp_two_iff_integrable_sq hpm.integral_prod_right').mpr
    (killedOp_sq_integral_le hsys hD_open hD_bdd ht hf).1

private lemma killedOp_integrableOn_mul
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 (volume.restrict D)) (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun y ↦ pD D t x y * f y) D volume := by
  have hfin : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_bdd.measure_lt_top]⟩
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  obtain ⟨M, _, hM_bd⟩ := hsys.exists_upperBound ht
  have hf_int : IntegrableOn f D volume := (Lp.memLp f).integrable one_le_two
  have hm : Measurable (fun y ↦ pD D t x y) :=
    hk.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  refine (hf_int.norm.const_mul M).mono'
    (hm.aestronglyMeasurable.mul hf_int.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (hk.nonneg ht x y)]
  exact mul_le_mul_of_nonneg_right
    ((hsys.killedFamily.le_ambient hD_open ht x y).trans (hM_bd x y)) (norm_nonneg _)

private noncomputable def killedL2Fun
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 (volume.restrict D)) :
    Lp ℝ 2 (volume.restrict D) :=
  (memLp_killedOp hsys hD_open hD_bdd ht (Lp.memLp f)).toLp
    (fun x ↦ ∫ y in D, pD D t x y * f y)

private lemma coeFn_killedL2Fun
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 (volume.restrict D)) :
    (killedL2Fun hsys hD_open hD_bdd ht f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
      fun x ↦ ∫ y in D, pD D t x y * f y :=
  MemLp.coeFn_toLp (memLp_killedOp hsys hD_open hD_bdd ht (Lp.memLp f))

private lemma killedL2Fun_add
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t) (f g : Lp ℝ 2 (volume.restrict D)) :
    killedL2Fun hsys hD_open hD_bdd ht (f + g) =
      killedL2Fun hsys hD_open hD_bdd ht f + killedL2Fun hsys hD_open hD_bdd ht g := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_killedL2Fun hsys hD_open hD_bdd ht (f + g),
    Lp.coeFn_add (killedL2Fun hsys hD_open hD_bdd ht f) (killedL2Fun hsys hD_open hD_bdd ht g),
    coeFn_killedL2Fun hsys hD_open hD_bdd ht f,
    coeFn_killedL2Fun hsys hD_open hD_bdd ht g] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, Pi.add_apply, hx3, hx4,
    ← integral_add (killedOp_integrableOn_mul hsys hD_open hD_bdd ht f x)
      (killedOp_integrableOn_mul hsys hD_open hD_bdd ht g x)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g] with y hy
  rw [hy, Pi.add_apply, mul_add]

private lemma killedL2Fun_smul
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t) (c : ℝ) (f : Lp ℝ 2 (volume.restrict D)) :
    killedL2Fun hsys hD_open hD_bdd ht (c • f) = c • killedL2Fun hsys hD_open hD_bdd ht f := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_killedL2Fun hsys hD_open hD_bdd ht (c • f),
    Lp.coeFn_smul c (killedL2Fun hsys hD_open hD_bdd ht f),
    coeFn_killedL2Fun hsys hD_open hD_bdd ht f] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, hx3, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with y hy
  rw [hy, Pi.smul_apply, smul_eq_mul]; ring

private lemma norm_killedL2Fun_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 (volume.restrict D)) :
    ‖killedL2Fun hsys hD_open hD_bdd ht f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  have hsq : ‖killedL2Fun hsys hD_open hD_bdd ht f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [l2_norm_sq_eq_setIntegral, l2_norm_sq_eq_setIntegral]
    have heq : (∫ x in D, (killedL2Fun hsys hD_open hD_bdd ht f) x ^ 2) =
        ∫ x in D, (∫ y in D, pD D t x y * f y) ^ 2 :=
      integral_congr_ae ((coeFn_killedL2Fun hsys hD_open hD_bdd ht f).mono fun x hx ↦ by
        dsimp only; rw [hx])
    rw [heq]
    exact (killedOp_sq_integral_le hsys hD_open hD_bdd ht (Lp.memLp f)).2
  nlinarith [norm_nonneg f, norm_nonneg (killedL2Fun hsys hD_open hD_bdd ht f)]

private noncomputable def killedL2Op
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t) :
    Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D) :=
  LinearMap.mkContinuous
    { toFun := killedL2Fun hsys hD_open hD_bdd ht
      map_add' := killedL2Fun_add hsys hD_open hD_bdd ht
      map_smul' := killedL2Fun_smul hsys hD_open hD_bdd ht }
    1 (norm_killedL2Fun_le hsys hD_open hD_bdd ht)

private lemma coeFn_killedL2Op
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 (volume.restrict D)) :
    (killedL2Op hsys hD_open hD_bdd ht f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
      fun x ↦ ∫ y in D, pD D t x y * f y :=
  coeFn_killedL2Fun hsys hD_open hD_bdd ht f

private lemma norm_killedL2Op_le_one
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t) :
    ‖killedL2Op hsys hD_open hD_bdd ht‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma killedL2Op_isSymmetric
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t) :
    ((killedL2Op hsys hD_open hD_bdd ht :
        Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] Lp ℝ 2 (volume.restrict D))).IsSymmetric := by
  have hfin : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_bdd.measure_lt_top]⟩
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  obtain ⟨M, hM_pos, hM_bd⟩ := hsys.exists_upperBound ht
  intro f g
  rw [ContinuousLinearMap.coe_coe, l2_inner_eq_setIntegral, l2_inner_eq_setIntegral]
  have hL : (∫ x in D, (killedL2Op hsys hD_open hD_bdd ht f) x * g x) =
      ∫ x in D, ∫ y in D, pD D t x y * f y * g x := by
    refine (integral_congr_ae ((coeFn_killedL2Op hsys hD_open hD_bdd ht f).mono fun x hx ↦
      by rw [hx])).trans (integral_congr_ae (ae_of_all _ fun x ↦ (integral_mul_const _ _).symm))
  have hR : (∫ x in D, f x * (killedL2Op hsys hD_open hD_bdd ht g) x) =
      ∫ y in D, ∫ x in D, pD D t x y * f y * g x := by
    refine (integral_congr_ae ((coeFn_killedL2Op hsys hD_open hD_bdd ht g).mono fun y hy ↦
      by rw [hy])).trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hk.symm ht y x]; ring)
  rw [hL, hR]
  have hf_int : IntegrableOn f D volume := (Lp.memLp f).integrable one_le_two
  have hg_int : IntegrableOn g D volume := (Lp.memLp g).integrable one_le_two
  have hprod_int : Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D t xy.1 xy.2 * f xy.2 * g xy.1) ((volume.restrict D).prod (volume.restrict D)) := by
    have hmeas : AEStronglyMeasurable
        (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          pD D t xy.1 xy.2 * f xy.2 * g xy.1)
        ((volume.restrict D).prod (volume.restrict D)) :=
      (((hk.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
        (Lp.memLp f).aestronglyMeasurable.comp_snd).mul
        (Lp.memLp g).aestronglyMeasurable.comp_fst
    have hdom : Integrable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        M * ‖g xy.1‖ * ‖f xy.2‖) ((volume.restrict D).prod (volume.restrict D)) :=
      (hg_int.norm.const_mul M).mul_prod hf_int.norm
    refine hdom.mono' hmeas (ae_of_all _ fun xy ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hk.nonneg ht xy.1 xy.2)]
    have h1 := (hsys.killedFamily.le_ambient hD_open ht xy.1 xy.2).trans (hM_bd xy.1 xy.2)
    have h2 : pD D t xy.1 xy.2 * ‖f xy.2‖ * ‖g xy.1‖ = pD D t xy.1 xy.2 * ‖g xy.1‖ * ‖f xy.2‖ :=
      by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_nonneg _)
  exact integral_integral_swap hprod_int

private lemma killedL2Op_comp
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (killedL2Op hsys hD_open hD_bdd hs).comp (killedL2Op hsys hD_open hD_bdd ht) =
      killedL2Op hsys hD_open hD_bdd (add_pos hs ht) := by
  have hfin : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_bdd.measure_lt_top]⟩
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  obtain ⟨Ms, hMs_pos, hMs_bd⟩ := hsys.exists_upperBound hs
  obtain ⟨Mt, hMt_pos, hMt_bd⟩ := hsys.exists_upperBound ht
  apply ContinuousLinearMap.ext
  intro f
  rw [ContinuousLinearMap.comp_apply, Lp.ext_iff]
  filter_upwards [coeFn_killedL2Op hsys hD_open hD_bdd hs _,
    coeFn_killedL2Op hsys hD_open hD_bdd (add_pos hs ht) f] with x hx1 hx2
  rw [hx1, hx2]
  have hf_int : IntegrableOn f D volume := (Lp.memLp f).integrable one_le_two
  have h1 : (∫ z in D, pD D s x z * (killedL2Op hsys hD_open hD_bdd ht f) z) =
      ∫ z in D, ∫ y in D, pD D s x z * (pD D t z y * f y) := by
    refine (integral_congr_ae ((coeFn_killedL2Op hsys hD_open hD_bdd ht f).mono fun z hz ↦
      by rw [hz])).trans (integral_congr_ae (ae_of_all _ fun z ↦ (integral_const_mul _ _).symm))
  have hprod_int : Integrable (fun zy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D s x zy.1 * (pD D t zy.1 zy.2 * f zy.2))
      ((volume.restrict D).prod (volume.restrict D)) := by
    have hmeas : AEStronglyMeasurable
        (fun zy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          pD D s x zy.1 * (pD D t zy.1 zy.2 * f zy.2))
        ((volume.restrict D).prod (volume.restrict D)) :=
      ((hk.measurable.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_fst))).aestronglyMeasurable).mul
        (((hk.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
          (Lp.memLp f).aestronglyMeasurable.comp_snd)
    have hdom : Integrable (fun zy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (Ms * Mt) * ‖f zy.2‖) ((volume.restrict D).prod (volume.restrict D)) :=
      (integrableOn_const (C := Ms * Mt) hD_bdd.measure_lt_top.ne).mul_prod hf_int.norm
    refine hdom.mono' hmeas (ae_of_all _ fun zy ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hk.nonneg hs x zy.1),
      Real.norm_of_nonneg (hk.nonneg ht zy.1 zy.2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul ((hsys.killedFamily.le_ambient hD_open hs x zy.1).trans (hMs_bd x zy.1))
        ((hsys.killedFamily.le_ambient hD_open ht zy.1 zy.2).trans (hMt_bd zy.1 zy.2))
        (hk.nonneg ht zy.1 zy.2) hMs_pos.le) (norm_nonneg _)
  rw [h1, integral_integral_swap hprod_int]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hfn : (fun z ↦ pD D s x z * (pD D t z y * f y)) =
      fun z ↦ (pD D s x z * pD D t z y) * f y := by ext z; ring
  dsimp only
  rw [hfn, integral_mul_const, hk.chapmanKolmogorov hs ht x y]

private lemma killedL2Op_inner_nonneg
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 (volume.restrict D)) :
    0 ≤ ⟪f, killedL2Op hsys hD_open hD_bdd ht f⟫ := by
  have hcomp := killedL2Op_comp hsys hD_open hD_bdd (half_pos ht) (half_pos ht)
  have hadd : t / 2 + t / 2 = t := add_halves t
  have heq : killedL2Op hsys hD_open hD_bdd ht f =
      killedL2Op hsys hD_open hD_bdd (half_pos ht)
        (killedL2Op hsys hD_open hD_bdd (half_pos ht) f) := by
    have := congrFun (congrArg DFunLike.coe hcomp) f
    simpa [hadd] using this.symm
  rw [heq, ← (killedL2Op_isSymmetric hsys hD_open hD_bdd (half_pos ht)).apply_clm]
  exact real_inner_self_nonneg

/-- Every bounded subset of a nontrivial Euclidean space has nonempty complement. -/
lemma compl_nonempty_of_isBounded_euclidean {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_bdd : Bornology.IsBounded D) : Dᶜ.Nonempty := by
  obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let z : EuclideanSpace ℝ (Fin d) := (max R 0 + 1) • EuclideanSpace.single ⟨0, hd⟩ 1
  refine ⟨z, fun hz ↦ ?_⟩
  have hnorm_le : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
  have hnorm_eq : ‖z‖ = max R 0 + 1 := by
    simp [z, norm_smul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ max R 0 + 1)]
  linarith [le_max_left R 0]

private lemma killedL2Op_step_op_exists
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_bdd : Bornology.IsBounded D)
    {N : ℕ} (A : Fin N → Set (EuclideanSpace ℝ (Fin d))) (hA_meas : ∀ i, MeasurableSet (A i))
    (c : Fin N → Fin N → ℝ) :
    ∃ F : Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D),
      IsCompactOperator F ∧
      ∀ f : Lp ℝ 2 (volume.restrict D),
        (F f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
          fun x ↦ ∫ y in D,
            (∑ i : Fin N, ∑ j : Fin N, c i j *
              (A i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
              (A j).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y) * f y := by
  have hfin : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_bdd.measure_lt_top]⟩
  have hind_memLp : ∀ i : Fin N, MemLp ((A i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ))
      2 (volume.restrict D) := fun i ↦ by
    refine (memLp_two_iff_integrable_sq
      (measurable_const.indicator (hA_meas i)).aestronglyMeasurable).mpr ?_
    refine (integrableOn_const (C := (1 : ℝ)) hD_bdd.measure_lt_top.ne).mono'
      ((measurable_const.indicator (hA_meas i)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ A i
    · simp only [indicator_of_mem hx]; change ‖(1 : ℝ) ^ 2‖ ≤ 1; norm_num
    · simp only [indicator_of_notMem hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        norm_zero, zero_le_one]
  let eInd : Fin N → Lp ℝ 2 (volume.restrict D) :=
    fun i ↦ (hind_memLp i).toLp ((A i).indicator 1)
  let rank1 : Fin N → Fin N →
      Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D) := fun i j ↦
    c i j • (innerSL ℝ (eInd j)).smulRight (eInd i)
  let F : Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D) :=
    ∑ i : Fin N, ∑ j : Fin N, rank1 i j
  have hF_comp : IsCompactOperator F := by
    have hrank1 : ∀ i j, IsCompactOperator (rank1 i j) := fun i j ↦ by
      have hcomp_inner : IsCompactOperator (innerSL ℝ (eInd j)) :=
        isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (eInd j))
      have hsmul : (innerSL ℝ (eInd j)).smulRight (eInd i) =
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (eInd i)).comp (innerSL ℝ (eInd j)) := by
        ext f; simp
      have h1 : IsCompactOperator ((innerSL ℝ (eInd j)).smulRight (eInd i)) := by
        rw [hsmul]
        exact hcomp_inner.clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (eInd i))
      exact h1.smul (c i j)
    have hsum_comp : ∀ (s : Finset (Fin N)) (g : Fin N →
        Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D)),
        (∀ i ∈ s, IsCompactOperator (g i)) → IsCompactOperator (⇑(∑ i ∈ s, g i)) := by
      intro s g hg
      classical
      induction s using Finset.induction_on with
      | empty => simpa using isCompactOperator_zero
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have hcoe : (⇑(g a + ∑ x ∈ s, g x)) = ⇑(g a) + ⇑(∑ x ∈ s, g x) := by ext f; rfl
          rw [hcoe]
          exact (hg a (Finset.mem_insert_self a s)).add
            (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    exact hsum_comp Finset.univ (fun i ↦ ∑ j : Fin N, rank1 i j) fun i _ ↦
      hsum_comp Finset.univ (rank1 i) fun j _ ↦ hrank1 i j
  refine ⟨F, hF_comp, fun f ↦ ?_⟩
  have hinner_eq : ∀ j : Fin N, ⟪eInd j, f⟫ =
      ∫ y in D, (A j).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y * f y := fun j ↦ by
    rw [l2_inner_eq_setIntegral]
    exact integral_congr_ae ((MemLp.coeFn_toLp (hind_memLp j)).mono fun y hy ↦ by
      dsimp only; rw [hy])
  have hsum_coe : ∀ (s : Finset (Fin N)) (g : Fin N → Lp ℝ 2 (volume.restrict D)),
      ((∑ i ∈ s, g i : Lp ℝ 2 (volume.restrict D)) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict D] fun x ↦ ∑ i ∈ s, (g i) x := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict D)] with x hx
        simpa using hx
    | @insert a s ha ih =>
        filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x hx1 hx2
        simp only [Finset.sum_insert ha] at hx1 ⊢
        rw [hx1, Pi.add_apply, hx2]
  have hf_int : IntegrableOn f D volume := (Lp.memLp f).integrable one_le_two
  have hterm_int : ∀ i j x, IntegrableOn (fun y ↦ c i j *
      (A i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
      (A j).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y * f y) D volume := fun i j x ↦ by
    have hfn : (fun y ↦ c i j *
        (A i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
        (A j).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y * f y) =
        (A j).indicator (fun y ↦ (c i j *
          (A i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x) * f y) := by
      ext y; by_cases hy : y ∈ A j <;> simp [hy, mul_assoc]
    rw [hfn]
    exact (hf_int.const_mul _).indicator (hA_meas j)
  have hAe_all : ∀ᵐ x ∂(volume.restrict D), ∀ i : Fin N,
      (eInd i) x = (A i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x :=
    ae_all_iff.mpr fun i ↦ MemLp.coeFn_toLp (hind_memLp i)
  have hsum1 := hsum_coe Finset.univ (fun i ↦ (∑ j : Fin N, rank1 i j) f)
  have hsum2 : ∀ᵐ x ∂(volume.restrict D), ∀ i : Fin N,
      ((∑ j : Fin N, rank1 i j) f) x = ∑ j : Fin N, (rank1 i j f) x := by
    rw [ae_all_iff]
    intro i
    have h1 : (∑ j : Fin N, rank1 i j) f = ∑ j : Fin N, rank1 i j f := by
      simp only [FunLike.coe_sum, Finset.sum_apply]
    rw [h1]
    exact hsum_coe Finset.univ (fun j ↦ rank1 i j f)
  have hterm_ae : ∀ᵐ x ∂(volume.restrict D), ∀ i j : Fin N,
      (rank1 i j f) x = (c i j * ⟪eInd j, f⟫) * (eInd i) x := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    have heq : rank1 i j f = (c i j * ⟪eInd j, f⟫) • eInd i := by
      simp [rank1, mul_smul]
    rw [heq]
    filter_upwards [Lp.coeFn_smul (c i j * ⟪eInd j, f⟫) (eInd i)] with x hx
    simpa [smul_eq_mul] using hx
  have hF_app : F f = ∑ i : Fin N, (∑ j : Fin N, rank1 i j) f := by
    simp only [F, FunLike.coe_sum, Finset.sum_apply]
  rw [hF_app]
  filter_upwards [hsum1, hsum2, hterm_ae, hAe_all] with x hx1 hx2 hx3 hx4
  rw [hx1]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx2 i, integral_finsetSum _ fun j _ ↦ hterm_int i j x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hx3 i j, hx4 i, hinner_eq j]
  have hfn : (fun y ↦ c i j *
      (A i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
      (A j).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y * f y) =
      fun y ↦ (c i j * (A i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x) *
        ((A j).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y * f y) := by ext y; ring
  rw [hfn, integral_const_mul]; ring

private lemma killedL2Op_opNorm_sub_le
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t) {M ε : ℝ} (hM_pos : 0 < M) (hε : 0 < ε)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K)
    (hK_diff_le : volume.real (D \ K) ≤ ε ^ 2 / (4 * M ^ 2 * (volume.real D + 1)))
    (F : Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D))
    (kF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hkF_meas : Measurable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      kF xy.1 xy.2))
    (hF_apply : ∀ f : Lp ℝ 2 (volume.restrict D),
      (F f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
        fun x ↦ ∫ y in D, kF x y * f y)
    (hterm_kF : ∀ (f : Lp ℝ 2 (volume.restrict D)) (x : EuclideanSpace ℝ (Fin d)),
      IntegrableOn (fun y ↦ kF x y * f y) D volume)
    (hHS_le : ∀ x ∈ D, IntegrableOn (fun y ↦ (pD D t x y - kF x y) ^ 2) D volume ∧
      (∫ y in D, (pD D t x y - kF x y) ^ 2) ≤
        (ε / (2 * (volume.real D + 1))) ^ 2 * volume.real D +
          M ^ 2 * (volume.real D *
            (D \ K).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x + volume.real (D \ K))) :
    ‖killedL2Op hsys hD_open hD_bdd ht - F‖ ≤ ε := by
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  let V : ℝ := volume.real D
  have hV_nn : 0 ≤ V := measureReal_nonneg
  let indDK : EuclideanSpace ℝ (Fin d) → ℝ :=
    (D \ K).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)
  have hDK_meas : MeasurableSet (D \ K) :=
    hD_open.measurableSet.diff hK_comp.isClosed.measurableSet
  have h1_int : ∀ c : ℝ, IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) D volume :=
    fun c ↦ integrableOn_const hD_bdd.measure_lt_top.ne
  have hDK_ind_int : IntegrableOn indDK D volume :=
    (h1_int 1).indicator hDK_meas
  have hDK_int_eq : (∫ y in D, indDK y) = volume.real (D \ K) := by
    simp only [indDK, setIntegral_indicator hDK_meas, inter_eq_right.mpr sdiff_subset,
      setIntegral_const, smul_eq_mul, Pi.one_apply, mul_one]
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun f ↦ ?_
  have hdiff_ae : ((killedL2Op hsys hD_open hD_bdd ht - F) f :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
      fun x ↦ ∫ y in D, (pD D t x y - kF x y) * f y := by
    filter_upwards [Lp.coeFn_sub (killedL2Op hsys hD_open hD_bdd ht f) (F f),
      coeFn_killedL2Op hsys hD_open hD_bdd ht f, hF_apply f] with x hx1 hx2 hx3
    rw [sub_apply, hx1, Pi.sub_apply, hx2, hx3,
      ← integral_sub (killedOp_integrableOn_mul hsys hD_open hD_bdd ht f x) (hterm_kF f x)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  have hsq_eq : (∫ x in D, ((killedL2Op hsys hD_open hD_bdd ht - F) f) x ^ 2) =
      ∫ x in D, (∫ y in D, (pD D t x y - kF x y) * f y) ^ 2 :=
    integral_congr_ae (hdiff_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hpt : ∀ x ∈ D, (∫ y in D, (pD D t x y - kF x y) * f y) ^ 2 ≤
      ((ε / (2 * (V + 1))) ^ 2 * V +
        M ^ 2 * (V * indDK x + volume.real (D \ K))) * ‖f‖ ^ 2 := fun x hx ↦ by
    have hm : Measurable (fun y ↦ pD D t x y - kF x y) :=
      (hk.measurable.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))).sub
        (hkF_meas.comp (measurable_const.prodMk measurable_id))
    have hmem_k : MemLp (fun y ↦ pD D t x y - kF x y) 2 (volume.restrict D) :=
      (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (hHS_le x hx).1
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem_k (Lp.memLp f)
    rw [← l2_norm_sq_eq_setIntegral] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (hHS_le x hx).2 (sq_nonneg _))
  have hint_L : IntegrableOn (fun x ↦ (∫ y in D, (pD D t x y - kF x y) * f y) ^ 2) D volume := by
    have hmem := Lp.memLp ((killedL2Op hsys hD_open hD_bdd ht - F) f)
    have hsq_m := (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
    exact hsq_m.congr (hdiff_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hint_ind_mul : IntegrableOn (fun x ↦ V * indDK x) D volume :=
    hDK_ind_int.const_mul V
  have hint_inner : IntegrableOn (fun x ↦ V * indDK x + volume.real (D \ K)) D volume :=
    hint_ind_mul.add (h1_int _)
  have hint_mid : IntegrableOn (fun x ↦ M ^ 2 * (V * indDK x + volume.real (D \ K))) D volume :=
    hint_inner.const_mul _
  have hint_sum : IntegrableOn (fun x ↦ (ε / (2 * (V + 1))) ^ 2 * V +
      M ^ 2 * (V * indDK x + volume.real (D \ K))) D volume :=
    (h1_int _).add hint_mid
  have hint_R : IntegrableOn (fun x ↦ ((ε / (2 * (V + 1))) ^ 2 * V +
      M ^ 2 * (V * indDK x + volume.real (D \ K))) * ‖f‖ ^ 2) D volume :=
    hint_sum.mul_const _
  have hsq_le : ‖(killedL2Op hsys hD_open hD_bdd ht - F) f‖ ^ 2 ≤ (ε * ‖f‖) ^ 2 := by
    rw [l2_norm_sq_eq_setIntegral, hsq_eq]
    calc ∫ x in D, (∫ y in D, (pD D t x y - kF x y) * f y) ^ 2
        ≤ ∫ x in D, ((ε / (2 * (V + 1))) ^ 2 * V +
            M ^ 2 * (V * indDK x + volume.real (D \ K))) * ‖f‖ ^ 2 :=
          setIntegral_mono_on hint_L hint_R hD_open.measurableSet hpt
      _ = ((ε / (2 * (V + 1))) ^ 2 * V ^ 2 +
            2 * M ^ 2 * V * volume.real (D \ K)) * ‖f‖ ^ 2 := by
          rw [integral_mul_const, integral_add (h1_int _) hint_mid, setIntegral_const,
            integral_const_mul, integral_add hint_ind_mul (h1_int _), integral_const_mul,
            hDK_int_eq, setIntegral_const]
          simp only [smul_eq_mul, V]; ring
      _ ≤ (ε * ‖f‖) ^ 2 := by
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hV_le : V / (V + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          have hterm1 : (ε / (2 * (V + 1))) ^ 2 * V ^ 2 ≤ ε ^ 2 / 4 := by
            have hsqV : (V / (V + 1)) ^ 2 ≤ 1 := by
              nlinarith [div_nonneg hV_nn (by positivity : (0 : ℝ) < V + 1).le]
            have heq : (ε / (2 * (V + 1))) ^ 2 * V ^ 2 = (ε ^ 2 / 4) * (V / (V + 1)) ^ 2 := by
              field_simp; ring
            rw [heq]; exact mul_le_of_le_one_right (by positivity) hsqV
          have hterm2 : 2 * M ^ 2 * V * volume.real (D \ K) ≤ ε ^ 2 / 2 := by
            have hmul := mul_le_mul_of_nonneg_left hK_diff_le
              (by positivity : (0 : ℝ) ≤ 2 * M ^ 2 * V)
            have hle : 2 * M ^ 2 * V * (ε ^ 2 / (4 * M ^ 2 * (V + 1))) ≤ ε ^ 2 / 2 := by
              have heq : 2 * M ^ 2 * V * (ε ^ 2 / (4 * M ^ 2 * (V + 1))) =
                  (ε ^ 2 / 2) * (V / (V + 1)) := by
                have hM0 : M ≠ 0 := hM_pos.ne'
                have hV1 : V + 1 ≠ 0 := by positivity
                field_simp [hM0, hV1]; ring
              rw [heq]; exact mul_le_of_le_one_right (by positivity) hV_le
            exact hmul.trans hle
          linarith [sq_nonneg ε]
  nlinarith [norm_nonneg ((killedL2Op hsys hD_open hD_bdd ht - F) f),
    mul_nonneg hε.le (norm_nonneg f)]

private lemma killedL2Op_approx_compact
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t) {M : ℝ} (hM_pos : 0 < M) (hM_bd : ∀ x y, p t x y ≤ M)
    {ε : ℝ} (hε : 0 < ε) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_sub_D : K ⊆ D) (hK_comp : IsCompact K)
    (hK_diff_le : volume.real (D \ K) ≤ ε ^ 2 / (4 * M ^ 2 * (volume.real D + 1))) :
    ∃ F : Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D),
      IsCompactOperator F ∧ ‖killedL2Op hsys hD_open hD_bdd ht - F‖ ≤ ε := by
  have hfin : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_bdd.measure_lt_top]⟩
  have hk := hsys.killedFamily.isSymmetricSubMarkovDensity hD_open
  let V : ℝ := volume.real D
  have huc : UniformContinuousOn (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D t xy.1 xy.2) (K ×ˢ K) :=
    (hK_comp.prod hK_comp).uniformContinuousOn_of_continuous
      ((hsys.killedFamily.continuousOn_space hD_open ht).mono (Set.prod_mono hK_sub_D hK_sub_D))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * (V + 1))) (by positivity)
  obtain ⟨t_fin, ht_sub, ht_cov⟩ := hK_comp.elim_nhds_subcover (fun z ↦ Metric.ball z (δ / 2))
    (fun z _ ↦ Metric.ball_mem_nhds z (half_pos hδ_pos))
  let N : ℕ := t_fin.card
  let eFin : Fin N ≃ t_fin := t_fin.equivFin.symm
  let zPt : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ (eFin i).1
  have hz_mem : ∀ i : Fin N, zPt i ∈ K := fun i ↦ ht_sub (eFin i).1 (eFin i).2
  let A : Fin N → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦
    (K ∩ Metric.ball (zPt i) (δ / 2)) \ ⋃ (j : Fin N) (_ : j < i), Metric.ball (zPt j) (δ / 2)
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    (hK_comp.isClosed.measurableSet.inter measurableSet_ball).diff
      (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_ball)
  have hA_sub_K : ∀ i, A i ⊆ K := fun i _ hx ↦ hx.1.1
  have hA_sub_ball : ∀ i, A i ⊆ Metric.ball (zPt i) (δ / 2) := fun i _ hx ↦ hx.1.2
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hlt, hxi.1.2⟩⟩)
    · exact hxi.2 (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hgt, hxj.1.2⟩⟩)
  have hA_union : (⋃ i : Fin N, A i) = K := by
    refine subset_antisymm (iUnion_subset hA_sub_K) fun x hxK ↦ ?_
    have hex : ∃ i : Fin N, x ∈ Metric.ball (zPt i) (δ / 2) := by
      obtain ⟨z, hz_mem_t, hxz⟩ := mem_iUnion₂.mp (ht_cov hxK)
      refine ⟨eFin.symm ⟨z, hz_mem_t⟩, ?_⟩
      simpa [zPt] using hxz
    classical
    let P : ℕ → Prop := fun k ↦ ∃ hk : k < N, x ∈ Metric.ball (zPt ⟨k, hk⟩) (δ / 2)
    have hP : ∃ k, P k := by rcases hex with ⟨⟨k, hk⟩, h⟩; exact ⟨k, hk, h⟩
    let k₀ := Nat.find hP
    obtain ⟨hk₀, hball₀⟩ := Nat.find_spec hP
    refine mem_iUnion.mpr ⟨⟨k₀, hk₀⟩, ⟨hxK, hball₀⟩, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro j hj hxj
    exact Nat.find_min hP hj ⟨j.2, hxj⟩
  let c : Fin N → Fin N → ℝ := fun i j ↦ pD D t (zPt i) (zPt j)
  obtain ⟨F, hF_comp, hF_apply⟩ := killedL2Op_step_op_exists hD_bdd A hA_meas c
  let kF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x y ↦
    ∑ i : Fin N, ∑ j : Fin N, c i j *
      (A i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
      (A j).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y
  have hkF_err_K : ∀ x ∈ K, ∀ y ∈ K, |pD D t x y - kF x y| ≤ ε / (2 * (V + 1)) := by
    intro x hx y hy
    rw [← hA_union] at hx hy
    obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp hx
    obtain ⟨j₀, hyj₀⟩ := mem_iUnion.mp hy
    have hkF_val : kF x y = c i₀ j₀ := by
      dsimp only [kF]
      rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀]
      · simp [hxi₀, hyj₀]
      · intro j _ hjne
        have hnot : y ∉ A j := Set.disjoint_left.mp (hA_disj hjne.symm) hyj₀
        simp [hnot]
      · intro h; exact (h (Finset.mem_univ j₀)).elim
      · intro i _ hine
        have hnot : x ∉ A i := Set.disjoint_left.mp (hA_disj hine.symm) hxi₀
        simp [hnot]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    rw [hkF_val, ← Real.dist_eq]
    have hdist : dist (x, y) (zPt i₀, zPt j₀) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨(Metric.mem_ball.mp (hA_sub_ball i₀ hxi₀)).trans (half_lt_self hδ_pos),
        (Metric.mem_ball.mp (hA_sub_ball j₀ hyj₀)).trans (half_lt_self hδ_pos)⟩
    exact (hδ (x, y) ⟨hA_sub_K i₀ hxi₀, hA_sub_K j₀ hyj₀⟩
      (zPt i₀, zPt j₀) ⟨hz_mem i₀, hz_mem j₀⟩ hdist).le
  have hkF_zero_out : ∀ x y, (x ∉ K ∨ y ∉ K) → kF x y = 0 := by
    intro x y hxy
    dsimp only [kF]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rcases hxy with hx | hy
    · have hnot : x ∉ A i := fun h ↦ hx (hA_sub_K i h)
      simp [hnot]
    · have hnot : y ∉ A j := fun h ↦ hy (hA_sub_K j h)
      simp [hnot]
  let indDK : EuclideanSpace ℝ (Fin d) → ℝ :=
    (D \ K).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)
  have hDK_meas : MeasurableSet (D \ K) :=
    hD_open.measurableSet.diff hK_comp.isClosed.measurableSet
  have h1_int : ∀ a : ℝ, IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ a) D volume :=
    fun a ↦ integrableOn_const hD_bdd.measure_lt_top.ne
  have hDK_ind_int : IntegrableOn indDK D volume := (h1_int 1).indicator hDK_meas
  have hDK_int_eq : (∫ y in D, indDK y) = volume.real (D \ K) := by
    simp only [indDK, setIntegral_indicator hDK_meas, inter_eq_right.mpr sdiff_subset,
      setIntegral_const, smul_eq_mul, Pi.one_apply, mul_one]
  have hdiff_bound : ∀ x ∈ D, ∀ y ∈ D, (pD D t x y - kF x y) ^ 2 ≤
      (ε / (2 * (V + 1))) ^ 2 + M ^ 2 * (indDK x + indDK y) := by
    intro x hx y hy
    by_cases hxK : x ∈ K
    · by_cases hyK : y ∈ K
      · have h2 : (pD D t x y - kF x y) ^ 2 ≤ (ε / (2 * (V + 1))) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hkF_err_K x hxK y hyK) 2
        have hnn : 0 ≤ M ^ 2 * (indDK x + indDK y) := by simp [indDK, hxK, hyK]
        linarith
      · rw [hkF_zero_out x y (Or.inr hyK), sub_zero]
        have hle : pD D t x y ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (hk.nonneg ht x y)
            ((hsys.killedFamily.le_ambient hD_open ht x y).trans (hM_bd x y)) 2
        have hyDK : y ∈ D \ K := ⟨hy, hyK⟩
        have hnotx : x ∉ D \ K := fun h ↦ h.2 hxK
        simp only [indDK, indicator_of_mem hyDK, indicator_of_notMem hnotx, Pi.one_apply, zero_add,
          mul_one]
        linarith [sq_nonneg (ε / (2 * (V + 1)))]
    · rw [hkF_zero_out x y (Or.inl hxK), sub_zero]
      have hle : pD D t x y ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (hk.nonneg ht x y)
          ((hsys.killedFamily.le_ambient hD_open ht x y).trans (hM_bd x y)) 2
      have hxDK : x ∈ D \ K := ⟨hx, hxK⟩
      have hnn : 0 ≤ indDK y := by by_cases hyDK : y ∈ D \ K <;> simp [indDK, hyDK]
      simp only [indDK, indicator_of_mem hxDK, Pi.one_apply]
      nlinarith [sq_nonneg (ε / (2 * (V + 1)))]
  have hkF_meas : Measurable (fun xy : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      kF xy.1 xy.2) := by
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    exact (measurable_const.mul ((measurable_const.indicator (hA_meas i)).comp
      measurable_fst)).mul ((measurable_const.indicator (hA_meas j)).comp measurable_snd)
  have hadd_int : ∀ x, IntegrableOn (fun y ↦ indDK x + indDK y) D volume := fun x ↦
    (h1_int (indDK x)).add hDK_ind_int
  have hmul_int : ∀ x, IntegrableOn (fun y ↦ M ^ 2 * (indDK x + indDK y)) D volume := fun x ↦
    (hadd_int x).const_mul _
  have hRHS_int : ∀ x, IntegrableOn (fun y ↦ (ε / (2 * (V + 1))) ^ 2 +
      M ^ 2 * (indDK x + indDK y)) D volume := fun x ↦
    (h1_int _).add (hmul_int x)
  have hRHS_eval : ∀ x, ∫ y in D, ((ε / (2 * (V + 1))) ^ 2 + M ^ 2 * (indDK x + indDK y)) =
      (ε / (2 * (V + 1))) ^ 2 * V + M ^ 2 * (V * indDK x + volume.real (D \ K)) := fun x ↦ by
    rw [integral_add (h1_int _) (hmul_int x), integral_const_mul,
      integral_add (h1_int _) hDK_ind_int, setIntegral_const, setIntegral_const, hDK_int_eq]
    simp only [smul_eq_mul, V]; ring
  have hHS_le : ∀ x ∈ D, IntegrableOn (fun y ↦ (pD D t x y - kF x y) ^ 2) D volume ∧
      (∫ y in D, (pD D t x y - kF x y) ^ 2) ≤
        (ε / (2 * (V + 1))) ^ 2 * V +
          M ^ 2 * (V * indDK x + volume.real (D \ K)) := fun x hx ↦ by
    have hm : Measurable (fun y ↦ (pD D t x y - kF x y) ^ 2) :=
      ((hk.measurable.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))).sub
        (hkF_meas.comp (measurable_const.prodMk measurable_id))).pow_const 2
    have hint : IntegrableOn (fun y ↦ (pD D t x y - kF x y) ^ 2) D volume := by
      refine (hRHS_int x).mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hD_open.measurableSet] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hdiff_bound x hx y hy
    refine ⟨hint, ?_⟩
    rw [← hRHS_eval x]
    exact setIntegral_mono_on hint (hRHS_int x) hD_open.measurableSet fun y hy ↦
      hdiff_bound x hx y hy
  have hterm_kF : ∀ (f : Lp ℝ 2 (volume.restrict D)) (x : EuclideanSpace ℝ (Fin d)),
      IntegrableOn (fun y ↦ kF x y * f y) D volume := fun f x ↦ by
    have hf_int : IntegrableOn f D volume := (Lp.memLp f).integrable one_le_two
    dsimp only [kF]
    simp_rw [Finset.sum_mul]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    have hfn : (fun y ↦ c i j * (A i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x *
        (A j).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y * f y) =
        (A j).indicator (fun y ↦ (c i j *
          (A i).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x) * f y) := by
      ext y; by_cases hy : y ∈ A j <;> simp [hy, mul_assoc]
    rw [hfn]
    exact (hf_int.const_mul _).indicator (hA_meas j)
  exact ⟨F, hF_comp, killedL2Op_opNorm_sub_le hsys hD_open hD_bdd ht hM_pos hε hK_comp
    hK_diff_le F kF hkF_meas hF_apply hterm_kF hHS_le⟩

private lemma isCompactOperator_killedL2Op
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {t : ℝ} (ht : 0 < t) :
    IsCompactOperator (killedL2Op hsys hD_open hD_bdd ht) := by
  have := nontrivial_euclideanSpace_of_one_le hsys.one_le_dim
  obtain ⟨M, hM_pos, hM_bd⟩ := hsys.exists_upperBound ht
  have hDc : Dᶜ.Nonempty := compl_nonempty_of_isBounded_euclidean hsys.one_le_dim hD_bdd
  let V : ℝ := volume.real D
  let Kseq : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun m ↦ {x | ((m : ℝ) + 1)⁻¹ ≤ boundaryDist D x}
  have hK_sub : ∀ m, Kseq m ⊆ D := fun m x hx ↦
    (boundaryDist_pos_iff hD_open hDc).mp (lt_of_lt_of_le (by positivity) hx)
  have hK_compact : ∀ m, IsCompact (Kseq m) := fun m ↦
    Metric.isCompact_of_isClosed_isBounded
      (isClosed_Ici.preimage (continuous_boundaryDist D)) (hD_bdd.subset (hK_sub m))
  have hdiff_anti : Antitone (fun m ↦ D \ Kseq m) := fun m n hmn x hx ↦
    ⟨hx.1, fun hxn ↦ hx.2 (le_trans (inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith)) hxn)⟩
  have hdiff_empty : (⋂ m, D \ Kseq m) = ∅ := by
    ext x
    simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false, not_forall, not_and,
      not_not]
    by_cases hx : x ∈ D
    · have hbd : 0 < boundaryDist D x := (boundaryDist_pos_iff hD_open hDc).mpr hx
      obtain ⟨m, hm⟩ := exists_nat_gt (boundaryDist D x)⁻¹
      refine ⟨m, fun _ ↦ ?_⟩
      change ((m : ℝ) + 1)⁻¹ ≤ boundaryDist D x
      rw [inv_le_comm₀ (by positivity) hbd]
      linarith
    · exact ⟨0, fun h ↦ absurd h hx⟩
  have hdiff_tendsto : Tendsto (fun m ↦ volume.real (D \ Kseq m)) atTop (𝓝 0) := by
    have hm_t := MeasureTheory.tendsto_measure_iInter_atTop
      (μ := volume) (fun m ↦ (hD_open.measurableSet.diff
        (hK_compact m).isClosed.measurableSet).nullMeasurableSet)
      hdiff_anti ⟨0, (measure_mono sdiff_subset |>.trans_lt hD_bdd.measure_lt_top).ne⟩
    rw [hdiff_empty, measure_empty] at hm_t
    have htr := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hm_t
    simpa [Measure.real, Function.comp_def] using htr
  have happrox : ∀ ε > 0, ∃ F : Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D),
      IsCompactOperator F ∧ ‖killedL2Op hsys hD_open hD_bdd ht - F‖ ≤ ε := fun ε hε ↦ by
    have hη_pos : 0 < ε ^ 2 / (4 * M ^ 2 * (V + 1)) := by positivity
    obtain ⟨m, hm_diff⟩ :=
      ((tendsto_order.mp hdiff_tendsto).2 _ hη_pos).exists_forall_of_atTop
    exact killedL2Op_approx_compact hsys hD_open hD_bdd ht hM_pos hM_bd hε
      (hK_sub m) (hK_compact m) (hm_diff m le_rfl).le
  choose F hF_comp hF_dist using fun n : ℕ ↦ happrox (((n : ℝ) + 1)⁻¹) (by positivity)
  refine isCompactOperator_of_tendsto (l := atTop) (F := F) ?_ (Eventually.of_forall hF_comp)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine (hF_dist n).trans_lt ?_
  rw [inv_lt_comm₀ (by positivity) hε]
  have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- Existence of the symmetric positive compact contraction semigroup
$(P_t^D)_{t > 0}$ on $L^2(D)$ associated with the killed Dirichlet heat kernel $p_D$ on any
bounded open set $D \subseteq \mathbb{R}^d$. -/
theorem exists_killedL2Semigroup
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) :
    ∃ P : ∀ {t : ℝ}, 0 < t → Lp ℝ 2 (volume.restrict D) →L[ℝ] Lp ℝ 2 (volume.restrict D),
      (∀ {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 (volume.restrict D)),
        (P ht f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
          fun x ↦ ∫ y in D, pD D t x y * f y) ∧
      (∀ {t : ℝ} (ht : 0 < t), ‖P ht‖ ≤ 1) ∧
      (∀ {t : ℝ} (ht : 0 < t),
        ((P ht : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] Lp ℝ 2 (volume.restrict D))).IsSymmetric) ∧
      (∀ {s t : ℝ} (hs : 0 < s) (ht : 0 < t),
        (P hs).comp (P ht) = P (add_pos hs ht)) ∧
      (∀ {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 (volume.restrict D)), 0 ≤ ⟪f, P ht f⟫) ∧
      (∀ {t : ℝ} (ht : 0 < t), IsCompactOperator (P ht)) :=
  ⟨fun ht ↦ killedL2Op hsys hD_open hD_bdd ht,
    fun ht f ↦ coeFn_killedL2Op hsys hD_open hD_bdd ht f,
    fun ht ↦ norm_killedL2Op_le_one hsys hD_open hD_bdd ht,
    fun ht ↦ killedL2Op_isSymmetric hsys hD_open hD_bdd ht,
    fun hs ht ↦ killedL2Op_comp hsys hD_open hD_bdd hs ht,
    fun ht f ↦ killedL2Op_inner_nonneg hsys hD_open hD_bdd ht f,
    fun ht ↦ isCompactOperator_killedL2Op hsys hD_open hD_bdd ht⟩

end KilledL2Semigroup


end ProbabilityTheory
