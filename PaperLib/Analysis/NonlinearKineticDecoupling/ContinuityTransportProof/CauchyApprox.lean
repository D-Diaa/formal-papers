module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ContinuityTransportProof.WeakStarLimits
public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovEntropy

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Initial-Data Approximation and Endpoint Weak Cauchy Existence for Continuity Equations

Provides the initial-data mollification and spacetime integrability infrastructure for Step 2 of
Cauchy existence in the DiPerna–Lions continuity equation $\partial_t u + \mathrm{div}_x(b u) = 0$
on $(0, T) \times \mathbb{R}^d$, together with the endpoint $p' = \infty$ ($p = 1$) weak Cauchy
existence theorem via Gaussian weighting $w_G(x) = \exp(-\lVert x \rVert^2)$ and spacetime
$L^1$-weak-star compactness:

1. **Spacetime integrability and test-function derivatives**: local $L^1_t L^1_x$ bounds on
   $(0, T) \times K$ for $u$ and $u b$ from $u \in L^\infty_t L^{p'}_x$ and
   $b \in L^1_t L^p_{\mathrm{loc}}$, plus continuity and compact-support bounds for
   $\partial_t \varphi$ and $\nabla_x \varphi$.
2. **Smooth compactly supported initial-data approximation**:
   - `exists_smooth_compact_approx_memLp`: approximates $u_0 \in L^{p'}(\mathbb{R}^d)$
     ($1 \le p' < \infty$) in $L^{p'}$ norm by $u_{0, m} \in C_c^\infty(\mathbb{R}^d)$.
   - `exists_cauchy_weak_of_top`: approximates $u_0 \in L^\infty(\mathbb{R}^d)$ in
     $L^1_{\mathrm{loc}}(\mathbb{R}^d)$ with $\lVert u_{0, m} \rVert_{L^\infty} \le
     \lVert u_0 \rVert_{L^\infty}$, weights the smooth-datum weak Cauchy solutions by the Gaussian
     $w_G(x) = \exp(-\lVert x \rVert^2)$, extracts a spacetime weak-star limit via
     `exists_subseq_spacetime_weak_limit`, and divides by $w_G$ to obtain a measurable
     $L^\infty_t L^\infty_x$ weak Cauchy solution with initial datum $u_0$.

## Main declarations

- `MeasureTheory.ContinuityTransportProof.integrableOn_Ioo_prod_compact_of_ae_eLpNorm_le`
- `MeasureTheory.ContinuityTransportProof.integrableOn_smul_Ioo_prod_compact_of_ae_eLpNorm_le`
- `MeasureTheory.ContinuityTransportProof.locallyIntegrableOn_Ioo_univ_of_integrableOn_compact`
- `MeasureTheory.ContinuityTransportProof.testFunction_deriv_t_fderiv_x_props`
- `MeasureTheory.ContinuityTransportProof.integrableOn_weakIntegrand_of_ae_eLpNorm_le`
- `MeasureTheory.ContinuityTransportProof.exists_smooth_compact_approx_memLp`
- `MeasureTheory.ContinuityTransportProof.exists_cauchy_weak_of_top`
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Convolution InnerProductSpace Topology

namespace MeasureTheory.ContinuityTransportProof

/-! ### Section 1: Spacetime Integrability and Test-Function Helpers -/

section IntegrabilityHelpers

/-- Spatial Hölder bound $\int_K \lVert f \rVert_e \lVert g \rVert_e \le
\lVert f \rVert_{L^{p'}(K)} \lVert g \rVert_{L^p(K)}$. -/
lemma lintegral_enorm_mul_le_eLpNorm {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {K : Set (EuclideanSpace ℝ (Fin d))} {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → E}
    (hf : AEStronglyMeasurable f (volume.restrict K))
    (hg : AEStronglyMeasurable g (volume.restrict K)) :
    ∫⁻ x in K, ‖f x‖ₑ * ‖g x‖ₑ ≤
      eLpNorm f p' (volume.restrict K) * eLpNorm g p (volume.restrict K) := by
  have hm1 : AEStronglyMeasurable (fun x ↦ ‖f x‖ * ‖g x‖) (volume.restrict K) := hf.norm.mul hg.norm
  have hH : eLpNorm (fun x ↦ ‖f x‖ * ‖g x‖) 1 (volume.restrict K) ≤
      eLpNorm f p' (volume.restrict K) * eLpNorm g p (volume.restrict K) := by
    have hle := eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (fun a b ↦ ‖a‖ * ‖b‖) 1
      (μ := volume.restrict K) (p := p') (q := p) (r := 1) (fun _ _ ↦ hm1) hf hg
      (ae_of_all _ fun x ↦ by
        rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, one_mul])
    simpa using hle
  rw [eLpNorm_one_eq_lintegral_eNorm hm1] at hH
  refine (lintegral_congr fun x ↦ ?_).trans_le hH
  rw [Real.eNorm_eq_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]

/-- Integrability of a jointly measurable $u \in L^\infty((0, T); L^{p'}(\mathbb{R}^d))$ on every
cylinder $(0, T) \times K$ with compact $K \subseteq \mathbb{R}^d$. -/
lemma integrableOn_Ioo_prod_compact_of_ae_eLpNorm_le {d : ℕ} {T : ℝ}
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    IntegrableOn (Function.uncurry u) (Set.Ioo 0 T ×ˢ K) volume := by
  obtain ⟨M, _, hMt⟩ := hM
  rw [IntegrableOn, volume_prod_restrict_Ioo_compact]
  refine ⟨hu_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hu_meas.eNorm.aemeasurable]
  have hvol_Ioo : (volume : Measure ℝ) (Set.Ioo 0 T) < ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have : Fact (1 ≤ p) := ⟨hpp'.one_le⟩
  let C1 : ℝ≥0∞ := eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) p (volume.restrict K)
  have hC1_fin : C1 < ⊤ := by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    exact (memLp_const (1 : ℝ) (μ := volume.restrict K) (p := p)).eLpNorm_lt_top
  have h_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∫⁻ x in K, ‖u t x‖ₑ ≤ ENNReal.ofReal M * C1 := by
    filter_upwards [hMt] with t ht
    have hut_m : AEStronglyMeasurable (u t) (volume.restrict K) :=
      (hu_meas.comp measurable_prodMk_left).aestronglyMeasurable
    have hH := lintegral_enorm_mul_le_eLpNorm hpp' hut_m
      (aestronglyMeasurable_const : AEStronglyMeasurable
        (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) (volume.restrict K))
    simp only [eNorm_one, mul_one] at hH
    exact hH.trans (mul_le_mul_left ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ht) C1)
  calc ∫⁻ t in Set.Ioo 0 T, ∫⁻ x in K, ‖u t x‖ₑ
      ≤ ∫⁻ _ in Set.Ioo 0 T, ENNReal.ofReal M * C1 := lintegral_mono_ae h_ae
    _ = ENNReal.ofReal M * C1 * volume (Set.Ioo 0 T) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC1_fin) hvol_Ioo

/-- Integrability of the flux $u b$ on $(0, T) \times K$ for $u \in L^\infty_t L^{p'}_x$ and
$b \in L^1_t L^p_{\mathrm{loc}}$ with Hölder conjugate $(p, p')$. -/
lemma integrableOn_smul_Ioo_prod_compact_of_ae_eLpNorm_le {d : ℕ} {T : ℝ}
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_meas : Measurable (Function.uncurry b))
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2 • b q.1 q.2)
      (Set.Ioo 0 T ×ˢ K) volume :=
  integrableOn_comp_renorm_mul_b hpp' hb_meas hb_lp hu_meas hM contDiff_id
    (fun _ ↦ ⟨1, zero_le_one, fun s ↦ by simp⟩) hK

/-- Upgrades integrability on all compact spatial cylinders $(0, T) \times K$ to
`LocallyIntegrableOn` on $(0, T) \times \mathbb{R}^d$. -/
lemma locallyIntegrableOn_Ioo_univ_of_integrableOn_compact {d : ℕ} {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] {f : ℝ × EuclideanSpace ℝ (Fin d) → E}
    (hf : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      IntegrableOn f (Set.Ioo 0 T ×ˢ K) volume) :
    LocallyIntegrableOn f (Set.Ioo 0 T ×ˢ Set.univ) volume := fun q hq ↦
  ⟨Set.Ioo 0 T ×ˢ Metric.ball q.2 1,
    nhdsWithin_le_nhds ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds ⟨hq.1, by simp⟩),
    (hf (Metric.closedBall q.2 1) (isCompact_closedBall q.2 1)).mono_set
      (Set.prod_mono Subset.rfl Metric.ball_subset_closedBall)⟩

/-- Continuity, support vanishing outside `tsupport φ`, and global uniform bounds for the partial
derivatives $\partial_t \varphi$ and $\nabla_x \varphi$ of a smooth compactly supported test
function. -/
lemma testFunction_deriv_t_fderiv_x_props {d : ℕ} {U : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsSmoothCompactTestOn U φ) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun s ↦ φ (s, q.2)) q.1) ∧
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (fun x ↦ φ (q.1, x)) q.2) ∧
    (∀ q : ℝ × EuclideanSpace ℝ (Fin d), q ∉ tsupport φ →
      deriv (fun s ↦ φ (s, q.2)) q.1 = 0 ∧ fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 = 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ q : ℝ × EuclideanSpace ℝ (Fin d), |deriv (fun s ↦ φ (s, q.2)) q.1| ≤ C) ∧
      (∀ q : ℝ × EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fun x ↦ φ (q.1, x)) q.2‖ ≤ C) := by
  have h1 : ∀ q : ℝ × EuclideanSpace ℝ (Fin d), deriv (fun s ↦ φ (s, q.2)) q.1 =
      fderiv ℝ φ q ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) := fun q ↦
    (((hφ.contDiff.differentiable (by simp) q).hasFDerivAt).comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  have h2 : ∀ q : ℝ × EuclideanSpace ℝ (Fin d), fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 =
      (fderiv ℝ φ q).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) := fun q ↦
    (((hφ.contDiff.differentiable (by simp) q).hasFDerivAt).comp q.2
      ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2))).fderiv
  have hc1 : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      deriv (fun s ↦ φ (s, q.2)) q.1) := by
    simp_rw [h1]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).continuous.comp
      (hφ.contDiff.continuous_fderiv (by simp))
  have hc2 : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ φ (q.1, x)) q.2) := by
    simp_rw [h2]
    exact (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ ℝ
      (EuclideanSpace ℝ (Fin d)))).continuous.comp (hφ.contDiff.continuous_fderiv (by simp))
  have hzero : ∀ q : ℝ × EuclideanSpace ℝ (Fin d), q ∉ tsupport φ →
      deriv (fun s ↦ φ (s, q.2)) q.1 = 0 ∧ fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 = 0 := by
    intro q hq
    have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    refine ⟨?_, ?_⟩
    · have hev : (fun s : ℝ ↦ φ (s, q.2)) =ᶠ[𝓝 q.1] 0 := by
        filter_upwards [(hopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hq]
          with s hs
        exact image_eq_zero_of_notMem_tsupport hs
      simpa using hev.deriv_eq
    · have hev : (fun x : EuclideanSpace ℝ (Fin d) ↦ φ (q.1, x)) =ᶠ[𝓝 q.2] 0 := by
        filter_upwards [(hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq]
          with x hx
        exact image_eq_zero_of_notMem_tsupport hx
      simpa using hev.fderiv_eq
  obtain ⟨C1, hC1⟩ := (HasCompactSupport.of_support_subset_isCompact hφ.hasCompactSupport.isCompact
    fun q hq ↦ by by_contra hnot; exact hq (hzero q hnot).1).exists_bound_of_continuous hc1
  obtain ⟨C2, hC2⟩ := (HasCompactSupport.of_support_subset_isCompact hφ.hasCompactSupport.isCompact
    fun q hq ↦ by by_contra hnot; exact hq (hzero q hnot).2).exists_bound_of_continuous hc2
  exact ⟨hc1, hc2, hzero, max (max C1 C2) 0, le_max_right _ _,
    fun q ↦ (hC1 q).trans ((le_max_left C1 C2).trans (le_max_left _ 0)),
    fun q ↦ (hC2 q).trans ((le_max_right C1 C2).trans (le_max_left _ 0))⟩

/-- Integrability of the weak continuity-equation integrand
$u \partial_t \varphi + (u b) \cdot \nabla_x \varphi$ on $(0, T) \times \mathbb{R}^d$. -/
lemma integrableOn_weakIntegrand_of_ae_eLpNorm_le {d : ℕ} {T : ℝ}
    {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_meas : Measurable (Function.uncurry b))
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) p (volume.restrict K) < ⊤)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u t) p' volume ≤ ENNReal.ofReal M)
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hφ : IsSmoothCompactTestOn U φ) :
    IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
        fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
      (Set.Ioo 0 T ×ˢ Set.univ) volume := by
  set K : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' tsupport φ
  have hK : IsCompact K := hφ.hasCompactSupport.isCompact.image continuous_snd
  have hu_int := integrableOn_Ioo_prod_compact_of_ae_eLpNorm_le hpp' hu_meas hM hK
  have hub_int := integrableOn_smul_Ioo_prod_compact_of_ae_eLpNorm_le hpp' hb_meas hb_lp
    hu_meas hM hK
  obtain ⟨hc1, hc2, hzero, C, _, hC1, hC2⟩ := testFunction_deriv_t_fderiv_x_props hφ
  let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
      fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2)
  have hInd : (Set.Ioo 0 T ×ˢ Set.univ).indicator F = (Set.Ioo 0 T ×ˢ K).indicator F := by
    ext q
    by_cases hq1 : q ∈ Set.Ioo 0 T ×ˢ Set.univ
    · by_cases hq2 : q ∈ Set.Ioo 0 T ×ˢ K
      · simp [hq1, hq2]
      · obtain ⟨hz1, hz2⟩ := hzero q fun h ↦ hq2 ⟨hq1.1, ⟨q, h, rfl⟩⟩
        simp [F, hq1, hq2, hz1, hz2]
    · have hq2 : q ∉ Set.Ioo 0 T ×ˢ K := fun hk ↦ hq1 ⟨hk.1, trivial⟩
      simp [hq1, hq2]
  refine (integrable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ)).mp ?_
  rw [hInd, integrable_indicator_iff (measurableSet_Ioo.prod hK.measurableSet)]
  have hm_int : Measurable F := (hu_meas.mul hc1.measurable).add
    ((continuous_fst.clm_apply continuous_snd).measurable.comp
      (hc2.measurable.prodMk (hu_meas.smul hb_meas)))
  refine ((hu_int.norm.const_mul C).add (hub_int.norm.const_mul C)).mono'
    hm_int.aestronglyMeasurable (ae_of_all _ fun q ↦ (norm_add_le _ _).trans (add_le_add ?_ ?_))
  · rw [norm_mul, mul_comm, Real.norm_eq_abs (deriv _ _)]
    exact mul_le_mul_of_nonneg_right (hC1 q) (norm_nonneg _)
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC2 q) (norm_nonneg _))

private lemma weakCauchy_of_ae_eq {d : ℕ} {T : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), u t = v t)
    (hu : ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Iio T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      Integrable (fun x ↦ u₀ x * φ (0, x)) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2))) +
        ∫ x, u₀ x * φ (0, x) = 0) :
    ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsSmoothCompactTestOn (Set.Iio T ×ˢ Set.univ) φ →
      IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        v q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v q.1 q.2 • b q.1 q.2))
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      Integrable (fun x ↦ u₀ x * φ (0, x)) volume ∧
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (v q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v q.1 q.2 • b q.1 q.2))) +
        ∫ x, u₀ x * φ (0, x) = 0 := by
  intro φ hφ
  obtain ⟨h1, h2, h3⟩ := hu φ hφ
  have hae_prod : ∀ᵐ q ∂(volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)),
      u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2) =
        v q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v q.1 q.2 • b q.1 q.2) := by
    rw [volume_prod_restrict_Ioo_univ]
    exact (Measure.quasiMeasurePreserving_fst.ae hae).mono fun q hq' ↦ by simp [hq']
  refine ⟨h1.congr_fun_ae hae_prod, h2, ?_⟩
  rw [← integral_congr_ae hae_prod]; exact h3

end IntegrabilityHelpers

/-! ### Section 2: Smooth Compactly Supported Approximation of Initial Data -/

section InitialDataApproximation

private lemma mollifySpace_tsupport_subset {d : ℕ} {ε : ℝ} (hε : 0 < ε) {R : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x : EuclideanSpace ℝ (Fin d),
      x ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) R → f x = 0) :
    tsupport (mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d))) ε hε f) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + ε) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
  have hz : mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d))) ε hε f x = 0 := by
    rw [MeasureTheory.mollifySpace_eq_convolution, convolution_def]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ε
    · have hnorm : R < ‖x - y‖ := by
        rw [Metric.mem_ball, dist_zero_right] at hy; linarith [norm_le_norm_sub_add x y]
      have hnot_ball : x - y ∉ closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le]; exact hnorm
      simp [hf (x - y) hnot_ball]
    · have hb0 : (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume y = 0 := by
        by_contra hne
        have hm :=
          (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).support_normed_eq (μ := volume)
        rw [mollifierBump_rOut] at hm
        exact hy (hm ▸ Function.mem_support.mpr hne)
      simp [hb0]
  exact hx hz

private lemma mollifySpace_indicator_eq_on_closedBall {d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {R R' : ℝ} (hRR' : R + 1 ≤ R') (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :
    mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d))) ε hε
        ((closedBall (0 : EuclideanSpace ℝ (Fin d)) R').indicator f) x =
      mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d))) ε hε f x := by
  rw [MeasureTheory.mollifySpace_eq_convolution, MeasureTheory.mollifySpace_eq_convolution,
    convolution_def, convolution_def]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ε
  · have hxy : x - y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R' := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      rw [Metric.mem_ball, dist_zero_right] at hy
      linarith [norm_sub_le x y]
    simp [Set.indicator_of_mem hxy]
  · have hb0 : (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).normed volume y = 0 := by
      by_contra hne
      have hm :=
        (mollifierBump (E := EuclideanSpace ℝ (Fin d)) ε hε).support_normed_eq (μ := volume)
      rw [mollifierBump_rOut] at hm
      exact hy (hm ▸ Function.mem_support.mpr hne)
    simp [hb0]

private lemma tendsto_eLpNorm_indicator_closedBall_sub {d : ℕ} {p' : ℝ≥0∞}
    (hp'1 : 1 ≤ p') (hp'_top : p' ≠ ⊤)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : MemLp u₀ p' volume) :
    Tendsto (fun R : ℕ ↦
        eLpNorm ((closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)).indicator u₀ - u₀)
          p' volume)
      atTop (𝓝 0) := by
  have hp'0 : p' ≠ 0 := (zero_lt_one.trans_le hp'1).ne'
  have hq_pos : 0 < p'.toReal := ENNReal.toReal_pos hp'0 hp'_top
  have hint_rpow : Integrable (fun x ↦ ‖u₀ x‖ ^ p'.toReal) volume :=
    hu₀.integrable_norm_rpow hp'0 hp'_top
  have hmeas : ∀ R : ℕ, AEStronglyMeasurable
      ((closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)).indicator u₀ - u₀) volume :=
    fun R ↦ (hu₀.aestronglyMeasurable.indicator measurableSet_closedBall).sub
      hu₀.aestronglyMeasurable
  have hint_diff : Tendsto (fun R : ℕ ↦
      ∫ x, ‖((closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)).indicator u₀ - u₀) x‖ ^
        p'.toReal) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (f := fun _ ↦ (0 : ℝ)) (fun x ↦ ‖u₀ x‖ ^ p'.toReal)
      (fun R ↦ ((hmeas R).norm.aemeasurable.pow_const p'.toReal).aestronglyMeasurable) hint_rpow
      (fun R ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq_pos.le
        by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ) <;> simp [hx])
      (ae_of_all _ fun x ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with R hR
        have hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (Nat.le_ceil ‖x‖).trans (by exact_mod_cast hR)
        simp [hx, Real.zero_rpow hq_pos.ne'])
  have heq : ∀ R : ℕ,
      eLpNorm ((closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)).indicator u₀ - u₀) p' volume =
      ENNReal.ofReal ((∫ x, ‖((closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)).indicator u₀ -
        u₀) x‖ ^ p'.toReal) ^ (1 / p'.toReal)) := fun R ↦ by
    have hB : MeasurableSet (closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)) :=
      measurableSet_closedBall
    have hmem : MemLp ((closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)).indicator u₀ - u₀)
        p' volume := (hu₀.indicator hB.nullMeasurableSet).sub hu₀
    have hint_R := hmem.integrable_norm_rpow hp'0 hp'_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp'_top (hmeas R)]
    have hlint : (∫⁻ x, ‖((closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)).indicator u₀ - u₀)
          x‖ₑ ^ p'.toReal) =
        ENNReal.ofReal (∫ x, ‖((closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)).indicator u₀ -
          u₀) x‖ ^ p'.toReal) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_R
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
    rw [hlint, ← ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity)]
  simp_rw [heq]
  have hpow : Tendsto (fun R : ℕ ↦
      (∫ x, ‖((closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)).indicator u₀ - u₀) x‖ ^
        p'.toReal) ^ (1 / p'.toReal)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) ^ (1 / p'.toReal) = 0 := Real.zero_rpow (by positivity)
    exact h0 ▸ (hint_diff.rpow_const (Or.inr (by positivity : 0 ≤ 1 / p'.toReal)))
  simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow

/-- Approximates any $u_0 \in L^{p'}(\mathbb{R}^d)$ with $1 \le p' < \infty$ in $L^{p'}$ norm by a
sequence of smooth compactly supported functions $u_{0, m} \in C_c^\infty(\mathbb{R}^d)$. -/
theorem exists_smooth_compact_approx_memLp {d : ℕ} {p' : ℝ≥0∞}
    (hp'1 : 1 ≤ p') (hp'_top : p' ≠ ⊤)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : MemLp u₀ p' volume) :
    ∃ u₀_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (u₀_seq m) ∧ HasCompactSupport (u₀_seq m)) ∧
      Tendsto (fun m : ℕ ↦ eLpNorm (u₀_seq m - u₀) p' volume) atTop (𝓝 0) := by
  have : Fact (1 ≤ p') := ⟨hp'1⟩
  have hind_tendsto := tendsto_eLpNorm_indicator_closedBall_sub hp'1 hp'_top hu₀
  have hchoice : ∀ m : ℕ, ∃ v : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) v ∧ HasCompactSupport v ∧
      eLpNorm (v - u₀) p' volume ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    intro m
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1))) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨R, hR⟩ := (hind_tendsto.eventually (gt_mem_nhds hpos)).exists
    set fR : EuclideanSpace ℝ (Fin d) → ℝ :=
      (closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)).indicator u₀
    have hfR_mem : MemLp fR p' volume := hu₀.indicator (measurableSet_closedBall :
      MeasurableSet (closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ))).nullMeasurableSet
    obtain ⟨k, hk⟩ := ((tendsto_mollifySpace_eLpNorm_sub hp'_top hfR_mem).eventually
      (gt_mem_nhds hpos)).exists
    set ε : ℝ := mollifierScale k
    have hε : 0 < ε := mollifierScale_pos k
    set v : EuclideanSpace ℝ (Fin d) → ℝ := mollifySpace volume ε hε fR
    refine ⟨v, mollifySpace_contDiff ε hε (hfR_mem.locallyIntegrable hp'1), ?_, ?_⟩
    · refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + ε)) fun x hx ↦
        mollifySpace_tsupport_subset hε (fun y hy ↦ Set.indicator_of_notMem hy u₀)
          (subset_tsupport _ hx)
    · calc eLpNorm (v - u₀) p' volume
          = eLpNorm ((v - fR) + (fR - u₀)) p' volume := by congr 1; ring
        _ ≤ eLpNorm (v - fR) p' volume + eLpNorm (fR - u₀) p' volume := eLpNorm_add_le hp'1
        _ ≤ ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1))) +
              ENNReal.ofReal (1 / (2 * ((m : ℝ) + 1))) := add_le_add hk.le hR.le
        _ = ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; field_simp; ring
  choose u₀_seq hcd hcs hle using hchoice
  refine ⟨u₀_seq, fun m ↦ ⟨hcd m, hcs m⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le) hle⟩
  have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1

private lemma smooth_compact_approx_top {d : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : MemLp u₀ ⊤ volume) :
    let u₀_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m ↦
      mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (mollifierScale m) (mollifierScale_pos m)
        ((closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1)).indicator u₀)
    (∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (u₀_seq m) ∧ HasCompactSupport (u₀_seq m)) ∧
    (∀ m : ℕ, eLpNorm (u₀_seq m) ⊤ volume ≤ eLpNorm u₀ ⊤ volume) ∧
    (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      Tendsto (fun m : ℕ ↦ ∫⁻ x in K, ‖u₀_seq m x - u₀ x‖ₑ) atTop (𝓝 0)) := by
  intro u₀_seq
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun K hK ↦ ?_⟩
  · have hm : MeasurableSet (closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1)) :=
      measurableSet_closedBall
    have hmem : MemLp ((closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1)).indicator u₀)
        ⊤ volume := hu₀.indicator hm.nullMeasurableSet
    refine ⟨mollifySpace_contDiff (mollifierScale m) (mollifierScale_pos m)
      (hmem.locallyIntegrable le_top), ?_⟩
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (((m : ℝ) + 1) + mollifierScale m))
      fun x hx ↦ mollifySpace_tsupport_subset (mollifierScale_pos m)
        (fun y hy ↦ Set.indicator_of_notMem hy u₀) (subset_tsupport _ hx)
  · have hm : MeasurableSet (closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1)) :=
      measurableSet_closedBall
    have hmem : MemLp ((closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1)).indicator u₀)
        ⊤ volume := hu₀.indicator hm.nullMeasurableSet
    calc eLpNorm (u₀_seq m) ⊤ volume
        ≤ eLpNorm ((closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1)).indicator u₀)
            ⊤ volume :=
          mollifySpace_eLpNorm_le (mollifierScale m) (mollifierScale_pos m) ⊤ le_top
            hmem.aestronglyMeasurable
      _ ≤ eLpNorm u₀ ⊤ volume := eLpNorm_indicator_le u₀ hm.nullMeasurableSet
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    have hR' : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (max R 0) :=
      hR.trans (closedBall_subset_closedBall (le_max_left R 0))
    refine (tendsto_mollifySpace_setLIntegral_sub (hu₀.locallyIntegrable le_top) hK).congr' ?_
    filter_upwards [eventually_ge_atTop ⌈max R 0⌉₊] with m hm
    refine setLIntegral_congr_fun hK.measurableSet fun x hx ↦ ?_
    have hm_le : max R 0 + 1 ≤ (m : ℝ) + 1 := by
      linarith [Nat.le_ceil (max R 0), show (⌈max R 0⌉₊ : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
    dsimp only [u₀_seq]
    rw [mollifySpace_indicator_eq_on_closedBall (mollifierScale_pos m) (mollifierScale_le_one m)
      hm_le u₀ (hR' hx)]

private lemma tendsto_integral_init_mul_test_of_top {d : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : MemLp u₀ ⊤ volume)
    {u₀_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_seq_mem : ∀ m : ℕ, MemLp (u₀_seq m) ⊤ volume)
    (hu₀_seq_tendsto : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      Tendsto (fun m : ℕ ↦ ∫⁻ x in K, ‖u₀_seq m x - u₀ x‖ₑ) atTop (𝓝 0))
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hφ : IsSmoothCompactTestOn U φ) :
    Integrable (fun x ↦ u₀ x * φ (0, x)) volume ∧
    Tendsto (fun m : ℕ ↦ ∫ x, u₀_seq m x * φ (0, x)) atTop (𝓝 (∫ x, u₀ x * φ (0, x))) := by
  set K : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' tsupport φ
  have hK : IsCompact K := hφ.hasCompactSupport.isCompact.image continuous_snd
  have hφ0_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ φ (0, x)) :=
    hφ.contDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hφ0_supp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) ↦ φ (0, x)) :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ⟨(0, x), subset_tsupport φ hx, rfl⟩
  have hφ0_mem1 : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ φ (0, x)) 1 volume :=
    hφ0_cont.memLp_of_hasCompactSupport hφ0_supp
  have hu₀_int : Integrable (fun x ↦ u₀ x * φ (0, x)) volume := hu₀.integrable_mul hφ0_mem1
  have hu₀m_int : ∀ m : ℕ, Integrable (fun x ↦ u₀_seq m x * φ (0, x)) volume := fun m ↦
    (hu₀_seq_mem m).integrable_mul hφ0_mem1
  obtain ⟨C, hC⟩ := hφ0_supp.exists_bound_of_continuous hφ0_cont
  set C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  refine ⟨hu₀_int, ?_⟩
  have hdiff_le : ∀ m : ℕ, ‖(∫ x, u₀_seq m x * φ (0, x)) - (∫ x, u₀ x * φ (0, x))‖ₑ ≤
      ENNReal.ofReal C₀ * ∫⁻ x in K, ‖u₀_seq m x - u₀ x‖ₑ := fun m ↦ by
    rw [← integral_sub (hu₀m_int m) hu₀_int]
    calc ‖∫ x, (u₀_seq m x * φ (0, x) - u₀ x * φ (0, x))‖ₑ
        ≤ ∫⁻ x, ‖u₀_seq m x * φ (0, x) - u₀ x * φ (0, x)‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ x in K, ‖u₀_seq m x * φ (0, x) - u₀ x * φ (0, x)‖ₑ := by
          rw [← lintegral_indicator hK.measurableSet]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ K
          · simp [hx]
          · have hx0 : φ (0, x) = 0 :=
              image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(0, x), h, rfl⟩
            simp [hx, hx0]
      _ ≤ ∫⁻ x in K, ENNReal.ofReal C₀ * ‖u₀_seq m x - u₀ x‖ₑ := by
          refine lintegral_mono fun x ↦ ?_
          rw [← sub_mul, eNorm_mul, mul_comm (ENNReal.ofReal C₀)]
          refine mul_le_mul_right ?_ _
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hC₀]
          exact (hC x).trans (le_max_left C 0)
      _ = ENNReal.ofReal C₀ * ∫⁻ x in K, ‖u₀_seq m x - u₀ x‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have htend0 : Tendsto (fun m : ℕ ↦
      ENNReal.ofReal C₀ * ∫⁻ x in K, ‖u₀_seq m x - u₀ x‖ₑ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hu₀_seq_tendsto K hK)
      (Or.inr ENNReal.ofReal_ne_top)
  have htend_enorm :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0 (fun _ ↦ bot_le) hdiff_le
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa [Function.comp_def, toReal_eNorm] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_enorm)

end InitialDataApproximation

/-! ### Section 3: Cauchy Weak Existence at $p' = \infty$ via Gaussian Weight -/

section CauchyTopExponent

private def gaussianWeight (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x‖ ^ 2)

private lemma gaussianWeight_pos {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianWeight d x :=
  Real.exp_pos _

private lemma gaussianWeight_le_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    gaussianWeight d x ≤ 1 := by
  dsimp only [gaussianWeight]
  exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖x‖])

private lemma continuous_gaussianWeight (d : ℕ) : Continuous (gaussianWeight d) :=
  Real.continuous_exp.comp ((continuous_norm.pow 2).neg)

private lemma memLp_two_gaussianWeight (d : ℕ) :
    MemLp (gaussianWeight d) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-2 * ‖x‖ ^ 2)) volume :=
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin d)) (b := (2 : ℂ)) (by norm_num) 0 0).norm.congr
      (ae_of_all _ fun v ↦ by
        dsimp only; rw [zero_mul, add_zero, Complex.norm_exp]; congr 1
        have hre : (-(2 : ℂ) * (‖v‖ : ℂ) ^ 2) = ((-2 * ‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hre, Complex.ofReal_re])
  have hsq : (fun x : EuclideanSpace ℝ (Fin d) ↦ gaussianWeight d x ^ 2) =
      fun x ↦ Real.exp (-2 * ‖x‖ ^ 2) := funext fun x ↦ by
    dsimp only [gaussianWeight]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  exact (memLp_two_iff_integrable_sq
    (continuous_gaussianWeight d).measurable.aestronglyMeasurable).mpr (hsq ▸ hint)

private lemma ae_abs_le_mul_gaussian_of_weak_limit {d : ℕ} {T : ℝ} {M_top : ℝ} (hM_top : 0 ≤ M_top)
    {v_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_meas : ∀ j : ℕ, Measurable (Function.uncurry (v_seq j)))
    (hv_ae : ∀ j : ℕ, ∀ᵐ q ∂(volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)),
      |v_seq j q.1 q.2| ≤ M_top * gaussianWeight d q.2)
    {vLim : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hvLim_meas : Measurable (Function.uncurry vLim))
    (hvLim_top : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (vLim t) ⊤ volume ≤ ENNReal.ofReal M_top)
    (hweak : ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IntegrableOn g (Set.Ioo 0 T ×ˢ Set.univ) volume →
      Tendsto (fun j ↦ ∫ q in Set.Ioo 0 T ×ˢ Set.univ, v_seq j q.1 q.2 * g q)
        atTop (𝓝 (∫ q in Set.Ioo 0 T ×ˢ Set.univ, vLim q.1 q.2 * g q))) :
    ∀ᵐ q ∂(volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)),
      |vLim q.1 q.2| ≤ M_top * gaussianWeight d q.2 := by
  let μ : Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict (Set.Ioo 0 T ×ˢ Set.univ)
  have hnull_sgn : ∀ (N : ℕ) (sgn : ℝ), |sgn| = 1 →
      μ ((Set.Ioo 0 T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) N) ∩
        {q : ℝ × EuclideanSpace ℝ (Fin d) |
          M_top * gaussianWeight d q.2 < sgn * vLim q.1 q.2}) = 0 := by
    intro N sgn hsgn
    set B : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 N
    set E : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
      (Set.Ioo 0 T ×ˢ B) ∩ {q | M_top * gaussianWeight d q.2 < sgn * vLim q.1 q.2}
    have hEm : MeasurableSet E := (measurableSet_Ioo.prod measurableSet_closedBall).inter
      (measurableSet_lt (measurable_const.mul
        ((continuous_gaussianWeight d).measurable.comp measurable_snd))
        (measurable_const.mul hvLim_meas))
    have hEsub : E ⊆ Set.Ioo 0 T ×ˢ B := Set.inter_subset_left
    have hE_fin : μ E < ⊤ := (measure_mono hEsub).trans_lt (by
      change (volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)) (Set.Ioo 0 T ×ˢ B) < ⊤
      rw [volume_prod_restrict_Ioo_univ, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp) (isCompact_closedBall 0 N).measure_lt_top)
    let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := E.indicator (fun _ ↦ sgn)
    have hg_int : IntegrableOn g (Set.Ioo 0 T ×ˢ Set.univ) volume := by
      change Integrable g μ; rw [integrable_indicator_iff hEm]; exact integrableOn_const hE_fin.ne
    have hwG_int : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        E.indicator (fun q ↦ M_top * gaussianWeight d q.2) q) μ := by
      rw [integrable_indicator_iff hEm]
      refine (integrableOn_const hE_fin.ne (C := M_top)).mono'
        ((measurable_const.mul ((continuous_gaussianWeight d).measurable.comp
          measurable_snd)).aestronglyMeasurable) (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg hM_top (gaussianWeight_pos q.2).le)]
      exact mul_le_of_le_one_right hM_top (gaussianWeight_le_one q.2)
    have heq_mul : ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ u q.1 q.2 * g q) =
        E.indicator (fun q ↦ sgn * u q.1 q.2) := fun u ↦ funext fun q ↦ by
      by_cases hq : q ∈ E <;> simp [g, hq, mul_comm]
    have hvLim_int : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ vLim q.1 q.2 * g q) μ := by
      rw [heq_mul, integrable_indicator_iff hEm]
      have hL1 := integrableOn_Ioo_prod_compact_of_ae_eLpNorm_le ENNReal.HolderConjugate.one_top
        hvLim_meas ⟨M_top, hM_top, hvLim_top⟩ (isCompact_closedBall 0 N)
      exact (hL1.const_mul sgn).mono_measure (Measure.restrict_mono hEsub Measure.restrict_le_self)
    have h_int_j : ∀ j : ℕ, ∫ q in Set.Ioo 0 T ×ˢ Set.univ, v_seq j q.1 q.2 * g q ≤
        ∫ q, E.indicator (fun q ↦ M_top * gaussianWeight d q.2) q ∂μ := fun j ↦ by
      have huj_int : Integrable
          (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ v_seq j q.1 q.2 * g q) μ := by
        rw [heq_mul, integrable_indicator_iff hEm]
        refine (integrableOn_const hE_fin.ne (C := M_top)).mono'
          ((measurable_const.mul (hv_meas j)).aestronglyMeasurable)
          (ae_mono Measure.restrict_le_self ((hv_ae j).mono fun q hq ↦ ?_))
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hsgn, one_mul]
        exact hq.trans (mul_le_of_le_one_right hM_top (gaussianWeight_le_one q.2))
      refine integral_mono_ae huj_int hwG_int ((hv_ae j).mono fun q hq ↦ ?_)
      by_cases hqE : q ∈ E
      · simp only [g, Set.indicator_of_mem hqE]
        have h1 : |sgn * v_seq j q.1 q.2| ≤ M_top * gaussianWeight d q.2 := by
          rw [abs_mul, hsgn, one_mul]; exact hq
        exact ((le_abs_self _).trans h1).trans_eq' (mul_comm _ _)
      · simp [g, hqE]
    have hlim_le := le_of_tendsto (hweak g hg_int) (Eventually.of_forall h_int_j)
    have hint1 : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ sgn * vLim q.1 q.2) E μ :=
      (integrable_indicator_iff hEm).mp (heq_mul vLim ▸ hvLim_int)
    have hint2 : IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ M_top * gaussianWeight d q.2)
        E μ := (integrable_indicator_iff hEm).mp hwG_int
    have h_diff_le : ∫ q in E, (sgn * vLim q.1 q.2 - M_top * gaussianWeight d q.2) ∂μ ≤ 0 := by
      change ∫ q, vLim q.1 q.2 * g q ∂μ ≤ _ at hlim_le
      rw [heq_mul, integral_indicator hEm, integral_indicator hEm] at hlim_le
      rw [integral_sub hint1 hint2]; linarith
    by_contra hne
    have hpos : 0 < ∫ q in E, (sgn * vLim q.1 q.2 - M_top * gaussianWeight d q.2) ∂μ := by
      refine (integral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem hEm).mono fun _ hq ↦ sub_nonneg.mpr hq.2.le)
        (hint1.sub hint2)).2 ?_
      exact (pos_iff_ne_zero.mpr hne).trans_le (by
        rw [← Measure.restrict_apply_self]
        exact measure_mono fun q hq ↦ sub_ne_zero.mpr (ne_of_gt hq.2))
    linarith
  have hunion : (⋃ N : ℕ,
      ((Set.Ioo 0 T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) N) ∩
        {q : ℝ × EuclideanSpace ℝ (Fin d) |
          M_top * gaussianWeight d q.2 < (1 : ℝ) * vLim q.1 q.2}) ∪
      ((Set.Ioo 0 T ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) N) ∩
        {q : ℝ × EuclideanSpace ℝ (Fin d) |
          M_top * gaussianWeight d q.2 < (-1 : ℝ) * vLim q.1 q.2})) =
      (Set.Ioo 0 T ×ˢ Set.univ) ∩
        {q : ℝ × EuclideanSpace ℝ (Fin d) | M_top * gaussianWeight d q.2 < |vLim q.1 q.2|} := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
      and_true, Set.mem_ofPred_eq, one_mul, neg_mul]
    constructor
    · rintro ⟨_, ⟨⟨hq1, _⟩, hgt⟩ | ⟨⟨hq1, _⟩, hgt⟩⟩
      · exact ⟨hq1, hgt.trans_le (le_abs_self _)⟩
      · exact ⟨hq1, hgt.trans_le (neg_le_abs _)⟩
    · rintro ⟨hq1, hlt⟩
      refine ⟨⌈‖q.2‖⌉₊, ?_⟩
      have hqB : q.2 ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (⌈‖q.2‖⌉₊ : ℕ) := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact Nat.le_ceil _
      rcases lt_abs.mp hlt with h1 | h2
      · exact Or.inl ⟨⟨hq1, hqB⟩, h1⟩
      · exact Or.inr ⟨⟨hq1, hqB⟩, h2⟩
  have hnull_all : μ {q : ℝ × EuclideanSpace ℝ (Fin d) |
      ¬ |vLim q.1 q.2| ≤ M_top * gaussianWeight d q.2} = 0 := by
    have h := measure_iUnion_null (μ := μ) fun N ↦ measure_union_null
      (hnull_sgn N 1 (by norm_num)) (hnull_sgn N (-1) (by norm_num))
    rw [hunion] at h
    dsimp only [μ] at h ⊢
    rw [Measure.restrict_apply' (measurableSet_Ioo.prod MeasurableSet.univ)] at h ⊢
    convert h using 2
    ext q
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq, not_le]
    tauto
  exact ae_iff.mpr hnull_all

/-- **Cauchy weak existence at $p' = \infty$ ($p = 1$)**: constructs a measurable weak Cauchy
solution $w \in L^\infty((0, T); L^\infty(\mathbb{R}^d))$ with initial datum $u_0 \in L^\infty$
via smooth compactly supported $L^1_{\mathrm{loc}}$ approximation, Gaussian weighting
$w_G(x) = \exp(-\lVert x \rVert^2)$, and spacetime weak-star compactness. -/
theorem exists_cauchy_weak_of_top {d : ℕ} {T : ℝ} (hT : 0 < T)
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb_meas : Measurable (Function.uncurry b))
    (hb_lp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      ∫⁻ t in Set.Ioo 0 T, eLpNorm (b t) 1 (volume.restrict K) < ⊤)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : MemLp u₀ ⊤ volume)
    (h_smooth_init : ∃ C_exp : ℝ, 0 ≤ C_exp ∧
      ∀ v₀ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) v₀ → HasCompactSupport v₀ →
        ∃ v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
          Measurable (Function.uncurry v) ∧
          (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
            eLpNorm (v t) ⊤ volume ≤ ENNReal.ofReal C_exp * eLpNorm v₀ ⊤ volume) ∧
          ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
            IsSmoothCompactTestOn (Set.Iio T ×ˢ Set.univ) φ →
            IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
              v q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v q.1 q.2 • b q.1 q.2))
              (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
            Integrable (fun x ↦ v₀ x * φ (0, x)) volume ∧
            (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
              (v q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
                fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (v q.1 q.2 • b q.1 q.2))) +
              ∫ x, v₀ x * φ (0, x) = 0) :
    ∃ w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry w) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        eLpNorm (w t) ⊤ volume ≤ ENNReal.ofReal M) ∧
      LocallyIntegrableOn (Function.uncurry w) (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      LocallyIntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w q.1 q.2 • b q.1 q.2)
        (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
      ∀ φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        IsSmoothCompactTestOn (Set.Iio T ×ˢ Set.univ) φ →
        IntegrableOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          w q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (w q.1 q.2 • b q.1 q.2))
          (Set.Ioo 0 T ×ˢ Set.univ) volume ∧
        Integrable (fun x ↦ u₀ x * φ (0, x)) volume ∧
        (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (w q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (w q.1 q.2 • b q.1 q.2))) +
          ∫ x, u₀ x * φ (0, x) = 0 := by
  let u₀_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m ↦
    mollifySpace (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (mollifierScale m) (mollifierScale_pos m)
      ((closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1)).indicator u₀)
  obtain ⟨hu₀_reg, hu₀_top, hu₀_tendsto⟩ := smooth_compact_approx_top hu₀
  obtain ⟨C_exp, hC_exp, h_smooth⟩ := h_smooth_init
  choose u hu_meas hu_top hu_cauchy using
    fun m : ℕ ↦ h_smooth (u₀_seq m) (hu₀_reg m).1 (hu₀_reg m).2
  set M_top : ℝ := C_exp * (eLpNorm u₀ ⊤ volume).toReal
  have hM_top : 0 ≤ M_top := mul_nonneg hC_exp ENNReal.toReal_nonneg
  have hM_top_eq : ENNReal.ofReal C_exp * eLpNorm u₀ ⊤ volume = ENNReal.ofReal M_top := by
    rw [ENNReal.ofReal_mul hC_exp, ENNReal.ofReal_toReal hu₀.eLpNorm_ne_top]
  have hu_top_M : ∀ m : ℕ, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (u m t) ⊤ volume ≤ ENNReal.ofReal M_top := fun m ↦
    (hu_top m).mono fun _ ht ↦ ht.trans ((mul_le_mul_right (hu₀_top m) _).trans_eq hM_top_eq)
  let u' : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun m t x ↦
    if eLpNorm (u m t) ⊤ volume ≤ ENNReal.ofReal M_top then u m t x else 0
  have hu'_meas : ∀ m : ℕ, Measurable (Function.uncurry (u' m)) := fun m ↦
    Measurable.ite ((measurableSet_le (measurable_eLpNorm_of_measurable ⊤ (hu_meas m))
      measurable_const).preimage measurable_fst) (hu_meas m) measurable_const
  have hu'_top : ∀ m : ℕ, ∀ t : ℝ, eLpNorm (u' m t) ⊤ volume ≤ ENNReal.ofReal M_top := fun m t ↦ by
    by_cases ht : eLpNorm (u m t) ⊤ volume ≤ ENNReal.ofReal M_top
    · rwa [show u' m t = u m t from funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
    · have hz : u' m t = 0 := funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ (ht h).elim
      rw [hz, eLpNorm_zero]; exact bot_le
  have hu'_ae : ∀ m : ℕ, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), u' m t = u m t := fun m ↦
    (hu_top_M m).mono fun _ ht ↦ funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ (h ht).elim
  have hu'_cauchy := fun m ↦ weakCauchy_of_ae_eq ((hu'_ae m).mono fun _ h ↦ h.symm) (hu_cauchy m)
  set wG : EuclideanSpace ℝ (Fin d) → ℝ := gaussianWeight d
  have hwG_mem2 : MemLp wG 2 volume := memLp_two_gaussianWeight d
  set M_two : ℝ := M_top * (eLpNorm wG 2 volume).toReal
  have hM_two : 0 ≤ M_two := mul_nonneg hM_top ENNReal.toReal_nonneg
  let v : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun m t x ↦ u' m t x * wG x
  have hv_meas : ∀ m : ℕ, Measurable (Function.uncurry (v m)) := fun m ↦
    (hu'_meas m).mul ((continuous_gaussianWeight d).measurable.comp measurable_snd)
  have hu'_ae_x : ∀ m t, ∀ᵐ x ∂volume, |u' m t x| ≤ M_top := fun m t ↦ by
    filter_upwards [eNorm_ae_le_eLpNormEssSup (u' m t) volume] with x hx
    have hle := (hx.trans eLpNormEssSup_le_eLpNorm_top).trans (hu'_top m t)
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hM_top] at hle
  have hv_top : ∀ m : ℕ, ∀ t ∈ Set.Ioo 0 T, eLpNorm (v m t) ⊤ volume ≤ ENNReal.ofReal M_top := by
    intro m t _
    have hsm : AEStronglyMeasurable (v m t) volume :=
      ((hv_meas m).comp measurable_prodMk_left).aestronglyMeasurable
    rw [eLpNorm_exponent_top hsm]
    refine eLpNormEssSup_le_of_ae_bound ((hu'_ae_x m t).mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianWeight_pos x)]
    exact (mul_le_mul hx (gaussianWeight_le_one x) (gaussianWeight_pos x).le hM_top).trans_eq
      (mul_one M_top)
  have hv_two : ∀ m : ℕ, ∀ t ∈ Set.Ioo 0 T, eLpNorm (v m t) 2 volume ≤ ENNReal.ofReal M_two := by
    intro m t _
    have hsm_v : AEStronglyMeasurable (v m t) volume :=
      ((hv_meas m).comp measurable_prodMk_left).aestronglyMeasurable
    have hmono : eLpNorm (v m t) 2 volume ≤ eLpNorm (fun x ↦ M_top * wG x) 2 volume := by
      refine eLpNorm_mono_ae_real hsm_v ((hu'_ae_x m t).mono fun x hx ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianWeight_pos x)]
      exact mul_le_mul_of_nonneg_right hx (gaussianWeight_pos x).le
    refine hmono.trans_eq ?_
    change eLpNorm (M_top • wG) 2 volume = ENNReal.ofReal M_two
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM_top,
      ← ENNReal.ofReal_toReal hwG_mem2.eLpNorm_ne_top, ← ENNReal.ofReal_mul hM_top]
  obtain ⟨ns, vLim, hns_mono, hvLim_meas, hvLim_top, _, hweak⟩ :=
    exists_subseq_spacetime_weak_limit hT hM_top hM_two hv_meas hv_top hv_two
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ vLim t x / wG x
  have hw_meas : Measurable (Function.uncurry w) :=
    hvLim_meas.div ((continuous_gaussianWeight d).measurable.comp measurable_snd)
  have hv_ae_prod : ∀ j : ℕ, ∀ᵐ q ∂(volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)),
      |v (ns j) q.1 q.2| ≤ M_top * wG q.2 := fun j ↦ by
    have hmset : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin d) |
        |v (ns j) q.1 q.2| ≤ M_top * wG q.2} :=
      measurableSet_le (continuous_abs.measurable.comp (hv_meas (ns j)))
        (measurable_const.mul ((continuous_gaussianWeight d).measurable.comp measurable_snd))
    rw [volume_prod_restrict_Ioo_univ, Measure.ae_prod_iff_ae_ae hmset]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
    filter_upwards [hu'_ae_x (ns j) t] with x hx
    dsimp only [v]
    rw [abs_mul, abs_of_pos (gaussianWeight_pos x)]
    exact mul_le_mul_of_nonneg_right hx (gaussianWeight_pos x).le
  have hvLim_ae_bound := ae_abs_le_mul_gaussian_of_weak_limit hM_top (fun j ↦ hv_meas (ns j))
    hv_ae_prod hvLim_meas hvLim_top hweak
  have hw_top : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      eLpNorm (w t) ⊤ volume ≤ ENNReal.ofReal M_top := by
    have hw_ae_prod : ∀ᵐ q ∂(volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)),
        |w q.1 q.2| ≤ M_top := hvLim_ae_bound.mono fun q hq ↦ by
      dsimp only [w]
      rw [abs_div, abs_of_pos (gaussianWeight_pos q.2)]
      exact (div_le_iff₀ (gaussianWeight_pos q.2)).mpr hq
    have hmset : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin d) | |w q.1 q.2| ≤ M_top} :=
      measurableSet_le (continuous_abs.measurable.comp hw_meas) measurable_const
    rw [volume_prod_restrict_Ioo_univ, Measure.ae_prod_iff_ae_ae hmset] at hw_ae_prod
    filter_upwards [hw_ae_prod] with t ht
    have hsm : AEStronglyMeasurable (w t) volume :=
      (hw_meas.comp measurable_prodMk_left).aestronglyMeasurable
    rw [eLpNorm_exponent_top hsm]
    exact eLpNormEssSup_le_of_ae_bound (ht.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)
  refine ⟨w, hw_meas, ⟨M_top, hM_top, hw_top⟩,
    locallyIntegrableOn_Ioo_univ_of_integrableOn_compact fun K hK ↦
      integrableOn_Ioo_prod_compact_of_ae_eLpNorm_le ENNReal.HolderConjugate.one_top hw_meas
        ⟨M_top, hM_top, hw_top⟩ hK,
    locallyIntegrableOn_Ioo_univ_of_integrableOn_compact fun K hK ↦
      integrableOn_smul_Ioo_prod_compact_of_ae_eLpNorm_le ENNReal.HolderConjugate.one_top
        hb_meas hb_lp hw_meas ⟨M_top, hM_top, hw_top⟩ hK,
    fun φ hφ ↦ ?_⟩
  have hint_w := integrableOn_weakIntegrand_of_ae_eLpNorm_le ENNReal.HolderConjugate.one_top
    hb_meas hb_lp hw_meas ⟨M_top, hM_top, hw_top⟩ hφ
  have hu₀_seq_mem : ∀ m : ℕ, MemLp (u₀_seq m) ⊤ volume := fun m ↦
    (hu₀_top m).trans_lt hu₀.eLpNorm_lt_top
  obtain ⟨hu₀_init_int, hinit_tendsto⟩ :=
    tendsto_integral_init_mul_test_of_top hu₀ hu₀_seq_mem hu₀_tendsto hφ
  refine ⟨hint_w, hu₀_init_int, ?_⟩
  set K : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' tsupport φ
  have hK : IsCompact K := hφ.hasCompactSupport.isCompact.image continuous_snd
  obtain ⟨hc1, hc2, hzero, Cφ, hCφ0, hCφ1, hCφ2⟩ := testFunction_deriv_t_fderiv_x_props hφ
  let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := (Set.Ioo 0 T ×ˢ K).indicator fun q ↦
    (deriv (fun s ↦ φ (s, q.2)) q.1 + fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (b q.1 q.2)) / wG q.2
  have hg_int : IntegrableOn g (Set.Ioo 0 T ×ˢ Set.univ) volume := by
    by_cases hKne : K.Nonempty
    · have hinv_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (wG x)⁻¹) :=
        (continuous_gaussianWeight d).inv₀ fun x ↦ (gaussianWeight_pos x).ne'
      obtain ⟨x_max, -, hx_max⟩ := hK.exists_isMaxOn hKne hinv_cont.continuousOn
      set C_G : ℝ := max (wG x_max)⁻¹ 0
      have hone_eLp : ∀ᵐ _ ∂volume.restrict (Set.Ioo 0 T),
          eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) ⊤ volume ≤ ENNReal.ofReal 1 :=
        ae_of_all _ fun _ ↦ by
          rw [eLpNorm_exponent_top aestronglyMeasurable_const]
          exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ fun _ ↦ by norm_num)
      have hb_int : IntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ K) volume := by
        have hb1 := integrableOn_smul_Ioo_prod_compact_of_ae_eLpNorm_le
          ENNReal.HolderConjugate.one_top hb_meas hb_lp
          (u := fun _ _ ↦ (1 : ℝ)) measurable_const ⟨1, zero_le_one, hone_eLp⟩ hK
        simpa [Function.uncurry_def] using hb1
      have h1_int : IntegrableOn (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
          (Set.Ioo 0 T ×ˢ K) volume := by
        refine integrableOn_const ?_
        have hvol : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) (Set.Ioo 0 T ×ˢ K) =
            volume (Set.Ioo 0 T) * volume K := Measure.prod_prod _ _
        rw [hvol]
        exact (ENNReal.mul_lt_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
          hK.measure_lt_top).ne
      have hg_meas : Measurable g :=
        (((hc1.measurable.add ((continuous_fst.clm_apply continuous_snd).measurable.comp
          (hc2.measurable.prodMk hb_meas))).div
          ((continuous_gaussianWeight d).measurable.comp measurable_snd)).indicator
          (measurableSet_Ioo.prod hK.measurableSet))
      have hg_K : IntegrableOn g (Set.Ioo 0 T ×ˢ K) volume := by
        refine (((h1_int.const_mul Cφ).add (hb_int.norm.const_mul Cφ)).const_mul C_G).mono'
          hg_meas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hK.measurableSet)] with q hq
        simp only [g, Set.indicator_of_mem hq, div_eq_mul_inv, norm_mul, Real.norm_eq_abs,
          Pi.add_apply]
        rw [abs_of_pos (inv_pos.mpr (gaussianWeight_pos q.2))]
        have h12 : |deriv (fun s ↦ φ (s, q.2)) q.1 +
              fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (b q.1 q.2)| ≤
            Cφ * 1 + Cφ * ‖b q.1 q.2‖ := (abs_add_le _ _).trans (add_le_add
          ((hCφ1 q).trans_eq (mul_one Cφ).symm)
          ((Real.norm_eq_abs _ ▸ (ContinuousLinearMap.le_opNorm _ _)).trans
            (mul_le_mul_of_nonneg_right (hCφ2 q) (norm_nonneg _))))
        exact (mul_le_mul h12 ((hx_max hq.2).trans (le_max_left _ 0)) (inv_nonneg.mpr
          (gaussianWeight_pos q.2).le) (by positivity)).trans_eq (mul_comm _ C_G)
      have hInd : (Set.Ioo 0 T ×ˢ Set.univ).indicator g = (Set.Ioo 0 T ×ˢ K).indicator g := by
        ext q
        by_cases hqK : q ∈ Set.Ioo 0 T ×ˢ K
        · simp [hqK, hqK.1]
        · simp [g, hqK]
      refine (integrable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ)).mp ?_
      rw [hInd, integrable_indicator_iff (measurableSet_Ioo.prod hK.measurableSet)]
      exact hg_K
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      have hg0 : g = 0 := by ext q; simp [g, hKne]
      rw [hg0]; exact integrableOn_zero
  have hmul_eq : ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      ∀ q ∈ Set.Ioo 0 T ×ˢ Set.univ, (u q.1 q.2 * wG q.2) * g q =
        u q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u q.1 q.2 • b q.1 q.2) := fun u q hq ↦ by
    by_cases hqK : q.2 ∈ K
    · have hmem : q ∈ Set.Ioo 0 T ×ˢ K := ⟨hq.1, hqK⟩
      simp only [g, Set.indicator_of_mem hmem, div_eq_mul_inv]
      rw [mul_assoc, mul_left_comm (wG q.2), mul_inv_cancel₀ (gaussianWeight_pos q.2).ne',
        mul_one, map_smul, smul_eq_mul]; ring
    · have hnot : q ∉ Set.Ioo 0 T ×ˢ K := fun hk ↦ hqK hk.2
      obtain ⟨hz1, hz2⟩ := hzero q fun h ↦ hqK ⟨q, h, rfl⟩
      simp [g, hnot, hz1, hz2]
  have h_int_j : ∀ j : ℕ, (∫ q in Set.Ioo 0 T ×ˢ Set.univ, v (ns j) q.1 q.2 * g q) +
      ∫ x, u₀_seq (ns j) x * φ (0, x) = 0 := fun j ↦ by
    have heq : ∫ q in Set.Ioo 0 T ×ˢ Set.univ, v (ns j) q.1 q.2 * g q =
        ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          (u' (ns j) q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
            fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (u' (ns j) q.1 q.2 • b q.1 q.2)) :=
      setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ)
        (hmul_eq (u' (ns j)))
    rw [heq]; exact (hu'_cauchy (ns j) φ hφ).2.2
  have h_int_w : ∫ q in Set.Ioo 0 T ×ˢ Set.univ, vLim q.1 q.2 * g q =
      ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (w q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (w q.1 q.2 • b q.1 q.2)) :=
    setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun q hq ↦ by
      have hvL : vLim q.1 q.2 = w q.1 q.2 * wG q.2 := by
        dsimp only [w]; rw [div_mul_cancel₀ _ (gaussianWeight_pos q.2).ne']
      rw [hvL]; exact hmul_eq w q hq
  have htend : Tendsto (fun j ↦ (∫ q in Set.Ioo 0 T ×ˢ Set.univ, v (ns j) q.1 q.2 * g q) +
      ∫ x, u₀_seq (ns j) x * φ (0, x)) atTop
      (𝓝 ((∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        (w q.1 q.2 * deriv (fun s ↦ φ (s, q.2)) q.1 +
          fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (w q.1 q.2 • b q.1 q.2))) +
        ∫ x, u₀ x * φ (0, x))) := by
    rw [← h_int_w]
    exact (hweak g hg_int).add (hinit_tendsto.comp hns_mono.tendsto_atTop)
  exact tendsto_nhds_unique htend (by simpa only [h_int_j] using tendsto_const_nhds)

end CauchyTopExponent

end MeasureTheory.ContinuityTransportProof
