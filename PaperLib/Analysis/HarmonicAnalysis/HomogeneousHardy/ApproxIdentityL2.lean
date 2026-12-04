module

public import PaperLib.Analysis.HomogeneousHardy.HardySpace
public import PaperLib.Analysis.HarmonicAnalysis.HomogeneousHardy.WhitneyPartition

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.Regularization
import TauCeti.Analysis.Distribution.TemperedDistribution.Cutoff

/-!
# Approximate Identities and $L^2$-Representation of Tempered Distributions

This module establishes the radial maximal function, approximate identity pairing, $L^2$
representation theorem, and simultaneous almost-everywhere convergence of mollifications on the
CR Heisenberg group `CRHeisenberg n` needed for the Calderón–Zygmund decomposition of
$H^p(\mathbb{H}^n)$ (`0 < p ≤ 1`).

## Main results

- `PaperLib.CRHeisenberg.radialMaximalFn`: the radial maximal function
  $M_\Phi f(x) = \sup_{r > 0} |(f * \Phi_r)(x)|$ associated with `koranyiMollifier n`.
- `PaperLib.CRHeisenberg.enorm_distConv_koranyiMollifier_le_radialMaximalFn`,
  `PaperLib.CRHeisenberg.lowerSemicontinuous_radialMaximalFn`,
  `PaperLib.CRHeisenberg.measurable_radialMaximalFn`,
  `PaperLib.CRHeisenberg.radialMaximalFn_add_le`,
  `PaperLib.CRHeisenberg.radialMaximalFn_le_grandMaximalFn`: elementary properties and domination by
  `grandMaximalFn`.
- `PaperLib.CRHeisenberg.exists_l2_rep_of_radialMaximal_memLp`: any tempered distribution
  `g : TemperedDist n` with $M_\Phi g \in L^2(\mathbb{H}^n)$ is represented by a function
  $g_0 \in L^2(\mathbb{H}^n)$ with $\|g_0\|_{L^2} \le \|M_\Phi g\|_{L^2}$.
- `PaperLib.CRHeisenberg.exists_seq_distConv_tendsto_ae_of_l2`: for any $g_0, h_0 \in L^2$, there
  exists a positive sequence $r_m \to 0^+$ along which $(g_0 * \Phi_{r_m})(x) \to g_0(x)$ and
  $(h_0 * \Phi_{r_m})(x) \to h_0(x)$ for Haar-almost every $x \in \mathbb{H}^n$.

## References

- G. B. Folland and E. M. Stein, *Hardy Spaces on Homogeneous Groups*, Mathematical Notes **28**,
  Princeton University Press, Princeton, NJ, 1982, Chapters 1–3, `doi:10.1515/9780691222455`.
- E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*,
  Princeton Mathematical Series **43**, Princeton University Press, Princeton, NJ, 1993.

## Tags

Heisenberg group, approximate identity, radial maximal function, tempered distribution,
L2 representation
-/

public noncomputable section

open Complex CRHeisenberg Filter Function MeasureTheory Metric Set Topology
open scoped Distributions ENNReal NNReal Pointwise SchwartzMap

namespace PaperLib.CRHeisenberg

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin (2 * n + 1))

/-! ### 1. Radial Maximal Function -/

section RadialMaximal

/-- Radial maximal function $M_\Phi f(x) = \sup_{r > 0} |(f * \Phi_r)(x)|$ associated with the
normalized compactly supported Korányi mollifier `koranyiMollifier n`. -/
def radialMaximalFn (n : ℕ) (f : TemperedDist n) (x : CRHeisenberg n) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0 < r}, ‖distConv f (koranyiMollifier n) r.2 x‖ₑ

theorem radialMaximalFn_def (n : ℕ) (f : TemperedDist n) (x : CRHeisenberg n) :
    radialMaximalFn n f x =
      ⨆ r : {r : ℝ // 0 < r}, ‖distConv f (koranyiMollifier n) r.2 x‖ₑ := by rfl

theorem enorm_distConv_koranyiMollifier_le_radialMaximalFn {n : ℕ} (f : TemperedDist n)
    {r : ℝ} (hr : 0 < r) (x : CRHeisenberg n) :
    ‖distConv f (koranyiMollifier n) hr x‖ₑ ≤ radialMaximalFn n f x :=
  le_iSup (fun s : {r : ℝ // 0 < r} ↦
    ‖distConv f (koranyiMollifier n) s.2 x‖ₑ) ⟨r, hr⟩

theorem lowerSemicontinuous_radialMaximalFn (n : ℕ) (f : TemperedDist n) :
    LowerSemicontinuous (radialMaximalFn n f) :=
  lowerSemicontinuous_iSup fun r ↦
    ((continuous_distConv f (koranyiMollifier n) r.2).eNorm).lowerSemicontinuous

theorem measurable_radialMaximalFn (n : ℕ) (f : TemperedDist n) :
    Measurable (radialMaximalFn n f) :=
  (lowerSemicontinuous_radialMaximalFn n f).measurable

theorem radialMaximalFn_add_le (n : ℕ) (f₁ f₂ : TemperedDist n) (x : CRHeisenberg n) :
    radialMaximalFn n (f₁ + f₂) x ≤ radialMaximalFn n f₁ x + radialMaximalFn n f₂ x :=
  iSup_le fun r ↦ by
    rw [distConv_add]
    exact (eNorm_add_le _ _).trans (add_le_add
      (enorm_distConv_koranyiMollifier_le_radialMaximalFn f₁ r.2 x)
      (enorm_distConv_koranyiMollifier_le_radialMaximalFn f₂ r.2 x))

private lemma heisenbergSchwartzNorm_smul_real_le (n N : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (φ : SchwartzSpace n) :
    heisenbergSchwartzNorm n N ((c : ℂ) • φ) ≤ c * heisenbergSchwartzNorm n N φ := by
  rw [heisenbergSchwartzNorm_def]; refine ciSup_le fun k ↦ ciSup_le fun y ↦ ?_
  have hcomp : schwartzEval ((c : ℂ) • φ) ∘ (euclidCoords n).symm =
      c • (schwartzEval φ ∘ (euclidCoords n).symm) :=
    funext fun _ ↦ by simp [Complex.real_smul]
  have hsmooth : ContDiff ℝ (k : ℕ) (schwartzEval φ ∘ (euclidCoords n).symm) := by
    rw [show schwartzEval φ ∘ (euclidCoords n).symm = ⇑φ from
      funext (schwartzEval_comp_euclidCoords_symm φ)]; exact φ.smooth (k : ℕ)
  rw [hcomp, iteratedFDeriv_const_smul_apply hsmooth.contDiffAt, norm_smul,
    Real.norm_of_nonneg hc, ← mul_assoc, mul_comm ((1 + koranyiNorm y) ^ N) c, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_norm_iteratedFDeriv_le_heisenbergSchwartzNorm (Nat.le_of_lt_succ k.isLt) φ y) hc

theorem radialMaximalFn_le_grandMaximalFn (n N : ℕ) :
    ∃ C > 0, ∀ (f : TemperedDist n) (x : CRHeisenberg n),
      radialMaximalFn n f x ≤ ENNReal.ofReal C * grandMaximalFn n N f x := by
  let C : ℝ := max 1 (heisenbergSchwartzNorm n N (koranyiMollifier n))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let φ₀ : SchwartzSpace n := ((C⁻¹ : ℝ) : ℂ) • koranyiMollifier n
  have hφ₀_norm : heisenbergSchwartzNorm n N φ₀ ≤ 1 :=
    (heisenbergSchwartzNorm_smul_real_le n N (inv_nonneg.mpr hC_pos.le) _).trans
      ((mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr hC_pos.le)).trans_eq
        (inv_mul_cancel₀ hC_pos.ne'))
  refine ⟨C, hC_pos, fun f x ↦ iSup_le fun r ↦ ?_⟩
  have hsmul : koranyiMollifier n = (C : ℂ) • φ₀ := by
    dsimp only [φ₀]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hC_pos.ne',
      Complex.ofReal_one, one_smul]
  have hC_enorm : ‖(C : ℂ)‖ₑ = ENNReal.ofReal C := by
    rw [eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg hC_pos.le,
      ENNReal.ofReal_eq_coe_nnreal hC_pos.le]
  rw [hsmul, distConv_smul_right, eNorm_mul, hC_enorm]
  exact mul_le_mul_right (enorm_distConv_le_grandMaximalFn f hφ₀_norm r.2 x) _

end RadialMaximal

/-! ### 2. Compactness, Measure, and Affine Coordinate Helpers -/

section Helpers

private lemma separableSpace_crHeisenberg (n : ℕ) :
    TopologicalSpace.SeparableSpace (CRHeisenberg n) :=
  (euclidCoords n).symm.surjective.denseRange.separableSpace (euclidCoords n).symm.continuous

private lemma continuous_dilation_uncurry (n : ℕ) :
    Continuous (fun p : ℝ × CRHeisenberg n ↦ dilation p.1 p.2) := by
  have heq : (fun p : ℝ × CRHeisenberg n ↦ dilation p.1 p.2) =
      fun p ↦ (euclidCoords n).symm (dilationCLM n p.1 (euclidCoords n p.2)) := by
    funext p; rw [← euclidCoords_dilation, (euclidCoords n).symm_apply_apply]
  rw [heq]
  refine (euclidCoords n).symm.continuous.comp ?_
  have htoLp : (fun p : ℝ × CRHeisenberg n ↦ dilationCLM n p.1 (euclidCoords n p.2)) =
      fun p ↦ WithLp.toLp 2 (fun i : Fin (2 * n + 1) ↦
        p.1 ^ coordHomogWeight n i * euclidCoords n p.2 i) := by
    funext p; ext i; exact dilationCLM_apply p.1 (euclidCoords n p.2) i
  rw [htoLp]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (2 * n + 1) ↦ ℝ)).comp ?_
  exact continuous_pi fun i ↦ (continuous_fst.pow (coordHomogWeight n i)).mul
    ((PiLp.continuous_apply 2 _ i).comp ((euclidCoords n).continuous.comp continuous_snd))

private lemma continuous_dilation_fixed (n : ℕ) (r : ℝ) :
    Continuous (fun u : CRHeisenberg n ↦ dilation r u) :=
  (continuous_dilation_uncurry n).comp (continuous_const.prodMk continuous_id)

private lemma isCompact_closedBall_heisenberg {n : ℕ} (x₀ : CRHeisenberg n) (R : ℝ) :
    IsCompact (Metric.closedBall x₀ R) := by
  have himg : IsCompact (euclidCoords n '' Metric.closedBall x₀ R) :=
    (isCompact_closedBall (0 : Euc n) ((1 + koranyiNorm x₀ + max R 0) ^ 2)).of_isClosed_subset
      ((euclidCoords n).isClosed_image.mpr Metric.isClosed_closedBall) fun v ⟨y, hy, hvy⟩ ↦ by
        subst hvy; rw [Metric.mem_closedBall, dist_zero_right]
        have hdy : koranyiNorm (x₀⁻¹ * y) ≤ max R 0 := by
          have h1 : dist y x₀ ≤ R := Metric.mem_closedBall.mp hy
          rw [dist_comm, dist_def] at h1; exact h1.trans (le_max_left R 0)
        have hKy : koranyiNorm y ≤ koranyiNorm x₀ + max R 0 := by
          simpa using (koranyiNorm_mul_le x₀ (x₀⁻¹ * y)).trans (add_le_add_right hdy _)
        exact (norm_euclidCoords_le_sq_one_add_koranyiNorm y).trans
          (pow_le_pow_left₀ (by linarith [koranyiNorm_nonneg y]) (by linarith) 2)
  simpa [Set.image_image, (euclidCoords n).symm_apply_apply] using
    himg.image (euclidCoords n).symm.continuous

private lemma haarMeasure_closedBall_lt_top {n : ℕ} (x₀ : CRHeisenberg n) (R : ℝ) :
    HomogeneousGroup.haarMeasure (CRHeisenberg n) (Metric.closedBall x₀ R) < ⊤ := by
  let R' : ℝ := max 1 (R + 1)
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine (measure_mono (Metric.closedBall_subset_ball
    (by linarith [le_max_right 1 (R + 1)]))).trans_lt ?_
  rw [haarMeasure_ball x₀ hR'_pos]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (haarMeasure_closedBall_one_pos_and_ne_top n).2.lt_top)

private lemma isFiniteMeasure_comap_closedBall {n : ℕ} (x₀ : CRHeisenberg n) (R : ℝ) :
    IsFiniteMeasure (Measure.comap (Subtype.val : Metric.closedBall x₀ R → CRHeisenberg n)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n))) := by
  constructor
  have hmeas : MeasurableSet (Metric.closedBall x₀ R) := Metric.isClosed_closedBall.measurableSet
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs ↦ (MeasurableEmbedding.subtype_coe hmeas).measurableSet_image.mpr hs)
    _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
  exact haarMeasure_closedBall_lt_top x₀ R

private lemma measurePreserving_euclidCoords_symm (n : ℕ) :
    MeasurePreserving (euclidCoords n).symm (volume : Measure (Euc n))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
  ⟨(euclidCoords n).symm.continuous.measurable, map_euclidCoords_symm_volume n⟩

private lemma measurePreserving_euclidCoords (n : ℕ) :
    MeasurePreserving (euclidCoords n) (HomogeneousGroup.haarMeasure (CRHeisenberg n))
      (volume : Measure (Euc n)) := by
  refine ⟨(euclidCoords n).continuous.measurable, ?_⟩
  rw [← (measurePreserving_euclidCoords_symm n).map_eq, Measure.map_map
    (euclidCoords n).continuous.measurable (euclidCoords n).symm.continuous.measurable]
  rw [show ((euclidCoords n : CRHeisenberg n → Euc n) ∘ (euclidCoords n).symm) = id from
    funext fun v ↦ (euclidCoords n).apply_symm_apply v, Measure.map_id]

private lemma quasiMeasurePreserving_dilation {n : ℕ} {r : ℝ} (hr : 0 < r) :
    QuasiMeasurePreserving (fun u : CRHeisenberg n ↦ dilation r u)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  refine ⟨(continuous_dilation_fixed n r).measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [Measure.map_apply (continuous_dilation_fixed n r).measurable hs]
  have hcomp := HomogeneousGroup.lintegral_comp_dilation (G := CRHeisenberg n) hr
    (s.indicator (1 : CRHeisenberg n → ℝ≥0∞))
  simp_rw [homogeneousGroup_dilation_eq hr.le, homDim_eq] at hcomp
  have h1 : ∫⁻ y, s.indicator (1 : CRHeisenberg n → ℝ≥0∞) y ∂μ = 0 := by
    rw [lintegral_indicator_one hs, h0]
  have h2 : ∫⁻ u, s.indicator (1 : CRHeisenberg n → ℝ≥0∞) (dilation r u) ∂μ =
      μ ((fun u ↦ dilation r u) ⁻¹' s) := by
    rw [← lintegral_indicator_one ((continuous_dilation_fixed n r).measurable hs)]
    exact lintegral_congr fun u ↦ by by_cases hu : dilation r u ∈ s <;> simp [hu]
  rw [h1, h2, mul_zero] at hcomp; exact hcomp

private lemma ae_prod_mul_dilation_inv {n : ℕ} {r : ℝ} {f f' : CRHeisenberg n → ℂ}
    (hae : f =ᵐ[HomogeneousGroup.haarMeasure (CRHeisenberg n)] f') :
    ∀ᵐ p : CRHeisenberg n × CRHeisenberg n
      ∂(HomogeneousGroup.haarMeasure (CRHeisenberg n)).prod
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)),
      f (p.1 * (dilation r p.2)⁻¹) = f' (p.1 * (dilation r p.2)⁻¹) := by
  have : TopologicalSpace.SeparableSpace (CRHeisenberg n) := separableSpace_crHeisenberg n
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  obtain ⟨s, hs_sub, hs_meas, hs_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  let φ : CRHeisenberg n × CRHeisenberg n → CRHeisenberg n :=
    fun p ↦ p.1 * (dilation r p.2)⁻¹
  have hφ_meas : Measurable φ :=
    (continuous_fst.mul ((continuous_dilation_fixed n r).comp continuous_snd).inv).measurable
  have hpre_zero : (μ.prod μ) (φ ⁻¹' s) = 0 := by
    rw [Measure.prod_apply_symm (hφ_meas hs_meas)]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right (hφ_meas hs_meas))).mpr
      (.of_forall fun u ↦ ?_)
    exact ((measurePreserving_mul_right μ (dilation r u)⁻¹).measure_preimage
      hs_meas.nullMeasurableSet).trans hs_zero
  rw [ae_iff]; exact measure_mono_null (fun p hp ↦ hs_sub hp) hpre_zero

private lemma euclidCoords_one (n : ℕ) : euclidCoords n (1 : CRHeisenberg n) = 0 := by
  ext i; simp only [euclidCoords_apply, PiLp.zero_apply]
  generalize h : (coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (j | j) | ⟨⟩
  · simp [coords_re]
  · simp [coords_im]
  · rw [coords_vert]; rfl

private lemma euclidCoords_inv {n : ℕ} (u : CRHeisenberg n) :
    euclidCoords n u⁻¹ = -euclidCoords n u := by
  ext i; simp only [euclidCoords_apply, PiLp.neg_apply]
  generalize h : (coordIdxEquiv n).symm i = idx
  have hi := (Equiv.symm_apply_eq _).mp h; subst hi
  rcases idx with (j | j) | ⟨⟩
  · simp [coords_re]
  · simp [coords_im]
  · rw [coords_vert, coords_vert]; rfl

private lemma rightMulCLM_apply_eq {n : ℕ} (x₀ : CRHeisenberg n) (v : Euc n) :
    rightMulCLM x₀ v =
      euclidCoords n ((euclidCoords n).symm v * x₀) - euclidCoords n x₀ := by
  have h := euclidCoords_mul_right ((euclidCoords n).symm v) x₀
  rw [(euclidCoords n).apply_symm_apply] at h; exact eq_sub_of_add_eq h.symm

private lemma rightMulCLM_one (n : ℕ) :
    rightMulCLM (1 : CRHeisenberg n) = ContinuousLinearMap.id ℝ (Euc n) := by
  ext v; rw [rightMulCLM_apply_eq, mul_one, euclidCoords_one, sub_zero,
    (euclidCoords n).apply_symm_apply, ContinuousLinearMap.id_apply]

private lemma norm_op_le_sum_basis {n : ℕ} (L : Euc n →L[ℝ] Euc n) :
    ‖L‖ ≤ ∑ i : Fin (2 * n + 1), ‖L (EuclideanSpace.single i (1 : ℝ))‖ := by
  refine ContinuousLinearMap.opNorm_le_bound L
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  have hv : v = ∑ i : Fin (2 * n + 1), v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  calc ‖L v‖
      = ‖∑ i : Fin (2 * n + 1), v i • L (EuclideanSpace.single i (1 : ℝ))‖ := by
          conv_lhs => rw [hv]
          rw [map_sum]
          exact congrArg norm (Finset.sum_congr rfl fun i _ ↦ map_smul L (v i) _)
    _ ≤ ∑ i : Fin (2 * n + 1), ‖v i • L (EuclideanSpace.single i (1 : ℝ))‖ :=
          norm_sum_le _ _
    _ = ∑ i : Fin (2 * n + 1), ‖v i‖ * ‖L (EuclideanSpace.single i (1 : ℝ))‖ :=
          Finset.sum_congr rfl fun i _ ↦ norm_smul _ _
    _ ≤ ∑ i : Fin (2 * n + 1), ‖v‖ * ‖L (EuclideanSpace.single i (1 : ℝ))‖ := by
          gcongr with i _; exact PiLp.norm_apply_le v i
    _ = (∑ i : Fin (2 * n + 1), ‖L (EuclideanSpace.single i (1 : ℝ))‖) * ‖v‖ := by
          rw [← Finset.mul_sum, mul_comm]

private lemma continuous_rightMulCLM (n : ℕ) : Continuous (rightMulCLM (n := n)) := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [Metric.continuousAt_iff]; intro ε hε
  have hcomp : ∀ i : Fin (2 * n + 1),
      Continuous (fun x : CRHeisenberg n ↦ rightMulCLM x (EuclideanSpace.single i (1 : ℝ))) :=
    fun i ↦ by
      simp_rw [rightMulCLM_apply_eq]
      exact ((euclidCoords n).continuous.comp (continuous_const.mul continuous_id)).sub
        (euclidCoords n).continuous
  have hsum : Continuous (fun x : CRHeisenberg n ↦
      ∑ i : Fin (2 * n + 1),
        ‖(rightMulCLM x - rightMulCLM x₀) (EuclideanSpace.single i (1 : ℝ))‖) :=
    (Finset.induction_on (Finset.univ : Finset (Fin (2 * n + 1))) continuous_const
      fun a t ha ih ↦ by
        simp_rw [Finset.sum_insert ha]
        exact Continuous.add ((hcomp a).sub continuous_const).norm ih)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hsum.continuousAt ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hlt := hclose hx
  have h0 : (∑ i : Fin (2 * n + 1),
      ‖(rightMulCLM x₀ - rightMulCLM x₀) (EuclideanSpace.single i (1 : ℝ))‖) = 0 := by
    simp
  rw [h0, Real.dist_eq, sub_zero,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hlt
  rw [dist_eq_norm]
  exact (norm_op_le_sum_basis (rightMulCLM x - rightMulCLM x₀)).trans_lt hlt

private lemma koranyiMollifier_eq_zero_of_notMem_closedBall (n : ℕ) {u : CRHeisenberg n}
    (hu : u ∉ Metric.closedBall (1 : CRHeisenberg n) 1) :
    schwartzEval (koranyiMollifier n) u = 0 :=
  koranyiMollifier_eq_zero_of_one_le n (by
    have : ¬ koranyiNorm u ≤ 1 := by simpa [Metric.mem_closedBall, dist_one_right] using hu
    linarith)

private lemma koranyiMollifier_norm_eq_re (n : ℕ) (u : CRHeisenberg n) :
    ‖schwartzEval (koranyiMollifier n) u‖ = (schwartzEval (koranyiMollifier n) u).re := by
  have hnn := koranyiMollifier_real_nonneg n u
  conv_lhs => rw [(Complex.re_add_im (schwartzEval (koranyiMollifier n) u)).symm.trans
    (by simp [hnn.2] : _ = ((schwartzEval (koranyiMollifier n) u).re : ℂ))]
  rw [Complex.norm_real, Real.norm_of_nonneg hnn.1]

private lemma integral_koranyiMollifier_re (n : ℕ) :
    ∫ u : CRHeisenberg n, (schwartzEval (koranyiMollifier n) u).re
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) = 1 :=
  (Complex.reCLM.integral_comp_comm (integrable_schwartzEval (koranyiMollifier n))).trans
    ((congrArg Complex.re (integral_koranyiMollifier n)).trans Complex.one_re)

private lemma integral_koranyiMollifier_closedBall (n : ℕ) :
    ∫ u in Metric.closedBall (1 : CRHeisenberg n) 1, schwartzEval (koranyiMollifier n) u
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hu ↦ koranyiMollifier_eq_zero_of_notMem_closedBall n hu), integral_koranyiMollifier n]

private lemma integral_koranyiMollifier_re_closedBall (n : ℕ) :
    ∫ u in Metric.closedBall (1 : CRHeisenberg n) 1, (schwartzEval (koranyiMollifier n) u).re
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hu ↦ by rw [koranyiMollifier_eq_zero_of_notMem_closedBall n hu, Complex.zero_re]),
    integral_koranyiMollifier_re n]

private lemma ofReal_rpow_mul_neg {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ((r ^ a : ℝ) : ℂ) * ((r ^ (-a) : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero,
    Complex.ofReal_one]

private lemma integral_eq_rpow_mul_integral_dilation {n : ℕ} {r : ℝ} (hr : 0 < r)
    (f : CRHeisenberg n → ℂ) :
    ∫ v : CRHeisenberg n, f v ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      ((r ^ (homogDim n : ℝ) : ℝ) : ℂ) *
        ∫ u : CRHeisenberg n, f (dilation r u)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  have hdil := HomogeneousGroup.integral_comp_dilation (G := CRHeisenberg n) hr f
  simp_rw [homogeneousGroup_dilation_eq hr.le, homDim_eq, Complex.real_smul] at hdil
  rw [hdil, ← mul_assoc, ofReal_rpow_mul_neg hr (homogDim n : ℝ), one_mul]

private lemma distConv_of_l2_rep {n : ℕ} {g : TemperedDist n} {g₀ : CRHeisenberg n → ℂ}
    (hrep : ∀ ψ : SchwartzSpace n,
      g ψ = ∫ y : CRHeisenberg n, g₀ y * schwartzEval ψ y
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
    {r : ℝ} (hr : 0 < r) (x : CRHeisenberg n) :
    distConv g (koranyiMollifier n) hr x =
      ∫ u : CRHeisenberg n, schwartzEval (koranyiMollifier n) u * g₀ (x * (dilation r u)⁻¹)
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  rw [distConv_def, hrep (schwartzConvKernel (koranyiMollifier n) hr x)]
  simp_rw [schwartzEval_schwartzConvKernel]
  rw [← integral_mul_left_eq_self (μ := μ) (E := ℂ)
    (fun y ↦ g₀ y * (((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
      schwartzEval (koranyiMollifier n) (dilation r⁻¹ (y⁻¹ * x)))) x]
  have hinv : ∫ y : CRHeisenberg n,
      g₀ (x * y) * (((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
        schwartzEval (koranyiMollifier n) (dilation r⁻¹ ((x * y)⁻¹ * x))) ∂μ =
      ∫ v : CRHeisenberg n,
        g₀ (x * v⁻¹) * (((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
          schwartzEval (koranyiMollifier n) (dilation r⁻¹ v)) ∂μ := by
    rw [← MeasureTheory.integral_inv_eq_self (μ := μ)
      (fun v ↦ g₀ (x * v⁻¹) * (((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
        schwartzEval (koranyiMollifier n) (dilation r⁻¹ v)))]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only; rw [show (x * y)⁻¹ * x = y⁻¹ by group, inv_inv]
  rw [hinv, integral_eq_rpow_mul_integral_dilation hr, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_); dsimp only
  rw [dilation_dilation, inv_mul_cancel₀ hr.ne', dilation_one, MonoidHom.id_apply]
  have hpow := ofReal_rpow_mul_neg hr (homogDim n : ℝ)
  calc ((r ^ (homogDim n : ℝ) : ℝ) : ℂ) *
        (g₀ (x * (dilation r u)⁻¹) *
          (((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) * schwartzEval (koranyiMollifier n) u))
      = (((r ^ (homogDim n : ℝ) : ℝ) : ℂ) * ((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ)) *
          (schwartzEval (koranyiMollifier n) u * g₀ (x * (dilation r u)⁻¹)) := by ring
    _ = schwartzEval (koranyiMollifier n) u * g₀ (x * (dilation r u)⁻¹) := by
          rw [hpow, one_mul]

end Helpers

/-! ### 3. Approximate Identity Pairing for Compactly Supported Schwartz Functions -/

section ApproxIdentityPairing

private def rightMollifyFun (n : ℕ) {r : ℝ} (_hr : 0 < r) (ψ : SchwartzSpace n)
    (y : CRHeisenberg n) : ℂ :=
  ∫ u : CRHeisenberg n, schwartzEval (koranyiMollifier n) u * schwartzEval ψ (y * dilation r u)
    ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)

private lemma rightMollifyFun_eq_conv_integral (n : ℕ) {r : ℝ} (hr : 0 < r)
    (ψ : SchwartzSpace n) (y : CRHeisenberg n) :
    rightMollifyFun n hr ψ y =
      ∫ x : CRHeisenberg n,
        schwartzEval ψ x * schwartzEval (schwartzConvKernel (koranyiMollifier n) hr x) y
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  dsimp only [rightMollifyFun]
  simp_rw [schwartzEval_schwartzConvKernel]
  conv_rhs =>
    rw [← integral_mul_left_eq_self (μ := μ) (E := ℂ)
      (fun x ↦ schwartzEval ψ x * (((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
        schwartzEval (koranyiMollifier n) (dilation r⁻¹ (y⁻¹ * x)))) y,
      integral_eq_rpow_mul_integral_dilation hr, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  have hmul : y⁻¹ * (y * dilation r u) = dilation r u := by group
  have hdil_cancel : dilation r⁻¹ (dilation r u) = u := by
    rw [dilation_dilation, inv_mul_cancel₀ hr.ne', dilation_one, MonoidHom.id_apply]
  rw [hmul, hdil_cancel]
  have hpow := ofReal_rpow_mul_neg hr (homogDim n : ℝ)
  calc schwartzEval (koranyiMollifier n) u * schwartzEval ψ (y * dilation r u)
      = (((r ^ (homogDim n : ℝ) : ℝ) : ℂ) * ((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ)) *
          (schwartzEval (koranyiMollifier n) u * schwartzEval ψ (y * dilation r u)) := by
            rw [hpow, one_mul]
    _ = ((r ^ (homogDim n : ℝ) : ℝ) : ℂ) *
          (schwartzEval ψ (y * dilation r u) *
            (((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ) *
              schwartzEval (koranyiMollifier n) u)) := by ring

private lemma iteratedFDeriv_affine_comp {n : ℕ} (k : ℕ) {f : Euc n → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (L : Euc n →L[ℝ] Euc n) (b v : Euc n) :
    iteratedFDeriv ℝ k (fun w : Euc n ↦ f (L w + b)) v =
      (iteratedFDeriv ℝ k f (L v + b)).compContinuousLinearMap (fun _ ↦ L) := by
  have h1 : (fun w : Euc n ↦ f (L w + b)) = (fun w : Euc n ↦ f (w + b)) ∘ L := rfl
  have hf_add : ContDiff ℝ (⊤ : ℕ∞) (fun w : Euc n ↦ f (w + b)) :=
    hf.comp (contDiff_id.add contDiff_const)
  rw [h1, L.iteratedFDeriv_comp_right hf_add v (mod_cast le_top)]
  congr 1
  exact iteratedFDeriv_comp_add_right k b (L v)

private lemma continuous_compCLM_diag {n : ℕ} (k : ℕ) {Y : Type*}
    [TopologicalSpace Y] {M : Y → Euc n [×k]→L[ℝ] ℂ} (hM : Continuous M)
    {L : Y → Euc n →L[ℝ] Euc n} (hL : Continuous L) :
    Continuous (fun y : Y ↦ (M y).compContinuousLinearMap (fun _ ↦ L y)) := by
  let compCML := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
    ℝ (fun _ : Fin k ↦ Euc n) (fun _ : Fin k ↦ Euc n) ℂ
  have hpi : Continuous (fun y : Y ↦ compCML (fun _ : Fin k ↦ L y)) :=
    compCML.cont.comp (continuous_pi fun _ ↦ hL)
  exact isBoundedBilinearMap_apply.continuous.comp (hpi.prodMk hM)

private lemma rightMollify_smooth_and_deriv {n : ℕ} {r : ℝ} (hr : 0 < r)
    (ψ : SchwartzSpace n) :
    ContDiff ℝ (⊤ : ℕ∞) (rightMollifyFun n hr ψ ∘ (euclidCoords n).symm) ∧
    ∀ (k : ℕ) (v : Euc n),
      iteratedFDeriv ℝ k (rightMollifyFun n hr ψ ∘ (euclidCoords n).symm) v =
        ∫ u in Metric.closedBall (1 : CRHeisenberg n) 1,
          schwartzEval (koranyiMollifier n) u •
            ((iteratedFDeriv ℝ k (ψ : Euc n → ℂ)
              (euclidCoords n ((euclidCoords n).symm v * dilation r u))).compContinuousLinearMap
              (fun _ ↦ rightMulCLM (dilation r u)))
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let B : Set (CRHeisenberg n) := Metric.closedBall (1 : CRHeisenberg n) 1
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall_heisenberg 1 1)
  let μB : Measure B := Measure.comap Subtype.val μ
  have : IsFiniteMeasure μB := isFiniteMeasure_comap_closedBall 1 1
  let F : B → Euc n → ℂ := fun u v ↦
    schwartzEval (koranyiMollifier n) u.1 *
      ψ (euclidCoords n ((euclidCoords n).symm v * dilation r u.1))
  have hF_fun : ∀ u : B, F u = schwartzEval (koranyiMollifier n) u.1 •
      fun w ↦ ψ (rightMulCLM (dilation r u.1) w + euclidCoords n (dilation r u.1)) :=
    fun u ↦ by
      funext w; simp only [F, Pi.smul_apply, smul_eq_mul]; congr 2
      have h := euclidCoords_mul_right ((euclidCoords n).symm w) (dilation r u.1)
      rwa [(euclidCoords n).apply_symm_apply] at h
  have hF_eq : (rightMollifyFun n hr ψ ∘ (euclidCoords n).symm) =
      fun v ↦ ∫ u : B, F u v ∂μB := by
    funext v; change rightMollifyFun n hr ψ ((euclidCoords n).symm v) = _
    dsimp only [rightMollifyFun]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)
      (fun u hu ↦ by rw [koranyiMollifier_eq_zero_of_notMem_closedBall n hu, zero_mul]),
      ← MeasureTheory.integral_subtype_comap hB_meas]; rfl
  have hF_deriv : ∀ (k : ℕ) (u : B) (v : Euc n),
      iteratedFDeriv ℝ k (F u) v =
        schwartzEval (koranyiMollifier n) u.1 •
          ((iteratedFDeriv ℝ k (ψ : Euc n → ℂ)
            (euclidCoords n ((euclidCoords n).symm v * dilation r u.1))).compContinuousLinearMap
            (fun _ ↦ rightMulCLM (dilation r u.1))) := fun k u v ↦ by
    rw [hF_fun u]
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun w : Euc n ↦
        ψ (rightMulCLM (dilation r u.1) w + euclidCoords n (dilation r u.1))) :=
      (ψ.smooth ⊤).comp ((rightMulCLM (dilation r u.1)).contDiff.add contDiff_const)
    rw [iteratedFDeriv_const_smul_apply (hcd.contDiffAt.of_le (by simp)),
      iteratedFDeriv_affine_comp k (ψ.smooth ⊤)]
    have heq := euclidCoords_mul_right ((euclidCoords n).symm v) (dilation r u.1)
    rw [(euclidCoords n).apply_symm_apply] at heq; rw [← heq]
  have hF_cd : ∀ u : B, ContDiffOn ℝ (⊤ : ℕ∞) (F u) Set.univ := fun u ↦ by
    rw [hF_fun u]
    exact (contDiff_const.smul ((ψ.smooth ⊤).comp
      ((rightMulCLM (dilation r u.1)).contDiff.add contDiff_const))).contDiffOn
  have hjets : ∀ k : ℕ, ContinuousOn (fun p : B × Euc n ↦ iteratedFDeriv ℝ k (F p.1) p.2)
      (Set.univ ×ˢ Set.univ) := fun k ↦ by
    rw [Set.univ_prod_univ, continuousOn_univ]; simp_rw [hF_deriv k]
    have hΦ : Continuous (fun p : B × Euc n ↦ schwartzEval (koranyiMollifier n) p.1.1) :=
      ((koranyiMollifier n).continuous.comp (euclidCoords n).continuous).comp
        (continuous_subtype_val.comp continuous_fst)
    have harg : Continuous (fun p : B × Euc n ↦
        euclidCoords n ((euclidCoords n).symm p.2 * dilation r p.1.1)) :=
      (euclidCoords n).continuous.comp
        (((euclidCoords n).symm.continuous.comp continuous_snd).mul
          ((continuous_dilation_fixed n r).comp (continuous_subtype_val.comp continuous_fst)))
    have hM : Continuous (fun p : B × Euc n ↦
        iteratedFDeriv ℝ k (ψ : Euc n → ℂ)
          (euclidCoords n ((euclidCoords n).symm p.2 * dilation r p.1.1))) :=
      ((ψ.smooth ⊤).continuous_iteratedFDeriv (m := k) (by simp)).comp harg
    have hL : Continuous (fun p : B × Euc n ↦ rightMulCLM (dilation r p.1.1)) :=
      (continuous_rightMulCLM n).comp
        ((continuous_dilation_fixed n r).comp (continuous_subtype_val.comp continuous_fst))
    exact hΦ.smul (continuous_compCLM_diag k hM hL)
  refine ⟨?_, fun k v ↦ ?_⟩
  · rw [hF_eq, ← contDiffOn_univ]
    exact TauCeti.contDiffOn_integral_of_continuous_jets (μ := μB) isOpen_univ hF_cd hjets
  · rw [hF_eq, TauCeti.iteratedFDeriv_integral_of_continuous_jets (μ := μB)
      isOpen_univ hF_cd hjets k (Set.mem_univ v)]
    simp_rw [hF_deriv k]
    exact MeasureTheory.integral_subtype_comap hB_meas
      (fun u : CRHeisenberg n ↦ schwartzEval (koranyiMollifier n) u •
        ((iteratedFDeriv ℝ k (ψ : Euc n → ℂ)
          (euclidCoords n ((euclidCoords n).symm v * dilation r u))).compContinuousLinearMap
          (fun _ ↦ rightMulCLM (dilation r u))))

private lemma rightMollifyFun_eq_zero_of_gt {n : ℕ} {r R : ℝ} (hr : 0 < r)
    {ψ : SchwartzSpace n} (hR : tsupport (ψ : Euc n → ℂ) ⊆ Metric.closedBall (0 : Euc n) R)
    {y : CRHeisenberg n} (hy : 1 + max 0 R + r < koranyiNorm y) :
    rightMollifyFun n hr ψ y = 0 := by
  dsimp only [rightMollifyFun]
  refine integral_eq_zero_of_ae (.of_forall fun u ↦ ?_)
  dsimp only
  by_cases hu : koranyiNorm u < 1
  · have htri := koranyiNorm_mul_le (y * dilation r u) (dilation r u)⁻¹
    have hmul : (y * dilation r u) * (dilation r u)⁻¹ = y := by group
    rw [hmul, koranyiNorm_inv, koranyiNorm_dilation, abs_of_pos hr] at htri
    have hnorm : R < ‖euclidCoords n (y * dilation r u)‖ := by
      nlinarith [koranyiNorm_le_one_add_norm_euclidCoords (y * dilation r u), le_max_right 0 R]
    have hnot : euclidCoords n (y * dilation r u) ∉ tsupport (ψ : Euc n → ℂ) := fun hm ↦ by
      have hle := hR hm; rw [Metric.mem_closedBall, dist_zero_right] at hle; linarith
    change schwartzEval (koranyiMollifier n) u * ψ (euclidCoords n (y * dilation r u)) = 0
    rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  · change schwartzEval (koranyiMollifier n) u * schwartzEval ψ (y * dilation r u) = 0
    rw [koranyiMollifier_eq_zero_of_one_le n (not_lt.mp hu), zero_mul]

private lemma hasCompactSupport_rightMollify {n : ℕ} {r : ℝ} (hr : 0 < r)
    {ψ : SchwartzSpace n} (hψ : HasCompactSupport (ψ : Euc n → ℂ)) :
    HasCompactSupport (rightMollifyFun n hr ψ ∘ (euclidCoords n).symm) := by
  obtain ⟨R, hR⟩ := hψ.isCompact.isBounded.subset_closedBall (0 : Euc n)
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall_heisenberg (1 : CRHeisenberg n) (1 + max 0 R + r)).image
      (euclidCoords n).continuous) ?_
  intro v hv
  rw [Function.mem_support, Function.comp_apply] at hv
  let y := (euclidCoords n).symm v
  have hv_eq : v = euclidCoords n y := ((euclidCoords n).apply_symm_apply v).symm
  rw [hv_eq]
  refine ⟨y, ?_, rfl⟩
  rw [Metric.mem_closedBall, CRHeisenberg.dist_one_right]
  by_contra hgt
  exact hv (rightMollifyFun_eq_zero_of_gt hr hR (not_le.mp hgt))

private def rightMollify (n : ℕ) {r : ℝ} (hr : 0 < r) (ψ : SchwartzSpace n)
    (hψ : HasCompactSupport (ψ : Euc n → ℂ)) : SchwartzSpace n :=
  schwartzOfContDiffCompact (rightMollifyFun n hr ψ)
    (rightMollify_smooth_and_deriv hr ψ).1 (hasCompactSupport_rightMollify hr hψ)

private lemma rightMollify_apply (n : ℕ) {r : ℝ} (hr : 0 < r) (ψ : SchwartzSpace n)
    (hψ : HasCompactSupport (ψ : Euc n → ℂ)) (v : Euc n) :
    (rightMollify n hr ψ hψ) v = rightMollifyFun n hr ψ ((euclidCoords n).symm v) := by
  rw [← schwartzEval_comp_euclidCoords_symm, rightMollify, schwartzEval_schwartzOfContDiffCompact]

private lemma integral_distConv_koranyiMollifier_eq_of_hasCompactSupport {n : ℕ}
    (g : TemperedDist n) {r : ℝ} (hr : 0 < r) {ψ : SchwartzSpace n}
    (hψ : HasCompactSupport (ψ : Euc n → ℂ)) :
    ∫ x : CRHeisenberg n,
      distConv g (koranyiMollifier n) hr x * schwartzEval ψ x
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) =
      g (rightMollify n hr ψ hψ) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  obtain ⟨R, hR⟩ := hψ.isCompact.isBounded.subset_closedBall (0 : Euc n)
  let R₀ : ℝ := max 1 (1 + R)
  let Xset : Set (CRHeisenberg n) := Metric.closedBall (1 : CRHeisenberg n) R₀
  have hX_meas : MeasurableSet Xset := Metric.isClosed_closedBall.measurableSet
  have : CompactSpace Xset := isCompact_iff_compactSpace.mp (isCompact_closedBall_heisenberg 1 R₀)
  let μX : Measure Xset := Measure.comap Subtype.val μ
  have : IsFiniteMeasure μX := isFiniteMeasure_comap_closedBall 1 R₀
  have hψ_zero_outside : ∀ x ∉ Xset, schwartzEval ψ x = 0 := fun x hx ↦ by
    have hgt : R₀ < koranyiNorm x := by
      simpa [Xset, Metric.mem_closedBall, CRHeisenberg.dist_one_right] using hx
    have hnorm : R < ‖euclidCoords n x‖ := by
      linarith [koranyiNorm_le_one_add_norm_euclidCoords x, le_max_right 1 (1 + R)]
    have hnot : euclidCoords n x ∉ tsupport (ψ : Euc n → ℂ) := fun hm ↦ by
      have hle := hR hm; rw [Metric.mem_closedBall, dist_zero_right] at hle; linarith
    rw [schwartzEval_def]
    exact image_eq_zero_of_notMem_tsupport hnot
  let Kset : Set (Euc n) :=
    euclidCoords n '' Metric.closedBall (1 : CRHeisenberg n) (R₀ + r + 1)
  have hK_compact : IsCompact Kset :=
    (isCompact_closedBall_heisenberg (1 : CRHeisenberg n) (R₀ + r + 1)).image
      (euclidCoords n).continuous
  let K : TopologicalSpace.Compacts (Euc n) := ⟨Kset, hK_compact⟩
  have hsupp_fX : ∀ x : Xset,
      support (schwartzEval ψ x.1 • schwartzConvKernel (koranyiMollifier n) hr x.1 :
        Euc n → ℂ) ⊆ Kset := fun x v hv ↦ by
    rw [Function.mem_support] at hv
    let y := (euclidCoords n).symm v
    have hv_eq : v = euclidCoords n y := ((euclidCoords n).apply_symm_apply v).symm
    rw [hv_eq]
    refine ⟨y, ?_, rfl⟩
    rw [Metric.mem_closedBall, CRHeisenberg.dist_one_right]
    by_contra hgt
    push Not at hgt
    apply hv
    rw [Pi.smul_apply, smul_eq_mul, hv_eq, ← schwartzEval_def, schwartzEval_schwartzConvKernel]
    have hxK : koranyiNorm x.1 ≤ R₀ := by
      have hx2 := x.2; rwa [Metric.mem_closedBall, CRHeisenberg.dist_one_right] at hx2
    have htri := koranyiNorm_mul_le x.1 (y⁻¹ * x.1)⁻¹
    have hmul : x.1 * (y⁻¹ * x.1)⁻¹ = y := by group
    rw [hmul, koranyiNorm_inv] at htri
    have hge_one : 1 ≤ koranyiNorm (dilation r⁻¹ (y⁻¹ * x.1)) := by
      rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hr)]
      have : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
      nlinarith [inv_pos.mpr hr]
    rw [koranyiMollifier_eq_zero_of_one_le n hge_one, mul_zero, mul_zero]
  let fX : Xset → 𝓓((⊤ : TopologicalSpace.Opens (Euc n)), ℂ) := fun x ↦
    { toFun := (schwartzEval ψ x.1 • schwartzConvKernel (koranyiMollifier n) hr x.1 :
        SchwartzSpace n)
      contDiff' :=
        (schwartzEval ψ x.1 • schwartzConvKernel (koranyiMollifier n) hr x.1).smooth ⊤
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact hK_compact (hsupp_fX x)
      tsupport_subset' := fun _ _ ↦ trivial }
  have hfK : ∀ x : Xset, tsupport (fX x : Euc n → ℂ) ⊆ K :=
    fun x ↦ closure_minimal (hsupp_fX x) hK_compact.isClosed
  have hf_jets : ∀ k : ℕ, Continuous fun p : Xset × Euc n ↦
      iteratedFDeriv ℝ k (fX p.1 : Euc n → ℂ) p.2 := fun k ↦ by
    let Lr : CRHeisenberg n → (Euc n →L[ℝ] Euc n) := fun x ↦
      (dilationCLM n r⁻¹).comp ((rightMulCLM x).comp (-ContinuousLinearMap.id ℝ (Euc n)))
    let br : CRHeisenberg n → Euc n := fun x ↦ dilationCLM n r⁻¹ (euclidCoords n x)
    have haff : ∀ (x : CRHeisenberg n) (w : Euc n),
        euclidCoords n (dilation r⁻¹ (((euclidCoords n).symm w)⁻¹ * x)) = Lr x w + br x :=
      fun x w ↦ by
        rw [euclidCoords_dilation, euclidCoords_mul_right, euclidCoords_inv,
          (euclidCoords n).apply_symm_apply, map_add]
        simp [Lr, br]
    have hderiv : ∀ (p : Xset × Euc n),
        iteratedFDeriv ℝ k (fX p.1 : Euc n → ℂ) p.2 =
          (schwartzEval ψ p.1.1 * ((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ)) •
            ((iteratedFDeriv ℝ k (koranyiMollifier n : Euc n → ℂ)
              (Lr p.1.1 p.2 + br p.1.1)).compContinuousLinearMap
              (fun _ ↦ Lr p.1.1)) := fun p ↦ by
      have hfun : (fX p.1 : Euc n → ℂ) =
          (schwartzEval ψ p.1.1 * ((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ)) •
            fun w ↦ (koranyiMollifier n : Euc n → ℂ) (Lr p.1.1 w + br p.1.1) := by
        funext w
        have h1 : (fX p.1 : Euc n → ℂ) w =
            schwartzEval ψ p.1.1 *
              schwartzEval (schwartzConvKernel (koranyiMollifier n) hr p.1.1)
                ((euclidCoords n).symm w) := by
          change (schwartzEval ψ p.1.1 • schwartzConvKernel (koranyiMollifier n) hr p.1.1) w = _
          rw [smul_apply, smul_eq_mul, schwartzEval_comp_euclidCoords_symm]
        rw [h1, schwartzEval_schwartzConvKernel]
        simp_rw [schwartzEval_def, haff]
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [hfun]
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun w : Euc n ↦
          (koranyiMollifier n : Euc n → ℂ) (Lr p.1.1 w + br p.1.1)) :=
        ((koranyiMollifier n).smooth ⊤).comp ((Lr p.1.1).contDiff.add contDiff_const)
      rw [iteratedFDeriv_const_smul_apply (hcd.contDiffAt.of_le (by simp)),
        iteratedFDeriv_affine_comp k ((koranyiMollifier n).smooth ⊤)]
    simp_rw [hderiv]
    have hLr_cont : Continuous (fun p : Xset × Euc n ↦ Lr p.1.1) := by
      have h1 : Continuous (fun x : CRHeisenberg n ↦
          (rightMulCLM x).comp (-ContinuousLinearMap.id ℝ (Euc n))) :=
        ((ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n)).flip
          (-ContinuousLinearMap.id ℝ (Euc n))).continuous.comp (continuous_rightMulCLM n)
      exact ((ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n)
        (dilationCLM n r⁻¹)).continuous.comp h1).comp
          (continuous_subtype_val.comp continuous_fst)
    have hbr_cont : Continuous (fun p : Xset × Euc n ↦ br p.1.1) :=
      ((dilationCLM n r⁻¹).continuous.comp (euclidCoords n).continuous).comp
        (continuous_subtype_val.comp continuous_fst)
    have harg_cont : Continuous (fun p : Xset × Euc n ↦ Lr p.1.1 p.2 + br p.1.1) :=
      (isBoundedBilinearMap_apply.continuous.comp (hLr_cont.prodMk continuous_snd)).add hbr_cont
    have hsc : Continuous (fun p : Xset × Euc n ↦
        schwartzEval ψ p.1.1 * ((r ^ (-(homogDim n : ℝ)) : ℝ) : ℂ)) :=
      ((ψ.continuous.comp (euclidCoords n).continuous).comp
        (continuous_subtype_val.comp continuous_fst)).mul continuous_const
    have hM : Continuous (fun p : Xset × Euc n ↦
        iteratedFDeriv ℝ k (koranyiMollifier n : Euc n → ℂ) (Lr p.1.1 p.2 + br p.1.1)) :=
      (((koranyiMollifier n).smooth ⊤).continuous_iteratedFDeriv (m := k) (by simp)).comp
        harg_cont
    exact hsc.smul (continuous_compCLM_diag k hM hLr_cont)
  have hrm_coe : (rightMollify n hr ψ hψ : Euc n → ℂ) =
      rightMollifyFun n hr ψ ∘ (euclidCoords n).symm :=
    funext (rightMollify_apply n hr ψ hψ)
  let ψD : 𝓓((⊤ : TopologicalSpace.Opens (Euc n)), ℂ) :=
    { toFun := (rightMollify n hr ψ hψ : Euc n → ℂ)
      contDiff' := (rightMollify n hr ψ hψ).smooth ⊤
      hasCompactSupport' := hrm_coe ▸ hasCompactSupport_rightMollify hr hψ
      tsupport_subset' := fun _ _ ↦ trivial }
  have hψD_eq : ∀ v : Euc n,
      (ψD : Euc n → ℂ) v = ∫ x : Xset, (fX x : Euc n → ℂ) v ∂μX := fun v ↦ by
    have h1 : (ψD : Euc n → ℂ) v = rightMollifyFun n hr ψ ((euclidCoords n).symm v) :=
      rightMollify_apply n hr ψ hψ v
    rw [h1, rightMollifyFun_eq_conv_integral n hr ψ,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Xset)
        (fun x hx ↦ by rw [hψ_zero_outside x hx, zero_mul]),
      ← MeasureTheory.integral_subtype_comap hX_meas]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change schwartzEval ψ x.1 *
      schwartzEval (schwartzConvKernel (koranyiMollifier n) hr x.1) ((euclidCoords n).symm v) =
      (schwartzEval ψ x.1 • schwartzConvKernel (koranyiMollifier n) hr x.1) v
    rw [smul_apply, smul_eq_mul, schwartzEval_comp_euclidCoords_symm]
  have hcomm := Distribution.complexPairing_eq_integral_of_continuous_iteratedFDeriv
    (TemperedDistribution.toDistribution (⊤ : TopologicalSpace.Opens (Euc n)) g)
    (K := K) (fun _ _ ↦ trivial) hfK hf_jets (ψ := ψD) hψD_eq
  rw [Distribution.complexPairing_toDistribution] at hcomm
  have htoS_ψD : TestFunction.toSchwartzMapCLM ℝ ψD = rightMollify n hr ψ hψ := by
    ext v; exact TestFunction.toSchwartzMapCLM_apply ψD v
  rw [htoS_ψD] at hcomm
  rw [hcomm, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Xset)
      (fun x hx ↦ by rw [hψ_zero_outside x hx, mul_zero]),
    ← MeasureTheory.integral_subtype_comap hX_meas]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Distribution.complexPairing_toDistribution]
  have htoS_fX : TestFunction.toSchwartzMapCLM ℝ (fX x) =
      schwartzEval ψ x.1 • schwartzConvKernel (koranyiMollifier n) hr x.1 := by
    ext v; exact TestFunction.toSchwartzMapCLM_apply (fX x) v
  rw [htoS_fX, map_smul, smul_eq_mul, mul_comm, distConv_def]

private lemma tendsto_rightMollify_of_hasCompactSupport {n : ℕ} {ψ : SchwartzSpace n}
    (hψ : HasCompactSupport (ψ : Euc n → ℂ)) :
    Tendsto (fun r : {r : ℝ // 0 < r} ↦ rightMollify n r.2 ψ hψ)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 ψ) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let B : Set (CRHeisenberg n) := Metric.closedBall (1 : CRHeisenberg n) 1
  have hB_compact : IsCompact B := isCompact_closedBall_heisenberg 1 1
  rw [(schwartz_withSeminorms ℝ (Euc n) ℂ).tendsto_nhds]
  rintro ⟨k, l⟩ ε hε
  obtain ⟨R, hR⟩ := hψ.isCompact.isBounded.subset_closedBall (0 : Euc n)
  let R₀ : ℝ := max 0 R
  let K : Set (Euc n) :=
    euclidCoords n '' Metric.closedBall (1 : CRHeisenberg n) (1 + R₀ + 1)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall_heisenberg (1 : CRHeisenberg n) (1 + R₀ + 1)).image
      (euclidCoords n).continuous
  obtain ⟨MK, hMK⟩ := hK_compact.isBounded.subset_closedBall (0 : Euc n)
  let BK : ℝ := max 1 (max 0 MK) ^ k
  have hBK_pos : 0 < BK := by positivity
  have hsupp_sub : ∀ (r : ℝ) (hr : 0 < r) (_hr1 : r ≤ 1) (v : Euc n), v ∉ K →
      iteratedFDeriv ℝ l (⇑(rightMollify n hr ψ hψ - ψ)) v = 0 := by
    intro r hr hr1 v hv
    have hev : (⇑(rightMollify n hr ψ hψ - ψ)) =ᶠ[𝓝 v] 0 := by
      filter_upwards [hK_compact.isClosed.isOpen_compl.mem_nhds hv] with w hw
      let y := (euclidCoords n).symm w
      have hw_eq : w = euclidCoords n y := ((euclidCoords n).apply_symm_apply w).symm
      have hy_gt : 1 + R₀ + 1 < koranyiNorm y := by
        by_contra hle
        have hy_mem : y ∈ Metric.closedBall (1 : CRHeisenberg n) (1 + R₀ + 1) := by
          simpa [Metric.mem_closedBall, CRHeisenberg.dist_one_right] using not_lt.mp hle
        exact hw ⟨y, hy_mem, hw_eq.symm⟩
      have h1 : (rightMollify n hr ψ hψ) w = 0 := by
        rw [rightMollify_apply]; exact rightMollifyFun_eq_zero_of_gt hr hR (by linarith)
      have h2 : ψ w = 0 := by
        have hnot : w ∉ tsupport (ψ : Euc n → ℂ) := fun hm ↦ by
          have hle : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hm
          have hKy := koranyiNorm_le_one_add_norm_euclidCoords y
          rw [← hw_eq] at hKy; linarith [le_max_right 0 R]
        exact image_eq_zero_of_notMem_tsupport hnot
      change (rightMollify n hr ψ hψ) w - ψ w = 0
      rw [h1, h2, sub_self]
    exact ((hev.iteratedFDeriv ℝ l).eq_of_nhds).trans (by simp)
  let G : ℝ × Euc n × CRHeisenberg n → (Euc n [×l]→L[ℝ] ℂ) := fun p ↦
    ((iteratedFDeriv ℝ l (ψ : Euc n → ℂ)
      (euclidCoords n ((euclidCoords n).symm p.2.1 * dilation p.1 p.2.2))).compContinuousLinearMap
      (fun _ ↦ rightMulCLM (dilation p.1 p.2.2))) -
    iteratedFDeriv ℝ l (ψ : Euc n → ℂ) p.2.1
  have hG_cont : Continuous G := by
    have hdil : Continuous (fun p : ℝ × Euc n × CRHeisenberg n ↦ dilation p.1 p.2.2) :=
      (continuous_dilation_uncurry n).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have harg : Continuous (fun p : ℝ × Euc n × CRHeisenberg n ↦
        euclidCoords n ((euclidCoords n).symm p.2.1 * dilation p.1 p.2.2)) :=
      (euclidCoords n).continuous.comp
        (((euclidCoords n).symm.continuous.comp (continuous_fst.comp continuous_snd)).mul hdil)
    have hM : Continuous (fun p : ℝ × Euc n × CRHeisenberg n ↦
        iteratedFDeriv ℝ l (ψ : Euc n → ℂ)
          (euclidCoords n ((euclidCoords n).symm p.2.1 * dilation p.1 p.2.2))) :=
      ((ψ.smooth ⊤).continuous_iteratedFDeriv (m := l) (by simp)).comp harg
    have hL : Continuous (fun p : ℝ × Euc n × CRHeisenberg n ↦
        rightMulCLM (dilation p.1 p.2.2)) := (continuous_rightMulCLM n).comp hdil
    have h2 : Continuous (fun p : ℝ × Euc n × CRHeisenberg n ↦
        iteratedFDeriv ℝ l (ψ : Euc n → ℂ) p.2.1) :=
      ((ψ.smooth ⊤).continuous_iteratedFDeriv (m := l) (by simp)).comp
        (continuous_fst.comp continuous_snd)
    exact (continuous_compCLM_diag l hM hL).sub h2
  have hG_zero : ∀ (v : Euc n) (u : CRHeisenberg n), G (0, v, u) = 0 := fun v u ↦ by
    dsimp only [G]
    rw [dilation_zero, mul_one, (euclidCoords n).apply_symm_apply, rightMulCLM_one]
    have hid : (iteratedFDeriv ℝ l (ψ : Euc n → ℂ) v).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.id ℝ (Euc n)) =
        iteratedFDeriv ℝ l (ψ : Euc n → ℂ) v := by ext w; simp
    rw [hid, sub_self]
  let S : Set (ℝ × Euc n × CRHeisenberg n) := Set.Icc 0 1 ×ˢ (K ×ˢ B)
  have hS_compact : IsCompact S := isCompact_Icc.prod (hK_compact.prod hB_compact)
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.uniformContinuousOn_iff.mp
    (hS_compact.uniformContinuousOn_of_continuous hG_cont.continuousOn))
    (ε / (2 * BK)) (by positivity)
  have hmem : {r : {r : ℝ // 0 < r} | r.1 < min 1 δ} ∈ comap Subtype.val (𝓝[>] (0 : ℝ)) :=
    ⟨Set.Ioo 0 (min 1 δ), Ioo_mem_nhdsGT (lt_min zero_lt_one hδ_pos), fun _ hr ↦ hr.2⟩
  filter_upwards [hmem] with r hr
  have hr1 : r.1 ≤ 1 := (hr.trans_le (min_le_left 1 δ)).le
  have hrδ : r.1 < δ := hr.trans_le (min_le_right 1 δ)
  change SchwartzMap.seminorm ℝ k l (rightMollify n r.2 ψ hψ - ψ) < ε
  have hle : SchwartzMap.seminorm ℝ k l (rightMollify n r.2 ψ hψ - ψ) ≤ ε / 2 := by
    refine SchwartzMap.seminorm_le_bound ℝ k l (rightMollify n r.2 ψ hψ - ψ) (by positivity)
      fun v ↦ ?_
    by_cases hv : v ∈ K
    · have hv_norm : ‖v‖ ^ k ≤ BK := by
        have hv_le : ‖v‖ ≤ MK := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hMK hv
        exact pow_le_pow_left₀ (norm_nonneg v)
          (hv_le.trans ((le_max_right 0 MK).trans (le_max_right 1 _))) k
      have hdiff_eq : iteratedFDeriv ℝ l (⇑(rightMollify n r.2 ψ hψ - ψ)) v =
          ∫ u in B, schwartzEval (koranyiMollifier n) u • G (r.1, v, u) ∂μ := by
        have hsub : (⇑(rightMollify n r.2 ψ hψ - ψ)) =
            (rightMollifyFun n r.2 ψ ∘ (euclidCoords n).symm) - (ψ : Euc n → ℂ) := by
          funext w; change (rightMollify n r.2 ψ hψ) w - ψ w = _
          rw [rightMollify_apply]; rfl
        rw [hsub, iteratedFDeriv_sub_apply
          (((rightMollify_smooth_and_deriv r.2 ψ).1.contDiffAt).of_le (by simp))
          (((ψ.smooth ⊤).contDiffAt).of_le (by simp)),
          (rightMollify_smooth_and_deriv r.2 ψ).2 l v]
        have hconst : iteratedFDeriv ℝ l (ψ : Euc n → ℂ) v =
            ∫ u in B, schwartzEval (koranyiMollifier n) u •
              iteratedFDeriv ℝ l (ψ : Euc n → ℂ) v ∂μ := by
          rw [integral_smul_const, integral_koranyiMollifier_closedBall n, one_smul]
        conv_lhs => rw [hconst]
        have hint1 : IntegrableOn (fun u ↦ schwartzEval (koranyiMollifier n) u •
            ((iteratedFDeriv ℝ l (ψ : Euc n → ℂ)
              (euclidCoords n ((euclidCoords n).symm v * dilation r.1 u))).compContinuousLinearMap
              (fun _ ↦ rightMulCLM (dilation r.1 u)))) B μ := by
          have h1 := (koranyiMollifier n).continuous.comp (euclidCoords n).continuous
          have h2 := ((ψ.smooth ⊤).continuous_iteratedFDeriv (m := l) (by simp)).comp
            ((euclidCoords n).continuous.comp
              ((continuous_const (y := (euclidCoords n).symm v)).mul
                (continuous_dilation_fixed n r.1)))
          have h3 := (continuous_rightMulCLM n).comp (continuous_dilation_fixed n r.1)
          exact (h1.smul (continuous_compCLM_diag l h2 h3)).continuousOn.integrableOn_compact
            hB_compact
        have hint2 : IntegrableOn (fun u ↦ schwartzEval (koranyiMollifier n) u •
            iteratedFDeriv ℝ l (ψ : Euc n → ℂ) v) B μ :=
          (((koranyiMollifier n).continuous.comp (euclidCoords n).continuous).smul
            continuous_const).continuousOn.integrableOn_compact hB_compact
        rw [← integral_sub hint1 hint2]
        refine setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun u _ ↦ ?_
        rw [← smul_sub]
      have hnorm_le :
          ‖iteratedFDeriv ℝ l (⇑(rightMollify n r.2 ψ hψ - ψ)) v‖ ≤ ε / (2 * BK) := by
        rw [hdiff_eq]
        calc ‖∫ u in B, schwartzEval (koranyiMollifier n) u • G (r.1, v, u) ∂μ‖
            ≤ ∫ u in B, ‖schwartzEval (koranyiMollifier n) u • G (r.1, v, u)‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ u in B, (schwartzEval (koranyiMollifier n) u).re * (ε / (2 * BK)) ∂μ := by
              refine setIntegral_mono_on ?_ ?_ Metric.isClosed_closedBall.measurableSet ?_
              · have hc : Continuous (fun u : CRHeisenberg n ↦
                    ‖schwartzEval (koranyiMollifier n) u • G (r.1, v, u)‖) :=
                  (((koranyiMollifier n).continuous.comp (euclidCoords n).continuous).smul
                    (hG_cont.comp (continuous_const.prodMk
                      (continuous_const.prodMk continuous_id)))).norm
                exact hc.continuousOn.integrableOn_compact hB_compact
              · have hc : Continuous (fun u : CRHeisenberg n ↦
                    (schwartzEval (koranyiMollifier n) u).re * (ε / (2 * BK))) :=
                  (Complex.continuous_re.comp ((koranyiMollifier n).continuous.comp
                    (euclidCoords n).continuous)).mul continuous_const
                exact hc.continuousOn.integrableOn_compact hB_compact
              · intro u hu
                rw [norm_smul, koranyiMollifier_norm_eq_re]
                refine mul_le_mul_of_nonneg_left ?_ (koranyiMollifier_real_nonneg n u).1
                have hlt := hδ (r.1, v, u) ⟨⟨r.2.le, hr1⟩, hv, hu⟩
                  (0, v, u) ⟨⟨le_rfl, zero_le_one⟩, hv, hu⟩
                  (by simpa [Prod.dist_eq, Real.dist_eq, abs_of_pos r.2] using ⟨hrδ, hδ_pos⟩)
                rw [hG_zero v u, dist_zero_right] at hlt; exact hlt.le
          _ = (∫ u in B, (schwartzEval (koranyiMollifier n) u).re ∂μ) * (ε / (2 * BK)) :=
              integral_mul_const _ _
          _ = ε / (2 * BK) := by rw [integral_koranyiMollifier_re_closedBall n, one_mul]
      calc ‖v‖ ^ k * ‖iteratedFDeriv ℝ l (⇑(rightMollify n r.2 ψ hψ - ψ)) v‖
          ≤ BK * (ε / (2 * BK)) := mul_le_mul hv_norm hnorm_le (norm_nonneg _) hBK_pos.le
        _ = ε / 2 := by field_simp [hBK_pos.ne']
    · rw [hsupp_sub r.1 r.2 hr1 v hv, norm_zero, mul_zero]; positivity
  linarith

end ApproxIdentityPairing

/-! ### 4. $L^2$-Representation from $M_\Phi g \in L^2$ -/

section L2Representation

private lemma norm_apply_le_radialMaximal_mul_toLp {n : ℕ} (g : TemperedDist n)
    (hg : ∫⁻ x : CRHeisenberg n, radialMaximalFn n g x ^ (2 : ℝ)
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) < ⊤) (ψ : SchwartzSpace n) :
    ‖g ψ‖ ≤ ((∫⁻ x : CRHeisenberg n, radialMaximalFn n g x ^ (2 : ℝ)
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) ^ (1 / 2 : ℝ)).toReal *
      ‖ψ.toLp 2 (volume : Measure (Euc n))‖ := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let M : ℝ≥0∞ := (∫⁻ x, radialMaximalFn n g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
  have hM_ne_top : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hg.ne
  have hbound_cs : ∀ (φ : SchwartzSpace n), HasCompactSupport (φ : Euc n → ℂ) →
      ‖g φ‖ ≤ M.toReal * ‖φ.toLp 2 (volume : Measure (Euc n))‖ := fun φ hφ ↦ by
    have hnorm_lim : Tendsto (fun r : {r : ℝ // 0 < r} ↦ ‖g (rightMollify n r.2 φ hφ)‖)
        (comap Subtype.val (𝓝[>] 0)) (𝓝 ‖g φ‖) :=
      continuous_norm.continuousAt.tendsto.comp
        (g.continuous.continuousAt.tendsto.comp (tendsto_rightMollify_of_hasCompactSupport hφ))
    have : Filter.NeBot (comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) (𝓝[>] 0)) := by
      rw [Filter.comap_neBot_iff]; intro t ht
      obtain ⟨r, hr_mem, hr_pos⟩ :=
        Filter.nonempty_of_mem (Filter.inter_mem ht self_mem_nhdsWithin)
      exact ⟨⟨r, hr_pos⟩, hr_mem⟩
    refine le_of_tendsto hnorm_lim (.of_forall fun r ↦ ?_)
    rw [← integral_distConv_koranyiMollifier_eq_of_hasCompactSupport g r.2 hφ]
    have hhp : Real.HolderConjugate 2 2 := by constructor <;> norm_num
    have hφ_meas : Measurable (fun x : CRHeisenberg n ↦ ‖schwartzEval φ x‖ₑ) :=
      (φ.continuous.comp (euclidCoords n).continuous).eNorm.measurable
    have hcs :
        ∫⁻ x, ‖distConv g (koranyiMollifier n) r.2 x * schwartzEval φ x‖ₑ ∂μ ≤
          M * (∫⁻ x, ‖schwartzEval φ x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
      calc ∫⁻ x, ‖distConv g (koranyiMollifier n) r.2 x * schwartzEval φ x‖ₑ ∂μ
          ≤ ∫⁻ x, (radialMaximalFn n g * fun y ↦ ‖schwartzEval φ y‖ₑ) x ∂μ := by
            refine lintegral_mono fun x ↦ ?_; rw [eNorm_mul, Pi.mul_apply]
            gcongr; exact enorm_distConv_koranyiMollifier_le_radialMaximalFn g r.2 x
        _ ≤ M * (∫⁻ x, ‖schwartzEval φ x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
            simpa only [M, one_div] using ENNReal.lintegral_mul_le_Lp_mul_Lq μ hhp
              (measurable_radialMaximalFn n g).aemeasurable hφ_meas.aemeasurable
    have hφ_lp : (∫⁻ x, ‖schwartzEval φ x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
        eLpNorm (φ : Euc n → ℂ) 2 (volume : Measure (Euc n)) := by
      have hlint : ∫⁻ x, ‖schwartzEval φ x‖ₑ ^ (2 : ℝ) ∂μ =
          ∫⁻ v : Euc n, ‖φ v‖ₑ ^ (2 : ℝ) ∂volume := by
        rw [← (measurePreserving_euclidCoords_symm n).lintegral_comp_emb
          (euclidCoords n).symm.measurableEmbedding]
        exact lintegral_congr fun v ↦ by rw [schwartzEval_comp_euclidCoords_symm]
      rw [hlint, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        φ.continuous.aestronglyMeasurable]; simp
    have hφ_ne_top := (φ.memLp 2 (volume : Measure (Euc n))).eLpNorm_ne_top
    rw [hφ_lp] at hcs
    have hle_e := (MeasureTheory.eNorm_integral_le_lintegral_eNorm _).trans hcs
    rw [← ofReal_norm] at hle_e
    have hle_r := ENNReal.toReal_mono (ENNReal.mul_ne_top hM_ne_top hφ_ne_top) hle_e
    rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul, ← SchwartzMap.norm_toLp]
      at hle_r
  let b : ContDiffBump (0 : Euc n) := ⟨1, 2, one_pos, one_lt_two⟩
  have hlim := SchwartzMap.tendsto_smulLeftCLM_comp_smul b.contDiff b.hasCompactSupport
    b.eventuallyEq_one ψ
  have hlim_pos : Tendsto (fun ε : ℝ ↦
      ‖g (SchwartzMap.smulLeftCLM ℂ (fun v ↦ b (ε • v)) ψ)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖g ψ‖) :=
    (continuous_norm.continuousAt.tendsto.comp
      (g.continuous.continuousAt.tendsto.comp hlim)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim_pos ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hcs_b : HasCompactSupport (fun v : Euc n ↦ b (ε • v)) :=
    b.hasCompactSupport.comp_smul hε.ne'
  have htg : (fun v : Euc n ↦ b (ε • v)).HasTemperateGrowth :=
    hcs_b.hasTemperateGrowth (b.contDiff.comp (contDiff_const_smul ε))
  let ψε : SchwartzSpace n := SchwartzMap.smulLeftCLM ℂ (fun v ↦ b (ε • v)) ψ
  have hψε_coe : (ψε : Euc n → ℂ) = fun v ↦ b (ε • v) • ψ v :=
    SchwartzMap.smulLeftCLM_apply htg ψ
  have hψε_cs : HasCompactSupport (ψε : Euc n → ℂ) := hψε_coe ▸ hcs_b.smul_right
  have hlp_le : ‖ψε.toLp 2 (volume : Measure (Euc n))‖ ≤
      ‖ψ.toLp 2 (volume : Measure (Euc n))‖ := by
    rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp]
    refine ENNReal.toReal_mono (ψ.memLp 2 volume).eLpNorm_ne_top ?_
    refine eLpNorm_mono ψε.continuous.aestronglyMeasurable fun v ↦ ?_
    have hv : ψε v = b (ε • v) • ψ v := congrFun hψε_coe v
    rw [hv, norm_smul, Real.norm_of_nonneg (b.nonneg' _)]
    exact mul_le_of_le_one_left (norm_nonneg _) b.le_one
  exact (hbound_cs ψε hψε_cs).trans (mul_le_mul_of_nonneg_left hlp_le ENNReal.toReal_nonneg)

private lemma exists_l2_rep_of_toLp_bound {n : ℕ} (g : TemperedDist n) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ ψ : SchwartzSpace n,
      ‖g ψ‖ ≤ C * ‖ψ.toLp 2 (volume : Measure (Euc n))‖) :
    ∃ hLp : Lp ℂ 2 (volume : Measure (Euc n)),
      ‖hLp‖ ≤ C ∧
      ∀ ψ : SchwartzSpace n,
        g ψ = @inner ℂ _ _ hLp (ψ.toLp 2 (volume : Measure (Euc n))) := by
  let e : SchwartzSpace n →ₗ[ℂ] Lp ℂ 2 (volume : Measure (Euc n)) :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (Euc n))).toLinearMap
  have hker : ∀ ψ : SchwartzSpace n, e ψ = 0 → g ψ = 0 := fun ψ hψ ↦ by
    have hle := hbound ψ
    have h0 : ‖ψ.toLp 2 (volume : Measure (Euc n))‖ = 0 := by
      simpa [e, SchwartzMap.toLpCLM_apply] using congrArg norm hψ
    rw [h0, mul_zero] at hle; exact norm_le_zero_iff.mp hle
  let pSub : Submodule ℂ (Lp ℂ 2 (volume : Measure (Euc n))) := LinearMap.range e
  let pre (y : pSub) : SchwartzSpace n := y.2.choose
  have hpre (y : pSub) : e (pre y) = y.1 := y.2.choose_spec
  let L₀_lin : pSub →ₗ[ℂ] ℂ :=
    { toFun := fun y ↦ g (pre y)
      map_add' := fun y₁ y₂ ↦ by
        have hg0 := hker (pre (y₁ + y₂) - (pre y₁ + pre y₂))
          (by rw [map_sub, map_add, hpre, hpre, hpre, Submodule.coe_add, sub_self])
        rw [map_sub, map_add, sub_eq_zero] at hg0; exact hg0
      map_smul' := fun c y ↦ by
        have hg0 := hker (pre (c • y) - c • pre y)
          (by rw [map_sub, map_smul, hpre, hpre, SetLike.val_smul, sub_self])
        rw [map_sub, map_smul, sub_eq_zero] at hg0; simpa using hg0 }
  have hL₀_apply : ∀ ψ : SchwartzSpace n, L₀_lin ⟨e ψ, ψ, rfl⟩ = g ψ := fun ψ ↦ by
    have hg0 := hker (pre ⟨e ψ, ψ, rfl⟩ - ψ)
      (by rw [map_sub, hpre ⟨e ψ, ψ, rfl⟩, sub_self])
    rw [map_sub, sub_eq_zero] at hg0; exact hg0
  let L₀ : StrongDual ℂ pSub := L₀_lin.mkContinuous C fun y ↦ by
    rcases y with ⟨u, ψ, rfl⟩; rw [hL₀_apply ψ]
    simpa [e, SchwartzMap.toLpCLM_apply] using hbound ψ
  obtain ⟨L, hL_ext, hL_norm⟩ := exists_extension_norm_eq pSub L₀
  refine ⟨(InnerProductSpace.toDual ℂ _).symm L, ?_, fun ψ ↦ ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hL_norm]
    exact LinearMap.mkContinuous_norm_le L₀_lin hC _
  · have h1 : g ψ = L (e ψ) := (hL₀_apply ψ).symm.trans (hL_ext ⟨e ψ, ψ, rfl⟩).symm
    exact h1.trans (InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (x := e ψ) (y := L)).symm

/-- If `g : TemperedDist n` has `M_Φ g ∈ L^2(μ)`, there exists `g₀ ∈ L^2(μ)` representing
`g` with `eLpNorm g₀ 2 μ ≤ (∫⁻ x, M_Φ g(x)^2 ∂μ)^(1/2)`. -/
theorem exists_l2_rep_of_radialMaximal_memLp {n : ℕ} (g : TemperedDist n)
    (hg : ∫⁻ x : CRHeisenberg n, radialMaximalFn n g x ^ (2 : ℝ)
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) < ⊤) :
    ∃ g₀ : CRHeisenberg n → ℂ,
      MemLp g₀ 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ∧
      eLpNorm g₀ 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ≤
        (∫⁻ x : CRHeisenberg n, radialMaximalFn n g x ^ (2 : ℝ)
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) ^ (1 / 2 : ℝ) ∧
      ∀ ψ : SchwartzSpace n,
        g ψ = ∫ x : CRHeisenberg n, g₀ x * schwartzEval ψ x
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let M : ℝ≥0∞ := (∫⁻ x, radialMaximalFn n g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)
  have hM_ne_top : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hg.ne
  obtain ⟨hLp, hhLp_norm, hhLp_eq⟩ := exists_l2_rep_of_toLp_bound g ENNReal.toReal_nonneg
    (fun ψ ↦ norm_apply_le_radialMaximal_mul_toLp g hg ψ)
  let g₀ : CRHeisenberg n → ℂ := fun x ↦ star (hLp (euclidCoords n x))
  have h := Lp.memLp hLp
  have hconj_mem : MemLp (star (hLp : Euc n → ℂ)) 2 (volume : Measure (Euc n)) := by
    rw [memLp_iff, eLpNorm_congr_norm_ae h.aestronglyMeasurable.star h.aestronglyMeasurable
      (.of_forall fun _ ↦ by simp)]
    exact h.eLpNorm_lt_top
  have hg₀_norm : eLpNorm g₀ 2 μ ≤ M := by
    have heq : eLpNorm g₀ 2 μ =
        eLpNorm (fun v : Euc n ↦ hLp v) 2 (volume : Measure (Euc n)) :=
      (eLpNorm_comp_measurePreserving h.aestronglyMeasurable.star
        (measurePreserving_euclidCoords n)).trans
        (eLpNorm_congr_norm_ae h.aestronglyMeasurable.star h.aestronglyMeasurable
          (.of_forall fun _ ↦ by simp))
    rw [heq, ← ENNReal.ofReal_toReal h.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hM_ne_top]
    exact ENNReal.ofReal_le_ofReal (((Lp.norm_def hLp).symm.le).trans hhLp_norm)
  refine ⟨g₀, hconj_mem.comp_measurePreserving (measurePreserving_euclidCoords n),
    hg₀_norm, fun ψ ↦ ?_⟩
  rw [hhLp_eq ψ, L2.inner_def, integral_haarMeasure_eq_euclidCoords]
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp ψ 2 (volume : Measure (Euc n))] with v hv
  change @inner ℂ _ _ (hLp v) ((ψ.toLp 2 (volume : Measure (Euc n)) : Euc n → ℂ) v) =
    star (hLp (euclidCoords n ((euclidCoords n).symm v))) *
      schwartzEval ψ ((euclidCoords n).symm v)
  rw [hv, RCLike.inner_apply', (euclidCoords n).apply_symm_apply,
    schwartzEval_comp_euclidCoords_symm]
  rfl

end L2Representation

/-! ### 5. Simultaneous Almost-Everywhere Convergence of $L^2$ Mollifications -/

section L2Convergence

private lemma aestronglyMeasurable_conv {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : AEStronglyMeasurable f (HomogeneousGroup.haarMeasure (CRHeisenberg n))) (r : ℝ) :
    AEStronglyMeasurable (fun x : CRHeisenberg n ↦ ∫ u : CRHeisenberg n,
      schwartzEval (koranyiMollifier n) u * f (x * (dilation r u)⁻¹)
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  have : TopologicalSpace.SeparableSpace (CRHeisenberg n) := separableSpace_crHeisenberg n
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  obtain ⟨f', hf'_meas, hf'_ae⟩ := hf
  have hprod_meas : StronglyMeasurable (fun p : CRHeisenberg n × CRHeisenberg n ↦
      schwartzEval (koranyiMollifier n) p.2 * f' (p.1 * (dilation r p.2)⁻¹)) :=
    (((koranyiMollifier n).continuous.comp (euclidCoords n).continuous).comp
      continuous_snd).stronglyMeasurable.mul
      (hf'_meas.comp_measurable (continuous_fst.mul
        ((continuous_dilation_fixed n r).comp continuous_snd).inv).measurable)
  refine (hprod_meas.integral_prod_right' (ν := μ)).aestronglyMeasurable.congr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (μ := μ) (ν := μ)
    (ae_prod_mul_dilation_inv (r := r) hf'_ae)] with x hx
  exact integral_congr_ae (hx.mono fun u hu ↦ by dsimp only; rw [hu])

private lemma eLpNorm_conv_le_self {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : MemLp f 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x ↦ ∫ u : CRHeisenberg n,
      schwartzEval (koranyiMollifier n) u * f (x * (dilation r u)⁻¹)
      ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) 2
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ≤
      eLpNorm f 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  have : TopologicalSpace.SeparableSpace (CRHeisenberg n) := separableSpace_crHeisenberg n
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let Φ : CRHeisenberg n → ℝ := fun u ↦ (schwartzEval (koranyiMollifier n) u).re
  have hΦ_meas : Measurable Φ :=
    Complex.continuous_re.measurable.comp
      ((koranyiMollifier n).continuous.comp (euclidCoords n).continuous).measurable
  have hΦ_lint : ∫⁻ u, ENNReal.ofReal (Φ u) ∂μ = 1 := by
    have hint : Integrable Φ μ :=
      Complex.reCLM.integrable_comp (integrable_schwartzEval (koranyiMollifier n))
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun u ↦
      (koranyiMollifier_real_nonneg n u).1), integral_koranyiMollifier_re n, ENNReal.ofReal_one]
  have hpt : ∀ x : CRHeisenberg n,
      ‖∫ u, schwartzEval (koranyiMollifier n) u *
          f (x * (dilation r u)⁻¹) ∂μ‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ u, ENNReal.ofReal (Φ u) *
          ‖f (x * (dilation r u)⁻¹)‖ₑ ^ (2 : ℝ) ∂μ := fun x ↦ by
    have hnorm : ‖∫ u, schwartzEval (koranyiMollifier n) u *
          f (x * (dilation r u)⁻¹) ∂μ‖ₑ ≤
        ∫⁻ u, ENNReal.ofReal (Φ u) * ‖f (x * (dilation r u)⁻¹)‖ₑ ∂μ := by
      refine (MeasureTheory.eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun u ↦ ?_)
      rw [eNorm_mul, ← ofReal_norm, koranyiMollifier_norm_eq_re]
    have hhp : Real.HolderConjugate 2 2 := by constructor <;> norm_num
    have hae_f : AEMeasurable (fun u ↦ ‖f (x * (dilation r u)⁻¹)‖ₑ) μ :=
      (((hf.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving
        (measurePreserving_mul_left μ x).quasiMeasurePreserving).comp_quasiMeasurePreserving
        (Measure.measurePreserving_inv μ).quasiMeasurePreserving).comp_quasiMeasurePreserving
        (quasiMeasurePreserving_dilation hr))
    let g₁ : CRHeisenberg n → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Φ u) ^ (1 / 2 : ℝ)
    let g₂ : CRHeisenberg n → ℝ≥0∞ :=
      g₁ * fun u ↦ ‖f (x * (dilation r u)⁻¹)‖ₑ
    have hg₁_meas : AEMeasurable g₁ μ :=
      (hΦ_meas.ennreal_ofReal.pow_const (1 / 2 : ℝ)).aemeasurable
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hhp hg₁_meas (hg₁_meas.mul hae_f)
    have hfirst : ∫⁻ u, g₁ u ^ (2 : ℝ) ∂μ = 1 := by
      simpa only [g₁, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
        ENNReal.rpow_one] using hΦ_lint
    have hsecond : ∫⁻ u, g₂ u ^ (2 : ℝ) ∂μ =
        ∫⁻ u, ENNReal.ofReal (Φ u) * ‖f (x * (dilation r u)⁻¹)‖ₑ ^ (2 : ℝ) ∂μ :=
      lintegral_congr fun u ↦ by
        simp only [g₂, g₁, Pi.mul_apply,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2),
          ← ENNReal.rpow_mul]; norm_num
    have hprod : ∀ u, ENNReal.ofReal (Φ u) * ‖f (x * (dilation r u)⁻¹)‖ₑ =
        g₁ u * g₂ u := fun u ↦ by
      simp only [g₂, g₁, Pi.mul_apply, ← mul_assoc, ← ENNReal.rpow_add_of_nonneg
        (x := ENNReal.ofReal (Φ u)) (y := (1 / 2 : ℝ)) (z := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)]; norm_num
    have hcs' : ∫⁻ u, ENNReal.ofReal (Φ u) * ‖f (x * (dilation r u)⁻¹)‖ₑ ∂μ ≤
        (∫⁻ u, ENNReal.ofReal (Φ u) * ‖f (x * (dilation r u)⁻¹)‖ₑ ^ (2 : ℝ) ∂μ) ^
          (1 / 2 : ℝ) := by
      calc ∫⁻ u, ENNReal.ofReal (Φ u) * ‖f (x * (dilation r u)⁻¹)‖ₑ ∂μ
          = ∫⁻ u, (g₁ * g₂) u ∂μ := lintegral_congr hprod
        _ ≤ (∫⁻ u, g₁ u ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
              (∫⁻ u, g₂ u ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
            simpa only [one_div] using hcs
        _ = (∫⁻ u, ENNReal.ofReal (Φ u) *
              ‖f (x * (dilation r u)⁻¹)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
              rw [hfirst, hsecond, ENNReal.one_rpow, one_mul]
    calc ‖∫ u, schwartzEval (koranyiMollifier n) u *
            f (x * (dilation r u)⁻¹) ∂μ‖ₑ ^ (2 : ℝ)
        ≤ ((∫⁻ u, ENNReal.ofReal (Φ u) *
            ‖f (x * (dilation r u)⁻¹)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (hnorm.trans hcs') (by positivity)
      _ = ∫⁻ u, ENNReal.ofReal (Φ u) *
            ‖f (x * (dilation r u)⁻¹)‖ₑ ^ (2 : ℝ) ∂μ := by
          rw [← ENNReal.rpow_mul]; norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (aestronglyMeasurable_conv hf.aestronglyMeasurable r),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]; refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc ∫⁻ x, ‖∫ u, schwartzEval (koranyiMollifier n) u *
          f (x * (dilation r u)⁻¹) ∂μ‖ₑ ^ (2 : ℝ) ∂μ
      ≤ ∫⁻ x, ∫⁻ u, ENNReal.ofReal (Φ u) *
          ‖f (x * (dilation r u)⁻¹)‖ₑ ^ (2 : ℝ) ∂μ ∂μ := lintegral_mono hpt
    _ = ∫⁻ u, ∫⁻ x, ENNReal.ofReal (Φ u) *
          ‖f (x * (dilation r u)⁻¹)‖ₑ ^ (2 : ℝ) ∂μ ∂μ := by
        obtain ⟨f', hf'_meas, hf'_ae⟩ := hf.aestronglyMeasurable
        have hswap1 : (fun x ↦ ∫⁻ u, ENNReal.ofReal (Φ u) *
              ‖f (x * (dilation r u)⁻¹)‖ₑ ^ (2 : ℝ) ∂μ) =ᵐ[μ]
            (fun x ↦ ∫⁻ u, ENNReal.ofReal (Φ u) *
              ‖f' (x * (dilation r u)⁻¹)‖ₑ ^ (2 : ℝ) ∂μ) := by
          filter_upwards [Measure.ae_ae_of_ae_prod (μ := μ) (ν := μ)
            (ae_prod_mul_dilation_inv (r := r) hf'_ae)] with x hx
          exact lintegral_congr_ae (hx.mono fun u hu ↦ by dsimp only; rw [hu])
        have hswap2 : ∀ u, ∫⁻ x, ENNReal.ofReal (Φ u) *
              ‖f (x * (dilation r u)⁻¹)‖ₑ ^ (2 : ℝ) ∂μ =
            ∫⁻ x, ENNReal.ofReal (Φ u) *
              ‖f' (x * (dilation r u)⁻¹)‖ₑ ^ (2 : ℝ) ∂μ := fun u ↦
          lintegral_congr_ae (((measurePreserving_mul_right μ
            (dilation r u)⁻¹).quasiMeasurePreserving.ae hf'_ae).mono
            fun x hx ↦ by dsimp only; rw [hx])
        rw [lintegral_congr_ae hswap1]; simp_rw [hswap2]
        exact lintegral_lintegral_swap ((hΦ_meas.comp measurable_snd).ennreal_ofReal.mul
          ((hf'_meas.eNorm.comp (continuous_fst.mul
            ((continuous_dilation_fixed n r).comp continuous_snd).inv).measurable).pow_const
            (2 : ℝ))).aemeasurable
    _ = ∫⁻ u, ENNReal.ofReal (Φ u) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ ∂μ :=
        lintegral_congr fun u ↦ by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact congrArg _
            (lintegral_mul_right_eq_self (fun x ↦ ‖f x‖ₑ ^ (2 : ℝ)) (dilation r u)⁻¹)
    _ = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [lintegral_mul_const' _ _ (by
          have h := hf.eLpNorm_lt_top
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
            hf.aestronglyMeasurable] at h; simp only [ENNReal.toReal_ofNat] at h
          intro htop; rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at h
          exact lt_irrefl ⊤ h), hΦ_lint, one_mul]

private lemma integrable_mollifier_mul_shift {n : ℕ} {g₀ : CRHeisenberg n → ℂ}
    (hg₀ : MemLp g₀ 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    {r : ℝ} (hr : 0 < r) (x : CRHeisenberg n) :
    Integrable (fun u ↦ schwartzEval (koranyiMollifier n) u * g₀ (x * (dilation r u)⁻¹))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have hΦ2 : MemLp (schwartzEval (koranyiMollifier n)) 2 μ :=
    ((koranyiMollifier n).memLp 2 volume).comp_measurePreserving (measurePreserving_euclidCoords n)
  have h2 : MemLp (fun v ↦ g₀ (x * v⁻¹)) 2 μ :=
    (hg₀.comp_measurePreserving (measurePreserving_mul_left μ x)).comp_measurePreserving
      (Measure.measurePreserving_inv μ)
  have hae_u : AEStronglyMeasurable (fun u ↦ g₀ (x * (dilation r u)⁻¹)) μ :=
    h2.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_dilation hr)
  refine hΦ2.integrable_mul (q := 2) ?_
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hae_u]
  simp only [ENNReal.toReal_ofNat]
  have hcomp := HomogeneousGroup.lintegral_comp_dilation (G := CRHeisenberg n) hr
    (fun v ↦ ‖g₀ (x * v⁻¹)‖ₑ ^ (2 : ℝ))
  simp_rw [homogeneousGroup_dilation_eq hr.le, homDim_eq] at hcomp
  have hlt2 : ∫⁻ v, ‖g₀ (x * v⁻¹)‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
    have h := h2.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      h2.aestronglyMeasurable] at h; simp only [ENNReal.toReal_ofNat] at h
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at h; exact lt_irrefl ⊤ h
  rw [hcomp]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt2.ne)

private lemma tendsto_eLpNorm_conv_sub_zero {n : ℕ} {g₀ : CRHeisenberg n → ℂ}
    (hg₀ : MemLp g₀ 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n))) :
    Tendsto (fun r : {r : ℝ // 0 < r} ↦
      eLpNorm (fun x ↦ (∫ u : CRHeisenberg n,
        schwartzEval (koranyiMollifier n) u * g₀ (x * (dilation r.1 u)⁻¹)
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) - g₀ x) 2
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let conv : ℝ → (CRHeisenberg n → ℂ) → (CRHeisenberg n → ℂ) := fun r f x ↦
    ∫ u : CRHeisenberg n, schwartzEval (koranyiMollifier n) u * f (x * (dilation r u)⁻¹) ∂μ
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ :
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal (3 * ε₀) ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · refine ⟨ε.toReal / 3, by positivity [ENNReal.toReal_pos hε.ne' htop], ?_⟩
      rw [show 3 * (ε.toReal / 3) = ε.toReal by ring, ENNReal.ofReal_toReal htop]
  have hg₀_euc : MemLp (g₀ ∘ (euclidCoords n).symm) 2 (volume : Measure (Euc n)) :=
    hg₀.comp_measurePreserving (measurePreserving_euclidCoords_symm n)
  obtain ⟨φ_euc, hφ_cs, hφ_close, hφ_cont, hφ_mem⟩ :=
    hg₀_euc.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
      (ENNReal.ofReal_pos.mpr hε₀_pos).ne'
  let φ : CRHeisenberg n → ℂ := φ_euc ∘ euclidCoords n
  have hφ_cont' : Continuous φ := hφ_cont.comp (euclidCoords n).continuous
  have hφ_mem' : MemLp φ 2 μ := hφ_mem.comp_measurePreserving (measurePreserving_euclidCoords n)
  have hdiff_close : eLpNorm (g₀ - φ) 2 μ ≤ ENNReal.ofReal ε₀ := by
    have hcomp : g₀ - φ = (g₀ ∘ (euclidCoords n).symm - φ_euc) ∘ euclidCoords n := by
      funext x; simp [φ, (euclidCoords n).symm_apply_apply]
    rw [hcomp, eLpNorm_comp_measurePreserving (hg₀_euc.sub hφ_mem).aestronglyMeasurable
      (measurePreserving_euclidCoords n)]; exact hφ_close
  obtain ⟨R, hR⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : Euc n)
  let R₀ : ℝ := max 0 R
  let K : Set (CRHeisenberg n) := Metric.closedBall (1 : CRHeisenberg n) (1 + R₀ + 1)
  have hK_fin : μ K < ⊤ := haarMeasure_closedBall_lt_top 1 (1 + R₀ + 1)
  let Cvol : ℝ := max 1 ((μ K).toReal ^ (1 / 2 : ℝ))
  let B : Set (CRHeisenberg n) := Metric.closedBall (1 : CRHeisenberg n) 1
  let H : ℝ × CRHeisenberg n × CRHeisenberg n → ℂ :=
    fun p ↦ φ (p.2.1 * (dilation p.1 p.2.2)⁻¹) - φ p.2.1
  have hH_cont : Continuous H :=
    (hφ_cont'.comp ((continuous_fst.comp continuous_snd).mul
      ((continuous_dilation_uncurry n).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).inv)).sub
      (hφ_cont'.comp (continuous_fst.comp continuous_snd))
  let S : Set (ℝ × CRHeisenberg n × CRHeisenberg n) := Set.Icc 0 1 ×ˢ (K ×ˢ B)
  have hS_compact : IsCompact S := isCompact_Icc.prod
    ((isCompact_closedBall_heisenberg 1 (1 + R₀ + 1)).prod (isCompact_closedBall_heisenberg 1 1))
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.uniformContinuousOn_iff.mp
    (hS_compact.uniformContinuousOn_of_continuous hH_cont.continuousOn))
    (ε₀ / Cvol) (by positivity)
  have hmem : {r : {r : ℝ // 0 < r} | r.1 < min 1 δ} ∈ comap Subtype.val (𝓝[>] (0 : ℝ)) :=
    ⟨Set.Ioo 0 (min 1 δ), Ioo_mem_nhdsGT (lt_min zero_lt_one hδ_pos), fun _ hr ↦ hr.2⟩
  filter_upwards [hmem] with r hr
  have hr1 : r.1 ≤ 1 := (hr.trans_le (min_le_left 1 δ)).le
  have hrδ : r.1 < δ := hr.trans_le (min_le_right 1 δ)
  have hsplit_fn : (fun x ↦ conv r.1 g₀ x - g₀ x) =
      (conv r.1 (g₀ - φ) + fun x ↦ conv r.1 φ x - φ x) + fun x ↦ φ x - g₀ x := by
    funext x
    have hsub : conv r.1 (g₀ - φ) x = conv r.1 g₀ x - conv r.1 φ x := by
      dsimp only [conv, Pi.sub_apply]
      rw [← integral_sub (integrable_mollifier_mul_shift hg₀ r.2 x)
        (integrable_mollifier_mul_shift hφ_mem' r.2 x)]
      exact integral_congr_ae (.of_forall fun u ↦ by ring)
    change conv r.1 g₀ x - g₀ x =
      conv r.1 (g₀ - φ) x + (conv r.1 φ x - φ x) + (φ x - g₀ x)
    rw [hsub]; ring
  have hφ_err : eLpNorm (fun x ↦ conv r.1 φ x - φ x) 2 μ ≤ ENNReal.ofReal ε₀ := by
    have hpt_φ : ∀ x : CRHeisenberg n,
        ‖conv r.1 φ x - φ x‖ ≤ K.indicator (fun _ ↦ ε₀ / Cvol) x := fun x ↦ by
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx]
        have heq : conv r.1 φ x - φ x =
            ∫ u in B, schwartzEval (koranyiMollifier n) u * H (r.1, x, u) ∂μ := by
          dsimp only [conv]
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)
            (fun u hu ↦ by rw [koranyiMollifier_eq_zero_of_notMem_closedBall n hu, zero_mul])]
          have h2 : φ x = ∫ u in B, schwartzEval (koranyiMollifier n) u * φ x ∂μ := by
            rw [integral_mul_const, integral_koranyiMollifier_closedBall n, one_mul]
          conv_lhs => rw [h2]
          have hint2 : IntegrableOn (fun u ↦ schwartzEval (koranyiMollifier n) u * φ x) B μ :=
            (((koranyiMollifier n).continuous.comp (euclidCoords n).continuous).mul
              continuous_const).continuousOn.integrableOn_compact
                (isCompact_closedBall_heisenberg 1 1)
          rw [← integral_sub (integrable_mollifier_mul_shift hφ_mem' r.2 x).integrableOn hint2]
          exact setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun u _ ↦ by
            dsimp only [H]; ring
        rw [heq]
        calc ‖∫ u in B, schwartzEval (koranyiMollifier n) u * H (r.1, x, u) ∂μ‖
            ≤ ∫ u in B, ‖schwartzEval (koranyiMollifier n) u * H (r.1, x, u)‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ u in B, (schwartzEval (koranyiMollifier n) u).re * (ε₀ / Cvol) ∂μ := by
              refine setIntegral_mono_on ?_ ?_ Metric.isClosed_closedBall.measurableSet ?_
              · exact ((((koranyiMollifier n).continuous.comp (euclidCoords n).continuous).mul
                  (hH_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
                  ).norm).continuousOn.integrableOn_compact (isCompact_closedBall_heisenberg 1 1)
              · exact ((Complex.continuous_re.comp ((koranyiMollifier n).continuous.comp
                  (euclidCoords n).continuous)).mul
                  continuous_const).continuousOn.integrableOn_compact
                  (isCompact_closedBall_heisenberg 1 1)
              · intro u hu; rw [norm_mul, koranyiMollifier_norm_eq_re]
                refine mul_le_mul_of_nonneg_left ?_ (koranyiMollifier_real_nonneg n u).1
                have hlt := hδ (r.1, x, u) ⟨⟨r.2.le, hr1⟩, hx, hu⟩
                  (0, x, u) ⟨⟨le_rfl, zero_le_one⟩, hx, hu⟩
                  (by simpa [Prod.dist_eq, Real.dist_eq, abs_of_pos r.2] using ⟨hrδ, hδ_pos⟩)
                simpa [H, dilation_zero] using hlt.le
          _ = (∫ u in B, (schwartzEval (koranyiMollifier n) u).re ∂μ) * (ε₀ / Cvol) :=
              integral_mul_const _ _
          _ = ε₀ / Cvol := by rw [integral_koranyiMollifier_re_closedBall n, one_mul]
      · rw [Set.indicator_of_notMem hx]
        have hgt : 1 + R₀ + 1 < koranyiNorm x := by
          simpa [K, Metric.mem_closedBall, CRHeisenberg.dist_one_right] using hx
        have hφx0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (f := φ_euc) fun hm ↦ by
          have hle := hR hm; rw [Metric.mem_closedBall, dist_zero_right] at hle
          linarith [koranyiNorm_le_one_add_norm_euclidCoords x, le_max_right 0 R]
        have hconv0 : conv r.1 φ x = 0 := by
          dsimp only [conv]; refine integral_eq_zero_of_ae (.of_forall fun u ↦ ?_); dsimp only
          by_cases hu : koranyiNorm u < 1
          · have htri := koranyiNorm_mul_le (x * (dilation r.1 u)⁻¹) (dilation r.1 u)
            rw [show (x * (dilation r.1 u)⁻¹) * dilation r.1 u = x by group,
              koranyiNorm_dilation, abs_of_pos r.2] at htri
            have hru : r.1 * koranyiNorm u < 1 := by nlinarith [r.2, hr1, koranyiNorm_nonneg u]
            have hnot : euclidCoords n (x * (dilation r.1 u)⁻¹) ∉ tsupport φ_euc :=
              fun hm ↦ by
                have hle := hR hm; rw [Metric.mem_closedBall, dist_zero_right] at hle
                linarith [koranyiNorm_le_one_add_norm_euclidCoords (x * (dilation r.1 u)⁻¹),
                  le_max_right 0 R]
            change schwartzEval (koranyiMollifier n) u * φ_euc _ = 0
            rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
          · change schwartzEval (koranyiMollifier n) u * φ _ = 0
            rw [koranyiMollifier_eq_zero_of_one_le n (not_lt.mp hu), zero_mul]
        rw [hconv0, hφx0, sub_zero, norm_zero]
    have hind_meas : AEStronglyMeasurable (K.indicator (fun _ ↦ ε₀ / Cvol)) μ :=
      aestronglyMeasurable_const.indicator Metric.isClosed_closedBall.measurableSet
    have hind_lp : eLpNorm (K.indicator (fun _ ↦ ε₀ / Cvol)) 2 μ =
        ENNReal.ofReal (ε₀ / Cvol) * (μ K) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hind_meas]
      simp only [ENNReal.toReal_ofNat]
      have hfn : (fun x ↦ ‖K.indicator (fun _ ↦ ε₀ / Cvol) x‖ₑ ^ (2 : ℝ)) =
          K.indicator (fun _ ↦ ENNReal.ofReal (ε₀ / Cvol) ^ (2 : ℝ)) := funext fun x ↦ by
        by_cases hx : x ∈ K
        · simp [hx, Real.eNorm_eq_ofReal (by positivity : 0 ≤ ε₀ / Cvol)]
        · simp [hx]
      rw [hfn, lintegral_indicator Metric.isClosed_closedBall.measurableSet, setLIntegral_const,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]; norm_num; rfl
    calc eLpNorm (fun x ↦ conv r.1 φ x - φ x) 2 μ
        ≤ eLpNorm (K.indicator (fun _ ↦ ε₀ / Cvol)) 2 μ := eLpNorm_mono_real
          ((aestronglyMeasurable_conv hφ_mem'.aestronglyMeasurable r.1).sub
            hφ_cont'.aestronglyMeasurable) hpt_φ
      _ = ENNReal.ofReal (ε₀ / Cvol) * (μ K) ^ (1 / 2 : ℝ) := hind_lp
      _ ≤ ENNReal.ofReal (ε₀ / Cvol) * ENNReal.ofReal Cvol := by
          gcongr; rw [← ENNReal.ofReal_toReal hK_fin.ne,
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
          exact ENNReal.ofReal_le_ofReal (show (μ K).toReal ^ (1 / 2 : ℝ) ≤ Cvol from
            le_max_right 1 _)
      _ = ENNReal.ofReal ε₀ := by
          rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]
  rw [hsplit_fn]
  have hneg : eLpNorm (fun x ↦ φ x - g₀ x) 2 μ = eLpNorm (g₀ - φ) 2 μ := by
    rw [show (fun x ↦ φ x - g₀ x) = -(g₀ - φ) by funext x; simp, eLpNorm_neg]
  calc eLpNorm ((conv r.1 (g₀ - φ) + fun x ↦ conv r.1 φ x - φ x) +
          fun x ↦ φ x - g₀ x) 2 μ
      ≤ eLpNorm (conv r.1 (g₀ - φ) + fun x ↦ conv r.1 φ x - φ x) 2 μ +
          eLpNorm (fun x ↦ φ x - g₀ x) 2 μ := eLpNorm_add_le one_le_two
    _ ≤ eLpNorm (conv r.1 (g₀ - φ)) 2 μ + eLpNorm (fun x ↦ conv r.1 φ x - φ x) 2 μ +
          eLpNorm (g₀ - φ) 2 μ := by rw [hneg]; gcongr; exact eLpNorm_add_le one_le_two
    _ ≤ ENNReal.ofReal ε₀ + ENNReal.ofReal ε₀ + ENNReal.ofReal ε₀ := by
        gcongr; exact (eLpNorm_conv_le_self (hg₀.sub hφ_mem') r.2).trans hdiff_close
    _ = ENNReal.ofReal (3 * ε₀) := by
        rw [← ENNReal.ofReal_add hε₀_pos.le hε₀_pos.le,
          ← ENNReal.ofReal_add (by positivity) hε₀_pos.le]; congr 1; ring
    _ ≤ ε := hε₀_le

/-- For any two `L^2` functions `g₀, h₀` representing `g, h`, there exists a positive sequence
`r_m → 0⁺` with `(g * Φ_{r_m})(x) → g₀(x)` and `(h * Φ_{r_m})(x) → h₀(x)` a.e. -/
theorem exists_seq_distConv_tendsto_ae_of_l2 {n : ℕ}
    {g h : TemperedDist n} {g₀ h₀ : CRHeisenberg n → ℂ}
    (hg₀ : MemLp g₀ 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hh₀ : MemLp h₀ 2 (HomogeneousGroup.haarMeasure (CRHeisenberg n)))
    (hrep_g : ∀ ψ : SchwartzSpace n,
      g ψ = ∫ x : CRHeisenberg n, g₀ x * schwartzEval ψ x
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
    (hrep_h : ∀ ψ : SchwartzSpace n,
      h ψ = ∫ x : CRHeisenberg n, h₀ x * schwartzEval ψ x
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) :
    ∃ (r : ℕ → ℝ) (hr : ∀ m, 0 < r m),
      Tendsto r atTop (𝓝 0) ∧
      (∀ᵐ x ∂HomogeneousGroup.haarMeasure (CRHeisenberg n),
        Tendsto (fun m ↦ distConv g (koranyiMollifier n) (hr m) x) atTop (𝓝 (g₀ x))) ∧
      (∀ᵐ x ∂HomogeneousGroup.haarMeasure (CRHeisenberg n),
        Tendsto (fun m ↦ distConv h (koranyiMollifier n) (hr m) x) atTop (𝓝 (h₀ x))) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let r0 : ℕ → {r : ℝ // 0 < r} := fun k ↦ ⟨((k : ℝ) + 1)⁻¹, by positivity⟩
  have hlim0 : Tendsto (fun k : ℕ ↦ (r0 k).1) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hr0_tend : Tendsto r0 atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) :=
    tendsto_comap_iff.mpr (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim0
      (.of_forall fun k ↦ (r0 k).2))
  have hconv_g : Tendsto (fun k : ℕ ↦
      eLpNorm ((fun x ↦ distConv g (koranyiMollifier n) (r0 k).2 x) - g₀) 2 μ)
      atTop (𝓝 0) :=
    ((tendsto_eLpNorm_conv_sub_zero hg₀).comp hr0_tend).congr fun k ↦
      congrArg (fun F ↦ eLpNorm F 2 μ) (funext fun x ↦
        (congrArg (· - g₀ x) (distConv_of_l2_rep hrep_g (r0 k).2 x)).symm)
  obtain ⟨ns₁, hns₁_mono, hae_g⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hconv_g).exists_seq_tendsto_ae
  have hconv_h : Tendsto (fun k : ℕ ↦
      eLpNorm ((fun x ↦ distConv h (koranyiMollifier n) (r0 (ns₁ k)).2 x) - h₀) 2 μ)
      atTop (𝓝 0) :=
    (((tendsto_eLpNorm_conv_sub_zero hh₀).comp hr0_tend).comp
      hns₁_mono.tendsto_atTop).congr fun k ↦
      congrArg (fun F ↦ eLpNorm F 2 μ) (funext fun x ↦
        (congrArg (· - h₀ x) (distConv_of_l2_rep hrep_h (r0 (ns₁ k)).2 x)).symm)
  obtain ⟨ns₂, hns₂_mono, hae_h⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hconv_h).exists_seq_tendsto_ae
  refine ⟨fun m ↦ (r0 (ns₁ (ns₂ m))).1, fun m ↦ (r0 (ns₁ (ns₂ m))).2,
    (hlim0.comp hns₁_mono.tendsto_atTop).comp hns₂_mono.tendsto_atTop, ?_, hae_h⟩
  filter_upwards [hae_g] with x hx
  exact hx.comp hns₂_mono.tendsto_atTop

end L2Convergence

end PaperLib.CRHeisenberg
