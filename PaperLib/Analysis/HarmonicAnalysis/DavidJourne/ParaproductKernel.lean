module

public import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.Paraproduct

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

/-!
# Calderón–Zygmund Kernel of the BMO Paraproduct

Establishes the standard Calderón–Zygmund kernel representation for the continuous wavelet
paraproduct $\Pi_b$ (`MeasureTheory.paraproductDistOp`):

* `MeasureTheory.paraproductKernelSlice`, `MeasureTheory.paraproductKernel`: integral kernel
  $K_b(x, y) = c_\psi^{-1} \int_0^\infty \!\int_V \psi_t(x - z) Q_t b(z) \varphi_t(z - y) \, dz
  \, dt / t$.
* `MeasureTheory.isStandardCZKernel_paraproductKernel`: $K_b$ is a standard CZ kernel with
  $\delta = 1$.
* `MeasureTheory.hasOffDiagonalKernelRep_paraproductDistOp`: off-diagonal kernel representation
  of $\Pi_b$ by $K_b$.
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

section ParaproductKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

omit [Nontrivial V] in
theorem exists_sup_calderonPsi' :
    ∃ M : ℝ, 0 < M ∧ ∀ x : V, ‖calderonPsi x‖ ≤ M := by
  obtain ⟨C, hC⟩ :=
    (hasCompactSupport_calderonPsi (V := V)).exists_bound_of_continuous
      contDiff_calderonPsi.continuous
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1),
    fun x ↦ (hC x).trans (le_max_left C 1)⟩

omit [Nontrivial V] in
theorem exists_sup_calderonPhi' :
    ∃ M : ℝ, 0 < M ∧ ∀ x : V, ‖calderonPhi x‖ ≤ M := by
  obtain ⟨C, hC⟩ :=
    (hasCompactSupport_calderonPhi (V := V)).exists_bound_of_continuous
      contDiff_calderonPhi.continuous
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1),
    fun x ↦ (hC x).trans (le_max_left C 1)⟩

omit [Nontrivial V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem exists_lipschitz_of_contDiff_hasCompactSupport {f : V → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcs : HasCompactSupport f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y : V, ‖f x - f y‖ ≤ M * ‖x - y‖ := by
  have hcs_df : HasCompactSupport (fderiv ℝ f) :=
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact
      ((subset_tsupport _).trans (tsupport_fderiv_subset ℝ))
  obtain ⟨C, hC⟩ := hcs_df.exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun x y ↦ ?_⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hf.differentiable (by simp)).differentiableAt)
    (fun z _ ↦ (hC z).trans (le_max_left C 1)) convex_univ (mem_univ y) (mem_univ x)

omit [Nontrivial V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem exists_dilate_lipschitz {f : V → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcs : HasCompactSupport f) :
    ∃ M : ℝ, 0 < M ∧ ∀ {t : ℝ}, 0 < t → ∀ x y : V,
      ‖calderonDilate f t x - calderonDilate f t y‖ ≤
        M * (t ^ finrank ℝ V)⁻¹ * t⁻¹ * ‖x - y‖ := by
  have hcs_df : HasCompactSupport (fderiv ℝ f) :=
    HasCompactSupport.of_support_subset_isCompact hcs.isCompact
      ((subset_tsupport _).trans (tsupport_fderiv_subset ℝ))
  obtain ⟨C, hC⟩ := hcs_df.exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun {t} ht x y ↦ ?_⟩
  have hbound : ∀ z : V, ‖fderiv ℝ (calderonDilate f t) z‖ ≤
      max C 1 * (t ^ finrank ℝ V)⁻¹ * t⁻¹ := fun z ↦ by
    have h1 := norm_iteratedFDeriv_calderonDilate_le hf ht 1 z
    simp only [Nat.cast_one, Real.rpow_neg_one, norm_iteratedFDeriv_one] at h1
    calc ‖fderiv ℝ (calderonDilate f t) z‖
        ≤ (t ^ finrank ℝ V)⁻¹ * t⁻¹ * ‖fderiv ℝ f (t⁻¹ • z)‖ := h1
      _ ≤ (t ^ finrank ℝ V)⁻¹ * t⁻¹ * max C 1 :=
          mul_le_mul_of_nonneg_left ((hC _).trans (le_max_left C 1)) (by positivity)
      _ = max C 1 * (t ^ finrank ℝ V)⁻¹ * t⁻¹ := by ring
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ ((contDiff_calderonDilate hf t).differentiable (by simp)).differentiableAt)
    (fun z _ ↦ hbound z) convex_univ (mem_univ y) (mem_univ x)

omit [Nontrivial V] in
theorem calderonPsiT_eq_dilate (t : ℝ) (x : V) :
    calderonPsiT t x = calderonDilate calderonPsi t x := by
  rw [calderonPsiT_apply, calderonDilate_apply]

omit [Nontrivial V] in
theorem calderonPhiT_eq_dilate (t : ℝ) (x : V) :
    calderonPhiT t x = calderonDilate calderonPhi t x := by
  rw [calderonPhiT_apply, calderonDilate_apply]

omit [Nontrivial V] in
theorem continuous_calderonPsiT (t : ℝ) : Continuous (calderonPsiT (V := V) t) := by
  have h : calderonPsiT (V := V) t = calderonDilate calderonPsi t :=
    funext (calderonPsiT_eq_dilate t)
  rw [h]; exact (contDiff_calderonDilate contDiff_calderonPsi t).continuous

omit [Nontrivial V] in
theorem continuous_calderonPhiT (t : ℝ) : Continuous (calderonPhiT (V := V) t) := by
  have h : calderonPhiT (V := V) t = calderonDilate calderonPhi t :=
    funext (calderonPhiT_eq_dilate t)
  rw [h]; exact (contDiff_calderonDilate contDiff_calderonPhi t).continuous

omit [Nontrivial V] in
private lemma integral_norm_calderonDilate {f : V → ℝ} {t : ℝ} (ht : 0 < t) :
    ∫ x : V, ‖calderonDilate f t x‖ = ∫ x : V, ‖f x‖ := by
  have hfn : (fun x : V ↦ ‖calderonDilate f t x‖) = calderonDilate (fun x ↦ ‖f x‖) t := by
    ext x
    rw [calderonDilate_apply, calderonDilate_apply, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos ht _).le)]
  rw [hfn, integral_calderonDilate ht]

omit [Nontrivial V] in
private lemma integral_calderonPhiT_sub {t : ℝ} (ht : 0 < t) (y : V) :
    ∫ z : V, calderonPhiT t (z - y) = 1 := by
  simpa using (integral_sub_right_eq_self (calderonPhiT t) y).trans (integral_calderonPhiT ht)

omit [Nontrivial V] in
private lemma integral_norm_calderonPsiT_sub {t : ℝ} (ht : 0 < t) (x : V) :
    ∫ z : V, ‖calderonPsiT t (x - z)‖ = ∫ u : V, ‖calderonPsi u‖ := by
  have h1 : ∫ z : V, ‖calderonPsiT t (x - z)‖ = ∫ u : V, ‖calderonPsiT t u‖ := by
    simpa using integral_sub_left_eq_self (fun u : V ↦ ‖calderonPsiT t u‖) volume x
  rw [h1]
  have h2 : (fun u : V ↦ ‖calderonPsiT t u‖) = fun u : V ↦ ‖calderonDilate calderonPsi t u‖ := by
    ext u; rw [calderonPsiT_eq_dilate]
  rw [h2, integral_norm_calderonDilate ht]

omit [Nontrivial V] in
private lemma calderonPsiT_mul_calderonPhiT_eq_zero_of_lt_dist {t : ℝ} (ht : 0 < t)
    {x y : V} (hlt : t < dist x y) (z : V) :
    calderonPsiT t (x - z) * calderonPhiT t (z - y) = 0 := by
  by_cases h1 : x - z ∈ tsupport (calderonPsiT (V := V) t)
  · have h2 : z - y ∉ tsupport (calderonPhiT (V := V) t) := fun hm ↦ by
      have ha := mem_closedBall_zero_iff.mp (tsupport_calderonPsiT_subset ht h1)
      have hb := mem_closedBall_zero_iff.mp (tsupport_calderonPhiT_subset ht hm)
      have hdist : dist x y ≤ ‖x - z‖ + ‖z - y‖ := by
        rw [dist_eq_norm, show x - y = (x - z) + (z - y) by abel]
        exact norm_add_le _ _
      linarith
    rw [image_eq_zero_of_notMem_tsupport h2, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]

omit [Nontrivial V] in
/-- Fixed-scale paraproduct kernel slice `∫_z ψ_t(x - z) Q_t b(z) φ_t(z - y) dz`. -/
@[expose] noncomputable def paraproductKernelSlice (b : V → ℂ) (t : ℝ) (x y : V) : ℂ :=
  ∫ z : V, (calderonPsiT t (x - z) : ℂ) * calderonQFun t b z * (calderonPhiT t (z - y) : ℂ)

/-- Calderón–Zygmund kernel associated to the BMO paraproduct `paraproductDistOp hb`. -/
@[expose] noncomputable def paraproductKernel (b : V → ℂ) (x y : V) : ℂ :=
  (calderonConst V : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), paraproductKernelSlice b t x y / (t : ℂ)

omit [Nontrivial V] in
@[simp]
theorem paraproductKernelSlice_def (b : V → ℂ) (t : ℝ) (x y : V) :
    paraproductKernelSlice b t x y =
      ∫ z : V, (calderonPsiT t (x - z) : ℂ) * calderonQFun t b z * (calderonPhiT t (z - y) : ℂ) :=
  rfl

@[simp]
theorem paraproductKernel_def (b : V → ℂ) (x y : V) :
    paraproductKernel b x y =
      (calderonConst V : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), paraproductKernelSlice b t x y / (t : ℂ) :=
  rfl

omit [Nontrivial V] in
/-- For `0 < t < dist x y`, the paraproduct kernel slice vanishes identically. -/
theorem paraproductKernelSlice_eq_zero_of_lt_dist (b : V → ℂ) {t : ℝ} (ht : 0 < t)
    {x y : V} (hlt : t < dist x y) : paraproductKernelSlice b t x y = 0 := by
  rw [paraproductKernelSlice_def]
  have hzero : ∀ z : V, (calderonPsiT t (x - z) : ℂ) * calderonQFun t b z *
      (calderonPhiT t (z - y) : ℂ) = 0 := fun z ↦ by
    have hmul : (calderonPsiT t (x - z) : ℂ) * (calderonPhiT t (z - y) : ℂ) = 0 := by
      rw [← Complex.ofReal_mul, calderonPsiT_mul_calderonPhiT_eq_zero_of_lt_dist ht hlt z,
        Complex.ofReal_zero]
    calc (calderonPsiT t (x - z) : ℂ) * calderonQFun t b z * (calderonPhiT t (z - y) : ℂ)
        = calderonQFun t b z * ((calderonPsiT t (x - z) : ℂ) * (calderonPhiT t (z - y) : ℂ)) := by
          ring
      _ = 0 := by rw [hmul, mul_zero]
  simp_rw [hzero]
  exact integral_zero _ _

omit [Nontrivial V] in
theorem integrable_paraproductKernelSlice_integrand {b : V → ℂ} (hb : TauCeti.MemBMO b volume)
    {t : ℝ} (ht : 0 < t) (x y : V) :
    Integrable
      (fun z : V ↦ (calderonPsiT t (x - z) : ℂ) * calderonQFun t b z *
        (calderonPhiT t (z - y) : ℂ)) volume := by
  have hψ_cont : Continuous (fun z : V ↦ (calderonPsiT t (x - z) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((continuous_calderonPsiT t).comp (continuous_const.sub continuous_id))
  have hφ_cont : Continuous (fun z : V ↦ (calderonPhiT t (z - y) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((continuous_calderonPhiT t).comp (continuous_id.sub continuous_const))
  have hQ_cont : Continuous (fun z : V ↦ calderonQFun t b z) :=
    (continuousOn_calderonQFun hb.locallyIntegrable).comp_continuous
      (continuous_id.prodMk continuous_const) (fun z ↦ ⟨mem_univ z, ht⟩)
  have hcs : HasCompactSupport (fun z : V ↦ (calderonPsiT t (x - z) : ℂ) * calderonQFun t b z *
      (calderonPhiT t (z - y) : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y t) fun z hz ↦ by
      by_contra hnot
      have hφ0 : calderonPhiT t (z - y) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot <| by
        have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPhiT_subset ht hm)
        rw [mem_closedBall, dist_eq_norm]
        linarith
      exact hz (by dsimp only; rw [hφ0, Complex.ofReal_zero, mul_zero])
  exact ((hψ_cont.mul hQ_cont).mul hφ_cont).integrable_of_hasCompactSupport hcs

private lemma continuousOn_paraproductKernelSlice {b : V → ℂ} (hb : TauCeti.MemBMO b volume) :
    ContinuousOn (fun q : (V × V) × ℝ ↦ paraproductKernelSlice b q.2 q.1.1 q.1.2)
      ((univ : Set (V × V)) ×ˢ Ioi (0 : ℝ)) := by
  obtain ⟨Mψ, _, hMψ⟩ := exists_sup_calderonPsi' (V := V)
  obtain ⟨Mφ, _, hMφ⟩ := exists_sup_calderonPhi' (V := V)
  obtain ⟨CQ, hCQ⟩ := exists_norm_calderonQFun_le_bmo (V := V)
  set n := finrank ℝ V
  set B := (CQ : ℝ) * (TauCeti.bmoSeminorm b volume).toReal
  refine (isOpen_univ.prod isOpen_Ioi).continuousOn_iff.mpr fun ⟨⟨x₀, y₀⟩, t₀⟩ hq ↦ ?_
  have ht₀ : 0 < t₀ := hq.2
  set U : Set ((V × V) × ℝ) := (ball x₀ t₀ ×ˢ ball y₀ t₀) ×ˢ Ioo (t₀ / 2) (2 * t₀)
  have hU_mem : U ∈ 𝓝 ((x₀, y₀), t₀) :=
    ((isOpen_ball.prod isOpen_ball).prod isOpen_Ioo).mem_nhds
      ⟨⟨mem_ball_self ht₀, mem_ball_self ht₀⟩, ⟨by linarith, by linarith⟩⟩
  set Cbound : ℝ := Mψ * ((t₀ / 2) ^ n)⁻¹ * B * (Mφ * ((t₀ / 2) ^ n)⁻¹)
  set bound : V → ℝ := (ball y₀ (2 * t₀)).indicator fun _ ↦ Cbound
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · filter_upwards [hU_mem] with q hqU
    have htq : 0 < q.2 := lt_trans (by positivity) hqU.2.1
    exact (integrable_paraproductKernelSlice_integrand hb htq q.1.1 q.1.2).aestronglyMeasurable
  · filter_upwards [hU_mem] with q hqU
    refine .of_forall fun z ↦ ?_
    have htq : 0 < q.2 := lt_trans (by positivity) hqU.2.1
    dsimp only [bound]
    by_cases hz : z ∈ ball y₀ (2 * t₀)
    · rw [indicator_of_mem hz, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        calderonPsiT_apply, calderonPhiT_apply, norm_mul, norm_mul,
        Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos htq n).le)]
      have hpow : (q.2 ^ n)⁻¹ ≤ ((t₀ / 2) ^ n)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hqU.2.1.le n)
      have h1 : (q.2 ^ n)⁻¹ * ‖calderonPsi (q.2⁻¹ • (q.1.1 - z))‖ ≤
          Mψ * ((t₀ / 2) ^ n)⁻¹ := by
        calc (q.2 ^ n)⁻¹ * ‖calderonPsi (q.2⁻¹ • (q.1.1 - z))‖
            ≤ ((t₀ / 2) ^ n)⁻¹ * Mψ := mul_le_mul hpow (hMψ _) (norm_nonneg _) (by positivity)
          _ = Mψ * ((t₀ / 2) ^ n)⁻¹ := mul_comm _ _
      have h2 : ‖calderonQFun q.2 b z‖ ≤ B := hCQ hb z htq
      have h3 : (q.2 ^ n)⁻¹ * ‖calderonPhi (q.2⁻¹ • (z - q.1.2))‖ ≤
          Mφ * ((t₀ / 2) ^ n)⁻¹ := by
        calc (q.2 ^ n)⁻¹ * ‖calderonPhi (q.2⁻¹ • (z - q.1.2))‖
            ≤ ((t₀ / 2) ^ n)⁻¹ * Mφ := mul_le_mul hpow (hMφ _) (norm_nonneg _) (by positivity)
          _ = Mφ * ((t₀ / 2) ^ n)⁻¹ := mul_comm _ _
      have h12 : (q.2 ^ n)⁻¹ * ‖calderonPsi (q.2⁻¹ • (q.1.1 - z))‖ * ‖calderonQFun q.2 b z‖ ≤
          Mψ * ((t₀ / 2) ^ n)⁻¹ * B :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      exact mul_le_mul h12 h3 (by positivity) (by positivity)
    · rw [indicator_of_notMem hz]
      have hφ0 : calderonPhiT q.2 (z - q.1.2) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hz <|
        by
          have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPhiT_subset htq hm)
          rw [← dist_eq_norm] at h1
          have h2 : dist q.1.2 y₀ < t₀ := hqU.1.2
          have h3 : q.2 < 2 * t₀ := hqU.2.2
          have htri := dist_triangle z q.1.2 y₀
          rw [mem_ball]; linarith
      rw [hφ0, Complex.ofReal_zero, mul_zero, norm_zero]
  · refine .of_forall fun z ↦ ?_
    have hψ_at : ContinuousAt (fun q : (V × V) × ℝ ↦ (calderonPsiT q.2 (q.1.1 - z) : ℂ))
        ((x₀, y₀), t₀) := by
      have heq : (fun q : (V × V) × ℝ ↦ calderonPsiT q.2 (q.1.1 - z)) =
          fun q : (V × V) × ℝ ↦ (q.2 ^ n)⁻¹ * calderonPsi (q.2⁻¹ • (q.1.1 - z)) := by
        ext q; rw [calderonPsiT_apply]
      refine Complex.continuous_ofReal.continuousAt.comp ?_
      rw [heq]
      exact ((continuousAt_snd.pow n).inv₀ (pow_pos ht₀ n).ne').mul
        (contDiff_calderonPsi.continuous.continuousAt.comp
          ((continuousAt_snd.inv₀ ht₀.ne').smul
            ((continuousAt_fst.comp continuousAt_fst).sub continuousAt_const)))
    have hφ_at : ContinuousAt (fun q : (V × V) × ℝ ↦ (calderonPhiT q.2 (z - q.1.2) : ℂ))
        ((x₀, y₀), t₀) := by
      have heq : (fun q : (V × V) × ℝ ↦ calderonPhiT q.2 (z - q.1.2)) =
          fun q : (V × V) × ℝ ↦ (q.2 ^ n)⁻¹ * calderonPhi (q.2⁻¹ • (z - q.1.2)) := by
        ext q; rw [calderonPhiT_apply]
      refine Complex.continuous_ofReal.continuousAt.comp ?_
      rw [heq]
      exact ((continuousAt_snd.pow n).inv₀ (pow_pos ht₀ n).ne').mul
        (contDiff_calderonPhi.continuous.continuousAt.comp
          ((continuousAt_snd.inv₀ ht₀.ne').smul
            (continuousAt_const.sub (continuousAt_snd.comp continuousAt_fst))))
    have hQ_at : ContinuousAt (fun q : (V × V) × ℝ ↦ calderonQFun q.2 b z) ((x₀, y₀), t₀) := by
      have hQ0 : ContinuousAt (fun p : V × ℝ ↦ calderonQFun p.2 b p.1) (z, t₀) :=
        (continuousOn_calderonQFun hb.locallyIntegrable).continuousAt
          ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ z, ht₀⟩)
      have hg : ContinuousAt (fun q : (V × V) × ℝ ↦ (z, q.2)) ((x₀, y₀), t₀) :=
        continuousAt_const.prodMk continuousAt_snd
      exact ContinuousAt.comp (f := fun q : (V × V) × ℝ ↦ (z, q.2)) hQ0 hg
    exact (hψ_at.mul hQ_at).mul hφ_at

private lemma stronglyMeasurable_paraproductKernel {b : V → ℂ} (hb : TauCeti.MemBMO b volume) :
    StronglyMeasurable (Function.uncurry (paraproductKernel b)) := by
  set S : Set ((V × V) × ℝ) := (univ : Set (V × V)) ×ˢ Ioi (0 : ℝ)
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioi
  set G : (V × V) × ℝ → ℂ :=
    S.indicator fun q ↦ paraproductKernelSlice b q.2 q.1.1 q.1.2 / (q.2 : ℂ)
  have hG_meas : Measurable G := by
    refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
    · have hcont : ContinuousOn
          (fun q : (V × V) × ℝ ↦ paraproductKernelSlice b q.2 q.1.1 q.1.2 / (q.2 : ℂ)) S :=
        (continuousOn_paraproductKernelSlice hb).div
          (Complex.continuous_ofReal.comp continuous_snd).continuousOn
          (fun q hq ↦ Complex.ofReal_ne_zero.mpr hq.2.ne')
      have hrestr : S.domRestrict G =
          S.domRestrict (fun q ↦ paraproductKernelSlice b q.2 q.1.1 q.1.2 / (q.2 : ℂ)) := by
        ext ⟨q, hq⟩; simp [G, indicator_of_mem hq]
      rw [hrestr]
      exact (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
    · have hrestr : Sᶜ.domRestrict G = fun _ ↦ 0 := by
        ext ⟨q, hq⟩; simp [G, indicator_of_notMem hq]
      rw [hrestr]; exact measurable_const
  have hint_sm : StronglyMeasurable
      (fun p : V × V ↦ ∫ t in Ioi (0 : ℝ), G (p, t)) :=
    StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := G) hG_meas.stronglyMeasurable
  have heq : Function.uncurry (paraproductKernel b) =
      fun p : V × V ↦ (calderonConst V : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), G (p, t) := by
    ext ⟨x, y⟩
    simp only [Function.uncurry_apply_pair, paraproductKernel]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp [G, S, indicator_of_mem (show ((x, y), t) ∈ S from ⟨mem_univ _, ht⟩)]
  rw [heq]
  exact stronglyMeasurable_const.mul hint_sm

omit [Nontrivial V] in
private lemma integrable_calderonPhiT_sub {t : ℝ} (ht : 0 < t) (y : V) :
    Integrable (fun z : V ↦ calderonPhiT t (z - y)) volume := by
  have hcont : Continuous (fun z : V ↦ calderonPhiT t (z - y)) :=
    (continuous_calderonPhiT t).comp (continuous_id.sub continuous_const)
  have hcs : HasCompactSupport (fun z : V ↦ calderonPhiT t (z - y)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y t) fun z hz ↦ by
      by_contra hnot
      have h0 : calderonPhiT t (z - y) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot <| by
        have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPhiT_subset ht hm)
        rw [mem_closedBall, dist_eq_norm]; linarith
      exact hz h0
  exact hcont.integrable_of_hasCompactSupport hcs

private lemma exists_norm_paraproductKernelSlice_le :
    ∃ A : ℝ, 0 < A ∧ ∀ {b : V → ℂ}, TauCeti.MemBMO b volume →
      ∀ {t : ℝ}, 0 < t → ∀ x y : V,
        ‖paraproductKernelSlice b t x y‖ ≤
          A * (TauCeti.bmoSeminorm b volume).toReal * (t ^ finrank ℝ V)⁻¹ := by
  obtain ⟨Mψ, hMψ0, hMψ⟩ := exists_sup_calderonPsi' (V := V)
  obtain ⟨CQ, hCQ⟩ := exists_norm_calderonQFun_le_bmo (V := V)
  set A : ℝ := Mψ * max (CQ : ℝ) 1
  refine ⟨A, by positivity, fun {b} hb {t} ht x y ↦ ?_⟩
  rw [paraproductKernelSlice_def]
  set B := A * (TauCeti.bmoSeminorm b volume).toReal * (t ^ finrank ℝ V)⁻¹
  have hφ_int : Integrable (fun z : V ↦ calderonPhiT t (z - y)) volume :=
    integrable_calderonPhiT_sub ht y
  calc ‖∫ z : V, (calderonPsiT t (x - z) : ℂ) * calderonQFun t b z * (calderonPhiT t (z - y) : ℂ)‖
      ≤ ∫ z : V, ‖(calderonPsiT t (x - z) : ℂ) * calderonQFun t b z *
          (calderonPhiT t (z - y) : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : V, B * calderonPhiT t (z - y) := by
        refine integral_mono (integrable_paraproductKernelSlice_integrand hb ht x y).norm
          (hφ_int.const_mul B) fun z ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, calderonPsiT_apply,
          norm_mul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (calderonPhiT_nonneg ht _)]
        have h1 : (t ^ finrank ℝ V)⁻¹ * ‖calderonPsi (t⁻¹ • (x - z))‖ ≤
            Mψ * (t ^ finrank ℝ V)⁻¹ := by
          calc (t ^ finrank ℝ V)⁻¹ * ‖calderonPsi (t⁻¹ • (x - z))‖
              ≤ (t ^ finrank ℝ V)⁻¹ * Mψ :=
                mul_le_mul_of_nonneg_left (hMψ _) (by positivity)
            _ = Mψ * (t ^ finrank ℝ V)⁻¹ := mul_comm _ _
        have h2 : ‖calderonQFun t b z‖ ≤ max (CQ : ℝ) 1 * (TauCeti.bmoSeminorm b volume).toReal :=
          (hCQ hb z ht).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg)
        have h12 : (t ^ finrank ℝ V)⁻¹ * ‖calderonPsi (t⁻¹ • (x - z))‖ * ‖calderonQFun t b z‖ ≤
            B := by
          calc (t ^ finrank ℝ V)⁻¹ * ‖calderonPsi (t⁻¹ • (x - z))‖ * ‖calderonQFun t b z‖
              ≤ (Mψ * (t ^ finrank ℝ V)⁻¹) *
                  (max (CQ : ℝ) 1 * (TauCeti.bmoSeminorm b volume).toReal) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = B := by dsimp only [B, A]; ring
        exact mul_le_mul_of_nonneg_right h12 (calderonPhiT_nonneg ht _)
    _ = B * ∫ z : V, calderonPhiT t (z - y) := integral_const_mul _ _
    _ = B := by rw [integral_calderonPhiT_sub ht y, mul_one]

private lemma exists_norm_paraproductKernelSlice_sub_right_le :
    ∃ A : ℝ, 0 < A ∧ ∀ {b : V → ℂ}, TauCeti.MemBMO b volume →
      ∀ {t : ℝ}, 0 < t → ∀ x y y' : V,
        ‖paraproductKernelSlice b t x y - paraproductKernelSlice b t x y'‖ ≤
          A * (TauCeti.bmoSeminorm b volume).toReal *
            dist y y' * (t ^ finrank ℝ V)⁻¹ * t⁻¹ := by
  obtain ⟨M1, hM10, hM1⟩ :=
    exists_dilate_lipschitz (contDiff_calderonPhi (V := V)) hasCompactSupport_calderonPhi
  obtain ⟨CQ, hCQ⟩ := exists_norm_calderonQFun_le_bmo (V := V)
  set L1 : ℝ := ∫ u : V, ‖calderonPsi u‖
  set A : ℝ := max (CQ : ℝ) 1 * M1 * max L1 1
  refine ⟨A, by positivity, fun {b} hb {t} ht x y y' ↦ ?_⟩
  rw [paraproductKernelSlice_def, paraproductKernelSlice_def,
    ← integral_sub (integrable_paraproductKernelSlice_integrand hb ht x y)
      (integrable_paraproductKernelSlice_integrand hb ht x y')]
  set K0 : ℝ := max (CQ : ℝ) 1 * (TauCeti.bmoSeminorm b volume).toReal *
    (M1 * (t ^ finrank ℝ V)⁻¹ * t⁻¹ * dist y y')
  have hψ_int : Integrable (fun z : V ↦ ‖calderonPsiT t (x - z)‖) volume := by
    have hcont : Continuous (fun z : V ↦ calderonPsiT t (x - z)) :=
      (continuous_calderonPsiT t).comp (continuous_const.sub continuous_id)
    have hcs : HasCompactSupport (fun z : V ↦ calderonPsiT t (x - z)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x t) fun z hz ↦ by
        by_contra hnot
        have h0 : calderonPsiT t (x - z) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot <| by
          have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPsiT_subset ht hm)
          rw [mem_closedBall, dist_comm, dist_eq_norm]; linarith
        exact hz h0
    exact (hcont.integrable_of_hasCompactSupport hcs).norm
  have hsub_int := (integrable_paraproductKernelSlice_integrand hb ht x y).sub
    (integrable_paraproductKernelSlice_integrand hb ht x y')
  calc ‖∫ z : V, ((calderonPsiT t (x - z) : ℂ) * calderonQFun t b z *
            (calderonPhiT t (z - y) : ℂ) -
          (calderonPsiT t (x - z) : ℂ) * calderonQFun t b z *
            (calderonPhiT t (z - y') : ℂ))‖
      ≤ ∫ z : V, ‖(calderonPsiT t (x - z) : ℂ) * calderonQFun t b z *
            (calderonPhiT t (z - y) : ℂ) -
          (calderonPsiT t (x - z) : ℂ) * calderonQFun t b z *
            (calderonPhiT t (z - y') : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : V, K0 * ‖calderonPsiT t (x - z)‖ := by
        refine integral_mono hsub_int.norm (hψ_int.const_mul K0) fun z ↦ ?_
        have hfact : (calderonPsiT t (x - z) : ℂ) * calderonQFun t b z *
              (calderonPhiT t (z - y) : ℂ) -
            (calderonPsiT t (x - z) : ℂ) * calderonQFun t b z *
              (calderonPhiT t (z - y') : ℂ) =
            (calderonPsiT t (x - z) : ℂ) * calderonQFun t b z *
              ((calderonPhiT t (z - y) - calderonPhiT t (z - y') : ℝ) : ℂ) := by
          push_cast; ring
        rw [hfact, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
        have hlip : ‖calderonPhiT t (z - y) - calderonPhiT t (z - y')‖ ≤
            M1 * (t ^ finrank ℝ V)⁻¹ * t⁻¹ * dist y y' := by
          rw [calderonPhiT_eq_dilate, calderonPhiT_eq_dilate, dist_eq_norm]
          have h1 := hM1 ht (z - y) (z - y')
          rw [show (z - y) - (z - y') = -(y - y') by abel, norm_neg] at h1
          exact h1
        have hQ : ‖calderonQFun t b z‖ ≤ max (CQ : ℝ) 1 * (TauCeti.bmoSeminorm b volume).toReal :=
          (hCQ hb z ht).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg)
        calc ‖calderonPsiT t (x - z)‖ * ‖calderonQFun t b z‖ *
              ‖calderonPhiT t (z - y) - calderonPhiT t (z - y')‖
            ≤ ‖calderonPsiT t (x - z)‖ *
                (max (CQ : ℝ) 1 * (TauCeti.bmoSeminorm b volume).toReal) *
                (M1 * (t ^ finrank ℝ V)⁻¹ * t⁻¹ * dist y y') :=
              mul_le_mul (mul_le_mul_of_nonneg_left hQ (norm_nonneg _)) hlip
                (norm_nonneg _) (by positivity)
          _ = K0 * ‖calderonPsiT t (x - z)‖ := by dsimp only [K0]; ring
    _ = K0 * L1 := by rw [integral_const_mul, integral_norm_calderonPsiT_sub ht x]
    _ ≤ K0 * max L1 1 := mul_le_mul_of_nonneg_left (le_max_left L1 1) (by positivity)
    _ = A * (TauCeti.bmoSeminorm b volume).toReal * dist y y' *
          (t ^ finrank ℝ V)⁻¹ * t⁻¹ := by dsimp only [K0, A]; ring

private lemma exists_norm_paraproductKernelSlice_sub_left_le :
    ∃ A : ℝ, 0 < A ∧ ∀ {b : V → ℂ}, TauCeti.MemBMO b volume →
      ∀ {t : ℝ}, 0 < t → ∀ x x' y : V,
        ‖paraproductKernelSlice b t x y - paraproductKernelSlice b t x' y‖ ≤
          A * (TauCeti.bmoSeminorm b volume).toReal *
            dist x x' * (t ^ finrank ℝ V)⁻¹ * t⁻¹ := by
  obtain ⟨M1, hM10, hM1⟩ :=
    exists_dilate_lipschitz (contDiff_calderonPsi (V := V)) hasCompactSupport_calderonPsi
  obtain ⟨CQ, hCQ⟩ := exists_norm_calderonQFun_le_bmo (V := V)
  set A : ℝ := max (CQ : ℝ) 1 * M1
  refine ⟨A, by positivity, fun {b} hb {t} ht x x' y ↦ ?_⟩
  rw [paraproductKernelSlice_def, paraproductKernelSlice_def,
    ← integral_sub (integrable_paraproductKernelSlice_integrand hb ht x y)
      (integrable_paraproductKernelSlice_integrand hb ht x' y)]
  set K0 : ℝ := A * (TauCeti.bmoSeminorm b volume).toReal *
    dist x x' * (t ^ finrank ℝ V)⁻¹ * t⁻¹
  have hφ_int : Integrable (fun z : V ↦ calderonPhiT t (z - y)) volume :=
    integrable_calderonPhiT_sub ht y
  have hsub_int := (integrable_paraproductKernelSlice_integrand hb ht x y).sub
    (integrable_paraproductKernelSlice_integrand hb ht x' y)
  calc ‖∫ z : V, ((calderonPsiT t (x - z) : ℂ) * calderonQFun t b z *
            (calderonPhiT t (z - y) : ℂ) -
          (calderonPsiT t (x' - z) : ℂ) * calderonQFun t b z *
            (calderonPhiT t (z - y) : ℂ))‖
      ≤ ∫ z : V, ‖(calderonPsiT t (x - z) : ℂ) * calderonQFun t b z *
            (calderonPhiT t (z - y) : ℂ) -
          (calderonPsiT t (x' - z) : ℂ) * calderonQFun t b z *
            (calderonPhiT t (z - y) : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : V, K0 * calderonPhiT t (z - y) := by
        refine integral_mono hsub_int.norm (hφ_int.const_mul K0) fun z ↦ ?_
        have hfact : (calderonPsiT t (x - z) : ℂ) * calderonQFun t b z *
              (calderonPhiT t (z - y) : ℂ) -
            (calderonPsiT t (x' - z) : ℂ) * calderonQFun t b z *
              (calderonPhiT t (z - y) : ℂ) =
            ((calderonPsiT t (x - z) - calderonPsiT t (x' - z) : ℝ) : ℂ) *
              calderonQFun t b z * (calderonPhiT t (z - y) : ℂ) := by
          push_cast; ring
        rw [hfact, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (calderonPhiT_nonneg ht _)]
        have hlip : ‖calderonPsiT t (x - z) - calderonPsiT t (x' - z)‖ ≤
            M1 * (t ^ finrank ℝ V)⁻¹ * t⁻¹ * dist x x' := by
          rw [calderonPsiT_eq_dilate, calderonPsiT_eq_dilate, dist_eq_norm]
          have h1 := hM1 ht (x - z) (x' - z)
          rw [show (x - z) - (x' - z) = x - x' by abel] at h1
          exact h1
        have hQ : ‖calderonQFun t b z‖ ≤ max (CQ : ℝ) 1 * (TauCeti.bmoSeminorm b volume).toReal :=
          (hCQ hb z ht).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg)
        have h12 : ‖calderonPsiT t (x - z) - calderonPsiT t (x' - z)‖ * ‖calderonQFun t b z‖ ≤
            K0 := by
          calc ‖calderonPsiT t (x - z) - calderonPsiT t (x' - z)‖ * ‖calderonQFun t b z‖
              ≤ (M1 * (t ^ finrank ℝ V)⁻¹ * t⁻¹ * dist x x') *
                  (max (CQ : ℝ) 1 * (TauCeti.bmoSeminorm b volume).toReal) :=
                mul_le_mul hlip hQ (norm_nonneg _) (by positivity)
            _ = K0 := by dsimp only [K0, A]; ring
        exact mul_le_mul_of_nonneg_right h12 (calderonPhiT_nonneg ht _)
    _ = K0 * ∫ z : V, calderonPhiT t (z - y) := integral_const_mul _ _
    _ = K0 := by rw [integral_calderonPhiT_sub ht y, mul_one]

theorem integrableOn_paraproductKernelSlice_div {b : V → ℂ} (hb : TauCeti.MemBMO b volume)
    {x y : V} (hxy : x ≠ y) :
    IntegrableOn (fun t : ℝ ↦ paraproductKernelSlice b t x y / (t : ℂ)) (Ioi (0 : ℝ)) volume := by
  obtain ⟨A, _, hA⟩ := exists_norm_paraproductKernelSlice_le (V := V)
  set r : ℝ := dist x y
  have hr : 0 < r := dist_pos.mpr hxy
  set n := finrank ℝ V
  have hn : 1 ≤ n := Nat.succ_le_of_lt (finrank_pos (R := ℝ) (M := V))
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ paraproductKernelSlice b t x y / (t : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ paraproductKernelSlice b t x y / (t : ℂ))
        (Ioi (0 : ℝ)) :=
      ((continuousOn_paraproductKernelSlice hb).comp
        ((continuousOn_const (c := (x, y))).prodMk continuousOn_id)
        (fun t ht ↦ ⟨mem_univ _, ht⟩)).div
        Complex.continuous_ofReal.continuousOn (fun t ht ↦ Complex.ofReal_ne_zero.mpr ht.ne')
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  set C0 : ℝ := A * (TauCeti.bmoSeminorm b volume).toReal
  have hdom_int : IntegrableOn
      ((Ioi r).indicator fun t : ℝ ↦ C0 * t ^ (-((n : ℝ) + 1))) (Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ C0 * t ^ (-((n : ℝ) + 1))) (Ioi r) volume :=
      (integrableOn_Ioi_rpow_of_lt (by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith) hr).const_mul C0
    exact (integrableOn_indicator_iff (s := Ioi r) measurableSet_Ioi.nullMeasurableSet).mpr
      (h1.mono_set inter_subset_left)
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ r := by rw [ae_iff]; simp
  refine hdom_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne] with t ht htr
  by_cases hgt : r < t
  · rw [indicator_of_mem hgt, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have hpow : (t ^ n)⁻¹ / t = t ^ (-((n : ℝ) + 1)) := by
      rw [div_eq_mul_inv, Real.rpow_neg ht.le, Real.rpow_add ht, Real.rpow_natCast,
        Real.rpow_one, mul_inv]
    calc ‖paraproductKernelSlice b t x y‖ / t
        ≤ (C0 * (t ^ n)⁻¹) / t := div_le_div_of_nonneg_right (hA hb ht x y) ht.le
      _ = C0 * t ^ (-((n : ℝ) + 1)) := by rw [mul_div_assoc, hpow]
  · have hlt : t < r := lt_of_le_of_ne (not_lt.mp hgt) htr
    rw [indicator_of_notMem hgt,
      paraproductKernelSlice_eq_zero_of_lt_dist b ht hlt, zero_div, norm_zero]

theorem paraproductKernel_eq_setIntegral_Ioi (b : V → ℂ)
    {x y : V} {r : ℝ} (hr : 0 < r) (hrd : r ≤ dist x y) :
    paraproductKernel b x y =
      (calderonConst V : ℂ)⁻¹ * ∫ t in Ioi r, paraproductKernelSlice b t x y / (t : ℂ) := by
  rw [paraproductKernel]
  congr 1
  have hsub : Ioi r ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hr.le
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ r := by
    rw [ae_iff]; simp
  filter_upwards [hne] with t htr
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · by_cases hgt : r < t
    · rw [indicator_of_mem ht, indicator_of_mem hgt]
    · have hlt : t < r := lt_of_le_of_ne (not_lt.mp hgt) htr
      rw [indicator_of_mem ht, indicator_of_notMem hgt,
        paraproductKernelSlice_eq_zero_of_lt_dist b ht (hlt.trans_le hrd), zero_div]
  · rw [indicator_of_notMem ht, indicator_of_notMem (fun h ↦ ht (hsub h))]

/-- The paraproduct kernel `paraproductKernel b` is a standard Calderón–Zygmund kernel with
smoothness exponent `δ = 1`. -/
theorem isStandardCZKernel_paraproductKernel {b : V → ℂ} (hb : TauCeti.MemBMO b volume) :
    ∃ C₀ C : ℝ≥0, IsStandardCZKernel (paraproductKernel b) C₀ C 1 := by
  obtain ⟨A0, hA0, hsize⟩ := exists_norm_paraproductKernelSlice_le (V := V)
  obtain ⟨AR, hAR, hright⟩ := exists_norm_paraproductKernelSlice_sub_right_le (V := V)
  obtain ⟨AL, hAL, hleft⟩ := exists_norm_paraproductKernelSlice_sub_left_le (V := V)
  set n := finrank ℝ V
  have hn : 1 ≤ n := Nat.succ_le_of_lt (finrank_pos (R := ℝ) (M := V))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set M := (TauCeti.bmoSeminorm b volume).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  set cψ := calderonConst V
  have hcψ : 0 < cψ := calderonConst_pos
  set C0_r : ℝ := cψ⁻¹ * A0 * M / (n : ℝ)
  set C1_r : ℝ := cψ⁻¹ * max AR AL * M * (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1)
  refine ⟨Real.toNNReal C0_r, Real.toNNReal C1_r, inferInstance,
    stronglyMeasurable_paraproductKernel hb, zero_lt_one, ?_, ?_, ?_⟩
  · intro x y hxy
    set r : ℝ := dist x y
    have hr : 0 < r := dist_pos.mpr hxy
    rw [paraproductKernel_eq_setIntegral_Ioi b hr le_rfl, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hcψ.le, Real.coe_toNNReal _ (by positivity)]
    have hint_r : IntegrableOn (fun t : ℝ ↦ paraproductKernelSlice b t x y / (t : ℂ))
        (Ioi r) volume :=
      (integrableOn_paraproductKernelSlice_div hb hxy).mono_set (Ioi_subset_Ioi hr.le)
    have hpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-((n : ℝ) + 1))) (Ioi r) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hr
    have hbound : ∫ t in Ioi r, ‖paraproductKernelSlice b t x y / (t : ℂ)‖ ≤
        A0 * M * ∫ t in Ioi r, t ^ (-((n : ℝ) + 1)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_r.norm (hpow_int.const_mul _) measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := hr.trans ht
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have hpow : (t ^ n)⁻¹ / t = t ^ (-((n : ℝ) + 1)) := by
        rw [div_eq_mul_inv, Real.rpow_neg ht0.le, Real.rpow_add ht0, Real.rpow_natCast,
          Real.rpow_one, mul_inv]
      calc ‖paraproductKernelSlice b t x y‖ / t
          ≤ (A0 * M * (t ^ n)⁻¹) / t := div_le_div_of_nonneg_right (hsize hb ht0 x y) ht0.le
        _ = A0 * M * t ^ (-((n : ℝ) + 1)) := by rw [mul_div_assoc, hpow]
    have hval : ∫ t in Ioi r, t ^ (-((n : ℝ) + 1)) = r ^ (-(n : ℝ)) / (n : ℝ) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) hr]
      have h1 : -((n : ℝ) + 1) + 1 = -(n : ℝ) := by ring
      rw [h1, neg_div_neg_eq]
    calc cψ⁻¹ * ‖∫ t in Ioi r, paraproductKernelSlice b t x y / (t : ℂ)‖
        ≤ cψ⁻¹ * ∫ t in Ioi r, ‖paraproductKernelSlice b t x y / (t : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ cψ⁻¹ * (A0 * M * (r ^ (-(n : ℝ)) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (hbound.trans_eq (by rw [hval])) (by positivity)
      _ = C0_r * r ^ (-(n : ℝ)) := by dsimp only [C0_r]; ring
  · intro x y y' hdist
    have hxy'_pos : 0 < dist x y' := lt_of_le_of_lt (by positivity) hdist
    have hxy_pos : dist x y' / 2 < dist x y := by
      have htri := dist_triangle x y y'
      linarith
    set r : ℝ := dist x y' / 2
    have hr : 0 < r := by positivity
    have hxy : x ≠ y := dist_pos.mp (hr.trans hxy_pos)
    have hxy' : x ≠ y' := dist_pos.mp hxy'_pos
    rw [paraproductKernel_eq_setIntegral_Ioi b hr hxy_pos.le,
      paraproductKernel_eq_setIntegral_Ioi b hr (by dsimp only [r]; linarith),
      ← mul_sub, ← integral_sub
        ((integrableOn_paraproductKernelSlice_div hb hxy).mono_set (Ioi_subset_Ioi hr.le))
        ((integrableOn_paraproductKernelSlice_div hb hxy').mono_set (Ioi_subset_Ioi hr.le)),
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hcψ.le,
      Real.coe_toNNReal _ (by positivity)]
    have hsub_int : IntegrableOn
        (fun t : ℝ ↦ paraproductKernelSlice b t x y / (t : ℂ) -
          paraproductKernelSlice b t x y' / (t : ℂ)) (Ioi r) volume :=
      ((integrableOn_paraproductKernelSlice_div hb hxy).mono_set (Ioi_subset_Ioi hr.le)).sub
        ((integrableOn_paraproductKernelSlice_div hb hxy').mono_set (Ioi_subset_Ioi hr.le))
    have hpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-((n : ℝ) + 2))) (Ioi r) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hr
    have hbound : ∫ t in Ioi r, ‖paraproductKernelSlice b t x y / (t : ℂ) -
          paraproductKernelSlice b t x y' / (t : ℂ)‖ ≤
        (max AR AL * M * dist y y') * ∫ t in Ioi r, t ^ (-((n : ℝ) + 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hsub_int.norm (hpow_int.const_mul _) measurableSet_Ioi
        fun t ht ↦ ?_
      have ht0 : 0 < t := hr.trans ht
      rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have hpow : (t ^ n)⁻¹ * t⁻¹ / t = t ^ (-((n : ℝ) + 2)) := by
        have h2 : (n : ℝ) + 2 = (n : ℝ) + 1 + 1 := by ring
        rw [div_eq_mul_inv, h2, Real.rpow_neg ht0.le, Real.rpow_add ht0, Real.rpow_add ht0,
          Real.rpow_natCast, Real.rpow_one, mul_inv, mul_inv]
      have hle : ‖paraproductKernelSlice b t x y - paraproductKernelSlice b t x y'‖ ≤
          max AR AL * M * dist y y' * (t ^ n)⁻¹ * t⁻¹ :=
        (hright hb ht0 x y y').trans (by gcongr; exact le_max_left _ _)
      calc ‖paraproductKernelSlice b t x y - paraproductKernelSlice b t x y'‖ / t
          ≤ (max AR AL * M * dist y y' * (t ^ n)⁻¹ * t⁻¹) / t :=
            div_le_div_of_nonneg_right hle ht0.le
        _ = max AR AL * M * dist y y' * t ^ (-((n : ℝ) + 2)) := by
            rw [← hpow]; ring
    have hval : ∫ t in Ioi r, t ^ (-((n : ℝ) + 2)) =
        (2 : ℝ) ^ (n + 1) * dist x y' ^ (-((n : ℝ) + 1)) / ((n : ℝ) + 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) hr]
      have h1 : -((n : ℝ) + 2) + 1 = -((n : ℝ) + 1) := by ring
      rw [h1, neg_div_neg_eq]
      congr 1
      dsimp only [r]
      rw [Real.div_rpow hxy'_pos.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
        mul_comm, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    calc cψ⁻¹ * ‖∫ t in Ioi r, (paraproductKernelSlice b t x y / (t : ℂ) -
            paraproductKernelSlice b t x y' / (t : ℂ))‖
        ≤ cψ⁻¹ * ∫ t in Ioi r, ‖paraproductKernelSlice b t x y / (t : ℂ) -
            paraproductKernelSlice b t x y' / (t : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ cψ⁻¹ * (max AR AL * M * dist y y' *
            ((2 : ℝ) ^ (n + 1) * dist x y' ^ (-((n : ℝ) + 1)) / ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (hbound.trans_eq (by rw [hval])) (by positivity)
      _ = C1_r * (dist y y' ^ (1 : ℝ) * dist x y' ^ (-((n : ℝ) + 1))) := by
          rw [Real.rpow_one]; dsimp only [C1_r]; ring
  · intro x x' y hdist
    have hx'y_pos : 0 < dist x' y := lt_of_le_of_lt (by positivity) hdist
    have hxy_pos : dist x' y / 2 < dist x y := by
      have htri := dist_triangle x' x y
      rw [dist_comm x' x] at htri
      linarith
    set r : ℝ := dist x' y / 2
    have hr : 0 < r := by positivity
    have hxy : x ≠ y := dist_pos.mp (hr.trans hxy_pos)
    have hx'y : x' ≠ y := dist_pos.mp hx'y_pos
    rw [paraproductKernel_eq_setIntegral_Ioi b hr hxy_pos.le,
      paraproductKernel_eq_setIntegral_Ioi b hr (by dsimp only [r]; linarith),
      ← mul_sub, ← integral_sub
        ((integrableOn_paraproductKernelSlice_div hb hxy).mono_set (Ioi_subset_Ioi hr.le))
        ((integrableOn_paraproductKernelSlice_div hb hx'y).mono_set (Ioi_subset_Ioi hr.le)),
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hcψ.le,
      Real.coe_toNNReal _ (by positivity)]
    have hsub_int : IntegrableOn
        (fun t : ℝ ↦ paraproductKernelSlice b t x y / (t : ℂ) -
          paraproductKernelSlice b t x' y / (t : ℂ)) (Ioi r) volume :=
      ((integrableOn_paraproductKernelSlice_div hb hxy).mono_set (Ioi_subset_Ioi hr.le)).sub
        ((integrableOn_paraproductKernelSlice_div hb hx'y).mono_set (Ioi_subset_Ioi hr.le))
    have hpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-((n : ℝ) + 2))) (Ioi r) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hr
    have hbound : ∫ t in Ioi r, ‖paraproductKernelSlice b t x y / (t : ℂ) -
          paraproductKernelSlice b t x' y / (t : ℂ)‖ ≤
        (max AR AL * M * dist x x') * ∫ t in Ioi r, t ^ (-((n : ℝ) + 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hsub_int.norm (hpow_int.const_mul _) measurableSet_Ioi
        fun t ht ↦ ?_
      have ht0 : 0 < t := hr.trans ht
      rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have hpow : (t ^ n)⁻¹ * t⁻¹ / t = t ^ (-((n : ℝ) + 2)) := by
        have h2 : (n : ℝ) + 2 = (n : ℝ) + 1 + 1 := by ring
        rw [div_eq_mul_inv, h2, Real.rpow_neg ht0.le, Real.rpow_add ht0, Real.rpow_add ht0,
          Real.rpow_natCast, Real.rpow_one, mul_inv, mul_inv]
      have hle : ‖paraproductKernelSlice b t x y - paraproductKernelSlice b t x' y‖ ≤
          max AR AL * M * dist x x' * (t ^ n)⁻¹ * t⁻¹ :=
        (hleft hb ht0 x x' y).trans (by gcongr; exact le_max_right _ _)
      calc ‖paraproductKernelSlice b t x y - paraproductKernelSlice b t x' y‖ / t
          ≤ (max AR AL * M * dist x x' * (t ^ n)⁻¹ * t⁻¹) / t :=
            div_le_div_of_nonneg_right hle ht0.le
        _ = max AR AL * M * dist x x' * t ^ (-((n : ℝ) + 2)) := by
            rw [← hpow]; ring
    have hval : ∫ t in Ioi r, t ^ (-((n : ℝ) + 2)) =
        (2 : ℝ) ^ (n + 1) * dist x' y ^ (-((n : ℝ) + 1)) / ((n : ℝ) + 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) hr]
      have h1 : -((n : ℝ) + 2) + 1 = -((n : ℝ) + 1) := by ring
      rw [h1, neg_div_neg_eq]
      congr 1
      dsimp only [r]
      rw [Real.div_rpow hx'y_pos.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
        mul_comm, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    calc cψ⁻¹ * ‖∫ t in Ioi r, (paraproductKernelSlice b t x y / (t : ℂ) -
            paraproductKernelSlice b t x' y / (t : ℂ))‖
        ≤ cψ⁻¹ * ∫ t in Ioi r, ‖paraproductKernelSlice b t x y / (t : ℂ) -
            paraproductKernelSlice b t x' y / (t : ℂ)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ cψ⁻¹ * (max AR AL * M * dist x x' *
            ((2 : ℝ) ^ (n + 1) * dist x' y ^ (-((n : ℝ) + 1)) / ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (hbound.trans_eq (by rw [hval])) (by positivity)
      _ = C1_r * (dist x x' ^ (1 : ℝ) * dist x' y ^ (-((n : ℝ) + 1))) := by
          rw [Real.rpow_one]; dsimp only [C1_r]; ring

omit [Nontrivial V] in
theorem continuousOn_calderonPsiT_prod {S : Set ((ℝ × V) × (V × V))}
    (hS : ∀ p ∈ S, 0 < p.1.1) :
    ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ (calderonPsiT p.1.1 (p.2.1 - p.1.2) : ℂ)) S := by
  set n := finrank ℝ V
  have heq : (fun p : (ℝ × V) × (V × V) ↦ calderonPsiT p.1.1 (p.2.1 - p.1.2)) =
      fun p : (ℝ × V) × (V × V) ↦ (p.1.1 ^ n)⁻¹ * calderonPsi (p.1.1⁻¹ • (p.2.1 - p.1.2)) := by
    ext p; rw [calderonPsiT_apply]
  refine Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _)
  rw [heq]
  have ht : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ p.1.1) S :=
    (continuous_fst.comp continuous_fst).continuousOn
  exact ((ht.pow n).inv₀ fun p hp ↦ (pow_pos (hS p hp) n).ne').mul
    (contDiff_calderonPsi.continuous.continuousOn.comp
      ((ht.inv₀ fun p hp ↦ (hS p hp).ne').smul
        ((continuous_fst.comp continuous_snd).sub
          (continuous_snd.comp continuous_fst)).continuousOn)
      (mapsTo_univ _ _))

omit [Nontrivial V] in
theorem continuousOn_calderonPhiT_prod {S : Set ((ℝ × V) × (V × V))}
    (hS : ∀ p ∈ S, 0 < p.1.1) :
    ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ (calderonPhiT p.1.1 (p.1.2 - p.2.2) : ℂ)) S := by
  set n := finrank ℝ V
  have heq : (fun p : (ℝ × V) × (V × V) ↦ calderonPhiT p.1.1 (p.1.2 - p.2.2)) =
      fun p : (ℝ × V) × (V × V) ↦ (p.1.1 ^ n)⁻¹ * calderonPhi (p.1.1⁻¹ • (p.1.2 - p.2.2)) := by
    ext p; rw [calderonPhiT_apply]
  refine Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _)
  rw [heq]
  have ht : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ p.1.1) S :=
    (continuous_fst.comp continuous_fst).continuousOn
  exact ((ht.pow n).inv₀ fun p hp ↦ (pow_pos (hS p hp) n).ne').mul
    (contDiff_calderonPhi.continuous.continuousOn.comp
      ((ht.inv₀ fun p hp ↦ (hS p hp).ne').smul
        ((continuous_snd.comp continuous_fst).sub
          (continuous_snd.comp continuous_snd)).continuousOn)
      (mapsTo_univ _ _))

omit [Nontrivial V] in
theorem lintegral_enorm_calderonPhiT_sub {t : ℝ} (ht : 0 < t) (y : V) :
    ∫⁻ z : V, ‖calderonPhiT t (z - y)‖ₑ = 1 := by
  have hint : Integrable (fun z : V ↦ calderonPhiT t (z - y)) volume :=
    integrable_calderonPhiT_sub ht y
  have hnn : ∀ z : V, ‖calderonPhiT t (z - y)‖ₑ = ENNReal.ofReal (calderonPhiT t (z - y)) := fun z ↦
    Real.eNorm_eq_ofReal (calderonPhiT_nonneg ht _)
  simp_rw [hnn]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun z ↦ calderonPhiT_nonneg ht _),
    integral_calderonPhiT_sub ht y, ENNReal.ofReal_one]

/-- Off-diagonal kernel representation of `paraproductDistOp hb` by `paraproductKernel b`. -/
theorem hasOffDiagonalKernelRep_paraproductDistOp {b : V → ℂ} (hb : TauCeti.MemBMO b volume) :
    HasOffDiagonalKernelRep (paraproductDistOp hb) (paraproductKernel b) := by
  intro φ ψ hdisj
  obtain ⟨d, hd, hdist⟩ : ∃ d : ℝ, 0 < d ∧
      ∀ x ∈ tsupport (ψ : V → ℝ), ∀ y ∈ tsupport (φ : V → ℝ), d ≤ dist x y := by
    by_cases hne : (tsupport (ψ : V → ℝ) ×ˢ tsupport (φ : V → ℝ)).Nonempty
    · obtain ⟨⟨x₀, y₀⟩, hmem, hmin⟩ :=
        (ψ.hasCompactSupport.isCompact.prod φ.hasCompactSupport.isCompact).exists_isMinOn
          hne continuous_dist.continuousOn
      exact ⟨dist x₀ y₀, dist_pos.mpr fun heq ↦ hdisj.le_bot ⟨hmem.2, heq ▸ hmem.1⟩,
        fun x hx y hy ↦ hmin (show (x, y) ∈ _ from ⟨hx, hy⟩)⟩
    · exact ⟨1, one_pos, fun x hx y hy ↦ False.elim (hne ⟨(x, y), hx, hy⟩)⟩
  set n := finrank ℝ V
  have hn : 1 ≤ n := Nat.succ_le_of_lt (finrank_pos (R := ℝ) (M := V))
  set μt : Measure ℝ := volume.restrict (Ioi d)
  set μtz : Measure (ℝ × V) := μt.prod (volume : Measure V)
  set μxy : Measure (V × V) := (volume : Measure V).prod (volume : Measure V)
  set F : (ℝ × V) → (V × V) → ℂ := fun tz xy ↦
    ((calderonPsiT tz.1 (xy.1 - tz.2) : ℂ) * calderonQFun tz.1 b tz.2 *
      (calderonPhiT tz.1 (tz.2 - xy.2) : ℂ) * (φ xy.2 : ℂ) * (ψ xy.1 : ℂ)) / (tz.1 : ℂ)
  set S : Set ((ℝ × V) × (V × V)) := (Ioi d ×ˢ (univ : Set V)) ×ˢ ((univ : Set V) ×ˢ univ)
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ioi.prod MeasurableSet.univ).prod (MeasurableSet.univ.prod MeasurableSet.univ)
  have hμtz_eq : μtz = (volume : Measure (ℝ × V)).restrict (Ioi d ×ˢ (univ : Set V)) := by
    dsimp only [μtz, μt]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hμ_eq : μtz.prod μxy = (volume : Measure ((ℝ × V) × (V × V))).restrict S := by
    have h2 : μxy = (volume : Measure (V × V)).restrict ((univ : Set V) ×ˢ univ) := by
      dsimp only [μxy]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hμtz_eq, h2, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μtz.prod μxy) := by
    rw [hμ_eq]
    have hpos : ∀ p ∈ S, 0 < p.1.1 := fun p hp ↦ hd.trans hp.1.1
    have hcont : ContinuousOn (Function.uncurry F) S := by
      have hQ : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ calderonQFun p.1.1 b p.1.2) S :=
        (continuousOn_calderonQFun hb.locallyIntegrable).comp
          (((continuous_snd.comp continuous_fst).prodMk
            (continuous_fst.comp continuous_fst)).continuousOn)
          (fun p hp ↦ ⟨mem_univ _, hpos p hp⟩)
      have hφc : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ (φ p.2.2 : ℂ)) S :=
        (Complex.continuous_ofReal.comp
          (φ.continuous.comp (continuous_snd.comp continuous_snd))).continuousOn
      have hψc : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ (ψ p.2.1 : ℂ)) S :=
        (Complex.continuous_ofReal.comp
          (ψ.continuous.comp (continuous_fst.comp continuous_snd))).continuousOn
      have htc : ContinuousOn (fun p : (ℝ × V) × (V × V) ↦ (p.1.1 : ℂ)) S :=
        (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).continuousOn
      exact (((((continuousOn_calderonPsiT_prod hpos).mul hQ).mul
        (continuousOn_calderonPhiT_prod hpos)).mul hφc).mul hψc).div htc
        (fun p hp ↦ Complex.ofReal_ne_zero.mpr (hpos p hp).ne')
    exact hcont.aestronglyMeasurable hS_meas
  have hF_int : Integrable (Function.uncurry F) (μtz.prod μxy) := by
    refine ⟨hF_meas, ?_⟩
    obtain ⟨Mψ, hMψ0, hMψ⟩ := exists_sup_calderonPsi' (V := V)
    obtain ⟨CQ, hCQ⟩ := exists_norm_calderonQFun_le_bmo (V := V)
    set C0 : ℝ := Mψ * ((CQ : ℝ) * (TauCeti.bmoSeminorm b volume).toReal)
    have hC0 : 0 ≤ C0 := by positivity
    have hpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-((n : ℝ) + 1))) (Ioi d) volume :=
      integrableOn_Ioi_rpow_of_lt (by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith) hd
    have hψ_int : Integrable (fun x : V ↦ ‖ψ x‖) volume :=
      (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport).norm
    have hφ_int : Integrable (fun y : V ↦ ‖φ y‖) volume :=
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm
    have hbound : ∀ᵐ p : (ℝ × V) × (V × V) ∂(μtz.prod μxy),
        ‖Function.uncurry F p‖ₑ ≤
          ENNReal.ofReal C0 * ENNReal.ofReal (p.1.1 ^ (-((n : ℝ) + 1))) *
            ‖calderonPhiT p.1.1 (p.1.2 - p.2.2)‖ₑ * ‖φ p.2.2‖ₑ * ‖ψ p.2.1‖ₑ := by
      rw [hμ_eq]
      filter_upwards [ae_restrict_mem hS_meas] with p hp
      have ht : 0 < p.1.1 := hd.trans hp.1.1
      rw [← ofReal_norm]
      have hreal : ‖Function.uncurry F p‖ ≤
          C0 * p.1.1 ^ (-((n : ℝ) + 1)) * ‖calderonPhiT p.1.1 (p.1.2 - p.2.2)‖ *
            ‖φ p.2.2‖ * ‖ψ p.2.1‖ := by
        dsimp only [Function.uncurry, F]
        rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ht.le, calderonPsiT_apply, norm_mul,
          Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos ht n).le)]
        have h1 : (p.1.1 ^ n)⁻¹ * ‖calderonPsi (p.1.1⁻¹ • (p.2.1 - p.1.2))‖ ≤
            Mψ * (p.1.1 ^ n)⁻¹ := by
          calc (p.1.1 ^ n)⁻¹ * ‖calderonPsi (p.1.1⁻¹ • (p.2.1 - p.1.2))‖
              ≤ (p.1.1 ^ n)⁻¹ * Mψ := mul_le_mul_of_nonneg_left (hMψ _) (by positivity)
            _ = Mψ * (p.1.1 ^ n)⁻¹ := mul_comm _ _
        have h2 : ‖calderonQFun p.1.1 b p.1.2‖ ≤
            (CQ : ℝ) * (TauCeti.bmoSeminorm b volume).toReal := hCQ hb p.1.2 ht
        have h12 : (p.1.1 ^ n)⁻¹ * ‖calderonPsi (p.1.1⁻¹ • (p.2.1 - p.1.2))‖ *
            ‖calderonQFun p.1.1 b p.1.2‖ ≤ C0 * (p.1.1 ^ n)⁻¹ := by
          calc (p.1.1 ^ n)⁻¹ * ‖calderonPsi (p.1.1⁻¹ • (p.2.1 - p.1.2))‖ *
                ‖calderonQFun p.1.1 b p.1.2‖
              ≤ (Mψ * (p.1.1 ^ n)⁻¹) *
                  ((CQ : ℝ) * (TauCeti.bmoSeminorm b volume).toReal) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = C0 * (p.1.1 ^ n)⁻¹ := by dsimp only [C0]; ring
        have hpow : (p.1.1 ^ n)⁻¹ / p.1.1 = p.1.1 ^ (-((n : ℝ) + 1)) := by
          rw [div_eq_mul_inv, Real.rpow_neg ht.le, Real.rpow_add ht, Real.rpow_natCast,
            Real.rpow_one, mul_inv]
        calc (p.1.1 ^ n)⁻¹ * ‖calderonPsi (p.1.1⁻¹ • (p.2.1 - p.1.2))‖ *
              ‖calderonQFun p.1.1 b p.1.2‖ * ‖calderonPhiT p.1.1 (p.1.2 - p.2.2)‖ *
              ‖φ p.2.2‖ * ‖ψ p.2.1‖ / p.1.1
            ≤ (C0 * (p.1.1 ^ n)⁻¹ * ‖calderonPhiT p.1.1 (p.1.2 - p.2.2)‖ *
                ‖φ p.2.2‖ * ‖ψ p.2.1‖) / p.1.1 := by
              refine div_le_div_of_nonneg_right ?_ ht.le
              gcongr
          _ = C0 * ((p.1.1 ^ n)⁻¹ / p.1.1) * ‖calderonPhiT p.1.1 (p.1.2 - p.2.2)‖ *
                ‖φ p.2.2‖ * ‖ψ p.2.1‖ := by ring
          _ = C0 * p.1.1 ^ (-((n : ℝ) + 1)) * ‖calderonPhiT p.1.1 (p.1.2 - p.2.2)‖ *
                ‖φ p.2.2‖ * ‖ψ p.2.1‖ := by rw [hpow]
      refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC0,
        ofReal_norm, ofReal_norm, ofReal_norm]
    rw [HasFiniteIntegral]
    calc ∫⁻ p, ‖Function.uncurry F p‖ₑ ∂(μtz.prod μxy)
        ≤ ∫⁻ p, ENNReal.ofReal C0 * ENNReal.ofReal (p.1.1 ^ (-((n : ℝ) + 1))) *
            ‖calderonPhiT p.1.1 (p.1.2 - p.2.2)‖ₑ * ‖φ p.2.2‖ₑ * ‖ψ p.2.1‖ₑ
            ∂(μtz.prod μxy) := lintegral_mono_ae hbound
      _ = ∫⁻ xy, ∫⁻ tz, ENNReal.ofReal C0 * ENNReal.ofReal (tz.1 ^ (-((n : ℝ) + 1))) *
            ‖calderonPhiT tz.1 (tz.2 - xy.2)‖ₑ * ‖φ xy.2‖ₑ * ‖ψ xy.1‖ₑ ∂μtz ∂μxy := by
          refine lintegral_prod_symm _ ?_
          rw [hμ_eq]
          have hpos : ∀ p ∈ S, 0 < p.1.1 := fun p hp ↦ hd.trans hp.1.1
          have hφt : AEMeasurable (fun p : (ℝ × V) × (V × V) ↦
              ‖calderonPhiT p.1.1 (p.1.2 - p.2.2)‖ₑ) (volume.restrict S) := by
            have h1 := (continuousOn_calderonPhiT_prod hpos).aestronglyMeasurable (μ := volume)
              hS_meas
            exact (h1.eNorm).congr (.of_forall fun p ↦ by
              dsimp only
              rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real])
          have hpow_m : AEMeasurable (fun p : (ℝ × V) × (V × V) ↦
              ENNReal.ofReal (p.1.1 ^ (-((n : ℝ) + 1)))) (volume.restrict S) :=
            (((measurable_fst.comp measurable_fst).pow_const _).ennreal_ofReal).aemeasurable
          have hφm : AEMeasurable (fun p : (ℝ × V) × (V × V) ↦ ‖φ p.2.2‖ₑ)
              (volume.restrict S) :=
            (φ.continuous.measurable.comp (measurable_snd.comp measurable_snd)).eNorm.aemeasurable
          have hψm : AEMeasurable (fun p : (ℝ × V) × (V × V) ↦ ‖ψ p.2.1‖ₑ)
              (volume.restrict S) :=
            (ψ.continuous.measurable.comp (measurable_fst.comp measurable_snd)).eNorm.aemeasurable
          exact (((aemeasurable_const.mul hpow_m).mul hφt).mul hφm).mul hψm
      _ = ∫⁻ xy, (ENNReal.ofReal C0 * (∫⁻ t in Ioi d, ENNReal.ofReal (t ^ (-((n : ℝ) + 1)))) *
            ‖φ xy.2‖ₑ * ‖ψ xy.1‖ₑ) ∂μxy := by
          refine lintegral_congr fun xy ↦ ?_
          have hφt_tz : AEMeasurable (fun tz : ℝ × V ↦ ‖calderonPhiT tz.1 (tz.2 - xy.2)‖ₑ) μtz := by
            rw [hμtz_eq]
            have hcont : ContinuousOn (fun tz : ℝ × V ↦ calderonPhiT tz.1 (tz.2 - xy.2))
                (Ioi d ×ˢ (univ : Set V)) := by
              have heq : (fun tz : ℝ × V ↦ calderonPhiT tz.1 (tz.2 - xy.2)) =
                  fun tz : ℝ × V ↦ (tz.1 ^ n)⁻¹ * calderonPhi (tz.1⁻¹ • (tz.2 - xy.2)) := by
                ext tz; rw [calderonPhiT_apply]
              rw [heq]
              have hfst : ContinuousOn (fun tz : ℝ × V ↦ tz.1) (Ioi d ×ˢ (univ : Set V)) :=
                continuous_fst.continuousOn
              exact ((hfst.pow n).inv₀ fun tz htz ↦
                  (pow_pos (hd.trans htz.1) n).ne').mul
                (contDiff_calderonPhi.continuous.continuousOn.comp
                  ((hfst.inv₀ fun tz htz ↦ (hd.trans htz.1).ne').smul
                    (continuous_snd.sub continuous_const).continuousOn) (mapsTo_univ _ _))
            exact (hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).eNorm
          have hm_tz : AEMeasurable (fun tz : ℝ × V ↦
              ENNReal.ofReal C0 * ENNReal.ofReal (tz.1 ^ (-((n : ℝ) + 1))) *
                ‖calderonPhiT tz.1 (tz.2 - xy.2)‖ₑ * ‖φ xy.2‖ₑ * ‖ψ xy.1‖ₑ) μtz :=
            (((aemeasurable_const.mul
              ((measurable_fst.pow_const _).ennreal_ofReal.aemeasurable)).mul hφt_tz).mul
              aemeasurable_const).mul aemeasurable_const
          rw [lintegral_prod _ hm_tz]
          have heq_t : ∀ t ∈ Ioi d,
              (∫⁻ z : V, ENNReal.ofReal C0 * ENNReal.ofReal (t ^ (-((n : ℝ) + 1))) *
                ‖calderonPhiT t (z - xy.2)‖ₑ * ‖φ xy.2‖ₑ * ‖ψ xy.1‖ₑ) =
              ENNReal.ofReal C0 * ENNReal.ofReal (t ^ (-((n : ℝ) + 1))) *
                ‖φ xy.2‖ₑ * ‖ψ xy.1‖ₑ := fun t ht ↦ by
            have hrearr : (fun z : V ↦
                ENNReal.ofReal C0 * ENNReal.ofReal (t ^ (-((n : ℝ) + 1))) *
                  ‖calderonPhiT t (z - xy.2)‖ₑ * ‖φ xy.2‖ₑ * ‖ψ xy.1‖ₑ) =
                fun z : V ↦
                  (ENNReal.ofReal C0 * ENNReal.ofReal (t ^ (-((n : ℝ) + 1))) *
                    ‖φ xy.2‖ₑ * ‖ψ xy.1‖ₑ) * ‖calderonPhiT t (z - xy.2)‖ₑ := by
              ext z; ring
            have hφm_z : AEMeasurable (fun z : V ↦ ‖calderonPhiT t (z - xy.2)‖ₑ) volume :=
              ((continuous_calderonPhiT t).comp
                (continuous_id.sub continuous_const)).measurable.eNorm.aemeasurable
            rw [hrearr, lintegral_const_mul'' _ hφm_z,
              lintegral_enorm_calderonPhiT_sub (hd.trans ht) xy.2, mul_one]
          rw [setLIntegral_congr_fun measurableSet_Ioi heq_t]
          have hpull : (fun t : ℝ ↦
              ENNReal.ofReal C0 * ENNReal.ofReal (t ^ (-((n : ℝ) + 1))) *
                ‖φ xy.2‖ₑ * ‖ψ xy.1‖ₑ) =
              fun t : ℝ ↦ (ENNReal.ofReal C0 * ‖φ xy.2‖ₑ * ‖ψ xy.1‖ₑ) *
                ENNReal.ofReal (t ^ (-((n : ℝ) + 1))) := by ext t; ring
          have hpow_m_t : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-((n : ℝ) + 1))))
              (volume.restrict (Ioi d)) :=
            ((measurable_id.pow_const _).ennreal_ofReal).aemeasurable
          rw [hpull, lintegral_const_mul'' _ hpow_m_t]
          ring
      _ < ⊤ := by
          set Ipow : ℝ≥0∞ := ∫⁻ t in Ioi d, ENNReal.ofReal (t ^ (-((n : ℝ) + 1)))
          have hIpow : Ipow < ⊤ := by
            have h1 := hpow_int.2
            rw [HasFiniteIntegral] at h1
            exact h1.trans_eq' (setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦
              Real.eNorm_eq_ofReal (Real.rpow_nonneg (hd.trans ht).le _))
          have hrearr : (fun xy : V × V ↦
              ENNReal.ofReal C0 * Ipow * ‖φ xy.2‖ₑ * ‖ψ xy.1‖ₑ) =
              fun xy : V × V ↦ (ENNReal.ofReal C0 * Ipow) * (‖ψ xy.1‖ₑ * ‖φ xy.2‖ₑ) := by
            ext xy; ring
          have hprod_m : AEMeasurable (fun xy : V × V ↦ ‖ψ xy.1‖ₑ * ‖φ xy.2‖ₑ) μxy :=
            ((ψ.continuous.measurable.comp measurable_fst).eNorm.mul
              (φ.continuous.measurable.comp measurable_snd).eNorm).aemeasurable
          rw [hrearr, lintegral_const_mul'' _ hprod_m, lintegral_prod _ hprod_m]
          simp_rw [lintegral_const_mul'' _ φ.continuous.measurable.eNorm.aemeasurable]
          rw [lintegral_mul_const'' _ ψ.continuous.measurable.eNorm.aemeasurable]
          have hψ_lt : (∫⁻ x : V, ‖ψ x‖ₑ) < ⊤ := by
            simpa only [HasFiniteIntegral, eNorm_norm] using hψ_int.2
          have hφ_lt : (∫⁻ y : V, ‖φ y‖ₑ) < ⊤ := by
            simpa only [HasFiniteIntegral, eNorm_norm] using hφ_int.2
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIpow)
            (ENNReal.mul_lt_top hψ_lt hφ_lt)
  have hswap : ∫ tz, ∫ xy, F tz xy ∂μxy ∂μtz = ∫ xy, ∫ tz, F tz xy ∂μtz ∂μxy :=
    (integral_prod (Function.uncurry F) hF_int).symm.trans
      (integral_prod_symm (Function.uncurry F) hF_int)
  have hLHS : (calderonConst V : ℂ)⁻¹ * ∫ tz, ∫ xy, F tz xy ∂μxy ∂μtz =
      paraproductDistOp hb φ ψ := by
    rw [paraproductDistOp_eq_integral]
    congr 1
    have hinner : ∀ tz : ℝ × V, ∫ xy, F tz xy ∂μxy =
        (calderonQFun tz.1 b tz.2 * calderonPFun tz.1 (fun y ↦ (φ y : ℂ)) tz.2 *
          calderonQFun tz.1 (fun x ↦ (ψ x : ℂ)) tz.2) / (tz.1 : ℂ) := fun ⟨t, z⟩ ↦ by
      have hψ_int : Integrable (fun x : V ↦ (calderonPsiT t (x - z) : ℂ) * (ψ x : ℂ)) volume :=
        ((Complex.continuous_ofReal.comp
          ((continuous_calderonPsiT t).comp (continuous_id.sub continuous_const))).mul
          (Complex.continuous_ofReal.comp ψ.continuous)).integrable_of_hasCompactSupport
          ((ψ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)
      have hφ_int : Integrable (fun y : V ↦ (calderonPhiT t (z - y) : ℂ) * (φ y : ℂ)) volume :=
        ((Complex.continuous_ofReal.comp
          ((continuous_calderonPhiT t).comp (continuous_const.sub continuous_id))).mul
          (Complex.continuous_ofReal.comp φ.continuous)).integrable_of_hasCompactSupport
          ((φ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)
      have hxy_int : Integrable (fun xy : V × V ↦ F (t, z) xy) μxy := by
        have hsep : (fun xy : V × V ↦ F (t, z) xy) = fun xy : V × V ↦
            (calderonQFun t b z / (t : ℂ)) *
              (((calderonPsiT t (xy.1 - z) : ℂ) * (ψ xy.1 : ℂ)) *
                ((calderonPhiT t (z - xy.2) : ℂ) * (φ xy.2 : ℂ))) := by
          ext ⟨x, y⟩; dsimp only [F]; ring
        rw [hsep]
        exact (hψ_int.mul_prod hφ_int).const_mul _
      rw [integral_prod _ hxy_int]
      have heq_x : ∀ x : V, ∫ y : V, F (t, z) (x, y) =
          (calderonQFun t b z / (t : ℂ)) *
            ((calderonPsiT t (x - z) : ℂ) * (ψ x : ℂ)) *
            calderonPFun t (fun y ↦ (φ y : ℂ)) z := fun x ↦ by
        rw [calderonPFun_apply, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only [F]; ring
      simp_rw [heq_x]
      rw [integral_mul_const, integral_const_mul]
      have hQψ : ∫ x : V, (calderonPsiT t (x - z) : ℂ) * (ψ x : ℂ) =
          calderonQFun t (fun x ↦ (ψ x : ℂ)) z := by
        rw [calderonQFun_apply]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [show x - z = -(z - x) by abel, calderonPsiT_neg]
      rw [hQψ]; ring
    simp_rw [hinner]
    have hint_tz : Integrable (fun tz : ℝ × V ↦
        (calderonQFun tz.1 b tz.2 * calderonPFun tz.1 (fun y ↦ (φ y : ℂ)) tz.2 *
          calderonQFun tz.1 (fun x ↦ (ψ x : ℂ)) tz.2) / (tz.1 : ℂ)) μtz := by
      simpa only [Function.uncurry_apply_pair, hinner] using hF_int.integral_prod_left
    rw [integral_prod _ hint_tz]
    have hdiv : ∀ t : ℝ, ∫ z : V,
        (calderonQFun t b z * calderonPFun t (fun y ↦ (φ y : ℂ)) z *
          calderonQFun t (fun x ↦ (ψ x : ℂ)) z) / (t : ℂ) =
        (∫ z : V, calderonQFun t b z * calderonPFun t (fun y ↦ (φ y : ℂ)) z *
          calderonQFun t (fun x ↦ (ψ x : ℂ)) z) / (t : ℂ) := fun t ↦ integral_div _ _
    simp_rw [hdiv]
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ d := by rw [ae_iff]; simp
    filter_upwards [hne] with t htd
    by_cases ht0 : 0 < t
    · by_cases hgt : d < t
      · rw [indicator_of_mem hgt, indicator_of_mem ht0]
      · have hlt : t < d := lt_of_le_of_ne (not_lt.mp hgt) htd
        rw [indicator_of_notMem hgt, indicator_of_mem ht0]
        symm
        have hzero : ∀ z : V, calderonQFun t b z * calderonPFun t (fun y ↦ (φ y : ℂ)) z *
            calderonQFun t (fun x ↦ (ψ x : ℂ)) z = 0 := fun z ↦ by
          by_cases hP : calderonPFun t (fun y ↦ (φ y : ℂ)) z = 0
          · rw [hP, mul_zero, zero_mul]
          · have hQ0 : calderonQFun t (fun x ↦ (ψ x : ℂ)) z = 0 := by
              rw [calderonQFun_apply]
              have hex_y : ∃ y ∈ tsupport (φ : V → ℝ), ‖z - y‖ ≤ t / 2 := by
                by_contra hno; push Not at hno
                apply hP; rw [calderonPFun_apply]
                have hvan : ∀ y : V, (calderonPhiT t (z - y) : ℂ) * (φ y : ℂ) = 0 := fun y ↦ by
                  by_cases hy : y ∈ tsupport (φ : V → ℝ)
                  · have hnot : z - y ∉ tsupport (calderonPhiT (V := V) t) := fun hm ↦ by
                      have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPhiT_subset ht0 hm)
                      linarith [hno y hy]
                    rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero, zero_mul]
                  · rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, mul_zero]
                simp_rw [hvan]; exact integral_zero _ _
              obtain ⟨y, hy, hzy⟩ := hex_y
              have hvan : ∀ x : V, (calderonPsiT t (z - x) : ℂ) * (ψ x : ℂ) = 0 := fun x ↦ by
                by_cases hx : x ∈ tsupport (ψ : V → ℝ)
                · have hnot : z - x ∉ tsupport (calderonPsiT (V := V) t) := fun hm ↦ by
                    have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPsiT_subset ht0 hm)
                    have htri : dist x y ≤ ‖z - x‖ + ‖z - y‖ := by
                      rw [dist_eq_norm, show x - y = (z - y) - (z - x) by abel]
                      calc ‖(z - y) - (z - x)‖ ≤ ‖z - y‖ + ‖z - x‖ := norm_sub_le _ _
                        _ = ‖z - x‖ + ‖z - y‖ := add_comm _ _
                    linarith [hdist x hx y hy]
                  rw [image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero, zero_mul]
                · rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, mul_zero]
              simp_rw [hvan]; exact integral_zero _ _
            rw [hQ0, mul_zero]
        simp_rw [hzero]
        rw [integral_zero, zero_div]
    · rw [indicator_of_notMem (fun h : d < t ↦ ht0 (hd.trans h)),
        indicator_of_notMem ht0]
  have hRHS : (calderonConst V : ℂ)⁻¹ * ∫ xy, ∫ tz, F tz xy ∂μtz ∂μxy =
      ∫ x : V, ∫ y : V, paraproductKernel b x y * (φ y : ℂ) * (ψ x : ℂ) := by
    have hinner : ∀ xy : V × V, (calderonConst V : ℂ)⁻¹ * ∫ tz, F tz xy ∂μtz =
        paraproductKernel b xy.1 xy.2 * (φ xy.2 : ℂ) * (ψ xy.1 : ℂ) := fun ⟨x, y⟩ ↦ by
      by_cases hx : x ∈ tsupport (ψ : V → ℝ)
      · by_cases hy : y ∈ tsupport (φ : V → ℝ)
        · have htz_int : Integrable (fun tz : ℝ × V ↦ F tz (x, y)) μtz := by
            have hmeas : AEStronglyMeasurable (fun tz : ℝ × V ↦ F tz (x, y)) μtz := by
              rw [hμtz_eq]
              have hcont : ContinuousOn (fun tz : ℝ × V ↦ F tz (x, y))
                  (Ioi d ×ˢ (univ : Set V)) := by
                have hpos : ∀ tz ∈ Ioi d ×ˢ (univ : Set V), 0 < tz.1 := fun tz htz ↦ hd.trans htz.1
                have hfst : ContinuousOn (fun tz : ℝ × V ↦ tz.1) (Ioi d ×ˢ (univ : Set V)) :=
                  continuous_fst.continuousOn
                have hψc : ContinuousOn (fun tz : ℝ × V ↦ (calderonPsiT tz.1 (x - tz.2) : ℂ))
                    (Ioi d ×ˢ (univ : Set V)) := by
                  have heq : (fun tz : ℝ × V ↦ calderonPsiT tz.1 (x - tz.2)) =
                      fun tz : ℝ × V ↦ (tz.1 ^ n)⁻¹ * calderonPsi (tz.1⁻¹ • (x - tz.2)) := by
                    ext tz; rw [calderonPsiT_apply]
                  refine Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _)
                  rw [heq]
                  exact ((hfst.pow n).inv₀ fun tz htz ↦
                      (pow_pos (hpos tz htz) n).ne').mul
                    (contDiff_calderonPsi.continuous.continuousOn.comp
                      ((hfst.inv₀ fun tz htz ↦ (hpos tz htz).ne').smul
                        (continuous_const.sub continuous_snd).continuousOn) (mapsTo_univ _ _))
                have hφc : ContinuousOn (fun tz : ℝ × V ↦ (calderonPhiT tz.1 (tz.2 - y) : ℂ))
                    (Ioi d ×ˢ (univ : Set V)) := by
                  have heq : (fun tz : ℝ × V ↦ calderonPhiT tz.1 (tz.2 - y)) =
                      fun tz : ℝ × V ↦ (tz.1 ^ n)⁻¹ * calderonPhi (tz.1⁻¹ • (tz.2 - y)) := by
                    ext tz; rw [calderonPhiT_apply]
                  refine Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _)
                  rw [heq]
                  exact ((hfst.pow n).inv₀ fun tz htz ↦
                      (pow_pos (hpos tz htz) n).ne').mul
                    (contDiff_calderonPhi.continuous.continuousOn.comp
                      ((hfst.inv₀ fun tz htz ↦ (hpos tz htz).ne').smul
                        (continuous_snd.sub continuous_const).continuousOn) (mapsTo_univ _ _))
                have hQc : ContinuousOn (fun tz : ℝ × V ↦ calderonQFun tz.1 b tz.2)
                    (Ioi d ×ˢ (univ : Set V)) :=
                  (continuousOn_calderonQFun hb.locallyIntegrable).comp
                    (continuous_snd.prodMk continuous_fst).continuousOn
                    (fun tz htz ↦ ⟨mem_univ _, hpos tz htz⟩)
                exact ((((hψc.mul hQc).mul hφc).mul continuousOn_const).mul
                  continuousOn_const).div
                  (Complex.continuous_ofReal.comp continuous_fst).continuousOn
                  (fun tz htz ↦ Complex.ofReal_ne_zero.mpr (hpos tz htz).ne')
              exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
            refine ⟨hmeas, ?_⟩
            obtain ⟨Mψ, _, hMψ⟩ := exists_sup_calderonPsi' (V := V)
            obtain ⟨CQ, hCQ⟩ := exists_norm_calderonQFun_le_bmo (V := V)
            set C1 : ℝ := Mψ * ((CQ : ℝ) * (TauCeti.bmoSeminorm b volume).toReal) *
              ‖φ y‖ * ‖ψ x‖
            have hbound : ∀ᵐ tz : ℝ × V ∂μtz, ‖F tz (x, y)‖ₑ ≤
                ENNReal.ofReal C1 * ENNReal.ofReal (tz.1 ^ (-((n : ℝ) + 1))) *
                  ‖calderonPhiT tz.1 (tz.2 - y)‖ₑ := by
              rw [hμtz_eq]
              filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)]
                with tz htz
              have ht : 0 < tz.1 := hd.trans htz.1
              rw [← ofReal_norm]
              have hreal : ‖F tz (x, y)‖ ≤
                  C1 * tz.1 ^ (-((n : ℝ) + 1)) * ‖calderonPhiT tz.1 (tz.2 - y)‖ := by
                dsimp only [F]
                rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
                  Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg ht.le, calderonPsiT_apply, norm_mul,
                  Real.norm_of_nonneg (inv_nonneg.mpr (pow_pos ht n).le)]
                have hpow : (tz.1 ^ n)⁻¹ / tz.1 = tz.1 ^ (-((n : ℝ) + 1)) := by
                  rw [div_eq_mul_inv, Real.rpow_neg ht.le, Real.rpow_add ht, Real.rpow_natCast,
                    Real.rpow_one, mul_inv]
                have hψb := hMψ (tz.1⁻¹ • (x - tz.2))
                have hQb := hCQ hb tz.2 ht
                have hmul : (tz.1 ^ n)⁻¹ * ‖calderonPsi (tz.1⁻¹ • (x - tz.2))‖ *
                    ‖calderonQFun tz.1 b tz.2‖ * ‖calderonPhiT tz.1 (tz.2 - y)‖ *
                    ‖φ y‖ * ‖ψ x‖ ≤
                    (tz.1 ^ n)⁻¹ * Mψ * ((CQ : ℝ) * (TauCeti.bmoSeminorm b volume).toReal) *
                    ‖calderonPhiT tz.1 (tz.2 - y)‖ * ‖φ y‖ * ‖ψ x‖ := by gcongr
                calc _ ≤ _ := div_le_div_of_nonneg_right hmul ht.le
                  _ = C1 * ((tz.1 ^ n)⁻¹ / tz.1) * ‖calderonPhiT tz.1 (tz.2 - y)‖ := by
                      dsimp only [C1]; ring
                  _ = C1 * tz.1 ^ (-((n : ℝ) + 1)) * ‖calderonPhiT tz.1 (tz.2 - y)‖ := by
                      rw [hpow]
              refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
                ofReal_norm]
            have hpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-((n : ℝ) + 1))) (Ioi d) volume :=
              integrableOn_Ioi_rpow_of_lt (by
                have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                linarith) hd
            have hφt_m : AEMeasurable (fun tz : ℝ × V ↦ ‖calderonPhiT tz.1 (tz.2 - y)‖ₑ) μtz := by
              rw [hμtz_eq]
              have hcont : ContinuousOn (fun tz : ℝ × V ↦ calderonPhiT tz.1 (tz.2 - y))
                  (Ioi d ×ˢ (univ : Set V)) := by
                have heq : (fun tz : ℝ × V ↦ calderonPhiT tz.1 (tz.2 - y)) =
                    fun tz : ℝ × V ↦ (tz.1 ^ n)⁻¹ * calderonPhi (tz.1⁻¹ • (tz.2 - y)) := by
                  ext tz; rw [calderonPhiT_apply]
                rw [heq]
                have hfst : ContinuousOn (fun tz : ℝ × V ↦ tz.1) (Ioi d ×ˢ (univ : Set V)) :=
                  continuous_fst.continuousOn
                exact ((hfst.pow n).inv₀ fun tz htz ↦
                    (pow_pos (hd.trans htz.1) n).ne').mul
                  (contDiff_calderonPhi.continuous.continuousOn.comp
                    ((hfst.inv₀ fun tz htz ↦ (hd.trans htz.1).ne').smul
                      (continuous_snd.sub continuous_const).continuousOn) (mapsTo_univ _ _))
              exact (hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).eNorm
            rw [HasFiniteIntegral]
            calc ∫⁻ tz, ‖F tz (x, y)‖ₑ ∂μtz
                ≤ ∫⁻ tz, ENNReal.ofReal C1 * ENNReal.ofReal (tz.1 ^ (-((n : ℝ) + 1))) *
                    ‖calderonPhiT tz.1 (tz.2 - y)‖ₑ ∂μtz := lintegral_mono_ae hbound
              _ = ∫⁻ t in Ioi d, ∫⁻ z : V, ENNReal.ofReal C1 *
                    ENNReal.ofReal (t ^ (-((n : ℝ) + 1))) *
                    ‖calderonPhiT t (z - y)‖ₑ := lintegral_prod _
                  ((aemeasurable_const.mul
                    ((measurable_fst.pow_const _).ennreal_ofReal.aemeasurable)).mul hφt_m)
              _ = ∫⁻ t in Ioi d, ENNReal.ofReal C1 * ENNReal.ofReal (t ^ (-((n : ℝ) + 1))) := by
                  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
                  have hφm_z : AEMeasurable (fun z : V ↦ ‖calderonPhiT t (z - y)‖ₑ) volume :=
                    ((continuous_calderonPhiT t).comp
                      (continuous_id.sub continuous_const)).measurable.eNorm.aemeasurable
                  rw [lintegral_const_mul'' _ hφm_z,
                    lintegral_enorm_calderonPhiT_sub (hd.trans ht) y, mul_one]
              _ < ⊤ := by
                  have hpow_m_t : AEMeasurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-((n : ℝ) + 1))))
                      (volume.restrict (Ioi d)) :=
                    ((measurable_id.pow_const _).ennreal_ofReal).aemeasurable
                  rw [lintegral_const_mul'' _ hpow_m_t]
                  have hIpow : (∫⁻ t in Ioi d, ENNReal.ofReal (t ^ (-((n : ℝ) + 1)))) < ⊤ := by
                    have h2 := hpow_int.2; rw [HasFiniteIntegral] at h2
                    exact h2.trans_eq' (setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦
                      Real.eNorm_eq_ofReal (Real.rpow_nonneg (hd.trans ht).le _))
                  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIpow
          rw [integral_prod _ htz_int]
          have hslice : ∀ t : ℝ, ∫ z : V, F (t, z) (x, y) =
              (paraproductKernelSlice b t x y / (t : ℂ)) * ((φ y : ℂ) * (ψ x : ℂ)) := fun t ↦ by
            rw [paraproductKernelSlice_def, ← integral_div, ← integral_mul_const]
            refine integral_congr_ae (.of_forall fun z ↦ ?_)
            dsimp only [F]; ring
          simp_rw [hslice]
          rw [integral_mul_const, ← mul_assoc,
            ← paraproductKernel_eq_setIntegral_Ioi b hd (hdist x hx y hy)]
          ring
        · have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
          simp [F, hφ0]
      · have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [F, hψ0]
    rw [← integral_const_mul]
    simp_rw [hinner]
    have hint_xy : Integrable (fun xy : V × V ↦
        paraproductKernel b xy.1 xy.2 * (φ xy.2 : ℂ) * (ψ xy.1 : ℂ)) μxy := by
      simpa only [Function.uncurry_apply_pair, hinner] using
        hF_int.integral_prod_right.const_mul (calderonConst V : ℂ)⁻¹
    exact integral_prod _ hint_xy
  rw [← hLHS, ← hRHS, hswap]

end ParaproductKernel

end MeasureTheory

end
