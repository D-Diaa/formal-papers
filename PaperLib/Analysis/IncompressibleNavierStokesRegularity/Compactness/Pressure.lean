module

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.NewtonianPressure
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Compactness.PressurePoisson

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.InteriorLp
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Local $L^{3/2}_t L^{9/8}_x$ Pressure Gradient Decomposition

Splits the pressure $\pi = p_1 + h$ on $B_{2a} \times (t_1, t_2)$, where $p_1$ is the Newtonian
pressure potential from `Compactness/NewtonianPressure.lean` and $h$ is slice-wise harmonic on
$B_{7a/4}$. Using Weyl's mollification and mean-value representation for the harmonic remainder
together with interior harmonic gradient estimates, we construct a jointly measurable weak
spatial pressure gradient $P = \nabla \pi$ on $B_{3a/2} \times (t_1, t_2)$ controlled in
$L^{3/2}_t L^{9/8}_x$ by the convective force and $\pi \in L^{3/2}$.

## Main declarations
* `IncompressibleNavierStokes.exists_weakPressureGrad_l32_l98`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open ContinuousLinearMap EuclideanSpace InnerProductSpace MeasureTheory Metric Set Filter
  TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient Laplacian NNReal
  RealInnerProductSpace Topology

/-! ### Auxiliary inequalities and elementary calculus helpers -/

private lemma gradient_apply_eq_fderiv' (f : Vec3 → ℝ) (x : Vec3) (i : Fin 3) :
    ∇ f x i = fderiv ℝ f x (single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

private lemma tsupport_gradient_subset' (f : Vec3 → ℝ) : tsupport (∇ f) ⊆ tsupport f :=
  closure_minimal (fun _ hx ↦ by_contra fun h ↦ hx (TauCeti.gradient_of_notMem_tsupport h))
    (isClosed_tsupport f)

private lemma setIntegral_subset_eq_of_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s t : Set Vec3} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) {f : Vec3 → E} (h0 : ∀ x, x ∉ s → f x = 0) :
    ∫ x in s, f x = ∫ x in t, f x := by
  rw [← integral_indicator hs, ← integral_indicator ht]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, indicator_of_mem (hst hx)]
  · rw [indicator_of_notMem hx]
    by_cases hxt : x ∈ t
    · rw [indicator_of_mem hxt, h0 x hx]
    · rw [indicator_of_notMem hxt]

private lemma add_rpow_le_two_rpow {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) :
    (x + y) ^ p ≤ (2 : ℝ) ^ p * (x ^ p + y ^ p) := by
  have h1 : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  have hmax : (max x y) ^ p ≤ x ^ p + y ^ p := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy]; linarith [Real.rpow_nonneg hx p]
    · rw [max_eq_left hyx]; linarith [Real.rpow_nonneg hy p]
  calc (x + y) ^ p ≤ (2 * max x y) ^ p := Real.rpow_le_rpow (by linarith) h1 hp
    _ = 2 ^ p * (max x y) ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left hx)
    _ ≤ 2 ^ p * (x ^ p + y ^ p) :=
        mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) p)

private lemma integral_abs_rpow_32_le_of_l32 {B : Set Vec3} (hB_fin : volume B ≠ ⊤)
    {f : Vec3 → ℝ} (hf_m : AEStronglyMeasurable f (volume.restrict B))
    (hf_int : IntegrableOn (fun x ↦ |f x| ^ (3 / 2 : ℝ)) B volume) :
    IntegrableOn f B volume ∧
      (∫ x in B, |f x|) ^ (3 / 2 : ℝ) ≤
        (volume.real B) ^ (1 / 2 : ℝ) * ∫ x in B, |f x| ^ (3 / 2 : ℝ) := by
  let μB := (volume : Measure Vec3).restrict B
  have : IsFiniteMeasure μB := ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin.lt_top⟩
  have hp0 : ENNReal.ofReal (3 / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hp_top : ENNReal.ofReal (3 / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h32 : (ENNReal.ofReal (3 / 2)).toReal = (3 / 2 : ℝ) :=
    ENNReal.toReal_ofReal (by norm_num)
  have hmem_f : MemLp (fun x ↦ |f x|) (ENNReal.ofReal (3 / 2)) μB := by
    refine (integrable_norm_rpow_iff hf_m.norm hp0 hp_top).mp ?_
    simp only [Real.norm_eq_abs, abs_abs, h32]
    exact hf_int
  have hmem_1 : MemLp (fun _ : Vec3 ↦ (1 : ℝ)) (ENNReal.ofReal 3) μB := memLp_const 1
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 2) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hf1 : IntegrableOn f B volume :=
    ((hmem_f.mono_exponent h1p).integrable le_rfl).mono' hf_m
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs])
  refine ⟨hf1, ?_⟩
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun x ↦ abs_nonneg (f x))
    (Eventually.of_forall fun _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) hmem_f hmem_1
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul,
    show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at hhold
  have hμ_real : μB.real univ = volume.real B := by
    simp [μB, Measure.real]
  rw [hμ_real] at hhold
  have hI_nn : 0 ≤ ∫ x in B, |f x| ^ (3 / 2 : ℝ) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hV_nn : 0 ≤ volume.real B := measureReal_nonneg
  calc (∫ x in B, |f x|) ^ (3 / 2 : ℝ)
      ≤ ((∫ x in B, |f x| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
          (volume.real B) ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _) hhold (by norm_num)
    _ = ((∫ x in B, |f x| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) *
          ((volume.real B) ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
        Real.mul_rpow (Real.rpow_nonneg hI_nn _) (Real.rpow_nonneg hV_nn _)
    _ = (volume.real B) ^ (1 / 2 : ℝ) * ∫ x in B, |f x| ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_mul hI_nn, ← Real.rpow_mul hV_nn, mul_comm]
        norm_num

private lemma integral_abs_rpow_32_le_of_l98 {B : Set Vec3} (hB_fin : volume B ≠ ⊤)
    {f : Vec3 → ℝ} (hf_m : AEStronglyMeasurable f (volume.restrict B))
    (hf_int : IntegrableOn (fun x ↦ |f x| ^ (9 / 8 : ℝ)) B volume) :
    IntegrableOn f B volume ∧
      (∫ x in B, |f x|) ^ (3 / 2 : ℝ) ≤
        (volume.real B) ^ (1 / 6 : ℝ) * (∫ x in B, |f x| ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) := by
  let μB := (volume : Measure Vec3).restrict B
  have : IsFiniteMeasure μB := ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin.lt_top⟩
  have hp0 : ENNReal.ofReal (9 / 8) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hp_top : ENNReal.ofReal (9 / 8) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h98 : (ENNReal.ofReal (9 / 8)).toReal = (9 / 8 : ℝ) :=
    ENNReal.toReal_ofReal (by norm_num)
  have hmem_f : MemLp (fun x ↦ |f x|) (ENNReal.ofReal (9 / 8)) μB := by
    refine (integrable_norm_rpow_iff hf_m.norm hp0 hp_top).mp ?_
    simp only [Real.norm_eq_abs, abs_abs, h98]
    exact hf_int
  have hmem_1 : MemLp (fun _ : Vec3 ↦ (1 : ℝ)) (ENNReal.ofReal 9) μB := memLp_const 1
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (9 / 8) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hf1 : IntegrableOn f B volume :=
    ((hmem_f.mono_exponent h1p).integrable le_rfl).mono' hf_m
      (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs])
  refine ⟨hf1, ?_⟩
  have hpq : Real.HolderConjugate (9 / 8 : ℝ) 9 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun x ↦ abs_nonneg (f x))
    (Eventually.of_forall fun _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) hmem_f hmem_1
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul,
    show (1 : ℝ) / (9 / 8) = 8 / 9 by norm_num] at hhold
  have hμ_real : μB.real univ = volume.real B := by
    simp [μB, Measure.real]
  rw [hμ_real] at hhold
  have hI_nn : 0 ≤ ∫ x in B, |f x| ^ (9 / 8 : ℝ) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hV_nn : 0 ≤ volume.real B := measureReal_nonneg
  calc (∫ x in B, |f x|) ^ (3 / 2 : ℝ)
      ≤ ((∫ x in B, |f x| ^ (9 / 8 : ℝ)) ^ (8 / 9 : ℝ) *
          (volume.real B) ^ (1 / 9 : ℝ)) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _) hhold (by norm_num)
    _ = ((∫ x in B, |f x| ^ (9 / 8 : ℝ)) ^ (8 / 9 : ℝ)) ^ (3 / 2 : ℝ) *
          ((volume.real B) ^ (1 / 9 : ℝ)) ^ (3 / 2 : ℝ) :=
        Real.mul_rpow (Real.rpow_nonneg hI_nn _) (Real.rpow_nonneg hV_nn _)
    _ = (volume.real B) ^ (1 / 6 : ℝ) * (∫ x in B, |f x| ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_mul hI_nn, ← Real.rpow_mul hV_nn, mul_comm]
        norm_num

/-! ### Harmonicity of mollifications and ball-average representative -/

private lemma laplacian_normed_convolution_eq_integral_mul (φ : ContDiffBump (0 : Vec3))
    {f : Vec3 → ℝ} (hf : Integrable f volume) (y : Vec3) :
    Δ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) y =
      ∫ x, f x * Δ (fun z ↦ φ.normed volume (y - z)) x := by
  let ρ : Vec3 → ℝ := φ.normed volume
  have hΔg (x : Vec3) : Δ (fun z ↦ ρ (y - z)) x = Δ ρ (y - x) := by
    have hcomp : (fun z ↦ ρ (y - z)) =
        (fun s ↦ ρ (s + y)) ∘ (LinearIsometryEquiv.neg ℝ (E := Vec3)) := by
      ext z; simp [neg_add_eq_sub]
    rw [hcomp, TauCeti.laplacian_comp_linearIsometryEquiv_right,
      TauCeti.laplacian_comp_add_right]
    simp [neg_add_eq_sub]
  rw [← convolution_flip,
    HasCompactSupport.laplacian_convolution_right _ φ.hasCompactSupport_normed
      hf.locallyIntegrable φ.contDiff_normed,
    convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [flip_apply, lsmul_apply, smul_eq_mul]
  rw [hΔg, mul_comm]

private lemma tsupport_bump_sub_subset (φ : ContDiffBump (0 : Vec3)) (y : Vec3) :
    tsupport (fun z ↦ φ.normed volume (y - z)) ⊆ closedBall y φ.rOut := by
  refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
  have hmem : y - z ∈ Function.support (φ.normed volume) := hz
  rw [φ.support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm] at hmem
  exact mem_closedBall'.2 hmem.le

private lemma harmonicOnNhd_mollification_of_dense_zero {a : ℝ} (_ha : 0 < a)
    {q : ℕ → Vec3} (hq : DenseRange q) {φ : ContDiffBump (0 : Vec3)}
    (_hφR : φ.rOut ≤ a / 16)
    {h : Vec3 → ℝ} (hh : IntegrableOn h (unitBall (7 * a / 4)) volume)
    (hzero : ∀ k : ℕ, q k ∈ ball (0 : Vec3) (13 * a / 8) →
      ∫ x in unitBall (7 * a / 4), h x * Δ (fun z ↦ φ.normed volume (q k - z)) x = 0) :
    HarmonicOnNhd (φ.normed volume ⋆[lsmul ℝ ℝ, volume]
        (unitBall (7 * a / 4)).indicator h) (ball (0 : Vec3) (13 * a / 8)) := by
  let B₇ := unitBall (7 * a / 4)
  let B₁₃ := ball (0 : Vec3) (13 * a / 8)
  let f : Vec3 → ℝ := B₇.indicator h
  have hf : Integrable f volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hh
  let U : Vec3 → ℝ := φ.normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hU_cd : ContDiff ℝ ∞ U :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed
      hf.locallyIntegrable
  have hΔU_cont : Continuous (Δ U) := (hU_cd.of_le (by simp)).continuous_laplacian
  have hΔU_qk (k : ℕ) (hk : q k ∈ B₁₃) : Δ U (q k) = 0 := by
    rw [laplacian_normed_convolution_eq_integral_mul φ hf (q k)]
    have hcongr : ∫ x, f x * Δ (fun z ↦ φ.normed volume (q k - z)) x =
        ∫ x in B₇, h x * Δ (fun z ↦ φ.normed volume (q k - z)) x := by
      symm
      rw [← integral_indicator (s := B₇) measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ B₇ <;> simp [f, hx]
    rw [hcongr]
    exact hzero k hk
  have hΔU_zero : ∀ y ∈ B₁₃, Δ U y = 0 := by
    intro y hy
    have hmem_cl : y ∈ closure (B₁₃ ∩ range q) := by
      rw [_root_.mem_closure_iff]
      intro V hV hyV
      obtain ⟨k, hkV, hkB⟩ :=
        hq.exists_mem_open (hV.inter isOpen_ball) ⟨y, hyV, hy⟩
      exact ⟨q k, hkV, hkB, ⟨k, rfl⟩⟩
    have hsub_zero : B₁₃ ∩ range q ⊆ {z | Δ U z = 0} := by
      rintro z ⟨hzB, k, rfl⟩
      exact hΔU_qk k hzB
    exact (isClosed_eq hΔU_cont continuous_const).closure_subset_iff.mpr hsub_zero hmem_cl
  exact fun y hy ↦ ⟨(hU_cd.of_le (by simp)).contDiffAt,
    eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ hΔU_zero z hz⟩

private lemma harmonicOnNhd_ballAverage_and_ae_eq {a : ℝ} (ha : 0 < a)
    {h : Vec3 → ℝ} (hh : IntegrableOn h (unitBall (7 * a / 4)) volume)
    (hUh : ∀ m : ℕ, HarmonicOnNhd
      ((ContDiffBump.shrinking (c := (0 : Vec3)) (show 0 < a / 16 by positivity) m).normed volume
        ⋆[lsmul ℝ ℝ, volume] (unitBall (7 * a / 4)).indicator h)
      (ball (0 : Vec3) (13 * a / 8))) :
    HarmonicOnNhd
      (fun y : Vec3 ↦ ⨍ z in ball y (a / 16), (unitBall (7 * a / 4)).indicator h z)
      (ball (0 : Vec3) (25 * a / 16)) ∧
    h =ᵐ[volume.restrict (ball (0 : Vec3) (25 * a / 16))]
      (fun y : Vec3 ↦ ⨍ z in ball y (a / 16), (unitBall (7 * a / 4)).indicator h z) := by
  let R : ℝ := a / 16
  have hR : 0 < R := by positivity
  let B₇ := unitBall (7 * a / 4)
  let f : Vec3 → ℝ := B₇.indicator h
  have hf : Integrable f volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hh
  let φ : ℕ → ContDiffBump (0 : Vec3) := ContDiffBump.shrinking hR
  have hφ0 : Tendsto (fun m ↦ (φ m).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking hR
  let U : ℕ → Vec3 → ℝ := fun m ↦ (φ m).normed volume ⋆[lsmul ℝ ℝ, volume] f
  let h_rep : Vec3 → ℝ := fun y ↦ ⨍ z in ball y R, f z
  have hL1 : Tendsto
      (fun m ↦ (volume.real (ball (0 : Vec3) R))⁻¹ * (eLpNorm (U m - f) 1 volume).toReal)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun m ↦ (eLpNorm (U m - f) 1 volume).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          (TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.one_ne_top hφ0
            (memLp_one_iff_integrable.2 hf))
    simpa only [mul_zero] using h0.const_mul (volume.real (ball (0 : Vec3) R))⁻¹
  have hdist (m : ℕ) (y : Vec3) (hy : y ∈ ball (0 : Vec3) (25 * a / 16)) :
      dist (h_rep y) (U m y) ≤
        (volume.real (ball (0 : Vec3) R))⁻¹ * (eLpNorm (U m - f) 1 volume).toReal := by
    have hyB : closedBall y R ⊆ ball (0 : Vec3) (13 * a / 8) := fun z hz ↦ by
      rw [mem_ball] at hy ⊢
      have hRz : dist z y ≤ a / 16 := mem_closedBall.mp hz
      linarith [dist_triangle z y 0, hRz]
    have hUm_harm : HarmonicOnNhd (U m) (closedBall y R) := (hUh m).mono hyB
    have hUi : IntegrableOn (U m) (ball y R) volume :=
      (hUm_harm.contDiffOn.continuousOn.integrableOn_compact
        (isCompact_closedBall y R)).mono_set ball_subset_closedBall
    have hUf : Integrable (U m - f) volume :=
      ((φ m).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hf).sub hf
    rw [show h_rep y = ⨍ z in ball y R, f z from rfl,
      ← hUm_harm.setAverage_ball_eq (μ := volume) hR, dist_eq_norm,
      ← average_sub hf.integrableOn hUi, setAverage_eq, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg), Measure.addHaar_real_ball_center]
    gcongr
    calc ‖∫ z in ball y R, (f z - U m z)‖
        ≤ ∫ z in ball y R, ‖(U m - f) z‖ :=
          (norm_integral_le_integral_norm _).trans_eq
            (integral_congr_ae (Eventually.of_forall fun z ↦ by simp [norm_sub_rev]))
      _ ≤ ∫ z, ‖(U m - f) z‖ :=
          setIntegral_le_integral hUf.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      _ = (eLpNorm (U m - f) 1 volume).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm hUf.aestronglyMeasurable,
            ← ofReal_integral_norm_eq_lintegral_eNorm hUf,
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hunif : TendstoUniformlyOn U h_rep atTop (ball (0 : Vec3) (25 * a / 16)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hL1.eventually (gt_mem_nhds hε)] with m hm y hy
    exact (hdist m y hy).trans_lt hm
  have hharm : HarmonicOnNhd h_rep (ball (0 : Vec3) (25 * a / 16)) :=
    TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn isOpen_ball
      (Eventually.of_forall fun m ↦ (hUh m).mono (ball_subset_ball (by linarith)))
      hunif.tendstoLocallyUniformlyOn
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure Vec3)) (K := 2) hφ0
    (Eventually.of_forall fun m ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn hR m).le)
    hf.locallyIntegrable
  refine ⟨hharm, ?_⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_ball]
  filter_upwards [hae] with y hy hyB
  have hy7 : y ∈ B₇ := ball_subset_ball (by linarith) hyB
  rw [← indicator_of_mem hy7 h]
  exact tendsto_nhds_unique hy (hunif.tendsto_at hyB)

/-! ### Joint measurability of ball averages and harmonic slice gradients -/

private lemma ae_aestronglyMeasurable_slice {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [TopologicalSpace E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod ν)) :
    ∀ᵐ y ∂ν, AEStronglyMeasurable (fun x ↦ f (x, y)) μ := by
  obtain ⟨g, hgm, hgae⟩ := hf.prod_swap
  exact (Measure.ae_ae_of_ae_prod hgae).mono fun y hy ↦
    ⟨fun x ↦ g (y, x), hgm.comp_measurable (measurable_const.prodMk measurable_id), hy⟩

private lemma aestronglyMeasurable_ballAverage_slice {R : ℝ} {I : Set ℝ}
    {f : Spacetime3 → ℝ}
    (hf : AEStronglyMeasurable f ((volume : Measure Vec3).prod (volume.restrict I))) :
    AEStronglyMeasurable (fun z : Spacetime3 ↦ ⨍ w in ball z.1 R, f (w, z.2))
      ((volume : Measure Vec3).prod (volume.restrict I)) := by
  let νI := (volume : Measure ℝ).restrict I
  obtain ⟨f₀, hf₀m, hf₀ae⟩ := hf.prod_swap
  have hF_meas : StronglyMeasurable (fun p : Spacetime3 × Vec3 ↦ f₀ (p.1.2, p.1.1 + p.2)) :=
    hf₀m.comp_measurable ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).add measurable_snd))
  have hG_meas : StronglyMeasurable (fun z : Spacetime3 ↦
      (volume.real (ball (0 : Vec3) R))⁻¹ * ∫ u in ball (0 : Vec3) R, f₀ (z.2, z.1 + u)) :=
    stronglyMeasurable_const.mul (hF_meas.integral_prod_right' (ν := volume.restrict (ball 0 R)))
  have hslice_ae : ∀ᵐ t ∂νI, ∀ᵐ w ∂(volume : Measure Vec3), f (w, t) = f₀ (t, w) :=
    Measure.ae_ae_of_ae_prod hf₀ae
  have hae_prod : (fun z : Spacetime3 ↦
      (volume.real (ball (0 : Vec3) R))⁻¹ * ∫ u in ball (0 : Vec3) R, f₀ (z.2, z.1 + u))
      =ᵐ[(volume : Measure Vec3).prod νI]
      (fun z : Spacetime3 ↦ ⨍ w in ball z.1 R, f (w, z.2)) := by
    have hs : ∀ᵐ z ∂((volume : Measure Vec3).prod νI),
        ∀ᵐ w ∂(volume : Measure Vec3), f (w, z.2) = f₀ (z.2, w) :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hslice_ae
    refine hs.mono fun z ht ↦ ?_
    dsimp only
    conv_rhs => rw [setAverage_eq, smul_eq_mul, Measure.addHaar_real_ball_center]
    congr 1
    have hshift :
        ∫ w in ball z.1 R, f (w, z.2) = ∫ u in ball (0 : Vec3) R, f (z.1 + u, z.2) := by
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
        ← integral_add_left_eq_self
          (fun w ↦ (ball z.1 R).indicator (fun q ↦ f (q, z.2)) w) z.1]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      dsimp only
      have hmem : z.1 + u ∈ ball z.1 R ↔ u ∈ ball (0 : Vec3) R := by
        simp [mem_ball, dist_eq_norm]
      by_cases hu : u ∈ ball (0 : Vec3) R
      · rw [indicator_of_mem (hmem.mpr hu), indicator_of_mem hu]
      · rw [indicator_of_notMem (mt hmem.mp hu), indicator_of_notMem hu]
    rw [hshift]
    have htr : ∀ᵐ u ∂(volume : Measure Vec3), f (z.1 + u, z.2) = f₀ (z.2, z.1 + u) :=
      (measurePreserving_add_left (volume : Measure Vec3) z.1).quasiMeasurePreserving.ae ht
    exact (integral_congr_ae (ae_restrict_of_ae htr)).symm
  exact hG_meas.aestronglyMeasurable.congr hae_prod

private lemma aestronglyMeasurable_gradient_of_ae_harmonic {a : ℝ} (ha : 0 < a) {I : Set ℝ}
    {h_rep : Spacetime3 → ℝ}
    (hh_meas : AEStronglyMeasurable h_rep ((volume : Measure Vec3).prod (volume.restrict I)))
    (hh_harm : ∀ᵐ t ∂volume.restrict I,
      HarmonicOnNhd (fun x ↦ h_rep (x, t)) (ball (0 : Vec3) (25 * a / 16))) :
    AEStronglyMeasurable (fun z : Spacetime3 ↦ ∇ (fun x ↦ h_rep (x, z.2)) z.1)
      (volume.restrict (unitBall (3 * a / 2) ×ˢ I)) := by
  let B₃ := unitBall (3 * a / 2)
  let μB₃ := (volume : Measure Vec3).restrict B₃
  let νI := (volume : Measure ℝ).restrict I
  have hprod : (volume : Measure Spacetime3).restrict (B₃ ×ˢ I) = μB₃.prod νI := by
    dsimp only [μB₃, νI]; rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [hprod]
  have hcoord (i : Fin 3) :
      AEStronglyMeasurable (fun z : Spacetime3 ↦ ∇ (fun x ↦ h_rep (x, z.2)) z.1 i)
        (μB₃.prod νI) := by
    let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    let D : ℕ → Spacetime3 → ℝ := fun k z ↦
      ((k : ℝ) + 1) * (h_rep (z.1 + δ k • single i 1, z.2) - h_rep z)
    have hD_meas (k : ℕ) : AEStronglyMeasurable (D k) (μB₃.prod νI) := by
      have hshift_mp : MeasurePreserving (fun z : Spacetime3 ↦ (z.1 + δ k • single i 1, z.2))
          ((volume : Measure Vec3).prod νI) ((volume : Measure Vec3).prod νI) :=
        (measurePreserving_add_right (volume : Measure Vec3)
          (δ k • single i 1)).prod (MeasurePreserving.id νI)
      have h1 : AEStronglyMeasurable (fun z : Spacetime3 ↦ h_rep (z.1 + δ k • single i 1, z.2))
          ((volume : Measure Vec3).prod νI) :=
        hh_meas.comp_measurePreserving hshift_mp
      exact (aestronglyMeasurable_const.mul (h1.sub hh_meas)).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have hD_lim : ∀ᵐ z ∂(μB₃.prod νI),
        Tendsto (fun k ↦ D k z) atTop (𝓝 (∇ (fun x ↦ h_rep (x, z.2)) z.1 i)) := by
      have hzB : ∀ᵐ z ∂(μB₃.prod νI), z.1 ∈ B₃ :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem measurableSet_ball)
      have hzt : ∀ᵐ z ∂(μB₃.prod νI),
          HarmonicOnNhd (fun x ↦ h_rep (x, z.2)) (ball (0 : Vec3) (25 * a / 16)) :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hh_harm
      refine (hzB.and hzt).mono fun z ⟨hz1, hharm⟩ ↦ ?_
      have hz25 : z.1 ∈ ball (0 : Vec3) (25 * a / 16) := ball_subset_ball (by linarith) hz1
      have hdiff : DifferentiableAt ℝ (fun x ↦ h_rep (x, z.2)) z.1 :=
        ((hharm z.1 hz25).1.of_le (by norm_num)).differentiableAt one_ne_zero
      have hline : HasDerivAt (fun s : ℝ ↦ h_rep (z.1 + s • single i 1, z.2))
          (fderiv ℝ (fun x ↦ h_rep (x, z.2)) z.1 (single i 1)) 0 := by
        have hpath : HasDerivAt (fun s : ℝ ↦ z.1 + s • single i 1) (single i 1) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const (single i 1) |>.const_add z.1
        have hdiff' : HasFDerivAt (fun x ↦ h_rep (x, z.2))
            (fderiv ℝ (fun x ↦ h_rep (x, z.2)) z.1) (z.1 + (0 : ℝ) • single i 1) := by
          simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
        simpa [Function.comp_def] using hdiff'.comp_hasDerivAt 0 hpath
      have hδ_tend : Tendsto δ atTop (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
          Eventually.of_forall fun k ↦ inv_pos.mpr (by positivity)⟩
      have hslope := hline.tendsto_slope_zero_right.comp hδ_tend
      rw [gradient_apply_eq_fderiv']
      refine hslope.congr fun k ↦ ?_
      dsimp only [Function.comp_apply, slope_def_field, D, δ]
      simp only [zero_add, zero_smul, add_zero, inv_inv]
      ring
    exact aestronglyMeasurable_of_tendsto_ae atTop hD_meas hD_lim
  have hpi : AEStronglyMeasurable
      (fun z : Spacetime3 ↦ fun i : Fin 3 ↦ ∇ (fun x ↦ h_rep (x, z.2)) z.1 i)
      (μB₃.prod νI) := by
    rw [aestronglyMeasurable_iff_aemeasurable, aemeasurable_pi_iff]
    exact fun i ↦ (hcoord i).aemeasurable
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous
    |>.comp_aestronglyMeasurable hpi

private lemma slice_harmonic_weak_grad {a : ℝ} (ha : 0 < a) {h h_rep : Vec3 → ℝ}
    (hh_harm : HarmonicOnNhd h_rep (ball (0 : Vec3) (25 * a / 16)))
    (hae : h =ᵐ[volume.restrict (ball (0 : Vec3) (25 * a / 16))] h_rep)
    {θ : Vec3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ_cs : HasCompactSupport θ)
    (hθ_sub : tsupport θ ⊆ unitBall (3 * a / 2)) :
    ∫ x in unitBall (3 * a / 2), h x • ∇ θ x =
      -∫ x in unitBall (3 * a / 2), θ x • ∇ h_rep x := by
  let B₃ := unitBall (3 * a / 2)
  have hsub : B₃ ⊆ ball (0 : Vec3) (25 * a / 16) := ball_subset_ball (by linarith)
  have hcb_sub : closedBall (0 : Vec3) (3 * a / 2) ⊆ ball (0 : Vec3) (25 * a / 16) :=
    closedBall_subset_ball (by linarith)
  have hae₃ : h =ᵐ[volume.restrict B₃] h_rep := ae_restrict_of_ae_restrict_of_subset hsub hae
  have hcongr : ∫ x in B₃, h x • ∇ θ x = ∫ x in B₃, h_rep x • ∇ θ x :=
    integral_congr_ae (hae₃.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [show ∫ x in unitBall (3 * a / 2), h x • ∇ θ x =
      ∫ x in B₃, h_rep x • ∇ θ x from hcongr]
  have hcd1 : ContDiffOn ℝ 1 h_rep B₃ :=
    (hh_harm.contDiffOn.of_le (by norm_num)).mono hsub
  have hw := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
    (μ := (volume : Measure Vec3)) (Ω := ⟨B₃, isOpen_ball⟩) hcd1
  let φ_tf : 𝓓(⟨B₃, isOpen_ball⟩, ℝ) := ⟨θ, hθ, hθ_cs, hθ_sub⟩
  have hgradθ_cd : ContDiff ℝ ∞ (∇ θ) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp (hθ.fderiv_right (m := ∞) (by simp))
  have hh_cont_cb : ContinuousOn h_rep (closedBall 0 (3 * a / 2)) :=
    hh_harm.contDiffOn.continuousOn.mono hcb_sub
  have hgradh_cont_cb : ContinuousOn (∇ h_rep) (closedBall 0 (3 * a / 2)) :=
    ((InnerProductSpace.toDual ℝ Vec3).symm.continuous.comp_continuousOn
      (hh_harm.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num))).mono hcb_sub
  have hiL : IntegrableOn (fun x ↦ h_rep x • ∇ θ x) B₃ volume :=
    ((hh_cont_cb.smul hgradθ_cd.continuous.continuousOn).integrableOn_compact
      (isCompact_closedBall 0 (3 * a / 2))).mono_set ball_subset_closedBall
  have hiR : IntegrableOn (fun x ↦ θ x • ∇ h_rep x) B₃ volume :=
    ((hθ.continuous.continuousOn.smul hgradh_cont_cb).integrableOn_compact
      (isCompact_closedBall 0 (3 * a / 2))).mono_set ball_subset_closedBall
  ext i
  rw [PiLp.neg_apply]
  change (proj i : Vec3 →L[ℝ] ℝ) (∫ x in B₃, h_rep x • ∇ θ x) =
    -(proj i : Vec3 →L[ℝ] ℝ) (∫ x in B₃, θ x • ∇ h_rep x)
  rw [← (proj i : Vec3 →L[ℝ] ℝ).integral_comp_comm hiL,
    ← (proj i : Vec3 →L[ℝ] ℝ).integral_comp_comm hiR]
  have hibp :=
    (hw.hasWeakLineDerivOn (single i 1)).integral_lineDeriv_smul_eq_neg_integral_smul φ_tf
  have hL_eq : ∫ x in B₃, (proj i : Vec3 →L[ℝ] ℝ) (h_rep x • ∇ θ x) =
      ∫ x, lineDeriv ℝ (φ_tf : Vec3 → ℝ) x (single i 1) • h_rep x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : ∇ θ x = 0 := TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (hθ_sub hm)
      simp [h0]]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change h_rep x * ∇ θ x i = lineDeriv ℝ θ x (single i 1) * h_rep x
    rw [((hθ.differentiable (by simp)) x).lineDeriv_eq_fderiv, gradient_apply_eq_fderiv',
      mul_comm]
  have hR_eq : ∫ x in B₃, (proj i : Vec3 →L[ℝ] ℝ) (θ x • ∇ h_rep x) =
      ∫ x, (φ_tf : Vec3 → ℝ) x • innerSL ℝ (∇ h_rep x) (single i 1) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : θ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hθ_sub hm)
      simp [h0]]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change θ x * ∇ h_rep x i = θ x * ⟪∇ h_rep x, single i 1⟫
    rw [EuclideanSpace.inner_single_right]; simp
  rw [hL_eq, hR_eq]
  exact hibp

/-! ### Main pressure-gradient decomposition theorem -/

/-- Local weak spatial pressure gradient $P = \nabla \pi$ on $B_{3a/2} \times (t_1, t_2)$ with
quantitative $L^{3/2}_t L^{9/8}_x$ bound controlled purely by $a$, the convective force, and
$\pi \in L^{3/2}(B_{2a} \times (t_1, t_2))$. -/
theorem exists_weakPressureGrad_l32_l98 {a : ℝ} (ha : 0 < a) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ {t₁ t₂ E₀ : ℝ}
      {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {π : Spacetime3 → ℝ},
      AEStronglyMeasurable u (volume.restrict (unitBall (2 * a) ×ˢ Ioo t₁ t₂)) →
      AEStronglyMeasurable G (volume.restrict (unitBall (2 * a) ×ˢ Ioo t₁ t₂)) →
      AEStronglyMeasurable π (volume.restrict (unitBall (2 * a) ×ˢ Ioo t₁ t₂)) →
      IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ))
        (unitBall (2 * a) ×ˢ Ioo t₁ t₂) volume →
      IntegrableOn (fun z ↦ velGradNormSq (G z)) (unitBall (2 * a) ×ˢ Ioo t₁ t₂) volume →
      IntegrableOn (fun z ↦ ‖convectiveForce u G z‖ ^ (9 / 8 : ℝ))
        (unitBall (2 * a) ×ˢ Ioo t₁ t₂) volume →
      (∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
        IntegrableOn (fun x ↦ ‖convectiveForce u G (x, t)‖ ^ (9 / 8 : ℝ))
          (unitBall (2 * a)) volume) →
      IntegrableOn
        (fun t ↦ (∫ x in unitBall (2 * a),
          ‖convectiveForce u G (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ))
        (Ioo t₁ t₂) volume →
      (∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
        IsDistributionalDivFreeOn (unitBall (2 * a)) (fun x ↦ u (x, t)) ∧
        MemLp (fun x ↦ u (x, t)) 2 (volume.restrict (unitBall (2 * a))) ∧
        (∫ x in unitBall (2 * a), ‖u (x, t)‖ ^ 2) ≤ E₀ ∧
        HasWeakVelGradOn (unitBall (2 * a)) (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) →
      IsDistributionalMomentumOn (unitBall (2 * a)) t₁ t₂ u G π →
      ∃ P : Spacetime3 → Vec3,
        AEStronglyMeasurable P (volume.restrict (unitBall (3 * a / 2) ×ˢ Ioo t₁ t₂)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
          IntegrableOn (fun x ↦ ‖P (x, t)‖ ^ (9 / 8 : ℝ)) (unitBall (3 * a / 2)) volume ∧
          ∀ θ : Vec3 → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
            tsupport θ ⊆ unitBall (3 * a / 2) →
              ∫ x in unitBall (3 * a / 2), π (x, t) • ∇ θ x =
                -∫ x in unitBall (3 * a / 2), θ x • P (x, t)) ∧
        IntegrableOn
          (fun t ↦
            (∫ x in unitBall (3 * a / 2), ‖P (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ))
          (Ioo t₁ t₂) volume ∧
        (∫ t in Ioo t₁ t₂,
            (∫ x in unitBall (3 * a / 2), ‖P (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) ≤
          C_P * ((∫ t in Ioo t₁ t₂,
              (∫ x in unitBall (2 * a),
                ‖convectiveForce u G (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) +
            ∫ z in unitBall (2 * a) ×ˢ Ioo t₁ t₂, |π z| ^ (3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hNewt⟩ := exists_newtonianPressure_and_grad ha
  obtain ⟨C_H, hCH⟩ :=
    TauCeti.exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd
      (E := Vec3) (F := ℝ) (μ := volume) 0 (show 3 * a / 2 < 25 * a / 16 by linarith)
  let B₂ := unitBall (2 * a)
  let B₇ := unitBall (7 * a / 4)
  let B₃ := unitBall (3 * a / 2)
  let V₂ := volume.real B₂
  let V₃ := volume.real B₃
  have hV₂_nn : 0 ≤ V₂ := measureReal_nonneg
  have hV₃_nn : 0 ≤ V₃ := measureReal_nonneg
  let K_H : ℝ := V₃ ^ (4 / 3 : ℝ) * (C_H : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ)
  have hKH_nn : 0 ≤ K_H := by positivity
  let K_b : ℝ := (2 : ℝ) ^ (17 / 6 : ℝ) * (C₁ ^ (4 / 3 : ℝ) + K_H * V₂ ^ (1 / 6 : ℝ) *
    C₁ ^ (4 / 3 : ℝ))
  let K_π : ℝ := (2 : ℝ) ^ (17 / 6 : ℝ) * (K_H * V₂ ^ (1 / 2 : ℝ))
  let C_P : ℝ := max K_b K_π + 1
  have hKb_nn : 0 ≤ K_b := by positivity
  have hKπ_nn : 0 ≤ K_π := by positivity
  have hCP_pos : 0 < C_P := by dsimp only [C_P]; linarith [le_max_left K_b K_π]
  refine ⟨C_P, hCP_pos, fun {t₁ t₂ E₀ u G π} hu_m hG_m hπ_m hπ_int hG_int hb_int
      hb_slice_int hb_mix_int hslice hmom ↦ ?_⟩
  let I := Ioo t₁ t₂
  let μB₂ := (volume : Measure Vec3).restrict B₂
  let μB₃ := (volume : Measure Vec3).restrict B₃
  let νI := (volume : Measure ℝ).restrict I
  have hprod₂ : (volume : Measure Spacetime3).restrict (B₂ ×ˢ I) = μB₂.prod νI := by
    dsimp only [μB₂, νI]; rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hprod₃ : (volume : Measure Spacetime3).restrict (B₃ ×ˢ I) = μB₃.prod νI := by
    dsimp only [μB₃, νI]; rw [Measure.volume_eq_prod, Measure.prod_restrict]
  let b : Spacetime3 → Vec3 := convectiveForce u G
  have hb_m : AEStronglyMeasurable b (volume.restrict (B₂ ×ˢ I)) :=
    aestronglyMeasurable_convectiveForce hu_m hG_m
  obtain ⟨p₁, P₁, hp₁_m, hP₁_m, hNewt_ae⟩ := hNewt hb_m hb_slice_int hb_mix_int
  -- Define harmonic remainder `h = π - p₁`, its ball-average representative `h_rep`, and `P₂`.
  let h : Spacetime3 → ℝ := fun z ↦ π z - p₁ z
  let R : ℝ := a / 16
  have hR : 0 < R := by positivity
  let h_ind : Spacetime3 → ℝ := fun z ↦ B₇.indicator (fun x ↦ h (x, z.2)) z.1
  let h_rep : Spacetime3 → ℝ := fun z ↦ ⨍ w in ball z.1 R, h_ind (w, z.2)
  let P₂ : Spacetime3 → Vec3 := fun z ↦ ∇ (fun x ↦ h_rep (x, z.2)) z.1
  let P : Spacetime3 → Vec3 := fun z ↦ P₁ z + P₂ z
  -- Joint measurability of `h_ind` and `h_rep`.
  have hh_ind_m : AEStronglyMeasurable h_ind ((volume : Measure Vec3).prod νI) := by
    have heq : h_ind = (B₇ ×ˢ univ).indicator h := by
      funext z
      by_cases hx : z.1 ∈ B₇
      · simp [h_ind, hx]
      · simp [h_ind, hx]
    rw [heq]
    have h1 : AEStronglyMeasurable h (volume.restrict (B₇ ×ˢ I)) :=
      (hπ_m.sub hp₁_m).mono_measure
        (Measure.restrict_mono
          (Set.prod_mono (ball_subset_ball (by linarith)) Subset.rfl) le_rfl)
    have hprod₇ : (volume : Measure Spacetime3).restrict (B₇ ×ˢ I) =
        ((volume : Measure Vec3).restrict B₇).prod νI := by
      dsimp only [νI]; rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [hprod₇] at h1
    have hrest : ((volume : Measure Vec3).prod νI).restrict (B₇ ×ˢ univ) =
        ((volume : Measure Vec3).restrict B₇).prod νI := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    exact (aestronglyMeasurable_indicator_iff (measurableSet_ball.prod MeasurableSet.univ)).mpr
      (hrest ▸ h1)
  have hh_rep_m : AEStronglyMeasurable h_rep ((volume : Measure Vec3).prod νI) :=
    aestronglyMeasurable_ballAverage_slice hh_ind_m
  -- Countable dense family of test bumps for Weyl's lemma across slices.
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq Vec3
  let φ_m : ℕ → ContDiffBump (0 : Vec3) := ContDiffBump.shrinking hR
  have hφR (m : ℕ) : (φ_m m).rOut ≤ R := by
    rw [ContDiffBump.rOut_shrinking]
    exact div_le_self hR.le (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  let θ_mk : ℕ → ℕ → Vec3 → ℝ := fun m k z ↦ (φ_m m).normed volume (q k - z)
  have hθ_props (m k : ℕ) (hk : q k ∈ ball (0 : Vec3) (13 * a / 8)) :
      ContDiff ℝ ∞ (θ_mk m k) ∧ HasCompactSupport (θ_mk m k) ∧
        tsupport (θ_mk m k) ⊆ B₇ := by
    have hcd : ContDiff ℝ ∞ (θ_mk m k) :=
      (φ_m m).contDiff_normed.comp (contDiff_const.sub contDiff_id)
    have hsub_cb : tsupport (θ_mk m k) ⊆ closedBall (q k) (φ_m m).rOut :=
      tsupport_bump_sub_subset (φ_m m) (q k)
    have hcs : HasCompactSupport (θ_mk m k) :=
      (isCompact_closedBall (q k) (φ_m m).rOut).of_isClosed_subset (isClosed_tsupport _) hsub_cb
    have hsub : tsupport (θ_mk m k) ⊆ B₇ := hsub_cb.trans fun z hz ↦ by
      rw [mem_unitBall_iff, ← dist_zero_right]
      rw [mem_ball] at hk
      have hφR' : (φ_m m).rOut ≤ a / 16 := hφR m
      linarith [dist_triangle z (q k) 0, mem_closedBall.mp hz, hφR']
    exact ⟨hcd, hcs, hsub⟩
  have hpoiss_π : ∀ᵐ t ∂νI, ∀ m k : ℕ, q k ∈ ball (0 : Vec3) (13 * a / 8) →
      ∫ x in B₇, π (x, t) * Δ (θ_mk m k) x =
        ∫ x in B₇, ⟪b (x, t), ∇ (θ_mk m k) x⟫ := by
    rw [ae_all_iff]; intro m; rw [ae_all_iff]; intro k
    by_cases hk : q k ∈ ball (0 : Vec3) (13 * a / 8)
    · obtain ⟨hcd, hcs, hsub⟩ := hθ_props m k hk
      have hsub₂ : tsupport (θ_mk m k) ⊆ B₂ := hsub.trans (ball_subset_ball (by linarith))
      have hae := ae_integral_pressure_mul_laplacian_eq_convectiveForce hu_m hG_m hπ_m hπ_int
        hG_int hb_int hslice hmom hcd hcs hsub₂
      refine hae.mono fun t ht _ ↦ ?_
      have hL : ∫ x in B₂, π (x, t) * Δ (θ_mk m k) x =
          ∫ x in B₇, π (x, t) * Δ (θ_mk m k) x :=
        (setIntegral_subset_eq_of_zero measurableSet_ball measurableSet_ball
          (ball_subset_ball (by linarith)) fun x hx ↦ by
            have h0 : Δ (θ_mk m k) x = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm ↦
                hx (hsub (TauCeti.tsupport_laplacian_subset _ hm))
            simp [h0]).symm
      have hR' : ∫ x in B₂, ⟪b (x, t), ∇ (θ_mk m k) x⟫ =
          ∫ x in B₇, ⟪b (x, t), ∇ (θ_mk m k) x⟫ :=
        (setIntegral_subset_eq_of_zero measurableSet_ball measurableSet_ball
          (ball_subset_ball (by linarith)) fun x hx ↦ by
            have h0 : ∇ (θ_mk m k) x = 0 :=
              TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (hsub hm)
            simp [h0]).symm
      rw [← hL, ← hR']; exact ht
    · exact Eventually.of_forall fun _ hmem ↦ (hk hmem).elim
  -- Slice-wise integrability and measurability of `π`, `p₁`, and `P₁`.
  have hπ_slice_m : ∀ᵐ t ∂νI, AEStronglyMeasurable (fun x ↦ π (x, t)) μB₂ :=
    ae_aestronglyMeasurable_slice (hprod₂ ▸ hπ_m)
  have hp₁_slice_m : ∀ᵐ t ∂νI, AEStronglyMeasurable (fun x ↦ p₁ (x, t)) μB₂ :=
    ae_aestronglyMeasurable_slice (hprod₂ ▸ hp₁_m)
  have hP₁_slice_m : ∀ᵐ t ∂νI, AEStronglyMeasurable (fun x ↦ P₁ (x, t)) μB₂ :=
    ae_aestronglyMeasurable_slice (hprod₂ ▸ hP₁_m)
  have hπ32_slice :
      ∀ᵐ t ∂νI, IntegrableOn (fun x ↦ |π (x, t)| ^ (3 / 2 : ℝ)) B₂ volume := by
    have h1 : Integrable (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (μB₂.prod νI) :=
      hprod₂ ▸ hπ_int
    exact ((integrable_prod_iff' h1.aestronglyMeasurable).mp h1).1
  -- Combine slice-wise properties to deduce harmonicity of `h_rep(·, t)` for a.e. `t`.
  have hgood_t : ∀ᵐ t ∂νI,
      HarmonicOnNhd (fun x ↦ h_rep (x, t)) (ball (0 : Vec3) (25 * a / 16)) ∧
      (fun x ↦ h (x, t)) =ᵐ[volume.restrict (ball (0 : Vec3) (25 * a / 16))]
        (fun x ↦ h_rep (x, t)) ∧
      IntegrableOn (fun x ↦ π (x, t)) B₂ volume ∧
      IntegrableOn (fun x ↦ p₁ (x, t)) B₂ volume ∧
      AEStronglyMeasurable (fun x ↦ P₁ (x, t)) μB₂ ∧
      (∫ x in B₂, |π (x, t)|) ^ (3 / 2 : ℝ) ≤
        V₂ ^ (1 / 2 : ℝ) * ∫ x in B₂, |π (x, t)| ^ (3 / 2 : ℝ) ∧
      (∫ x in B₂, |p₁ (x, t)|) ^ (3 / 2 : ℝ) ≤
        V₂ ^ (1 / 6 : ℝ) * (∫ x in B₂, |p₁ (x, t)| ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) ∧
      IntegrableOn (fun x ↦ |p₁ (x, t)| ^ (9 / 8 : ℝ)) B₂ volume ∧
      IntegrableOn (fun x ↦ ‖P₁ (x, t)‖ ^ (9 / 8 : ℝ)) B₂ volume ∧
      (∫ x in B₂, |p₁ (x, t)| ^ (9 / 8 : ℝ)) ≤
        C₁ * ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ) ∧
      (∫ x in B₂, ‖P₁ (x, t)‖ ^ (9 / 8 : ℝ)) ≤
        C₁ * ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ) ∧
      (∀ θ : Vec3 → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ B₂ →
        ∫ x in B₂, p₁ (x, t) • ∇ θ x = -∫ x in B₂, θ x • P₁ (x, t)) := by
    refine (hNewt_ae.and (hpoiss_π.and (hπ_slice_m.and
      (hp₁_slice_m.and (hP₁_slice_m.and hπ32_slice))))).mono
      fun t ⟨⟨hp₁98, hP₁98, hp₁bd, hP₁bd, hwg₁, hpoiss₁⟩,
        hpoissπ, hπm, hp₁m, hP₁m, hπ32⟩ ↦ ?_
    obtain ⟨hπ1, hπ_hold⟩ :=
      integral_abs_rpow_32_le_of_l32 measure_ball_lt_top.ne hπm hπ32
    obtain ⟨hp₁1, hp₁_hold⟩ :=
      integral_abs_rpow_32_le_of_l98 measure_ball_lt_top.ne hp₁m hp₁98
    have hh1 : IntegrableOn (fun x ↦ h (x, t)) B₇ volume :=
      (hπ1.sub hp₁1).mono_set (ball_subset_ball (by linarith))
    have hUh (m : ℕ) : HarmonicOnNhd
        ((φ_m m).normed volume ⋆[lsmul ℝ ℝ, volume] B₇.indicator (fun x ↦ h (x, t)))
        (ball (0 : Vec3) (13 * a / 8)) := by
      refine harmonicOnNhd_mollification_of_dense_zero ha hq (hφR m) hh1 fun k hk ↦ ?_
      obtain ⟨hcd, hcs, hsub⟩ := hθ_props m k hk
      have hΔ_cont : Continuous (Δ (θ_mk m k)) := (hcd.of_le (by simp)).continuous_laplacian
      have hΔ_cs : HasCompactSupport (Δ (θ_mk m k)) :=
        hcs.of_isClosed_subset (isClosed_tsupport _) (TauCeti.tsupport_laplacian_subset _)
      obtain ⟨MΔ, hMΔ⟩ := hΔ_cs.exists_bound_of_continuous hΔ_cont
      have h72 : B₇ ⊆ B₂ := ball_subset_ball (by linarith)
      have hiπ : IntegrableOn (fun x ↦ π (x, t) * Δ (θ_mk m k) x) B₇ volume :=
        ((hπ1.mono_set h72).norm.mul_const MΔ).mono'
          ((hπm.mono_measure (Measure.restrict_mono h72 le_rfl)).mul
            hΔ_cont.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by rw [norm_mul]; gcongr; exact hMΔ x)
      have hip₁ : IntegrableOn (fun x ↦ p₁ (x, t) * Δ (θ_mk m k) x) B₇ volume :=
        ((hp₁1.mono_set h72).norm.mul_const MΔ).mono'
          ((hp₁m.mono_measure (Measure.restrict_mono h72 le_rfl)).mul
            hΔ_cont.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by rw [norm_mul]; gcongr; exact hMΔ x)
      have hsub_eq : ∫ x in B₇, h (x, t) * Δ (θ_mk m k) x =
          (∫ x in B₇, π (x, t) * Δ (θ_mk m k) x) -
            ∫ x in B₇, p₁ (x, t) * Δ (θ_mk m k) x := by
        rw [← integral_sub hiπ hip₁]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [h, sub_mul])
      rw [hsub_eq, hpoissπ m k hk, hpoiss₁ (θ_mk m k) hcd hcs hsub, sub_self]
    obtain ⟨hharm, hae⟩ := harmonicOnNhd_ballAverage_and_ae_eq ha hh1 hUh
    exact ⟨hharm, hae, hπ1, hp₁1, hP₁m, hπ_hold, hp₁_hold,
      hp₁98, hP₁98, hp₁bd, hP₁bd, hwg₁⟩
  -- Joint measurability of `P₂` and `P = P₁ + P₂` on `B₃ ×ˢ I`.
  have hP₂_m : AEStronglyMeasurable P₂ (volume.restrict (B₃ ×ˢ I)) :=
    aestronglyMeasurable_gradient_of_ae_harmonic ha hh_rep_m (hgood_t.mono fun _ ht ↦ ht.1)
  have hP₁_m₃ : AEStronglyMeasurable P₁ (volume.restrict (B₃ ×ˢ I)) :=
    hP₁_m.mono_measure
      (Measure.restrict_mono
        (Set.prod_mono (ball_subset_ball (by linarith)) Subset.rfl) le_rfl)
  have hP_m : AEStronglyMeasurable P (volume.restrict (B₃ ×ˢ I)) := hP₁_m₃.add hP₂_m
  -- Slice-wise weak gradient identity, `L^{9/8}` integrability, and pointwise-in-`t` bound.
  have hslice_all : ∀ᵐ t ∂νI,
      IntegrableOn (fun x ↦ ‖P (x, t)‖ ^ (9 / 8 : ℝ)) B₃ volume ∧
      (∀ θ : Vec3 → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ B₃ →
        ∫ x in B₃, π (x, t) • ∇ θ x = -∫ x in B₃, θ x • P (x, t)) ∧
      (∫ x in B₃, ‖P (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) ≤
        K_b * (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) +
          K_π * ∫ x in B₂, |π (x, t)| ^ (3 / 2 : ℝ) := by
    refine hgood_t.mono fun t
      ⟨hharm, hae, hπ1, hp₁1, hP₁m, hπ_hold, hp₁_hold, _,
        hP₁98, hp₁bd, hP₁bd, hwg₁⟩ ↦ ?_
    have hB₃_sub₂ : B₃ ⊆ B₂ := ball_subset_ball (by linarith)
    have hB25_sub₂ : ball (0 : Vec3) (25 * a / 16) ⊆ B₂ := ball_subset_ball (by linarith)
    have hh_int25 : IntegrableOn (fun x ↦ h_rep (x, t)) (ball (0 : Vec3) (25 * a / 16)) volume :=
      ((hπ1.sub hp₁1).mono_set hB25_sub₂).congr hae
    have hI_rep_le : (∫ x in ball (0 : Vec3) (25 * a / 16), ‖h_rep (x, t)‖) ≤
        (∫ x in B₂, |π (x, t)|) + ∫ x in B₂, |p₁ (x, t)| := by
      have h1 : (∫ x in ball (0 : Vec3) (25 * a / 16), ‖h_rep (x, t)‖) =
          ∫ x in ball (0 : Vec3) (25 * a / 16), |h (x, t)| :=
        integral_congr_ae (hae.symm.mono fun x hx ↦ by
          dsimp only at hx ⊢; rw [hx, Real.norm_eq_abs])
      rw [h1]
      calc ∫ x in ball (0 : Vec3) (25 * a / 16), |h (x, t)|
          ≤ ∫ x in B₂, |h (x, t)| :=
            setIntegral_mono_set (hπ1.sub hp₁1).norm
              (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall hB25_sub₂)
        _ ≤ ∫ x in B₂, (|π (x, t)| + |p₁ (x, t)|) :=
            integral_mono (hπ1.sub hp₁1).norm (hπ1.norm.add hp₁1.norm) fun x ↦ abs_sub _ _
        _ = (∫ x in B₂, |π (x, t)|) + ∫ x in B₂, |p₁ (x, t)| :=
            integral_add hπ1.norm hp₁1.norm
    let M_t : ℝ := (C_H : ℝ) * ((∫ x in B₂, |π (x, t)|) + ∫ x in B₂, |p₁ (x, t)|)
    have hM_nn : 0 ≤ M_t := mul_nonneg C_H.coe_nonneg
      (add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _))
    have hP₂_pt (x : Vec3) (hx : x ∈ B₃) : ‖P₂ (x, t)‖ ≤ M_t := by
      have hfd := (hCH hharm hh_int25 x (ball_subset_closedBall hx)).2
      rw [show ‖P₂ (x, t)‖ = ‖fderiv ℝ (fun y ↦ h_rep (y, t)) x‖ from
        TauCeti.norm_gradient_eq_norm_fderiv _ x]
      exact hfd.trans (mul_le_mul_of_nonneg_left hI_rep_le C_H.coe_nonneg)
    have hP₂_cont_cb : ContinuousOn (fun x ↦ P₂ (x, t)) (closedBall 0 (3 * a / 2)) :=
      ((InnerProductSpace.toDual ℝ Vec3).symm.continuous.comp_continuousOn
        (hharm.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num))).mono
          (closedBall_subset_ball (by linarith))
    have hP₂_1 : IntegrableOn (fun x ↦ P₂ (x, t)) B₃ volume :=
      (hP₂_cont_cb.integrableOn_compact
        (isCompact_closedBall 0 (3 * a / 2))).mono_set ball_subset_closedBall
    have hP₂98 : IntegrableOn (fun x ↦ ‖P₂ (x, t)‖ ^ (9 / 8 : ℝ)) B₃ volume :=
      (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8)).comp_continuousOn
        hP₂_cont_cb.norm).integrableOn_compact
          (isCompact_closedBall 0 (3 * a / 2))).mono_set ball_subset_closedBall
    have hP₁98₃ : IntegrableOn (fun x ↦ ‖P₁ (x, t)‖ ^ (9 / 8 : ℝ)) B₃ volume :=
      hP₁98.mono_set hB₃_sub₂
    have hP₁_m_t : AEStronglyMeasurable (fun x ↦ P₁ (x, t)) μB₃ :=
      hP₁m.mono_measure (Measure.restrict_mono hB₃_sub₂ le_rfl)
    have hP_m_t : AEStronglyMeasurable (fun x ↦ P (x, t)) μB₃ :=
      hP₁_m_t.add ((hP₂_cont_cb.mono ball_subset_closedBall).aestronglyMeasurable
        measurableSet_ball)
    have hP_pt (x : Vec3) :
        ‖P (x, t)‖ ^ (9 / 8 : ℝ) ≤
          (2 : ℝ) ^ (9 / 8 : ℝ) *
            (‖P₁ (x, t)‖ ^ (9 / 8 : ℝ) + ‖P₂ (x, t)‖ ^ (9 / 8 : ℝ)) :=
      (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (P₁ (x, t)) (P₂ (x, t)))
        (by norm_num)).trans (add_rpow_le_two_rpow (norm_nonneg _) (norm_nonneg _) (by norm_num))
    have hP98 : IntegrableOn (fun x ↦ ‖P (x, t)‖ ^ (9 / 8 : ℝ)) B₃ volume :=
      ((hP₁98₃.add hP₂98).const_mul ((2 : ℝ) ^ (9 / 8 : ℝ))).mono'
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8)).comp_aestronglyMeasurable
          hP_m_t.norm)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hP_pt x)
    have hP₁_1 : IntegrableOn (fun x ↦ P₁ (x, t)) B₃ volume := by
      have : IsFiniteMeasure μB₃ :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have hp0 : ENNReal.ofReal (9 / 8) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      have hp_top : ENNReal.ofReal (9 / 8) ≠ ⊤ := ENNReal.ofReal_ne_top
      have h98 : (ENNReal.ofReal (9 / 8)).toReal = (9 / 8 : ℝ) :=
        ENNReal.toReal_ofReal (by norm_num)
      have hmem : MemLp (fun x ↦ P₁ (x, t)) (ENNReal.ofReal (9 / 8)) μB₃ := by
        refine (integrable_norm_rpow_iff hP₁_m_t hp0 hp_top).mp ?_
        rw [h98]
        exact hP₁98₃
      have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (9 / 8) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      exact (hmem.mono_exponent h1p).integrable le_rfl
    have hwg : ∀ θ : Vec3 → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        tsupport θ ⊆ B₃ →
        ∫ x in B₃, π (x, t) • ∇ θ x = -∫ x in B₃, θ x • P (x, t) := by
      intro θ hθ hθ_cs hθ_sub
      have hgradθ_cd : ContDiff ℝ ∞ (∇ θ) :=
        (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp
          (hθ.fderiv_right (m := ∞) (by simp))
      have hgradθ_cs : HasCompactSupport (∇ θ) :=
        hθ_cs.of_isClosed_subset (isClosed_tsupport _) (tsupport_gradient_subset' θ)
      obtain ⟨Mθ, hMθ⟩ := hθ_cs.exists_bound_of_continuous hθ.continuous
      obtain ⟨Mg, hMg⟩ := hgradθ_cs.exists_bound_of_continuous hgradθ_cd.continuous
      have hp₁_g : IntegrableOn (fun x ↦ p₁ (x, t) • ∇ θ x) B₃ volume :=
        ((hp₁1.mono_set hB₃_sub₂).norm.mul_const Mg).mono'
          ((hp₁1.mono_set hB₃_sub₂).aestronglyMeasurable.smul
            hgradθ_cd.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by rw [norm_smul]; gcongr; exact hMg x)
      have hh_g : IntegrableOn (fun x ↦ h (x, t) • ∇ θ x) B₃ volume :=
        (((hπ1.sub hp₁1).mono_set hB₃_sub₂).norm.mul_const Mg).mono'
          (((hπ1.sub hp₁1).mono_set hB₃_sub₂).aestronglyMeasurable.smul
            hgradθ_cd.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            change ‖(π (x, t) - p₁ (x, t)) • ∇ θ x‖ ≤
              ‖π (x, t) - p₁ (x, t)‖ * Mg
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left (hMg x) (norm_nonneg _))
      have hP₁_θ : IntegrableOn (fun x ↦ θ x • P₁ (x, t)) B₃ volume :=
        (hP₁_1.norm.const_mul Mθ).mono'
          (hθ.continuous.aestronglyMeasurable.smul hP₁_m_t)
          (Eventually.of_forall fun x ↦ by rw [norm_smul]; gcongr; exact hMθ x)
      have hP₂_θ : IntegrableOn (fun x ↦ θ x • P₂ (x, t)) B₃ volume :=
        (hP₂_1.norm.const_mul Mθ).mono'
          (hθ.continuous.aestronglyMeasurable.smul hP₂_1.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by rw [norm_smul]; gcongr; exact hMθ x)
      have hwg1_3 :
          ∫ x in B₃, p₁ (x, t) • ∇ θ x = -∫ x in B₃, θ x • P₁ (x, t) := by
        have hL :
            ∫ x in B₃, p₁ (x, t) • ∇ θ x = ∫ x in B₂, p₁ (x, t) • ∇ θ x :=
          setIntegral_subset_eq_of_zero measurableSet_ball measurableSet_ball hB₃_sub₂
            fun x hx ↦ by
              have h0 : ∇ θ x = 0 :=
                TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (hθ_sub hm)
              simp [h0]
        have hR' : ∫ x in B₃, θ x • P₁ (x, t) = ∫ x in B₂, θ x • P₁ (x, t) :=
          setIntegral_subset_eq_of_zero measurableSet_ball measurableSet_ball hB₃_sub₂
            fun x hx ↦ by
              have h0 : θ x = 0 :=
                image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hθ_sub hm)
              simp [h0]
        rw [hL, hR']; exact hwg₁ θ hθ hθ_cs (hθ_sub.trans hB₃_sub₂)
      have hwg2_3 : ∫ x in B₃, h (x, t) • ∇ θ x = -∫ x in B₃, θ x • P₂ (x, t) :=
        slice_harmonic_weak_grad ha hharm hae hθ hθ_cs hθ_sub
      have hL_add : ∫ x in B₃, π (x, t) • ∇ θ x =
          (∫ x in B₃, p₁ (x, t) • ∇ θ x) + ∫ x in B₃, h (x, t) • ∇ θ x := by
        rw [← integral_add hp₁_g hh_g]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only [h]; rw [← add_smul, add_sub_cancel])
      have hR_add : ∫ x in B₃, θ x • P (x, t) =
          (∫ x in B₃, θ x • P₁ (x, t)) + ∫ x in B₃, θ x • P₂ (x, t) := by
        rw [← integral_add hP₁_θ hP₂_θ]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [P]; rw [smul_add])
      rw [hL_add, hR_add, hwg1_3, hwg2_3, neg_add]
    -- Quantitative slice bound.
    have hI_P₁_nn : 0 ≤ ∫ x in B₃, ‖P₁ (x, t)‖ ^ (9 / 8 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hI_P₂_nn : 0 ≤ ∫ x in B₃, ‖P₂ (x, t)‖ ^ (9 / 8 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hI_b_nn : 0 ≤ ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hI_p₁_nn : 0 ≤ ∫ x in B₂, |p₁ (x, t)| ^ (9 / 8 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hP₁_mono : (∫ x in B₃, ‖P₁ (x, t)‖ ^ (9 / 8 : ℝ)) ≤
        C₁ * ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ) :=
      (setIntegral_mono_set hP₁98
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Eventually.of_forall hB₃_sub₂)).trans hP₁bd
    have hP₁_43 : (∫ x in B₃, ‖P₁ (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) ≤
        C₁ ^ (4 / 3 : ℝ) * (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) := by
      calc (∫ x in B₃, ‖P₁ (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)
          ≤ (C₁ * ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) :=
            Real.rpow_le_rpow hI_P₁_nn hP₁_mono (by norm_num)
        _ = C₁ ^ (4 / 3 : ℝ) *
              (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) :=
            Real.mul_rpow hC₁_pos.le hI_b_nn
    have hP₂_int :
        (∫ x in B₃, ‖P₂ (x, t)‖ ^ (9 / 8 : ℝ)) ≤ V₃ * M_t ^ (9 / 8 : ℝ) := by
      have hconst : IntegrableOn (fun _ : Vec3 ↦ M_t ^ (9 / 8 : ℝ)) B₃ volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      have hle : ∀ᵐ x ∂μB₃, ‖P₂ (x, t)‖ ^ (9 / 8 : ℝ) ≤ M_t ^ (9 / 8 : ℝ) :=
        (ae_restrict_mem measurableSet_ball).mono fun x hx ↦
          Real.rpow_le_rpow (norm_nonneg _) (hP₂_pt x hx) (by norm_num)
      calc ∫ x in B₃, ‖P₂ (x, t)‖ ^ (9 / 8 : ℝ)
          ≤ ∫ _ in B₃, M_t ^ (9 / 8 : ℝ) := integral_mono_ae hP₂98 hconst hle
        _ = V₃ * M_t ^ (9 / 8 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul]
    have hP₂_43 : (∫ x in B₃, ‖P₂ (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) ≤
        K_H * (V₂ ^ (1 / 2 : ℝ) * (∫ x in B₂, |π (x, t)| ^ (3 / 2 : ℝ)) +
          V₂ ^ (1 / 6 : ℝ) * C₁ ^ (4 / 3 : ℝ) *
            (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) := by
      have hp₁_43 : (∫ x in B₂, |p₁ (x, t)| ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) ≤
          C₁ ^ (4 / 3 : ℝ) *
            (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) := by
        calc (∫ x in B₂, |p₁ (x, t)| ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)
            ≤ (C₁ * ∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) :=
              Real.rpow_le_rpow hI_p₁_nn hp₁bd (by norm_num)
          _ = C₁ ^ (4 / 3 : ℝ) *
                (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) :=
              Real.mul_rpow hC₁_pos.le hI_b_nn
      have hM_32 : M_t ^ (3 / 2 : ℝ) ≤ (C_H : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) *
          ((∫ x in B₂, |π (x, t)|) ^ (3 / 2 : ℝ) +
            (∫ x in B₂, |p₁ (x, t)|) ^ (3 / 2 : ℝ)) := by
        have ha_nn : 0 ≤ ∫ x in B₂, |π (x, t)| := integral_nonneg fun _ ↦ abs_nonneg _
        have hb_nn : 0 ≤ ∫ x in B₂, |p₁ (x, t)| := integral_nonneg fun _ ↦ abs_nonneg _
        dsimp only [M_t]
        rw [Real.mul_rpow C_H.coe_nonneg (add_nonneg ha_nn hb_nn)]
        calc (C_H : ℝ) ^ (3 / 2 : ℝ) *
              ((∫ x in B₂, |π (x, t)|) + ∫ x in B₂, |p₁ (x, t)|) ^ (3 / 2 : ℝ)
            ≤ (C_H : ℝ) ^ (3 / 2 : ℝ) * ((2 : ℝ) ^ (3 / 2 : ℝ) *
                ((∫ x in B₂, |π (x, t)|) ^ (3 / 2 : ℝ) +
                  (∫ x in B₂, |p₁ (x, t)|) ^ (3 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left (add_rpow_le_two_rpow ha_nn hb_nn (by norm_num))
                (Real.rpow_nonneg C_H.coe_nonneg _)
          _ = _ := by ring
      calc (∫ x in B₃, ‖P₂ (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)
          ≤ (V₃ * M_t ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) :=
            Real.rpow_le_rpow hI_P₂_nn hP₂_int (by norm_num)
        _ = V₃ ^ (4 / 3 : ℝ) * (M_t ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) :=
            Real.mul_rpow hV₃_nn (Real.rpow_nonneg hM_nn _)
        _ = V₃ ^ (4 / 3 : ℝ) * M_t ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_mul hM_nn]; norm_num
        _ ≤ V₃ ^ (4 / 3 : ℝ) * ((C_H : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) *
              ((∫ x in B₂, |π (x, t)|) ^ (3 / 2 : ℝ) +
                (∫ x in B₂, |p₁ (x, t)|) ^ (3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hM_32 (Real.rpow_nonneg hV₃_nn _)
        _ = K_H * ((∫ x in B₂, |π (x, t)|) ^ (3 / 2 : ℝ) +
              (∫ x in B₂, |p₁ (x, t)|) ^ (3 / 2 : ℝ)) := by dsimp only [K_H]; ring
        _ ≤ K_H * (V₂ ^ (1 / 2 : ℝ) * (∫ x in B₂, |π (x, t)| ^ (3 / 2 : ℝ)) +
              V₂ ^ (1 / 6 : ℝ) *
                (∫ x in B₂, |p₁ (x, t)| ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add hπ_hold hp₁_hold) hKH_nn
        _ ≤ K_H * (V₂ ^ (1 / 2 : ℝ) * (∫ x in B₂, |π (x, t)| ^ (3 / 2 : ℝ)) +
              V₂ ^ (1 / 6 : ℝ) * C₁ ^ (4 / 3 : ℝ) *
                (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hKH_nn
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hp₁_43 (Real.rpow_nonneg hV₂_nn _)
    have hP_int_le : (∫ x in B₃, ‖P (x, t)‖ ^ (9 / 8 : ℝ)) ≤
        (2 : ℝ) ^ (9 / 8 : ℝ) *
          ((∫ x in B₃, ‖P₁ (x, t)‖ ^ (9 / 8 : ℝ)) +
            ∫ x in B₃, ‖P₂ (x, t)‖ ^ (9 / 8 : ℝ)) := by
      refine (integral_mono hP98 ((hP₁98₃.add hP₂98).const_mul ((2 : ℝ) ^ (9 / 8 : ℝ)))
        hP_pt).trans_eq ?_
      rw [integral_const_mul]
      simp only [Pi.add_apply]
      rw [integral_add hP₁98₃ hP₂98]
    have hP_43 : (∫ x in B₃, ‖P (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) ≤
        K_b * (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) +
          K_π * ∫ x in B₂, |π (x, t)| ^ (3 / 2 : ℝ) := by
      have h2pow : ((2 : ℝ) ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (4 / 3 : ℝ) =
          (2 : ℝ) ^ (17 / 6 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
      calc (∫ x in B₃, ‖P (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)
          ≤ ((2 : ℝ) ^ (9 / 8 : ℝ) *
              ((∫ x in B₃, ‖P₁ (x, t)‖ ^ (9 / 8 : ℝ)) +
                ∫ x in B₃, ‖P₂ (x, t)‖ ^ (9 / 8 : ℝ))) ^ (4 / 3 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              hP_int_le (by norm_num)
        _ = ((2 : ℝ) ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) *
              ((∫ x in B₃, ‖P₁ (x, t)‖ ^ (9 / 8 : ℝ)) +
                ∫ x in B₃, ‖P₂ (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) :=
            Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (add_nonneg hI_P₁_nn hI_P₂_nn)
        _ ≤ ((2 : ℝ) ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) * ((2 : ℝ) ^ (4 / 3 : ℝ) *
              ((∫ x in B₃, ‖P₁ (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) +
                (∫ x in B₃, ‖P₂ (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (add_rpow_le_two_rpow hI_P₁_nn hI_P₂_nn (by norm_num))
              (Real.rpow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
        _ = (2 : ℝ) ^ (17 / 6 : ℝ) *
              ((∫ x in B₃, ‖P₁ (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) +
                (∫ x in B₃, ‖P₂ (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) := by
            rw [← mul_assoc, h2pow]
        _ ≤ (2 : ℝ) ^ (17 / 6 : ℝ) *
              (C₁ ^ (4 / 3 : ℝ) *
                  (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) +
                K_H * (V₂ ^ (1 / 2 : ℝ) * (∫ x in B₂, |π (x, t)| ^ (3 / 2 : ℝ)) +
                  V₂ ^ (1 / 6 : ℝ) * C₁ ^ (4 / 3 : ℝ) *
                    (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (add_le_add hP₁_43 hP₂_43)
              (Real.rpow_nonneg (by norm_num) _)
        _ = K_b * (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) +
              K_π * ∫ x in B₂, |π (x, t)| ^ (3 / 2 : ℝ) := by
            dsimp only [K_b, K_π]; ring
    exact ⟨hP98, hwg, hP_43⟩
  -- Integrate the mixed-norm bound over `Ioo t₁ t₂`.
  have hP_mix_meas : AEStronglyMeasurable
      (fun t ↦ (∫ x in B₃, ‖P (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) νI :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).comp_aestronglyMeasurable
      (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 9 / 8)).comp_aestronglyMeasurable
        (hprod₃ ▸ hP_m).norm).prod_swap.integral_prod_right')
  have hπ_prod : Integrable (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (μB₂.prod νI) :=
    hprod₂ ▸ hπ_int
  have hπ_t_int : Integrable (fun t ↦ ∫ x in B₂, |π (x, t)| ^ (3 / 2 : ℝ)) νI :=
    hπ_prod.integral_prod_right
  have hdom_int : Integrable
      (fun t ↦ K_b * (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) +
        K_π * ∫ x in B₂, |π (x, t)| ^ (3 / 2 : ℝ)) νI :=
    (hb_mix_int.const_mul K_b).add (hπ_t_int.const_mul K_π)
  have hP_mix_int : IntegrableOn
      (fun t ↦ (∫ x in B₃, ‖P (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) I volume :=
    hdom_int.mono' hP_mix_meas (hslice_all.mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
      exact ht.2.2)
  have hP_mix_bd :
      (∫ t in I, (∫ x in B₃, ‖P (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) ≤
        C_P * ((∫ t in I, (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) +
          ∫ z in B₂ ×ˢ I, |π z| ^ (3 / 2 : ℝ)) := by
    have hfub_π : ∫ t in I, ∫ x in B₂, |π (x, t)| ^ (3 / 2 : ℝ) =
        ∫ z in B₂ ×ˢ I, |π z| ^ (3 / 2 : ℝ) := by
      have := integral_prod_symm (fun z ↦ |π z| ^ (3 / 2 : ℝ)) hπ_prod
      rw [← hprod₂] at this
      exact this.symm
    have h1 := integral_mono_ae hP_mix_int hdom_int (hslice_all.mono fun _ ht ↦ ht.2.2)
    have hdom_eq : ∫ t in I,
        (K_b * (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) +
          K_π * ∫ x in B₂, |π (x, t)| ^ (3 / 2 : ℝ)) =
        K_b * (∫ t in I, (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) +
          K_π * ∫ z in B₂ ×ˢ I, |π z| ^ (3 / 2 : ℝ) := by
      rw [integral_add (hb_mix_int.const_mul K_b) (hπ_t_int.const_mul K_π),
        integral_const_mul, integral_const_mul, hfub_π]
    rw [hdom_eq] at h1
    have hIb_nn :
        0 ≤ ∫ t in I, (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
    have hIπ_nn : 0 ≤ ∫ z in B₂ ×ˢ I, |π z| ^ (3 / 2 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hKb_le : K_b ≤ C_P := by dsimp only [C_P]; linarith [le_max_left K_b K_π]
    have hKπ_le : K_π ≤ C_P := by dsimp only [C_P]; linarith [le_max_right K_b K_π]
    calc ∫ t in I, (∫ x in B₃, ‖P (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)
        ≤ K_b * (∫ t in I, (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) +
            K_π * ∫ z in B₂ ×ˢ I, |π z| ^ (3 / 2 : ℝ) := h1
      _ ≤ C_P * (∫ t in I, (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) +
            C_P * ∫ z in B₂ ×ˢ I, |π z| ^ (3 / 2 : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right hKb_le hIb_nn)
            (mul_le_mul_of_nonneg_right hKπ_le hIπ_nn)
      _ = C_P * ((∫ t in I, (∫ x in B₂, ‖b (x, t)‖ ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)) +
            ∫ z in B₂ ×ˢ I, |π z| ^ (3 / 2 : ℝ)) := by ring
  exact ⟨P, hP_m, hslice_all.mono fun _ ht ↦ ⟨ht.1, ht.2.1⟩, hP_mix_int, hP_mix_bd⟩

end IncompressibleNavierStokes

end
