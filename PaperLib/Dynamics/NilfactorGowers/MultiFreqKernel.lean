module

public import PaperLib.Dynamics.NilfactorGowers.MultiFreqLift
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Smooth Schwartz Bump Kernel and Scale-Uniform Riemann Sum

This module defines an explicit Schwartz cutoff `iwBump d r` equal to `1` on `symmCube d r` and
`0` outside `(-2r, 2r)^d` whose inverse Fourier kernel `iwKernel d r` satisfies an explicit
quadratic 1D decay bound `(1 + |y|)^2 * ‖iwKernel1D y‖ ≤ K`. It also provides the kernel
representation, regularity, and continuous multiplier factorization for `blockContFunc`, together
with a scale-uniform 1D Riemann sum bound for `(1 + |lam (v - y)|)^{-2}`.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators FourierTransform SchwartzMap Topology

namespace MeasureTheory.IonescuWainger

private noncomputable def rawIWBump1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def iwBump1DSchwartz : 𝓢(ℝ, ℂ) :=
  (rawIWBump1D.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp rawIWBump1D.contDiff)

private noncomputable def iwKernel1DSchwartz : 𝓢(ℝ, ℂ) :=
  𝓕⁻ iwBump1DSchwartz

public section

/-- Smooth 1D cutoff equal to `1` on `[-1/4, 1/4]` and `0` outside `(-1/2, 1/2)`. -/
noncomputable def iwBump1D (t : ℝ) : ℂ := iwBump1DSchwartz t

/-- Inverse Fourier transform of `iwBump1D`, a 1D Schwartz kernel with explicit quadratic decay. -/
noncomputable def iwKernel1D (x : ℝ) : ℂ := iwKernel1DSchwartz x

end

@[expose] public section

/-- Tensor-product cutoff on `ℝ^d` equal to `1` on `symmCube d r` and `0` outside `(-2r, 2r)^d`. -/
noncomputable def iwBump (d : ℕ) (r : ℝ) (ξ : Fin d → ℝ) : ℂ :=
  ∏ i : Fin d, iwBump1D (ξ i / (4 * r))

/-- Inverse Fourier kernel of `iwBump d r` on `ℝ^d`. -/
noncomputable def iwKernel (d : ℕ) (r : ℝ) (x : Fin d → ℝ) : ℂ :=
  ∏ i : Fin d, ((4 * r : ℝ) : ℂ) * iwKernel1D (4 * r * x i)

end

public section

lemma continuous_iwKernel1D : Continuous iwKernel1D :=
  iwKernel1DSchwartz.continuous

lemma integrable_iwKernel1D : Integrable iwKernel1D volume :=
  iwKernel1DSchwartz.integrable

lemma iwBump1D_eq_one {t : ℝ} (ht : |t| ≤ 1 / 4) : iwBump1D t = 1 := by
  change ((rawIWBump1D t : ℝ) : ℂ) = 1
  have hmem : t ∈ Metric.closedBall (0 : ℝ) rawIWBump1D.rIn := by
    simpa [Metric.mem_closedBall, Real.dist_eq, rawIWBump1D] using ht
  rw [rawIWBump1D.one_of_mem_closedBall hmem, Complex.ofReal_one]

@[simp]
lemma iwBump1D_zero : iwBump1D 0 = 1 :=
  iwBump1D_eq_one (by norm_num)

lemma iwBump1D_eq_zero {t : ℝ} (ht : 1 / 2 ≤ |t|) : iwBump1D t = 0 := by
  change ((rawIWBump1D t : ℝ) : ℂ) = 0
  have hnot : t ∉ Function.support rawIWBump1D := by
    rw [rawIWBump1D.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
    change ¬(|t| < 1 / 2); linarith
  rw [Function.notMem_support.mp hnot, Complex.ofReal_zero]

lemma norm_iwBump1D_le_one (t : ℝ) : ‖iwBump1D t‖ ≤ 1 := by
  change ‖((rawIWBump1D t : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg rawIWBump1D.nonneg]
  exact rawIWBump1D.le_one

lemma continuous_iwBump1D : Continuous iwBump1D :=
  iwBump1DSchwartz.continuous

lemma iwBump_eq_one {d : ℕ} {r : ℝ} (hr : 0 < r) {ξ : Fin d → ℝ}
    (hξ : ξ ∈ symmCube d r) : iwBump d r ξ = 1 := by
  unfold iwBump
  refine Finset.prod_eq_one fun i _ ↦ iwBump1D_eq_one ?_
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * r), div_le_iff₀ (by positivity)]
  have hi : |ξ i| ≤ r := abs_le.mpr (hξ i trivial)
  linarith

lemma iwBump_eq_zero {d : ℕ} {r : ℝ} (hr : 0 < r) {ξ : Fin d → ℝ}
    (hξ : ∃ i : Fin d, 2 * r ≤ |ξ i|) : iwBump d r ξ = 0 := by
  obtain ⟨i, hi⟩ := hξ
  unfold iwBump
  refine Finset.prod_eq_zero (Finset.mem_univ i) (iwBump1D_eq_zero ?_)
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * r), le_div_iff₀ (by positivity)]
  linarith

lemma norm_iwBump_le_one (d : ℕ) (r : ℝ) (ξ : Fin d → ℝ) : ‖iwBump d r ξ‖ ≤ 1 := by
  rw [iwBump, norm_prod]
  exact (Finset.prod_induction (fun i : Fin d ↦ ‖iwBump1D (ξ i / (4 * r))‖)
    (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
    (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩)
    ⟨zero_le_one, le_rfl⟩
    fun i _ ↦ ⟨norm_nonneg _, norm_iwBump1D_le_one _⟩).2

lemma continuous_iwBump (d : ℕ) (r : ℝ) : Continuous (iwBump d r) := by
  unfold iwBump
  have := continuous_iwBump1D
  fun_prop

lemma exists_iwKernel1D_decay :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ, (1 + |y|) ^ 2 * ‖iwKernel1D y‖ ≤ K := by
  let C0 : ℝ := SchwartzMap.seminorm ℝ 0 0 iwKernel1DSchwartz
  let C2 : ℝ := SchwartzMap.seminorm ℝ 2 0 iwKernel1DSchwartz
  have hC0 : 0 ≤ C0 := apply_nonneg _ _
  have hC2 : 0 ≤ C2 := apply_nonneg _ _
  refine ⟨2 * C0 + 2 * C2, by positivity, fun y ↦ ?_⟩
  have h0 : ‖iwKernel1D y‖ ≤ C0 := by
    simpa [iwKernel1D, C0] using SchwartzMap.le_seminorm ℝ 0 0 iwKernel1DSchwartz y
  have h2 : |y| ^ 2 * ‖iwKernel1D y‖ ≤ C2 := by
    simpa [iwKernel1D, C2, Real.norm_eq_abs] using
      SchwartzMap.le_seminorm ℝ 2 0 iwKernel1DSchwartz y
  have hsq : (1 + |y|) ^ 2 ≤ 2 + 2 * |y| ^ 2 := by nlinarith [sq_nonneg (1 - |y|)]
  calc (1 + |y|) ^ 2 * ‖iwKernel1D y‖
      ≤ (2 + 2 * |y| ^ 2) * ‖iwKernel1D y‖ :=
        mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
    _ = 2 * ‖iwKernel1D y‖ + 2 * (|y| ^ 2 * ‖iwKernel1D y‖) := by ring
    _ ≤ 2 * C0 + 2 * C2 := by linarith

private lemma fourier_iwKernel1D (ξ : ℝ) :
    ∫ x : ℝ, iwKernel1D x * Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
      iwBump1D ξ := by
  have hinv_s : (𝓕 iwKernel1DSchwartz : 𝓢(ℝ, ℂ)) = iwBump1DSchwartz :=
    FourierTransform.fourier_fourierInv_eq iwBump1DSchwartz
  have hinv := congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g ξ) hinv_s
  change (𝓕 (iwKernel1DSchwartz : ℝ → ℂ)) ξ = iwBump1D ξ at hinv
  rw [Real.fourier_eq'] at hinv
  convert hinv using 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [iwKernel1D, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [mul_comm]; congr 2; push_cast; ring

lemma fourier_scaled_iwKernel1D {lam : ℝ} (hlam : 0 < lam) (ξ : ℝ) :
    ∫ x : ℝ, ((lam : ℂ) * iwKernel1D (lam * x)) *
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) =
      iwBump1D (ξ / lam) := by
  have hsub := Measure.integral_comp_mul_left (fun u : ℝ ↦ iwKernel1D u *
    Complex.exp (-2 * Real.pi * Complex.I * (u : ℂ) * ((ξ / lam : ℝ) : ℂ))) lam
  rw [abs_of_pos (inv_pos.mpr hlam), fourier_iwKernel1D] at hsub
  have heq : (fun x : ℝ ↦ ((lam : ℂ) * iwKernel1D (lam * x)) *
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))) =
      fun x : ℝ ↦ (lam : ℂ) * (iwKernel1D (lam * x) *
        Complex.exp (-2 * Real.pi * Complex.I * ((lam * x : ℝ) : ℂ) * ((ξ / lam : ℝ) : ℂ))) := by
    ext x; rw [mul_assoc]; congr 2; push_cast; field_simp [hlam.ne']
  rw [heq, integral_const_mul, hsub, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hlam.ne', Complex.ofReal_one, one_mul]

lemma integrable_iwKernel (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (iwKernel d r) volume := by
  unfold iwKernel; rw [volume_pi]
  exact MeasureTheory.Integrable.fintype_prod fun _ ↦
    (integrable_iwKernel1D.comp_mul_left' (by positivity : (4 * r : ℝ) ≠ 0)).const_mul _

lemma contFourier_iwKernel (d : ℕ) {r : ℝ} (hr : 0 < r) (ξ : Fin d → ℝ) :
    contFourier (iwKernel d r) ξ = iwBump d r ξ := by
  change ∫ x : Fin d → ℝ, (∏ i : Fin d, ((4 * r : ℝ) : ℂ) * iwKernel1D (4 * r * x i)) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
    ∏ i : Fin d, iwBump1D (ξ i / (4 * r))
  have hprod : (fun x : Fin d → ℝ ↦
      (∏ i : Fin d, ((4 * r : ℝ) : ℂ) * iwKernel1D (4 * r * x i)) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
      fun x ↦ ∏ i : Fin d, (((4 * r : ℝ) : ℂ) * iwKernel1D (4 * r * x i)) *
        Complex.exp (-2 * Real.pi * Complex.I * (x i : ℂ) * (ξ i : ℂ)) := by
    ext x; rw [Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by congr 2; ring
  rw [hprod, MeasureTheory.integral_fintype_prod_volume_eq_prod (f := fun (i : Fin d) (t : ℝ) ↦
    ((4 * r : ℝ) : ℂ) * iwKernel1D (4 * r * t) *
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ i : ℂ)))]
  exact Finset.prod_congr rfl fun i _ ↦ fourier_scaled_iwKernel1D (by positivity) (ξ i)

lemma contFourierInv_iwBump_eq_kernel (d : ℕ) {r : ℝ} (hr : 0 < r) (x : Fin d → ℝ) :
    contFourierInv (iwBump d r) x = iwKernel d r x := by
  let F := iwKernel d r
  have hFc : Continuous F := by
    have := continuous_iwKernel1D; unfold F iwKernel; fun_prop
  have hFi : Integrable F volume := integrable_iwKernel d hr
  have hFhat : Integrable (contFourier F) volume := by
    rw [show contFourier F = iwBump d r from funext (contFourier_iwKernel d hr)]
    have hdom : Integrable (Set.indicator (symmCube d (2 * r)) fun _ : Fin d → ℝ ↦ (1 : ℝ))
        volume :=
      (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
        (integrableOn_const (volume_symmCube_ne_top d (2 * r)))
    refine hdom.mono' (continuous_iwBump d r).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ symmCube d (2 * r)
    · rw [Set.indicator_of_mem hξ]; exact norm_iwBump_le_one d r ξ
    · have hex : ∃ i, 2 * r ≤ |ξ i| := by
        by_contra hall; push Not at hall; exact hξ fun i _ ↦ abs_le.mp (hall i).le
      rw [Set.indicator_of_notMem hξ, iwBump_eq_zero hr hex, norm_zero]
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let FE : EuclideanSpace ℝ (Fin d) → ℂ := F ∘ e
  have hFEc : Continuous FE := hFc.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))
  have hFEi : Integrable FE volume := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hFi
  have hinner : ∀ u v : EuclideanSpace ℝ (Fin d), inner ℝ u v = ∑ i : Fin d, e u i * e v i :=
    fun u v ↦ by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [e, mul_comm]
  have hhat_eq : ∀ w : EuclideanSpace ℝ (Fin d), 𝓕 FE w = contFourier F (e w) := fun w ↦ by
    change 𝓕 FE w = ∫ y : Fin d → ℝ,
      F y * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (e w i : ℂ))
    rw [Real.fourier_eq', ← hmp.integral_comp' (g := fun y ↦ F y *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (e w i : ℂ)))]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [FE, Function.comp_apply]
    rw [smul_eq_mul, hinner u w, mul_comm (F (e u))]
    congr 2; push_cast; ring
  have hFEhat : Integrable (𝓕 FE) volume := by
    rw [show 𝓕 FE = (contFourier F) ∘ e from funext hhat_eq]
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hFhat
  have hinv : 𝓕⁻ (𝓕 FE) (e.symm x) = FE (e.symm x) :=
    hFEi.fourierInv_fourier_eq hFEhat hFEc.continuousAt
  have hinv_eq : 𝓕⁻ (𝓕 FE) (e.symm x) = contFourierInv (contFourier F) x := by
    change 𝓕⁻ (𝓕 FE) (e.symm x) = ∫ ξ : Fin d → ℝ,
      contFourier F ξ * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
    rw [Real.fourierInv_eq', ← hmp.integral_comp' (g := fun ξ ↦ contFourier F ξ *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [hhat_eq w, smul_eq_mul, hinner w (e.symm x), e.apply_symm_apply,
      mul_comm (contFourier F (e w))]
    congr 2; push_cast; simp_rw [mul_comm (x _ : ℂ)]; ring
  have hcf : contFourier F = iwBump d r := funext (contFourier_iwKernel d hr)
  rw [← hcf, ← hinv_eq, hinv]
  simp [FE, F]

/-- Kernel representation of `resContFunc` with `iwBump d R`. -/
lemma resContFunc_iwBump_eq_sum {d : ℕ} (ps : PrimeGrid) (S' : Finset ℕ)
    {R : ℝ} (hR : 0 < R) {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p) (x : Fin d → ℝ) :
    resContFunc ps S' (iwBump d R) f g₀ g x =
      ((ps.blockMod S' : ℂ) ^ d) * ∑ y ∈ hf.toFinset,
        Set.indicator {z | matchesBlock ps S' g₀ g z} f y *
          iwKernel d R (fun i ↦ x i - (y i : ℝ)) := by
  classical
  have hind_eq : (fun y ↦ if matchesBlock ps S' g₀ g y then f y else 0) =
      Set.indicator {z | matchesBlock ps S' g₀ g z} f := by
    funext y; simp [Set.indicator]
  change ((ps.blockMod S' : ℂ) ^ d) * ∫ ξ : Fin d → ℝ,
      iwBump d R ξ * discFourier (fun y ↦ if matchesBlock ps S' g₀ g y then f y else 0) ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) = _
  rw [hind_eq]
  congr 1
  have hsupp_sub : Function.support (Set.indicator {z | matchesBlock ps S' g₀ g z} f) ⊆
      (hf.toFinset : Set (Fin d → ℤ)) := fun y hy ↦ by
    rw [Finset.mem_coe, hf.mem_toFinset]
    intro h0; exact hy (by simp [Set.indicator, h0])
  have hdf : ∀ ξ : Fin d → ℝ,
      discFourier (Set.indicator {z | matchesBlock ps S' g₀ g z} f) ξ =
        ∑ y ∈ hf.toFinset, Set.indicator {z | matchesBlock ps S' g₀ g z} f y *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) :=
    fun ξ ↦ discFourier_eq_sum hsupp_sub ξ
  have hint_y : ∀ y ∈ hf.toFinset, Integrable (fun ξ : Fin d → ℝ ↦
      iwBump d R ξ * (Set.indicator {z | matchesBlock ps S' g₀ g z} f y *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) volume := by
    intro y _
    have hdom : Integrable (Set.indicator (symmCube d (2 * R)) fun _ : Fin d → ℝ ↦ ‖f y‖)
        volume :=
      (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
        (integrableOn_const (volume_symmCube_ne_top d (2 * R)))
    refine hdom.mono' (by have := continuous_iwBump d R; fun_prop) (ae_of_all _ fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ symmCube d (2 * R)
    · rw [Set.indicator_of_mem hξ, norm_mul, norm_mul, norm_mul]
      have hn1 : ‖Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))‖ =
          1 := by
        simpa [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul] using
          norm_exp_phase_sample (-2 * Real.pi) (fun i ↦ (y i : ℝ)) ξ
      have hn2 : ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ =
          1 := by
        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
          norm_exp_phase_sample (2 * Real.pi) x ξ
      rw [hn1, hn2, mul_one, mul_one]
      have hif : ‖Set.indicator {z | matchesBlock ps S' g₀ g z} f y‖ ≤ ‖f y‖ := by
        by_cases hm : matchesBlock ps S' g₀ g y
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, norm_zero]; exact norm_nonneg _
      calc ‖iwBump d R ξ‖ * ‖Set.indicator {z | matchesBlock ps S' g₀ g z} f y‖
          ≤ 1 * ‖f y‖ := mul_le_mul (norm_iwBump_le_one d R ξ) hif (norm_nonneg _) zero_le_one
        _ = ‖f y‖ := one_mul _
    · have hex : ∃ i, 2 * R ≤ |ξ i| := by
        by_contra hall; push Not at hall; exact hξ fun i _ ↦ abs_le.mp (hall i).le
      rw [Set.indicator_of_notMem hξ, iwBump_eq_zero hR hex]; simp
  have hint_eq : (∫ ξ : Fin d → ℝ, iwBump d R ξ *
        discFourier (Set.indicator {z | matchesBlock ps S' g₀ g z} f) ξ *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
      ∑ y ∈ hf.toFinset, ∫ ξ : Fin d → ℝ,
        iwBump d R ξ * (Set.indicator {z | matchesBlock ps S' g₀ g z} f y *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by
    rw [← integral_finsetSum _ hint_y]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [hdf ξ]
    let g_y : (Fin d → ℤ) → ℂ := fun y ↦ Set.indicator {z | matchesBlock ps S' g₀ g z} f y *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))
    let E : ℂ := Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
    change iwBump d R ξ * (∑ y ∈ hf.toFinset, g_y y) * E =
      ∑ y ∈ hf.toFinset, iwBump d R ξ * g_y y * E
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hint_eq]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have harg : (fun ξ : Fin d → ℝ ↦
      iwBump d R ξ * (Set.indicator {z | matchesBlock ps S' g₀ g z} f y *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
      fun ξ ↦ Set.indicator {z | matchesBlock ps S' g₀ g z} f y *
        (iwBump d R ξ * Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((x i - (y i : ℝ) : ℝ) : ℂ) * (ξ i : ℂ))) := by
    funext ξ
    have hexp :
        Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((x i - (y i : ℝ) : ℝ) : ℂ) * (ξ i : ℂ)) := by
      rw [← Complex.exp_add]; congr 1
      simp only [Complex.ofReal_sub, Complex.ofReal_intCast, sub_mul, Finset.sum_sub_distrib]
      ring
    calc iwBump d R ξ * (Set.indicator {z | matchesBlock ps S' g₀ g z} f y *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))
        = Set.indicator {z | matchesBlock ps S' g₀ g z} f y * (iwBump d R ξ *
            (Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) *
             Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))) := by
            ring
      _ = _ := by rw [hexp]
  rw [harg, integral_const_mul]
  change Set.indicator {z | matchesBlock ps S' g₀ g z} f y *
      contFourierInv (iwBump d R) (fun i ↦ x i - (y i : ℝ)) = _
  rw [contFourierInv_iwBump_eq_kernel d hR]

/-- Regularity and Fourier identity for `blockContFunc` with `iwBump d R`. -/
public theorem blockContFunc_iwBump_regularity {d : ℕ} (ps : PrimeGrid) (S : Finset ℕ)
    {R : ℝ} (hR : 0 < R) {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p) :
    Continuous (blockContFunc ps S (iwBump d R) f g₀ g) ∧
    Integrable (blockContFunc ps S (iwBump d R) f g₀ g) volume ∧
    Integrable (contFourier (blockContFunc ps S (iwBump d R) f g₀ g)) volume ∧
    ∀ ξ : Fin d → ℝ, contFourier (blockContFunc ps S (iwBump d R) f g₀ g) ξ =
      blockContSpec ps S (iwBump d R) f g₀ g ξ := by
  classical
  let coeff : Finset ℕ → (Fin d → ℤ) → ℂ := fun S' y ↦
    ((-1 : ℂ) ^ (S.card - S'.card)) * ((ps.blockMod S' : ℂ) ^ d) *
      (if matchesBlock ps S' g₀ g y then f y else 0)
  have hfun_eq : blockContFunc ps S (iwBump d R) f g₀ g = fun x ↦
      ∑ S' ∈ S.powerset, ∑ y ∈ hf.toFinset, coeff S' y *
        iwKernel d R (fun i ↦ x i - (y i : ℝ)) := by
    funext x
    change ∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) *
      resContFunc ps S' (iwBump d R) f g₀ g x = _
    refine Finset.sum_congr rfl fun S' _ ↦ ?_
    rw [resContFunc_iwBump_eq_sum ps S' hR hf g₀ g x, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hm : matchesBlock ps S' g₀ g y
    · rw [Set.indicator_of_mem hm]; dsimp only [coeff]; simp only [hm, ↓reduceIte]; ring
    · rw [Set.indicator_of_notMem hm]; dsimp only [coeff]; simp only [hm, ↓reduceIte]; ring
  have hKcont : Continuous (iwKernel d R) := by
    have := continuous_iwKernel1D; unfold iwKernel; fun_prop
  have hKint : Integrable (iwKernel d R) volume := integrable_iwKernel d hR
  have hcont : Continuous (blockContFunc ps S (iwBump d R) f g₀ g) := by
    rw [hfun_eq]; fun_prop
  have hint : Integrable (blockContFunc ps S (iwBump d R) f g₀ g) volume := by
    rw [hfun_eq]
    refine integrable_finsetSum _ fun S' _ ↦ integrable_finsetSum _ fun y _ ↦ ?_
    exact (hKint.comp_sub_right (fun i ↦ (y i : ℝ))).const_mul (coeff S' y)
  have hhat : ∀ ξ : Fin d → ℝ,
      contFourier (blockContFunc ps S (iwBump d R) f g₀ g) ξ =
        blockContSpec ps S (iwBump d R) f g₀ g ξ := by
    intro ξ
    rw [hfun_eq]
    change ∫ x : Fin d → ℝ,
        (∑ S' ∈ S.powerset, ∑ y ∈ hf.toFinset,
          coeff S' y * iwKernel d R (fun i ↦ x i - (y i : ℝ))) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) = _
    have hrew : (fun x : Fin d → ℝ ↦
        (∑ S' ∈ S.powerset, ∑ y ∈ hf.toFinset,
          coeff S' y * iwKernel d R (fun i ↦ x i - (y i : ℝ))) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) =
        fun x ↦ ∑ S' ∈ S.powerset, ∑ y ∈ hf.toFinset,
          coeff S' y * (iwKernel d R (fun i ↦ x i - (y i : ℝ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) := by
      funext x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S' _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    have hint_term : ∀ S' ∈ S.powerset, ∀ y ∈ hf.toFinset, Integrable (fun x : Fin d → ℝ ↦
        coeff S' y * (iwKernel d R (fun i ↦ x i - (y i : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))) volume := by
      intro S' _ y _
      refine ((hKint.comp_sub_right (fun i ↦ (y i : ℝ))).norm.const_mul ‖coeff S' y‖).mono'
        (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul (coeff S' y), norm_mul (iwKernel d R _)]
      have hn : ‖Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))‖ =
          1 := by
        simpa [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul] using
          norm_exp_phase_sample (-2 * Real.pi) x ξ
      rw [hn, mul_one]; exact le_rfl
    rw [hrew, integral_finsetSum _ fun S' hS' ↦
      integrable_finsetSum _ fun y hy ↦ hint_term S' hS' y hy]
    have hshift_eval : ∀ S' ∈ S.powerset, ∀ y ∈ hf.toFinset,
        (∫ x : Fin d → ℝ, coeff S' y * (iwKernel d R (fun i ↦ x i - (y i : ℝ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)))) =
          coeff S' y * Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) *
            iwBump d R ξ := by
      intro S' _ y _
      rw [integral_const_mul, ← integral_add_right_eq_self _ (fun i ↦ (y i : ℝ))]
      have harg : (fun x : Fin d → ℝ ↦
          iwKernel d R (fun i ↦ (x + fun j ↦ (y j : ℝ)) i - (y i : ℝ)) *
            Complex.exp (-2 * Real.pi * Complex.I *
              ∑ i : Fin d, ((x + fun j ↦ (y j : ℝ)) i : ℂ) * (ξ i : ℂ))) =
          fun x ↦
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) *
              (iwKernel d R x *
                Complex.exp (-2 * Real.pi * Complex.I *
                  ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ))) := by
        funext x
        have hsub : (fun i : Fin d ↦ (x + fun j ↦ (y j : ℝ)) i - (y i : ℝ)) = x := by
          funext i; simp
        rw [hsub]
        have hexp :
            Complex.exp (-2 * Real.pi * Complex.I *
              ∑ i : Fin d, ((x + fun j ↦ (y j : ℝ)) i : ℂ) * (ξ i : ℂ)) =
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (x i : ℂ) * (ξ i : ℂ)) := by
          rw [← Complex.exp_add]; congr 1
          simp only [Pi.add_apply, Complex.ofReal_add, Complex.ofReal_intCast, add_mul,
            Finset.sum_add_distrib]
          ring
        rw [hexp]; ring
      rw [harg, integral_const_mul]
      change coeff S' y *
          (Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, (y i : ℂ) * (ξ i : ℂ)) *
            contFourier (iwKernel d R) ξ) = _
      rw [contFourier_iwKernel d hR ξ]; ring
    change _ =
      iwBump d R ξ * ∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) *
        ((ps.blockMod S' : ℂ) ^ d) *
          discFourier (fun y ↦ if matchesBlock ps S' g₀ g y then f y else 0) ξ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' hS' ↦ ?_
    rw [integral_finsetSum _ fun y hy ↦ hint_term S' hS' y hy,
      Finset.sum_congr rfl fun y hy ↦ hshift_eval S' hS' y hy]
    have hsupp_sub : Function.support (fun y ↦ if matchesBlock ps S' g₀ g y then f y else 0) ⊆
        (hf.toFinset : Set (Fin d → ℤ)) := fun y hy ↦ by
      rw [Finset.mem_coe, hf.mem_toFinset]
      intro h0; exact hy (by simp [h0])
    rw [discFourier_eq_sum hsupp_sub, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [coeff]; ring
  have hhat_int : Integrable (contFourier (blockContFunc ps S (iwBump d R) f g₀ g)) volume := by
    rw [show contFourier (blockContFunc ps S (iwBump d R) f g₀ g) =
      blockContSpec ps S (iwBump d R) f g₀ g from funext hhat]
    obtain ⟨hm, ⟨C, hC⟩, hsupp⟩ := blockContSpec_meas_bdd_supp ps S
      (continuous_iwBump d R).aestronglyMeasurable (norm_iwBump_le_one d R)
      (fun ξ hξ ↦ iwBump_eq_zero hR hξ) hf g₀ g
    have hdom : Integrable (Set.indicator (symmCube d (2 * R)) fun _ : Fin d → ℝ ↦ max C 0)
        volume :=
      (integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
        (integrableOn_const (volume_symmCube_ne_top d (2 * R)))
    refine hdom.mono' hm (ae_of_all _ fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ symmCube d (2 * R)
    · rw [Set.indicator_of_mem hξ]; exact (hC ξ).trans (le_max_left _ _)
    · have hex : ∃ i, 2 * R ≤ |ξ i| := by
        by_contra hall; push Not at hall; exact hξ fun i _ ↦ abs_le.mp (hall i).le
      rw [Set.indicator_of_notMem hξ, hsupp ξ hex, norm_zero]
  exact ⟨hcont, hint, hhat_int, hhat⟩

/-- Exact continuous-multiplier factorization through `iwBump d R`. -/
public theorem blockContFunc_eq_contMult_iwBump {d : ℕ} (ps : PrimeGrid) (S : Finset ℕ)
    {m : (Fin d → ℝ) → ℂ} {R B : ℝ} (hR : 0 < R)
    (hm_meas : AEStronglyMeasurable m volume) (hm_bdd : ∀ ξ, ‖m ξ‖ ≤ B)
    (hm_supp : ∀ ξ, (∃ i : Fin d, R ≤ |ξ i|) → m ξ = 0)
    {f : (Fin d → ℤ) → ℂ} (hf : (Function.support f).Finite)
    (g₀ : BaseRes d ps) (g : ∀ p, PrimeRes d ps p) :
    ∀ x : Fin d → ℝ,
      blockContFunc ps S m f g₀ g x =
        contMult m (blockContFunc ps S (iwBump d R) f g₀ g) x := by
  intro x
  have hhat := (blockContFunc_iwBump_regularity ps S hR hf g₀ g).2.2.2
  rw [blockContFunc_eq_contFourierInv ps S hR hm_meas hm_bdd hm_supp hf g₀ g x]
  change contFourierInv (blockContSpec ps S m f g₀ g) x =
    contFourierInv (fun ξ ↦ m ξ * contFourier (blockContFunc ps S (iwBump d R) f g₀ g) ξ) x
  congr 1
  funext ξ
  rw [hhat ξ]
  classical
  change m ξ * (∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) *
      ((ps.blockMod S' : ℂ) ^ d) *
        discFourier (fun y ↦ if matchesBlock ps S' g₀ g y then f y else 0) ξ) =
    m ξ * (iwBump d R ξ * ∑ S' ∈ S.powerset, ((-1 : ℂ) ^ (S.card - S'.card)) *
      ((ps.blockMod S' : ℂ) ^ d) *
        discFourier (fun y ↦ if matchesBlock ps S' g₀ g y then f y else 0) ξ)
  by_cases hξ : ∀ i : Fin d, |ξ i| ≤ R
  · rw [iwBump_eq_one hR fun i _ ↦ abs_le.mp (hξ i), one_mul]
  · push Not at hξ
    obtain ⟨i, hi⟩ := hξ
    rw [hm_supp ξ ⟨i, hi.le⟩, zero_mul, zero_mul]

/-- Scale-uniform Riemann sum bound `∑_{v ∈ ℤ} lam / (1 + |lam (v - y)|)^2 ≤ 8`
for `0 < lam ≤ 1`. -/
lemma tsum_inv_one_add_abs_sq_real {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (y : ℝ) :
    Summable (fun v : ℤ ↦ lam / (1 + |lam * ((v : ℝ) - y)|) ^ 2) ∧
    ∑' v : ℤ, lam / (1 + |lam * ((v : ℝ) - y)|) ^ 2 ≤ 8 := by
  have hcell : ∀ v : ℤ,
      ENNReal.ofReal (lam / (1 + |lam * ((v : ℝ) - y)|) ^ 2) ≤
        4 * ∫⁻ u in Set.Ico (v : ℝ) ((v : ℝ) + 1),
          ENNReal.ofReal (lam / (1 + |lam * (u - y)|) ^ 2) := fun v ↦ by
    have hpt : ∀ u ∈ Set.Ico (v : ℝ) ((v : ℝ) + 1),
        ENNReal.ofReal (lam / (1 + |lam * ((v : ℝ) - y)|) ^ 2) ≤
          4 * ENNReal.ofReal (lam / (1 + |lam * (u - y)|) ^ 2) := fun u hu ↦ by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have htri : |lam * (u - y)| ≤ |lam * ((v : ℝ) - y)| + 1 := by
        have hdiff : |lam * (u - y) - lam * ((v : ℝ) - y)| = lam * (u - (v : ℝ)) := by
          rw [show lam * (u - y) - lam * ((v : ℝ) - y) = lam * (u - (v : ℝ)) by ring,
            abs_of_nonneg (mul_nonneg h0.le (sub_nonneg.mpr hu.1))]
        have hstep : |lam * (u - y)| ≤
            |lam * ((v : ℝ) - y)| + |lam * (u - y) - lam * ((v : ℝ) - y)| := by
          simpa [add_sub_cancel] using
            abs_add_le (lam * ((v : ℝ) - y)) (lam * (u - y) - lam * ((v : ℝ) - y))
        have hle1 : lam * (u - (v : ℝ)) ≤ 1 := by nlinarith [hu.1, hu.2]
        linarith
      have h12 : 1 + |lam * (u - y)| ≤ 2 * (1 + |lam * ((v : ℝ) - y)|) := by
        linarith [abs_nonneg (lam * ((v : ℝ) - y))]
      have hsq : (1 + |lam * (u - y)|) ^ 2 ≤ 4 * (1 + |lam * ((v : ℝ) - y)|) ^ 2 := by
        nlinarith [abs_nonneg (lam * (u - y)), abs_nonneg (lam * ((v : ℝ) - y))]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hvol : volume (Set.Ico (v : ℝ) ((v : ℝ) + 1)) = 1 := by
      rw [Real.volume_Ico]; norm_num
    calc ENNReal.ofReal (lam / (1 + |lam * ((v : ℝ) - y)|) ^ 2)
        = ∫⁻ _u in Set.Ico (v : ℝ) ((v : ℝ) + 1),
            ENNReal.ofReal (lam / (1 + |lam * ((v : ℝ) - y)|) ^ 2) := by
          rw [setLIntegral_const, hvol, mul_one]
      _ ≤ ∫⁻ u in Set.Ico (v : ℝ) ((v : ℝ) + 1),
            4 * ENNReal.ofReal (lam / (1 + |lam * (u - y)|) ^ 2) :=
          setLIntegral_mono' measurableSet_Ico hpt
      _ = 4 * ∫⁻ u in Set.Ico (v : ℝ) ((v : ℝ) + 1),
            ENNReal.ofReal (lam / (1 + |lam * (u - y)|) ^ 2) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (by fun_prop))
  have hdisj : Pairwise fun v₁ v₂ : ℤ ↦
      Disjoint (Set.Ico (v₁ : ℝ) ((v₁ : ℝ) + 1))
        (Set.Ico (v₂ : ℝ) ((v₂ : ℝ) + 1)) := by
    intro v₁ v₂ hne
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    have h1 : v₁ ≤ ⌊x⌋ := Int.le_floor.mpr hx₁.1
    have h2 : ⌊x⌋ < v₁ + 1 := Int.floor_lt.mpr (by exact_mod_cast hx₁.2)
    have h3 : v₂ ≤ ⌊x⌋ := Int.le_floor.mpr hx₂.1
    have h4 : ⌊x⌋ < v₂ + 1 := Int.floor_lt.mpr (by exact_mod_cast hx₂.2)
    omega
  have hunion : (⋃ v : ℤ, Set.Ico (v : ℝ) ((v : ℝ) + 1)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
    exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  have hint_all : ∫⁻ t : ℝ, ENNReal.ofReal (1 / (1 + |t|) ^ 2) = 2 := by
    have hd : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ -(1 + s)⁻¹) (1 / (1 + t) ^ 2) t := fun t ht ↦ by
      have hpos : (1 + t : ℝ) ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      exact (h1.inv hpos).neg.congr_deriv (by simp [div_eq_mul_inv])
    have hlim : Tendsto (fun s : ℝ ↦ -(1 + s)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun s : ℝ ↦ 1 + s) atTop atTop :=
        tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id
      simpa using (tendsto_inv_atTop_zero.comp h1).neg
    have hint_pos := integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ ↦ by positivity) hlim
    have hval_pos := integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ ↦ by positivity) hlim
    have hpos_l : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / (1 + t) ^ 2) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_pos (ae_of_all _ fun _ ↦ by positivity),
        hval_pos]; norm_num
    have hneg_l : ∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal (1 / (1 + |t|) ^ 2) = 1 := by
      rw [← lintegral_indicator measurableSet_Iic, ← lintegral_neg_eq_self]
      have heq : (fun t : ℝ ↦ Set.indicator (Set.Iic (0 : ℝ))
          (fun u ↦ ENNReal.ofReal (1 / (1 + |u|) ^ 2)) (-t)) =
          Set.indicator (Set.Ici (0 : ℝ)) (fun u ↦ ENNReal.ofReal (1 / (1 + u) ^ 2)) := by
        ext t; by_cases ht : 0 ≤ t
        · simp [Set.indicator, ht, abs_of_nonneg ht]
        · simp [Set.indicator, ht, show ¬ (-t ≤ 0) by linarith]
      rw [heq, lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm, hpos_l]
    rw [← lintegral_add_compl _ measurableSet_Iic, Set.compl_Iic, hneg_l,
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [abs_of_pos ht], hpos_l]
    norm_num
  have hchg : ∫⁻ u : ℝ, ENNReal.ofReal (lam / (1 + |lam * (u - y)|) ^ 2) = 2 := by
    rw [← lintegral_add_right_eq_self (fun u : ℝ ↦
      ENNReal.ofReal (lam / (1 + |lam * (u - y)|) ^ 2)) y]
    simp_rw [add_sub_cancel_right, div_eq_mul_inv, ENNReal.ofReal_mul h0.le]
    have hm0 : Measurable fun t : ℝ ↦ ENNReal.ofReal ((1 + |t|) ^ 2)⁻¹ :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    have hmap : ∫⁻ u : ℝ, ENNReal.ofReal ((1 + |lam * u|) ^ 2)⁻¹ =
        ENNReal.ofReal lam⁻¹ * ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 2)⁻¹ := by
      have := lintegral_map hm0 (measurable_const_mul lam) (μ := (volume : Measure ℝ))
      rw [Real.map_volume_mul_left h0.ne', lintegral_smul_measure, smul_eq_mul,
        abs_of_pos (inv_pos.mpr h0)] at this
      exact this.symm
    have hint_all' : ∫⁻ t : ℝ, ENNReal.ofReal ((1 + |t|) ^ 2)⁻¹ = 2 := by
      simpa only [one_div] using hint_all
    have hm1 : Measurable fun x : ℝ ↦ ENNReal.ofReal ((1 + |lam * x|) ^ 2)⁻¹ :=
      hm0.comp (measurable_const_mul lam)
    rw [lintegral_const_mul _ hm1, hmap, ← mul_assoc,
      ← ENNReal.ofReal_mul h0.le, mul_inv_cancel₀ h0.ne', ENNReal.ofReal_one, one_mul, hint_all']
  have htsum_enn :
      ∑' v : ℤ, ENNReal.ofReal (lam / (1 + |lam * ((v : ℝ) - y)|) ^ 2) ≤ 8 := by
    calc ∑' v : ℤ, ENNReal.ofReal (lam / (1 + |lam * ((v : ℝ) - y)|) ^ 2)
        ≤ 4 * ∑' v : ℤ, ∫⁻ u in Set.Ico (v : ℝ) ((v : ℝ) + 1),
            ENNReal.ofReal (lam / (1 + |lam * (u - y)|) ^ 2) :=
          (tsum_le_tsum hcell).trans_eq ENNReal.tsum_mul_left
      _ = 4 * ∫⁻ u : ℝ, ENNReal.ofReal (lam / (1 + |lam * (u - y)|) ^ 2) := by
          rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj, hunion,
            Measure.restrict_univ]
      _ = 8 := by rw [hchg]; norm_num
  have hsumm : Summable fun v : ℤ ↦ lam / (1 + |lam * ((v : ℝ) - y)|) ^ 2 := by
    have hto := ENNReal.summable_toReal (ne_top_of_le_ne_top (by norm_num) htsum_enn)
    exact hto.congr fun v ↦ ENNReal.toReal_ofReal (by positivity)
  refine ⟨hsumm, ?_⟩
  have hle : ENNReal.ofReal (∑' v : ℤ, lam / (1 + |lam * ((v : ℝ) - y)|) ^ 2) ≤
      ENNReal.ofReal (8 : ℝ) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]
    simpa using htsum_enn
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 8)).mp hle

end

end MeasureTheory.IonescuWainger
