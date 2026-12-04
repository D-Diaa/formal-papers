module

public import PaperLib.Analysis.PDE.PeriodicNavierStokes2D.Convection
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# 2D Periodic Navier--Stokes Solutions, Lions--Magenes Identities, Uniqueness, and A Priori Bounds

Strong `H¹` and weak `L²` solution predicates for the two-dimensional incompressible periodic
Navier--Stokes equations on `Ω = ∏_{j=0}^1 (0, L_j)`, Fourier-space Lions--Magenes energy and
enstrophy identities, `L²` error-energy balance, Ladyzhenskaya--Grönwall stability and uniqueness,
and exponential-decay / time-averaged a priori bounds. All results use standard Lean axioms.
-/

public section
noncomputable section
open Complex Filter MeasureTheory Set Topology PaperLib.PeriodicBox
open PeriodicBox hiding mul mul_comm mul_assoc add_mul mul_add sub_mul mul_sub smul_mul mul_smul
  zero_mul mul_zero
open scoped ENNReal InnerProductSpace
namespace PeriodicNavierStokes2D

/-! ### 1. Private Spectral, Measure-Theoretic, and Duality Helpers -/
section Helpers
variable {L : Fin 2 → ℝ}
private abbrev incl01 : PeriodicVecField2D L 1 →L[ℂ] PeriodicVecField2D L 0 :=
  inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1)
private abbrev inclM10 : PeriodicVecField2D L 0 →L[ℂ] PeriodicVecField2D L (-1) :=
  inclusionVec2D (by norm_num : (-1 : ℝ) ≤ 0)
private abbrev lap0CLM2D (L : Fin 2 → ℝ) : PeriodicVecField2D L 2 →L[ℂ] PeriodicVecField2D L 0 :=
  (vecNegLaplacian2D L 0).comp (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 2))
private abbrev lapM1CLM2D (L : Fin 2 → ℝ) :
    PeriodicVecField2D L 1 →L[ℂ] PeriodicVecField2D L (-1) :=
  (vecNegLaplacian2D L (-1)).comp (inclusionVec2D (by norm_num : (-1 : ℝ) + 2 ≤ 1))
private lemma norm_lap0CLM2D_le (v : PeriodicVecField2D L 2) : ‖lap0CLM2D L v‖ ≤ ‖v‖ :=
  (norm_vecNegLaplacian2D_le L 0 _).trans (norm_inclusionVec2D_le _ v)
private lemma young_sq {a b c : ℝ} (hc : 0 < c) : 2 * (a * b) ≤ c * a ^ 2 + b ^ 2 / c := by
  have : 0 ≤ (c * a - b) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
  have : (c * a - b) ^ 2 / c = c * a ^ 2 - 2 * (a * b) + b ^ 2 / c := by field_simp [hc.ne']; ring
  linarith
private lemma re_inner_comm {s : ℝ} (a b : PeriodicVecField2D L s) :
    (⟪a, b⟫_ℂ).re = (⟪b, a⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
private lemma sq3_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
private def vecCoeffCLM2D (L : Fin 2 → ℝ) (s : ℝ) (i : Fin 2) (k : Fin 2 → ℤ) :
    PeriodicVecField2D L s →L[ℂ] ℂ :=
  (coeffCLM L s k).comp (PiLp.proj 2 (fun _ : Fin 2 ↦ PeriodicBoxSobolev L s) i)
private lemma ii_of_icc {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {T s t : ℝ}
    (hg : IntegrableOn g (Icc 0 T) volume) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    IntervalIntegrable g volume s t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hst).2 (hg.mono_set (Icc_subset_Icc hs.1 ht.2))
private lemma int_of_sq {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {a b : ℝ}
    (hm : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hi : IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Icc a b) volume) : IntegrableOn g (Icc a b) volume :=
  ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).add hi).mono' hm
    (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖g t‖ - 1)])
private lemma int_sq_sub {E : Type*} [NormedAddCommGroup E] {a b : ℝ → E} {S : Set ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict S))
    (hai : IntegrableOn (fun t ↦ ‖a t‖ ^ 2) S volume)
    (hb : AEStronglyMeasurable b (volume.restrict S))
    (hbi : IntegrableOn (fun t ↦ ‖b t‖ ^ 2) S volume) :
    IntegrableOn (fun t ↦ ‖a t - b t‖ ^ 2) S volume :=
  ((hai.const_mul 2).add (hbi.const_mul 2)).mono' ((ha.sub hb).norm.pow 2) <|
    Eventually.of_forall fun t ↦ by
      simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a t) (b t)) 2
      nlinarith [sq_nonneg (‖a t‖ - ‖b t‖)]
private lemma int_mul_cont {k u : ℝ → ℝ} {a b : ℝ} (hk : IntegrableOn k (Icc a b) volume)
    (hu : ContinuousOn u (Icc a b)) : IntegrableOn (fun s ↦ k s * u s) (Icc a b) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hk.norm.mul_const (max M 0)).mono'
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc))
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _))
private lemma re_inner_le_mul {s : ℝ} (a b : PeriodicVecField2D L s) :
    |(⟪a, b⟫_ℂ).re| ≤ ‖a‖ * ‖b‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
private lemma int_re_inner {s' : ℝ} {S : Set ℝ} {a b : ℝ → PeriodicVecField2D L s'}
    (ha : AEStronglyMeasurable a (volume.restrict S))
    (hai : IntegrableOn (fun τ ↦ ‖a τ‖ ^ 2) S volume)
    (hb : AEStronglyMeasurable b (volume.restrict S))
    (hbi : IntegrableOn (fun τ ↦ ‖b τ‖ ^ 2) S volume) :
    IntegrableOn (fun τ ↦ (⟪a τ, b τ⟫_ℂ).re) S volume :=
  (hai.add hbi).mono'
    ((Complex.reCLM.continuous.comp continuous_inner).comp_aestronglyMeasurable (ha.prodMk hb))
    (Eventually.of_forall fun τ ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs]
      nlinarith [re_inner_le_mul (a τ) (b τ), sq_nonneg (‖a τ‖ - ‖b τ‖)])
private lemma aem_sq_le {r s : ℝ} (M : PeriodicVecField2D L r →L[ℂ] PeriodicVecField2D L s)
    (hM : ∀ x, ‖M x‖ ≤ ‖x‖) {u : ℝ → PeriodicVecField2D L r} {S : Set ℝ}
    (hm : AEStronglyMeasurable u (volume.restrict S))
    (hi : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) S volume) :
    AEStronglyMeasurable (fun t ↦ M (u t)) (volume.restrict S) ∧
    IntegrableOn (fun t ↦ ‖M (u t)‖ ^ 2) S volume :=
  ⟨M.continuous.comp_aestronglyMeasurable hm, hi.mono'
    ((M.continuous.comp_aestronglyMeasurable hm).norm.pow 2) (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hM _) 2)⟩
private lemma int_vecGradNormSq2D {S : Set ℝ} {w : ℝ → PeriodicVecField2D L 1}
    (hm : AEStronglyMeasurable w (volume.restrict S))
    (hi : IntegrableOn (fun t ↦ ‖w t‖ ^ 2) S volume) :
    IntegrableOn (fun t ↦ vecGradNormSq2D (w t)) S volume := by
  have hcg : Continuous (vecGradNormSq2D (L := L)) :=
    (show (vecGradNormSq2D (L := L)) = fun u ↦ ‖u‖ ^ 2 - ‖incl01 u‖ ^ 2 from
      funext fun u ↦ by linarith [norm_sq_h1_eq_l2_add_grad u]) ▸
    (continuous_norm.pow 2).sub ((incl01.continuous.norm).pow 2)
  exact hi.mono' (hcg.comp_aestronglyMeasurable hm) (Eventually.of_forall fun τ ↦ by
    rw [Real.norm_of_nonneg (vecGradNormSq2D_nonneg _)]
    linarith [norm_sq_h1_eq_l2_add_grad (w τ), sq_nonneg ‖incl01 (w τ)‖])
private lemma subinterval_of_zero_int {T : ℝ} (hT : 0 ≤ T) {F G H : ℝ → ℝ}
    (hG : IntegrableOn G (Icc 0 T) volume)
    (hF : ∀ t ∈ Icc 0 T, F t = F 0 + 2 * ∫ τ in (0 : ℝ)..t, G τ)
    (hae : ∀ᵐ τ ∂volume.restrict (Icc 0 T), G τ = H τ) :
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → F t = F s + 2 * ∫ τ in s..t, H τ := by
  intro s hs t ht hst
  have hsp := intervalIntegral.integral_add_adjacent_intervals
    (ii_of_icc hG (left_mem_Icc.2 hT) hs hs.1) (ii_of_icc hG hs ht hst)
  have hcg : ∫ τ in s..t, G τ = ∫ τ in s..t, H τ := intervalIntegral.integral_congr_ae <| by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hae] with τ hτ hmem
    rw [uIoc_of_le hst] at hmem; exact hτ ⟨hs.1.trans hmem.1.le, hmem.2.trans ht.2⟩
  linarith [hF t ht, hF s hs]
private lemma dualPairH1_summable (f : PeriodicVecField2D L (-1)) (w : PeriodicVecField2D L 1) :
    Summable fun k : Fin 2 → ℤ ↦ (boxVol L : ℂ) *
      (starRingEnd ℂ ((f 0).coeff k) * (w 0).coeff k +
        starRingEnd ℂ ((f 1).coeff k) * (w 1).coeff k) := by
  refine Summable.of_norm <| (((hasSum_vec2D_norm_sq f).summable.add
    (hasSum_vec2D_norm_sq w).summable).div_const 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun k ↦ ?_
  have hp : 0 < 1 + freqSq L k := by linarith [freqSq_nonneg L k]
  have hy (x y : ℝ) : x * y ≤ ((1 + freqSq L k) ^ (-1 : ℝ) * x ^ 2 +
      (1 + freqSq L k) ^ (1 : ℝ) * y ^ 2) / 2 := by
    have h := young_sq (a := x) (b := y) (Real.rpow_pos_of_pos hp (-1 : ℝ))
    rw [div_eq_mul_inv, ← Real.rpow_neg hp.le] at h; rw [Real.rpow_one]; norm_num at h; linarith
  have htri : ‖(boxVol L : ℂ) * (starRingEnd ℂ ((f 0).coeff k) * (w 0).coeff k +
      starRingEnd ℂ ((f 1).coeff k) * (w 1).coeff k)‖ ≤
      boxVol L * (‖(f 0).coeff k‖ * ‖(w 0).coeff k‖ + ‖(f 1).coeff k‖ * ‖(w 1).coeff k‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (boxVol_pos L).le]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by
      simp only [norm_mul, Complex.norm_conj, le_refl])) (boxVol_pos L).le
  exact htri.trans ((mul_le_mul_of_nonneg_left (add_le_add (hy _ _) (hy _ _))
    (boxVol_pos L).le).trans_eq (by ring))
private lemma dualPairH1_add_left (f₁ f₂ : PeriodicVecField2D L (-1))
    (w : PeriodicVecField2D L 1) :
    dualPairH1 (f₁ + f₂) w = dualPairH1 f₁ w + dualPairH1 f₂ w := by
  simp only [dualPairH1_def]
  rw [← (dualPairH1_summable f₁ w).tsum_add (dualPairH1_summable f₂ w)]
  exact tsum_congr fun k ↦ by simp only [PiLp.add_apply, add_coeff, map_add]; ring
private lemma dualPairH1_smul_left (c : ℂ) (f : PeriodicVecField2D L (-1))
    (w : PeriodicVecField2D L 1) :
    dualPairH1 (c • f) w = starRingEnd ℂ c * dualPairH1 f w := by
  simp only [dualPairH1_def, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by simp only [PiLp.smul_apply, smul_coeff, map_mul]; ring
private lemma dualPairH1_sub_left (f₁ f₂ : PeriodicVecField2D L (-1))
    (w : PeriodicVecField2D L 1) :
    dualPairH1 (f₁ - f₂) w = dualPairH1 f₁ w - dualPairH1 f₂ w := by
  rw [sub_eq_add_neg, dualPairH1_add_left, ← neg_one_smul ℂ f₂, dualPairH1_smul_left]
  simp [sub_eq_add_neg]
private lemma continuous_dualPairH1 (L : Fin 2 → ℝ) :
    Continuous (fun p : PeriodicVecField2D L (-1) × PeriodicVecField2D L 1 ↦
      dualPairH1 p.1 p.2) :=
  IsBoundedBilinearMap.continuous (𝕜 := ℝ)
    { add_left := dualPairH1_add_left
      smul_left := fun r f w ↦ by
        rw [show r • f = (r : ℂ) • f from rfl, dualPairH1_smul_left, Complex.conj_ofReal]; rfl
      add_right := fun f w₁ w₂ ↦ by
        simp only [dualPairH1_def]
        rw [← (dualPairH1_summable f w₁).tsum_add (dualPairH1_summable f w₂)]
        exact tsum_congr fun k ↦ by simp only [PiLp.add_apply, add_coeff]; ring
      smul_right := fun r f w ↦ by
        rw [Complex.real_smul, dualPairH1_def, dualPairH1_def, ← tsum_mul_left]
        exact tsum_congr fun k ↦ by simp only [PiLp.smul_apply, real_smul_coeff]; ring
      bound := ⟨1, zero_lt_one, fun f w ↦ by rw [one_mul]; exact norm_dualPairH1_le f w⟩ }
private lemma int_dualPair {S : Set ℝ} {g : ℝ → PeriodicVecField2D L (-1)}
    {w : ℝ → PeriodicVecField2D L 1} (hg : AEStronglyMeasurable g (volume.restrict S))
    (hgi : IntegrableOn (fun τ ↦ ‖g τ‖ ^ 2) S volume)
    (hw : AEStronglyMeasurable w (volume.restrict S))
    (hwi : IntegrableOn (fun τ ↦ ‖w τ‖ ^ 2) S volume) :
    IntegrableOn (fun τ ↦ (dualPairH1 (g τ) (w τ)).re) S volume :=
  (hgi.add hwi).mono'
    ((Complex.reCLM.continuous.comp (continuous_dualPairH1 L)).comp_aestronglyMeasurable
      (hg.prodMk hw)) (Eventually.of_forall fun τ ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        have := (Complex.abs_re_le_norm _).trans (norm_dualPairH1_le (g τ) (w τ))
        nlinarith [sq_nonneg (‖g τ‖ - ‖w τ‖)])
private def reDualPairCLM2D (φ : PeriodicVecField2D L 1) : PeriodicVecField2D L (-1) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (dualPairH1 g φ).re
      map_add' := fun g₁ g₂ ↦ by rw [dualPairH1_add_left, Complex.add_re]
      map_smul' := fun r g ↦ by
        rw [show r • g = (r : ℂ) • g from rfl, dualPairH1_smul_left, Complex.conj_ofReal,
          Complex.re_ofReal_mul]; rfl }
    ‖φ‖ fun g ↦ by
      rw [Real.norm_eq_abs, mul_comm]
      exact (Complex.abs_re_le_norm _).trans (norm_dualPairH1_le g φ)
private lemma dualPairH1_lerayProj2D_left (f : PeriodicVecField2D L (-1))
    (w : PeriodicVecField2D L 1) :
    dualPairH1 (lerayProj2D L (-1) f) w = dualPairH1 f (lerayProj2D L 1 w) := by
  simp only [dualPairH1_def]; refine tsum_congr fun k ↦ ?_; congr 1
  by_cases hk : k = 0
  · subst hk; simp
  · have ⟨j, hj⟩ : ∃ j : Fin 2, k j ≠ 0 := by by_contra h; push Not at h; exact hk (funext h)
    have hfp : 0 < freqSq L k := by
      have hfj : freq L k j ≠ 0 := by
        rw [freq_def]
        exact div_ne_zero (mul_ne_zero (by positivity) (Int.cast_ne_zero.2 hj)) (safeLen_pos _).ne'
      rw [freqSq_def]
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hfj)
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg (freq L k i)) (Finset.mem_univ j))
    have hr_ne : (freqSq L k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hfp.ne'
    simp only [lerayProj2D_coeff, hk, ↓reduceIte, map_sub, map_add, map_mul, Complex.conj_ofReal]
    simp only [Complex.ofReal_div]; field_simp [hr_ne]; ring
private lemma dualPairH1_vecNegLaplacian2D_re (u φ : PeriodicVecField2D L 1) :
    (dualPairH1 (lapM1CLM2D L u) φ).re = ∑ i : Fin 2, ∑ j : Fin 2,
      (⟪partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (u i)),
        partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (φ i))⟫_ℂ).re := by
  have hc (i j : Fin 2) : HasSum (fun k : Fin 2 → ℤ ↦ ((boxVol L * freq L k j ^ 2 : ℝ) : ℂ) *
        starRingEnd ℂ ((u i).coeff k) * (φ i).coeff k)
      ⟪partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (u i)),
        partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (φ i))⟫_ℂ :=
    (hasSum_inner _ _).congr_fun fun k ↦ by
      simp only [Real.rpow_zero, mul_one, partialDeriv2D_coeff, inclusion_coeff, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
      ring_nf; rw [Complex.I_sq]; ring
  rw [dualPairH1_def, ((((hc 0 0).add (hc 0 1)).add ((hc 1 0).add (hc 1 1))).congr_fun
    fun k ↦ by
      simp only [ContinuousLinearMap.comp_apply, vecNegLaplacian2D_coeff, inclusionVec2D_apply,
        inclusion_coeff, map_mul, map_add, map_pow, Complex.conj_ofReal, freqSq_def,
        Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
      ring).tsum_eq]
  simp only [Fin.sum_univ_two, Complex.add_re]
private lemma dualPairH1_vecNegLaplacian2D_self (u : PeriodicVecField2D L 1) :
    (dualPairH1 (lapM1CLM2D L u) u).re = vecGradNormSq2D u := by
  rw [dualPairH1_vecNegLaplacian2D_re, vecGradNormSq2D_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
private lemma dualPairH1_ext {f₁ f₂ : PeriodicVecField2D L (-1)}
    (h : ∀ w : PeriodicVecField2D L 1, (dualPairH1 f₁ w).re = (dualPairH1 f₂ w).re) :
    f₁ = f₂ := by
  refine vecField2D_ext fun i k ↦ ?_
  have hw (c : ℂ) (f : PeriodicVecField2D L (-1)) :
      (dualPairH1 f (WithLp.toLp 2 fun j ↦ if j = i then single L 1 k c else 0)).re =
        boxVol L * (starRingEnd ℂ ((f i).coeff k) * c).re := by
    rw [dualPairH1_def, tsum_eq_single k (fun m hm ↦ by fin_cases i <;> simp [hm])]
    fin_cases i <;> simp
  have h1 := h (WithLp.toLp 2 fun j ↦ if j = i then single L 1 k 1 else 0)
  have h2 := h (WithLp.toLp 2 fun j ↦ if j = i then single L 1 k Complex.I else 0)
  rw [hw, hw] at h1 h2
  simp only [mul_one, Complex.conj_re, Complex.mul_I_re, Complex.conj_im, neg_neg] at h1 h2
  exact Complex.ext (mul_left_cancel₀ (boxVol_pos L).ne' h1)
    (mul_left_cancel₀ (boxVol_pos L).ne' h2)
private lemma continuous_weakConvectDual2D (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) :
    Continuous (fun p : PeriodicVecField2D L 1 × PeriodicVecField2D L 1 ↦
      weakConvectDual2D L hL p.1 p.2) :=
  IsBoundedBilinearMap.continuous (𝕜 := ℂ)
    { add_left := fun _ _ _ ↦ vecField2D_ext fun _ _ ↦ by
        simp only [weakConvectDual2D_coeff, PiLp.add_apply, map_add, add_apply, add_coeff,
          ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      smul_left := fun _ _ _ ↦ vecField2D_ext fun _ _ ↦ by
        simp only [weakConvectDual2D_coeff, PiLp.smul_apply, map_smul, smul_apply, smul_coeff,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      add_right := fun _ _ _ ↦ vecField2D_ext fun _ _ ↦ by
        simp only [weakConvectDual2D_coeff, PiLp.add_apply, map_add, add_coeff,
          ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      smul_right := fun _ _ _ ↦ vecField2D_ext fun _ _ ↦ by
        simp only [weakConvectDual2D_coeff, PiLp.smul_apply, map_smul, smul_coeff,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      bound := ⟨ladyzhenskayaConst L, ladyzhenskayaConst_pos L, fun u v ↦ by
        have hsq (z : PeriodicVecField2D L 1) : Real.sqrt (‖incl01 z‖ * ‖z‖) ≤ ‖z‖ :=
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (norm_inclusionVec2D_le _ z)
            (norm_nonneg z))).trans_eq (by rw [← sq, Real.sqrt_sq (norm_nonneg z)])
        have := ladyzhenskayaConst_nonneg L
        exact (norm_weakConvectDual2D_le L hL u v).trans (by gcongr; exacts [hsq u, hsq v])⟩ }
private lemma norm_sq_galerkinProj2D (s : ℝ) (N : ℕ) (u : PeriodicVecField2D L s) :
    ‖galerkinProj2D L s N u‖ ^ 2 = ∑ k ∈ modeBox 2 N, boxVol L * (1 + freqSq L k) ^ s *
      (‖(u 0).coeff k‖ ^ 2 + ‖(u 1).coeff k‖ ^ 2) := by
  rw [← (hasSum_vec2D_norm_sq _).tsum_eq,
    tsum_eq_sum (s := modeBox 2 N) (fun k hk ↦ by simp [hk])]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
private lemma vecGradNormSq2D_galerkinProj2D (N : ℕ) (u : PeriodicVecField2D L 1) :
    vecGradNormSq2D (galerkinProj2D L 1 N u) = ∑ k ∈ modeBox 2 N, boxVol L * freqSq L k *
      (‖(u 0).coeff k‖ ^ 2 + ‖(u 1).coeff k‖ ^ 2) := by
  have h1 := norm_sq_h1_eq_l2_add_grad (galerkinProj2D L 1 N u)
  rw [inclusionVec_galerkinProj2D, norm_sq_galerkinProj2D, norm_sq_galerkinProj2D] at h1
  have hsub : (∑ k ∈ modeBox 2 N, boxVol L * freqSq L k *
      (‖(u 0).coeff k‖ ^ 2 + ‖(u 1).coeff k‖ ^ 2)) =
      (∑ k ∈ modeBox 2 N, boxVol L * (1 + freqSq L k) ^ (1 : ℝ) *
        (‖(u 0).coeff k‖ ^ 2 + ‖(u 1).coeff k‖ ^ 2)) -
      (∑ k ∈ modeBox 2 N, boxVol L * (1 + freqSq L k) ^ (0 : ℝ) *
        (‖(incl01 u 0).coeff k‖ ^ 2 + ‖(incl01 u 1).coeff k‖ ^ 2)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [Real.rpow_one, Real.rpow_zero, mul_one, inclusionVec2D_apply, inclusion_coeff]; ring
  linarith
private lemma coeff_eq_add_int {r s' T : ℝ} (hT : 0 ≤ T) (hrs : s' ≤ r)
    {u : ℝ → PeriodicVecField2D L r} {g : ℝ → PeriodicVecField2D L s'}
    (hg : IntegrableOn g (Icc 0 T) volume)
    (heq : ∀ t ∈ Icc 0 T, inclusionVec2D hrs (u t) =
      inclusionVec2D hrs (u 0) + ∫ s in (0 : ℝ)..t, g s) (i : Fin 2) (k : Fin 2 → ℤ)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ((u t) i).coeff k = ((u 0) i).coeff k + ∫ s in (0 : ℝ)..t, ((g s) i).coeff k := by
  have h1 := congrArg (vecCoeffCLM2D L s' i k) (heq t ht)
  rw [map_add, ← (vecCoeffCLM2D L s' i k).intervalIntegral_comp_comm
    (ii_of_icc hg (left_mem_Icc.2 hT) ht ht.1)] at h1
  simpa only [vecCoeffCLM2D, ContinuousLinearMap.comp_apply, coeffCLM_apply, PiLp.proj_apply,
    inclusionVec2D_apply, inclusion_coeff] using h1
private lemma single_mode_norm_sq_sub {T : ℝ} (hT : 0 ≤ T) {c h : ℝ → ℂ}
    (hh : IntegrableOn h (Icc 0 T) volume)
    (heq : ∀ t ∈ Icc 0 T, c t = c 0 + ∫ τ in (0 : ℝ)..t, h τ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖c t‖ ^ 2 - ‖c 0‖ ^ 2 = 2 * ∫ τ in (0 : ℝ)..t, (starRingEnd ℂ (c τ) * h τ).re := by
  have hL (F : ℂ →L[ℝ] ℝ) :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT (F.integrable_comp hh)).2 fun r hr ↦ by
        simpa only [map_add, F.intervalIntegral_comp_comm
          (ii_of_icc hh (left_mem_Icc.2 hT) hr hr.1)] using congrArg F (heq r hr)
  have hre := hL Complex.reCLM; have him := hL Complex.imCLM
  let Φ : ℝ → ℝ :=
    (fun r ↦ (c r).re) * (fun r ↦ (c r).re) + (fun r ↦ (c r).im) * (fun r ↦ (c r).im)
  have hΦ (r : ℝ) : Φ r = ‖c r‖ ^ 2 := by
    simp [Φ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hΦ_t : AbsolutelyContinuousOnInterval Φ 0 t := ((hre.1.mul hre.1).add (him.1.mul him.1)).mono
    (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2)
  rw [← hΦ t, ← hΦ 0, ← hΦ_t.integral_eq_sub_of_ae_hasDerivAt
    (V := fun τ ↦ 2 * (starRingEnd ℂ (c τ) * h τ).re) (by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hre.2,
        (ae_restrict_iff' measurableSet_Icc).1 him.2] with τ hdre hdim hτ
      rw [uIoc_of_le ht.1] at hτ; have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
      exact (((hdre hτT).mul (hdre hτT)).add ((hdim hτT).mul (hdim hτT))).congr_deriv (by
        simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.conj_re,
          Complex.conj_im]; ring)), intervalIntegral.integral_const_mul]
private lemma box_norm_sq_sub_2D {r s' T : ℝ} (hT : 0 ≤ T) {u : ℝ → PeriodicVecField2D L r}
    {g : ℝ → PeriodicVecField2D L s'} (hcont : ContinuousOn u (Icc 0 T))
    (hg : IntegrableOn g (Icc 0 T) volume)
    (heq : ∀ i k, ∀ t ∈ Icc 0 T,
      ((u t) i).coeff k = ((u 0) i).coeff k + ∫ τ in (0 : ℝ)..t, ((g τ) i).coeff k)
    (w : (Fin 2 → ℤ) → ℝ) (S : Finset (Fin 2 → ℤ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∑ k ∈ S, w k * ((‖((u t) 0).coeff k‖ ^ 2 + ‖((u t) 1).coeff k‖ ^ 2) -
        (‖((u 0) 0).coeff k‖ ^ 2 + ‖((u 0) 1).coeff k‖ ^ 2))) =
      2 * ∫ τ in (0 : ℝ)..t, ∑ k ∈ S, w k *
        ((starRingEnd ℂ (((u τ) 0).coeff k) * ((g τ) 0).coeff k).re +
          (starRingEnd ℂ (((u τ) 1).coeff k) * ((g τ) 1).coeff k).re) := by
  have h0T := left_mem_Icc.2 hT
  have hgk i k : IntegrableOn (fun τ ↦ ((g τ) i).coeff k) (Icc 0 T) volume :=
    ((vecCoeffCLM2D L s' i k).integrable_comp hg).congr (Eventually.of_forall fun _ ↦ by
      simp [vecCoeffCLM2D])
  have hprod i k : IntegrableOn
      (fun τ ↦ (starRingEnd ℂ (((u τ) i).coeff k) * ((g τ) i).coeff k).re) (Icc 0 T) volume := by
    have hc : ContinuousOn (fun τ ↦ ((u τ) i).coeff k) (Icc 0 T) :=
      ((vecCoeffCLM2D L r i k).continuous.comp_continuousOn hcont).congr fun _ _ ↦ by
        simp [vecCoeffCLM2D]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ((hgk i k).norm.const_mul (max C 0)).mono'
      (Complex.reCLM.continuous.comp_aestronglyMeasurable
        (((Complex.conjCLE.continuous.comp_continuousOn hc).aestronglyMeasurable
          measurableSet_Icc).mul (hgk i k).aestronglyMeasurable))
      ((ae_restrict_mem measurableSet_Icc).mono fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        exact ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])).trans <|
          mul_le_mul_of_nonneg_right ((hC τ hτ).trans (le_max_left C 0)) (norm_nonneg _))
  have hterm (k : Fin 2 → ℤ) :
      w k * ((‖((u t) 0).coeff k‖ ^ 2 + ‖((u t) 1).coeff k‖ ^ 2) -
        (‖((u 0) 0).coeff k‖ ^ 2 + ‖((u 0) 1).coeff k‖ ^ 2)) =
      2 * ∫ τ in (0 : ℝ)..t, w k *
        ((starRingEnd ℂ (((u τ) 0).coeff k) * ((g τ) 0).coeff k).re +
          (starRingEnd ℂ (((u τ) 1).coeff k) * ((g τ) 1).coeff k).re) := by
    have hs0 := single_mode_norm_sq_sub hT (hgk 0 k) (heq 0 k) ht
    have hs1 := single_mode_norm_sq_sub hT (hgk 1 k) (heq 1 k) ht
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (ii_of_icc (hprod 0 k) h0T ht ht.1) (ii_of_icc (hprod 1 k) h0T ht ht.1)]
    linear_combination w k * hs0 + w k * hs1
  simp_rw [hterm, ← Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    ((ii_of_icc (hprod 0 k) h0T ht ht.1).add (ii_of_icc (hprod 1 k) h0T ht ht.1)).const_mul (w k)]
private lemma ac_exp_decay {T s t α B : ℝ} {y y' : ℝ → ℝ} (hT : 0 ≤ T)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) (hα : 0 < α) (hB : 0 ≤ B)
    (hy_ac : AbsolutelyContinuousOnInterval y 0 T)
    (hy_d : ∀ᵐ τ ∂volume.restrict (Icc 0 T), HasDerivAt y (y' τ) τ)
    (hineq : ∀ᵐ τ ∂volume.restrict (Icc 0 T), y' τ + α * y τ ≤ B) :
    y t ≤ B / α + Real.exp (-α * (t - s)) * y s := by
  have hexp_d (τ : ℝ) : HasDerivAt (fun r ↦ Real.exp (α * r)) (α * Real.exp (α * τ)) τ :=
    (((hasDerivAt_id τ).const_mul α).exp).congr_deriv (by simp [mul_comm])
  have hc_e : Continuous (fun r ↦ Real.exp (α * r)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hc_a : Continuous (fun r ↦ α * Real.exp (α * r)) := continuous_const.mul hc_e
  have hΦ_ac : AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (α * r) * y r) s t :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hst hc_a.continuousOn.integrableOn_Icc).2 fun r _ ↦ by
        linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hexp_d x)
          (hc_a.intervalIntegrable s r)]).1.mul
      (hy_ac.mono (by rw [uIcc_of_le hst, uIcc_of_le hT]; exact Icc_subset_Icc hs.1 ht.2))
  have hΦ_d : ∀ᵐ τ, τ ∈ uIoc s t →
      HasDerivAt (fun r ↦ Real.exp (α * r) * y r) (Real.exp (α * τ) * (y' τ + α * y τ)) τ := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hy_d] with τ hτ hmem
    rw [uIoc_of_le hst] at hmem
    exact ((hexp_d τ).mul (hτ ⟨hs.1.trans hmem.1.le, hmem.2.trans ht.2⟩)).congr_deriv (by ring)
  have hB_int : IntervalIntegrable (fun τ ↦ B * Real.exp (α * τ)) volume s t :=
    (continuous_const.mul hc_e).intervalIntegrable s t
  have hle_int := intervalIntegral.integral_mono_ae_restrict hst
    (hΦ_ac.intervalIntegrable_of_ae_hasDerivAt hΦ_d) hB_int <| by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs.1 ht.2) hineq]
        with τ hτ; have := Real.exp_pos (α * τ); nlinarith
  have hB_eval : ∫ τ in s..t, B * Real.exp (α * τ) =
      (B / α) * (Real.exp (α * t) - Real.exp (α * s)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ ((hexp_d x).const_mul (B / α)).congr_deriv (by field_simp [hα.ne'])) hB_int]; ring
  rw [hΦ_ac.integral_eq_sub_of_ae_hasDerivAt hΦ_d, hB_eval] at hle_int
  have hpt := Real.exp_pos (α * t); have hps := Real.exp_pos (α * s)
  have hdiv := div_le_div_of_nonneg_right
    (show Real.exp (α * t) * y t ≤ (B / α) * Real.exp (α * t) + Real.exp (α * s) * y s by
      linarith [mul_nonneg (div_nonneg hB hα.le) hps.le]) hpt.le
  rw [mul_div_cancel_left₀ _ hpt.ne', add_div, mul_div_cancel_right₀ _ hpt.ne',
    mul_div_right_comm, ← Real.exp_sub] at hdiv
  exact hdiv.trans_eq (by congr 3; ring)

end Helpers

/-! ### 2. Strong and Weak 2D Navier--Stokes Right-Hand Sides -/

section RightHandSides

/-- Spectral strong 2D Navier--Stokes right-hand side in `L²(Ω)²`: `-ν (-Δ u) - ℙ((u·∇)u) + ℙ f`. -/
def nsRHS2D (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (ν : ℝ)
    (f : ℝ → PeriodicVecField2D L 0) (u : ℝ → PeriodicVecField2D L 1) (τ : ℝ) :
    PeriodicVecField2D L 0 :=
  -(ν : ℂ) • vecNegLaplacian2D L 0
      (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 (u τ))) -
    lerayProj2D L 0 (vecConvect2D L hL (u τ) (toH2 (u τ))) + lerayProj2D L 0 (f τ)
theorem nsRHS2D_def (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (ν : ℝ)
    (f : ℝ → PeriodicVecField2D L 0) (u : ℝ → PeriodicVecField2D L 1) (τ : ℝ) :
    nsRHS2D L hL ν f u τ = -(ν : ℂ) • vecNegLaplacian2D L 0
      (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 (u τ))) -
    lerayProj2D L 0 (vecConvect2D L hL (u τ) (toH2 (u τ))) + lerayProj2D L 0 (f τ) := by rfl

/-- Pointwise squared `L²` bound on `nsRHS2D`. -/
theorem nsRHS2D_norm_sq_le (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (ν : ℝ)
    (f : ℝ → PeriodicVecField2D L 0) (u : ℝ → PeriodicVecField2D L 1) (τ : ℝ) :
    ‖nsRHS2D L hL ν f u τ‖ ^ 2 ≤ 3 * ν ^ 2 * ‖toH2 (u τ)‖ ^ 2 +
      3 * ‖vecConvect2D L hL (u τ) (toH2 (u τ))‖ ^ 2 + 3 * ‖f τ‖ ^ 2 := by
  have h1 : ‖-(ν : ℂ) • lap0CLM2D L (toH2 (u τ))‖ ≤ |ν| * ‖toH2 (u τ)‖ := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_lap0CLM2D_le _) (abs_nonneg ν)
  have hsum : ‖nsRHS2D L hL ν f u τ‖ ≤
      |ν| * ‖toH2 (u τ)‖ + ‖vecConvect2D L hL (u τ) (toH2 (u τ))‖ + ‖f τ‖ := by
    rw [nsRHS2D_def]; exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add h1 (norm_lerayProj2D_le L 0 _))) (norm_lerayProj2D_le L 0 _))
  refine (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans ((sq3_le _ _ _).trans_eq ?_)
  rw [mul_pow, sq_abs]; ring

/-- Measurability and `L²(0, T; L²)` integrability of `nsRHS2D`. -/
theorem nsRHS2D_sq_integrableOn {L : Fin 2 → ℝ} (hL : ∀ j, 0 < L j) {ν T M : ℝ}
    {f : ℝ → PeriodicVecField2D L 0} {u : ℝ → PeriodicVecField2D L 1}
    (hM : ∀ τ ∈ Icc 0 T, ‖u τ‖ ≤ M) (hum : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu2m : AEStronglyMeasurable (fun t ↦ toH2 (u t)) (volume.restrict (Icc 0 T)))
    (hu2i : IntegrableOn (fun t ↦ ‖toH2 (u t)‖ ^ 2) (Icc 0 T) volume)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    AEStronglyMeasurable (nsRHS2D L hL ν f u) (volume.restrict (Icc 0 T)) ∧
    IntegrableOn (fun τ ↦ ‖nsRHS2D L hL ν f u τ‖ ^ 2) (Icc 0 T) volume := by
  have hm : AEStronglyMeasurable (nsRHS2D L hL ν f u) (volume.restrict (Icc 0 T)) :=
    ((((lap0CLM2D L).continuous.comp_aestronglyMeasurable hu2m).const_smul (-(ν : ℂ))).sub
      (((lerayProj2D L 0).continuous.comp (continuous_vecConvect2D L hL)).comp_aestronglyMeasurable
        (hum.prodMk hu2m))).add ((lerayProj2D L 0).continuous.comp_aestronglyMeasurable hfm)
  have hci : IntegrableOn (fun τ ↦ ‖vecConvect2D L hL (u τ) (toH2 (u τ))‖ ^ 2)
      (Icc 0 T) volume := (hu2i.const_mul ((ladyzhenskayaConst L * max M 0) ^ 2)).mono'
    (((continuous_vecConvect2D L hL).comp_aestronglyMeasurable (hum.prodMk hu2m)).norm.pow 2)
    ((ae_restrict_mem measurableSet_Icc).mono fun τ hτ ↦ by
      simp only [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_vecConvect2D_le L hL _ _).trans <|
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((hM τ hτ).trans (le_max_left M 0)) (ladyzhenskayaConst_nonneg L)) (norm_nonneg _)) 2)
  exact ⟨hm, (((hu2i.const_mul (3 * ν ^ 2)).add (hci.const_mul 3)).add (hfi.const_mul 3)).mono'
    (hm.norm.pow 2) (Eventually.of_forall fun τ ↦ by
      simpa only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)] using
        nsRHS2D_norm_sq_le L hL ν f u τ)⟩

/-- Bochner `L¹(0, T; L²)` integrability of `nsRHS2D`. -/
theorem nsRHS2D_integrableOn {L : Fin 2 → ℝ} (hL : ∀ j, 0 < L j) {ν T M : ℝ}
    {f : ℝ → PeriodicVecField2D L 0} {u : ℝ → PeriodicVecField2D L 1}
    (hM : ∀ τ ∈ Icc 0 T, ‖u τ‖ ≤ M) (hum : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu2m : AEStronglyMeasurable (fun t ↦ toH2 (u t)) (volume.restrict (Icc 0 T)))
    (hu2i : IntegrableOn (fun t ↦ ‖toH2 (u t)‖ ^ 2) (Icc 0 T) volume)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    IntegrableOn (nsRHS2D L hL ν f u) (Icc 0 T) volume :=
  have h := nsRHS2D_sq_integrableOn hL (ν := ν) hM hum hu2m hu2i hfm hfi; int_of_sq h.1 h.2

/-- Solenoidality of `nsRHS2D` when `u τ` is solenoidal and `f τ` is real-valued. -/
theorem isSolenoidal2D_nsRHS2D {L : Fin 2 → ℝ} {hL : ∀ j, 0 < L j} {ν : ℝ}
    {f : ℝ → PeriodicVecField2D L 0} {u : ℝ → PeriodicVecField2D L 1} {τ : ℝ}
    (hu : IsSolenoidal2D (u τ)) (hf : IsRealVec2D (f τ)) :
    IsSolenoidal2D (nsRHS2D L hL ν f u τ) := by
  have h2 : IsSolenoidal2D (toH2 (u τ)) := by
    by_cases hr : HasH2Reg2D (u τ)
    · exact isSolenoidal2D_toH2 hr hu
    · rw [toH2_of_not_hasH2Reg2D hr]; exact isSolenoidal2D_zero
  obtain ⟨hu_r, _, _⟩ := (isSolenoidal2D_iff _).1 hu
  obtain ⟨h2_r, _, h2_d⟩ := (isSolenoidal2D_iff _).1 h2
  have hlap : IsSolenoidal2D (lap0CLM2D L (toH2 (u τ))) := (isSolenoidal2D_iff _).2
    ⟨isRealVec_vecNegLaplacian2D L 0 (h2_r.inclusionVec _), isZeroMeanVec_vecNegLaplacian2D L 0 _,
      isDivFreeCoeff_vecNegLaplacian2D L 0 (h2_d.inclusionVec _)⟩
  have h1 : IsSolenoidal2D (-(ν : ℂ) • lap0CLM2D L (toH2 (u τ))) := by
    rw [show -(ν : ℂ) • lap0CLM2D L (toH2 (u τ)) = (-ν : ℝ) • lap0CLM2D L (toH2 (u τ)) by
      ext _ _; simp]; exact hlap.smul_real (-ν)
  rw [nsRHS2D_def]
  exact (h1.sub (isSolenoidal2D_lerayProj2D L 0 (isRealVec_vecConvect2D L hL hu_r h2_r))).add
    (isSolenoidal2D_lerayProj2D L 0 hf)

/-- Weak 2D Navier--Stokes right-hand side in `H⁻¹(Ω)²`: `-ν (-Δ u) - ℙ(B(u, u)) + ℙ f`. -/
def nsWeakRHS2D (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (ν : ℝ)
    (f : ℝ → PeriodicVecField2D L 0) (u : ℝ → PeriodicVecField2D L 0) (τ : ℝ) :
    PeriodicVecField2D L (-1) :=
  -(ν : ℂ) • vecNegLaplacian2D L (-1)
      (inclusionVec2D (by norm_num : (-1 : ℝ) + 2 ≤ 1) (toH1 (u τ))) -
    lerayProj2D L (-1) (weakConvectDual2D L hL (toH1 (u τ)) (toH1 (u τ))) +
    inclusionVec2D (by norm_num : (-1 : ℝ) ≤ 0) (lerayProj2D L 0 (f τ))
theorem nsWeakRHS2D_def (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (ν : ℝ)
    (f : ℝ → PeriodicVecField2D L 0) (u : ℝ → PeriodicVecField2D L 0) (τ : ℝ) :
    nsWeakRHS2D L hL ν f u τ = -(ν : ℂ) • vecNegLaplacian2D L (-1)
      (inclusionVec2D (by norm_num : (-1 : ℝ) + 2 ≤ 1) (toH1 (u τ))) -
    lerayProj2D L (-1) (weakConvectDual2D L hL (toH1 (u τ)) (toH1 (u τ))) +
    inclusionVec2D (by norm_num : (-1 : ℝ) ≤ 0) (lerayProj2D L 0 (f τ)) := by rfl

/-- Pointwise squared `H⁻¹` bound on `nsWeakRHS2D`. -/
theorem nsWeakRHS2D_norm_sq_le (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (ν : ℝ)
    (f : ℝ → PeriodicVecField2D L 0) (u : ℝ → PeriodicVecField2D L 0) (τ : ℝ) :
    ‖nsWeakRHS2D L hL ν f u τ‖ ^ 2 ≤ 3 * ν ^ 2 * ‖toH1 (u τ)‖ ^ 2 +
      3 * ‖weakConvectDual2D L hL (toH1 (u τ)) (toH1 (u τ))‖ ^ 2 + 3 * ‖f τ‖ ^ 2 := by
  have h1 : ‖-(ν : ℂ) • lapM1CLM2D L (toH1 (u τ))‖ ≤ |ν| * ‖toH1 (u τ)‖ := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((norm_vecNegLaplacian2D_le L (-1) _).trans (norm_inclusionVec2D_le _ _)) (abs_nonneg ν)
  have hsum : ‖nsWeakRHS2D L hL ν f u τ‖ ≤
      |ν| * ‖toH1 (u τ)‖ + ‖weakConvectDual2D L hL (toH1 (u τ)) (toH1 (u τ))‖ +
        ‖f τ‖ := by
    rw [nsWeakRHS2D_def]; exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add h1 (norm_lerayProj2D_le L (-1) _)))
      ((norm_inclusionVec2D_le _ _).trans (norm_lerayProj2D_le L 0 _)))
  refine (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans ((sq3_le _ _ _).trans_eq ?_)
  rw [mul_pow, sq_abs]; ring

/-- Measurability and `L²(0, T; H⁻¹)` integrability of `nsWeakRHS2D` via Ladyzhenskaya. -/
theorem nsWeakRHS2D_sq_integrableOn {L : Fin 2 → ℝ} (hL : ∀ j, 0 < L j) {ν T M : ℝ}
    {f : ℝ → PeriodicVecField2D L 0} {u : ℝ → PeriodicVecField2D L 0}
    (hM : ∀ τ ∈ Icc 0 T, ‖u τ‖ ≤ M)
    (hu1m : AEStronglyMeasurable (fun t ↦ toH1 (u t)) (volume.restrict (Icc 0 T)))
    (hu1i : IntegrableOn (fun t ↦ ‖toH1 (u t)‖ ^ 2) (Icc 0 T) volume)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    AEStronglyMeasurable (nsWeakRHS2D L hL ν f u) (volume.restrict (Icc 0 T)) ∧
    IntegrableOn (fun τ ↦ ‖nsWeakRHS2D L hL ν f u τ‖ ^ 2) (Icc 0 T) volume := by
  have hm : AEStronglyMeasurable (nsWeakRHS2D L hL ν f u) (volume.restrict (Icc 0 T)) :=
    ((((lapM1CLM2D L).continuous.comp_aestronglyMeasurable hu1m).const_smul (-(ν : ℂ))).sub
      (((lerayProj2D L (-1)).continuous.comp
        (continuous_weakConvectDual2D L hL)).comp_aestronglyMeasurable (hu1m.prodMk hu1m))).add
      ((inclM10.continuous.comp (lerayProj2D L 0).continuous).comp_aestronglyMeasurable hfm)
  have hci : IntegrableOn
      (fun τ ↦ ‖weakConvectDual2D L hL (toH1 (u τ)) (toH1 (u τ))‖ ^ 2) (Icc 0 T) volume :=
    (hu1i.const_mul ((ladyzhenskayaConst L * max M 0) ^ 2)).mono'
      (((continuous_weakConvectDual2D L hL).comp_aestronglyMeasurable
        (hu1m.prodMk hu1m)).norm.pow 2)
      ((ae_restrict_mem measurableSet_Icc).mono fun τ hτ ↦ by
        simp only [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
        have hl2 : ‖incl01 (toH1 (u τ))‖ ≤ max M 0 := by
          by_cases hr : HasH1Reg2D (u τ)
          · rw [inclusionVec_toH1 hr]; exact (hM τ hτ).trans (le_max_left M 0)
          · rw [toH1_of_not_hasH1Reg2D hr, map_zero, norm_zero]; exact le_max_right M 0
        have h0 := norm_weakConvectDual2D_le L hL (toH1 (u τ)) (toH1 (u τ))
        rw [mul_assoc, Real.mul_self_sqrt (by positivity), ← mul_assoc] at h0
        exact pow_le_pow_left₀ (norm_nonneg _) (h0.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hl2 (ladyzhenskayaConst_nonneg L)) (norm_nonneg _))) 2)
  exact ⟨hm, (((hu1i.const_mul (3 * ν ^ 2)).add (hci.const_mul 3)).add (hfi.const_mul 3)).mono'
    (hm.norm.pow 2) (Eventually.of_forall fun τ ↦ by
      simpa only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)] using
        nsWeakRHS2D_norm_sq_le L hL ν f u τ)⟩

/-- Consistency of strong and weak right-hand sides under `H⁰ ↪ H⁻¹` for divergence-free `H²`. -/
theorem inclusionVec2D_nsRHS2D_eq_nsWeakRHS2D {L : Fin 2 → ℝ} {hL : ∀ j, 0 < L j} {ν : ℝ}
    {f : ℝ → PeriodicVecField2D L 0} {u : ℝ → PeriodicVecField2D L 1} {τ : ℝ}
    (hreg : HasH2Reg2D (u τ)) (hdiv : IsDivFreeCoeff2D (u τ)) :
    inclusionVec2D (by norm_num : (-1 : ℝ) ≤ 0) (nsRHS2D L hL ν f u τ) =
      nsWeakRHS2D L hL ν f (fun s ↦ inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u s)) τ := by
  have hconv : inclM10 (vecConvect2D L hL (u τ) (toH2 (u τ))) =
      weakConvectDual2D L hL (u τ) (u τ) := dualPairH1_ext fun w ↦ by
    rw [dualPairH1_inclusionVec_left, re_dualPairH1_weakConvectDual2D,
      ← weakConvectForm2D_eq_re_inner_vecConvect2D L hL hdiv (toH2 (u τ)) w,
      inclusionVec_toH2 hreg]
  have hlap : inclM10 (lap0CLM2D L (toH2 (u τ))) = lapM1CLM2D L (u τ) :=
    vecField2D_ext fun _ _ ↦ by simp [inclusionVec2D_apply, inclusion_coeff, toH2_coeff hreg]
  rw [nsRHS2D_def, nsWeakRHS2D_def, map_add, map_sub, map_smul, toH1_inclusionVec,
    inclusionVec_lerayProj2D, hconv]
  change -(ν : ℂ) • inclM10 (lap0CLM2D L (toH2 (u τ))) - _ + _ =
    -(ν : ℂ) • lapM1CLM2D L (u τ) - _ + _; rw [hlap]

end RightHandSides

/-! ### 3. Strong `H¹` and Weak `L²` Solution Predicates -/

section Solutions
variable {L : Fin 2 → ℝ} {hL : ∀ j, 0 < L j} {ν T : ℝ}

/-- Strong `H¹` 2D periodic Navier--Stokes solution predicate on `[0, T]`. -/
def StrongNSSol2D (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (ν T : ℝ)
    (u₀ : PeriodicVecField2D L 1) (f : ℝ → PeriodicVecField2D L 0)
    (u : ℝ → PeriodicVecField2D L 1) : Prop :=
  0 ≤ T ∧ u 0 = u₀ ∧ (∀ t ∈ Icc 0 T, IsSolenoidal2D (u t)) ∧ ContinuousOn u (Icc 0 T) ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 T), HasH2Reg2D (u t)) ∧
  AEStronglyMeasurable (fun t ↦ toH2 (u t)) (volume.restrict (Icc 0 T)) ∧
  IntegrableOn (fun t ↦ ‖toH2 (u t)‖ ^ 2) (Icc 0 T) volume ∧
  ∀ t ∈ Icc 0 T, inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u t) =
    inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) u₀ + ∫ s in (0 : ℝ)..t, nsRHS2D L hL ν f u s
theorem strongNSSol2D_def (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (ν T : ℝ)
    (u₀ : PeriodicVecField2D L 1) (f : ℝ → PeriodicVecField2D L 0)
    (u : ℝ → PeriodicVecField2D L 1) : StrongNSSol2D L hL ν T u₀ f u =
    (0 ≤ T ∧ u 0 = u₀ ∧ (∀ t ∈ Icc 0 T, IsSolenoidal2D (u t)) ∧ ContinuousOn u (Icc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasH2Reg2D (u t)) ∧
      AEStronglyMeasurable (fun t ↦ toH2 (u t)) (volume.restrict (Icc 0 T)) ∧
      IntegrableOn (fun t ↦ ‖toH2 (u t)‖ ^ 2) (Icc 0 T) volume ∧
      ∀ t ∈ Icc 0 T, inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u t) =
        inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) u₀ +
          ∫ s in (0 : ℝ)..t, nsRHS2D L hL ν f u s) := by rfl
@[simp, grind =] theorem strongNSSol2D_iff (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (ν T : ℝ)
    (u₀ : PeriodicVecField2D L 1) (f : ℝ → PeriodicVecField2D L 0)
    (u : ℝ → PeriodicVecField2D L 1) : StrongNSSol2D L hL ν T u₀ f u ↔
    0 ≤ T ∧ u 0 = u₀ ∧ (∀ t ∈ Icc 0 T, IsSolenoidal2D (u t)) ∧ ContinuousOn u (Icc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasH2Reg2D (u t)) ∧
      AEStronglyMeasurable (fun t ↦ toH2 (u t)) (volume.restrict (Icc 0 T)) ∧
      IntegrableOn (fun t ↦ ‖toH2 (u t)‖ ^ 2) (Icc 0 T) volume ∧
      ∀ t ∈ Icc 0 T, inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u t) =
        inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) u₀ +
          ∫ s in (0 : ℝ)..t, nsRHS2D L hL ν f u s := Iff.rfl

/-- Restricting a strong `H¹` 2D Navier--Stokes solution from `[0, T]` to `[0, T']`. -/
theorem StrongNSSol2D.mono {T' : ℝ} {u₀ : PeriodicVecField2D L 1} {f : ℝ → PeriodicVecField2D L 0}
    {u : ℝ → PeriodicVecField2D L 1} (h : StrongNSSol2D L hL ν T u₀ f u)
    (h0 : 0 ≤ T') (hT' : T' ≤ T) : StrongNSSol2D L hL ν T' u₀ f u :=
  have hsub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT'
  ⟨h0, h.2.1, fun t ht ↦ h.2.2.1 t (hsub ht), h.2.2.2.1.mono hsub,
    ae_restrict_of_ae_restrict_of_subset hsub h.2.2.2.2.1,
    h.2.2.2.2.2.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    h.2.2.2.2.2.2.1.mono_set hsub, fun t ht ↦ h.2.2.2.2.2.2.2 t (hsub ht)⟩

/-- The identically zero curve is a strong `H¹` 2D Navier--Stokes solution on `[0, T]`. -/
theorem StrongNSSol2D.zero (hT : 0 ≤ T) : StrongNSSol2D L hL ν T 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨hT, rfl, fun _ _ ↦ isSolenoidal2D_zero, continuousOn_const,
    Eventually.of_forall fun _ ↦ hasH2Reg2D_zero, aestronglyMeasurable_const, by simp,
    fun _ _ ↦ by simp [nsRHS2D_def]⟩

/-- Gluing two strong `H¹` 2D Navier--Stokes solutions on `[0, T₁]` and `[0, T₂]`. -/
theorem StrongNSSol2D.glue {T₁ T₂ : ℝ} {u₀ : PeriodicVecField2D L 1}
    {f : ℝ → PeriodicVecField2D L 0} {u₁ u₂ : ℝ → PeriodicVecField2D L 1}
    (h₁ : StrongNSSol2D L hL ν T₁ u₀ f u₁)
    (h₂ : StrongNSSol2D L hL ν T₂ (u₁ T₁) (fun t ↦ f (T₁ + t)) u₂)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 (T₁ + T₂))))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 (T₁ + T₂)) volume) :
    StrongNSSol2D L hL ν (T₁ + T₂) u₀ f (fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁)) := by
  obtain ⟨hT₁, hu10, hsol1, hc1, hh21, hm1, hi1, heq1⟩ := h₁
  obtain ⟨hT₂, hu20, hsol2, hc2, hh22, hm2, hi2, heq2⟩ := h₂
  let u : ℝ → PeriodicVecField2D L 1 := fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁)
  have hT : 0 ≤ T₁ + T₂ := add_nonneg hT₁ hT₂
  have hun : Icc 0 (T₁ + T₂) = Icc 0 T₁ ∪ Icc T₁ (T₁ + T₂) :=
    (Icc_union_Icc_eq_Icc hT₁ (le_add_of_nonneg_right hT₂)).symm
  have hun_oc : Icc 0 (T₁ + T₂) = Icc 0 T₁ ∪ Ioc T₁ (T₁ + T₂) :=
    (Icc_union_Ioc_eq_Icc hT₁ (le_add_of_nonneg_right hT₂)).symm
  have hcont : ContinuousOn u (Icc 0 (T₁ + T₂)) := hun ▸ ContinuousOn.union_of_isClosed
    (hc1.congr fun t ht ↦ by simp [u, ht.2])
    ((hc2.comp (continuousOn_id.sub continuousOn_const) fun t (ht : t ∈ Icc T₁ (T₁ + T₂)) ↦
        ⟨sub_nonneg.2 ht.1, sub_le_iff_le_add'.2 ht.2⟩).congr fun t ht ↦ by
      by_cases hle : t ≤ T₁
      · obtain rfl : t = T₁ := le_antisymm hle ht.1; simp [u, hu20]
      · simp [u, hle]) isClosed_Icc isClosed_Icc
  have hpre : (fun t : ℝ ↦ t - T₁) ⁻¹' Icc 0 T₂ = Icc T₁ (T₁ + T₂) := by
    ext t; simp only [mem_preimage, mem_Icc, sub_nonneg, sub_le_iff_le_add']
  have hmp' : MeasurePreserving (fun t : ℝ ↦ t - T₁)
      (volume.restrict (Icc T₁ (T₁ + T₂))) (volume.restrict (Icc 0 T₂)) :=
    hpre ▸ (measurePreserving_sub_right volume T₁).restrict_preimage measurableSet_Icc
  have hsub2 : Ioc T₁ (T₁ + T₂) ⊆ Icc T₁ (T₁ + T₂) := Ioc_subset_Icc_self
  have hh2 : ∀ᵐ t ∂volume.restrict (Icc 0 (T₁ + T₂)), HasH2Reg2D (u t) := by
    rw [hun_oc, ae_restrict_union_iff]; refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc, hh21] with t ht hr
      simpa only [u, ht.2, ↓reduceIte] using hr
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset hsub2 (hmp'.quasiMeasurePreserving.ae hh22)]
        with t ht hr; simpa only [u, not_le.2 ht.1, ↓reduceIte] using hr
  have hmeas : AEStronglyMeasurable (fun t ↦ toH2 (u t))
      (volume.restrict (Icc 0 (T₁ + T₂))) := by
    rw [hun_oc, aestronglyMeasurable_union_iff]
    exact ⟨hm1.congr ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by simp [u, ht.2]),
      ((hm2.comp_measurePreserving hmp').mono_measure (Measure.restrict_mono hsub2 le_rfl)).congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by simp [u, not_le.2 ht.1])⟩
  have hint : IntegrableOn (fun t ↦ ‖toH2 (u t)‖ ^ 2) (Icc 0 (T₁ + T₂)) volume := by
    rw [hun_oc, integrableOn_union]
    have hi2c : IntegrableOn (fun t ↦ ‖toH2 (u₂ (t - T₁))‖ ^ 2) (Icc T₁ (T₁ + T₂)) volume :=
      hmp'.integrable_comp_of_integrable hi2
    exact ⟨hi1.congr_fun (fun t ht ↦ by simp [u, ht.2]) measurableSet_Icc,
      (hi2c.mono_set hsub2).congr_fun (fun t ht ↦ by simp [u, not_le.2 ht.1]) measurableSet_Ioc⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hrhs_int := nsRHS2D_integrableOn hL (ν := ν) hM
    (hcont.aestronglyMeasurable measurableSet_Icc) hmeas hint hfm hfi
  refine ⟨hT, by simp [hT₁, hu10], fun t ht ↦ ?_, hcont, hh2, hmeas, hint, fun t ht ↦ ?_⟩
  · by_cases hle : t ≤ T₁
    · simpa [hle] using hsol1 t ⟨ht.1, hle⟩
    · simpa [hle] using hsol2 (t - T₁) ⟨sub_nonneg.2 (le_of_not_ge hle), sub_le_iff_le_add'.2 ht.2⟩
  · by_cases hle : t ≤ T₁
    · simp only [hle, ↓reduceIte]; rw [heq1 t ⟨ht.1, hle⟩]; congr 1
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le ht.1] at hs; simp only [nsRHS2D_def, hs.2.trans hle, ↓reduceIte]
    · have hlt : T₁ < t := lt_of_not_ge hle
      have h0T1 : T₁ ∈ Icc 0 (T₁ + T₂) := ⟨hT₁, le_add_of_nonneg_right hT₂⟩
      have hI1 : ∫ s in (0 : ℝ)..T₁, nsRHS2D L hL ν f u s =
          ∫ s in (0 : ℝ)..T₁, nsRHS2D L hL ν f u₁ s :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le hT₁] at hs; simp only [nsRHS2D_def, u, hs.2, ↓reduceIte])
      have hI2 : ∫ s in T₁..t, nsRHS2D L hL ν f u s =
          ∫ τ in (0 : ℝ)..(t - T₁), nsRHS2D L hL ν (fun r ↦ f (T₁ + r)) u₂ τ := by
        rw [intervalIntegral.integral_congr_ae (g := fun s ↦
              nsRHS2D L hL ν (fun r ↦ f (T₁ + r)) u₂ (s - T₁)) (Eventually.of_forall fun s hs ↦ by
            rw [uIoc_of_le hlt.le] at hs
            simp only [nsRHS2D_def, u, not_le.2 hs.1, ↓reduceIte, add_sub_cancel]),
          intervalIntegral.integral_comp_sub_right
            (f := nsRHS2D L hL ν (fun r ↦ f (T₁ + r)) u₂) T₁, sub_self]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ii_of_icc hrhs_int (left_mem_Icc.2 hT) h0T1 hT₁) (ii_of_icc hrhs_int h0T1 ht hlt.le),
        hI1, hI2, ← add_assoc, ← heq1 T₁ ⟨hT₁, le_rfl⟩,
        ← heq2 (t - T₁) ⟨sub_nonneg.2 hlt.le, sub_le_iff_le_add'.2 ht.2⟩]
      simp only [hle, ↓reduceIte]

/-- Weak `L²` 2D periodic Navier--Stokes solution predicate on `[0, T]`. -/
def WeakNSSol2D (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (ν T : ℝ)
    (u₀ : PeriodicVecField2D L 0) (f : ℝ → PeriodicVecField2D L 0)
    (u : ℝ → PeriodicVecField2D L 0) : Prop :=
  0 ≤ T ∧ u 0 = u₀ ∧ (∀ t ∈ Icc 0 T, IsSolenoidal2D (u t)) ∧ ContinuousOn u (Icc 0 T) ∧
  (∀ᵐ t ∂volume.restrict (Icc 0 T), HasH1Reg2D (u t)) ∧
  AEStronglyMeasurable (fun t ↦ toH1 (u t)) (volume.restrict (Icc 0 T)) ∧
  IntegrableOn (fun t ↦ ‖toH1 (u t)‖ ^ 2) (Icc 0 T) volume ∧
  ∀ t ∈ Icc 0 T, inclusionVec2D (by norm_num : (-1 : ℝ) ≤ 0) (u t) =
    inclusionVec2D (by norm_num : (-1 : ℝ) ≤ 0) u₀ + ∫ s in (0 : ℝ)..t, nsWeakRHS2D L hL ν f u s
theorem weakNSSol2D_def (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (ν T : ℝ)
    (u₀ : PeriodicVecField2D L 0) (f : ℝ → PeriodicVecField2D L 0)
    (u : ℝ → PeriodicVecField2D L 0) : WeakNSSol2D L hL ν T u₀ f u =
    (0 ≤ T ∧ u 0 = u₀ ∧ (∀ t ∈ Icc 0 T, IsSolenoidal2D (u t)) ∧ ContinuousOn u (Icc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasH1Reg2D (u t)) ∧
      AEStronglyMeasurable (fun t ↦ toH1 (u t)) (volume.restrict (Icc 0 T)) ∧
      IntegrableOn (fun t ↦ ‖toH1 (u t)‖ ^ 2) (Icc 0 T) volume ∧
      ∀ t ∈ Icc 0 T, inclusionVec2D (by norm_num : (-1 : ℝ) ≤ 0) (u t) =
        inclusionVec2D (by norm_num : (-1 : ℝ) ≤ 0) u₀ +
          ∫ s in (0 : ℝ)..t, nsWeakRHS2D L hL ν f u s) := by rfl
@[simp, grind =] theorem weakNSSol2D_iff (L : Fin 2 → ℝ) (hL : ∀ j, 0 < L j) (ν T : ℝ)
    (u₀ : PeriodicVecField2D L 0) (f : ℝ → PeriodicVecField2D L 0)
    (u : ℝ → PeriodicVecField2D L 0) : WeakNSSol2D L hL ν T u₀ f u ↔
    0 ≤ T ∧ u 0 = u₀ ∧ (∀ t ∈ Icc 0 T, IsSolenoidal2D (u t)) ∧ ContinuousOn u (Icc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasH1Reg2D (u t)) ∧
      AEStronglyMeasurable (fun t ↦ toH1 (u t)) (volume.restrict (Icc 0 T)) ∧
      IntegrableOn (fun t ↦ ‖toH1 (u t)‖ ^ 2) (Icc 0 T) volume ∧
      ∀ t ∈ Icc 0 T, inclusionVec2D (by norm_num : (-1 : ℝ) ≤ 0) (u t) =
        inclusionVec2D (by norm_num : (-1 : ℝ) ≤ 0) u₀ +
          ∫ s in (0 : ℝ)..t, nsWeakRHS2D L hL ν f u s := Iff.rfl

/-- Restricting a weak `L²` 2D Navier--Stokes solution from `[0, T]` to `[0, T']`. -/
theorem WeakNSSol2D.mono {T' : ℝ} {u₀ : PeriodicVecField2D L 0} {f u : ℝ → PeriodicVecField2D L 0}
    (h : WeakNSSol2D L hL ν T u₀ f u) (h0 : 0 ≤ T') (hT' : T' ≤ T) :
    WeakNSSol2D L hL ν T' u₀ f u :=
  have hsub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc le_rfl hT'
  ⟨h0, h.2.1, fun t ht ↦ h.2.2.1 t (hsub ht), h.2.2.2.1.mono hsub,
    ae_restrict_of_ae_restrict_of_subset hsub h.2.2.2.2.1,
    h.2.2.2.2.2.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    h.2.2.2.2.2.2.1.mono_set hsub, fun t ht ↦ h.2.2.2.2.2.2.2 t (hsub ht)⟩

/-- The identically zero curve is a weak `L²` 2D Navier--Stokes solution on `[0, T]`. -/
theorem WeakNSSol2D.zero (hT : 0 ≤ T) : WeakNSSol2D L hL ν T 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨hT, rfl, fun _ _ ↦ isSolenoidal2D_zero, continuousOn_const,
    Eventually.of_forall fun _ ↦ hasH1Reg2D_zero, aestronglyMeasurable_const, by simp,
    fun _ _ ↦ by
      have h0 : weakConvectDual2D L hL 0 0 = 0 := vecField2D_ext fun _ _ ↦ by simp
      simp [nsWeakRHS2D_def, h0]⟩

/-- Every strong `H¹` 2D Navier--Stokes solution is a weak `L²` solution under `H¹ ↪ L²`. -/
theorem StrongNSSol2D.toWeakNSSol2D {u₀ : PeriodicVecField2D L 1} {f : ℝ → PeriodicVecField2D L 0}
    {u : ℝ → PeriodicVecField2D L 1} (h : StrongNSSol2D L hL ν T u₀ f u)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    WeakNSSol2D L hL ν T (inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) u₀) f
      (fun t ↦ inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u t)) := by
  obtain ⟨hT, hu0, hsol, hcont, hh2, hm2, hi2, heq⟩ := h
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hrhs_int := nsRHS2D_integrableOn hL (ν := ν) hM
    (hcont.aestronglyMeasurable measurableSet_Icc) hm2 hi2 hfm hfi
  refine ⟨hT, by simp [hu0], fun t ht ↦ (hsol t ht).inclusionVec _,
    incl01.continuous.comp_continuousOn hcont,
    Eventually.of_forall fun t ↦ (hasH1Reg2D_iff _).2 ⟨u t, rfl⟩,
    (hcont.aestronglyMeasurable measurableSet_Icc).congr
      (Eventually.of_forall fun t ↦ (toH1_inclusionVec (u t)).symm),
    (hcont.norm.pow 2).integrableOn_Icc.congr_fun
      (fun t _ ↦ by simp [toH1_inclusionVec]) measurableSet_Icc, fun t ht ↦ ?_⟩
  have h1 := congrArg inclM10 (heq t ht)
  rw [map_add, ← inclM10.intervalIntegral_comp_comm
    (ii_of_icc hrhs_int (left_mem_Icc.2 hT) ht ht.1)] at h1
  rw [h1]; congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hh2] with s hs hmem
  rw [uIoc_of_le ht.1] at hmem; have hsT : s ∈ Icc 0 T := ⟨hmem.1.le, hmem.2.trans ht.2⟩
  exact inclusionVec2D_nsRHS2D_eq_nsWeakRHS2D (hs hsT) ((isSolenoidal2D_iff _).1 (hsol s hsT)).2.2

/-- **Leray weak integral formulation** for a weak `L²` solution against solenoidal `φ ∈ H¹`. -/
theorem WeakNSSol2D.weakForm {u₀ : PeriodicVecField2D L 0} {f u : ℝ → PeriodicVecField2D L 0}
    (h : WeakNSSol2D L hL ν T u₀ f u)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume)
    {φ : PeriodicVecField2D L 1} (hφ : IsSolenoidal2D φ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (⟪u t, inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) φ⟫_ℂ).re =
      (⟪u₀, inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) φ⟫_ℂ).re +
        ∫ s in (0 : ℝ)..t,
          (-ν * (∑ i : Fin 2, ∑ j : Fin 2,
              (⟪partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (toH1 (u s) i)),
                partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (φ i))⟫_ℂ).re) -
            weakConvectForm2D L hL (toH1 (u s)) (toH1 (u s)) φ +
            (⟪f s, inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) φ⟫_ℂ).re) := by
  obtain ⟨hT, _, _, hcont, _, hm1, hi1, heq⟩ := h
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hrhs := nsWeakRHS2D_sq_integrableOn hL (ν := ν) hM hm1 hi1 hfm hfi
  have h1 := congrArg (reDualPairCLM2D φ) (heq t ht)
  rw [map_add, ← (reDualPairCLM2D φ).intervalIntegral_comp_comm
    (ii_of_icc (int_of_sq hrhs.1 hrhs.2) (left_mem_Icc.2 hT) ht ht.1)] at h1
  simp only [reDualPairCLM2D, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    dualPairH1_inclusionVec_left] at h1
  obtain ⟨_, hφm, hφd⟩ := (isSolenoidal2D_iff _).1 hφ
  rw [h1]; congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [nsWeakRHS2D_def, dualPairH1_add_left, dualPairH1_sub_left, Complex.add_re,
    Complex.sub_re, dualPairH1_smul_left, map_neg, Complex.conj_ofReal,
    show -(ν : ℂ) = ((-ν : ℝ) : ℂ) by simp, Complex.re_ofReal_mul,
    dualPairH1_lerayProj2D_left, lerayProj2D_eq_self L 1 hφm hφd,
    re_dualPairH1_weakConvectDual2D, dualPairH1_inclusionVec_left,
    re_inner_lerayProj2D_eq L 0 (f s) (hφm.inclusionVec _) (hφd.inclusionVec _)]
  exact congrArg (fun x ↦ -ν * x - weakConvectForm2D L hL (toH1 (u s)) (toH1 (u s)) φ +
    (⟪f s, incl01 φ⟫_ℂ).re) (dualPairH1_vecNegLaplacian2D_re (toH1 (u s)) φ)

/-- **Leray weak integral formulation** for a strong `H¹` solution against solenoidal `φ ∈ H¹`. -/
theorem StrongNSSol2D.weakForm {u₀ : PeriodicVecField2D L 1} {f : ℝ → PeriodicVecField2D L 0}
    {u : ℝ → PeriodicVecField2D L 1} (h : StrongNSSol2D L hL ν T u₀ f u)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume)
    {φ : PeriodicVecField2D L 1} (hφ : IsSolenoidal2D φ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (⟪inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u t),
        inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) φ⟫_ℂ).re =
      (⟪inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) u₀,
          inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) φ⟫_ℂ).re +
        ∫ s in (0 : ℝ)..t,
          (-ν * (∑ i : Fin 2, ∑ j : Fin 2,
              (⟪partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (u s i)),
                partialDeriv2D L j 0 (inclusion (by norm_num : (0 : ℝ) + 1 ≤ 1) (φ i))⟫_ℂ).re) -
            weakConvectForm2D L hL (u s) (u s) φ +
            (⟪f s, inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) φ⟫_ℂ).re) := by
  simpa only [toH1_inclusionVec] using (h.toWeakNSSol2D hfm hfi).weakForm hfm hfi hφ ht

end Solutions

/-! ### 4. Lions--Magenes Identities and Navier--Stokes Energy Balances -/

section LionsMagenes
variable {L : Fin 2 → ℝ} {hL : ∀ j, 0 < L j} {ν T : ℝ}

private lemma lm_limit_ac (hT : 0 ≤ T) {F G B : ℝ → ℝ} {F_N G_N : ℕ → ℝ → ℝ}
    (hG : IntegrableOn G (Icc 0 T) volume) (hB : IntegrableOn B (Icc 0 T) volume)
    (htF : ∀ t ∈ Icc 0 T, Tendsto (fun N ↦ F_N N t - F_N N 0) atTop (𝓝 (F t - F 0)))
    (hN : ∀ t ∈ Icc 0 T, ∀ N, F_N N t - F_N N 0 = 2 * ∫ s in (0 : ℝ)..t, G_N N s)
    (hGm : ∀ N, AEStronglyMeasurable (G_N N) (volume.restrict (Icc 0 T)))
    (hbd : ∀ N, ∀ s, ‖G_N N s‖ ≤ B s) (hpt : ∀ s, Tendsto (fun N ↦ G_N N s) atTop (𝓝 (G s))) :
    (∀ t ∈ Icc 0 T, F t = F 0 + 2 * ∫ s in (0 : ℝ)..t, G s) ∧
    AbsolutelyContinuousOnInterval F 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt F (2 * G t) t := by
  have hint : ∀ t ∈ Icc 0 T, F t = F 0 + 2 * ∫ s in (0 : ℝ)..t, G s := fun t ht ↦ by
    have hsub := Ioc_subset_Icc_self.trans (Icc_subset_Icc (le_refl (0 : ℝ)) ht.2)
    have hdct : Tendsto (fun N ↦ ∫ s in (0 : ℝ)..t, G_N N s) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, G s)) := by
      simp_rw [intervalIntegral.integral_of_le ht.1]
      exact tendsto_integral_of_dominated_convergence B
        (fun N ↦ (hGm N).mono_measure (Measure.restrict_mono hsub le_rfl)) (hB.mono_set hsub)
        (fun N ↦ Eventually.of_forall (hbd N)) (Eventually.of_forall hpt)
    linarith [tendsto_nhds_unique (htF t ht) ((hdct.const_mul 2).congr fun N ↦ (hN t ht N).symm)]
  have hac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT (hG.const_mul 2)).2 fun t ht ↦ by rw [intervalIntegral.integral_const_mul]; exact hint t ht
  exact ⟨hint, hac.1, hac.2⟩

/-- **2D Fourier Lions--Magenes `L²` Energy Identity**: for
`u ∈ C([0, T]; L²) ∩ L²(0, T; H¹)` and `g ∈ L²(0, T; H⁻¹)` solving `∂_t u = g` in `H⁻¹`,
`t ↦ ‖u(t)‖_{L²}²` is AC on `[0, T]` with a.e. derivative `2 Re ⟨g(t), u(t)⟩_{H⁻¹, H¹}`. -/
theorem lions_magenes_L2_2D (hT : 0 ≤ T)
    {u : ℝ → PeriodicVecField2D L 0} {g : ℝ → PeriodicVecField2D L (-1)}
    (hcont : ContinuousOn u (Icc 0 T)) (hh1 : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasH1Reg2D (u t))
    (hmeas_u : AEStronglyMeasurable (fun t ↦ toH1 (u t)) (volume.restrict (Icc 0 T)))
    (hint_u : IntegrableOn (fun t ↦ ‖toH1 (u t)‖ ^ 2) (Icc 0 T) volume)
    (hmeas_g : AEStronglyMeasurable g (volume.restrict (Icc 0 T)))
    (hint_g : IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Icc 0 T) volume)
    (heq : ∀ t ∈ Icc 0 T, inclusionVec2D (by norm_num : (-1 : ℝ) ≤ 0) (u t) =
      inclusionVec2D (by norm_num : (-1 : ℝ) ≤ 0) (u 0) + ∫ s in (0 : ℝ)..t, g s) :
    (∀ t ∈ Icc 0 T, ‖u t‖ ^ 2 =
      ‖u 0‖ ^ 2 + 2 * ∫ s in (0 : ℝ)..t, (dualPairH1 (g s) (toH1 (u s))).re) ∧
    AbsolutelyContinuousOnInterval (fun t ↦ ‖u t‖ ^ 2) 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ ‖u s‖ ^ 2) (2 * (dualPairH1 (g t) (toH1 (u t))).re) t := by
  have hg_int := int_of_sq hmeas_g hint_g
  refine lm_limit_ac hT (F_N := fun N t ↦ ‖galerkinProj2D L 0 N (u t)‖ ^ 2)
    (G_N := fun N s ↦ (dualPairH1 (g s) (galerkinProj2D L 1 N (toH1 (u s)))).re)
    (B := (fun s ↦ ‖g s‖ ^ 2) + fun s ↦ ‖toH1 (u s)‖ ^ 2)
    (int_dualPair hmeas_g hint_g hmeas_u hint_u) (hint_g.add hint_u)
    (fun t _ ↦ ((tendsto_galerkinProj2D L 0 (u t)).norm.pow 2).sub
      ((tendsto_galerkinProj2D L 0 (u 0)).norm.pow 2))
    (fun t ht N ↦ ?_)
    (fun N ↦ (Complex.reCLM.continuous.comp (continuous_dualPairH1 L)).comp_aestronglyMeasurable
      (hmeas_g.prodMk ((galerkinProj2D L 1 N).continuous.comp_aestronglyMeasurable hmeas_u)))
    (fun N s ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs]
      have := ((Complex.abs_re_le_norm _).trans
        (norm_dualPairH1_le (g s) (galerkinProj2D L 1 N (toH1 (u s))))).trans
        (mul_le_mul_of_nonneg_left (norm_galerkinProj2D_le L 1 N _) (norm_nonneg _))
      nlinarith [sq_nonneg (‖g s‖ - ‖toH1 (u s)‖)])
    (fun s ↦ ((Complex.reCLM.continuous.comp (continuous_dualPairH1 L)).tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_galerkinProj2D L 1 (toH1 (u s)))))
  rw [norm_sq_galerkinProj2D, norm_sq_galerkinProj2D, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl (fun k _ ↦ by simp only [Real.rpow_zero, mul_one]; ring :
      ∀ k ∈ modeBox 2 N, _ = boxVol L * ((‖((u t) 0).coeff k‖ ^ 2 + ‖((u t) 1).coeff k‖ ^ 2) -
        (‖((u 0) 0).coeff k‖ ^ 2 + ‖((u 0) 1).coeff k‖ ^ 2))),
    box_norm_sq_sub_2D hT hcont hg_int (coeff_eq_add_int hT _ hg_int heq)
      (fun _ ↦ boxVol L) (modeBox 2 N) ht]
  congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hh1] with s hs hmem
  rw [uIoc_of_le ht.1] at hmem; have hreg := hs ⟨hmem.1.le, hmem.2.trans ht.2⟩
  rw [dualPairH1_def, tsum_eq_sum (s := modeBox 2 N) (fun k hk ↦ by simp [hk]), Complex.re_sum]
  exact Finset.sum_congr rfl fun k hk ↦ by
    simp only [galerkinProj2D_coeff, hk, ↓reduceIte, toH1_coeff hreg, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring

/-- **2D Fourier Lions--Magenes `H¹` Gradient Energy Identity**: for
`u ∈ C([0, T]; H¹) ∩ L²(0, T; H²)` and `g ∈ L²(0, T; L²)` solving `∂_t u = g` in `L²`,
`t ↦ ‖∇u(t)‖_{L²}²` is AC on `[0, T]` with a.e. derivative `2 Re ⟨-Δ u(t), g(t)⟩_{L²}`. -/
theorem lions_magenes_H1_2D (hT : 0 ≤ T)
    {u : ℝ → PeriodicVecField2D L 1} {g : ℝ → PeriodicVecField2D L 0}
    (hcont : ContinuousOn u (Icc 0 T)) (hh2 : ∀ᵐ t ∂volume.restrict (Icc 0 T), HasH2Reg2D (u t))
    (hmeas_u : AEStronglyMeasurable (fun t ↦ toH2 (u t)) (volume.restrict (Icc 0 T)))
    (hint_u : IntegrableOn (fun t ↦ ‖toH2 (u t)‖ ^ 2) (Icc 0 T) volume)
    (hmeas_g : AEStronglyMeasurable g (volume.restrict (Icc 0 T)))
    (hint_g : IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Icc 0 T) volume)
    (heq : ∀ t ∈ Icc 0 T, inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u t) =
      inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u 0) + ∫ s in (0 : ℝ)..t, g s) :
    (∀ t ∈ Icc 0 T, vecGradNormSq2D (u t) = vecGradNormSq2D (u 0) + 2 * ∫ s in (0 : ℝ)..t,
      (⟪vecNegLaplacian2D L 0
          (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 (u s))), g s⟫_ℂ).re) ∧
    AbsolutelyContinuousOnInterval (fun t ↦ vecGradNormSq2D (u t)) 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (fun s ↦ vecGradNormSq2D (u s))
      (2 * (⟪vecNegLaplacian2D L 0
        (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 (u t))), g t⟫_ℂ).re) t := by
  have hg_int := int_of_sq hmeas_g hint_g
  have hlap := aem_sq_le (lap0CLM2D L) norm_lap0CLM2D_le hmeas_u hint_u
  have htend_g (w : PeriodicVecField2D L 1) :
      Tendsto (fun N ↦ vecGradNormSq2D (galerkinProj2D L 1 N w)) atTop (𝓝 (vecGradNormSq2D w)) := by
    have heq_g (z : PeriodicVecField2D L 1) : vecGradNormSq2D z = ‖z‖ ^ 2 - ‖incl01 z‖ ^ 2 := by
      linarith [norm_sq_h1_eq_l2_add_grad z]
    simp_rw [heq_g, inclusionVec_galerkinProj2D]
    exact ((tendsto_galerkinProj2D L 1 w).norm.pow 2).sub
      ((tendsto_galerkinProj2D L 0 (incl01 w)).norm.pow 2)
  refine lm_limit_ac hT (F_N := fun N t ↦ vecGradNormSq2D (galerkinProj2D L 1 N (u t)))
    (G_N := fun N s ↦ (⟪galerkinProj2D L 0 N (lap0CLM2D L (toH2 (u s))), g s⟫_ℂ).re)
    (B := (fun s ↦ ‖lap0CLM2D L (toH2 (u s))‖ ^ 2) + fun s ↦ ‖g s‖ ^ 2)
    (int_re_inner hlap.1 hlap.2 hmeas_g hint_g) (hlap.2.add hint_g)
    (fun t _ ↦ (htend_g (u t)).sub (htend_g (u 0))) (fun t ht N ↦ ?_)
    (fun N ↦ (Complex.reCLM.continuous.comp continuous_inner).comp_aestronglyMeasurable
      (((galerkinProj2D L 0 N).continuous.comp_aestronglyMeasurable hlap.1).prodMk hmeas_g))
    (fun N s ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs]
      have := (re_inner_le_mul (galerkinProj2D L 0 N (lap0CLM2D L (toH2 (u s)))) (g s)).trans
        (mul_le_mul_of_nonneg_right (norm_galerkinProj2D_le L 0 N _) (norm_nonneg _))
      nlinarith [sq_nonneg (‖lap0CLM2D L (toH2 (u s))‖ - ‖g s‖)])
    (fun _ ↦ (Complex.reCLM.continuous.tendsto _).comp
      ((tendsto_galerkinProj2D L 0 _).inner tendsto_const_nhds))
  rw [vecGradNormSq2D_galerkinProj2D, vecGradNormSq2D_galerkinProj2D, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl (fun k _ ↦ by ring : ∀ k ∈ modeBox 2 N, _ = (boxVol L * freqSq L k) *
      ((‖((u t) 0).coeff k‖ ^ 2 + ‖((u t) 1).coeff k‖ ^ 2) -
        (‖((u 0) 0).coeff k‖ ^ 2 + ‖((u 0) 1).coeff k‖ ^ 2))),
    box_norm_sq_sub_2D hT hcont hg_int (coeff_eq_add_int hT _ hg_int heq)
      (fun k ↦ boxVol L * freqSq L k) (modeBox 2 N) ht]
  congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hh2] with s hs hmem
  rw [uIoc_of_le ht.1] at hmem; have hreg := hs ⟨hmem.1.le, hmem.2.trans ht.2⟩
  have h := (Complex.reCLM.hasSum
    (hasSum_vec2D_inner (galerkinProj2D L 0 N (lap0CLM2D L (toH2 (u s)))) (g s))).unique <|
    hasSum_sum_of_ne_finset_zero (s := modeBox 2 N) fun k hk ↦ by simp [hk]
  rw [Complex.reCLM_apply] at h; rw [h]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Real.rpow_zero, mul_one, Complex.reCLM_apply, galerkinProj2D_coeff, hk, ↓reduceIte,
    ContinuousLinearMap.comp_apply, vecNegLaplacian2D_coeff, inclusionVec2D_apply, inclusion_coeff,
    toH2_coeff hreg, map_mul, Complex.conj_ofReal, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma re_dualPairH1_nsWeakRHS2D_self {f u : ℝ → PeriodicVecField2D L 0} {τ : ℝ}
    (hreg : HasH1Reg2D (u τ)) (hsol : IsSolenoidal2D (u τ)) :
    (dualPairH1 (nsWeakRHS2D L hL ν f u τ) (toH1 (u τ))).re =
      -ν * vecGradNormSq2D (toH1 (u τ)) + (⟪u τ, f τ⟫_ℂ).re := by
  obtain ⟨_, hsm, hsd⟩ := (isSolenoidal2D_iff _).1 hsol
  obtain ⟨h1r, h1m, h1d⟩ := (isSolenoidal2D_iff _).1 (isSolenoidal2D_toH1 hreg hsol)
  rw [nsWeakRHS2D_def, dualPairH1_add_left, dualPairH1_sub_left, Complex.add_re,
    Complex.sub_re, dualPairH1_smul_left, map_neg, Complex.conj_ofReal,
    show -(ν : ℂ) = ((-ν : ℝ) : ℂ) by simp, Complex.re_ofReal_mul,
    dualPairH1_lerayProj2D_left, lerayProj2D_eq_self L 1 h1m h1d,
    re_dualPairH1_weakConvectDual2D, weakConvectForm2D_self L hL h1r h1d, sub_zero,
    dualPairH1_inclusionVec_left, inclusionVec_toH1 hreg,
    re_inner_lerayProj2D_eq L 0 (f τ) hsm hsd, re_inner_comm]
  exact congrArg (fun x ↦ -ν * x + (⟪u τ, f τ⟫_ℂ).re) (dualPairH1_vecNegLaplacian2D_self _)

/-- **Exact `L²` Energy Identity for Weak `L²` 2D Navier--Stokes Solutions**. -/
theorem WeakNSSol2D.l2_energy_eq {u₀ : PeriodicVecField2D L 0}
    {f u : ℝ → PeriodicVecField2D L 0} (h : WeakNSSol2D L hL ν T u₀ f u)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖u t‖ ^ 2 + 2 * ν * ∫ τ in s..t, vecGradNormSq2D (toH1 (u τ)) =
        ‖u s‖ ^ 2 + 2 * ∫ τ in s..t, (⟪u τ, f τ⟫_ℂ).re) ∧
    AbsolutelyContinuousOnInterval (fun t ↦ ‖u t‖ ^ 2) 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (fun r ↦ ‖u r‖ ^ 2)
      (2 * (-ν * vecGradNormSq2D (toH1 (u t)) + (⟪u t, f t⟫_ℂ).re)) t := by
  obtain ⟨hT, hu0, hsol, hcont, hh1, hm1, hi1, heq⟩ := h
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hrhs := nsWeakRHS2D_sq_integrableOn hL (ν := ν) hM hm1 hi1 hfm hfi
  have hlm := lions_magenes_L2_2D hT hcont hh1 hm1 hi1 hrhs.1 hrhs.2 fun t ht ↦ hu0.symm ▸ heq t ht
  have hae : ∀ᵐ τ ∂volume.restrict (Icc 0 T),
      (dualPairH1 (nsWeakRHS2D L hL ν f u τ) (toH1 (u τ))).re =
        -ν * vecGradNormSq2D (toH1 (u τ)) + (⟪u τ, f τ⟫_ℂ).re := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hh1] with τ hτ hreg
    exact re_dualPairH1_nsWeakRHS2D_self hreg (hsol τ hτ)
  have hsub := subinterval_of_zero_int hT (int_dualPair hrhs.1 hrhs.2 hm1 hi1) hlm.1 hae
  have hgi := int_vecGradNormSq2D hm1 hi1
  have huf := int_re_inner (hcont.aestronglyMeasurable measurableSet_Icc)
    (hcont.norm.pow 2).integrableOn_Icc hfm hfi
  refine ⟨fun s hs t ht hst ↦ ?_, hlm.2.1, ?_⟩
  · have hst' := hsub s hs t ht hst
    rw [intervalIntegral.integral_add ((ii_of_icc hgi hs ht hst).const_mul (-ν))
      (ii_of_icc huf hs ht hst), intervalIntegral.integral_const_mul] at hst'; linarith
  · filter_upwards [hlm.2.2, hae] with t hd heq'; rwa [heq'] at hd

/-- **Exact `L²` Energy Identity for Strong `H¹` 2D Navier--Stokes Solutions**. -/
theorem StrongNSSol2D.l2_energy_eq {u₀ : PeriodicVecField2D L 1}
    {f : ℝ → PeriodicVecField2D L 0} {u : ℝ → PeriodicVecField2D L 1}
    (h : StrongNSSol2D L hL ν T u₀ f u)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u t)‖ ^ 2 +
          2 * ν * ∫ τ in s..t, vecGradNormSq2D (u τ) =
        ‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u s)‖ ^ 2 +
          2 * ∫ τ in s..t, (⟪inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u τ), f τ⟫_ℂ).re) ∧
    AbsolutelyContinuousOnInterval
      (fun t ↦ ‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u t)‖ ^ 2) 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun r ↦ ‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u r)‖ ^ 2)
        (2 * (-ν * vecGradNormSq2D (u t) +
          (⟪inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u t), f t⟫_ℂ).re)) t := by
  simpa only [toH1_inclusionVec] using (h.toWeakNSSol2D hfm hfi).l2_energy_eq hfm hfi

/-- **Exact `H¹` Enstrophy Identity for Strong `H¹` 2D Navier--Stokes Solutions**:
the 2D convective term vanishes identically by `re_inner_vecConvect2D_negLaplacian_eq_zero`. -/
theorem StrongNSSol2D.grad_energy_eq {u₀ : PeriodicVecField2D L 1}
    {f : ℝ → PeriodicVecField2D L 0} {u : ℝ → PeriodicVecField2D L 1}
    (h : StrongNSSol2D L hL ν T u₀ f u)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      vecGradNormSq2D (u t) + 2 * ν * ∫ τ in s..t,
          ‖vecNegLaplacian2D L 0
            (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 (u τ)))‖ ^ 2 =
        vecGradNormSq2D (u s) + 2 * ∫ τ in s..t,
          (⟪vecNegLaplacian2D L 0
              (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 (u τ))), f τ⟫_ℂ).re) ∧
    AbsolutelyContinuousOnInterval (fun t ↦ vecGradNormSq2D (u t)) 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (fun r ↦ vecGradNormSq2D (u r))
      (2 * (-ν * ‖vecNegLaplacian2D L 0
            (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 (u t)))‖ ^ 2 +
        (⟪vecNegLaplacian2D L 0
            (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 (u t))), f t⟫_ℂ).re)) t := by
  obtain ⟨hT, hu0, hsol, hcont, hh2, hm2, hi2, heq⟩ := h
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hrhs := nsRHS2D_sq_integrableOn hL (ν := ν) hM
    (hcont.aestronglyMeasurable measurableSet_Icc) hm2 hi2 hfm hfi
  have hlm := lions_magenes_H1_2D hT hcont hh2 hm2 hi2 hrhs.1 hrhs.2 fun t ht ↦ hu0.symm ▸ heq t ht
  have hlap := aem_sq_le (lap0CLM2D L) norm_lap0CLM2D_le hm2 hi2
  have hae : ∀ᵐ τ ∂volume.restrict (Icc 0 T),
      (⟪lap0CLM2D L (toH2 (u τ)), nsRHS2D L hL ν f u τ⟫_ℂ).re =
        -ν * ‖lap0CLM2D L (toH2 (u τ))‖ ^ 2 + (⟪lap0CLM2D L (toH2 (u τ)), f τ⟫_ℂ).re := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hh2] with τ hτ hreg
    set A := lap0CLM2D L (toH2 (u τ))
    obtain ⟨h2r, _, h2d⟩ := (isSolenoidal2D_iff _).1 (isSolenoidal2D_toH2 hreg (hsol τ hτ))
    have hAm : IsZeroMeanVec2D A := isZeroMeanVec_vecNegLaplacian2D L 0 _
    have hAd : IsDivFreeCoeff2D A := isDivFreeCoeff_vecNegLaplacian2D L 0 (h2d.inclusionVec _)
    have hvisc : (⟪A, -(ν : ℂ) • A⟫_ℂ).re = -ν * ‖A‖ ^ 2 := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
    have hconv0 : (⟪A, lerayProj2D L 0 (vecConvect2D L hL (u τ) (toH2 (u τ)))⟫_ℂ).re = 0 := by
      rw [re_inner_comm, re_inner_lerayProj2D_eq L 0 _ hAm hAd,
        show vecConvect2D L hL (u τ) (toH2 (u τ)) =
          vecConvect2D L hL (inclusionVec2D (by norm_num : (1 : ℝ) ≤ 2) (toH2 (u τ)))
            (toH2 (u τ)) by rw [inclusionVec_toH2 hreg]]
      exact re_inner_vecConvect2D_negLaplacian_eq_zero L hL h2r h2d
    rw [nsRHS2D_def]
    change (⟪A, -(ν : ℂ) • A - lerayProj2D L 0 (vecConvect2D L hL (u τ) (toH2 (u τ))) +
      lerayProj2D L 0 (f τ)⟫_ℂ).re = _
    rw [inner_add_right, inner_sub_right, Complex.add_re, Complex.sub_re, hvisc, hconv0, sub_zero,
      re_inner_comm, re_inner_lerayProj2D_eq L 0 _ hAm hAd, re_inner_comm]
  have hsub := subinterval_of_zero_int hT (int_re_inner hlap.1 hlap.2 hrhs.1 hrhs.2) hlm.1 hae
  have hAf := int_re_inner hlap.1 hlap.2 hfm hfi
  refine ⟨fun s hs t ht hst ↦ ?_, hlm.2.1, ?_⟩
  · have hst' := hsub s hs t ht hst
    rw [intervalIntegral.integral_add ((ii_of_icc hlap.2 hs ht hst).const_mul (-ν))
      (ii_of_icc hAf hs ht hst), intervalIntegral.integral_const_mul] at hst'
    change vecGradNormSq2D (u t) + 2 * ν * ∫ τ in s..t, ‖lap0CLM2D L (toH2 (u τ))‖ ^ 2 =
      vecGradNormSq2D (u s) + 2 * ∫ τ in s..t, (⟪lap0CLM2D L (toH2 (u τ)), f τ⟫_ℂ).re; linarith
  · filter_upwards [hlm.2.2, hae] with t hd heq'
    change HasDerivAt (fun r ↦ vecGradNormSq2D (u r))
      (2 * (⟪lap0CLM2D L (toH2 (u t)), nsRHS2D L hL ν f u t⟫_ℂ).re) t at hd; rwa [heq'] at hd

private lemma re_dualPair_nsWeakRHS2D_diff {f₁ f₂ u₁ u₂ : ℝ → PeriodicVecField2D L 0} {τ : ℝ}
    (h1 : HasH1Reg2D (u₁ τ)) (h2 : HasH1Reg2D (u₂ τ))
    (hs1 : IsSolenoidal2D (u₁ τ)) (hs2 : IsSolenoidal2D (u₂ τ)) :
    (dualPairH1 (nsWeakRHS2D L hL ν f₁ u₁ τ - nsWeakRHS2D L hL ν f₂ u₂ τ)
      (toH1 (u₁ τ - u₂ τ))).re =
      -ν * vecGradNormSq2D (toH1 (u₁ τ - u₂ τ)) + (⟪u₁ τ - u₂ τ, f₁ τ - f₂ τ⟫_ℂ).re +
        weakConvectForm2D L hL (toH1 (u₁ τ - u₂ τ)) (toH1 (u₁ τ - u₂ τ))
          (toH1 (u₁ τ)) := by
  set U₁ := toH1 (u₁ τ); set U₂ := toH1 (u₂ τ); set E := U₁ - U₂
  have hE_eq : toH1 (u₁ τ - u₂ τ) = E := toH1_sub h1 h2
  obtain ⟨_, hs1m, hs1d⟩ := (isSolenoidal2D_iff _).1 hs1
  obtain ⟨_, hs2m, hs2d⟩ := (isSolenoidal2D_iff _).1 hs2
  have hU1s := isSolenoidal2D_toH1 h1 hs1; have hU2s := isSolenoidal2D_toH1 h2 hs2
  obtain ⟨hU2r, _, hU2d⟩ := (isSolenoidal2D_iff _).1 hU2s
  obtain ⟨hEr, hEm, hEd⟩ := (isSolenoidal2D_iff _).1 (hU1s.sub hU2s)
  have hE0 : incl01 E = u₁ τ - u₂ τ := by rw [← hE_eq, inclusionVec_toH1 (h1.sub h2)]
  have hdiff : nsWeakRHS2D L hL ν f₁ u₁ τ - nsWeakRHS2D L hL ν f₂ u₂ τ =
      -(ν : ℂ) • lapM1CLM2D L E -
        lerayProj2D L (-1) (weakConvectDual2D L hL U₁ U₁ - weakConvectDual2D L hL U₂ U₂) +
        inclM10 (lerayProj2D L 0 (f₁ τ - f₂ τ)) := by
    rw [nsWeakRHS2D_def, nsWeakRHS2D_def]
    change (-(ν : ℂ) • lapM1CLM2D L U₁ - lerayProj2D L (-1) (weakConvectDual2D L hL U₁ U₁) +
        inclM10 (lerayProj2D L 0 (f₁ τ))) -
      (-(ν : ℂ) • lapM1CLM2D L U₂ - lerayProj2D L (-1) (weakConvectDual2D L hL U₂ U₂) +
        inclM10 (lerayProj2D L 0 (f₂ τ))) = _
    simp only [E, map_sub, smul_sub]; abel
  rw [hE_eq, hdiff, dualPairH1_add_left, dualPairH1_sub_left, Complex.add_re, Complex.sub_re,
    dualPairH1_smul_left, map_neg, Complex.conj_ofReal,
    show -(ν : ℂ) = ((-ν : ℝ) : ℂ) by simp, Complex.re_ofReal_mul,
    dualPairH1_vecNegLaplacian2D_self E, dualPairH1_lerayProj2D_left,
    lerayProj2D_eq_self L 1 hEm hEd, dualPairH1_sub_left, Complex.sub_re,
    re_dualPairH1_weakConvectDual2D, re_dualPairH1_weakConvectDual2D,
    dualPairH1_inclusionVec_left, hE0,
    re_inner_lerayProj2D_eq L 0 (f₁ τ - f₂ τ) (hs1m.sub hs2m) (hs1d.sub hs2d), re_inner_comm]
  have hsplit : weakConvectForm2D L hL U₁ U₁ E - weakConvectForm2D L hL U₂ U₂ E =
      weakConvectForm2D L hL E U₁ E + weakConvectForm2D L hL U₂ E E := by
    simp only [E, weakConvectForm2D_sub_left, weakConvectForm2D_sub_mid]; ring
  rw [hsplit, weakConvectForm2D_self L hL hU2r hU2d E, add_zero]
  linarith [weakConvectForm2D_skew L hL hEr hEd U₁ E]

private lemma weak_diff_l2_energy {u₁₀ u₂₀ : PeriodicVecField2D L 0}
    {f₁ f₂ u₁ u₂ : ℝ → PeriodicVecField2D L 0}
    (h₁ : WeakNSSol2D L hL ν T u₁₀ f₁ u₁) (h₂ : WeakNSSol2D L hL ν T u₂₀ f₂ u₂)
    (hf1m : AEStronglyMeasurable f₁ (volume.restrict (Icc 0 T)))
    (hf1i : IntegrableOn (fun s ↦ ‖f₁ s‖ ^ 2) (Icc 0 T) volume)
    (hf2m : AEStronglyMeasurable f₂ (volume.restrict (Icc 0 T)))
    (hf2i : IntegrableOn (fun s ↦ ‖f₂ s‖ ^ 2) (Icc 0 T) volume) :
    IntegrableOn (fun τ ↦ -ν * vecGradNormSq2D (toH1 (u₁ τ - u₂ τ)) +
      (⟪u₁ τ - u₂ τ, f₁ τ - f₂ τ⟫_ℂ).re +
        weakConvectForm2D L hL (toH1 (u₁ τ - u₂ τ)) (toH1 (u₁ τ - u₂ τ)) (toH1 (u₁ τ)))
      (Icc 0 T) volume ∧
    (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → ‖u₁ t - u₂ t‖ ^ 2 = ‖u₁ s - u₂ s‖ ^ 2 +
      2 * ∫ τ in s..t, (-ν * vecGradNormSq2D (toH1 (u₁ τ - u₂ τ)) +
        (⟪u₁ τ - u₂ τ, f₁ τ - f₂ τ⟫_ℂ).re +
          weakConvectForm2D L hL (toH1 (u₁ τ - u₂ τ)) (toH1 (u₁ τ - u₂ τ))
            (toH1 (u₁ τ)))) ∧
    AbsolutelyContinuousOnInterval (fun t ↦ ‖u₁ t - u₂ t‖ ^ 2) 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt (fun r ↦ ‖u₁ r - u₂ r‖ ^ 2)
      (2 * (-ν * vecGradNormSq2D (toH1 (u₁ t - u₂ t)) +
        (⟪u₁ t - u₂ t, f₁ t - f₂ t⟫_ℂ).re +
          weakConvectForm2D L hL (toH1 (u₁ t - u₂ t)) (toH1 (u₁ t - u₂ t))
            (toH1 (u₁ t)))) t := by
  obtain ⟨hT, hu10, hs1, hc1, hh11, hm11, hi11, heq1⟩ := h₁
  obtain ⟨_, hu20, hs2, hc2, hh12, hm12, hi12, heq2⟩ := h₂
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  have hg1 := nsWeakRHS2D_sq_integrableOn hL (ν := ν) hM1 hm11 hi11 hf1m hf1i
  have hg2 := nsWeakRHS2D_sq_integrableOn hL (ν := ν) hM2 hm12 hi12 hf2m hf2i
  let w : ℝ → PeriodicVecField2D L 0 := fun t ↦ u₁ t - u₂ t
  let g : ℝ → PeriodicVecField2D L (-1) :=
    fun τ ↦ nsWeakRHS2D L hL ν f₁ u₁ τ - nsWeakRHS2D L hL ν f₂ u₂ τ
  have hw_toH1 : ∀ᵐ t ∂volume.restrict (Icc 0 T), toH1 (w t) = toH1 (u₁ t) - toH1 (u₂ t) :=
    (hh11.and hh12).mono fun _ ⟨a, b⟩ ↦ toH1_sub a b
  have hwm : AEStronglyMeasurable (fun t ↦ toH1 (w t)) (volume.restrict (Icc 0 T)) :=
    (hm11.sub hm12).congr (hw_toH1.mono fun _ h ↦ h.symm)
  have hwi : IntegrableOn (fun t ↦ ‖toH1 (w t)‖ ^ 2) (Icc 0 T) volume :=
    (int_sq_sub hm11 hi11 hm12 hi12).congr (hw_toH1.mono fun _ h ↦ by dsimp only [w]; rw [h])
  have hgm : AEStronglyMeasurable g (volume.restrict (Icc 0 T)) := hg1.1.sub hg2.1
  have hgi : IntegrableOn (fun τ ↦ ‖g τ‖ ^ 2) (Icc 0 T) volume :=
    int_sq_sub hg1.1 hg1.2 hg2.1 hg2.2
  have hlm := lions_magenes_L2_2D (u := w) hT (hc1.sub hc2)
    ((hh11.and hh12).mono fun _ ⟨a, b⟩ ↦ a.sub b) hwm hwi hgm hgi fun t ht ↦ by
      have h0T := left_mem_Icc.2 hT
      have e1 := hu10 ▸ heq1 t ht; have e2 := hu20 ▸ heq2 t ht
      dsimp only [w, g]; rw [map_sub, map_sub, e1, e2, intervalIntegral.integral_sub
        (ii_of_icc (int_of_sq hg1.1 hg1.2) h0T ht ht.1)
        (ii_of_icc (int_of_sq hg2.1 hg2.2) h0T ht ht.1)]; abel
  have hae : ∀ᵐ τ ∂volume.restrict (Icc 0 T), (dualPairH1 (g τ) (toH1 (w τ))).re =
      -ν * vecGradNormSq2D (toH1 (w τ)) + (⟪w τ, f₁ τ - f₂ τ⟫_ℂ).re +
        weakConvectForm2D L hL (toH1 (w τ)) (toH1 (w τ)) (toH1 (u₁ τ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hh11, hh12] with τ hτ h1 h2
    exact re_dualPair_nsWeakRHS2D_diff h1 h2 (hs1 τ hτ) (hs2 τ hτ)
  have hp_int := int_dualPair hgm hgi hwm hwi
  refine ⟨hp_int.congr hae, subinterval_of_zero_int hT hp_int hlm.1 hae, hlm.2.1, ?_⟩
  filter_upwards [hlm.2.2, hae] with t hd heq'; rwa [heq'] at hd

/-- **Exact `L²` Difference Energy Identity for Two Strong `H¹` 2D Navier--Stokes Solutions**:
`t ↦ ‖u(t) - z(t)‖_{L²}²` is AC on `[0, T]` with a.e. derivative
`2 (-ν ‖∇e‖² + Re ⟨e, f_u - f_z⟩ + b(e, e, u))`. -/
theorem StrongNSSol2D.diff_l2_energy_eq {u₀ z₀ : PeriodicVecField2D L 1}
    {f_u f_z : ℝ → PeriodicVecField2D L 0} {u z : ℝ → PeriodicVecField2D L 1}
    (hu : StrongNSSol2D L hL ν T u₀ f_u u) (hz : StrongNSSol2D L hL ν T z₀ f_z z)
    (hfum : AEStronglyMeasurable f_u (volume.restrict (Icc 0 T)))
    (hfui : IntegrableOn (fun s ↦ ‖f_u s‖ ^ 2) (Icc 0 T) volume)
    (hfzm : AEStronglyMeasurable f_z (volume.restrict (Icc 0 T)))
    (hfzi : IntegrableOn (fun s ↦ ‖f_z s‖ ^ 2) (Icc 0 T) volume) :
    (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u t - z t)‖ ^ 2 =
        ‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u s - z s)‖ ^ 2 +
          2 * ∫ τ in s..t, (-ν * vecGradNormSq2D (u τ - z τ) +
            (⟪inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u τ - z τ), f_u τ - f_z τ⟫_ℂ).re +
            weakConvectForm2D L hL (u τ - z τ) (u τ - z τ) (u τ))) ∧
    AbsolutelyContinuousOnInterval
      (fun t ↦ ‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u t - z t)‖ ^ 2) 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun r ↦ ‖inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u r - z r)‖ ^ 2)
        (2 * (-ν * vecGradNormSq2D (u t - z t) +
          (⟪inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u t - z t), f_u t - f_z t⟫_ℂ).re +
          weakConvectForm2D L hL (u t - z t) (u t - z t) (u t))) t := by
  have hw := weak_diff_l2_energy (hu.toWeakNSSol2D hfum hfui) (hz.toWeakNSSol2D hfzm hfzi)
    hfum hfui hfzm hfzi
  exact ⟨by simpa only [← map_sub, toH1_inclusionVec] using hw.2.1,
    by simpa only [← map_sub] using hw.2.2.1,
    by simpa only [← map_sub, toH1_inclusionVec] using hw.2.2.2⟩

end LionsMagenes

/-! ### 5. 2D Ladyzhenskaya--Grönwall Stability and Uniqueness -/

section Uniqueness
variable {L : Fin 2 → ℝ} {hL : ∀ j, 0 < L j} {ν T : ℝ}

/-- **2D Ladyzhenskaya--Grönwall `L²` Stability Bound** for two weak `L²` Navier--Stokes solutions
with the same forcing `f` and `ν > 0`. -/
theorem WeakNSSol2D.diff_l2_gronwall (hν : 0 < ν) {u₁₀ u₂₀ : PeriodicVecField2D L 0}
    {f u₁ u₂ : ℝ → PeriodicVecField2D L 0}
    (h₁ : WeakNSSol2D L hL ν T u₁₀ f u₁) (h₂ : WeakNSSol2D L hL ν T u₂₀ f u₂)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    ∀ t ∈ Icc 0 T,
      ‖u₁ t - u₂ t‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, vecGradNormSq2D (toH1 (u₁ s - u₂ s)) ≤
        ‖u₁ 0 - u₂ 0‖ ^ 2 *
          Real.exp (ν * t + ladyzhenskayaConst L ^ 2 / ν *
            ∫ s in (0 : ℝ)..t, ‖toH1 (u₁ s)‖ ^ 2) := by
  have hw := weak_diff_l2_energy h₁ h₂ hfm hfi hfm hfi
  obtain ⟨hT, _, _, hc1, hh11, hm11, hi11, _⟩ := h₁
  obtain ⟨_, _, _, hc2, hh12, hm12, hi12, _⟩ := h₂
  let w : ℝ → PeriodicVecField2D L 0 := fun t ↦ u₁ t - u₂ t
  set C := ladyzhenskayaConst L ^ 2 / ν
  let k : ℝ → ℝ := fun s ↦ ν + C * ‖toH1 (u₁ s)‖ ^ 2
  have hk_int : IntegrableOn k (Icc 0 T) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hi11.const_mul C)
  have hk_nn : ∀ s, 0 ≤ k s := fun _ ↦ add_nonneg hν.le (mul_nonneg (by positivity) (sq_nonneg _))
  have hw_toH1 : ∀ᵐ t ∂volume.restrict (Icc 0 T), toH1 (w t) = toH1 (u₁ t) - toH1 (u₂ t) :=
    (hh11.and hh12).mono fun _ ⟨a, b⟩ ↦ toH1_sub a b
  have hgrad_int : IntegrableOn (fun s ↦ vecGradNormSq2D (toH1 (w s))) (Icc 0 T) volume :=
    int_vecGradNormSq2D ((hm11.sub hm12).congr (hw_toH1.mono fun _ h ↦ h.symm))
      ((int_sq_sub hm11 hi11 hm12 hi12).congr (hw_toH1.mono fun _ h ↦ by dsimp only [w]; rw [h]))
  let Y : ℝ → ℝ := fun t ↦ ‖w t‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, vecGradNormSq2D (toH1 (w s))
  have hY_cont : ContinuousOn Y (Icc 0 T) := ((hc1.sub hc2).norm.pow 2).add <|
    continuousOn_const.mul (uIcc_of_le hT ▸
      intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hT ▸ hgrad_int))
  have hyoung : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      2 * (-ν * vecGradNormSq2D (toH1 (w s)) + (⟪w s, f s - f s⟫_ℂ).re +
          weakConvectForm2D L hL (toH1 (w s)) (toH1 (w s)) (toH1 (u₁ s))) ≤
        -ν * vecGradNormSq2D (toH1 (w s)) + k s * ‖w s‖ ^ 2 := by
    filter_upwards [hh11, hh12] with s h1s h2s
    rw [sub_self, inner_zero_right, Complex.zero_re, add_zero]
    set W := toH1 (w s); set U₁ := toH1 (u₁ s)
    have hW0 : incl01 W = w s := inclusionVec_toH1 (h1s.sub h2s)
    have hWsq : ‖W‖ ^ 2 = ‖w s‖ ^ 2 + vecGradNormSq2D W := hW0 ▸ norm_sq_h1_eq_l2_add_grad W
    have hb := (le_abs_self _).trans (abs_weakConvectForm2D_le L hL W W U₁)
    rw [hW0, mul_assoc (ladyzhenskayaConst L), Real.mul_self_sqrt (by positivity)] at hb
    have hy := young_sq (a := ‖W‖) (b := ladyzhenskayaConst L * ‖w s‖ * ‖U₁‖) hν
    have : (ladyzhenskayaConst L * ‖w s‖ * ‖U₁‖) ^ 2 / ν = C * ‖U₁‖ ^ 2 * ‖w s‖ ^ 2 := by
      dsimp only [C]; ring
    have : k s * ‖w s‖ ^ 2 = ν * ‖w s‖ ^ 2 + C * ‖U₁‖ ^ 2 * ‖w s‖ ^ 2 := by dsimp only [k, U₁]; ring
    nlinarith
  have hgron : ∀ t ∈ Icc 0 T, Y t ≤ Y 0 * Real.exp (∫ s in (0 : ℝ)..t, k s) :=
    ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hY_cont hk_int (Eventually.of_forall hk_nn)
      fun t ht ↦ by
        have h0T := left_mem_Icc.2 hT; have hsub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
        have hkw : IntervalIntegrable (fun s ↦ k s * ‖w s‖ ^ 2) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
            (int_mul_cont (hk_int.mono_set hsub) (((hc1.sub hc2).mono hsub).norm.pow 2))
        have hkY : IntervalIntegrable (fun s ↦ k s * Y s) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
            (int_mul_cont (hk_int.mono_set hsub) (hY_cont.mono hsub))
        have hmono := intervalIntegral.integral_mono_ae_restrict ht.1
          ((ii_of_icc hw.1 h0T ht ht.1).const_mul 2)
          (((ii_of_icc hgrad_int h0T ht ht.1).const_mul (-ν)).add hkw)
          (ae_restrict_of_ae_restrict_of_subset hsub hyoung)
        rw [intervalIntegral.integral_add ((ii_of_icc hgrad_int h0T ht ht.1).const_mul (-ν)) hkw,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
        have hleY : ∫ s in (0 : ℝ)..t, k s * ‖w s‖ ^ 2 ≤ ∫ s in (0 : ℝ)..t, k s * Y s :=
          intervalIntegral.integral_mono_on ht.1 hkw hkY fun s hs ↦ by
            have hnn : 0 ≤ ν * ∫ r in (0 : ℝ)..s, vecGradNormSq2D (toH1 (w r)) :=
              mul_nonneg hν.le
                (intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ vecGradNormSq2D_nonneg _)
            exact mul_le_mul_of_nonneg_left (show ‖w s‖ ^ 2 ≤ Y s by dsimp only [Y]; linarith)
              (hk_nn s)
        have hY0 : Y 0 = ‖w 0‖ ^ 2 := by dsimp only [Y]; simp
        dsimp only [Y] at hY0 ⊢; linarith [hw.2.1 0 h0T t ht ht.1]
  intro t ht
  have hK : ∫ s in (0 : ℝ)..t, k s = ν * t + C * ∫ s in (0 : ℝ)..t, ‖toH1 (u₁ s)‖ ^ 2 := by
    dsimp only [k]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((ii_of_icc hi11 (left_mem_Icc.2 hT) ht ht.1).const_mul C), intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, mul_comm t ν, intervalIntegral.integral_const_mul]
  simpa only [Y, intervalIntegral.integral_same, mul_zero, add_zero, hK] using hgron t ht

/-- **2D Weak `L²` Uniqueness** on `[0, T]` for `ν > 0` and identical data. -/
theorem WeakNSSol2D.eqOn_of_same_data (hν : 0 < ν) {u₀ : PeriodicVecField2D L 0}
    {f u₁ u₂ : ℝ → PeriodicVecField2D L 0}
    (h₁ : WeakNSSol2D L hL ν T u₀ f u₁) (h₂ : WeakNSSol2D L hL ν T u₀ f u₂)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) : EqOn u₁ u₂ (Icc 0 T) := by
  intro t ht; have h0 := h₁.diff_l2_gronwall hν h₂ hfm hfi t ht
  rw [h₁.2.1, h₂.2.1, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul] at h0
  have hnn : 0 ≤ ν * ∫ s in (0 : ℝ)..t, vecGradNormSq2D (toH1 (u₁ s - u₂ s)) :=
    mul_nonneg hν.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ vecGradNormSq2D_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (u₁ t - u₂ t)]))

/-- **2D Strong `H¹` Uniqueness** on `[0, T]` for `ν > 0` and identical data. -/
theorem StrongNSSol2D.eqOn_of_same_data (hν : 0 < ν) {u₀ : PeriodicVecField2D L 1}
    {f : ℝ → PeriodicVecField2D L 0} {u₁ u₂ : ℝ → PeriodicVecField2D L 1}
    (h₁ : StrongNSSol2D L hL ν T u₀ f u₁) (h₂ : StrongNSSol2D L hL ν T u₀ f u₂)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) : EqOn u₁ u₂ (Icc 0 T) :=
  fun _ ht ↦ inclusionVec2D_injective (by norm_num : (0 : ℝ) ≤ 1)
    ((h₁.toWeakNSSol2D hfm hfi).eqOn_of_same_data hν (h₂.toWeakNSSol2D hfm hfi) hfm hfi ht)

end Uniqueness

/-! ### 6. Exponential-Decay and Time-Averaged A Priori Bounds -/

section APrioriBounds
variable {L : Fin 2 → ℝ} {hL : ∀ j, 0 < L j} {ν T F_inf_sq : ℝ}

/-- **Exponential `L²` Energy Decay Bound** for weak `L²` 2D Navier--Stokes solutions. -/
theorem WeakNSSol2D.l2_norm_decay (hν : 0 < ν) {u₀ : PeriodicVecField2D L 0}
    {f u : ℝ → PeriodicVecField2D L 0} (h : WeakNSSol2D L hL ν T u₀ f u)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume)
    (hf_bd : ∀ τ ∈ Icc 0 T, ‖f τ‖ ^ 2 ≤ F_inf_sq)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    ‖u t‖ ^ 2 ≤ F_inf_sq / (ν * stokesLambdaOne2D L) ^ 2 +
      Real.exp (-(stokesLambdaOne2D L * ν) * (t - s)) * ‖u s‖ ^ 2 := by
  have hen := h.l2_energy_eq hfm hfi; have hlam := stokesLambdaOne2D_pos L
  have hF_nn : 0 ≤ F_inf_sq := (sq_nonneg ‖f 0‖).trans (hf_bd 0 (left_mem_Icc.2 h.1))
  refine (ac_exp_decay h.1 hs ht hst (mul_pos hlam hν) (div_nonneg hF_nn (mul_pos hν hlam).le)
    hen.2.1 hen.2.2 ?_).trans_eq (by congr 1; field_simp [hν.ne', hlam.ne'])
  filter_upwards [ae_restrict_mem measurableSet_Icc, h.2.2.2.2.1] with τ hτ hreg
  have hpoin := poincare_l2_le_grad2D
    ((isSolenoidal2D_iff _).1 (isSolenoidal2D_toH1 hreg (h.2.2.1 τ hτ))).2.1
  rw [inclusionVec_toH1 hreg] at hpoin
  have := (le_abs_self _).trans (re_inner_le_mul (u τ) (f τ))
  have := young_sq (a := ‖u τ‖) (b := ‖f τ‖) (mul_pos hν hlam)
  have := div_le_div_of_nonneg_right (hf_bd τ hτ) (mul_pos hν hlam).le; nlinarith

/-- **Exponential `H¹` Enstrophy Decay Bound** for strong `H¹` 2D Navier--Stokes solutions. -/
theorem StrongNSSol2D.grad_norm_decay (hν : 0 < ν) {u₀ : PeriodicVecField2D L 1}
    {f : ℝ → PeriodicVecField2D L 0} {u : ℝ → PeriodicVecField2D L 1}
    (h : StrongNSSol2D L hL ν T u₀ f u)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume)
    (hf_bd : ∀ τ ∈ Icc 0 T, ‖f τ‖ ^ 2 ≤ F_inf_sq)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    vecGradNormSq2D (u t) ≤ F_inf_sq / (ν ^ 2 * stokesLambdaOne2D L) +
      Real.exp (-(stokesLambdaOne2D L * ν) * (t - s)) * vecGradNormSq2D (u s) := by
  have hen := h.grad_energy_eq hfm hfi; have hlam := stokesLambdaOne2D_pos L
  have hF_nn : 0 ≤ F_inf_sq := (sq_nonneg ‖f 0‖).trans (hf_bd 0 (left_mem_Icc.2 h.1))
  refine (ac_exp_decay h.1 hs ht hst (mul_pos hlam hν) (div_nonneg hF_nn hν.le)
    hen.2.1 hen.2.2 ?_).trans_eq (by congr 1; field_simp [hν.ne', hlam.ne'])
  filter_upwards [ae_restrict_mem measurableSet_Icc, h.2.2.2.2.1] with τ hτ hreg
  have hpoin := poincare_grad_le_laplacian2D L (toH2 (u τ))
  rw [inclusionVec_toH2 hreg] at hpoin
  have := (le_abs_self _).trans (re_inner_le_mul (lap0CLM2D L (toH2 (u τ))) (f τ))
  have := young_sq (a := ‖lap0CLM2D L (toH2 (u τ))‖) (b := ‖f τ‖) hν
  have := div_le_div_of_nonneg_right (hf_bd τ hτ) hν.le
  change 2 * (-ν * ‖lap0CLM2D L (toH2 (u τ))‖ ^ 2 + (⟪lap0CLM2D L (toH2 (u τ)), f τ⟫_ℂ).re) +
    _ ≤ _; change _ ≤ ‖lap0CLM2D L (toH2 (u τ))‖ ^ 2 at hpoin; nlinarith

/-- **Exponential Full `H¹` Norm Decay Bound** for strong `H¹` 2D Navier--Stokes solutions. -/
theorem StrongNSSol2D.h1_norm_decay (hν : 0 < ν) {u₀ : PeriodicVecField2D L 1}
    {f : ℝ → PeriodicVecField2D L 0} {u : ℝ → PeriodicVecField2D L 1}
    (h : StrongNSSol2D L hL ν T u₀ f u)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume)
    (hf_bd : ∀ τ ∈ Icc 0 T, ‖f τ‖ ^ 2 ≤ F_inf_sq) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖u t‖ ^ 2 ≤ (1 + stokesLambdaOne2D L) * F_inf_sq / (ν * stokesLambdaOne2D L) ^ 2 +
      Real.exp (-(stokesLambdaOne2D L * ν) * t) * ‖u₀‖ ^ 2 := by
  have h0T := left_mem_Icc.2 h.1; have hlam := stokesLambdaOne2D_pos L
  have hl2 := (h.toWeakNSSol2D hfm hfi).l2_norm_decay hν hfm hfi hf_bd h0T ht ht.1
  have hgr := h.grad_norm_decay hν hfm hfi hf_bd h0T ht ht.1
  rw [h.2.1, sub_zero] at hl2 hgr
  rw [norm_sq_h1_eq_l2_add_grad (u t), norm_sq_h1_eq_l2_add_grad u₀]
  have : F_inf_sq / (ν * stokesLambdaOne2D L) ^ 2 + F_inf_sq / (ν ^ 2 * stokesLambdaOne2D L) =
      (1 + stokesLambdaOne2D L) * F_inf_sq / (ν * stokesLambdaOne2D L) ^ 2 := by
    field_simp [hν.ne', hlam.ne']
  linarith

/-- **Time-Averaged `L²` Laplacian Bound** on `[t, t + T_bar] ⊆ [0, T]` for strong `H¹`
solutions. -/
theorem StrongNSSol2D.timeAvg_laplacian_sq_le (hν : 0 < ν) {u₀ : PeriodicVecField2D L 1}
    {f : ℝ → PeriodicVecField2D L 0} {u : ℝ → PeriodicVecField2D L 1}
    (h : StrongNSSol2D L hL ν T u₀ f u)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume)
    (hf_bd : ∀ τ ∈ Icc 0 T, ‖f τ‖ ^ 2 ≤ F_inf_sq)
    {t T_bar : ℝ} (ht0 : 0 ≤ t) (hTb : 0 < T_bar) (htTb : t + T_bar ≤ T) :
    (1 / T_bar) * ∫ τ in t..(t + T_bar),
        ‖vecNegLaplacian2D L 0
          (inclusionVec2D (by norm_num : (0 : ℝ) + 2 ≤ 2) (toH2 (u τ)))‖ ^ 2 ≤
      2 * F_inf_sq / (T_bar * ν ^ 3 * stokesLambdaOne2D L) +
        ((1 / T_bar) * ∫ τ in t..(t + T_bar), ‖f τ‖ ^ 2 / ν ^ 2) +
        2 * Real.exp (-(stokesLambdaOne2D L * ν) * t) * vecGradNormSq2D u₀ / (T_bar * ν) := by
  have ht_mem : t ∈ Icc 0 T := ⟨ht0, by linarith⟩
  have htb_mem : t + T_bar ∈ Icc 0 T := ⟨by linarith, htTb⟩
  have hen := (h.grad_energy_eq hfm hfi).1 t ht_mem (t + T_bar) htb_mem (by linarith)
  have hlap := aem_sq_le (lap0CLM2D L) norm_lap0CLM2D_le h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
  set I := ∫ τ in t..(t + T_bar), ‖lap0CLM2D L (toH2 (u τ))‖ ^ 2
  set If := ∫ τ in t..(t + T_bar), ‖f τ‖ ^ 2 / ν
  have hmono : 2 * ∫ τ in t..(t + T_bar), (⟪lap0CLM2D L (toH2 (u τ)), f τ⟫_ℂ).re ≤
      ν * I + If := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((ii_of_icc hlap.2 ht_mem htb_mem (by linarith)).const_mul ν)
        ((ii_of_icc hfi ht_mem htb_mem (by linarith)).div_const ν)]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((ii_of_icc (int_re_inner hlap.1 hlap.2 hfm hfi) ht_mem htb_mem (by linarith)).const_mul 2)
      (((ii_of_icc hlap.2 ht_mem htb_mem (by linarith)).const_mul ν).add
        ((ii_of_icc hfi ht_mem htb_mem (by linarith)).div_const ν)) fun τ _ ↦ by
          have := (le_abs_self _).trans (re_inner_le_mul (lap0CLM2D L (toH2 (u τ))) (f τ))
          linarith [young_sq (a := ‖lap0CLM2D L (toH2 (u τ))‖) (b := ‖f τ‖) hν]
  have hgr := h.grad_norm_decay hν hfm hfi hf_bd (left_mem_Icc.2 h.1) ht_mem ht0
  rw [h.2.1, sub_zero] at hgr; have hlam := stokesLambdaOne2D_pos L
  have hF_nn : 0 ≤ F_inf_sq := (sq_nonneg ‖f 0‖).trans (hf_bd 0 (left_mem_Icc.2 h.1))
  change vecGradNormSq2D (u (t + T_bar)) + 2 * ν * I =
    vecGradNormSq2D (u t) + 2 * ∫ τ in t..(t + T_bar), (⟪lap0CLM2D L (toH2 (u τ)), f τ⟫_ℂ).re
    at hen
  have hdiv := div_le_div_of_nonneg_right
    (show ν * I ≤ F_inf_sq / (ν ^ 2 * stokesLambdaOne2D L) +
      Real.exp (-(stokesLambdaOne2D L * ν) * t) * vecGradNormSq2D u₀ + If by
      linarith [vecGradNormSq2D_nonneg (u (t + T_bar))]) (mul_pos hTb hν).le
  have hInt_f : If / (T_bar * ν) = (1 / T_bar) * ∫ τ in t..(t + T_bar), ‖f τ‖ ^ 2 / ν ^ 2 := by
    dsimp only [If]; rw [intervalIntegral.integral_div, intervalIntegral.integral_div]
    field_simp [hTb.ne', hν.ne']
  rw [show ν * I / (T_bar * ν) = (1 / T_bar) * I by field_simp [hTb.ne', hν.ne'], add_div, add_div,
    hInt_f, show F_inf_sq / (ν ^ 2 * stokesLambdaOne2D L) / (T_bar * ν) =
      F_inf_sq / (T_bar * ν ^ 3 * stokesLambdaOne2D L) by field_simp [hTb.ne', hν.ne', hlam.ne']]
    at hdiv
  have : 0 ≤ F_inf_sq / (T_bar * ν ^ 3 * stokesLambdaOne2D L) := by positivity
  have : 0 ≤ Real.exp (-(stokesLambdaOne2D L * ν) * t) * vecGradNormSq2D u₀ / (T_bar * ν) :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le (vecGradNormSq2D_nonneg u₀)) (mul_pos hTb hν).le
  change (1 / T_bar) * I ≤ _; linarith [show 2 * F_inf_sq / (T_bar * ν ^ 3 * stokesLambdaOne2D L) =
      2 * (F_inf_sq / (T_bar * ν ^ 3 * stokesLambdaOne2D L)) by ring,
    show 2 * Real.exp (-(stokesLambdaOne2D L * ν) * t) * vecGradNormSq2D u₀ / (T_bar * ν) =
      2 * (Real.exp (-(stokesLambdaOne2D L * ν) * t) * vecGradNormSq2D u₀ / (T_bar * ν)) by ring]

end APrioriBounds

end PeriodicNavierStokes2D
