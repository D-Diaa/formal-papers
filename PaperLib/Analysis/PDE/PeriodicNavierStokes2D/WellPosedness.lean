module

public import PaperLib.Analysis.PDE.PeriodicNavierStokes2D.StrongExistence

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weak, Strong, and Global Well-Posedness for the 2D Periodic Navier--Stokes Equations

Finite-horizon strong `H¹` and weak `L²` well-posedness, weak--strong coincidence, and global
`[0, ∞)` strong (with or without bounded real-preserving linear feedback) and weak well-posedness
for the two-dimensional incompressible periodic Navier--Stokes equations on an arbitrary rectangular
periodic box `Ω = ∏_{j=0}^1 (0, L_j)` (`L : Fin 2 → ℝ`, `∀ j, 0 < L j`). All results are proved
under standard Lean axioms.

## Main declarations

* `PeriodicNavierStokes2D.existsUnique_strongNSSol2D`: finite-horizon `[0, T]` strong `H¹`
  existence and uniqueness.
* `PeriodicNavierStokes2D.exists_weakNSSol2D`: finite-horizon `[0, T]` weak `L²` existence via
  Galerkin-data smoothing and the two-dimensional Ladyzhenskaya--Grönwall stability estimate.
* `PeriodicNavierStokes2D.existsUnique_weakNSSol2D`: finite-horizon `[0, T]` weak `L²` existence
  and uniqueness.
* `PeriodicNavierStokes2D.weakNSSol2D_eqOn_strongNSSol2D`: weak--strong coincidence for `H¹`
  initial data.
* `PeriodicNavierStokes2D.exists_global_strongNSSol2D_feedback`: global `[0, ∞)` strong `H¹`
  existence with bounded real-preserving linear feedback `K`.
* `PeriodicNavierStokes2D.exists_global_strongNSSol2D`: global `[0, ∞)` strong `H¹` existence.
* `PeriodicNavierStokes2D.exists_global_weakNSSol2D`: global `[0, ∞)` weak `L²` existence.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology PaperLib.PeriodicBox
open PeriodicBox hiding mul mul_comm mul_assoc add_mul mul_add sub_mul mul_sub smul_mul mul_smul
  zero_mul mul_zero
open scoped ENNReal InnerProductSpace

namespace PeriodicNavierStokes2D

/-! ### 1. Private Helpers for Weak Approximation and Global Gluing -/

section Helpers

private abbrev VF (L : Fin 2 → ℝ) (s : ℝ) := PeriodicVecField2D L s

private abbrev incl01 {L : Fin 2 → ℝ} : VF L 1 →L[ℂ] VF L 0 := inclusionVec2D (by norm_num)

private abbrev inclM10 {L : Fin 2 → ℝ} : VF L 0 →L[ℂ] VF L (-1) := inclusionVec2D (by norm_num)

private abbrev lapM1CLM2D (L : Fin 2 → ℝ) : VF L 1 →L[ℂ] VF L (-1) :=
  (vecNegLaplacian2D L (-1)).comp (inclusionVec2D (by norm_num : (-1 : ℝ) + 2 ≤ 1))

private def vecCoeffCLM2D (L : Fin 2 → ℝ) (s : ℝ) (i : Fin 2) (k : Fin 2 → ℤ) : VF L s →L[ℂ] ℂ :=
  (coeffCLM L s k).comp (PiLp.proj 2 (fun _ : Fin 2 ↦ PeriodicBoxSobolev L s) i)

private lemma vecCoeffCLM2D_apply {L : Fin 2 → ℝ} (s : ℝ) (i : Fin 2) (k : Fin 2 → ℤ)
    (u : VF L s) : vecCoeffCLM2D L s i k u = (u i).coeff k := by simp [vecCoeffCLM2D]

private lemma cauchySeq_of_norm_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {a : ℕ → E} {b : ℕ → F} {C : ℝ} (hC : 0 < C) (hb : CauchySeq b)
    (hle : ∀ m n, ‖a m - a n‖ ≤ C * ‖b m - b n‖) : CauchySeq a :=
  Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hb (ε / C) (div_pos hε hC)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 := hN m hm n hn; rw [dist_eq_norm] at h1 ⊢
    exact (hle m n).trans_lt ((mul_lt_mul_of_pos_left h1 hC).trans_eq (mul_div_cancel₀ ε hC.ne'))

private lemma isSolenoidal2D_of_tendsto {L : Fin 2 → ℝ} {s : ℝ} {u : ℕ → VF L s} {w : VF L s}
    (hsol : ∀ n, IsSolenoidal2D (u n)) (ht : Tendsto u atTop (𝓝 w)) : IsSolenoidal2D w := by
  have hc (i : Fin 2) (k : Fin 2 → ℤ) :
      Tendsto (fun n ↦ (u n i).coeff k) atTop (𝓝 ((w i).coeff k)) := by
    simpa only [Function.comp_def, vecCoeffCLM2D_apply] using
      ((vecCoeffCLM2D L s i k).continuous.tendsto w).comp ht
  refine (isSolenoidal2D_iff w).2 ⟨(isRealVec2D_iff w).2 fun i k ↦ ?_,
    (isZeroMeanVec2D_iff w).2 ⟨?_, ?_⟩, (isDivFreeCoeff2D_iff w).2 fun k ↦ ?_⟩
  · exact tendsto_nhds_unique (hc i (-k))
      (((Complex.continuous_conj.tendsto _).comp (hc i k)).congr fun n ↦
        ((isRealVec2D_iff (u n)).1 ((isSolenoidal2D_iff (u n)).1 (hsol n)).1 i k).symm)
  · exact tendsto_nhds_unique (hc 0 0) (tendsto_const_nhds.congr fun n ↦
      ((isZeroMeanVec2D_iff (u n)).1 ((isSolenoidal2D_iff (u n)).1 (hsol n)).2.1).1.symm)
  · exact tendsto_nhds_unique (hc 1 0) (tendsto_const_nhds.congr fun n ↦
      ((isZeroMeanVec2D_iff (u n)).1 ((isSolenoidal2D_iff (u n)).1 (hsol n)).2.1).2.symm)
  · exact tendsto_nhds_unique (((hc 0 k).const_mul _).add ((hc 1 k).const_mul _))
      (tendsto_const_nhds.congr fun n ↦
        ((isDivFreeCoeff2D_iff (u n)).1 ((isSolenoidal2D_iff (u n)).1 (hsol n)).2.2 k).symm)

private lemma weakConvectDual2D_sub_self {L : Fin 2 → ℝ} (hL : ∀ j, 0 < L j) (a b : VF L 1) :
    weakConvectDual2D L hL a a - weakConvectDual2D L hL b b =
      weakConvectDual2D L hL (a - b) a + weakConvectDual2D L hL b (a - b) := by
  refine vecField2D_ext fun i k ↦ ?_
  simp only [PiLp.sub_apply, PiLp.add_apply, sub_coeff, add_coeff, weakConvectDual2D_coeff,
    map_sub, sub_apply, Fin.sum_univ_two]; ring

private lemma norm_weakConvectDual2D_le_h1 {L : Fin 2 → ℝ} (hL : ∀ j, 0 < L j) (a b : VF L 1) :
    ‖weakConvectDual2D L hL a b‖ ≤ ladyzhenskayaConst L * ‖a‖ * ‖b‖ := by
  have h1 : Real.sqrt (‖incl01 a‖ * ‖a‖) ≤ ‖a‖ :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (norm_inclusionVec2D_le _ a) (norm_nonneg a)))
      |>.trans_eq (Real.sqrt_mul_self (norm_nonneg a))
  have h2 : Real.sqrt (‖incl01 b‖ * ‖b‖) ≤ ‖b‖ :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (norm_inclusionVec2D_le _ b) (norm_nonneg b)))
      |>.trans_eq (Real.sqrt_mul_self (norm_nonneg b))
  have hCL := ladyzhenskayaConst_nonneg L
  exact (norm_weakConvectDual2D_le L hL a b).trans (by gcongr)

private lemma sq3_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

private lemma ii_of_icc {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {T s t : ℝ}
    (hg : IntegrableOn g (Icc 0 T) volume) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    IntervalIntegrable g volume s t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hst).2 (hg.mono_set (Icc_subset_Icc hs.1 ht.2))

private lemma int_of_sq {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {a b : ℝ}
    (hm : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hi : IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Icc a b) volume) : IntegrableOn g (Icc a b) volume :=
  ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).add hi).mono' hm
    (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖g t‖ - 1)])

private lemma int_le_icc {g : ℝ → ℝ} {T t : ℝ} (hg : IntegrableOn g (Icc 0 T) volume)
    (hnn : ∀ x, 0 ≤ g x) (ht : t ∈ Icc 0 T) : ∫ s in (0 : ℝ)..t, g s ≤ ∫ s in Icc 0 T, g s := by
  rw [intervalIntegral.integral_of_le ht.1]
  exact setIntegral_mono_set hg (Eventually.of_forall hnn)
    (Eventually.of_forall fun _ hx ↦ ⟨hx.1.le, hx.2.trans ht.2⟩)

private lemma integral_mul_le_sqrt_mul {S : Set ℝ} {f g : ℝ → ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict S))
    (hfi : IntegrableOn (fun s ↦ f s ^ 2) S volume)
    (hgm : AEStronglyMeasurable g (volume.restrict S))
    (hgi : IntegrableOn (fun s ↦ g s ^ 2) S volume) :
    ∫ s in S, f s * g s ≤ Real.sqrt ((∫ s in S, f s ^ 2) * (∫ s in S, g s ^ 2)) := by
  have hfg : IntegrableOn (fun s ↦ f s * g s) S volume :=
    (hfi.add hgi).mono' (hfm.mul hgm) (Eventually.of_forall fun s ↦ by
      simp only [Pi.add_apply, Real.norm_eq_abs]
      nlinarith [sq_nonneg (|f s| - |g s|), abs_mul (f s) (g s), sq_abs (f s), sq_abs (g s)])
  have hdisc : discrim (∫ s in S, f s ^ 2) (-2 * ∫ s in S, f s * g s) (∫ s in S, g s ^ 2) ≤ 0 :=
    discrim_le_zero fun t ↦ by
      have hnn : 0 ≤ ∫ s in S, (t * f s - g s) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun s ↦ (t * f s - g s) ^ 2) =
          fun s ↦ (t ^ 2 * f s ^ 2 + (-2 * t) * (f s * g s)) + g s ^ 2 := by ext s; ring
      have hi1 : IntegrableOn (fun s ↦ t ^ 2 * f s ^ 2 + (-2 * t) * (f s * g s)) S volume :=
        (hfi.const_mul (t ^ 2)).add (hfg.const_mul (-2 * t))
      rw [hexp, integral_add hi1 hgi, integral_add (hfi.const_mul _) (hfg.const_mul _),
        integral_const_mul, integral_const_mul] at hnn; linarith
  exact Real.le_sqrt_of_sq_le (by rw [discrim] at hdisc; linarith)

private lemma lp2_norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {μ : Measure ℝ} (f : Lp E 2 μ) : ‖f‖ ^ 2 = ∫ s, ‖f s‖ ^ 2 ∂μ := by
  have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  have h2 : ⟪f, f⟫_ℂ = ((∫ s, ‖f s‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def, ← Complex.ofRealCLM_apply,
      ← Complex.ofRealCLM.integral_comp_comm (Lp.memLp f).norm.integrable_sq]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    simp only [Complex.ofRealCLM_apply, inner_self_eq_norm_sq_to_K]; norm_cast
  exact Complex.ofReal_injective (h1.trans h2)

private lemma lp2_norm_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {μ : Measure ℝ} {f g : ℝ → E} {F G : Lp E 2 μ} (hf : F =ᵐ[μ] f) (hg : G =ᵐ[μ] g) :
    ‖F - G‖ ^ 2 = ∫ s, ‖f s - g s‖ ^ 2 ∂μ := by
  rw [lp2_norm_sq_eq_integral (F - G)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub F G, hf, hg] with s hsub h1 h2; rw [hsub, Pi.sub_apply, h1, h2]

private lemma strongNSSol2D_congr {L : Fin 2 → ℝ} {hL : ∀ j, 0 < L j} {ν T : ℝ}
    {u₀ : VF L 1} {f₁ f₂ : ℝ → VF L 0} {u₁ u₂ : ℝ → VF L 1}
    (h : StrongNSSol2D L hL ν T u₀ f₁ u₁) (hu : EqOn u₁ u₂ (Icc 0 T)) (hf : EqOn f₁ f₂ (Icc 0 T)) :
    StrongNSSol2D L hL ν T u₀ f₂ u₂ := by
  obtain ⟨hT, hu0, hsol, hc, hh2, hm, hi, heq⟩ := (strongNSSol2D_iff ..).1 h
  refine (strongNSSol2D_iff ..).2 ⟨hT, (hu (left_mem_Icc.2 hT)).symm.trans hu0,
    fun t ht ↦ (hu ht) ▸ hsol t ht, hc.congr fun t ht ↦ (hu ht).symm,
    (ae_restrict_mem measurableSet_Icc).and hh2 |>.mono fun t ⟨ht, hr⟩ ↦ (hu ht) ▸ hr,
    hm.congr ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by dsimp only; rw [hu ht]),
    hi.congr_fun (fun t ht ↦ by dsimp only; rw [hu ht]) measurableSet_Icc, fun t ht ↦ ?_⟩
  rw [← hu ht, heq t ht]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs; have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  simp only [nsRHS2D_def, hu hsT, hf hsT]

private lemma weakNSSol2D_congr {L : Fin 2 → ℝ} {hL : ∀ j, 0 < L j} {ν T : ℝ}
    {u₀ : VF L 0} {f₁ f₂ u₁ u₂ : ℝ → VF L 0}
    (h : WeakNSSol2D L hL ν T u₀ f₁ u₁) (hu : EqOn u₁ u₂ (Icc 0 T)) (hf : EqOn f₁ f₂ (Icc 0 T)) :
    WeakNSSol2D L hL ν T u₀ f₂ u₂ := by
  obtain ⟨hT, hu0, hsol, hc, hh1, hm, hi, heq⟩ := (weakNSSol2D_iff ..).1 h
  refine (weakNSSol2D_iff ..).2 ⟨hT, (hu (left_mem_Icc.2 hT)).symm.trans hu0,
    fun t ht ↦ (hu ht) ▸ hsol t ht, hc.congr fun t ht ↦ (hu ht).symm,
    (ae_restrict_mem measurableSet_Icc).and hh1 |>.mono fun t ⟨ht, hr⟩ ↦ (hu ht) ▸ hr,
    hm.congr ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by dsimp only; rw [hu ht]),
    hi.congr_fun (fun t ht ↦ by dsimp only; rw [hu ht]) measurableSet_Icc, fun t ht ↦ ?_⟩
  rw [← hu ht, heq t ht]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs; have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  simp only [nsWeakRHS2D_def, hu hsT, hf hsT]

private lemma weak_energy_uniform_bound {L : Fin 2 → ℝ} {hL : ∀ j, 0 < L j} {ν T : ℝ}
    (hν : 0 < ν) {u₀ : VF L 0} {f u : ℝ → VF L 0} (hw : WeakNSSol2D L hL ν T u₀ f u)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    let E₀ := ‖u₀‖ ^ 2 + (ν * stokesLambdaOne2D L)⁻¹ * ∫ s in Icc 0 T, ‖f s‖ ^ 2
    (∀ t ∈ Icc 0 T, ‖u t‖ ^ 2 ≤ E₀) ∧
    ∫ s in Icc 0 T, ‖toH1 (u s)‖ ^ 2 ≤ E₀ * (T + ν⁻¹) := by
  obtain ⟨hT, hu0, hsol, hc, hh1, hm1, hi1, _⟩ := (weakNSSol2D_iff ..).1 hw
  set lam1 := stokesLambdaOne2D L; have hlam : 0 < lam1 := stokesLambdaOne2D_pos L
  have hc_int : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc 0 T) volume :=
    (hc.norm.pow 2).integrableOn_Icc
  have hgi : IntegrableOn (fun s ↦ vecGradNormSq2D (toH1 (u s))) (Icc 0 T) volume := by
    have hcg : Continuous (vecGradNormSq2D (L := L)) :=
      (show (vecGradNormSq2D (L := L)) = fun v ↦ ‖v‖ ^ 2 - ‖incl01 v‖ ^ 2 from
        funext fun v ↦ by linarith [norm_sq_h1_eq_l2_add_grad v]) ▸
      (continuous_norm.pow 2).sub ((incl01.continuous.norm).pow 2)
    exact hi1.mono' (hcg.comp_aestronglyMeasurable hm1) (Eventually.of_forall fun τ ↦ by
      rw [Real.norm_of_nonneg (vecGradNormSq2D_nonneg _)]
      linarith [norm_sq_h1_eq_l2_add_grad (toH1 (u τ)), sq_nonneg ‖incl01 (toH1 (u τ))‖])
  have huf : IntegrableOn (fun τ ↦ (⟪u τ, f τ⟫_ℂ).re) (Icc 0 T) volume :=
    (hc_int.add hfi).mono' ((Complex.reCLM.continuous.comp continuous_inner)
      |>.comp_aestronglyMeasurable ((hc.aestronglyMeasurable measurableSet_Icc).prodMk hfm))
      (Eventually.of_forall fun τ ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        nlinarith [(Complex.abs_re_le_norm (⟪u τ, f τ⟫_ℂ)).trans (norm_inner_le_norm _ _),
          sq_nonneg (‖u τ‖ - ‖f τ‖)])
  have hmain : ∀ t ∈ Icc 0 T, ‖u t‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, vecGradNormSq2D (toH1 (u s)) ≤
      ‖u₀‖ ^ 2 + (ν * lam1)⁻¹ * ∫ s in Icc 0 T, ‖f s‖ ^ 2 := fun t ht ↦ by
    have hen := (hw.l2_energy_eq hfm hfi).1 0 (left_mem_Icc.2 hT) t ht ht.1
    rw [hu0] at hen
    have hae : ∀ᵐ s ∂volume.restrict (Icc 0 t), 2 * (⟪u s, f s⟫_ℂ).re ≤
        ν * vecGradNormSq2D (toH1 (u s)) + (ν * lam1)⁻¹ * ‖f s‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2) hh1] with s hs hreg
      have hpoin : lam1 * ‖u s‖ ^ 2 ≤ vecGradNormSq2D (toH1 (u s)) := by
        simpa only [inclusionVec_toH1 hreg] using poincare_l2_le_grad2D
          ((isSolenoidal2D_iff _).1 (isSolenoidal2D_toH1 hreg
            (hsol s ⟨hs.1, hs.2.trans ht.2⟩))).2.1
      have hcs := (Complex.abs_re_le_norm (⟪u s, f s⟫_ℂ)).trans (norm_inner_le_norm _ _)
      have hp : 0 < ν * lam1 := mul_pos hν hlam
      have hsq : 0 ≤ (Real.sqrt (ν * lam1) * ‖u s‖ - ‖f s‖ / Real.sqrt (ν * lam1)) ^ 2 :=
        sq_nonneg _
      have hy : 2 * (‖u s‖ * ‖f s‖) ≤ ν * lam1 * ‖u s‖ ^ 2 + (ν * lam1)⁻¹ * ‖f s‖ ^ 2 := by
        have h1 : (Real.sqrt (ν * lam1) * ‖u s‖ - ‖f s‖ / Real.sqrt (ν * lam1)) ^ 2 =
            ν * lam1 * ‖u s‖ ^ 2 - 2 * (‖u s‖ * ‖f s‖) + (ν * lam1)⁻¹ * ‖f s‖ ^ 2 := by
          field_simp [(Real.sqrt_pos.2 hp).ne']; rw [Real.sq_sqrt hp.le]; ring
        linarith
      nlinarith [le_abs_self (⟪u s, f s⟫_ℂ).re, mul_le_mul_of_nonneg_left hpoin hν.le]
    have h0T := left_mem_Icc.2 hT
    have hmono := intervalIntegral.integral_mono_ae_restrict ht.1
      ((ii_of_icc huf h0T ht ht.1).const_mul 2)
      (((ii_of_icc hgi h0T ht ht.1).const_mul ν).add
        ((ii_of_icc hfi h0T ht ht.1).const_mul (ν * lam1)⁻¹)) hae
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((ii_of_icc hgi h0T ht ht.1).const_mul ν)
        ((ii_of_icc hfi h0T ht ht.1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hf_le := mul_le_mul_of_nonneg_left (int_le_icc hfi (fun _ ↦ sq_nonneg _) ht)
      (inv_nonneg.2 (mul_pos hν hlam).le)
    linarith
  set E₀ := ‖u₀‖ ^ 2 + (ν * lam1)⁻¹ * ∫ s in Icc 0 T, ‖f s‖ ^ 2
  have hE₀_u : ∀ t ∈ Icc 0 T, ‖u t‖ ^ 2 ≤ E₀ := fun t ht ↦ by
    have hnn : 0 ≤ ν * ∫ s in (0 : ℝ)..t, vecGradNormSq2D (toH1 (u s)) :=
      mul_nonneg hν.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ vecGradNormSq2D_nonneg _)
    linarith [hmain t ht]
  refine ⟨hE₀_u, ?_⟩
  have hgrad_le : ∫ s in Icc 0 T, vecGradNormSq2D (toH1 (u s)) ≤ E₀ / ν := by
    have h1 := hmain T (right_mem_Icc.2 hT)
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc] at h1
    rw [le_div_iff₀ hν]; nlinarith [sq_nonneg ‖u T‖]
  have hl2_le : ∫ s in Icc 0 T, ‖u s‖ ^ 2 ≤ E₀ * T := by
    have h1 := setIntegral_mono_on hc_int (integrableOn_const (hs := measure_Icc_lt_top.ne))
      measurableSet_Icc hE₀_u
    rwa [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hT, sub_zero, mul_comm] at h1
  have hsplit : ∫ s in Icc 0 T, ‖toH1 (u s)‖ ^ 2 =
      (∫ s in Icc 0 T, ‖u s‖ ^ 2) + ∫ s in Icc 0 T, vecGradNormSq2D (toH1 (u s)) := by
    rw [← integral_add hc_int hgi]
    refine integral_congr_ae (hh1.mono fun s hreg ↦ ?_)
    simpa only [inclusionVec_toH1 hreg] using norm_sq_h1_eq_l2_add_grad (toH1 (u s))
  rw [hsplit, mul_add, ← div_eq_mul_inv]; linarith

end Helpers

/-! ### 2. Finite-Horizon Strong `H¹` and Weak `L²` Well-Posedness -/

section FiniteHorizon

/-- **2D Strong `H¹` Well-Posedness on `[0, T]`**: for every rectangular periodic box
`Ω = ∏ (0, L_j)`, viscosity `ν > 0`, horizon `T ≥ 0`, solenoidal initial datum `u₀ ∈ H¹(Ω)²`, and
real-valued forcing `f ∈ L²(0, T; L²(Ω)²)`, there exists a strong `H¹` solution `u` on `[0, T]`,
and any other strong `H¹` solution with the same data agrees with `u` on `[0, T]`. -/
theorem existsUnique_strongNSSol2D
    {L : Fin 2 → ℝ} (hL : ∀ j, 0 < L j) {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    {u₀ : PeriodicVecField2D L 1} (hu₀ : IsSolenoidal2D u₀)
    {f : ℝ → PeriodicVecField2D L 0}
    (hf_real : ∀ t ∈ Icc 0 T, IsRealVec2D (f t))
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    ∃ u : ℝ → PeriodicVecField2D L 1, StrongNSSol2D L hL ν T u₀ f u ∧
      ∀ v : ℝ → PeriodicVecField2D L 1, StrongNSSol2D L hL ν T u₀ f v → EqOn v u (Icc 0 T) := by
  obtain ⟨u, hu⟩ := exists_strongNSSol2D hL hν hT hu₀ hf_real hfm hfi
  exact ⟨u, hu, fun _ hv ↦ hv.eqOn_of_same_data hν hu hfm hfi⟩

/-- **2D Weak `L²` Existence on `[0, T]`**: for every rectangular periodic box `Ω = ∏ (0, L_j)`,
viscosity `ν > 0`, horizon `T ≥ 0`, solenoidal initial datum `u₀ ∈ L²(Ω)²`, and real-valued forcing
`f ∈ L²(0, T; L²(Ω)²)`, there exists a weak `L²` 2D periodic Navier--Stokes solution `u` on
`[0, T]`. -/
theorem exists_weakNSSol2D
    {L : Fin 2 → ℝ} (hL : ∀ j, 0 < L j) {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    {u₀ : PeriodicVecField2D L 0} (hu₀ : IsSolenoidal2D u₀)
    {f : ℝ → PeriodicVecField2D L 0}
    (hf_real : ∀ t ∈ Icc 0 T, IsRealVec2D (f t))
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    ∃ u : ℝ → PeriodicVecField2D L 0, WeakNSSol2D L hL ν T u₀ f u := by
  rcases hT.eq_or_lt with rfl | hTpos
  · refine ⟨fun _ ↦ u₀, (weakNSSol2D_iff ..).2 ⟨le_rfl, rfl, fun _ _ ↦ hu₀, continuousOn_const,
      by simp, by simp, by simp [IntegrableOn], fun t ht ↦ ?_⟩⟩
    rw [Icc_self, mem_singleton_iff] at ht; subst ht; simp
  set μ := volume.restrict (Icc 0 T)
  let u0N (n : ℕ) : VF L 1 := galerkinLift2D L 0 1 n u₀
  have hu0N_incl (n : ℕ) : incl01 (u0N n) = galerkinProj2D L 0 n u₀ := by
    dsimp only [u0N, incl01]
    rw [inclusionVec_galerkinLift2D, galerkinLift2D_same]
  have hu0N_lim : Tendsto (fun n ↦ incl01 (u0N n)) atTop (𝓝 u₀) := by
    simpa only [hu0N_incl] using tendsto_galerkinProj2D L 0 u₀
  have hv_ex (n : ℕ) : ∃ v : ℝ → VF L 1, StrongNSSol2D L hL ν T (u0N n) f v :=
    exists_strongNSSol2D hL hν hTpos.le (isSolenoidal2D_galerkinLift2D L 0 1 n hu₀)
      hf_real hfm hfi
  let v (n : ℕ) : ℝ → VF L 1 := (hv_ex n).choose
  have hv (n : ℕ) : StrongNSSol2D L hL ν T (u0N n) f (v n) := (hv_ex n).choose_spec
  let w (n : ℕ) (t : ℝ) : VF L 0 := incl01 (v n t)
  have hw (n : ℕ) : WeakNSSol2D L hL ν T (incl01 (u0N n)) f (w n) := (hv n).toWeakNSSol2D hfm hfi
  have hw0 (n : ℕ) : w n 0 = incl01 (u0N n) := ((weakNSSol2D_iff ..).1 (hw n)).2.1
  have htoH1_w (n : ℕ) (s : ℝ) : toH1 (w n s) = v n s := toH1_inclusionVec (v n s)
  set lam1 := stokesLambdaOne2D L
  set E₀ := ‖u₀‖ ^ 2 + (ν * lam1)⁻¹ * ∫ s in Icc 0 T, ‖f s‖ ^ 2
  set B₁ := E₀ * (T + ν⁻¹)
  have hwn_bds (n : ℕ) : (∀ t ∈ Icc 0 T, ‖w n t‖ ^ 2 ≤ E₀) ∧ ∫ s in Icc 0 T, ‖v n s‖ ^ 2 ≤ B₁ := by
    have hb := weak_energy_uniform_bound hν (hw n) hfm hfi
    have hn0 : ‖incl01 (u0N n)‖ ^ 2 ≤ ‖u₀‖ ^ 2 :=
      hu0N_incl n ▸ pow_le_pow_left₀ (norm_nonneg _) (norm_galerkinProj2D_le L 0 n u₀) 2
    have hE_le : ‖incl01 (u0N n)‖ ^ 2 + (ν * lam1)⁻¹ * ∫ s in Icc 0 T, ‖f s‖ ^ 2 ≤ E₀ := by
      dsimp only [E₀]; linarith
    refine ⟨fun t ht ↦ (hb.1 t ht).trans hE_le, ?_⟩
    simpa only [htoH1_w] using hb.2.trans (mul_le_mul_of_nonneg_right hE_le
      (add_nonneg hTpos.le (inv_nonneg.2 hν.le)))
  set K_exp := Real.exp (ν * T + ladyzhenskayaConst L ^ 2 / ν * B₁)
  have hK_pos : 0 < K_exp := Real.exp_pos _
  have hdiff (m n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖w m t - w n t‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, vecGradNormSq2D (v m s - v n s) ≤
        K_exp * ‖w m 0 - w n 0‖ ^ 2 := by
    have hg := (hw m).diff_l2_gronwall hν (hw n) hfm hfi t ht
    have hsub_eq (s : ℝ) : toH1 (w m s - w n s) = v m s - v n s := by
      rw [show w m s - w n s = incl01 (v m s - v n s) by simp [w, map_sub], toH1_inclusionVec]
    simp only [hsub_eq] at hg
    have hint_le : ∫ s in (0 : ℝ)..t, ‖toH1 (w m s)‖ ^ 2 ≤ B₁ :=
      (int_le_icc ((weakNSSol2D_iff ..).1 (hw m)).2.2.2.2.2.2.1 (fun _ ↦ sq_nonneg _) ht).trans
        (by simpa only [htoH1_w] using (hwn_bds m).2)
    have hexp : Real.exp (ν * t + ladyzhenskayaConst L ^ 2 / ν *
        ∫ s in (0 : ℝ)..t, ‖toH1 (w m s)‖ ^ 2) ≤ K_exp :=
      Real.exp_le_exp.2 (add_le_add (mul_le_mul_of_nonneg_left ht.2 hν.le)
        (mul_le_mul_of_nonneg_left hint_le (by positivity)))
    exact hg.trans ((mul_le_mul_of_nonneg_left hexp (sq_nonneg _)).trans_eq (mul_comm _ _))
  have hl2_cauchy (m n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖w m t - w n t‖ ≤ Real.sqrt K_exp * ‖w m 0 - w n 0‖ := by
    have hnn : 0 ≤ ν * ∫ s in (0 : ℝ)..t, vecGradNormSq2D (v m s - v n s) :=
      mul_nonneg hν.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ vecGradNormSq2D_nonneg _)
    have hsq : ‖w m t - w n t‖ ^ 2 ≤ (Real.sqrt K_exp * ‖w m 0 - w n 0‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK_pos.le]; linarith [hdiff m n t ht]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have hh1_cauchy (m n : ℕ) :
      ∫ s in Icc 0 T, ‖v m s - v n s‖ ^ 2 ≤ K_exp * (T + ν⁻¹) * ‖w m 0 - w n 0‖ ^ 2 := by
    have hdiff_c : ContinuousOn (fun s ↦ v m s - v n s) (Icc 0 T) :=
      ((strongNSSol2D_iff ..).1 (hv m)).2.2.2.1.sub ((strongNSSol2D_iff ..).1 (hv n)).2.2.2.1
    have h0_c : ContinuousOn (fun s ↦ ‖w m s - w n s‖ ^ 2) (Icc 0 T) :=
      ((incl01.continuous.comp_continuousOn hdiff_c).norm.pow 2).congr fun s _ ↦ by simp [w]
    have hg_c : ContinuousOn (fun s ↦ vecGradNormSq2D (v m s - v n s)) (Icc 0 T) :=
      ((hdiff_c.norm.pow 2).sub h0_c).congr fun s _ ↦ by
        have := norm_sq_h1_eq_l2_add_grad (v m s - v n s)
        simp only [map_sub] at this; dsimp only [Pi.sub_apply, Pi.pow_apply, w]; linarith
    have hl2_int : ∫ s in Icc 0 T, ‖w m s - w n s‖ ^ 2 ≤ K_exp * T * ‖w m 0 - w n 0‖ ^ 2 := by
      have h1 := setIntegral_mono_on h0_c.integrableOn_Icc
        (integrableOn_const (μ := volume) (C := K_exp * ‖w m 0 - w n 0‖ ^ 2)
          (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun s hs ↦ by
          have h3 := pow_le_pow_left₀ (norm_nonneg _) (hl2_cauchy m n s hs) 2
          rwa [mul_pow, Real.sq_sqrt hK_pos.le] at h3
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hTpos.le, sub_zero] at h1
      linarith
    have hgr_int : ∫ s in Icc 0 T, vecGradNormSq2D (v m s - v n s) ≤
        K_exp * ν⁻¹ * ‖w m 0 - w n 0‖ ^ 2 := by
      have h1 := hdiff m n T (right_mem_Icc.2 hTpos.le)
      rw [intervalIntegral.integral_of_le hTpos.le, ← integral_Icc_eq_integral_Ioc] at h1
      have h2 : ν * ∫ s in Icc 0 T, vecGradNormSq2D (v m s - v n s) ≤
          K_exp * ‖w m 0 - w n 0‖ ^ 2 := by nlinarith [sq_nonneg ‖w m T - w n T‖]
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hν.le)
      rw [inv_mul_cancel_left₀ hν.ne'] at h3; linarith
    have hsplit : ∫ s in Icc 0 T, ‖v m s - v n s‖ ^ 2 =
        (∫ s in Icc 0 T, ‖w m s - w n s‖ ^ 2) +
          ∫ s in Icc 0 T, vecGradNormSq2D (v m s - v n s) := by
      rw [← integral_add h0_c.integrableOn_Icc hg_c.integrableOn_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
      have := norm_sq_h1_eq_l2_add_grad (v m s - v n s); simp only [map_sub] at this; exact this
    rw [hsplit]; linarith
  have hw0_lim : Tendsto (fun n ↦ w n 0) atTop (𝓝 u₀) := by simpa only [hw0] using hu0N_lim
  have hw0_cauchy : CauchySeq (fun n ↦ w n 0) := hw0_lim.cauchySeq
  let w_lim (t : ℝ) : VF L 0 := limUnder atTop (fun n ↦ w n t)
  have hw_tendsto (t : ℝ) (ht : t ∈ Icc 0 T) : Tendsto (fun n ↦ w n t) atTop (𝓝 (w_lim t)) := by
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_norm_sub_le (Real.sqrt_pos.2 hK_pos) hw0_cauchy fun m n ↦ hl2_cauchy m n t ht)
    rwa [show w_lim t = x from hx.limUnder_eq]
  have hw_rate (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖w m t - w_lim t‖ ≤ Real.sqrt K_exp * ‖w m 0 - u₀‖ :=
    le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (hw_tendsto t ht)).norm)
      (((tendsto_const_nhds.sub hw0_lim).norm).const_mul (Real.sqrt K_exp))
      (Eventually.of_forall fun n ↦ hl2_cauchy m n t ht)
  have hw_unif : TendstoUniformlyOn w w_lim atTop (Icc 0 T) :=
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ by
      have h0 : Tendsto (fun m ↦ Real.sqrt K_exp * ‖w m 0 - u₀‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ((tendsto_iff_norm_sub_tendsto_zero.1 hw0_lim).const_mul (Real.sqrt K_exp))
      filter_upwards [eventually_atTop.2 (Metric.tendsto_atTop.1 h0 ε hε)] with m hm t ht
      rw [dist_comm, dist_eq_norm]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
      exact (hw_rate m t ht).trans_lt hm
  have hw_cont : ContinuousOn w_lim (Icc 0 T) :=
    hw_unif.continuousOn (Eventually.of_forall fun n ↦
      ((weakNSSol2D_iff ..).1 (hw n)).2.2.2.1).frequently
  have hw_zero : w_lim 0 = u₀ :=
    tendsto_nhds_unique (hw_tendsto 0 (left_mem_Icc.2 hTpos.le)) hw0_lim
  have hw_sol (t : ℝ) (ht : t ∈ Icc 0 T) : IsSolenoidal2D (w_lim t) :=
    isSolenoidal2D_of_tendsto (fun n ↦ ((weakNSSol2D_iff ..).1 (hw n)).2.2.1 t ht)
      (hw_tendsto t ht)
  have hv_mem (n : ℕ) : MemLp (v n) 2 μ :=
    (memLp_two_iff_integrable_sq_norm
      ((((strongNSSol2D_iff ..).1 (hv n)).2.2.2.1).aestronglyMeasurable measurableSet_Icc)).2
      ((((strongNSSol2D_iff ..).1 (hv n)).2.2.2.1.norm.pow 2).integrableOn_Icc)
  let V (n : ℕ) : Lp (VF L 1) 2 μ := (hv_mem n).toLp (v n)
  set K₁ := K_exp * (T + ν⁻¹); have hK₁_pos : 0 < K₁ :=
    mul_pos hK_pos (add_pos hTpos (inv_pos.2 hν))
  have hV_cauchy : CauchySeq V := cauchySeq_of_norm_sub_le (Real.sqrt_pos.2 hK₁_pos) hw0_cauchy
    fun m n ↦ (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (by
      rw [lp2_norm_sub_sq ((hv_mem m).coeFn_toLp) ((hv_mem n).coeFn_toLp), mul_pow,
        Real.sq_sqrt hK₁_pos.le]; exact hh1_cauchy m n)
  obtain ⟨W_lp, hW_lim⟩ := cauchySeq_tendsto_of_complete hV_cauchy
  let W : ℝ → VF L 1 := W_lp; have hW_meas : AEStronglyMeasurable W μ :=
    Lp.aestronglyMeasurable W_lp
  have hW_sq_int : IntegrableOn (fun s ↦ ‖W s‖ ^ 2) (Icc 0 T) volume :=
    (Lp.memLp W_lp).norm.integrable_sq
  have hVW_lim : Tendsto (fun n ↦ ∫ s in Icc 0 T, ‖v n s - W s‖ ^ 2) atTop (𝓝 0) :=
    (show Tendsto (fun n ↦ ‖V n - W_lp‖ ^ 2) atTop (𝓝 0) by
      simpa only [zero_pow two_ne_zero] using (tendsto_iff_norm_sub_tendsto_zero.1 hW_lim).pow 2)
      |>.congr fun n ↦ lp2_norm_sub_sq ((hv_mem n).coeFn_toLp) EventuallyEq.rfl
  have hvnW_int (n : ℕ) : IntegrableOn (fun s ↦ ‖v n s - W s‖ ^ 2) (Icc 0 T) volume :=
    (Lp.memLp (V n - W_lp)).norm.integrable_sq.congr
      ((Lp.coeFn_sub (V n) W_lp).trans (((hv_mem n).coeFn_toLp).sub EventuallyEq.rfl) |>.mono
        fun s hs ↦ by simp only [Pi.sub_apply] at hs; dsimp only; rw [hs])
  have hW_ae : ∀ᵐ s ∂μ, incl01 (W s) = w_lim s := by
    have hdiff_m : AEStronglyMeasurable (fun s ↦ incl01 (W s) - w_lim s) μ :=
      (incl01.continuous.comp_aestronglyMeasurable hW_meas).sub
        (hw_cont.aestronglyMeasurable measurableSet_Icc)
    have hdiff_int : IntegrableOn (fun s ↦ ‖incl01 (W s) - w_lim s‖ ^ 2) (Icc 0 T) volume :=
      ((hW_sq_int.const_mul 2).add ((hw_cont.norm.pow 2).integrableOn_Icc.const_mul 2)).mono'
        (hdiff_m.norm.pow 2) (Eventually.of_forall fun s ↦ by
          simp only [Pi.add_apply, Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (incl01 (W s)) (w_lim s)) 2
          have h2 : ‖incl01 (W s)‖ ^ 2 ≤ ‖W s‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inclusionVec2D_le (by norm_num) (W s)) 2
          nlinarith [sq_nonneg (‖incl01 (W s)‖ - ‖w_lim s‖)])
    have hzero : ∫ s in Icc 0 T, ‖incl01 (W s) - w_lim s‖ ^ 2 ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds
        (show Tendsto (fun n ↦ 2 * (∫ s in Icc 0 T, ‖v n s - W s‖ ^ 2) +
            2 * T * K_exp * ‖w n 0 - u₀‖ ^ 2) atTop (𝓝 0) by
          simpa only [mul_zero, zero_pow two_ne_zero, add_zero] using (hVW_lim.const_mul 2).add
            (((tendsto_iff_norm_sub_tendsto_zero.1 hw0_lim).pow 2).const_mul (2 * T * K_exp)))
        (Eventually.of_forall fun n ↦ ?_)
      have hpw : ∀ᵐ s ∂μ, ‖incl01 (W s) - w_lim s‖ ^ 2 ≤
          2 * ‖v n s - W s‖ ^ 2 + 2 * K_exp * ‖w n 0 - u₀‖ ^ 2 :=
        (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
          have htri := norm_sub_le_norm_sub_add_norm_sub (incl01 (W s)) (w n s) (w_lim s)
          have h1 : ‖incl01 (W s) - w n s‖ ≤ ‖v n s - W s‖ := by
            rw [norm_sub_rev, show w n s - incl01 (W s) = incl01 (v n s - W s) by simp [w, map_sub]]
            exact norm_inclusionVec2D_le _ _
          have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          have hsq2 := pow_le_pow_left₀ (norm_nonneg _) (hw_rate n s hs) 2
          rw [mul_pow, Real.sq_sqrt hK_pos.le] at hsq2
          have hsqt := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖incl01 (W s) - w n s‖ - ‖w n s - w_lim s‖)]
      have hdom : IntegrableOn (fun s ↦ 2 * ‖v n s - W s‖ ^ 2 + 2 * K_exp * ‖w n 0 - u₀‖ ^ 2)
          (Icc 0 T) volume :=
        ((hvnW_int n).const_mul 2).add (integrableOn_const (hs := measure_Icc_lt_top.ne))
      have hm := integral_mono_ae hdiff_int hdom hpw
      rw [integral_add ((hvnW_int n).const_mul 2) (integrableOn_const (hs :=
        measure_Icc_lt_top.ne)),
        integral_const_mul, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le hTpos.le, sub_zero] at hm
      linarith
    have heq0 : ∫ s in Icc 0 T, ‖incl01 (W s) - w_lim s‖ ^ 2 = 0 :=
      le_antisymm hzero (integral_nonneg fun _ ↦ sq_nonneg _)
    exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hdiff_int).1 heq0).mono
      fun s hs ↦ sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hs))
  have hh1 : ∀ᵐ s ∂μ, HasH1Reg2D (w_lim s) := hW_ae.mono fun s hs ↦ (hasH1Reg2D_iff _).2 ⟨W s, hs⟩
  have hW_toH1 : ∀ᵐ s ∂μ, toH1 (w_lim s) = W s :=
    hW_ae.mono fun s hs ↦ by rw [← hs, toH1_inclusionVec]
  have hm1 : AEStronglyMeasurable (fun s ↦ toH1 (w_lim s)) μ :=
    hW_meas.congr (hW_toH1.mono fun _ h ↦ h.symm)
  have hi1 : IntegrableOn (fun s ↦ ‖toH1 (w_lim s)‖ ^ 2) (Icc 0 T) volume :=
    hW_sq_int.congr (hW_toH1.mono fun _ h ↦ by dsimp only; rw [h])
  obtain ⟨M_w, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  have hrhs_lim_sq := nsWeakRHS2D_sq_integrableOn hL (ν := ν) hMw hm1 hi1 hfm hfi
  have hrhs_lim_int := int_of_sq hrhs_lim_sq.1 hrhs_lim_sq.2
  have hCL_nn := ladyzhenskayaConst_nonneg L
  set M_G := 3 * ν ^ 2 * T + 3 * ladyzhenskayaConst L ^ 2 * B₁ +
    3 * ladyzhenskayaConst L ^ 2 * ∫ s in Icc 0 T, ‖W s‖ ^ 2
  refine ⟨w_lim, (weakNSSol2D_iff ..).2
    ⟨hTpos.le, hw_zero, hw_sol, hw_cont, hh1, hm1, hi1, fun t ht ↦ ?_⟩⟩
  have hrhs_tendsto :
      Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, nsWeakRHS2D L hL ν f (w n) s) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, nsWeakRHS2D L hL ν f w_lim s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (show Tendsto (fun n ↦ Real.sqrt ((∫ s in Icc 0 T, ‖v n s - W s‖ ^ 2) * M_G)) atTop (𝓝 0) by
        simpa only [Function.comp_def, zero_mul, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto (0 * M_G)).comp (hVW_lim.mul_const M_G))
    obtain ⟨M_n, hMn⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn ((weakNSSol2D_iff ..).1 (hw n)).2.2.2.1
    have hrhs_n_sq := nsWeakRHS2D_sq_integrableOn hL (ν := ν) hMn
      ((weakNSSol2D_iff ..).1 (hw n)).2.2.2.2.2.1 ((weakNSSol2D_iff ..).1 (hw n)).2.2.2.2.2.2.1
      hfm hfi
    have hrhs_n_int := int_of_sq hrhs_n_sq.1 hrhs_n_sq.2
    rw [← intervalIntegral.integral_sub (ii_of_icc hrhs_n_int (left_mem_Icc.2 hTpos.le) ht ht.1)
      (ii_of_icc hrhs_lim_int (left_mem_Icc.2 hTpos.le) ht ht.1)]
    have hdiff_int := (hrhs_n_int.sub hrhs_lim_int).norm
    let A (s : ℝ) : ℝ := ‖v n s - W s‖
    let G (s : ℝ) : ℝ := ν + ladyzhenskayaConst L * ‖v n s‖ + ladyzhenskayaConst L * ‖W s‖
    have hvn_m : AEStronglyMeasurable (v n) μ :=
      ((strongNSSol2D_iff ..).1 (hv n)).2.2.2.1.aestronglyMeasurable measurableSet_Icc
    have hAm : AEStronglyMeasurable A μ := (hvn_m.sub hW_meas).norm
    have hAi : IntegrableOn (fun s ↦ A s ^ 2) (Icc 0 T) volume := hvnW_int n
    have hvn_sq : IntegrableOn (fun s ↦ ‖v n s‖ ^ 2) (Icc 0 T) volume :=
      (((strongNSSol2D_iff ..).1 (hv n)).2.2.2.1.norm.pow 2).integrableOn_Icc
    have hGm : AEStronglyMeasurable G μ :=
      (aestronglyMeasurable_const.add (hvn_m.norm.const_mul _)).add (hW_meas.norm.const_mul _)
    have hG1 : IntegrableOn (fun s ↦ 3 * ν ^ 2 + 3 * ladyzhenskayaConst L ^ 2 * ‖v n s‖ ^ 2)
        (Icc 0 T) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hvn_sq.const_mul _)
    have hGsq_dom : IntegrableOn (fun s ↦ 3 * ν ^ 2 + 3 * ladyzhenskayaConst L ^ 2 * ‖v n s‖ ^ 2 +
        3 * ladyzhenskayaConst L ^ 2 * ‖W s‖ ^ 2) (Icc 0 T) volume :=
          hG1.add (hW_sq_int.const_mul _)
    have hGi : IntegrableOn (fun s ↦ G s ^ 2) (Icc 0 T) volume := hGsq_dom.mono' (hGm.pow 2)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (sq3_le _ _ _).trans_eq (by ring))
    have hAG_int : IntegrableOn (fun s ↦ A s * G s) (Icc 0 T) volume :=
      (hAi.add hGi).mono' (hAm.mul hGm) (Eventually.of_forall fun s ↦ by
        have hAnn : 0 ≤ A s := norm_nonneg _
        have hGnn : 0 ≤ G s := by dsimp only [G]; positivity
        rw [Real.norm_of_nonneg (mul_nonneg hAnn hGnn), Pi.add_apply]
        nlinarith [sq_nonneg (A s - G s)])
    have hpw : ∀ᵐ s ∂μ,
        ‖nsWeakRHS2D L hL ν f (w n) s - nsWeakRHS2D L hL ν f w_lim s‖ ≤ A s * G s :=
      hW_toH1.mono fun s hs ↦ by
        have hsub_rhs : nsWeakRHS2D L hL ν f (w n) s - nsWeakRHS2D L hL ν f w_lim s =
            -(ν : ℂ) • lapM1CLM2D L (v n s - W s) - lerayProj2D L (-1)
              (weakConvectDual2D L hL (v n s - W s) (v n s) +
                weakConvectDual2D L hL (W s) (v n s - W s)) := by
          simp only [nsWeakRHS2D_def, htoH1_w, hs]
          rw [← weakConvectDual2D_sub_self hL (v n s) (W s)]
          change -(ν : ℂ) • lapM1CLM2D L (v n s) - _ + _ - (-(ν : ℂ) • lapM1CLM2D L (W s) - _ + _) =
            -(ν : ℂ) • lapM1CLM2D L (v n s - W s) - _
          rw [map_sub, map_sub, smul_sub]; abel
        rw [hsub_rhs]
        have h1 : ‖-(ν : ℂ) • lapM1CLM2D L (v n s - W s)‖ ≤ ν * A s := by
          rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hν.le]
          exact mul_le_mul_of_nonneg_left
            ((norm_vecNegLaplacian2D_le L (-1) _).trans (norm_inclusionVec2D_le _ _)) hν.le
        have h2 : ‖lerayProj2D L (-1) (weakConvectDual2D L hL (v n s - W s) (v n s) +
              weakConvectDual2D L hL (W s) (v n s - W s))‖ ≤
            ladyzhenskayaConst L * A s * ‖v n s‖ + ladyzhenskayaConst L * ‖W s‖ * A s :=
          (norm_lerayProj2D_le L (-1) _).trans ((norm_add_le _ _).trans (add_le_add
            (norm_weakConvectDual2D_le_h1 hL (v n s - W s) (v n s))
            (norm_weakConvectDual2D_le_h1 hL (W s) (v n s - W s))))
        exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [A, G]; ring))
    have hG_bd : ∫ s in Icc 0 T, G s ^ 2 ≤ M_G := by
      have h1 := integral_mono_ae hGi hGsq_dom
        (Eventually.of_forall fun s ↦ (sq3_le _ _ _).trans_eq (by ring))
      rw [integral_add hG1 (hW_sq_int.const_mul _),
        integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) (hvn_sq.const_mul _),
        setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hTpos.le, sub_zero,
        integral_const_mul, integral_const_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left (hwn_bds n).2
        (by positivity : 0 ≤ 3 * ladyzhenskayaConst L ^ 2)
      dsimp only [M_G]; linarith
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans <|
      (int_le_icc hdiff_int (fun _ ↦ norm_nonneg _) ht).trans <|
      (integral_mono_ae hdiff_int hAG_int hpw).trans <|
      (integral_mul_le_sqrt_mul hAm hAi hGm hGi).trans
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hG_bd (integral_nonneg fun _ ↦ sq_nonneg _)))
  exact tendsto_nhds_unique ((inclM10.continuous.tendsto _).comp (hw_tendsto t ht))
    ((((inclM10.continuous.tendsto _).comp hw0_lim).add hrhs_tendsto).congr fun n ↦ by
      dsimp only [Function.comp_apply]; rw [hw0 n]
      exact (((weakNSSol2D_iff ..).1 (hw n)).2.2.2.2.2.2.2 t ht).symm)

/-- **2D Weak `L²` Well-Posedness on `[0, T]`**: for every rectangular periodic box
`Ω = ∏ (0, L_j)`, viscosity `ν > 0`, horizon `T ≥ 0`, solenoidal initial datum `u₀ ∈ L²(Ω)²`, and
real-valued forcing `f ∈ L²(0, T; L²(Ω)²)`, there exists a weak `L²` solution `u` on `[0, T]`, and
any other weak `L²` solution with the same data agrees with `u` on `[0, T]`. -/
theorem existsUnique_weakNSSol2D
    {L : Fin 2 → ℝ} (hL : ∀ j, 0 < L j) {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    {u₀ : PeriodicVecField2D L 0} (hu₀ : IsSolenoidal2D u₀)
    {f : ℝ → PeriodicVecField2D L 0}
    (hf_real : ∀ t ∈ Icc 0 T, IsRealVec2D (f t))
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    ∃ u : ℝ → PeriodicVecField2D L 0, WeakNSSol2D L hL ν T u₀ f u ∧
      ∀ v : ℝ → PeriodicVecField2D L 0, WeakNSSol2D L hL ν T u₀ f v → EqOn v u (Icc 0 T) := by
  obtain ⟨u, hu⟩ := exists_weakNSSol2D hL hν hT hu₀ hf_real hfm hfi
  exact ⟨u, hu, fun _ hv ↦ hv.eqOn_of_same_data hν hu hfm hfi⟩

/-- **Weak--Strong Coincidence**: whenever the initial datum `u₀` lies in `H¹(Ω)²`, every weak `L²`
solution `w` on `[0, T]` coincides with the embedded strong `H¹` solution `u` on `[0, T]`. -/
theorem weakNSSol2D_eqOn_strongNSSol2D
    {L : Fin 2 → ℝ} {hL : ∀ j, 0 < L j} {ν T : ℝ} (hν : 0 < ν)
    {u₀ : PeriodicVecField2D L 1} {f : ℝ → PeriodicVecField2D L 0}
    {w : ℝ → PeriodicVecField2D L 0} {u : ℝ → PeriodicVecField2D L 1}
    (hw : WeakNSSol2D L hL ν T (inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) u₀) f w)
    (hu : StrongNSSol2D L hL ν T u₀ f u)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    EqOn w (fun t ↦ inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u t)) (Icc 0 T) :=
  hw.eqOn_of_same_data hν (hu.toWeakNSSol2D hfm hfi) hfm hfi

end FiniteHorizon

/-! ### 3. Global `[0, ∞)` Strong and Weak Existence -/

section GlobalSolutions

/-- **Global `[0, ∞)` Strong `H¹` Existence with Bounded Real-Preserving Linear Feedback**: given
locally square-integrable real-valued forcing `f ∈ L²_loc([0, ∞); L²(Ω)²)`, bounded real-preserving
linear feedback `K : L² →L[ℂ] L²`, viscosity `ν > 0`, and solenoidal `u₀ ∈ H¹(Ω)²`, there exists a
single global trajectory `u : ℝ → H¹(Ω)²` solving the feedback 2D periodic Navier--Stokes system on
`[0, T]` for every `T ≥ 0`. -/
theorem exists_global_strongNSSol2D_feedback {L : Fin 2 → ℝ} (hL : ∀ j, 0 < L j) {ν : ℝ}
    (hν : 0 < ν) (K : PeriodicVecField2D L 0 →L[ℂ] PeriodicVecField2D L 0)
    (hK_real : ∀ v, IsRealVec2D v → IsRealVec2D (K v))
    {u₀ : PeriodicVecField2D L 1} (hu₀ : IsSolenoidal2D u₀) {f : ℝ → PeriodicVecField2D L 0}
    (hf_real : ∀ t ≥ 0, IsRealVec2D (f t))
    (hfm : ∀ T ≥ 0, AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : ∀ T ≥ 0, IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    ∃ u : ℝ → PeriodicVecField2D L 1, ∀ T ≥ 0, StrongNSSol2D L hL ν T u₀
      (fun t ↦ f t - K (inclusionVec2D (by norm_num : (0 : ℝ) ≤ 1) (u t))) u := by
  have hsol_ex (n : ℕ) := exists_strongNSSol2D_feedback hL hν (Nat.cast_nonneg n) K hK_real hu₀
    (fun t ht ↦ hf_real t ht.1) (hfm n (Nat.cast_nonneg n)) (hfi n (Nat.cast_nonneg n))
  let v (n : ℕ) : ℝ → VF L 1 := (hsol_ex n).choose
  have hv (n : ℕ) := (hsol_ex n).choose_spec
  have hcompat {m n : ℕ} (hmn : m ≤ n) : EqOn (v m) (v n) (Icc 0 (m : ℝ)) :=
    (hv m).eqOn_of_same_feedback_data hν K ((hv n).mono (Nat.cast_nonneg m) (Nat.cast_le.2 hmn))
      (hfm m (Nat.cast_nonneg m)) (hfi m (Nat.cast_nonneg m))
  refine ⟨fun t ↦ v ⌈t⌉₊ t, fun T hT ↦ ?_⟩
  have heq : EqOn (v ⌈T⌉₊) (fun t ↦ v ⌈t⌉₊ t) (Icc 0 T) := fun t ht ↦
    (hcompat (Nat.ceil_le.2 (ht.2.trans (Nat.le_ceil T))) ⟨ht.1, Nat.le_ceil t⟩).symm
  exact strongNSSol2D_congr ((hv ⌈T⌉₊).mono hT (Nat.le_ceil T)) heq
    fun t ht ↦ congrArg (fun x ↦ f t - K (incl01 x)) (heq ht)

/-- **Global `[0, ∞)` Strong `H¹` Existence**: given locally square-integrable real-valued forcing
`f ∈ L²_loc([0, ∞); L²(Ω)²)`, viscosity `ν > 0`, and solenoidal `u₀ ∈ H¹(Ω)²`, there exists a
single global trajectory `u : ℝ → H¹(Ω)²` solving the 2D periodic Navier--Stokes equations on
`[0, T]` for every `T ≥ 0`. -/
theorem exists_global_strongNSSol2D {L : Fin 2 → ℝ} (hL : ∀ j, 0 < L j) {ν : ℝ} (hν : 0 < ν)
    {u₀ : PeriodicVecField2D L 1} (hu₀ : IsSolenoidal2D u₀) {f : ℝ → PeriodicVecField2D L 0}
    (hf_real : ∀ t ≥ 0, IsRealVec2D (f t))
    (hfm : ∀ T ≥ 0, AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : ∀ T ≥ 0, IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    ∃ u : ℝ → PeriodicVecField2D L 1, ∀ T ≥ 0, StrongNSSol2D L hL ν T u₀ f u := by
  obtain ⟨u, hu⟩ := exists_global_strongNSSol2D_feedback hL hν 0
    (fun _ _ ↦ isRealVec2D_zero) hu₀ hf_real hfm hfi
  exact ⟨u, fun T hT ↦ by simpa only [zero_apply, sub_zero] using hu T hT⟩

/-- **Global `[0, ∞)` Weak `L²` Existence**: given locally square-integrable real-valued forcing
`f ∈ L²_loc([0, ∞); L²(Ω)²)`, viscosity `ν > 0`, and solenoidal `u₀ ∈ L²(Ω)²`, there exists a
single global trajectory `u : ℝ → L²(Ω)²` solving the weak 2D periodic Navier--Stokes equations on
`[0, T]` for every `T ≥ 0`. -/
theorem exists_global_weakNSSol2D {L : Fin 2 → ℝ} (hL : ∀ j, 0 < L j) {ν : ℝ} (hν : 0 < ν)
    {u₀ : PeriodicVecField2D L 0} (hu₀ : IsSolenoidal2D u₀) {f : ℝ → PeriodicVecField2D L 0}
    (hf_real : ∀ t ≥ 0, IsRealVec2D (f t))
    (hfm : ∀ T ≥ 0, AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : ∀ T ≥ 0, IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    ∃ u : ℝ → PeriodicVecField2D L 0, ∀ T ≥ 0, WeakNSSol2D L hL ν T u₀ f u := by
  have hsol_ex (n : ℕ) := exists_weakNSSol2D hL hν (Nat.cast_nonneg n) hu₀
    (fun t ht ↦ hf_real t ht.1) (hfm n (Nat.cast_nonneg n)) (hfi n (Nat.cast_nonneg n))
  let w (n : ℕ) : ℝ → VF L 0 := (hsol_ex n).choose
  have hw (n : ℕ) := (hsol_ex n).choose_spec
  have hcompat {m n : ℕ} (hmn : m ≤ n) : EqOn (w m) (w n) (Icc 0 (m : ℝ)) :=
    (hw m).eqOn_of_same_data hν ((hw n).mono (Nat.cast_nonneg m) (Nat.cast_le.2 hmn))
      (hfm m (Nat.cast_nonneg m)) (hfi m (Nat.cast_nonneg m))
  refine ⟨fun t ↦ w ⌈t⌉₊ t, fun T hT ↦ ?_⟩
  have heq : EqOn (w ⌈T⌉₊) (fun t ↦ w ⌈t⌉₊ t) (Icc 0 T) := fun t ht ↦
    (hcompat (Nat.ceil_le.2 (ht.2.trans (Nat.le_ceil T))) ⟨ht.1, Nat.le_ceil t⟩).symm
  exact weakNSSol2D_congr ((hw ⌈T⌉₊).mono hT (Nat.le_ceil T)) heq fun _ _ ↦ rfl

end GlobalSolutions

end PeriodicNavierStokes2D
