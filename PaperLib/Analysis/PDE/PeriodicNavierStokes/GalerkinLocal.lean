module

public import PaperLib.Analysis.PDE.PeriodicNavierStokes.LionsMagenes

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Galerkin Local Existence, Gluing, and `H¹` Continuation for 3D Periodic Navier--Stokes

Local-in-time existence of strong `H¹` solutions for 3D incompressible periodic Navier--Stokes on
`𝕋³ = (ℝ / 2πℤ)³` via radially clamped Fourier-Galerkin approximations, interval gluing, the `H¹`
continuation criterion, and the concrete decaying viscous shear-mode solution witness.

## Main declarations

* `PeriodicNavierStokes.exists_strongNSSol_local`: uniform local-in-time strong `H¹` existence.
* `PeriodicNavierStokes.StrongNSSol.glue`: interval gluing for strong `H¹` solutions.
* `PeriodicNavierStokes.exists_strongNSSol_extension`: `H¹` blow-up / continuation criterion.
* `PeriodicNavierStokes.decayingShearMode`, `PeriodicNavierStokes.decayingShearMode_def`,
  `PeriodicNavierStokes.decayingShearMode_zero`, `PeriodicNavierStokes.decayingShearMode_ne_zero`,
  `PeriodicNavierStokes.strongNSSol_shearMode`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open PeriodicBox hiding mul mul_comm mul_assoc add_mul mul_add sub_mul mul_sub smul_mul mul_smul
  zero_mul mul_zero
open scoped ENNReal InnerProductSpace

namespace PeriodicNavierStokes

/-! ### 1. Galerkin Approximation and Local Strong `H¹` Existence -/

section GalerkinExistence

private abbrev incl01 : VecSobolev 1 →L[ℂ] VecSobolev 0 := vecInclusion (by norm_num)

private abbrev incl12 : VecSobolev 2 →L[ℂ] VecSobolev 1 := vecInclusion (by norm_num)

private abbrev incl02 : VecSobolev 2 →L[ℂ] VecSobolev 0 := vecInclusion (by norm_num)

private abbrev lap0CLM : VecSobolev 2 →L[ℂ] VecSobolev 0 :=
  vecNegLaplacian.comp (vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2))

private abbrev lift12 (N : ℕ) : VecSobolev 1 →L[ℂ] VecSobolev 2 := galerkinLift N (by norm_num)

private abbrev lift01 (N : ℕ) : VecSobolev 0 →L[ℂ] VecSobolev 1 := galerkinLift N (by norm_num)

private theorem norm_lap0_le (v : VecSobolev 2) : ‖lap0CLM v‖ ≤ ‖v‖ :=
  (norm_vecNegLaplacian_le _).trans_eq (norm_vecInclusion_of_eq (by norm_num) v)

private theorem norm_sq_le_four_lap0 {v : VecSobolev 2} (hm : IsMeanZero v) :
    ‖v‖ ^ 2 ≤ 4 * ‖lap0CLM v‖ ^ 2 := by
  have h := norm_sq_vecSobolev_le_four_mul_norm_sq_vecNegLaplacian (s := 0)
    (u := vecInclusion (by norm_num : (0 : ℝ) + 2 ≤ 2) v) (hm.vecInclusion _)
  rwa [norm_vecInclusion_of_eq (by norm_num)] at h

private theorem mode_nn (s : ℝ) {r : ℝ} (u : VecSobolev r) (k : Fin 3 → ℤ) :
    0 ≤ (2 * Real.pi) ^ 3 * (1 + freqSq torusSides k) ^ s *
      ∑ i : Fin 3, ‖vecCoeff u k i‖ ^ 2 :=
  mul_nonneg (mul_nonneg (by positivity)
    (Real.rpow_nonneg (by linarith [freqSq_nonneg torusSides k]) s))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem re_inner_le_mul {s : ℝ} (a b : VecSobolev s) : |(⟪a, b⟫_ℂ).re| ≤ ‖a‖ * ‖b‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

private theorem aem_re_inner {s : ℝ} {μ : Measure ℝ} {a b : ℝ → VecSobolev s}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    AEStronglyMeasurable (fun τ ↦ (⟪a τ, b τ⟫_ℂ).re) μ :=
  (Complex.reCLM.continuous.comp continuous_inner).comp_aestronglyMeasurable (ha.prodMk hb)

private theorem ii_of_icc {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    {T s t : ℝ} (hg : IntegrableOn g (Icc 0 T) volume) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hst : s ≤ t) : IntervalIntegrable g volume s t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hst).2 (hg.mono_set (Icc_subset_Icc hs.1 ht.2))

private theorem int_le_icc {g : ℝ → ℝ} {T t : ℝ} (hg : IntegrableOn g (Icc 0 T) volume)
    (hnn : ∀ x, 0 ≤ g x) (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, g s ≤ ∫ s in Icc 0 T, g s := by
  rw [intervalIntegral.integral_of_le ht.1]
  exact setIntegral_mono_set hg (Eventually.of_forall hnn)
    (Eventually.of_forall fun _ h ↦ ⟨h.1.le, h.2.trans ht.2⟩)

private theorem aem_cont {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) : AEStronglyMeasurable g (volume.restrict (Icc a b)) :=
  hg.aestronglyMeasurable measurableSet_Icc

private theorem sq_int_cont {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {a b : ℝ}
    (hg : ContinuousOn g (Icc a b)) : IntegrableOn (fun s ↦ ‖g s‖ ^ 2) (Icc a b) volume :=
  (hg.norm.pow 2).integrableOn_Icc

private theorem aem_clm {r : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : VecSobolev r →L[ℂ] F) {u : ℝ → VecSobolev r} {a b : ℝ} (hu : ContinuousOn u (Icc a b)) :
    AEStronglyMeasurable (fun s ↦ L (u s)) (volume.restrict (Icc a b)) :=
  aem_cont (L.continuous.comp_continuousOn hu)

private theorem sq_int_clm {r s : ℝ} (L : VecSobolev r →L[ℂ] VecSobolev s) {u : ℝ → VecSobolev r}
    {a b : ℝ} (hu : ContinuousOn u (Icc a b)) :
    IntegrableOn (fun t ↦ ‖L (u t)‖ ^ 2) (Icc a b) volume :=
  sq_int_cont (L.continuous.comp_continuousOn hu)

private theorem aem_sq_le {r s : ℝ} (L : VecSobolev r →L[ℂ] VecSobolev s)
    (hL : ∀ x, ‖L x‖ ≤ ‖x‖) {u : ℝ → VecSobolev r} {S : Set ℝ}
    (hm : AEStronglyMeasurable u (volume.restrict S))
    (hi : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) S volume) :
    AEStronglyMeasurable (fun t ↦ L (u t)) (volume.restrict S) ∧
    IntegrableOn (fun t ↦ ‖L (u t)‖ ^ 2) S volume :=
  ⟨L.continuous.comp_aestronglyMeasurable hm, hi.mono'
    ((L.continuous.comp_aestronglyMeasurable hm).norm.pow 2) (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hL _) 2)⟩

private theorem int_mul_cont {k u : ℝ → ℝ} {a b : ℝ} (hk : IntegrableOn k (Icc a b) volume)
    (hu : ContinuousOn u (Icc a b)) : IntegrableOn (fun s ↦ k s * u s) (Icc a b) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hk.norm.mul_const (max M 0)).mono' (hk.aestronglyMeasurable.mul (aem_cont hu))
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _))

private theorem int_of_sq {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {a b : ℝ}
    (hm : AEStronglyMeasurable g (volume.restrict (Icc a b)))
    (hi : IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Icc a b) volume) : IntegrableOn g (Icc a b) volume :=
  ((integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).add hi).mono' hm
    (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖g t‖ - 1)])

private theorem int_sq_sub {E : Type*} [NormedAddCommGroup E] {a b : ℝ → E} {S : Set ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict S))
    (hai : IntegrableOn (fun t ↦ ‖a t‖ ^ 2) S)
    (hb : AEStronglyMeasurable b (volume.restrict S))
    (hbi : IntegrableOn (fun t ↦ ‖b t‖ ^ 2) S) :
    IntegrableOn (fun t ↦ ‖a t - b t‖ ^ 2) S volume :=
  ((hai.const_mul 2).add (hbi.const_mul 2)).mono' ((ha.sub hb).norm.pow 2) <|
    Eventually.of_forall fun t ↦ by
      simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a t) (b t)) 2
      nlinarith [sq_nonneg (‖a t‖ - ‖b t‖)]

private theorem ii_re_inner {s' T s t : ℝ} {a b : ℝ → VecSobolev s'} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (hst : s ≤ t) (ha : AEStronglyMeasurable a (volume.restrict (Icc 0 T)))
    (hai : IntegrableOn (fun τ ↦ ‖a τ‖ ^ 2) (Icc 0 T) volume)
    (hb : AEStronglyMeasurable b (volume.restrict (Icc 0 T)))
    (hbi : IntegrableOn (fun τ ↦ ‖b τ‖ ^ 2) (Icc 0 T) volume) :
    IntervalIntegrable (fun τ ↦ (⟪a τ, b τ⟫_ℂ).re) volume s t := by
  have hsub := Icc_subset_Icc hs.1 ht.2; rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  refine ((hai.mono_set hsub).add (hbi.mono_set hsub)).mono'
    (aem_re_inner (ha.mono_measure (Measure.restrict_mono hsub le_rfl))
      (hb.mono_measure (Measure.restrict_mono hsub le_rfl))) (Eventually.of_forall fun τ ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        nlinarith [re_inner_le_mul (a τ) (b τ), sq_nonneg (‖a τ‖ - ‖b τ‖)])

private theorem young_75_85 {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ) :
    a ^ ((7 : ℝ) / 5) * b ^ ((8 : ℝ) / 5) ≤ δ * b ^ 2 + (1 / (5 * δ ^ 4)) * a ^ 7 := by
  have hy := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / 5) (w₂ := 4 / 5)
    (p₁ := a ^ 7 / δ ^ 4) (p₂ := δ * b ^ 2) (by norm_num) (by norm_num) (by positivity)
    (by positivity) (by norm_num)
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hδ.le (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ha,
    ← Real.rpow_mul hδ.le, ← Real.rpow_mul hb] at hy
  norm_num at hy
  rw [show a ^ ((7 : ℝ) / 5) / δ ^ ((4 : ℝ) / 5) * (δ ^ ((4 : ℝ) / 5) * b ^ ((8 : ℝ) / 5)) =
    a ^ ((7 : ℝ) / 5) * b ^ ((8 : ℝ) / 5) by field_simp [(Real.rpow_pos_of_pos hδ _).ne']] at hy
  nlinarith [show 1 / 5 * (a ^ 7 / δ ^ 4) = 1 / (5 * δ ^ 4) * a ^ 7 by ring,
    mul_nonneg hδ.le (sq_nonneg b)]

private theorem exists_stretch_young {ν : ℝ} (hν : 0 < ν) :
    ∃ K > 0, ∀ v : VecSobolev 2, IsRealValued v → IsDivFree v →
      2 * (⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 2 - 1) (spectralCurl v),
        vecConvectH1 (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl v)) v⟫_ℂ).re ≤
        ν / 8 * ‖v‖ ^ 2 + K * ‖incl12 v‖ ^ 7 := by
  obtain ⟨C₀, hC₀, hstr⟩ := exists_norm_re_inner_vecNegLaplacian_vecConvectH1_le
  set δ := ν / (16 * C₀); refine ⟨2 * C₀ / (5 * δ ^ 4), by positivity, fun v hvr hvd ↦ ?_⟩
  have h0 := hstr v hvr hvd
  rw [re_inner_vecNegLaplacian_vecConvectH1_eq hvr hvd, abs_neg, mul_assoc] at h0
  have h1 := ((le_abs_self _).trans h0).trans (mul_le_mul_of_nonneg_left
    (young_75_85 (norm_nonneg _) (norm_nonneg _) (by positivity : 0 < δ)) hC₀.le)
  have h2 : 2 * (C₀ * (δ * ‖v‖ ^ 2 + 1 / (5 * δ ^ 4) * ‖incl12 v‖ ^ 7)) =
      ν / 8 * ‖v‖ ^ 2 + 2 * C₀ / (5 * δ ^ 4) * ‖incl12 v‖ ^ 7 := by
    dsimp only [δ]; field_simp [hC₀.ne']; ring
  linarith

private def galerkinRHS (ν R : ℝ) (N : ℕ) (f : ℝ → VecSobolev 0) (t : ℝ)
    (v : VecSobolev 1) : VecSobolev 1 :=
  let vN := galerkinProj N v; let cN := clampBall R vN
  lift01 N (lerayProj (-(ν : ℂ) • lap0CLM (lift12 N vN) -
    vecConvectH1 cN (lift12 N cN) + f t))

private def galerkinSubspace (N : ℕ) : Submodule ℝ (VecSobolev 1) where
  carrier := {v | galerkinProj N v = v ∧ IsRealValued v ∧ IsMeanZero v ∧ IsDivFree v}
  add_mem' := fun ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ ↦
    ⟨by rw [map_add, a1, b1], a2.add b2, a3.add b3, a4.add b4⟩
  zero_mem' := ⟨map_zero _, isRealValued_zero 1, isMeanZero_zero 1, isDivFree_zero 1⟩
  smul_mem' := fun r _ ⟨a1, a2, a3, a4⟩ ↦ ⟨vecSobolev_ext fun k i ↦ by
    have h := congrArg (fun w : VecSobolev 1 ↦ vecCoeff w k i) a1
    simp only [vecCoeff_galerkinProj, vecCoeff_real_smul] at h ⊢
    by_cases hk : ∀ j : Fin 3, (k j).natAbs ≤ N
    · rw [ite_eq_left hk]
    · rw [ite_eq_right hk] at h ⊢; rw [← h, mul_zero],
    a2.real_smul r, a3.real_smul r, a4.real_smul r⟩

private theorem isClosed_galerkinSubspace (N : ℕ) :
    IsClosed (galerkinSubspace N : Set (VecSobolev 1)) := by
  rw [show (galerkinSubspace N : Set (VecSobolev 1)) = {v | galerkinProj N v = v} ∩
      ((⋂ k, ⋂ i, {v | vecCoeffCLM 1 (-k) i v = starRingEnd ℂ (vecCoeffCLM 1 k i v)}) ∩
      ((⋂ i, {v | vecCoeffCLM 1 0 i v = 0}) ∩
      (⋂ k, {v | ∑ j : Fin 3, ((k j : ℝ) : ℂ) * vecCoeffCLM 1 k j v = 0}))) by
    ext v; simp [galerkinSubspace, isRealValued_iff, isMeanZero_iff, isDivFree_iff,
      vecCoeffCLM_apply]]
  exact (isClosed_eq (galerkinProj N).continuous continuous_id).inter <|
    (isClosed_iInter fun k ↦ isClosed_iInter fun i ↦ isClosed_eq (vecCoeffCLM 1 (-k) i).continuous
      (Complex.conjCLE.continuous.comp (vecCoeffCLM 1 k i).continuous)).inter <|
    (isClosed_iInter fun i ↦ isClosed_eq (vecCoeffCLM 1 0 i).continuous continuous_const).inter <|
    isClosed_iInter fun k ↦ isClosed_eq (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (vecCoeffCLM 1 k j).continuous) continuous_const

private theorem galerkinRHS_mem_subspace {ν R : ℝ} (N : ℕ) {w : VecSobolev 0}
    (hw : IsRealValued w) {v : VecSobolev 1} (hv : v ∈ galerkinSubspace N) :
    galerkinRHS ν R N (fun _ ↦ w) 0 v ∈ galerkinSubspace N := by
  have hcl : IsRealValued (clampBall R (galerkinProj N v)) := by
    rw [clampBall_def]; split_ifs
    · exact isRealValued_zero 1
    · exact (isRealValued_galerkinProj N hv.2.1).real_smul _
  have hlap : IsRealValued (-(ν : ℂ) • lap0CLM (lift12 N (galerkinProj N v))) := by
    rw [show -(ν : ℂ) • lap0CLM (lift12 N (galerkinProj N v)) =
        (-ν : ℝ) • lap0CLM (lift12 N (galerkinProj N v)) from
      vecSobolev_ext fun _ _ ↦ by simp [vecCoeff_real_smul]]
    exact (isRealValued_vecNegLaplacian ((isRealValued_galerkinLift N _
      (isRealValued_galerkinProj N hv.2.1)).vecInclusion _)).real_smul _
  exact ⟨vecSobolev_ext fun _ _ ↦ by simp [galerkinRHS, vecCoeff_galerkinLift]; split_ifs <;> rfl,
    isRealValued_galerkinLift N _ (isRealValued_lerayProj
      ((hlap.sub (isRealValued_vecConvectH1 hcl
        (isRealValued_galerkinLift N _ hcl))).add hw)),
    isMeanZero_galerkinLift N _ (isMeanZero_lerayProj _),
    isDivFree_galerkinLift N _ (isDivFree_lerayProj _)⟩

private theorem galerkinRHS_lipschitz {ν R : ℝ} (hR : 0 ≤ R) (N : ℕ) (f : ℝ → VecSobolev 0)
    (t : ℝ) (v₁ v₂ : VecSobolev 1) :
    ‖galerkinRHS ν R N f t v₁ - galerkinRHS ν R N f t v₂‖ ≤
      ((|ν| + 12 * prodConst 1 * R) * (1 + 3 * (N : ℝ) ^ 2)) * ‖v₁ - v₂‖ := by
  set C : ℝ := (1 + 3 * (N : ℝ) ^ 2) ^ ((1 : ℝ) / 2); have hC0 : 0 ≤ C := by positivity
  have hCsq : C * C = 1 + 3 * (N : ℝ) ^ 2 := by
    dsimp only [C]; rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  set w₁ := galerkinProj N v₁; set w₂ := galerkinProj N v₂
  set c₁ := clampBall R w₁; set c₂ := clampBall R w₂
  rw [show galerkinRHS ν R N f t v₁ - galerkinRHS ν R N f t v₂ =
      lift01 N (lerayProj (-(ν : ℂ) • lap0CLM (lift12 N (w₁ - w₂)) -
        (vecConvectH1 (c₁ - c₂) (lift12 N c₁) + vecConvectH1 c₂ (lift12 N (c₁ - c₂))))) by
    dsimp only [galerkinRHS]; rw [← map_sub, ← map_sub]; congr 2
    rw [map_sub, map_sub, smul_sub, vecConvectH1_sub_left, map_sub, vecConvectH1_sub_right]; abel]
  have hP0 : 0 ≤ 3 * prodConst 1 := mul_nonneg (by norm_num) (prodConst_nonneg 1)
  have hw : ‖w₁ - w₂‖ ≤ ‖v₁ - v₂‖ := by rw [← map_sub]; exact norm_galerkinProj_le N _
  have hc : ‖c₁ - c₂‖ ≤ 2 * ‖v₁ - v₂‖ :=
    (norm_clampBall_sub_le R w₁ w₂).trans (mul_le_mul_of_nonneg_left hw zero_le_two)
  have hL1 (x : VecSobolev 1) : ‖lift12 N x‖ ≤ C * ‖x‖ := by
    simpa only [C, show (2 - 1 : ℝ) / 2 = 1 / 2 by norm_num] using
      norm_galerkinLift_le N (by norm_num : (1 : ℝ) ≤ 2) x
  have h1 : ‖-(ν : ℂ) • lap0CLM (lift12 N (w₁ - w₂))‖ ≤ |ν| * C * ‖v₁ - v₂‖ := by
    rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_lap0_le _).trans <| (hL1 _).trans <|
      mul_le_mul_of_nonneg_left hw hC0) (abs_nonneg ν)
  have h2 :
      ‖vecConvectH1 (c₁ - c₂) (lift12 N c₁)‖ ≤ 6 * prodConst 1 * R * C * ‖v₁ - v₂‖ := by
    have := (norm_vecConvectH1_le (c₁ - c₂) (lift12 N c₁)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hc hP0) ((hL1 c₁).trans (mul_le_mul_of_nonneg_left
        (norm_clampBall_le hR w₁) hC0)) (norm_nonneg _) (by positivity)); linarith
  have h3 :
      ‖vecConvectH1 c₂ (lift12 N (c₁ - c₂))‖ ≤ 6 * prodConst 1 * R * C * ‖v₁ - v₂‖ := by
    have := (norm_vecConvectH1_le c₂ (lift12 N (c₁ - c₂))).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (norm_clampBall_le hR w₂) hP0)
      ((hL1 _).trans (mul_le_mul_of_nonneg_left hc hC0)) (norm_nonneg _) (by positivity)); linarith
  have htot := (show ‖lift01 N _‖ ≤ C * ‖lerayProj _‖ by
    simpa only [C, show (1 - 0 : ℝ) / 2 = 1 / 2 by norm_num] using
      norm_galerkinLift_le N (by norm_num : (0 : ℝ) ≤ 1) _).trans <|
    mul_le_mul_of_nonneg_left ((norm_lerayProj_le _).trans <|
      (norm_sub_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans (add_le_add h2 h3)))) hC0
  rw [← hCsq]; linarith

private structure GalerkinSol (ν T R B₂ : ℝ) (u₀ : VecSobolev 1) (f : ℝ → VecSobolev 0) (N : ℕ)
    where
  u : ℝ → VecSobolev 1
  cont : ContinuousOn u (Icc 0 T)
  init : u 0 = galerkinProj N u₀
  eq : ∀ t ∈ Icc 0 T,
    u t = galerkinProj N u₀ + ∫ s in (0 : ℝ)..t, galerkinRHS ν R N f s (u s)
  int : IntegrableOn (fun s ↦ galerkinRHS ν R N f s (u s)) (Icc 0 T) volume
  proj : ∀ t ∈ Icc 0 T, galerkinProj N (u t) = u t
  prop : ∀ t ∈ Icc 0 T, IsRealValued (u t) ∧ IsMeanZero (u t) ∧ IsDivFree (u t)
  h2 : ∀ t ∈ Icc 0 T, HasH2Reg (u t) ∧ toH2 (u t) = lift12 N (u t)
  rhs : ∀ t ∈ Icc 0 T, incl01 (galerkinRHS ν R N f t (u t)) = galerkinProj N (nsRHS ν f u t)
  lt : ∀ t ∈ Icc 0 T, ‖u t‖ < R
  h2Int : ∫ s in Icc 0 T, ‖lift12 N (u s)‖ ^ 2 ≤ B₂

private theorem GalerkinSol.nsRHS_sq {ν T R B₂ : ℝ} {u₀ : VecSobolev 1}
    {f : ℝ → VecSobolev 0} {N : ℕ} (sN : GalerkinSol ν T R B₂ u₀ f N)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume) :
    AEStronglyMeasurable (nsRHS ν f sN.u) (volume.restrict (Icc 0 T)) ∧
    IntegrableOn (fun s ↦ ‖nsRHS ν f sN.u s‖ ^ 2) (Icc 0 T) volume :=
  nsRHS_sq_integrableOn (fun s hs ↦ (sN.lt s hs).le) (aem_cont sN.cont)
    ((aem_clm (lift12 N) sN.cont).congr ((ae_restrict_mem measurableSet_Icc).mono
      fun s hs ↦ (sN.h2 s hs).2.symm))
    ((sq_int_clm (lift12 N) sN.cont).congr ((ae_restrict_mem measurableSet_Icc).mono
      fun s hs ↦ by dsimp only; rw [(sN.h2 s hs).2])) hfm hfi

private theorem galerkin_lions_magenes {T : ℝ} (hT : 0 ≤ T) (N : ℕ) {z h : ℝ → VecSobolev 1}
    {g : ℝ → VecSobolev 0} (hz_c : ContinuousOn z (Icc 0 T))
    (hz_p : ∀ s ∈ Icc 0 T, galerkinProj N (z s) = z s) (hh_i : IntegrableOn h (Icc 0 T) volume)
    (hz_eq : ∀ t ∈ Icc 0 T, z t = z 0 + ∫ s in (0 : ℝ)..t, h s)
    (hhg : ∀ s ∈ Icc 0 T, incl01 (h s) = g s)
    (hg_m : AEStronglyMeasurable g (volume.restrict (Icc 0 T)))
    (hg_sq : IntegrableOn (fun s ↦ ‖g s‖ ^ 2) (Icc 0 T) volume) :
    (∀ t ∈ Icc 0 T, ‖incl01 (z t)‖ ^ 2 - ‖incl01 (z 0)‖ ^ 2 =
      2 * ∫ s in (0 : ℝ)..t, (⟪incl01 (z s), g s⟫_ℂ).re) ∧
    (∀ t ∈ Icc 0 T, ‖z t‖ ^ 2 - ‖z 0‖ ^ 2 = 2 * ∫ s in (0 : ℝ)..t,
      ((⟪incl01 (z s), g s⟫_ℂ).re + (⟪lap0CLM (lift12 N (z s)), g s⟫_ℂ).re)) := by
  have hh2 (s : ℝ) (hs : s ∈ Icc 0 T) : HasH2Reg (z s) ∧ toH2 (z s) = lift12 N (z s) := by
    have hi : incl12 (lift12 N (z s)) = z s := by
      rw [vecInclusion_galerkinLift, ← galerkinProj_def]; exact hz_p s hs
    exact ⟨(hasH2Reg_iff _).2 ⟨lift12 N (z s), hi⟩,
      vecInclusion_injective (by norm_num : (1 : ℝ) ≤ 2)
        (by rw [vecInclusion_toH2 ((hasH2Reg_iff _).2 ⟨_, hi⟩), hi])⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_c
  have hae := ae_restrict_mem (μ := volume) (s := Icc 0 T) measurableSet_Icc
  have hlm := lions_magenes_H1 hT ⟨M, hM⟩ (hae.mono fun s hs ↦ (hh2 s hs).1)
    ((aem_clm (lift12 N) hz_c).congr (hae.mono fun s hs ↦ (hh2 s hs).2.symm))
    ((sq_int_clm (lift12 N) hz_c).congr (hae.mono fun s hs ↦ by dsimp only; rw [(hh2 s hs).2]))
    hg_m hg_sq fun k i t ht ↦ by
      have h1 := congrArg (vecCoeffCLM 1 k i) (hz_eq t ht)
      rw [map_add, ← (vecCoeffCLM 1 k i).intervalIntegral_comp_comm
        (ii_of_icc hh_i (left_mem_Icc.2 hT) ht ht.1)] at h1
      simp only [vecCoeffCLM_apply] at h1; rw [h1]; congr 1
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        rw [← vecInclusion_coeff (by norm_num : (0 : ℝ) ≤ 1), hhg s ⟨hs.1, hs.2.trans ht.2⟩]
  refine ⟨fun t ht ↦ hlm.2.1 0 (left_mem_Icc.2 hT) t ht ht.1, fun t ht ↦ ?_⟩
  rw [hlm.2.2 0 (left_mem_Icc.2 hT) t ht ht.1]; congr 1
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs; dsimp only [lap0CLM, ContinuousLinearMap.comp_apply]
    rw [(hh2 s ⟨hs.1, hs.2.trans ht.2⟩).2]

private theorem galerkin_priori {ν T M₀ M_f E₀ R K_ν : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (hR : 0 < R) (hKν : 0 < K_ν) (hR_sq : R ^ 2 = 2 * E₀)
    (hE₀_eq : E₀ = M₀ ^ 2 + 32 / ν * M_f + 1) (hT_bd : K_ν * R ^ 7 * T < E₀ / 2)
    (hstretch : ∀ v : VecSobolev 2, IsRealValued v → IsDivFree v →
      2 * (⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 2 - 1) (spectralCurl v),
        vecConvectH1 (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl v)) v⟫_ℂ).re ≤
        ν / 8 * ‖v‖ ^ 2 + K_ν * ‖incl12 v‖ ^ 7)
    {u₀ : VecSobolev 1} {f : ℝ → VecSobolev 0} (N : ℕ)
    (hu₀r : IsRealValued u₀) (hu₀m : IsMeanZero u₀) (hu₀d : IsDivFree u₀) (hu₀n : ‖u₀‖ ≤ M₀)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume)
    (hMfT : ∫ s in Icc 0 T, ‖f s‖ ^ 2 ≤ M_f)
    (hfr : ∀ t ∈ Icc 0 T, IsRealValued (f t)) :
    Nonempty (GalerkinSol ν T R (4 / ν * R ^ 2) u₀ f N) := by
  let _ : CompleteSpace (galerkinSubspace N) := (isClosed_galerkinSubspace N).completeSpace_coe
  let f' (t : ℝ) := if t ∈ Icc 0 T then f t else 0
  have hf'_r (t : ℝ) : IsRealValued (f' t) := by
    dsimp only [f']; split_ifs with ht
    · exact hfr t ht
    · exact isRealValued_zero 0
  let F (t : ℝ) (v : galerkinSubspace N) : galerkinSubspace N :=
    ⟨galerkinRHS ν R N f' t v.1, galerkinRHS_mem_subspace N (hf'_r t) v.2⟩
  set L : ℝ := (|ν| + 12 * prodConst 1 * R) * (1 + 3 * (N : ℝ) ^ 2)
  have hL0 : 0 ≤ L := mul_nonneg (add_nonneg (abs_nonneg ν)
    (mul_nonneg (mul_nonneg (by norm_num) (prodConst_nonneg 1)) hR.le)) (by positivity)
  have hae := ae_restrict_mem (μ := volume) (s := Icc 0 T) measurableSet_Icc
  have hL : ODE.IsCaratheodoryLipschitzOn F 0 T (fun _ ↦ L) := by
    have hcl0 : clampBall R 0 = 0 := by rw [clampBall_def]; split_ifs <;> simp
    have h0v : IntegrableOn (fun t ↦ (F t 0).1) (Icc 0 T) volume :=
      (((lift01 N).comp lerayProj).integrable_comp (int_of_sq hfm hfi)).congr
        (hae.mono fun t ht ↦ by
          dsimp only [F, galerkinRHS, f']; rw [ite_eq_left ht]; simp [hcl0])
    let c0 (v : galerkinSubspace N) : VecSobolev 1 :=
      lift01 N (lerayProj (-(ν : ℂ) • lap0CLM (lift12 N (galerkinProj N v.1)) -
        vecConvectH1 (clampBall R (galerkinProj N v.1))
          (lift12 N (clampBall R (galerkinProj N v.1)))))
    refine ⟨hT.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hL0,
      fun v ↦ Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.1 <|
        ((aestronglyMeasurable_const (b := c0 v)).add
          (((lift01 N).comp lerayProj).continuous.comp_aestronglyMeasurable hfm)).congr
          (hae.mono fun t ht ↦ by
            dsimp only [Pi.add_apply, ContinuousLinearMap.comp_apply, F, c0, galerkinRHS, f']
            rw [ite_eq_left ht, map_add, map_add]),
      ⟨Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.1 h0v.aestronglyMeasurable,
        h0v.hasFiniteIntegral⟩,
      Eventually.of_forall fun t v₁ v₂ ↦ galerkinRHS_lipschitz hR.le N f' t v₁.1 v₂.1⟩
  let u₀N : galerkinSubspace N := ⟨galerkinProj N u₀, galerkinProj_idem N u₀,
    isRealValued_galerkinProj N hu₀r, isMeanZero_galerkinProj N hu₀m,
    isDivFree_galerkinProj N hu₀d⟩
  obtain ⟨uS, huS_c, huS_0, huS_i, huS_eq⟩ : ∃ uS : ℝ → galerkinSubspace N,
      ContinuousOn uS (Icc 0 T) ∧ uS 0 = u₀N ∧
      IntegrableOn (fun s ↦ F s (uS s)) (Icc 0 T) volume ∧
      ∀ t ∈ Icc 0 T, uS t = u₀N + ∫ s in (0 : ℝ)..t, F s (uS s) :=
    ⟨hL.forwardSol u₀N, hL.continuousOn_forwardSol u₀N, hL.forwardSol_initial u₀N,
      hL.integrableOn_comp (hL.continuousOn_forwardSol u₀N),
      hL.forwardSol_eq_add_intervalIntegral u₀N⟩
  let u (t : ℝ) := (uS t).1; let v (t : ℝ) := lift12 N (u t)
  have hcont : ContinuousOn u (Icc 0 T) := continuous_subtype_val.comp_continuousOn huS_c
  have hv_cont : ContinuousOn v (Icc 0 T) := (lift12 N).continuous.comp_continuousOn hcont
  let valCLM : galerkinSubspace N →L[ℝ] VecSobolev 1 :=
    (galerkinSubspace N).subtype.mkContinuous 1 fun _ ↦ by rw [one_mul]; rfl
  have hint : IntegrableOn (fun s ↦ galerkinRHS ν R N f s (u s)) (Icc 0 T) volume :=
    (valCLM.integrable_comp huS_i).congr (hae.mono fun s hs ↦ by
      change galerkinRHS ν R N f' s (u s) = _; dsimp only [galerkinRHS, f']; rw [ite_eq_left hs])
  have heq : ∀ t ∈ Icc 0 T,
      u t = galerkinProj N u₀ + ∫ s in (0 : ℝ)..t, galerkinRHS ν R N f s (u s) :=
    fun t ht ↦ by
      have h1 := congrArg valCLM (huS_eq t ht)
      rw [map_add, ← valCLM.intervalIntegral_comp_comm
        (ii_of_icc huS_i (left_mem_Icc.2 hT.le) ht ht.1)] at h1
      change u t = galerkinProj N u₀ + ∫ s in (0 : ℝ)..t, galerkinRHS ν R N f' s (u s) at h1
      rw [h1]; congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs; dsimp only [galerkinRHS, f']
        rw [ite_eq_left ⟨hs.1, hs.2.trans ht.2⟩]
  have hu0 : u 0 = galerkinProj N u₀ := congrArg Subtype.val huS_0
  have hh2 (t : ℝ) : HasH2Reg (u t) ∧ toH2 (u t) = v t := by
    have hi : incl12 (v t) = u t := by
      rw [vecInclusion_galerkinLift, ← galerkinProj_def]; exact (uS t).2.1
    exact ⟨(hasH2Reg_iff _).2 ⟨v t, hi⟩,
      vecInclusion_injective (by norm_num : (1 : ℝ) ≤ 2)
        (by rw [vecInclusion_toH2 ((hasH2Reg_iff _).2 ⟨_, hi⟩), hi])⟩
  have hRHS (t : ℝ) (hle : ‖u t‖ ≤ R) :
      incl01 (galerkinRHS ν R N f t (u t)) = galerkinProj N (nsRHS ν f u t) := by
    have hlap : lerayProj (-(ν : ℂ) • lap0CLM (v t)) = -(ν : ℂ) • lap0CLM (v t) := by
      rw [map_smul]; dsimp only [lap0CLM, ContinuousLinearMap.comp_apply]
      rw [lerayProj_eq_self (isMeanZero_vecNegLaplacian _)
        (isDivFree_vecNegLaplacian ((isDivFree_toH2 (hh2 t).1 (uS t).2.2.2.2).vecInclusion _
          |> fun h ↦ by rwa [(hh2 t).2] at h))]
    dsimp only [galerkinRHS] at hlap ⊢; rw [nsRHS_def]
    rw [vecInclusion_galerkinLift, ← galerkinProj_def, (uS t).2.1,
      clampBall_eq_self hR hle, (hh2 t).2, map_add, map_sub]
    change galerkinProj N (lerayProj (-(ν : ℂ) • lap0CLM (v t)) -
        lerayProj (vecConvectH1 (u t) (v t)) + lerayProj (f t)) =
      galerkinProj N (-(ν : ℂ) • lap0CLM (v t) -
        lerayProj (vecConvectH1 (u t) (v t)) + lerayProj (f t))
    rw [hlap]
  let gN (s : ℝ) := incl01 (galerkinRHS ν R N f s (u s))
  have hsq : IntegrableOn (fun s ↦ ‖gN s‖ ^ 2) (Icc 0 T) volume := by
    let P : VecSobolev 0 →L[ℂ] VecSobolev 0 := (galerkinProj N).comp lerayProj
    let A (s : ℝ) : VecSobolev 0 := -(ν : ℂ) • lap0CLM (v s) -
      vecConvectH1 (clampBall R (u s)) (lift12 N (clampBall R (u s)))
    have hcl_c := (continuous_clampBall R).comp_continuousOn hcont
    have hA_c : ContinuousOn A (Icc 0 T) :=
      (ContinuousOn.const_smul (lap0CLM.continuous.comp_continuousOn hv_cont) (-(ν : ℂ))).sub
        (continuous_vecConvectH1.comp_continuousOn
          (hcl_c.prodMk ((lift12 N).continuous.comp_continuousOn hcl_c)))
    have hPf := aem_sq_le P (fun x ↦ (norm_galerkinProj_le N _).trans (norm_lerayProj_le x)) hfm hfi
    have hgN_eq (s : ℝ) : gN s = P (A s) + P (f s) := by
      dsimp only [gN, galerkinRHS, P, A, ContinuousLinearMap.comp_apply, u, v]
      rw [vecInclusion_galerkinLift, ← galerkinProj_def, (uS s).2.1, map_add, map_add]
    exact (int_sq_sub (aem_clm P hA_c) (sq_int_clm P hA_c) hPf.1.neg
      (by simpa only [Pi.neg_apply, norm_neg] using hPf.2)).congr (Eventually.of_forall fun s ↦ by
        dsimp only [Pi.neg_apply]; rw [hgN_eq s, sub_neg_eq_add])
  have hlm_H1 := (galerkin_lions_magenes hT.le N hcont (fun s _ ↦ (uS s).2.1) hint
    (fun t ht ↦ by rw [hu0]; exact heq t ht) (fun _ _ ↦ rfl)
    (incl01.integrable_comp hint).aestronglyMeasurable hsq).2
  have hstep {t : ℝ} (ht : t ∈ Icc 0 T)
      (hR_ae : ∀ᵐ s ∂volume.restrict (Icc 0 t), ‖u s‖ ≤ R) :
      ‖u t‖ ^ 2 + (ν / 4) * (∫ s in (0 : ℝ)..t, ‖v s‖ ^ 2) < R ^ 2 := by
    have h0le : ‖u 0‖ ^ 2 ≤ M₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (by rw [hu0]; exact (norm_galerkinProj_le N u₀).trans hu₀n) 2
    have hpt : ∀ᵐ s ∂volume.restrict (Icc 0 t),
        2 * ((⟪incl01 (u s), gN s⟫_ℂ).re + (⟪lap0CLM (v s), gN s⟫_ℂ).re) ≤
        -(ν / 4) * ‖v s‖ ^ 2 + K_ν * R ^ 7 + 32 / ν * ‖f s‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hR_ae] with s _ hRs
      have hreg := (hh2 s).1; have hto := (hh2 s).2
      obtain ⟨_, hreal, hmean, hdiv⟩ := (uS s).2
      dsimp only [gN]; rw [hRHS s hRs]
      have hpu : galerkinProj N (incl01 (u s)) = incl01 (u s) := vecSobolev_ext fun k i ↦ by
        simpa only [vecCoeff_galerkinProj, vecInclusion_coeff] using
          congrArg (fun w : VecSobolev 1 ↦ vecCoeff w k i) (uS s).2.1
      have hpl : galerkinProj N (lap0CLM (v s)) = lap0CLM (v s) := vecSobolev_ext fun _ _ ↦ by
        simp only [vecCoeff_galerkinProj, ContinuousLinearMap.comp_apply, vecCoeff_vecNegLaplacian,
          vecInclusion_coeff, v, vecCoeff_galerkinLift]; split_ifs <;> simp
      rw [← inner_galerkinProj_symm, hpu, ← inner_galerkinProj_symm, hpl, ← hto]
      have hr1 := re_inner_u_nsRHS (ν := ν) hreg hreal hmean hdiv (f s)
      have hr2 := re_inner_lap_nsRHS (ν := ν) hreg hreal hdiv (f s)
      change (⟪incl01 (u s), -(ν : ℂ) • lap0CLM (toH2 (u s)) -
          lerayProj (vecConvectH1 (u s) (toH2 (u s))) + lerayProj (f s)⟫_ℂ).re =
        -ν * ‖spectralCurl (u s)‖ ^ 2 + (⟪incl01 (u s), f s⟫_ℂ).re at hr1
      change (⟪lap0CLM (toH2 (u s)), -(ν : ℂ) • lap0CLM (toH2 (u s)) -
          lerayProj (vecConvectH1 (u s) (toH2 (u s))) + lerayProj (f s)⟫_ℂ).re =
        -ν * ‖lap0CLM (toH2 (u s))‖ ^ 2 +
          (⟪vecInclusion (by norm_num : (0 : ℝ) ≤ 2 - 1) (spectralCurl (toH2 (u s))),
            vecConvectH1 (vecInclusion (by norm_num : (1 : ℝ) ≤ 2 - 1) (spectralCurl (toH2 (u s))))
              (toH2 (u s))⟫_ℂ).re + (⟪lap0CLM (toH2 (u s)), f s⟫_ℂ).re at hr2
      rw [nsRHS_def]
      change 2 * ((⟪incl01 (u s), -(ν : ℂ) • lap0CLM (toH2 (u s)) -
          lerayProj (vecConvectH1 (u s) (toH2 (u s))) + lerayProj (f s)⟫_ℂ).re +
        (⟪lap0CLM (toH2 (u s)), -(ν : ℂ) • lap0CLM (toH2 (u s)) -
          lerayProj (vecConvectH1 (u s) (toH2 (u s))) + lerayProj (f s)⟫_ℂ).re) ≤ _
      rw [hr1, hr2, hto]
      have hcoerc := norm_sq_le_four_lap0 (isMeanZero_toH2 hreg hmean); rw [hto] at hcoerc
      have hRs7 : ‖incl12 (v s)‖ ^ 7 ≤ R ^ 7 := pow_le_pow_left₀ (norm_nonneg _)
        (by rw [← hto, vecInclusion_toH2 hreg]; exact hRs) 7
      have hstr_bd := hstretch (v s) (hto ▸ isRealValued_toH2 hreg hreal)
        (hto ▸ isDivFree_toH2 hreg hdiv)
      have hf1 : (⟪incl01 (u s), f s⟫_ℂ).re ≤ ‖v s‖ * ‖f s‖ :=
        ((le_abs_self _).trans (re_inner_le_mul _ _)).trans <| mul_le_mul_of_nonneg_right
          (by rw [vecInclusion_toH2_zero hreg, hto]; exact norm_vecInclusion_le _ _) (norm_nonneg _)
      have hf2 : (⟪lap0CLM (v s), f s⟫_ℂ).re ≤ ‖v s‖ * ‖f s‖ :=
        ((le_abs_self _).trans (re_inner_le_mul _ _)).trans <|
          mul_le_mul_of_nonneg_right (norm_lap0_le _) (norm_nonneg _)
      have hquad : 4 * (‖v s‖ * ‖f s‖) ≤ ν / 8 * ‖v s‖ ^ 2 + 32 / ν * ‖f s‖ ^ 2 := by
        have : 0 ≤ (ν * ‖v s‖ - 16 * ‖f s‖) ^ 2 / (8 * ν) := by positivity
        have : ν / 8 * ‖v s‖ ^ 2 + 32 / ν * ‖f s‖ ^ 2 - 4 * (‖v s‖ * ‖f s‖) =
            (ν * ‖v s‖ - 16 * ‖f s‖) ^ 2 / (8 * ν) := by field_simp [hν.ne']; ring
        linarith
      nlinarith [mul_nonneg hν.le (sq_nonneg ‖spectralCurl (u s)‖)]
    have hi_v :=
      (ii_of_icc (sq_int_cont hv_cont) (left_mem_Icc.2 hT.le) ht ht.1).const_mul (-(ν / 4))
    have hi_f := (ii_of_icc hfi (left_mem_Icc.2 hT.le) ht ht.1).const_mul (32 / ν)
    have hint := intervalIntegral.integral_mono_ae_restrict ht.1
      (((ii_re_inner (left_mem_Icc.2 hT.le) ht ht.1 (aem_clm incl01 hcont)
        (sq_int_clm incl01 hcont)
        (incl01.integrable_comp hint).aestronglyMeasurable hsq).add
        (ii_re_inner (left_mem_Icc.2 hT.le) ht ht.1 (aem_clm lap0CLM hv_cont)
          (sq_int_clm lap0CLM hv_cont) (incl01.integrable_comp hint).aestronglyMeasurable
          hsq)).const_mul 2) ((hi_v.add intervalIntegrable_const).add hi_f) hpt
    rw [intervalIntegral.integral_add (hi_v.add intervalIntegrable_const) hi_f,
      intervalIntegral.integral_add hi_v intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
    simp_rw [intervalIntegral.integral_const_mul] at hint
    have hf_le := (int_le_icc hfi (fun _ ↦ sq_nonneg _) ht).trans hMfT
    have hK_le : t * (K_ν * R ^ 7) < E₀ / 2 :=
      (mul_le_mul_of_nonneg_right ht.2 (by positivity)).trans_lt (by linarith)
    have := hlm_H1 t ht
    nlinarith [div_nonneg (show (0 : ℝ) ≤ 32 by norm_num) hν.le, sq_pos_of_pos hR]
  have hlt : ∀ t ∈ Icc 0 T, ‖u t‖ < R := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := Icc 0 T ∩ (fun t ↦ ‖u t‖) ⁻¹' Ici R
    have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
    set t_ex := sInf S
    have htex := (hcont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      (by obtain ⟨t, ht, hR⟩ := hnot; exact ⟨t, ht, hR⟩) hS_bdd
    have h1 := hstep htex.1 (by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [show ∀ᵐ s : ℝ, s ≠ t_ex by simp [ae_iff, measure_singleton]] with s hne hs
      exact le_of_not_ge fun hge ↦ notMem_of_lt_csInf (hs.2.lt_of_ne hne) hS_bdd
        ⟨⟨hs.1, hs.2.trans htex.1.2⟩, hge⟩)
    have := intervalIntegral.integral_nonneg (μ := volume) htex.1.1 fun s _ ↦ sq_nonneg ‖v s‖
    have := pow_le_pow_left₀ hR.le htex.2 2
    nlinarith [div_nonneg hν.le (show (0 : ℝ) ≤ 4 by norm_num)]
  have hT_lt := hstep (right_mem_Icc.2 hT.le) (hae.mono fun s hs ↦ (hlt s hs).le)
  rw [intervalIntegral.integral_of_le hT.le,
    ← integral_Icc_eq_integral_Ioc (f := fun s ↦ ‖v s‖ ^ 2)] at hT_lt
  have hB2 : ∫ s in Icc 0 T, ‖v s‖ ^ 2 ≤ 4 / ν * R ^ 2 := by
    have := mul_le_mul_of_nonneg_left (show ν / 4 * (∫ s in Icc 0 T, ‖v s‖ ^ 2) ≤ R ^ 2 by
      nlinarith [sq_nonneg ‖u T‖]) (show (0 : ℝ) ≤ 4 / ν by positivity)
    have : 4 / ν * (ν / 4) = 1 := by field_simp [hν.ne']
    nlinarith
  exact ⟨⟨u, hcont, hu0, heq, hint, fun t _ ↦ (uS t).2.1, fun t _ ↦ (uS t).2.2,
    fun t _ ↦ hh2 t, fun t ht ↦ hRHS t (hlt t ht).le, hlt, hB2⟩⟩

private theorem galerkin_cauchy {ν T R B₂ M₀ M_f : ℝ} (hν : 0 < ν) (hT : 0 < T)
    (hB₂ : 0 ≤ B₂) (hMf : 0 ≤ M_f) {N M : ℕ} (hNM : N ≤ M)
    {u₀ : VecSobolev 1} {f : ℝ → VecSobolev 0} (hu₀n : ‖u₀‖ ≤ M₀)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume)
    (hMfT : ∫ s in Icc 0 T, ‖f s‖ ^ 2 ≤ M_f)
    (sN : GalerkinSol ν T R B₂ u₀ f N) (sM : GalerkinSol ν T R B₂ u₀ f M) :
    ∀ t ∈ Icc 0 T, ‖incl01 (sN.u t - sM.u t)‖ ^ 2 ≤
      ((M₀ ^ 2 + (1 + 3 * ν ^ 2 + 3 * (3 * prodConst 1 * R) ^ 2) * B₂ + 3 * M_f) *
        Real.exp (3 * embeddingConst torusSides 2 ^ 2 / (2 * ν) * B₂)) /
        (1 + (N : ℝ) ^ 2) := by
  set C_u : ℝ := 3 * embeddingConst torusSides 2 ^ 2 / (2 * ν)
  set A_c : ℝ := M₀ ^ 2 + (1 + 3 * ν ^ 2 + 3 * (3 * prodConst 1 * R) ^ 2) * B₂ + 3 * M_f
  let w s := sN.u s - sM.u s; let vN s := lift12 N (sN.u s); let vM s := lift12 M (sM.u s)
  let g s := galerkinProj N (nsRHS ν f sN.u s) - galerkinProj M (nsRHS ν f sM.u s)
  have hw_cont : ContinuousOn w (Icc 0 T) := sN.cont.sub sM.cont
  have hvN_sq := sq_int_clm (lift12 N) sN.cont; have hvM_sq := sq_int_clm (lift12 M) sM.cont
  have hwp (s : ℝ) (hs : s ∈ Icc 0 T) : galerkinProj M (w s) = w s := by
    dsimp only [w]
    rw [map_sub, ← sN.proj s hs, galerkinProj_comp_of_ge hNM, sN.proj s hs, sM.proj s hs]
  obtain ⟨hNm, hNi⟩ := sN.nsRHS_sq hfm hfi; obtain ⟨hMm, hMi⟩ := sM.nsRHS_sq hfm hfi
  have hPN := aem_sq_le (galerkinProj N) (norm_galerkinProj_le N) hNm hNi
  have hPM := aem_sq_le (galerkinProj M) (norm_galerkinProj_le M) hMm hMi
  have hg_m : AEStronglyMeasurable g (volume.restrict (Icc 0 T)) := hPN.1.sub hPM.1
  have hg_sq := int_sq_sub hPN.1 hPN.2 hPM.1 hPM.2
  have hw_L2 := (galerkin_lions_magenes hT.le M hw_cont hwp (sN.int.sub sM.int) (fun t ht ↦ by
    dsimp only [w, Pi.sub_apply]
    rw [sN.eq t ht, sM.eq t ht, sN.init, sM.init, intervalIntegral.integral_sub
      (ii_of_icc sN.int (left_mem_Icc.2 hT.le) ht ht.1)
      (ii_of_icc sM.int (left_mem_Icc.2 hT.le) ht ht.1)]; abel)
    (fun s hs ↦ by dsimp only [Pi.sub_apply, g]; rw [map_sub, sN.rhs s hs, sM.rhs s hs])
    hg_m hg_sq).1
  have hw0_le : ‖incl01 (w 0)‖ ^ 2 ≤ M₀ ^ 2 / (1 + (N : ℝ) ^ 2) := by
    have h2 : ‖incl01 (w 0)‖ ^ 2 ≤ ‖incl01 (u₀ - galerkinProj N u₀)‖ ^ 2 := by
      rw [show incl01 (w 0) = -(galerkinProj M (incl01 u₀) - galerkinProj N (incl01 u₀)) from
            vecSobolev_ext fun _ _ ↦ by simp [w, sN.init, sM.init], norm_neg,
          show incl01 (u₀ - galerkinProj N u₀) = incl01 u₀ - galerkinProj N (incl01 u₀) from
            vecSobolev_ext fun _ _ ↦ by simp]
      exact (norm_sq_galerkinProj_sub_le hNM (incl01 u₀)).2
    have h3 := norm_sq_sub_galerkinProj_le_tail (by norm_num : (0 : ℝ) ≤ 1) N u₀
    rw [show (0 : ℝ) - 1 = -1 by norm_num, Real.rpow_neg_one, norm_sq_sub_galerkinProj] at h3
    have h4 := (h2.trans h3).trans (mul_le_mul_of_nonneg_left
      (show ‖u₀‖ ^ 2 - ‖galerkinProj N u₀‖ ^ 2 ≤ M₀ ^ 2 by
        linarith [pow_le_pow_left₀ (norm_nonneg _) hu₀n 2, sq_nonneg ‖galerkinProj N u₀‖])
      (by positivity))
    linarith [show (1 + (N : ℝ) ^ 2)⁻¹ * M₀ ^ 2 = M₀ ^ 2 / (1 + (N : ℝ) ^ 2) by ring]
  have hnsN_int : ∫ s in Icc 0 T, ‖nsRHS ν f sN.u s‖ ^ 2 ≤
      3 * (ν ^ 2 + (3 * prodConst 1 * R) ^ 2) * B₂ + 3 * M_f := by
    have h1 := integral_mono_ae hNi ((hvN_sq.const_mul (3 * (ν ^ 2 +
        (3 * prodConst 1 * R) ^ 2))).add (hfi.const_mul 3))
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        have hbd := nsRHS_norm_sq_le ν f sN.u s; rw [(sN.h2 s hs).2] at hbd
        have hc := pow_le_pow_left₀ (norm_nonneg _)
          ((norm_vecConvectH1_le (sN.u s) (vN s)).trans <|
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sN.lt s hs).le
              (mul_nonneg (by norm_num) (prodConst_nonneg 1))) (norm_nonneg _)) 2
        rw [mul_pow] at hc; dsimp only [Pi.add_apply]; linarith)
    dsimp only [Pi.add_apply] at h1
    rw [integral_add (hvN_sq.const_mul _) (hfi.const_mul 3), integral_const_mul,
      integral_const_mul] at h1
    nlinarith [sN.h2Int, hMfT, show 0 ≤ 3 * (ν ^ 2 + (3 * prodConst 1 * R) ^ 2) by positivity]
  have hgron : ∀ t ∈ Icc 0 T, ‖incl01 (w t)‖ ^ 2 ≤
      A_c / (1 + (N : ℝ) ^ 2) + ∫ s in (0 : ℝ)..t, (C_u * ‖vM s‖ ^ 2) * ‖incl01 (w s)‖ ^ 2 := by
    intro t ht; have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have h0 := hw_L2 t ht
    have hpt (s : ℝ) (hs : s ∈ Icc 0 t) : 2 * (⟪incl01 (w s), g s⟫_ℂ).re ≤
        (C_u * ‖vM s‖ ^ 2) * ‖incl01 (w s)‖ ^ 2 +
          (1 + (N : ℝ) ^ 2)⁻¹ * (‖vM s‖ ^ 2 + ‖nsRHS ν f sN.u s‖ ^ 2) := by
      have hsT := hsub hs
      have hpwM : galerkinProj M (incl01 (w s)) = incl01 (w s) := vecSobolev_ext fun k i ↦ by
        simpa only [vecCoeff_galerkinProj, vecInclusion_coeff] using
          congrArg (fun a : VecSobolev 1 ↦ vecCoeff a k i) (hwp s hsT)
      have hsplit : g s = galerkinProj M (nsRHS ν f sN.u s - nsRHS ν f sM.u s) -
          (galerkinProj M (nsRHS ν f sN.u s) - galerkinProj N (nsRHS ν f sN.u s)) := by
        dsimp only [g]; rw [map_sub]; abel
      have hdiff := re_inner_nsRHS_diff (ν := ν) (f := f) (sN.h2 s hsT).1 (sM.h2 s hsT).1
        (sN.prop s hsT) (sM.prop s hsT)
      rw [(sM.h2 s hsT).2] at hdiff
      have htail_eq : galerkinProj M (incl01 (w s)) - galerkinProj N (incl01 (w s)) =
          -incl02 (vM s - galerkinProj N (vM s)) := by
        rw [hpwM]; refine vecSobolev_ext fun k i ↦ ?_
        have h1 := congrArg (fun a : VecSobolev 1 ↦ vecCoeff a k i) (sN.proj s hsT)
        have h2 := congrArg (fun a : VecSobolev 1 ↦ vecCoeff a k i) (sM.proj s hsT)
        simp only [w, vM, vecCoeff_sub, vecCoeff_neg, vecCoeff_galerkinProj, vecInclusion_coeff,
          vecCoeff_galerkinLift] at h1 h2 ⊢
        by_cases hk : ∀ j : Fin 3, (k j).natAbs ≤ N
        · simp_rw [ite_eq_left hk] at h1 ⊢; rw [h2]; ring
        · simp_rw [ite_eq_right hk] at h1 ⊢; rw [← h1, h2]; ring
      have htail_norm :
          ‖incl02 (vM s - galerkinProj N (vM s))‖ ≤ ‖vM s‖ / (1 + (N : ℝ) ^ 2) := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        have h1 := norm_sq_sub_galerkinProj_le_tail (by norm_num : (0 : ℝ) ≤ 2) N (vM s)
        rw [show (0 : ℝ) - 2 = -2 by norm_num, Real.rpow_neg (by positivity), Real.rpow_two,
          norm_sq_sub_galerkinProj] at h1
        have h2 := h1.trans (mul_le_mul_of_nonneg_left (show ‖vM s‖ ^ 2 -
            ‖galerkinProj N (vM s)‖ ^ 2 ≤ ‖vM s‖ ^ 2 by
          linarith [sq_nonneg ‖galerkinProj N (vM s)‖]) (by positivity))
        rw [div_pow, ← inv_mul_eq_div]; exact h2
      have htail_bd : 2 * (-(⟪incl01 (w s), galerkinProj M (nsRHS ν f sN.u s) -
            galerkinProj N (nsRHS ν f sN.u s)⟫_ℂ).re) ≤
          (1 + (N : ℝ) ^ 2)⁻¹ * (‖vM s‖ ^ 2 + ‖nsRHS ν f sN.u s‖ ^ 2) := by
        rw [inner_sub_right, ← inner_galerkinProj_symm, ← inner_galerkinProj_symm,
          ← inner_sub_left, htail_eq, inner_neg_left, Complex.neg_re, neg_neg]
        have h1 := ((le_abs_self _).trans (re_inner_le_mul _ (nsRHS ν f sN.u s))).trans
          (mul_le_mul_of_nonneg_right htail_norm (norm_nonneg _))
        have h2 := mul_le_mul_of_nonneg_left
          (show 2 * (‖vM s‖ * ‖nsRHS ν f sN.u s‖) ≤ ‖vM s‖ ^ 2 + ‖nsRHS ν f sN.u s‖ ^ 2 by
            nlinarith [sq_nonneg (‖vM s‖ - ‖nsRHS ν f sN.u s‖)])
          (show 0 ≤ (1 + (N : ℝ) ^ 2)⁻¹ by positivity)
        have : 2 * (‖vM s‖ / (1 + (N : ℝ) ^ 2) * ‖nsRHS ν f sN.u s‖) =
            (1 + (N : ℝ) ^ 2)⁻¹ * (2 * (‖vM s‖ * ‖nsRHS ν f sN.u s‖)) := by ring
        linarith
      rw [hsplit, inner_sub_right, Complex.sub_re, ← inner_galerkinProj_symm, hpwM]
      change 2 * ((⟪incl01 (w s), nsRHS ν f sN.u s - nsRHS ν f sM.u s⟫_ℂ).re -
        (⟪incl01 (w s), galerkinProj M (nsRHS ν f sN.u s) -
          galerkinProj N (nsRHS ν f sN.u s)⟫_ℂ).re) ≤ _
      rw [hdiff]
      have hy := re_inner_divFree_young hν (w s)
        ((sN.prop s hsT).2.2.sub (sM.prop s hsT).2.2) (vM s)
      change 2 * (-ν * ‖spectralCurl (w s)‖ ^ 2 -
        (⟪incl01 (w s), vecConvectH1 (w s) (vM s)⟫_ℂ).re) ≤
        (C_u * ‖vM s‖ ^ 2) * ‖incl01 (w s)‖ ^ 2 at hy
      linarith
    have hi1 := ii_of_icc (int_mul_cont (hvM_sq.const_mul C_u)
      ((incl01.continuous.comp_continuousOn hw_cont).norm.pow 2)) (left_mem_Icc.2 hT.le) ht ht.1
    have hi2 :=
      (ii_of_icc (hvM_sq.add hNi) (left_mem_Icc.2 hT.le) ht ht.1).const_mul ((1 + (N : ℝ) ^ 2)⁻¹)
    have hint := intervalIntegral.integral_mono_on ht.1
      ((ii_re_inner (left_mem_Icc.2 hT.le) ht ht.1 (aem_clm incl01 hw_cont)
        (sq_int_clm incl01 hw_cont) hg_m hg_sq).const_mul 2) (hi1.add hi2) hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul] at hint
    have hrem : (1 + (N : ℝ) ^ 2)⁻¹ * ∫ s in (0 : ℝ)..t, (‖vM s‖ ^ 2 + ‖nsRHS ν f sN.u s‖ ^ 2) ≤
        (1 + (N : ℝ) ^ 2)⁻¹ * (B₂ + (3 * (ν ^ 2 + (3 * prodConst 1 * R) ^ 2) * B₂ + 3 * M_f)) := by
      have hi := int_le_icc (hvM_sq.add hNi)
        (fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) ht
      dsimp only [Pi.add_apply] at hi
      refine mul_le_mul_of_nonneg_left (hi.trans ?_) (by positivity)
      rw [integral_add hvM_sq hNi]; linarith [sM.h2Int, hnsN_int]
    have hA : M₀ ^ 2 / (1 + (N : ℝ) ^ 2) + (1 + (N : ℝ) ^ 2)⁻¹ *
        (B₂ + (3 * (ν ^ 2 + (3 * prodConst 1 * R) ^ 2) * B₂ + 3 * M_f)) =
        A_c / (1 + (N : ℝ) ^ 2) := by dsimp only [A_c]; ring
    dsimp only [Pi.add_apply, Pi.pow_apply, Function.comp_apply, vM] at hint
    linarith
  have hgw := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (C := A_c / (1 + (N : ℝ) ^ 2))
    (show ContinuousOn (fun t ↦ ‖incl01 (w t)‖ ^ 2) (Icc 0 T) from
      (incl01.continuous.comp_continuousOn hw_cont).norm.pow 2)
    (hvM_sq.const_mul C_u) (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
    hgron
  intro t ht
  have hk_le : (∫ s in (0 : ℝ)..t, C_u * ‖vM s‖ ^ 2) ≤ C_u * B₂ := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((int_le_icc hvM_sq (fun _ ↦ sq_nonneg _) ht).trans sM.h2Int)
      (by positivity)
  have h1 := (hgw t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hk_le) (by positivity))
  dsimp only [A_c, C_u] at h1 ⊢; rwa [div_mul_eq_mul_div] at h1

private theorem galerkin_limit {ν T R B₂ C_c : ℝ} (hν : 0 < ν) (hT : 0 < T) (hR : 0 < R)
    (hB₂ : 0 ≤ B₂) (hCc : 0 ≤ C_c) {u₀ : VecSobolev 1} {f : ℝ → VecSobolev 0}
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) volume)
    (sol : ∀ N, GalerkinSol ν T R B₂ u₀ f N)
    (hcauchy : ∀ {N M : ℕ}, N ≤ M → ∀ t ∈ Icc 0 T,
      ‖incl01 ((sol N).u t - (sol M).u t)‖ ^ 2 ≤ C_c / (1 + (N : ℝ) ^ 2)) :
    ∃ u : ℝ → VecSobolev 1, StrongNSSol ν T u₀ f u := by
  let vN (N : ℕ) (s : ℝ) := lift12 N ((sol N).u s)
  have hu_ex {t : ℝ} (ht : t ∈ Icc 0 T) :
      ∃ v : VecSobolev 1,
        Tendsto (fun N ↦ incl01 ((sol N).u t)) atTop (𝓝 (incl01 v)) ∧ ‖v‖ ≤ R := by
    have hcs : CauchySeq (fun N ↦ incl01 ((sol N).u t)) := Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C_c / ε ^ 2)
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      have hbd {a b : ℕ} (hab : a ≤ b) (ha : N₀ ≤ a) :
          ‖incl01 ((sol a).u t) - incl01 ((sol b).u t)‖ < ε := by
        rw [← map_sub]; refine lt_of_pow_lt_pow_left₀ 2 hε.le <| (hcauchy hab t ht).trans_lt ?_
        have hna : (N₀ : ℝ) ≤ (a : ℝ) := Nat.cast_le.2 ha
        refine (show C_c / (1 + (a : ℝ) ^ 2) ≤ C_c / (1 + (N₀ : ℝ) ^ 2) from
          div_le_div_of_nonneg_left hCc (by positivity) (by nlinarith)).trans_lt ?_
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ (sq_pos_of_pos hε)).1 hN₀
        nlinarith [sq_nonneg ((N₀ : ℝ) - 1 / 2), sq_nonneg ε]
      rw [dist_eq_norm]; rcases le_total m n with hmn | hnm
      · exact hbd hmn hm
      · rw [norm_sub_rev]; exact hbd hnm hn
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcs
    have hwc (k : Fin 3 → ℤ) (i : Fin 3) :
        Tendsto (fun N ↦ vecCoeff ((sol N).u t) k i) atTop (𝓝 (vecCoeff w k i)) := by
      simpa only [Function.comp_def, vecCoeffCLM_apply, vecInclusion_coeff] using
        ((vecCoeffCLM 0 k i).continuous.tendsto w).comp hw
    obtain ⟨v, hv, hvn⟩ := exists_vecSobolev_of_box_bound (by norm_num : (0 : ℝ) ≤ 1) w fun K ↦
      le_of_tendsto (tendsto_finsetSum _ fun k _ ↦ tendsto_const_nhds.mul
        (tendsto_finsetSum _ fun i _ ↦ (hwc k i).norm.pow 2)) (Eventually.of_forall fun N ↦ by
          rw [← norm_sq_galerkinProj (s := 1) K ((sol N).u t)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_galerkinProj_le K _).trans ((sol N).lt t ht).le) 2)
    exact ⟨v, hv.symm ▸ hw, le_of_pow_le_pow_left₀ two_ne_zero hR.le hvn⟩
  let u (t : ℝ) : VecSobolev 1 := if ht : t ∈ Icc 0 T then (hu_ex ht).choose else 0
  have hu_lim {t : ℝ} (ht : t ∈ Icc 0 T) :
      Tendsto (fun N ↦ incl01 ((sol N).u t)) atTop (𝓝 (incl01 (u t))) := by
    simp only [u, ht, ↓reduceDIte]; exact (hu_ex ht).choose_spec.1
  have hu_norm {t : ℝ} (ht : t ∈ Icc 0 T) : ‖u t‖ ≤ R := by
    simp only [u, ht, ↓reduceDIte]; exact (hu_ex ht).choose_spec.2
  have hu_rate (N : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
      ‖incl01 ((sol N).u t - u t)‖ ^ 2 ≤ C_c / (1 + (N : ℝ) ^ 2) := by
    rw [map_sub]; exact le_of_tendsto ((tendsto_const_nhds.sub (hu_lim ht)).norm.pow 2)
      (eventually_atTop.2 ⟨N, fun M hNM ↦ by rw [← map_sub]; exact hcauchy hNM t ht⟩)
  have hu_coeff {t : ℝ} (ht : t ∈ Icc 0 T) (k : Fin 3 → ℤ) (i : Fin 3) :
      Tendsto (fun N ↦ vecCoeff ((sol N).u t) k i) atTop (𝓝 (vecCoeff (u t) k i)) := by
    simpa only [Function.comp_def, vecCoeffCLM_apply, vecInclusion_coeff] using
      ((vecCoeffCLM 0 k i).continuous.tendsto (incl01 (u t))).comp (hu_lim ht)
  have hu_zero : u 0 = u₀ := vecSobolev_ext fun k i ↦ tendsto_nhds_unique
    (hu_coeff (left_mem_Icc.2 hT.le) k i) (tendsto_const_nhds.congr' (eventually_atTop.2
      ⟨Finset.univ.sup fun j : Fin 3 ↦ (k j).natAbs, fun N hN ↦ by
        dsimp only; rw [(sol N).init, vecCoeff_galerkinProj, ite_eq_left fun j ↦
          (Finset.le_sup (f := fun j : Fin 3 ↦ (k j).natAbs) (Finset.mem_univ j)).trans hN]⟩))
  have hu_prop (t : ℝ) (ht : t ∈ Icc 0 T) :
      IsRealValued (u t) ∧ IsMeanZero (u t) ∧ IsDivFree (u t) :=
    ⟨(isRealValued_iff _).2 fun k i ↦ tendsto_nhds_unique (hu_coeff ht (-k) i)
        (((Complex.conjCLE.continuous.tendsto _).comp (hu_coeff ht k i)).congr fun N ↦
          ((isRealValued_iff _).1 ((sol N).prop t ht).1 k i).symm),
      (isMeanZero_iff _).2 fun i ↦ tendsto_nhds_unique (hu_coeff ht 0 i)
        (tendsto_const_nhds.congr fun N ↦
          ((isMeanZero_iff _).1 ((sol N).prop t ht).2.1 i).symm),
      (isDivFree_iff _).2 fun k ↦ tendsto_nhds_unique
        (tendsto_finsetSum _ fun j _ ↦ tendsto_const_nhds.mul (hu_coeff ht k j))
        (tendsto_const_nhds.congr fun N ↦
          ((isDivFree_iff _).1 ((sol N).prop t ht).2.2 k).symm)⟩
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_of_vecCoeff fun k i ↦ aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ (aem_clm (vecCoeffCLM 1 k i) (sol N).cont).congr
        (Eventually.of_forall fun _ ↦ vecCoeffCLM_apply _ _ _ _))
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hu_coeff hs k i)
  let SK (K : ℕ) (s : ℝ) : ℝ := ∑ k ∈ fourierBox K,
    (2 * Real.pi) ^ 3 * (1 + freqSq torusSides k) ^ (2 : ℝ) *
      ∑ i : Fin 3, ‖vecCoeff (u s) k i‖ ^ 2
  have hSK_meas (K : ℕ) : AEStronglyMeasurable (SK K) (volume.restrict (Icc 0 T)) :=
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (aestronglyMeasurable_vecCoeff hu_meas k i).norm.pow 2).const_mul _
  have hlint_le : (∫⁻ s in Icc 0 T, ⨆ K, ENNReal.ofReal (SK K s)) ≤ ENNReal.ofReal B₂ := by
    rw [lintegral_iSup' (fun K ↦ (hSK_meas K).aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun s _ _ hNM ↦ ENNReal.ofReal_le_ofReal
        (Finset.sum_le_sum_of_subset_of_nonneg (fourierBox_mono hNM)
          fun k _ _ ↦ mode_nn 2 (u s) k))]
    refine iSup_le fun K ↦ ?_
    have hgK_lim : ∀ᵐ s ∂volume.restrict (Icc 0 T), ENNReal.ofReal (SK K s) =
        liminf (fun N ↦ ENNReal.ofReal (‖galerkinProj K (vN N s)‖ ^ 2)) atTop :=
      (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
        ((ENNReal.continuous_ofReal.tendsto _).comp <|
          (tendsto_finsetSum _ fun k _ ↦ tendsto_const_nhds.mul
            (tendsto_finsetSum _ fun i _ ↦ (hu_coeff hs k i).norm.pow 2)).congr fun N ↦ by
              rw [norm_sq_galerkinProj]
              refine Finset.sum_congr rfl fun k _ ↦
                congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
              have h1 := congrArg (fun w : VecSobolev 1 ↦ vecCoeff w k i) ((sol N).proj s hs)
              simp only [vN, vecCoeff_galerkinLift, vecCoeff_galerkinProj] at h1 ⊢
              rw [h1]).liminf_eq.symm
    rw [lintegral_congr_ae hgK_lim]
    refine (lintegral_liminf_le' fun N ↦
      ((aem_clm ((galerkinProj K).comp (lift12 N)) (sol N).cont).norm.pow
        2).aemeasurable.ennreal_ofReal).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall fun N ↦ ?_).frequently)
    refine (lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      (norm_galerkinProj_le K (vN N s)) 2)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (sq_int_clm (lift12 N) (sol N).cont)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (sol N).h2Int
  have hu_h2 : ∀ᵐ s ∂volume.restrict (Icc 0 T), HasH2Reg (u s) := by
    have hfin := ae_lt_top' (AEMeasurable.iSup fun K ↦ (hSK_meas K).aemeasurable.ennreal_ofReal)
      (hlint_le.trans_lt ENNReal.ofReal_lt_top).ne
    filter_upwards [ae_restrict_mem measurableSet_Icc, hfin] with s _ hlt_s
    obtain ⟨v, hv, _⟩ := exists_vecSobolev_of_box_bound (w := incl01 (u s))
      (by norm_num : (0 : ℝ) ≤ 2) (B := (⨆ K, ENNReal.ofReal (SK K s)).toReal) fun K ↦ by
        simpa only [SK, vecInclusion_coeff] using (ENNReal.ofReal_le_ofReal_iff
          ENNReal.toReal_nonneg).1 ((le_iSup (fun K' ↦ ENNReal.ofReal (SK K' s)) K).trans_eq
            (ENNReal.ofReal_toReal hlt_s.ne).symm)
    exact (hasH2Reg_iff _).2
      ⟨v, vecInclusion_injective (by norm_num : (0 : ℝ) ≤ 1) (by rw [vecInclusion_comp, hv])⟩
  have hu_toH2_meas : AEStronglyMeasurable (fun s ↦ toH2 (u s)) (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_of_vecCoeff fun k i ↦
      (aestronglyMeasurable_vecCoeff hu_meas k i).congr
        (hu_h2.mono fun _ h ↦ (vecCoeff_toH2 h k i).symm)
  have hu_toH2_norm_eq : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      ENNReal.ofReal (‖toH2 (u s)‖ ^ 2) = ⨆ K, ENNReal.ofReal (SK K s) :=
    hu_h2.mono fun s hreg ↦ by
      have hSK_eq (K : ℕ) : SK K s = ‖galerkinProj K (toH2 (u s))‖ ^ 2 := by
        rw [norm_sq_galerkinProj]; exact Finset.sum_congr rfl fun k _ ↦
          congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [vecCoeff_toH2 hreg])
      exact le_antisymm (le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp
          ((tendsto_galerkinProj (toH2 (u s))).norm.pow 2)) (Eventually.of_forall fun K ↦ by
            dsimp only [Function.comp_apply]; rw [← hSK_eq K]
            exact le_iSup (fun K' ↦ ENNReal.ofReal (SK K' s)) K))
        (iSup_le fun K ↦ ENNReal.ofReal_le_ofReal (by
          rw [hSK_eq K]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_galerkinProj_le K _) 2))
  have hu_toH2_int : IntegrableOn (fun s ↦ ‖toH2 (u s)‖ ^ 2) (Icc 0 T) volume :=
    ⟨hu_toH2_meas.norm.pow 2, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _),
        lintegral_congr_ae hu_toH2_norm_eq]; exact hlint_le.trans_lt ENNReal.ofReal_lt_top⟩
  have hu_toH2_bd : ∫ s in Icc 0 T, ‖toH2 (u s)‖ ^ 2 ≤ B₂ :=
    (ENNReal.ofReal_le_ofReal_iff hB₂).1 <| by
      rw [ofReal_integral_eq_lintegral_ofReal hu_toH2_int
          (Eventually.of_forall fun _ ↦ sq_nonneg _),
        lintegral_congr_ae hu_toH2_norm_eq]; exact hlint_le
  obtain ⟨hgm, hgi⟩ :=
    nsRHS_sq_integrableOn (fun _ ht ↦ hu_norm ht) hu_meas hu_toH2_meas hu_toH2_int hfm hfi
  have hmode_eq : ∀ k i, ∀ t ∈ Icc 0 T, vecCoeff (u t) k i =
      vecCoeff u₀ k i + ∫ s in (0 : ℝ)..t, vecCoeff (nsRHS ν f u s) k i := by
    intro k i t ht
    set K₀ := Finset.univ.sup fun j : Fin 3 ↦ (k j).natAbs
    have hcoeff_eq {N : ℕ} (hN : K₀ ≤ N) : vecCoeff ((sol N).u t) k i =
        vecCoeff u₀ k i + ∫ s in (0 : ℝ)..t, vecCoeff (nsRHS ν f (sol N).u s) k i := by
      have hkN : ∀ j : Fin 3, (k j).natAbs ≤ N := fun j ↦
        (Finset.le_sup (f := fun j : Fin 3 ↦ (k j).natAbs) (Finset.mem_univ j)).trans hN
      have h1 := congrArg (vecCoeffCLM 1 k i) ((sol N).eq t ht)
      rw [map_add, ← (vecCoeffCLM 1 k i).intervalIntegral_comp_comm
        (ii_of_icc (sol N).int (left_mem_Icc.2 hT.le) ht ht.1)] at h1
      simp only [vecCoeffCLM_apply, vecCoeff_galerkinProj] at h1; rw [ite_eq_left hkN] at h1
      rw [h1]; congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        rw [← vecInclusion_coeff (by norm_num : (0 : ℝ) ≤ 1),
          (sol N).rhs s ⟨hs.1, hs.2.trans ht.2⟩, vecCoeff_galerkinProj, ite_eq_left hkN]
    have hRHS_lim : Tendsto (fun N ↦ ∫ s in (0 : ℝ)..t, vecCoeff (nsRHS ν f (sol N).u s) k i)
        atTop (𝓝 (∫ s in (0 : ℝ)..t, vecCoeff (nsRHS ν f u s) k i)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      set w0 := normWeight torusSides 0 k; have hw0 : 0 < w0 := normWeight_pos torusSides 0 k
      set C_m : ℝ := 2 * w0⁻¹ * max (3 * prodConst 1) (3 * embeddingConst torusSides 2)
      have hCm : 0 ≤ C_m := mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.2 hw0.le))
        ((mul_nonneg (by norm_num) (prodConst_nonneg 1)).trans (le_max_left _ _))
      let εN (N : ℕ) : ℝ :=
        ν * freqSq torusSides k * w0⁻¹ * Real.sqrt (C_c / (1 + (N : ℝ) ^ 2)) +
          C_m * Real.sqrt (Real.sqrt (C_c / (1 + (N : ℝ) ^ 2)))
      have hε_lim : Tendsto (fun N ↦ εN N * (T + 2 * B₂)) atTop (𝓝 0) := by
        have hs0 : Tendsto (fun N : ℕ ↦ Real.sqrt (C_c / (1 + (N : ℝ) ^ 2))) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Real.sqrt_zero] using
            (Real.continuous_sqrt.tendsto 0).comp
              (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1
                ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)))
        simpa only [Function.comp_def, Real.sqrt_zero, mul_zero, add_zero, zero_mul] using
          ((hs0.const_mul _).add
            (((Real.continuous_sqrt.tendsto 0).comp hs0).const_mul C_m)).mul_const (T + 2 * B₂)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hε_lim
      obtain ⟨hgmN, hgiN⟩ := (sol N).nsRHS_sq hfm hfi
      have hgiN' := integrableOn_vecCoeff (int_of_sq hgmN hgiN) k i
      have hgiU' := integrableOn_vecCoeff (int_of_sq hgm hgi) k i
      rw [← intervalIntegral.integral_sub (ii_of_icc hgiN' (left_mem_Icc.2 hT.le) ht ht.1)
        (ii_of_icc hgiU' (left_mem_Icc.2 hT.le) ht ht.1)]
      have h1_i : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 T) volume :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hvN_sq := sq_int_clm (lift12 N) (sol N).cont
      have hdom : ∀ᵐ s ∂volume.restrict (Icc 0 T),
          ‖vecCoeff (nsRHS ν f (sol N).u s) k i - vecCoeff (nsRHS ν f u s) k i‖ ≤
            εN N * (1 + ‖vN N s‖ ^ 2 + ‖toH2 (u s)‖ ^ 2) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hu_h2] with s hs hreg
        have hrt : ‖incl01 ((sol N).u s - u s)‖ ≤ Real.sqrt (C_c / (1 + (N : ℝ) ^ 2)) :=
          Real.le_sqrt_of_sq_le (hu_rate N hs)
        have hlin : ‖-(ν : ℂ) * (freqSq torusSides k : ℂ) *
              (vecCoeff ((sol N).u s) k i - vecCoeff (u s) k i)‖ ≤
            ν * freqSq torusSides k * w0⁻¹ * Real.sqrt (C_c / (1 + (N : ℝ) ^ 2)) := by
          have hcf : ‖vecCoeff ((sol N).u s) k i - vecCoeff (u s) k i‖ ≤
              w0⁻¹ * ‖incl01 ((sol N).u s - u s)‖ := by
            simpa only [vecInclusion_coeff, vecCoeff_sub] using
              norm_vecCoeff_div 0 k i (incl01 ((sol N).u s - u s))
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hν.le, Real.norm_of_nonneg (freqSq_nonneg torusSides k),
            mul_assoc (ν * freqSq torusSides k)]
          exact mul_le_mul_of_nonneg_left (hcf.trans (mul_le_mul_of_nonneg_left hrt
            (inv_nonneg.2 hw0.le))) (mul_nonneg hν.le (freqSq_nonneg torusSides k))
        have hnl : ‖vecCoeff (lerayProj (vecConvectH1 ((sol N).u s) (vN N s))) k i -
              vecCoeff (lerayProj (vecConvectH1 (u s) (toH2 (u s)))) k i‖ ≤
            C_m * Real.sqrt (Real.sqrt (C_c / (1 + (N : ℝ) ^ 2))) *
              (1 + ‖vN N s‖ ^ 2 + ‖toH2 (u s)‖ ^ 2) := by
          rw [← vecCoeff_sub, ← map_sub]
          have h1 := (norm_vecCoeff_div 0 k i (lerayProj _)).trans <| mul_le_mul_of_nonneg_left
            ((norm_lerayProj_le _).trans (norm_vecConvectH1_sub_le ((sol N).u s) (u s) (vN N s)
              (toH2 (u s))
              (by dsimp only [vN]
                  rw [← ((sol N).h2 s hs).2, vecInclusion_toH2 ((sol N).h2 s hs).1])
              (vecInclusion_toH2 hreg))) (inv_nonneg.2 hw0.le)
          rw [show w0⁻¹ * (2 * max (3 * prodConst 1) (3 * embeddingConst torusSides 2) *
              Real.sqrt ‖incl01 ((sol N).u s - u s)‖ * (1 + ‖vN N s‖ ^ 2 + ‖toH2 (u s)‖ ^ 2)) =
              C_m * Real.sqrt ‖incl01 ((sol N).u s - u s)‖ *
                (1 + ‖vN N s‖ ^ 2 + ‖toH2 (u s)‖ ^ 2) by dsimp only [C_m]; ring] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt hrt) hCm) (by positivity))
        rw [vecCoeff_nsRHS ((sol N).h2 s hs).1, vecCoeff_nsRHS hreg, ((sol N).h2 s hs).2,
          show -(ν : ℂ) * (freqSq torusSides k : ℂ) * vecCoeff ((sol N).u s) k i -
              vecCoeff (lerayProj (vecConvectH1 ((sol N).u s) (vN N s))) k i +
              vecCoeff (lerayProj (f s)) k i -
            (-(ν : ℂ) * (freqSq torusSides k : ℂ) * vecCoeff (u s) k i -
              vecCoeff (lerayProj (vecConvectH1 (u s) (toH2 (u s)))) k i +
              vecCoeff (lerayProj (f s)) k i) =
            -(ν : ℂ) * (freqSq torusSides k : ℂ) *
                (vecCoeff ((sol N).u s) k i - vecCoeff (u s) k i) -
              (vecCoeff (lerayProj (vecConvectH1 ((sol N).u s) (vN N s))) k i -
                vecCoeff (lerayProj (vecConvectH1 (u s) (toH2 (u s)))) k i) by ring]
        dsimp only [εN]
        have hlin' := hlin.trans (le_mul_of_one_le_right
          (mul_nonneg (mul_nonneg (mul_nonneg hν.le (freqSq_nonneg torusSides k))
            (inv_nonneg.2 hw0.le)) (Real.sqrt_nonneg _))
          (show 1 ≤ 1 + ‖vN N s‖ ^ 2 + ‖toH2 (u s)‖ ^ 2 by
            linarith [sq_nonneg ‖vN N s‖, sq_nonneg ‖toH2 (u s)‖]))
        have := (norm_sub_le _ _).trans (add_le_add hlin' hnl); linarith
      have h1v : IntegrableOn (fun s ↦ 1 + ‖vN N s‖ ^ 2) (Icc 0 T) volume := h1_i.add hvN_sq
      have hsum_i : IntegrableOn (fun s ↦ 1 + ‖vN N s‖ ^ 2 + ‖toH2 (u s)‖ ^ 2) (Icc 0 T) volume :=
        h1v.add hu_toH2_int
      have hm := integral_mono_ae (hgiN'.sub hgiU').norm (hsum_i.const_mul (εN N)) hdom
      rw [integral_const_mul, integral_add h1v hu_toH2_int, integral_add h1_i hvN_sq,
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hT.le, sub_zero] at hm
      exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans <|
        (int_le_icc (hgiN'.sub hgiU').norm (fun _ ↦ norm_nonneg _) ht).trans <| hm.trans <|
          mul_le_mul_of_nonneg_left (by linarith [(sol N).h2Int, hu_toH2_bd])
            (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hν.le (freqSq_nonneg torusSides k))
              (inv_nonneg.2 hw0.le)) (Real.sqrt_nonneg _))
              (mul_nonneg hCm (Real.sqrt_nonneg _)))
    exact tendsto_nhds_unique (hu_coeff ht k i) ((tendsto_const_nhds.add hRHS_lim).congr'
      (eventually_atTop.2 ⟨K₀, fun N hN ↦ (hcoeff_eq hN).symm⟩))
  have hu_cont := (lions_magenes_H1 hT.le ⟨R, fun _ ht ↦ hu_norm ht⟩ hu_h2 hu_toH2_meas
    hu_toH2_int hgm hgi (fun k i t ht ↦ by rw [hu_zero]; exact hmode_eq k i t ht)).1
  refine ⟨u, (strongNSSol_iff _ _ _ _ _).2
    ⟨hT.le, hu_zero, hu_prop, hu_cont, hu_h2, hu_toH2_meas, hu_toH2_int, fun k i t ht ↦ ?_⟩⟩
  rw [hmode_eq k i t ht]; congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 hu_h2] with s hs hmem
  rw [uIoc_of_le ht.1] at hmem; exact vecCoeff_nsRHS (hs ⟨hmem.1.le, hmem.2.trans ht.2⟩) k i

/-- **Local strong `H¹` Navier--Stokes existence via clamped Galerkin approximation**:
given `ν > 0`, `T₀ > 0`, `M₀ ≥ 0`, `M_f ≥ 0`, there exists `T ∈ (0, T₀]` depending only on
`ν, T₀, M₀, M_f` such that for every real-valued mean-zero divergence-free `u₀ : VecSobolev 1`
with `‖u₀‖ ≤ M₀` and every real-valued `f ∈ L²(0, T₀; L²)` with `∫₀^{T₀} ‖f‖² ≤ M_f`, there
exists a strong `H¹` Navier--Stokes solution `u` on `[0, T]`. -/
theorem exists_strongNSSol_local {ν T₀ M₀ M_f : ℝ} (hν : 0 < ν) (hT₀ : 0 < T₀)
    (hM₀ : 0 ≤ M₀) (hMf : 0 ≤ M_f) :
    ∃ T ∈ Ioc 0 T₀, ∀ (u₀ : VecSobolev 1) (f : ℝ → VecSobolev 0),
      IsRealValued u₀ → IsMeanZero u₀ → IsDivFree u₀ → ‖u₀‖ ≤ M₀ →
      AEStronglyMeasurable f (volume.restrict (Icc 0 T₀)) →
      IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T₀) volume →
      ∫ s in Icc 0 T₀, ‖f s‖ ^ 2 ≤ M_f →
      (∀ t ∈ Icc 0 T₀, IsRealValued (f t)) →
      ∃ u : ℝ → VecSobolev 1, StrongNSSol ν T u₀ f u := by
  obtain ⟨K_ν, hKν, hstretch⟩ := exists_stretch_young hν
  set E₀ : ℝ := M₀ ^ 2 + 32 / ν * M_f + 1
  have hE₀ : 1 ≤ E₀ := le_add_of_nonneg_left (add_nonneg (pow_nonneg hM₀ 2)
    (mul_nonneg (div_nonneg (by norm_num) hν.le) hMf))
  set R : ℝ := Real.sqrt (2 * E₀); have hR : 0 < R := Real.sqrt_pos.2 (by linarith)
  have hR_sq : R ^ 2 = 2 * E₀ := Real.sq_sqrt (by linarith)
  set T : ℝ := min T₀ (E₀ / (2 * (K_ν * R ^ 7 + 1)))
  have hT_pos : 0 < T := lt_min hT₀ (by positivity); have hT_le : T ≤ T₀ := min_le_left _ _
  have hT_bd : K_ν * R ^ 7 * T < E₀ / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (by positivity)).trans_lt <| by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith
  refine ⟨T, ⟨hT_pos, hT_le⟩, fun u₀ f hu₀r hu₀m hu₀d hu₀n hfm₀ hfi₀ hMf_le hfr₀ ↦ ?_⟩
  have hsubT : Icc 0 T ⊆ Icc 0 T₀ := Icc_subset_Icc le_rfl hT_le
  have hfm := hfm₀.mono_measure (Measure.restrict_mono hsubT le_rfl)
  have hfi := hfi₀.mono_set hsubT
  have hMfT := (setIntegral_mono_set hfi₀ (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ h ↦ hsubT h)).trans hMf_le
  have hsol (N : ℕ) : Nonempty (GalerkinSol ν T R (4 / ν * R ^ 2) u₀ f N) :=
    galerkin_priori hν hT_pos hR hKν hR_sq rfl hT_bd hstretch N hu₀r hu₀m hu₀d hu₀n
      hfm hfi hMfT (fun t ht ↦ hfr₀ t (hsubT ht))
  exact galerkin_limit hν hT_pos hR (by positivity) (by positivity) hfm hfi
    (fun N ↦ (hsol N).some)
    (fun hNM ↦ galerkin_cauchy hν hT_pos (by positivity) hMf hNM hu₀n hfm hfi hMfT _ _)

end GalerkinExistence

/-! ### 2. Gluing, `H¹` Continuation, and Concrete Solution Witnesses -/

section GluingExtensionWitnesses

/-- Gluing two strong `H¹` Navier--Stokes solutions on `[0, T₁]` and `[0, T₂]` whose endpoint and
initial datum match (`u₂ 0 = u₁ T₁`) produces a strong `H¹` solution on `[0, T₁ + T₂]`. -/
theorem StrongNSSol.glue {ν T₁ T₂ : ℝ} {u₀ : VecSobolev 1} {f : ℝ → VecSobolev 0}
    {u₁ u₂ : ℝ → VecSobolev 1} (h₁ : StrongNSSol ν T₁ u₀ f u₁)
    (h₂ : StrongNSSol ν T₂ (u₁ T₁) (fun s ↦ f (T₁ + s)) u₂)
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 (T₁ + T₂))))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 (T₁ + T₂)) volume) :
    StrongNSSol ν (T₁ + T₂) u₀ f (fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁)) := by
  obtain ⟨hT₁, hu10, hp1, hc1, hh21, hm1, hi1, hmode1⟩ := (strongNSSol_iff _ _ _ _ _).1 h₁
  obtain ⟨hT₂, hu20, hp2, hc2, hh22, hm2, hi2, hmode2⟩ := (strongNSSol_iff _ _ _ _ _).1 h₂
  let u (t : ℝ) := if t ≤ T₁ then u₁ t else u₂ (t - T₁)
  have hT : 0 ≤ T₁ + T₂ := add_nonneg hT₁ hT₂
  have hu_c : ContinuousOn u (Icc 0 (T₁ + T₂)) := by
    rw [(Icc_union_Icc_eq_Icc hT₁ (le_add_of_nonneg_right hT₂)).symm]
    refine ContinuousOn.union_of_isClosed (hc1.congr fun t ht ↦ by simp [u, ht.2])
      ((hc2.comp (s := Icc T₁ (T₁ + T₂)) (continuousOn_id.sub continuousOn_const)
        fun t ht ↦ ⟨sub_nonneg.2 ht.1, sub_le_iff_le_add'.2 ht.2⟩).congr fun t ht ↦ by
        dsimp only [u, Function.comp_apply, Pi.sub_apply, id_eq]; split_ifs with ht1
        · rw [le_antisymm ht1 ht.1, sub_self, hu20]
        · rfl) isClosed_Icc isClosed_Icc
  have hpre : (fun t : ℝ ↦ t - T₁) ⁻¹' Icc 0 T₂ = Icc T₁ (T₁ + T₂) := by
    ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
  have hmp' : MeasurePreserving (fun t : ℝ ↦ t - T₁)
      (volume.restrict (Icc T₁ (T₁ + T₂))) (volume.restrict (Icc 0 T₂)) := by
    simpa only [hpre] using
      (measurePreserving_sub_right volume T₁).restrict_preimage (s := Icc 0 T₂) measurableSet_Icc
  have hIu : Icc 0 (T₁ + T₂) = Icc 0 T₁ ∪ Ioc T₁ (T₁ + T₂) :=
    (Icc_union_Ioc_eq_Icc hT₁ (le_add_of_nonneg_right hT₂)).symm
  have hdj : Disjoint (Icc 0 T₁) (Ioc T₁ (T₁ + T₂)) :=
    disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 h1.2 h2.1
  have ha1 := ae_restrict_mem (μ := volume) (s := Icc 0 T₁) measurableSet_Icc
  have ha2 := ae_restrict_mem (μ := volume) (s := Ioc T₁ (T₁ + T₂)) measurableSet_Ioc
  have hu_h2 : ∀ᵐ t ∂volume.restrict (Icc 0 (T₁ + T₂)), HasH2Reg (u t) := by
    rw [hIu, Measure.restrict_union hdj measurableSet_Ioc, ae_add_measure_iff]
    exact ⟨(hh21.and ha1).mono fun t ⟨h, ht⟩ ↦ by simpa only [u, ht.2, ↓reduceIte] using h,
      ((ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
        (hmp'.quasiMeasurePreserving.ae hh22)).and ha2).mono fun t ⟨h, ht⟩ ↦ by
        simpa only [u, not_le.2 ht.1, ↓reduceIte] using h⟩
  have hu_m : AEStronglyMeasurable (fun t ↦ toH2 (u t)) (volume.restrict (Icc 0 (T₁ + T₂))) := by
    rw [hIu, Measure.restrict_union hdj measurableSet_Ioc]
    exact AEStronglyMeasurable.add_measure
      (hm1.congr (ha1.mono fun t ht ↦ by simp only [u, ht.2, ↓reduceIte]))
      (((hm2.comp_quasiMeasurePreserving hmp'.quasiMeasurePreserving).mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).congr
        (ha2.mono fun t ht ↦ by simp only [Function.comp_apply, u, not_le.2 ht.1, ↓reduceIte]))
  have hu_i : IntegrableOn (fun t ↦ ‖toH2 (u t)‖ ^ 2) (Icc 0 (T₁ + T₂)) volume := by
    rw [hIu]; exact IntegrableOn.union
      (hi1.congr (ha1.mono fun t ht ↦ by simp only [u, ht.2, ↓reduceIte]))
      ((IntegrableOn.mono_set (hmp'.integrable_comp_of_integrable hi2)
        Ioc_subset_Icc_self).congr
        (ha2.mono fun t ht ↦ by simp only [Function.comp_apply, u, not_le.2 ht.1, ↓reduceIte]))
  refine (strongNSSol_iff _ _ _ _ _).2
    ⟨hT, by simp [hT₁, hu10], fun t ht ↦ ?_, hu_c, hu_h2, hu_m, hu_i, fun k i t ht ↦ ?_⟩
  · split_ifs with ht1
    · exact hp1 t ⟨ht.1, ht1⟩
    · exact hp2 (t - T₁) ⟨by linarith, by linarith [ht.2]⟩
  · let F (v : ℝ → VecSobolev 1) (g : ℝ → VecSobolev 0) (s : ℝ) : ℂ :=
      -(ν : ℂ) * (freqSq torusSides k : ℂ) * vecCoeff (v s) k i -
        vecCoeff (lerayProj (vecConvectH1 (v s) (toH2 (v s)))) k i +
        vecCoeff (lerayProj (g s)) k i
    change vecCoeff (u t) k i = vecCoeff u₀ k i + ∫ s in (0 : ℝ)..t, F u f s
    by_cases ht1 : t ≤ T₁
    · simp only [u, ht1, ↓reduceIte]; rw [hmode1 k i t ⟨ht.1, ht1⟩]; congr 1
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs; dsimp only [F, u]; rw [ite_eq_left (hs.2.trans ht1)]
    · push Not at ht1
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_c
      obtain ⟨hgm, hgi⟩ := nsRHS_sq_integrableOn hM (aem_cont hu_c) hu_m hu_i hfm hfi
      have hint {a b : ℝ} (ha : a ∈ Icc 0 (T₁ + T₂)) (hb : b ∈ Icc 0 (T₁ + T₂))
          (hab : a ≤ b) : IntervalIntegrable (F u f) volume a b :=
        (ii_of_icc (integrableOn_vecCoeff (int_of_sq hgm hgi) k i) ha hb
          hab).congr_ae ((ae_restrict_of_ae_restrict_of_subset
            (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc ha.1 hb.2))
            hu_h2).mono fun s hs ↦ by simpa only [F] using vecCoeff_nsRHS hs k i)
      have hT₁m : T₁ ∈ Icc 0 (T₁ + T₂) := ⟨hT₁, le_add_of_nonneg_right hT₂⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint (left_mem_Icc.2 hT) hT₁m hT₁) (hint hT₁m ht ht1.le), ← add_assoc]
      have hp1' : vecCoeff u₀ k i + ∫ s in (0 : ℝ)..T₁, F u f s = vecCoeff (u₁ T₁) k i := by
        rw [hmode1 k i T₁ (right_mem_Icc.2 hT₁)]; congr 1
        exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hT₁] at hs; dsimp only [F, u]; rw [ite_eq_left hs.2]
      have hcg : ∫ s in T₁..t, F u f s = ∫ s in T₁..t, F u₂ (fun r ↦ f (T₁ + r)) (s - T₁) :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le ht1.le] at hs; dsimp only [F, u]
          rw [ite_eq_right (not_le.2 hs.1), add_sub_cancel])
      rw [hp1', hcg,
        intervalIntegral.integral_comp_sub_right (f := F u₂ (fun r ↦ f (T₁ + r))) T₁, sub_self]
      dsimp only [u]; rw [ite_eq_right (not_le.2 ht1)]
      exact hmode2 k i (t - T₁) ⟨by linarith, by linarith [ht.2]⟩

/-- **`H¹` continuation criterion for strong 3D periodic Navier--Stokes solutions**: if `u` is a
strong `H¹` solution on every `[0, T]` with `T < t_*` (`t_* > 0`), the real-valued forcing `f` lies
in `L²(0, t_* + 1; L²)`, and `‖u(t)‖_{H¹}` remains uniformly bounded on `[0, t_*)`, then `u` extends
to a strong `H¹` solution `u_ext` on `[0, t_ext]` for some `t_ext > t_*`. -/
theorem exists_strongNSSol_extension {ν t_star : ℝ} (hν : 0 < ν) (ht_star : 0 < t_star)
    {u₀ : VecSobolev 1} {f : ℝ → VecSobolev 0} {u : ℝ → VecSobolev 1}
    (hfm : AEStronglyMeasurable f (volume.restrict (Icc 0 (t_star + 1))))
    (hfi : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 (t_star + 1)) volume)
    (hfr : ∀ t ∈ Icc 0 (t_star + 1), IsRealValued (f t))
    (hsol : ∀ T ∈ Ico 0 t_star, StrongNSSol ν T u₀ f u)
    (hbdd : ∃ M : ℝ, ∀ t ∈ Ico 0 t_star, ‖u t‖ ≤ M) :
    ∃ t_ext > t_star, ∃ u_ext : ℝ → VecSobolev 1,
      StrongNSSol ν t_ext u₀ f u_ext ∧ ∀ t ∈ Ico 0 t_star, u_ext t = u t := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨δ, hδ, hloc⟩ := exists_strongNSSol_local hν zero_lt_one (le_max_right M 0)
    (M_f := ∫ s in Icc 0 (t_star + 1), ‖f s‖ ^ 2)
    (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
  set t₁ : ℝ := max 0 (t_star - δ / 2)
  have ht₁ : t₁ ∈ Ico 0 t_star := ⟨le_max_left _ _, max_lt ht_star (by linarith [hδ.1])⟩
  have hs₁ := hsol t₁ ht₁
  obtain ⟨hs₁_T, _, hs₁_prop, _, _, _, _, _⟩ := (strongNSSol_iff _ _ _ _ _).1 hs₁
  obtain ⟨hr₁, hm₁, hd₁⟩ := hs₁_prop t₁ (right_mem_Icc.2 hs₁_T)
  have hpre : (fun s : ℝ ↦ t₁ + s) ⁻¹' Icc t₁ (t₁ + 1) = Icc 0 1 := by
    ext s; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
  have hsub1 : Icc t₁ (t₁ + 1) ⊆ Icc 0 (t_star + 1) := Icc_subset_Icc ht₁.1 (by linarith [ht₁.2])
  have hmp' : MeasurePreserving (fun s : ℝ ↦ t₁ + s)
      (volume.restrict (Icc 0 1)) (volume.restrict (Icc t₁ (t₁ + 1))) := by
    simpa only [hpre] using (measurePreserving_add_left volume t₁).restrict_preimage
      (s := Icc t₁ (t₁ + 1)) measurableSet_Icc
  obtain ⟨u₂, hu₂⟩ := hloc (u t₁) (fun s ↦ f (t₁ + s)) hr₁ hm₁ hd₁
    ((hM t₁ ht₁).trans (le_max_left M 0))
    ((hfm.mono_measure (Measure.restrict_mono hsub1 le_rfl)).comp_quasiMeasurePreserving
      hmp'.quasiMeasurePreserving) (hmp'.integrable_comp_of_integrable (hfi.mono_set hsub1))
    (by rw [hmp'.integral_comp (MeasurableEquiv.addLeft t₁).measurableEmbedding
          (fun s ↦ ‖f s‖ ^ 2)]
        exact setIntegral_mono_set hfi (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun _ h ↦ hsub1 h))
    (fun s hs ↦ hfr (t₁ + s) (hsub1 ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  have hgt : t_star < t₁ + δ := by linarith [le_max_right (0 : ℝ) (t_star - δ / 2), hδ.1]
  have hse : Icc 0 (t₁ + δ) ⊆ Icc 0 (t_star + 1) :=
    Icc_subset_Icc le_rfl (by linarith [ht₁.2, hδ.2])
  have hgl := hs₁.glue hu₂ (hfm.mono_measure (Measure.restrict_mono hse le_rfl)) (hfi.mono_set hse)
  refine ⟨t₁ + δ, hgt, _, hgl, fun t ht ↦ ?_⟩
  have hst : Icc 0 t ⊆ Icc 0 (t_star + 1) := Icc_subset_Icc le_rfl (by linarith [ht.2])
  exact (hgl.mono ht.1 (ht.2.trans hgt).le).eqOn_of_same_data hν (hsol t ht)
    (hfm.mono_measure (Measure.restrict_mono hst le_rfl))
    (hfi.mono_set hst) (right_mem_Icc.2 ht.1)

/-- Explicit single-mode viscous shear flow `u(t) = exp(-ν t) • (cos x₁) e₂` in `VecSobolev 1`,
an exact non-trivial 3D periodic Navier--Stokes solution with `(u · ∇) u = 0` identically. -/
def decayingShearMode (ν : ℝ) (t : ℝ) : VecSobolev 1 :=
  Real.exp (-ν * t) • (vecSingle 1 ![1, 0, 0] (Pi.single 1 1) +
    vecSingle 1 ![-1, 0, 0] (Pi.single 1 1))

theorem decayingShearMode_def (ν t : ℝ) : decayingShearMode ν t = Real.exp (-ν * t) •
    (vecSingle 1 ![1, 0, 0] (Pi.single 1 1) + vecSingle 1 ![-1, 0, 0] (Pi.single 1 1)) := by rfl

theorem decayingShearMode_zero (ν : ℝ) : decayingShearMode ν 0 =
    vecSingle 1 ![1, 0, 0] (Pi.single 1 1) + vecSingle 1 ![-1, 0, 0] (Pi.single 1 1) := by
  simp [decayingShearMode_def]

theorem decayingShearMode_ne_zero (ν t : ℝ) : decayingShearMode ν t ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun w : VecSobolev 1 ↦ vecCoeff w ![1, 0, 0] 1) h
  have hne : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![-1, 0, 0] := by decide
  simp only [decayingShearMode_def, vecCoeff_real_smul, vecCoeff_add, vecCoeff_vecSingle,
    ↓reduceIte, hne, Pi.single_eq_same, add_zero, mul_one, vecCoeff_zero,
    Complex.ofReal_eq_zero] at h1
  exact (Real.exp_pos (-ν * t)).ne' h1

/-- **Concrete non-trivial strong `H¹` Navier--Stokes solution witness**: the decaying shear mode
`decayingShearMode ν` is a genuine nonzero strong `H¹` solution on `[0, T]` with zero forcing for
every `ν : ℝ` and `T ≥ 0`. -/
theorem strongNSSol_shearMode {ν T : ℝ} (hT : 0 ≤ T) :
    StrongNSSol ν T (decayingShearMode ν 0) (fun _ ↦ 0) (decayingShearMode ν) := by
  let kp : Fin 3 → ℤ := ![1, 0, 0]; let km : Fin 3 → ℤ := ![-1, 0, 0]
  have ⟨hneg, hneg', hne, h0p, h0m⟩ : -kp = km ∧ -km = kp ∧ kp ≠ km ∧ kp ≠ 0 ∧ km ≠ 0 := by
    decide
  let v₀ : VecSobolev 2 := vecSingle 2 kp (Pi.single 1 1) + vecSingle 2 km (Pi.single 1 1)
  have hv (t : ℝ) : incl12 (Real.exp (-ν * t) • v₀) = decayingShearMode ν t :=
    vecSobolev_ext fun _ _ ↦ by
      simp [v₀, decayingShearMode_def, vecCoeff_real_smul, vecCoeff_vecSingle, kp, km]
  have hreg (t : ℝ) : HasH2Reg (decayingShearMode ν t) :=
    (hasH2Reg_iff _).2 ⟨Real.exp (-ν * t) • v₀, hv t⟩
  have hto (t : ℝ) : toH2 (decayingShearMode ν t) = Real.exp (-ν * t) • v₀ := by
    rw [← hv t, toH2_vecInclusion]
  have hcf (t : ℝ) (k : Fin 3 → ℤ) (i : Fin 3) : vecCoeff (decayingShearMode ν t) k i =
      if (k = kp ∨ k = km) ∧ i = 1 then (Real.exp (-ν * t) : ℂ) else 0 := by
    rw [decayingShearMode_def]
    simp only [vecCoeff_real_smul, vecCoeff_add, vecCoeff_vecSingle, Pi.single_apply]
    by_cases h1 : k = kp <;> by_cases h2 : k = km <;> simp [kp, km, h1, h2, hne]
  have hcz (t : ℝ) : vecConvectH1 (decayingShearMode ν t) (toH2 (decayingShearMode ν t)) = 0 :=
    vecSobolev_ext fun k i ↦ by
      rw [vecCoeff_vecConvectH1, vecCoeff_zero]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hz (m : Fin 3 → ℤ) : vecCoeff (decayingShearMode ν t) m j * (Complex.I *
          (((k - m) j : ℝ) : ℂ) * vecCoeff (toH2 (decayingShearMode ν t)) (k - m) i) = 0 := by
        rw [vecCoeff_toH2 (hreg t), hcf t m j, hcf t (k - m) i]; by_cases hj : j = 1
        · subst hj; by_cases hkm : k - m = kp ∨ k - m = km
          · rcases hkm with hkm | hkm <;> (rw [hkm]; simp [kp, km])
          · simp [hkm]
        · simp [hj]
      simp_rw [hz]; exact tsum_zero
  have hexp : Continuous (fun t : ℝ ↦ Real.exp (-ν * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have htoc : Continuous (fun t ↦ toH2 (decayingShearMode ν t)) := by
    simp_rw [hto]; exact hexp.smul continuous_const
  rw [strongNSSol_iff]
  refine ⟨hT, rfl, fun t _ ↦ ⟨(isRealValued_iff _).2 fun k i ↦ ?_,
      (isMeanZero_iff _).2 fun i ↦ by rw [hcf]; simp [h0p.symm, h0m.symm],
      (isDivFree_iff _).2 fun k ↦ by
        rw [Fin.sum_univ_three, hcf, hcf, hcf]
        simp only [Fin.reduceEq, and_false, ↓reduceIte, mul_zero, zero_add, add_zero, and_true]
        split_ifs with hk; · rcases hk with rfl | rfl <;> simp [kp, km]
        · simp⟩,
    (hexp.smul continuous_const).continuousOn, Eventually.of_forall hreg,
    aem_cont htoc.continuousOn, sq_int_cont htoc.continuousOn, fun k i t _ ↦ ?_⟩
  · have heq : (-k = kp ∨ -k = km) ↔ (k = kp ∨ k = km) := by
      constructor <;> rintro (h | h)
      · right; rw [← hneg, ← h, neg_neg]
      · left; rw [← hneg', ← h, neg_neg]
      · right; rw [h, hneg]
      · left; rw [h, hneg']
    rw [hcf, hcf]; simp only [heq]; split_ifs; · exact (Complex.conj_ofReal _).symm
    · simp
  · simp only [hcz, map_zero, vecCoeff_zero, sub_zero, add_zero]
    by_cases hki : (k = kp ∨ k = km) ∧ i = 1
    · have hfreq : freqSq torusSides k = 1 := by
        rcases hki.1 with rfl | rfl <;> simp [freqSq_torusSides, Fin.sum_univ_three, kp, km]
      have hri : ∫ s in (0 : ℝ)..t, (-ν) * Real.exp (-ν * s) = Real.exp (-ν * t) - 1 := by
        simpa only [mul_zero, Real.exp_zero] using
          intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.exp (-ν * s))
            (fun s _ ↦ by simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-ν)).exp)
            ((show Continuous (fun s ↦ (-ν) * Real.exp (-ν * s)) from
              continuous_const.mul hexp).intervalIntegrable 0 t)
      have hci := congrArg Complex.ofRealCLM hri
      rw [← Complex.ofRealCLM.intervalIntegral_comp_comm ((show Continuous
        (fun s ↦ (-ν) * Real.exp (-ν * s)) from continuous_const.mul hexp).intervalIntegrable 0 t)]
        at hci
      simp only [hcf, hki, and_self, ↓reduceIte, hfreq, Complex.ofReal_one, mul_one]
      have hci' : (∫ s in (0 : ℝ)..t, -(ν : ℂ) * (Real.exp (-ν * s) : ℂ)) =
          (Real.exp (-ν * t) : ℂ) - 1 := by simpa [Complex.ofRealCLM_apply] using hci
      rw [hci']; simp
    · simp [hcf, hki]

end GluingExtensionWitnesses

end PeriodicNavierStokes
