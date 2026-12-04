module

public import PaperLib.Dynamics.NonautonomousDichotomy.GreenOperator

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Indicator

/-!
# Admissibility Characterization of Uniform Exponential Dichotomies

Sufficiency and full characterization of uniform exponential dichotomies on $\mathbb{R}$ via
admissibility on $C_b(\mathbb{R}, X)$, together with weighted $\mu$-admissibility via generalized
time rescaling.

## Main declarations

- `Dynamics.IsAdmissibleOnBCF.hasUniformContMuDichotomyOn_univ_exp`: admissibility on
  $C_b(\mathbb{R}, X)$ under an exponential growth bound implies a uniform exponential dichotomy.
- `Dynamics.hasUniformContMuDichotomyOn_univ_exp_iff_isAdmissibleOnBCF`: equivalence between
  uniform exponential dichotomy on $\mathbb{R}$ and admissibility on $C_b(\mathbb{R}, X)$.
- `Dynamics.IsMuAdmissibleOnBCF`: weighted $\mu$-admissibility predicate on $C_b(\mathbb{R}, X)$.
- `Dynamics.isMuAdmissibleOnBCF_iff_isAdmissibleOnBCF_rescaled`: equivalence between weighted
  $\mu$-admissibility of $T$ and exponential admissibility of $T^{\mu, \exp}$.
- `Dynamics.hasUniformContMuDichotomyOn_univ_iff_isMuAdmissibleOnBCF`: equivalence between
  uniform $\mu$-dichotomy on $\mathbb{R}$ and weighted $\mu$-admissibility on $C_b(\mathbb{R}, X)$.
- `Dynamics.isMuAdmissibleOnBCF_expContractionEvol_exp`, `Dynamics.not_isMuAdmissibleOnBCF_id_exp`,
  `Dynamics.exists_nontrivial_isMuAdmissibleOnBCF`,
  `Dynamics.exists_nontrivial_not_isMuAdmissibleOnBCF`: `[Nontrivial]` witnesses.
-/

@[expose] public section

open BoundedContinuousFunction Filter Function MeasureTheory Set
open scoped Topology

namespace Dynamics

/-! ### 1. Admissibility implies uniform exponential dichotomy -/

section AdmissibilityImpliesDichotomy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

section PrivateHelpers

variable {T : ℝ → ℝ → X →L[ℝ] X} (hT : IsWholeLineEvolutionFamily T)
  {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
  (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s)))
  (hadm : IsAdmissibleOnBCF T)

private noncomputable def admissProj (s : ℝ) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X +
    (evalCLM ℝ s).comp ((greenSolCLM hT hK ha hbound hadm).comp <|
      LinearMap.mkContinuous
        ({ toFun := tentForcingBCF hT hK ha hbound s
           map_add' := fun v₁ v₂ ↦ by
             ext r; simp only [FunLike.coe_add, Pi.add_apply, tentForcingBCF_apply]
             by_cases h : s ≤ r
             · simp [tentForcingFun_apply_of_mem h, smul_add]
             · simp [tentForcingFun_apply_of_lt (not_le.mp h)]
           map_smul' := fun c v ↦ by
             ext r
             simp only [FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply, tentForcingBCF_apply]
             by_cases h : s ≤ r
             · simp [tentForcingFun_apply_of_mem h, smul_comm c]
             · simp [tentForcingFun_apply_of_lt (not_le.mp h)] } : X →ₗ[ℝ] (ℝ →ᵇ X))
        (2 * K * Real.exp a) (norm_tentForcingBCF_le hT hK ha hbound s))

private lemma admissProj_apply (s : ℝ) (v : X) :
    admissProj hT hK ha hbound hadm s v =
      v + greenSolFun hadm (tentForcingBCF hT hK ha hbound s v) s := by
  simp only [admissProj, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    evalCLM_apply, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, greenSolCLM_apply]

private lemma opNorm_admissProj_le (s : ℝ) :
    ‖admissProj hT hK ha hbound hadm s‖ ≤
      1 + ‖greenSolCLM hT hK ha hbound hadm‖ * (2 * K * Real.exp a) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [admissProj_apply, ← greenSolCLM_apply hT hK ha hbound hadm]
  have h1 : ‖greenSolCLM hT hK ha hbound hadm (tentForcingBCF hT hK ha hbound s v) s‖ ≤
      ‖greenSolCLM hT hK ha hbound hadm‖ * (2 * K * Real.exp a * ‖v‖) :=
    ((greenSolCLM hT hK ha hbound hadm _).norm_coe_le_norm s).trans <|
      (ContinuousLinearMap.le_opNorm _ _).trans <|
        mul_le_mul_of_nonneg_left (norm_tentForcingBCF_le hT hK ha hbound s v) (norm_nonneg _)
  calc ‖v + greenSolCLM hT hK ha hbound hadm (tentForcingBCF hT hK ha hbound s v) s‖ ≤
        ‖v‖ + ‖greenSolCLM hT hK ha hbound hadm (tentForcingBCF hT hK ha hbound s v) s‖ :=
      norm_add_le _ _
    _ ≤ ‖v‖ + ‖greenSolCLM hT hK ha hbound hadm‖ * (2 * K * Real.exp a * ‖v‖) :=
      add_le_add_right h1 _
    _ = (1 + ‖greenSolCLM hT hK ha hbound hadm‖ * (2 * K * Real.exp a)) * ‖v‖ := by ring

omit [CompleteSpace X] in
private def IsBoundedForwardAt (T : ℝ → ℝ → X →L[ℝ] X) (s : ℝ) (v : X) : Prop :=
  ∃ C : ℝ, ∀ t ≥ s, ‖T t s v‖ ≤ C

omit [CompleteSpace X] in
private def HasBoundedBackwardAt (T : ℝ → ℝ → X →L[ℝ] X) (s : ℝ) (v : X) : Prop :=
  ∃ (φ : ℝ → X) (C : ℝ), φ s = v ∧ (∀ r ≤ s, ‖φ r‖ ≤ C) ∧
    (∀ t r : ℝ, r ≤ t → t ≤ s → φ t = T t r (φ r))

include hT in
omit [CompleteSpace X] in
private lemma piecewise_evol_eq {s : ℝ} {φ : ℝ → X}
    (he : ∀ t r : ℝ, r ≤ t → t ≤ s → φ t = T t r (φ r)) {t r : ℝ} (hrt : r ≤ t) :
    (if t ≤ s then φ t else T t s (φ s)) = T t r (if r ≤ s then φ r else T r s (φ s)) := by
  by_cases hts : t ≤ s
  · simp only [hts, hrt.trans hts, ↓reduceIte]; exact he t r hrt hts
  · simp only [hts, ↓reduceIte]
    by_cases hrs : r ≤ s
    · simp only [hrs, ↓reduceIte]; rw [he s r hrs le_rfl,
        hT.comp_apply (mem_univ t) (mem_univ s) (mem_univ r) hrs (not_le.mp hts).le]
    · simp only [hrs, ↓reduceIte]
      exact (hT.comp_apply (mem_univ t) (mem_univ r) (mem_univ s) (not_le.mp hrs).le hrt _).symm

omit [CompleteSpace X] in
include hT hK ha hbound hadm in
private lemma eq_zero_of_stable_and_unstable {s : ℝ} {v : X}
    (hst : IsBoundedForwardAt T s v) (hun : HasBoundedBackwardAt T s v) : v = 0 := by
  obtain ⟨C₁, hC₁⟩ := hst; obtain ⟨φ, C₂, rfl, hC₂, hφ_evol⟩ := hun
  let z : ℝ → X := fun t ↦ if t ≤ s then φ t else T t s (φ s)
  have hz_bound : ∀ t : ℝ, ‖z t‖ ≤ max C₁ C₂ := fun t ↦ by
    dsimp only [z]; split_ifs with hts
    · exact (hC₂ t hts).trans (le_max_right _ _)
    · exact (hC₁ t (not_le.mp hts).le).trans (le_max_left _ _)
  have hz_evol : ∀ t r : ℝ, r ≤ t → z t = T t r (z r) := fun t r hrt ↦
    piecewise_evol_eq hT hφ_evol hrt
  let z_bcf : ℝ →ᵇ X := mkOfBound
    ⟨z, continuous_of_isMildWholeLineSol hT hK ha hbound continuous_const
      (fun t r hrt ↦ by simp [hz_evol t r hrt] : ∀ t r, r ≤ t → z t = T t r (z r) +
        ∫ u in r..t, T t u ((0 : ℝ → X) u))⟩
    (2 * max C₁ C₂) (dist_le_two_norm' hz_bound)
  simpa [z_bcf, z] using DFunLike.congr_fun (homogeneous_mild_eq_zero hadm hz_evol : z_bcf = 0) s

private lemma admissProj_mem_stable (s : ℝ) (v : X) :
    IsBoundedForwardAt T s (admissProj hT hK ha hbound hadm s v) := by
  let y := tentForcingBCF hT hK ha hbound s v
  let x := greenSolFun hadm y
  have hs1 : x (s + 1) = T (s + 1) s (v + x s) := by
    have hint : ∫ r in s..(s + 1), T (s + 1) r (y r) = T (s + 1) s v := by
      refine (intervalIntegral.integral_congr ?_).trans
        ((intervalIntegral.integral_smul_const _ _).trans (by rw [integral_tentScalar, one_smul]))
      rw [uIcc_of_le (by linarith)]; rintro r ⟨hsr, hrs1⟩; dsimp only [y]
      rw [tentForcingBCF_apply, tentForcingFun_apply_of_mem hsr, map_smul,
        hT.comp_apply (mem_univ (s + 1)) (mem_univ r) (mem_univ s) hsr hrs1]
    rw [greenSolFun_spec hadm y (show s ≤ s + 1 by linarith), hint, map_add,
      add_comm (T (s + 1) s v)]
  have hgt : ∀ t ≥ s + 1, T t s (v + x s) = x t := fun t ht ↦ by
    have hint0 : ∫ r in (s + 1)..t, T t r (y r) = 0 := by
      refine (intervalIntegral.integral_congr ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le ht]; rintro r ⟨hr1, _⟩; dsimp only [y]
      rw [tentForcingBCF_apply, tentForcingFun_apply_of_mem (by linarith : s ≤ r),
        tentScalar_eq_zero_of_ge hr1, zero_smul, map_zero]
    rw [← hT.comp_apply (mem_univ t) (mem_univ (s + 1)) (mem_univ s) (by linarith) ht,
      ← hs1, greenSolFun_spec hadm y ht, hint0, add_zero]
  refine ⟨max (K * Real.exp a * ‖v + x s‖) ‖x‖, fun t hst ↦ ?_⟩
  rw [admissProj_apply]; by_cases ht1 : s + 1 ≤ t
  · rw [hgt t ht1]; exact (x.norm_coe_le_norm t).trans (le_max_right _ _)
  · refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans (le_max_left _ _)
    refine mul_le_mul_of_nonneg_right ((hbound t s hst).trans ?_) (norm_nonneg _)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show t - s ≤ 1 by linarith) ha

private lemma sub_admissProj_mem_unstable (s : ℝ) (v : X) :
    HasBoundedBackwardAt T s ((ContinuousLinearMap.id ℝ X - admissProj hT hK ha hbound hadm s) v) ∧
      ∀ r ≤ s, ‖-(greenSolFun hadm (tentForcingBCF hT hK ha hbound s v) r)‖ ≤
        ‖greenSolCLM hT hK ha hbound hadm‖ * (2 * K * Real.exp a * ‖v‖) ∧
        (∀ t u : ℝ, u ≤ t → t ≤ s →
          -(greenSolFun hadm (tentForcingBCF hT hK ha hbound s v) t) =
            T t u (-(greenSolFun hadm (tentForcingBCF hT hK ha hbound s v) u))) := by
  let y := tentForcingBCF hT hK ha hbound s v
  let x := greenSolFun hadm y
  have hsub_eq : (ContinuousLinearMap.id ℝ X - admissProj hT hK ha hbound hadm s) v = -x s := by
    simp only [sub_apply, ContinuousLinearMap.id_apply, admissProj_apply, x, y]; abel
  have hevol : ∀ t u : ℝ, u ≤ t → t ≤ s → -x t = T t u (-x u) := fun t u hut hts ↦ by
    have hint0 : ∫ r in u..t, T t r (y r) = 0 := by
      refine (intervalIntegral.integral_congr ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le hut]; rintro r ⟨_, hrt⟩; dsimp only [y]; rw [tentForcingBCF_apply]
      by_cases hsr : s ≤ r
      · rw [tentForcingFun_apply_of_mem hsr, tentScalar_eq_zero_of_le (hrt.trans hts),
          zero_smul, map_zero]
      · rw [tentForcingFun_apply_of_lt (not_le.mp hsr), map_zero]
    rw [map_neg, greenSolFun_spec hadm y hut, hint0, add_zero]
  have hnorm : ∀ r ≤ s,
      ‖-x r‖ ≤ ‖greenSolCLM hT hK ha hbound hadm‖ * (2 * K * Real.exp a * ‖v‖) := fun r _ ↦ by
    rw [norm_neg]; refine (x.norm_coe_le_norm r).trans ?_; dsimp only [x]
    rw [← greenSolCLM_apply hT hK ha hbound hadm y]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_tentForcingBCF_le hT hK ha hbound s v) (norm_nonneg _))
  exact ⟨⟨fun r ↦ -x r, _, hsub_eq.symm, hnorm, hevol⟩, fun r _ ↦ ⟨hnorm r ‹_›, hevol⟩⟩

private lemma admissProj_eq_self_iff (s : ℝ) (v : X) :
    admissProj hT hK ha hbound hadm s v = v ↔ IsBoundedForwardAt T s v := by
  refine ⟨fun hv ↦ hv ▸ admissProj_mem_stable hT hK ha hbound hadm s v, fun ⟨C₁, hC₁⟩ ↦ ?_⟩
  obtain ⟨C₂, hC₂⟩ := admissProj_mem_stable hT hK ha hbound hadm s v
  have h0 := eq_zero_of_stable_and_unstable hT hK ha hbound hadm
    ⟨C₁ + C₂, fun t hst ↦ by
      simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub]
      exact (norm_sub_le _ _).trans (add_le_add (hC₁ t hst) (hC₂ t hst))⟩
    (sub_admissProj_mem_unstable hT hK ha hbound hadm s v).1
  simp only [sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at h0; exact h0.symm

private lemma admissProj_eq_zero_iff (s : ℝ) (v : X) :
    admissProj hT hK ha hbound hadm s v = 0 ↔ HasBoundedBackwardAt T s v := by
  refine ⟨fun hv ↦ by simpa [hv] using (sub_admissProj_mem_unstable hT hK ha hbound hadm s v).1,
    fun ⟨φ₁, C₁, hφ₁s, hb₁, he₁⟩ ↦ ?_⟩
  obtain ⟨φ₂, C₂, hφ₂s, hb₂, he₂⟩ := (sub_admissProj_mem_unstable hT hK ha hbound hadm s v).1
  exact eq_zero_of_stable_and_unstable hT hK ha hbound hadm
    (admissProj_mem_stable hT hK ha hbound hadm s v)
    ⟨fun r ↦ φ₁ r - φ₂ r, C₁ + C₂, by simp [hφ₁s, hφ₂s],
      fun r hr ↦ (norm_sub_le _ _).trans (add_le_add (hb₁ r hr) (hb₂ r hr)),
      fun t r hrt hts ↦ by rw [map_sub, ← he₁ t r hrt hts, ← he₂ t r hrt hts]⟩

private lemma isIdempotentElem_admissProj (s : ℝ) :
    IsIdempotentElem (admissProj hT hK ha hbound hadm s) := by
  ext v; exact (admissProj_eq_self_iff hT hK ha hbound hadm s _).mpr
    (admissProj_mem_stable hT hK ha hbound hadm s v)

private lemma evol_comp_admissProj {t s : ℝ} (hst : s ≤ t) :
    (T t s).comp (admissProj hT hK ha hbound hadm s) =
      (admissProj hT hK ha hbound hadm t).comp (T t s) := by
  let P := admissProj hT hK ha hbound hadm; ext v
  have h1 : P t (T t s (P s v)) = T t s (P s v) := by
    obtain ⟨C, hC⟩ := admissProj_mem_stable hT hK ha hbound hadm s v
    exact (admissProj_eq_self_iff hT hK ha hbound hadm t _).mpr ⟨C, fun u htu ↦ by
      rw [hT.comp_apply (mem_univ u) (mem_univ t) (mem_univ s) hst htu]; exact hC u (hst.trans htu)⟩
  have h2 : P t (T t s ((ContinuousLinearMap.id ℝ X - P s) v)) = 0 := by
    obtain ⟨φ, C, hφs, hb, he⟩ := (sub_admissProj_mem_unstable hT hK ha hbound hadm s v).1
    refine (admissProj_eq_zero_iff hT hK ha hbound hadm t _).mpr
      ⟨fun r ↦ if r ≤ s then φ r else T r s (φ s),
        max C (K * Real.exp (a * (t - s)) * ‖φ s‖), ?_, fun r hrt ↦ ?_,
        fun u r hru _ ↦ piecewise_evol_eq hT he hru⟩
    · by_cases hts : t ≤ s
      · obtain rfl : t = s := le_antisymm hts hst
        simp only [le_rfl, ↓reduceIte, hT.diag (mem_univ t), ContinuousLinearMap.id_apply, hφs, P]
      · simp only [hts, ↓reduceIte, hφs, P]
    · dsimp only; split_ifs with hrs
      · exact (hb r hrs).trans (le_max_left _ _)
      · refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans (le_max_right _ _)
        refine mul_le_mul_of_nonneg_right
          ((hbound r s (not_le.mp hrs).le).trans ?_) (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left (by linarith) ha) hK
  have hsplit : v = P s v + (ContinuousLinearMap.id ℝ X - P s) v := by simp [add_sub_cancel]
  change T t s (P s v) = P t (T t s v)
  conv_rhs => rw [hsplit, map_add, map_add, h1, h2, add_zero]

private lemma restrictsToKerEquiv_admissProj {t s : ℝ} (hst : s ≤ t) :
    RestrictsToKerEquiv (T t s) (admissProj hT hK ha hbound hadm s)
      (admissProj hT hK ha hbound hadm t) := by
  let P := admissProj hT hK ha hbound hadm
  let fwdCLM : LinearMap.ker (P s : X →ₗ[ℝ] X) →L[ℝ] LinearMap.ker (P t : X →ₗ[ℝ] X) :=
    ((T t s).comp (LinearMap.ker (P s : X →ₗ[ℝ] X)).subtypeL).codRestrict
      (LinearMap.ker (P t : X →ₗ[ℝ] X)) fun v ↦ by
        change P t (T t s v.1) = 0
        have hc := DFunLike.congr_fun (evol_comp_admissProj hT hK ha hbound hadm hst).symm v.1
        simp only [ContinuousLinearMap.comp_apply] at hc
        have hv0 : P s v.1 = 0 := v.2; rw [hc, hv0, map_zero]
  have hinj : Function.Injective fwdCLM := fun v₁ v₂ h ↦ Subtype.ext <| by
    have hv : T t s v₁.1 = T t s v₂.1 := congrArg Subtype.val h
    have hT_eq : T t s (v₁.1 - v₂.1) = 0 := by rw [map_sub, hv, sub_self]
    have hst_sub : IsBoundedForwardAt T s (v₁.1 - v₂.1) :=
      ⟨K * Real.exp (a * (t - s)) * ‖v₁.1 - v₂.1‖, fun u hsu ↦ by
        by_cases hut : u ≤ t
        · refine (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right ((hbound u s hsu).trans ?_) (norm_nonneg _))
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left (by linarith) ha) hK
        · rw [← hT.comp_apply (mem_univ u) (mem_univ t) (mem_univ s) hst (not_le.mp hut).le,
            hT_eq, map_zero, norm_zero]; positivity⟩
    have hun_sub : HasBoundedBackwardAt T s (v₁.1 - v₂.1) :=
      (admissProj_eq_zero_iff hT hK ha hbound hadm s _).mp <| by
        have hv1 : P s v₁.1 = 0 := v₁.2; have hv2 : P s v₂.1 = 0 := v₂.2
        rw [map_sub, hv1, hv2, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_stable_and_unstable hT hK ha hbound hadm hst_sub hun_sub)
  have hsurj : Function.Surjective fwdCLM := fun w ↦ by
    obtain ⟨φ, C, hφt, hb, he⟩ := (admissProj_eq_zero_iff hT hK ha hbound hadm t w.1).mp w.2
    refine ⟨⟨φ s, (admissProj_eq_zero_iff hT hK ha hbound hadm s (φ s)).mpr
        ⟨φ, C, rfl, fun r hrs ↦ hb r (hrs.trans hst),
          fun u r hru hus ↦ he u r hru (hus.trans hst)⟩⟩,
      Subtype.ext <| by change T t s (φ s) = w.1; rw [← he t s hst le_rfl, hφt]⟩
  have hcs1 := (P s).isClosed_ker.completeSpace_coe
  have hcs2 := (P t).isClosed_ker.completeSpace_coe
  exact ⟨(LinearEquiv.ofBijective fwdCLM.toLinearMap
    ⟨hinj, hsurj⟩).toContinuousLinearEquivOfContinuous fwdCLM.continuous, fun _ ↦ rfl⟩

private noncomputable def cutoffScalar (a b δ r : ℝ) : ℝ :=
  max 0 (min 1 (min ((r - a) / δ) ((b - r) / δ)))

private lemma cutoffScalar_eq_zero_of_le {a b δ r : ℝ} (hδ : 0 < δ) (hr : r ≤ a) :
    cutoffScalar a b δ r = 0 :=
  max_eq_left ((min_le_right 1 _).trans ((min_le_left _ _).trans <|
    div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))

private lemma cutoffScalar_eq_zero_of_ge {a b δ r : ℝ} (hδ : 0 < δ) (hr : b ≤ r) :
    cutoffScalar a b δ r = 0 :=
  max_eq_left ((min_le_right 1 _).trans ((min_le_right _ _).trans <|
    div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le))

private lemma le_of_shrink_Icc_bound {g : ℝ → ℝ} {a b c M : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b))
    (hδ_bound : ∀ δ : ℝ, 0 < δ → δ < (b - a) / 2 → c * ∫ r in (a + δ)..(b - δ), g r ≤ M) :
    c * ∫ r in a..b, g r ≤ M := by
  let F : ℝ → ℝ := fun u ↦ ∫ r in a..u, g r
  have hF_cont : ContinuousOn F (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using intervalIntegral.continuousOn_primitive_interval'
      (μ := volume) (hg.intervalIntegrable_of_Icc hab.le) (a := a) left_mem_uIcc
  let δ_seq : ℕ → ℝ := fun n ↦ (b - a) / (4 * ((n : ℝ) + 1))
  have hδ_pos : ∀ n, 0 < δ_seq n := fun n ↦ div_pos (sub_pos.mpr hab) (by positivity)
  have hδ_le : ∀ n, δ_seq n ≤ (b - a) / 4 := fun n ↦
    div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδ_lim : Tendsto δ_seq atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have h_left : Tendsto (fun n ↦ a + δ_seq n) atTop (𝓝[Icc a b] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add hδ_lim,
      Eventually.of_forall fun n ↦ ⟨by linarith [hδ_pos n], by linarith [hδ_le n]⟩⟩
  have h_right : Tendsto (fun n ↦ b - δ_seq n) atTop (𝓝[Icc a b] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.sub hδ_lim,
      Eventually.of_forall fun n ↦ ⟨by linarith [hδ_le n], by linarith [hδ_pos n]⟩⟩
  have h_int_lim : Tendsto (fun n ↦ c * ∫ r in (a + δ_seq n)..(b - δ_seq n), g r) atTop
      (𝓝 (c * ∫ r in a..b, g r)) := by
    have heq_n : (fun n ↦ c * ∫ r in (a + δ_seq n)..(b - δ_seq n), g r) =
        fun n ↦ c * (F (b - δ_seq n) - F (a + δ_seq n)) := funext fun n ↦ by
      have h1 : a + δ_seq n ∈ Icc a b := ⟨by linarith [hδ_pos n], by linarith [hδ_le n]⟩
      have h2 : b - δ_seq n ∈ Icc a b := ⟨by linarith [hδ_le n], by linarith [hδ_pos n]⟩
      have hi1 := (hg.mono (Icc_subset_Icc_right h1.2)).intervalIntegrable_of_Icc (μ := volume) h1.1
      have hi2 := (hg.mono (Icc_subset_Icc h1.1 h2.2)).intervalIntegrable_of_Icc
        (μ := volume) (by linarith [hδ_le n])
      dsimp only [F]; rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]; ring
    rw [heq_n]
    have hlim : Tendsto (fun n ↦ c * (F (b - δ_seq n) - F (a + δ_seq n))) atTop
        (𝓝 (c * (F b - F a))) :=
      tendsto_const_nhds.mul (((hF_cont b ⟨hab.le, le_rfl⟩).tendsto.comp h_right).sub
        ((hF_cont a ⟨le_rfl, hab.le⟩).tendsto.comp h_left))
    simpa only [show F a = 0 from intervalIntegral.integral_same, sub_zero] using hlim
  exact le_of_tendsto h_int_lim
    (Eventually.of_forall fun n ↦ hδ_bound (δ_seq n) (hδ_pos n) (by linarith [hδ_le n]))

omit [CompleteSpace X] in
private lemma cutoff_unit_forcing_props {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hδ_lt : δ < (b - a) / 2) {f : ℝ → X} (hf_cont : ContinuousOn f (Icc a b))
    (hne : ∀ r ∈ Icc a b, f r ≠ 0) :
    Continuous ((Icc a b).indicator fun r ↦ cutoffScalar a b δ r * ‖f r‖⁻¹) ∧
      (∀ r, 0 ≤ (Icc a b).indicator (fun r ↦ cutoffScalar a b δ r * ‖f r‖⁻¹) r) ∧
      Continuous ((Icc a b).indicator fun r ↦ (cutoffScalar a b δ r * ‖f r‖⁻¹) • f r) ∧
      (∀ r, ‖(Icc a b).indicator (fun r ↦ (cutoffScalar a b δ r * ‖f r‖⁻¹) • f r) r‖ ≤ 1) ∧
      ∫ r in (a + δ)..(b - δ), ‖f r‖⁻¹ ≤
        ∫ r in a..b, (Icc a b).indicator (fun r ↦ cutoffScalar a b δ r * ‖f r‖⁻¹) r := by
  have hc_cut : Continuous (cutoffScalar a b δ) := by unfold cutoffScalar; fun_prop
  have hc_inv : ContinuousOn (fun r ↦ ‖f r‖⁻¹) (Icc a b) :=
    (continuous_norm.comp_continuousOn hf_cont).inv₀ fun r hr ↦ norm_ne_zero_iff.mpr (hne r hr)
  let η : ℝ → ℝ := (Icc a b).indicator fun r ↦ cutoffScalar a b δ r * ‖f r‖⁻¹
  have hη_cont : Continuous η := continuous_indicator (fun r hr ↦ by
    rw [frontier_Icc hab.le] at hr; rcases hr with rfl | rfl
    · rw [cutoffScalar_eq_zero_of_le hδ le_rfl, zero_mul]
    · rw [cutoffScalar_eq_zero_of_ge hδ le_rfl, zero_mul])
    (by rw [closure_Icc]; exact hc_cut.continuousOn.mul hc_inv)
  have hη_nonneg : ∀ r, 0 ≤ η r := fun r ↦ by
    dsimp only [η]; by_cases hr : r ∈ Icc a b
    · rw [indicator_of_mem hr]; exact mul_nonneg (le_max_left 0 _) (inv_nonneg.mpr (norm_nonneg _))
    · rw [indicator_of_notMem hr]
  have hy_cont :
      Continuous ((Icc a b).indicator fun r ↦ (cutoffScalar a b δ r * ‖f r‖⁻¹) • f r) :=
    continuous_indicator (fun r hr ↦ by
      rw [frontier_Icc hab.le] at hr; rcases hr with rfl | rfl
      · rw [cutoffScalar_eq_zero_of_le hδ le_rfl, zero_mul, zero_smul]
      · rw [cutoffScalar_eq_zero_of_ge hδ le_rfl, zero_mul, zero_smul])
      (by rw [closure_Icc]; exact (hc_cut.continuousOn.mul hc_inv).smul hf_cont)
  have hy_norm : ∀ r, ‖(Icc a b).indicator
      (fun r ↦ (cutoffScalar a b δ r * ‖f r‖⁻¹) • f r) r‖ ≤ 1 := fun r ↦ by
    by_cases hr : r ∈ Icc a b
    · rw [indicator_of_mem hr, norm_smul, Real.norm_of_nonneg
        (mul_nonneg (show 0 ≤ cutoffScalar a b δ r from le_max_left _ _)
          (inv_nonneg.mpr (norm_nonneg _))),
        mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne r hr)), mul_one]
      exact max_le zero_le_one (min_le_left _ _)
    · rw [indicator_of_notMem hr, norm_zero]; exact zero_le_one
  have hint_sub : ∫ r in (a + δ)..(b - δ), ‖f r‖⁻¹ ≤ ∫ r in a..b, η r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hη_cont.intervalIntegrable a (a + δ)) (hη_cont.intervalIntegrable (a + δ) b),
      ← intervalIntegral.integral_add_adjacent_intervals
      (hη_cont.intervalIntegrable (a + δ) (b - δ)) (hη_cont.intervalIntegrable (b - δ) b)]
    have hmid : ∫ r in (a + δ)..(b - δ), η r = ∫ r in (a + δ)..(b - δ), ‖f r‖⁻¹ := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le (by linarith)]; rintro r ⟨hr1, hr2⟩; dsimp only [η]
      have h1 : cutoffScalar a b δ r = 1 := by
        unfold cutoffScalar
        rw [min_eq_left (le_min ((le_div_iff₀ hδ).mpr (by linarith))
          ((le_div_iff₀ hδ).mpr (by linarith))), max_eq_right zero_le_one]
      have hr_mem : r ∈ Icc a b := ⟨by linarith, by linarith⟩
      rw [indicator_of_mem hr_mem, h1, one_mul]
    rw [hmid]
    linarith [intervalIntegral.integral_nonneg (μ := volume) (by linarith : a ≤ a + δ)
        fun r _ ↦ hη_nonneg r,
      intervalIntegral.integral_nonneg (μ := volume) (by linarith : b - δ ≤ b)
        fun r _ ↦ hη_nonneg r]
  exact ⟨hη_cont, hη_nonneg, hy_cont, hy_norm, hint_sub⟩

private lemma norm_greenSol_unit_forcing_le {y_fun x_fun : ℝ → X} {B : ℝ}
    (hy_cont : Continuous y_fun) (hy_norm : ∀ r, ‖y_fun r‖ ≤ 1)
    (hx_mild : ∀ t u : ℝ, u ≤ t → x_fun t = T t u (x_fun u) + ∫ r in u..t, T t r (y_fun r))
    (hx_bound : ∀ t : ℝ, ‖x_fun t‖ ≤ B) (t_eval : ℝ) :
    ‖x_fun t_eval‖ ≤ ‖greenSolCLM hT hK ha hbound hadm‖ := by
  let y_bcf : ℝ →ᵇ X := mkOfBound ⟨y_fun, hy_cont⟩ (2 * 1) (dist_le_two_norm' hy_norm)
  let x_bcf : ℝ →ᵇ X := mkOfBound
    ⟨x_fun, continuous_of_isMildWholeLineSol hT hK ha hbound hy_cont hx_mild⟩
    (2 * B) (dist_le_two_norm' hx_bound)
  refine (x_bcf.norm_coe_le_norm t_eval).trans ?_
  rw [greenSolFun_unique hadm (y := y_bcf) (x := x_bcf) hx_mild,
    ← greenSolCLM_apply hT hK ha hbound hadm y_bcf]
  exact (ContinuousLinearMap.le_opNorm _ _).trans <|
    (mul_le_mul_of_nonneg_left ((norm_le zero_le_one).mpr hy_norm) (norm_nonneg _)).trans_eq
      (mul_one _)

omit [CompleteSpace X] in
private lemma integral_cutoff_evol_zero_left {a b δ u s : ℝ}
    (hδ : 0 < δ) (hus : u ≤ s) (hsa : s ≤ a) (f : ℝ → X) (t : ℝ) :
    ∫ r in u..s, T t r ((Icc a b).indicator
      (fun r ↦ (cutoffScalar a b δ r * ‖f r‖⁻¹) • f r) r) = 0 := by
  refine (intervalIntegral.integral_congr fun r hr ↦ ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le hus] at hr
  by_cases hm : r ∈ Icc a b
  · rw [indicator_of_mem hm, cutoffScalar_eq_zero_of_le hδ (hr.2.trans hsa), zero_mul, zero_smul,
      map_zero]
  · rw [indicator_of_notMem hm, map_zero]

omit [CompleteSpace X] in
private lemma integral_cutoff_evol_zero_right {a b δ s t' : ℝ}
    (hδ : 0 < δ) (hst : s ≤ t') (hbs : b ≤ s) (f : ℝ → X) (t : ℝ) :
    ∫ r in s..t', T t r ((Icc a b).indicator
      (fun r ↦ (cutoffScalar a b δ r * ‖f r‖⁻¹) • f r) r) = 0 := by
  refine (intervalIntegral.integral_congr fun r hr ↦ ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le hst] at hr
  by_cases hm : r ∈ Icc a b
  · rw [indicator_of_mem hm, cutoffScalar_eq_zero_of_ge hδ (hbs.trans hr.1), zero_mul, zero_smul,
      map_zero]
  · rw [indicator_of_notMem hm, map_zero]

private lemma integral_cutoff_evol_smul {a b δ u t' : ℝ} (hut : u ≤ t') {f : ℝ → X} {t : ℝ} {w : X}
    (hw : ∀ r ∈ Icc u t', r ∈ Icc a b → T t r (f r) = w) :
    ∫ r in u..t', T t r ((Icc a b).indicator
      (fun r ↦ (cutoffScalar a b δ r * ‖f r‖⁻¹) • f r) r) =
      (∫ r in u..t', (Icc a b).indicator (fun r ↦ cutoffScalar a b δ r * ‖f r‖⁻¹) r) • w := by
  refine (intervalIntegral.integral_congr ?_).trans (intervalIntegral.integral_smul_const _ _)
  rw [uIcc_of_le hut]; rintro r hr; dsimp only
  by_cases hm : r ∈ Icc a b
  · rw [indicator_of_mem hm, indicator_of_mem hm, map_smul, hw r hr hm]
  · rw [indicator_of_notMem hm, indicator_of_notMem hm, map_zero, zero_smul]

private lemma integral_cutoff_scalar_mono_right {a b δ t : ℝ} (hδ : 0 < δ)
    {g : ℝ → ℝ} (hη_cont : Continuous ((Icc a b).indicator fun r ↦ cutoffScalar a b δ r * g r))
    (hη_nonneg : ∀ r, 0 ≤ (Icc a b).indicator (fun r ↦ cutoffScalar a b δ r * g r) r) :
    ∫ r in a..t, (Icc a b).indicator (fun r ↦ cutoffScalar a b δ r * g r) r ≤
      ∫ r in a..b, (Icc a b).indicator (fun r ↦ cutoffScalar a b δ r * g r) r := by
  by_cases htb : t ≤ b
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hη_cont.intervalIntegrable a t) (hη_cont.intervalIntegrable t b)]
    linarith [intervalIntegral.integral_nonneg (μ := volume) htb fun r _ ↦ hη_nonneg r]
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hη_cont.intervalIntegrable a b) (hη_cont.intervalIntegrable b t)]
    have h0 : ∫ r in b..t, (Icc a b).indicator (fun r ↦ cutoffScalar a b δ r * g r) r = 0 :=
      (intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le (not_le.mp htb).le] at hr; by_cases hm : r ∈ Icc a b
        · rw [indicator_of_mem hm, cutoffScalar_eq_zero_of_ge hδ hr.1, zero_mul]
        · rw [indicator_of_notMem hm]).trans intervalIntegral.integral_zero
    rw [h0, add_zero]

private lemma integral_cutoff_scalar_mono_left {a b δ t : ℝ} (hδ : 0 < δ)
    {g : ℝ → ℝ} (hη_cont : Continuous ((Icc a b).indicator fun r ↦ cutoffScalar a b δ r * g r))
    (hη_nonneg : ∀ r, 0 ≤ (Icc a b).indicator (fun r ↦ cutoffScalar a b δ r * g r) r) :
    ∫ r in t..b, (Icc a b).indicator (fun r ↦ cutoffScalar a b δ r * g r) r ≤
      ∫ r in a..b, (Icc a b).indicator (fun r ↦ cutoffScalar a b δ r * g r) r := by
  by_cases hat : a ≤ t
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hη_cont.intervalIntegrable a t) (hη_cont.intervalIntegrable t b)]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hat fun r _ ↦ hη_nonneg r]
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hη_cont.intervalIntegrable t a) (hη_cont.intervalIntegrable a b)]
    have h0 : ∫ r in t..a, (Icc a b).indicator (fun r ↦ cutoffScalar a b δ r * g r) r = 0 :=
      (intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le (not_le.mp hat).le] at hr; by_cases hm : r ∈ Icc a b
        · rw [indicator_of_mem hm, cutoffScalar_eq_zero_of_le hδ hr.2, zero_mul]
        · rw [indicator_of_notMem hm]).trans intervalIntegral.integral_zero
    rw [h0, zero_add]

private lemma stable_integral_inv_mul_le {s t₁ : ℝ} (hst₁ : s < t₁) {v : X}
    (hst : IsBoundedForwardAt T s v) (hne : ∀ r ∈ Icc s t₁, T r s v ≠ 0) :
    ‖T t₁ s v‖ * ∫ r in s..t₁, ‖T r s v‖⁻¹ ≤ ‖greenSolCLM hT hK ha hbound hadm‖ := by
  have hc_evol : ContinuousOn (fun r ↦ T r s v) (Icc s t₁) := by
    have hc := hT.continuousOn (mem_univ s) v; rw [univ_inter] at hc
    exact hc.mono Icc_subset_Ici_self
  obtain ⟨Cf, hCf⟩ := hst
  refine le_of_shrink_Icc_bound hst₁
    ((continuous_norm.comp_continuousOn hc_evol).inv₀ fun r hr ↦ norm_ne_zero_iff.mpr (hne r hr))
    fun δ hδ hδ_lt ↦ ?_
  obtain ⟨hη_cont, hη_nonneg, hy_cont, hy_norm, hint_sub⟩ :=
    cutoff_unit_forcing_props hst₁ hδ hδ_lt hc_evol hne
  let η_ind : ℝ → ℝ := (Icc s t₁).indicator fun r ↦ cutoffScalar s t₁ δ r * ‖T r s v‖⁻¹
  let y_fun : ℝ → X := (Icc s t₁).indicator fun r ↦ (cutoffScalar s t₁ δ r * ‖T r s v‖⁻¹) • T r s v
  let x_fun : ℝ → X := (Ici s).indicator fun t ↦ (∫ r in s..t, η_ind r) • T t s v
  have hx_mild : ∀ t u : ℝ, u ≤ t → x_fun t = T t u (x_fun u) + ∫ r in u..t, T t r (y_fun r) := by
    intro t u hut
    by_cases hst_t : s ≤ t
    · rw [show x_fun t = (∫ r in s..t, η_ind r) • T t s v from indicator_of_mem hst_t _]
      by_cases hsu : s ≤ u
      · rw [show x_fun u = (∫ r in s..u, η_ind r) • T u s v from indicator_of_mem hsu _,
          map_smul, hT.comp_apply (mem_univ t) (mem_univ u) (mem_univ s) hsu hut,
          integral_cutoff_evol_smul hut (fun r hr _ ↦
            hT.comp_apply (mem_univ t) (mem_univ r) (mem_univ s) (hsu.trans hr.1) hr.2 v),
          ← add_smul, intervalIntegral.integral_add_adjacent_intervals
            (hη_cont.intervalIntegrable _ _) (hη_cont.intervalIntegrable _ _)]
      · have hus : u < s := not_le.mp hsu
        rw [show x_fun u = 0 from indicator_of_notMem hsu _, map_zero, zero_add,
          ← intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_evol_apply hT hK ha hbound hy_cont hut).mono_set
              (uIcc_subset_uIcc_left (by rw [uIcc_of_le hut]; exact ⟨hus.le, hst_t⟩)))
            (intervalIntegrable_evol_apply hT hK ha hbound hy_cont hst_t),
          integral_cutoff_evol_zero_left hδ hus.le le_rfl,
          integral_cutoff_evol_smul hst_t (fun r hr _ ↦
            hT.comp_apply (mem_univ t) (mem_univ r) (mem_univ s) hr.1 hr.2 v), zero_add]
    · rw [show x_fun t = 0 from indicator_of_notMem hst_t _,
        show x_fun u = 0 from indicator_of_notMem (fun (h : u ∈ Ici s) ↦ hst_t (h.trans hut)) _,
        map_zero, zero_add, integral_cutoff_evol_zero_left hδ hut (not_le.mp hst_t).le]
  have hx_bound : ∀ t : ℝ, ‖x_fun t‖ ≤ (∫ r in s..t₁, η_ind r) * Cf := fun t ↦ by
    have hint_nonneg := intervalIntegral.integral_nonneg (μ := volume) hst₁.le fun r _ ↦ hη_nonneg r
    dsimp only [x_fun]; by_cases ht : t ∈ Ici s
    · rw [indicator_of_mem ht, norm_smul, Real.norm_of_nonneg
        (intervalIntegral.integral_nonneg (μ := volume) ht fun r _ ↦ hη_nonneg r)]
      exact mul_le_mul (integral_cutoff_scalar_mono_right hδ hη_cont hη_nonneg)
        (hCf t ht) (norm_nonneg _) hint_nonneg
    · rw [indicator_of_notMem ht, norm_zero]
      exact mul_nonneg hint_nonneg ((norm_nonneg _).trans (hCf s le_rfl))
  have hxt₁_val : ‖x_fun t₁‖ = (∫ r in s..t₁, η_ind r) * ‖T t₁ s v‖ := by
    dsimp only [x_fun]; rw [indicator_of_mem (hst₁.le : t₁ ∈ Ici s), norm_smul, Real.norm_of_nonneg
      (intervalIntegral.integral_nonneg (μ := volume) hst₁.le fun r _ ↦ hη_nonneg r)]
  calc ‖T t₁ s v‖ * ∫ r in (s + δ)..(t₁ - δ), ‖T r s v‖⁻¹ ≤
        ‖T t₁ s v‖ * ∫ r in s..t₁, η_ind r := mul_le_mul_of_nonneg_left hint_sub (norm_nonneg _)
    _ = ‖x_fun t₁‖ := by rw [hxt₁_val, mul_comm]
    _ ≤ ‖greenSolCLM hT hK ha hbound hadm‖ :=
      norm_greenSol_unit_forcing_le hT hK ha hbound hadm hy_cont hy_norm hx_mild hx_bound t₁

private lemma unstable_integral_inv_mul_le {t₀ s : ℝ} (ht₀s : t₀ < s)
    {φ : ℝ → X} {C : ℝ} (hφ_cont : Continuous φ) (hφ_bound : ∀ r ≤ s, ‖φ r‖ ≤ C)
    (hφ_evol : ∀ t u : ℝ, u ≤ t → t ≤ s → φ t = T t u (φ u))
    (hne : ∀ r ∈ Icc t₀ s, φ r ≠ 0) :
    ‖φ t₀‖ * ∫ r in t₀..s, ‖φ r‖⁻¹ ≤ ‖greenSolCLM hT hK ha hbound hadm‖ := by
  refine le_of_shrink_Icc_bound ht₀s
    ((continuous_norm.comp hφ_cont).continuousOn.inv₀ fun r hr ↦ norm_ne_zero_iff.mpr (hne r hr))
    fun δ hδ hδ_lt ↦ ?_
  obtain ⟨hη_cont, hη_nonneg, hy_cont, hy_norm, hint_sub⟩ :=
    cutoff_unit_forcing_props ht₀s hδ hδ_lt hφ_cont.continuousOn hne
  let η_ind : ℝ → ℝ := (Icc t₀ s).indicator fun r ↦ cutoffScalar t₀ s δ r * ‖φ r‖⁻¹
  let y_fun : ℝ → X := (Icc t₀ s).indicator fun r ↦ (cutoffScalar t₀ s δ r * ‖φ r‖⁻¹) • φ r
  let x_fun : ℝ → X := (Iic s).indicator fun t ↦ (-(∫ r in t..s, η_ind r)) • φ t
  have hx_mild : ∀ t u : ℝ, u ≤ t → x_fun t = T t u (x_fun u) + ∫ r in u..t, T t r (y_fun r) := by
    intro t u hut
    by_cases hts : t ≤ s
    · rw [show x_fun t = (-(∫ r in t..s, η_ind r)) • φ t from indicator_of_mem hts _,
        show x_fun u = (-(∫ r in u..s, η_ind r)) • φ u from indicator_of_mem (hut.trans hts) _,
        map_smul, ← hφ_evol t u hut hts,
        integral_cutoff_evol_smul hut (fun r hr _ ↦ (hφ_evol t r hr.2 hts).symm),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hη_cont.intervalIntegrable u t) (hη_cont.intervalIntegrable t s), ← add_smul]
      congr 1; ring
    · have hst : s < t := not_le.mp hts
      rw [show x_fun t = 0 from indicator_of_notMem hts _]
      by_cases hus : u ≤ s
      · rw [show x_fun u = (-(∫ r in u..s, η_ind r)) • φ u from indicator_of_mem hus _,
          map_smul, ← hT.comp_apply (mem_univ t) (mem_univ s) (mem_univ u) hus hst.le,
          ← hφ_evol s u hus le_rfl,
          ← intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_evol_apply hT hK ha hbound hy_cont hut).mono_set
              (uIcc_subset_uIcc_left (by rw [uIcc_of_le hut]; exact ⟨hus, hst.le⟩)))
            (intervalIntegrable_evol_apply hT hK ha hbound hy_cont hst.le),
          integral_cutoff_evol_smul hus (fun r hr _ ↦ by
            rw [← hT.comp_apply (mem_univ t) (mem_univ s) (mem_univ r) hr.2 hst.le,
              ← hφ_evol s r hr.2 le_rfl]),
          integral_cutoff_evol_zero_right hδ hst.le le_rfl, add_zero, ← add_smul,
          neg_add_cancel, zero_smul]
      · rw [show x_fun u = 0 from indicator_of_notMem hus _, map_zero, zero_add,
          integral_cutoff_evol_zero_right hδ hut (not_le.mp hus).le]
  have hx_bound : ∀ t : ℝ, ‖x_fun t‖ ≤ (∫ r in t₀..s, η_ind r) * C := fun t ↦ by
    have hint_nonneg := intervalIntegral.integral_nonneg (μ := volume) ht₀s.le fun r _ ↦ hη_nonneg r
    dsimp only [x_fun]; by_cases ht : t ∈ Iic s
    · rw [indicator_of_mem ht, norm_smul, norm_neg, Real.norm_of_nonneg
        (intervalIntegral.integral_nonneg (μ := volume) ht fun r _ ↦ hη_nonneg r)]
      exact mul_le_mul (integral_cutoff_scalar_mono_left hδ hη_cont hη_nonneg)
        (hφ_bound t ht) (norm_nonneg _) hint_nonneg
    · rw [indicator_of_notMem ht, norm_zero]
      exact mul_nonneg hint_nonneg ((norm_nonneg _).trans (hφ_bound s le_rfl))
  have hxt₀_val : ‖x_fun t₀‖ = (∫ r in t₀..s, η_ind r) * ‖φ t₀‖ := by
    dsimp only [x_fun]; rw [indicator_of_mem (ht₀s.le : t₀ ∈ Iic s), norm_smul, norm_neg,
      Real.norm_of_nonneg (intervalIntegral.integral_nonneg (μ := volume) ht₀s.le
        fun r _ ↦ hη_nonneg r)]
  calc ‖φ t₀‖ * ∫ r in (t₀ + δ)..(s - δ), ‖φ r‖⁻¹ ≤ ‖φ t₀‖ * ∫ r in t₀..s, η_ind r :=
      mul_le_mul_of_nonneg_left hint_sub (norm_nonneg _)
    _ = ‖x_fun t₀‖ := by rw [hxt₀_val, mul_comm]
    _ ≤ ‖greenSolCLM hT hK ha hbound hadm‖ :=
      norm_greenSol_unit_forcing_le hT hK ha hbound hadm hy_cont hy_norm hx_mild hx_bound t₀

end PrivateHelpers

private lemma gronwall_lower_forward {f : ℝ → ℝ} {s t M : ℝ} (hM : 0 < M)
    (hst1 : s + 1 ≤ t) (hf_pos : ∀ r ∈ Icc s t, 0 < f r) (hf_cont : ContinuousOn f (Icc s t))
    (hineq : ∀ u ∈ Ioc s t, f u * ∫ r in s..u, (f r)⁻¹ ≤ M) :
    (∫ r in s..(s + 1), (f r)⁻¹) * Real.exp ((t - (s + 1)) / M) ≤ ∫ r in s..t, (f r)⁻¹ := by
  let g : ℝ → ℝ := (Icc s t).indicator fun r ↦ (f r)⁻¹
  have hg_cont_on : ContinuousOn g (Icc s t) :=
    (hf_cont.inv₀ fun r hr ↦ (hf_pos r hr).ne').congr fun r hr ↦ indicator_of_mem hr _
  let Φ : ℝ → ℝ := fun u ↦ ∫ r in s..u, g r
  have hΦ_eq : ∀ u ∈ Icc s t, Φ u = ∫ r in s..u, (f r)⁻¹ := fun u hu ↦
    intervalIntegral.integral_congr <| by
      rw [uIcc_of_le hu.1]
      exact fun r hr ↦ indicator_of_mem (show r ∈ Icc s t from ⟨hr.1, hr.2.trans hu.2⟩) _
  have hΦ_cont : ContinuousOn Φ (Icc (s + 1) t) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval'
      (μ := volume) (hg_cont_on.intervalIntegrable_of_Icc (by linarith)) (a := s) left_mem_uIcc
    rw [uIcc_of_le (by linarith : s ≤ t)] at h1
    exact h1.mono (Icc_subset_Icc_left (by linarith))
  let h : ℝ → ℝ := fun u ↦ Real.exp (-((u - (s + 1)) / M)) * Φ u
  have hh_mono : MonotoneOn h (Icc (s + 1) t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (s + 1) t)
      ((Real.continuous_exp.comp
        (((continuous_id.sub continuous_const).div_const M).neg)).continuousOn.mul hΦ_cont)
      (f' := fun u ↦ Real.exp (-((u - (s + 1)) / M)) * (g u - Φ u / M))
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      have hu_in : u ∈ Ioo s t := ⟨by linarith [hu.1], hu.2⟩
      have hd0 : HasDerivAt (fun w : ℝ ↦ -((w - (s + 1)) / M)) (-((1 - 0) / M)) u :=
        (((hasDerivAt_id u).sub (hasDerivAt_const u (s + 1))).div_const M).neg
      have hd_exp : HasDerivAt (fun w : ℝ ↦ Real.exp (-((w - (s + 1)) / M)))
          (Real.exp (-((u - (s + 1)) / M)) * (-(1 / M))) u :=
        ((Real.hasDerivAt_exp _).comp u hd0).congr_deriv (by ring)
      have hd_Φ : HasDerivAt Φ (g u) u :=
        intervalIntegral.integral_hasDerivAt_right
          ((hg_cont_on.mono (Icc_subset_Icc_right hu_in.2.le)).intervalIntegrable_of_Icc
            (μ := volume) hu_in.1.le)
          (ContinuousOn.stronglyMeasurableAtFilter_nhdsWithin
            (hg_cont_on.mono Ioo_subset_Icc_self) measurableSet_Ioo u |>.filter_mono
            (le_of_eq (nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds hu_in.1 hu_in.2)).symm))
          ((hg_cont_on u ⟨hu_in.1.le, hu_in.2.le⟩).continuousAt (Icc_mem_nhds hu_in.1 hu_in.2))
      exact ((hd_exp.mul hd_Φ).congr_deriv (by ring)).hasDerivWithinAt
    · rw [interior_Icc] at hu
      have hu_icc : u ∈ Icc s t := ⟨by linarith [hu.1], hu.2.le⟩
      refine mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr ?_)
      rw [hΦ_eq u hu_icc, show g u = (f u)⁻¹ from indicator_of_mem hu_icc _,
        div_le_iff₀ hM, inv_mul_eq_div, le_div_iff₀' (hf_pos u hu_icc)]
      exact hineq u ⟨by linarith [hu.1], hu.2.le⟩
  have hle := hh_mono ⟨le_rfl, hst1⟩ ⟨hst1, le_rfl⟩ hst1
  dsimp only [h] at hle
  rw [sub_self, zero_div, neg_zero, Real.exp_zero, one_mul,
    hΦ_eq (s + 1) ⟨by linarith, hst1⟩, hΦ_eq t ⟨by linarith, le_rfl⟩] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos ((t - (s + 1)) / M)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_comm] at hmul

private lemma decay_of_gronwall_forward {f : ℝ → ℝ} {s t B M : ℝ} (hB : 0 < B) (hM : 1 ≤ M)
    (hst : s ≤ t) (hf_pos : ∀ r ∈ Icc s t, 0 < f r) (hf_cont : ContinuousOn f (Icc s t))
    (hf_short : ∀ r ∈ Icc s (min t (s + 1)), f r ≤ B)
    (hineq : ∀ u ∈ Ioc s t, f u * ∫ r in s..u, (f r)⁻¹ ≤ M) :
    f t ≤ M * B * Real.exp (M⁻¹) * Real.exp (-M⁻¹ * (t - s)) := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  by_cases hst1 : s + 1 ≤ t
  · have hsub1 : Icc s (s + 1) ⊆ Icc s t := Icc_subset_Icc_right hst1
    have hinv_ge : B⁻¹ ≤ ∫ r in s..(s + 1), (f r)⁻¹ := by
      rw [← (by rw [intervalIntegral.integral_const]; simp : ∫ _ in s..(s + 1), B⁻¹ = B⁻¹)]
      exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (((hf_cont.mono hsub1).inv₀ fun r hr ↦ (hf_pos r (hsub1 hr)).ne').intervalIntegrable_of_Icc
          (μ := volume) (by linarith))
        fun r hr ↦ inv_anti₀ (hf_pos r (hsub1 hr))
          (hf_short r ⟨hr.1, le_min (hr.2.trans hst1) hr.2⟩)
    have hprod : f t * (B⁻¹ * Real.exp ((t - (s + 1)) / M)) ≤ M :=
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hinv_ge (Real.exp_nonneg _)).trans
        (gronwall_lower_forward hM0 hst1 hf_pos hf_cont hineq)) (hf_pos t ⟨hst, le_rfl⟩).le).trans
        (hineq t ⟨by linarith, le_rfl⟩)
    rw [← le_div_iff₀ (mul_pos (inv_pos.mpr hB) (Real.exp_pos _))] at hprod
    refine hprod.trans_eq ?_
    have hexp : (Real.exp ((t - (s + 1)) / M))⁻¹ = Real.exp (M⁻¹) * Real.exp (-M⁻¹ * (t - s)) := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; field_simp [hM0.ne']; ring
    rw [div_eq_mul_inv, mul_inv, inv_inv, hexp]; ring
  · push Not at hst1
    have hft : f t ≤ B := hf_short t ⟨hst, le_min le_rfl hst1.le⟩
    have hexp_ge : 1 ≤ Real.exp (M⁻¹) * Real.exp (-M⁻¹ * (t - s)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by
        linarith [mul_le_mul_of_nonneg_left (show t - s ≤ 1 by linarith) (inv_nonneg.mpr hM0.le)])
    calc f t ≤ 1 * B * 1 := by linarith
      _ ≤ M * B * (Real.exp (M⁻¹) * Real.exp (-M⁻¹ * (t - s))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hM hB.le) hexp_ge zero_le_one
          (mul_nonneg hM0.le hB.le)
      _ = M * B * Real.exp (M⁻¹) * Real.exp (-M⁻¹ * (t - s)) := by ring

private lemma decay_of_gronwall_backward {f : ℝ → ℝ} {t s B M : ℝ} (hB : 0 < B) (hM : 1 ≤ M)
    (hts : t ≤ s) (hf_pos : ∀ r ∈ Icc t s, 0 < f r) (hf_cont : ContinuousOn f (Icc t s))
    (hf_short : ∀ r ∈ Icc (max t (s - 1)) s, f r ≤ B)
    (hineq : ∀ u ∈ Ico t s, f u * ∫ r in u..s, (f r)⁻¹ ≤ M) :
    f t ≤ M * B * Real.exp (M⁻¹) * Real.exp (-M⁻¹ * (s - t)) := by
  let f_rev : ℝ → ℝ := fun u ↦ f (s - u)
  have hsub_int : ∀ u : ℝ, ∫ r in (0 : ℝ)..u, (f_rev r)⁻¹ = ∫ r in (s - u)..s, (f r)⁻¹ := fun u ↦ by
    simpa only [sub_zero] using
      intervalIntegral.integral_comp_sub_left (fun w ↦ (f w)⁻¹) s (a := 0) (b := u)
  simpa only [f_rev, sub_sub_cancel, sub_zero] using decay_of_gronwall_forward (f := f_rev) (s := 0)
    (t := s - t) hB hM (sub_nonneg.mpr hts)
    (fun r ⟨hr1, hr2⟩ ↦ hf_pos (s - r) ⟨by linarith, by linarith⟩)
    (hf_cont.comp (continuous_const.sub continuous_id).continuousOn
      fun r ⟨hr1, hr2⟩ ↦ ⟨by linarith, by linarith⟩)
    (fun r ⟨hr1, hr2⟩ ↦ hf_short (s - r)
      ⟨max_le (by linarith [hr2.trans (min_le_left _ _)])
        (by linarith [hr2.trans (min_le_right _ _)]), by linarith⟩)
    (fun u ⟨hu1, hu2⟩ ↦ by rw [hsub_int u]; exact hineq (s - u) ⟨by linarith, by linarith⟩)

/-- If a whole-line evolution family $T$ with exponential growth bound is admissible on
$C_b(\mathbb{R}, X)$, then $T$ admits a uniform exponential dichotomy on $\mathbb{R}$. -/
theorem IsAdmissibleOnBCF.hasUniformContMuDichotomyOn_univ_exp {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {K a : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s)))
    (hadm : IsAdmissibleOnBCF T) :
    HasUniformContMuDichotomyOn univ T Real.exp := by
  let Γ := greenSolCLM hT hK.le ha.le hbound hadm
  let P := admissProj hT hK.le ha.le hbound hadm
  let M : ℝ := max ‖Γ‖ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  have hΓM : ‖Γ‖ ≤ M := le_max_left _ _
  let Cp : ℝ := 1 + M * (2 * K * Real.exp a)
  let N_fwd : ℝ := M * K * Real.exp a * Real.exp (M⁻¹) * Cp
  let N_bwd : ℝ := M * (2 * M * K * Real.exp a) * Real.exp (M⁻¹) * (1 + Cp)
  let N : ℝ := max 1 (max N_fwd N_bwd)
  have hN0 : 0 ≤ N := zero_le_one.trans (le_max_left _ _)
  have hP_le : ∀ s v, ‖P s v‖ ≤ Cp * ‖v‖ := fun s v ↦
    (ContinuousLinearMap.le_opNorm (P s) v).trans <|
      (mul_le_mul_of_nonneg_right (opNorm_admissProj_le hT hK.le ha.le hbound hadm s)
        (norm_nonneg v)).trans <|
        mul_le_mul_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_right hΓM (by positivity)) 1) (norm_nonneg v)
  refine ⟨M⁻¹, N, P, inv_pos.mpr hM0, le_rfl, le_max_left _ _,
    fun t _ ↦ isIdempotentElem_admissProj hT hK.le ha.le hbound hadm t,
    fun t _ s _ hst ↦ evol_comp_admissProj hT hK.le ha.le hbound hadm hst,
    fun t _ s _ hst ↦ restrictsToKerEquiv_admissProj hT hK.le ha.le hbound hadm hst,
    fun t _ s _ hst ↦ ?_, fun t _ s _ hts ↦ ?_⟩
  · rw [Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul, mul_comm (t - s) (-M⁻¹)]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hN0 (Real.exp_nonneg _)) fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply]; set w := P s v
    by_cases hzero : ∃ r ∈ Icc s t, T r s w = 0
    · obtain ⟨r, ⟨hsr, hrt⟩, hr0⟩ := hzero
      rw [← hT.comp_apply (mem_univ t) (mem_univ r) (mem_univ s) hsr hrt, hr0, map_zero, norm_zero]
      positivity
    · push Not at hzero
      have hc_f : ContinuousOn (fun r ↦ ‖T r s w‖) (Icc s t) := by
        have hc := hT.continuousOn (mem_univ s) w
        rw [univ_inter] at hc; exact continuous_norm.comp_continuousOn (hc.mono Icc_subset_Ici_self)
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun hw0 ↦
        hzero s ⟨le_rfl, hst⟩ (by rw [hw0, map_zero])
      have hdec := decay_of_gronwall_forward (B := K * Real.exp a * ‖w‖)
        (mul_pos (mul_pos hK (Real.exp_pos a)) hw_pos) hM1 hst
        (fun r hr ↦ norm_pos_iff.mpr (hzero r hr)) hc_f
        (fun r ⟨hsr, hr_min⟩ ↦ by
          refine (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right ((hbound r s hsr).trans ?_) (norm_nonneg w))
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK.le
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (show r - s ≤ 1 by linarith [hr_min.trans (min_le_right t (s + 1))]) ha.le)
        (fun u ⟨hsu, hut⟩ ↦ (stable_integral_inv_mul_le hT hK.le ha.le hbound hadm hsu
          (admissProj_mem_stable hT hK.le ha.le hbound hadm s v)
          fun r hr ↦ hzero r ⟨hr.1, hr.2.trans hut⟩).trans hΓM)
      calc ‖T t s w‖ ≤ M * (K * Real.exp a * ‖w‖) * Real.exp (M⁻¹) * Real.exp (-M⁻¹ * (t - s)) :=
            hdec
        _ ≤ M * (K * Real.exp a * (Cp * ‖v‖)) * Real.exp (M⁻¹) * Real.exp (-M⁻¹ * (t - s)) := by
          have := hP_le s v; gcongr
        _ = N_fwd * Real.exp (-M⁻¹ * (t - s)) * ‖v‖ := by dsimp only [N_fwd]; ring
        _ ≤ N * Real.exp (-M⁻¹ * (t - s)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_nonneg _)) (norm_nonneg v)
  · rw [Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul, mul_comm (s - t) (-M⁻¹)]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hN0 (Real.exp_nonneg _)) fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply]; set u := (ContinuousLinearMap.id ℝ X - P s) v
    have hu_ker : P s u = 0 := by
      have hidem : P s (P s v) = P s v := DFunLike.congr_fun
        (isIdempotentElem_admissProj hT hK.le ha.le hbound hadm s) v
      change P s (v - P s v) = 0; rw [map_sub, hidem, sub_self]
    have hu_sub : (ContinuousLinearMap.id ℝ X - P s) u = u := by simp [sub_apply, hu_ker]
    have hu_norm : ‖u‖ ≤ (1 + Cp) * ‖v‖ := by
      calc ‖u‖ = ‖v - P s v‖ := rfl
        _ ≤ ‖v‖ + ‖P s v‖ := norm_sub_le _ _
        _ ≤ ‖v‖ + Cp * ‖v‖ := add_le_add_right (hP_le s v) _
        _ = (1 + Cp) * ‖v‖ := by ring
    let φ : ℝ → X := fun r ↦ -greenSolFun hadm (tentForcingBCF hT hK.le ha.le hbound s u) r
    have hφ_props := (sub_admissProj_mem_unstable hT hK.le ha.le hbound hadm s u).2
    have hφs : φ s = u := by
      rw [← hu_sub, sub_apply, ContinuousLinearMap.id_apply, admissProj_apply]; dsimp only [φ]; abel
    have hφ_evol : ∀ w r : ℝ, r ≤ w → w ≤ s → φ w = T w r (φ r) := (hφ_props s le_rfl).2
    have hφ_bound : ∀ r ≤ s, ‖φ r‖ ≤ 2 * M * K * Real.exp a * ‖u‖ := fun r hr ↦
      (hφ_props r hr).1.trans <| (mul_le_mul_of_nonneg_right hΓM (by positivity)).trans_eq (by ring)
    have hcb_eq : contEvolBack T P t s u = φ t :=
      (eq_contEvolBack_of_mem_ker (isIdempotentElem_admissProj hT hK.le ha.le hbound hadm s)
        (restrictsToKerEquiv_admissProj hT hK.le ha.le hbound hadm hts)
        ((admissProj_eq_zero_iff hT hK.le ha.le hbound hadm t (φ t)).mpr
          ⟨φ, 2 * M * K * Real.exp a * ‖u‖, rfl, fun r hrt ↦ hφ_bound r (hrt.trans hts),
            fun w r hrw hwt ↦ hφ_evol w r hrw (hwt.trans hts)⟩)
        (by rw [← hφ_evol s t hts le_rfl, hφs, hu_sub])).symm
    rw [hcb_eq]
    by_cases hu0 : u = 0
    · rw [← hcb_eq, hu0, map_zero, norm_zero]; positivity
    · have hne : ∀ r ∈ Icc t s, φ r ≠ 0 := fun r ⟨_, hrs⟩ hr0 ↦ hu0 <| by
        rw [← hφs, hφ_evol s r hrs le_rfl, hr0, map_zero]
      have hφ_cont : Continuous φ := (greenSolFun hadm _).continuous.neg
      have hdec := decay_of_gronwall_backward (B := 2 * M * K * Real.exp a * ‖u‖) (by positivity)
        hM1 hts (fun r hr ↦ norm_pos_iff.mpr (hne r hr))
        (continuous_norm.comp hφ_cont).continuousOn (fun r ⟨_, hrs⟩ ↦ hφ_bound r hrs)
        (fun w ⟨htw, hws⟩ ↦ (unstable_integral_inv_mul_le hT hK.le ha.le hbound hadm hws hφ_cont
          hφ_bound hφ_evol fun r hr ↦ hne r ⟨htw.trans hr.1, hr.2⟩).trans hΓM)
      calc ‖φ t‖ ≤ M * (2 * M * K * Real.exp a * ‖u‖) * Real.exp (M⁻¹) *
            Real.exp (-M⁻¹ * (s - t)) := hdec
        _ ≤ M * (2 * M * K * Real.exp a * ((1 + Cp) * ‖v‖)) * Real.exp (M⁻¹) *
            Real.exp (-M⁻¹ * (s - t)) := by gcongr
        _ = N_bwd * Real.exp (-M⁻¹ * (s - t)) * ‖v‖ := by dsimp only [N_bwd]; ring
        _ ≤ N * Real.exp (-M⁻¹ * (s - t)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_nonneg _)) (norm_nonneg v)

/-- Equivalence between uniform exponential dichotomy on $\mathbb{R}$ and admissibility on
$C_b(\mathbb{R}, X)$ for whole-line evolution families with exponential growth bounds on a Banach
space $X$. -/
theorem hasUniformContMuDichotomyOn_univ_exp_iff_isAdmissibleOnBCF {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {K a : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * Real.exp (a * (t - s))) :
    HasUniformContMuDichotomyOn univ T Real.exp ↔ IsAdmissibleOnBCF T :=
  ⟨HasUniformContMuDichotomyOn.isAdmissibleOnBCF hT hK ha hbound,
    IsAdmissibleOnBCF.hasUniformContMuDichotomyOn_univ_exp hT hK ha hbound⟩

end AdmissibilityImpliesDichotomy

/-! ### 2. Weighted $\mu$-admissibility and generalized time-rescaling equivalence -/

section WeightedMuAdmissibility

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Weighted $\mu$-admissibility on $C_b(\mathbb{R}, X)$: for every $y : \mathbb{R} \to_b X$,
there exists a unique $x : \mathbb{R} \to_b X$ satisfying
$x(t) = T(t, s) x(s) + \int_s^t \frac{\mu'(r)}{\mu(r)} T(t, r) y(r)\,\mathrm{d}r$ for all
$s \le t$ in $\mathbb{R}$. -/
def IsMuAdmissibleOnBCF (T : ℝ → ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) : Prop :=
  ∀ y : ℝ →ᵇ X, ∃! x : ℝ →ᵇ X,
    ∀ t s : ℝ, s ≤ t → x t = T t s (x s) + ∫ r in s..t, (deriv μ r / μ r) • T t r (y r)

lemma isMuAdmissibleOnBCF_def (T : ℝ → ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) :
    IsMuAdmissibleOnBCF T μ = ∀ y : ℝ →ᵇ X, ∃! x : ℝ →ᵇ X,
      ∀ t s : ℝ, s ≤ t → x t = T t s (x s) + ∫ r in s..t, (deriv μ r / μ r) • T t r (y r) := rfl

@[simp, grind =]
lemma isMuAdmissibleOnBCF_iff {T : ℝ → ℝ → X →L[ℝ] X} {μ : ℝ → ℝ} :
    IsMuAdmissibleOnBCF T μ ↔ ∀ y : ℝ →ᵇ X, ∃! x : ℝ →ᵇ X,
      ∀ t s : ℝ, s ≤ t → x t = T t s (x s) + ∫ r in s..t, (deriv μ r / μ r) • T t r (y r) := Iff.rfl

/-- For $\mu(t) = e^t$, weighted $\mu$-admissibility coincides with `IsAdmissibleOnBCF`. -/
theorem isMuAdmissibleOnBCF_exp_iff {T : ℝ → ℝ → X →L[ℝ] X} :
    IsMuAdmissibleOnBCF T Real.exp ↔ IsAdmissibleOnBCF T := by
  simp [isMuAdmissibleOnBCF_iff, isAdmissibleOnBCF_iff, isMildWholeLineSol_iff, Real.deriv_exp]

private lemma integral_rescaled_mu_eq {T : ℝ → ℝ → X →L[ℝ] X} {μ : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hc1 : ContDiff ℝ 1 μ) (hpos : ∀ t, 0 < deriv μ t)
    (y : ℝ →ᵇ X) {σ τ : ℝ} :
    ∫ z in σ..τ, rescaledWholeLineEvol T μ Real.exp τ z (y z) =
      ∫ r in wholeLineTimeChangeFromExp μ σ..wholeLineTimeChangeFromExp μ τ,
        (deriv μ r / μ r) • T (wholeLineTimeChangeFromExp μ τ) r (y (Real.log (μ r))) := by
  set φ := wholeLineTimeChangeFromExp μ
  rw [← intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (f := φ) (f' := fun z ↦ Real.exp z / deriv μ (φ z))
    (g := fun r ↦ (deriv μ r / μ r) • T (φ τ) r (y (Real.log (μ r)))) (a := σ) (b := τ)
    (continuous_wholeLineTimeChangeFromExp hμ).continuousOn
    (fun z _ ↦ hasDerivAt_wholeLineTimeChangeFromExp hμ (hc1.differentiable (by decide)) hpos z)
    (fun z _ ↦ div_nonneg (Real.exp_pos z).le (hpos (φ z)).le)]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  dsimp only [Function.comp_apply]; rw [apply_wholeLineTimeChangeFromExp hμ z, Real.log_exp,
    smul_smul, rescaledWholeLineEvol_apply, ← wholeLineTimeChangeFromExp_apply,
    ← wholeLineTimeChangeFromExp_apply, show Real.exp z / deriv μ (φ z) *
      (deriv μ (φ z) / Real.exp z) = 1 by field_simp [(Real.exp_pos z).ne', (hpos (φ z)).ne'],
    one_smul]

/-- Time-rescaling equivalence for weighted admissibility: for any $C^1$ whole-line growth rate
$\mu$ with $\mu' > 0$, $T$ is $\mu$-admissible on $C_b(\mathbb{R}, X)$ if and only if
$T^{\mu, \exp}$ is admissible on $C_b(\mathbb{R}, X)$. -/
theorem isMuAdmissibleOnBCF_iff_isAdmissibleOnBCF_rescaled {T : ℝ → ℝ → X →L[ℝ] X}
    {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) (hc1 : ContDiff ℝ 1 μ)
    (hpos : ∀ t, 0 < deriv μ t) :
    IsMuAdmissibleOnBCF T μ ↔ IsAdmissibleOnBCF (rescaledWholeLineEvol T μ Real.exp) := by
  let φ : C(ℝ, ℝ) := ⟨wholeLineTimeChangeFromExp μ, continuous_wholeLineTimeChangeFromExp hμ⟩
  let ψ : C(ℝ, ℝ) := ⟨fun t ↦ Real.log (μ t), Continuous.log hμ.continuous fun t ↦ (hμ.pos t).ne'⟩
  have hφψ : ∀ f : ℝ →ᵇ X, (f.compContinuous φ).compContinuous ψ = f := fun f ↦ by
    ext t; exact congrArg f (wholeLineTimeChangeFromExp_log_apply hμ t)
  have hψφ : ∀ f : ℝ →ᵇ X, (f.compContinuous ψ).compContinuous φ = f := fun f ↦ by
    ext z; exact congrArg f (log_apply_wholeLineTimeChangeFromExp hμ z)
  have hsol_iff : ∀ (y x : ℝ →ᵇ X),
      IsMildWholeLineSol (rescaledWholeLineEvol T μ Real.exp) y x ↔
        ∀ t s : ℝ, s ≤ t → x.compContinuous ψ t = T t s (x.compContinuous ψ s) +
          ∫ r in s..t, (deriv μ r / μ r) • T t r (y.compContinuous ψ r) := fun y x ↦ by
    rw [isMildWholeLineSol_iff]; constructor
    · intro hx t s hst
      have heq := hx (ψ t) (ψ s) (Real.log_le_log (hμ.pos s) (hμ.strictMono.monotone hst))
      rw [rescaledWholeLineEvol_def, ← wholeLineTimeChangeFromExp_apply,
        ← wholeLineTimeChangeFromExp_apply, integral_rescaled_mu_eq hμ hc1 hpos y] at heq
      simpa only [compContinuous_apply, ψ, ContinuousMap.coe_mk,
        wholeLineTimeChangeFromExp_log_apply hμ] using heq
    · intro hx τ σ hστ
      have heq := hx (φ τ) (φ σ) ((strictMono_wholeLineTimeChangeFromExp hμ).monotone hστ)
      simp only [compContinuous_apply, φ, ψ, ContinuousMap.coe_mk,
        log_apply_wholeLineTimeChangeFromExp hμ] at heq
      rw [heq, rescaledWholeLineEvol_def, ← wholeLineTimeChangeFromExp_apply,
        ← wholeLineTimeChangeFromExp_apply, integral_rescaled_mu_eq hμ hc1 hpos y]
  constructor
  · intro hadm y
    obtain ⟨x_bar, hx_bar, hx_bar_uniq⟩ := isMuAdmissibleOnBCF_iff.mp hadm (y.compContinuous ψ)
    exact ⟨x_bar.compContinuous φ, (hsol_iff y _).mpr (by simpa only [hφψ] using hx_bar),
      fun x hx ↦ by rw [← hψφ x, hx_bar_uniq (x.compContinuous ψ) ((hsol_iff y x).mp hx)]⟩
  · intro hadm y
    obtain ⟨x, hx, hx_uniq⟩ := isAdmissibleOnBCF_iff.mp hadm (y.compContinuous φ)
    exact ⟨x.compContinuous ψ, by simpa only [hφψ] using (hsol_iff (y.compContinuous φ) x).mp hx,
      fun x_bar hx_bar ↦ by
        rw [← hφψ x_bar, hx_uniq (x_bar.compContinuous φ)
          ((hsol_iff _ _).mpr (by rw [hφψ, hφψ]; exact hx_bar))]⟩

/-- Weighted $\mu$-admissibility characterization of uniform $\mu$-dichotomies on $\mathbb{R}$:
for a whole-line evolution family $T$ satisfying $\|T(t, s)\| \le K (\mu(t) / \mu(s))^a$ for
$t \ge s$, $T$ admits a uniform $\mu$-dichotomy on $\mathbb{R}$ if and only if $T$ is
$\mu$-admissible on $C_b(\mathbb{R}, X)$. -/
theorem hasUniformContMuDichotomyOn_univ_iff_isMuAdmissibleOnBCF [CompleteSpace X]
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : IsWholeLineEvolutionFamily T) {μ : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hc1 : ContDiff ℝ 1 μ) (hpos : ∀ t, 0 < deriv μ t)
    {K a : ℝ} (hK : 0 < K) (ha : 0 < a)
    (hbound : ∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ K * (μ t / μ s) ^ a) :
    HasUniformContMuDichotomyOn univ T μ ↔ IsMuAdmissibleOnBCF T μ := by
  have hres_bound : ∀ t s : ℝ, s ≤ t →
      ‖rescaledWholeLineEvol T μ Real.exp t s‖ ≤ K * Real.exp (a * (t - s)) := fun t s hst ↦ by
    rw [rescaledWholeLineEvol_def, ← wholeLineTimeChangeFromExp_apply,
      ← wholeLineTimeChangeFromExp_apply]
    simpa only [apply_wholeLineTimeChangeFromExp hμ, ← Real.exp_sub, ← Real.exp_mul,
      mul_comm (t - s) a] using hbound _ _ ((strictMono_wholeLineTimeChangeFromExp hμ).monotone hst)
  rw [hasUniformContMuDichotomyOn_univ_iff_rescaled hμ isWholeLineGrowthRate_exp,
    hasUniformContMuDichotomyOn_univ_exp_iff_isAdmissibleOnBCF
      (hT.rescaled hμ isWholeLineGrowthRate_exp) hK ha hres_bound,
    ← isMuAdmissibleOnBCF_iff_isAdmissibleOnBCF_rescaled hμ hc1 hpos]

end WeightedMuAdmissibility

/-! ### 3. Non-vacuity witnesses for `IsMuAdmissibleOnBCF` -/

section NonVacuityWitnesses

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Positive witness: `expContractionEvol` is $\exp$-admissible on $C_b(\mathbb{R}, X)$. -/
theorem isMuAdmissibleOnBCF_expContractionEvol_exp [CompleteSpace X] :
    IsMuAdmissibleOnBCF (expContractionEvol (X := X)) Real.exp :=
  isMuAdmissibleOnBCF_exp_iff.mpr isAdmissibleOnBCF_expContractionEvol

/-- Negative `[Nontrivial]` witness: on any nontrivial Banach space $X$, the identity evolution
family is not $\exp$-admissible on $C_b(\mathbb{R}, X)$. -/
theorem not_isMuAdmissibleOnBCF_id_exp [CompleteSpace X] [Nontrivial X] :
    ¬ IsMuAdmissibleOnBCF (fun _ _ ↦ ContinuousLinearMap.id ℝ X) Real.exp :=
  fun h ↦ not_isAdmissibleOnBCF_id (isMuAdmissibleOnBCF_exp_iff.mp h)

/-- Positive `[Nontrivial]` existential witness for `IsMuAdmissibleOnBCF`. -/
theorem exists_nontrivial_isMuAdmissibleOnBCF :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : Nontrivial E) (T : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ),
      IsWholeLineEvolutionFamily T ∧ IsWholeLineGrowthRate μ ∧ IsMuAdmissibleOnBCF T μ :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, expContractionEvol, Real.exp,
    isWholeLineEvolutionFamily_expContractionEvol, isWholeLineGrowthRate_exp,
    isMuAdmissibleOnBCF_expContractionEvol_exp⟩

/-- Negative `[Nontrivial]` existential witness separating `IsMuAdmissibleOnBCF` from whole-line
evolution families with $\mu$-growth bounds. -/
theorem exists_nontrivial_not_isMuAdmissibleOnBCF :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (_ : Nontrivial E) (T : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ),
      IsWholeLineEvolutionFamily T ∧ IsWholeLineGrowthRate μ ∧
        (∀ t s : ℝ, s ≤ t → ‖T t s‖ ≤ 1 * (μ t / μ s) ^ (1 : ℝ)) ∧ ¬ IsMuAdmissibleOnBCF T μ :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ, Real.exp,
    ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ continuousOn_const⟩,
    isWholeLineGrowthRate_exp, fun t s hst ↦ by
      rw [one_mul, Real.rpow_one, ← Real.exp_sub]
      exact ContinuousLinearMap.norm_id_le.trans (Real.one_le_exp (sub_nonneg.mpr hst)),
    not_isMuAdmissibleOnBCF_id_exp⟩

end NonVacuityWitnesses

end Dynamics
