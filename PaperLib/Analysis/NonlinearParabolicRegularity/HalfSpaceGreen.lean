module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HalfSpaceResolvent

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Half-Space Conormal / Neumann Green's Integration by Parts

Proves the conormal Green's integration-by-parts identity
`∫_H ⟪A (∇ u), ∇ ψ⟫ = - ∫_H tr(A D² u) * ψ` on `H = {x ∈ ℝ^N | x₀ > 0}`
for all test functions `ψ ∈ 𝓓(ℝ^N, ℝ)` and any reflection-invariant `u ∈ W^{2,p}(ℝ^N)`
(`1 ≤ p < ∞`) and symmetric `A` commuting with `lsuRefl0`, via the smooth even lift
`ψ_ε(x) = ψ(√(x₀² + ε²), x')` and dominated convergence as `ε → 0⁺`.

Specializes this identity to every time slice of `halfSpaceResolventSp`.
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set TauCeti Real TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal InnerProductSpace Topology

namespace TauCeti.PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

section HalfSpaceGreenIBP

private def liftEps {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) (x : Euc N) : Euc N :=
  x + (√(x ⟨0, hN⟩ ^ 2 + ε ^ 2) - x ⟨0, hN⟩) • e0Vec N hN

private lemma liftEps_reflect0 {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) (x : Euc N) :
    liftEps hN ε (lsuRefl0 N hN x) = liftEps hN ε x := by
  rw [liftEps, liftEps, reflect0_apply_zero, reflect0_apply, neg_sq, sub_neg_eq_add,
    add_smul, sub_smul, mul_smul]
  module

private lemma norm_sq_liftEps {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) (x : Euc N) :
    ‖liftEps hN ε x‖ ^ 2 = ‖x‖ ^ 2 + ε ^ 2 := by
  dsimp only [liftEps]
  have hsq_nn : 0 ≤ x ⟨0, hN⟩ ^ 2 + ε ^ 2 := by positivity
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_add_left,
    inner_add_right, inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq (e0Vec N hN), norm_e0Vec,
    real_inner_comm x (e0Vec N hN), inner_e0Vec]
  have hsqrt : √(x ⟨0, hN⟩ ^ 2 + ε ^ 2) * √(x ⟨0, hN⟩ ^ 2 + ε ^ 2) =
      x ⟨0, hN⟩ ^ 2 + ε ^ 2 := Real.mul_self_sqrt hsq_nn
  nlinarith

private lemma norm_le_norm_liftEps {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) (x : Euc N) :
    ‖x‖ ≤ ‖liftEps hN ε x‖ := by
  have h := norm_sq_liftEps hN ε x
  nlinarith [sq_nonneg ε, norm_nonneg x, norm_nonneg (liftEps hN ε x)]

private lemma contDiff_liftEps {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : ε ≠ 0) :
    ContDiff ℝ ∞ (liftEps hN ε) := by
  unfold liftEps
  have hproj : ContDiff ℝ ∞ (fun x : Euc N => x ⟨0, hN⟩) :=
    (EuclideanSpace.proj (⟨0, hN⟩ : Fin N) : Euc N →L[ℝ] ℝ).contDiff
  have hrad : ContDiff ℝ ∞ (fun x : Euc N => √(x ⟨0, hN⟩ ^ 2 + ε ^ 2)) :=
    ((hproj.pow 2).add contDiff_const).sqrt fun x => by positivity
  exact contDiff_id.add ((hrad.sub hproj).smul contDiff_const)

private def liftEpsDeriv {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) (x : Euc N) : Euc N →L[ℝ] Euc N :=
  ContinuousLinearMap.id ℝ (Euc N) +
    ((x ⟨0, hN⟩ / √(x ⟨0, hN⟩ ^ 2 + ε ^ 2) - 1) •
      (EuclideanSpace.proj (⟨0, hN⟩ : Fin N))).smulRight (e0Vec N hN)

private lemma hasFDerivAt_liftEps {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : ε ≠ 0) (x : Euc N) :
    HasFDerivAt (liftEps hN ε) (liftEpsDeriv hN ε x) x := by
  let p0 : Euc N →L[ℝ] ℝ := EuclideanSpace.proj (⟨0, hN⟩ : Fin N)
  have hproj : HasFDerivAt (fun y : Euc N => y ⟨0, hN⟩) p0 x := p0.hasFDerivAt
  have hsq : HasFDerivAt (fun y : Euc N => y ⟨0, hN⟩ ^ 2 + ε ^ 2)
      ((2 * x ⟨0, hN⟩) • p0) x := by
    have h1 := (hproj.pow 2).add_const (ε ^ 2)
    have hcoeff : ((2 : ℕ) • x ⟨0, hN⟩ ^ (2 - 1)) • p0 = (2 * x ⟨0, hN⟩) • p0 := by
      simp only [Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
    rwa [hcoeff] at h1
  have hpos : 0 < x ⟨0, hN⟩ ^ 2 + ε ^ 2 := by positivity
  have hsqrt : HasFDerivAt (fun y : Euc N => √(y ⟨0, hN⟩ ^ 2 + ε ^ 2))
      ((x ⟨0, hN⟩ / √(x ⟨0, hN⟩ ^ 2 + ε ^ 2)) • p0) x := by
    have h1 := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x hsq
    have hclm : (1 / (2 * √(x ⟨0, hN⟩ ^ 2 + ε ^ 2))) • ((2 * x ⟨0, hN⟩) • p0) =
        (x ⟨0, hN⟩ / √(x ⟨0, hN⟩ ^ 2 + ε ^ 2)) • p0 := by
      rw [smul_smul]
      congr 1
      field_simp
    exact hclm ▸ h1
  have hsub : HasFDerivAt (fun y : Euc N => √(y ⟨0, hN⟩ ^ 2 + ε ^ 2) - y ⟨0, hN⟩)
      ((x ⟨0, hN⟩ / √(x ⟨0, hN⟩ ^ 2 + ε ^ 2) - 1) • p0) x := by
    have h1 := hsqrt.sub hproj
    have hclm : (x ⟨0, hN⟩ / √(x ⟨0, hN⟩ ^ 2 + ε ^ 2)) • p0 - p0 =
        (x ⟨0, hN⟩ / √(x ⟨0, hN⟩ ^ 2 + ε ^ 2) - 1) • p0 := by
      rw [sub_smul, one_smul]
    exact hclm ▸ h1
  exact (hasFDerivAt_id x).add (hsub.smul_const (e0Vec N hN))

private lemma liftEpsDeriv_isSymmetric {N : ℕ} (hN : 1 ≤ N) (ε : ℝ) (x v w : Euc N) :
    ⟪liftEpsDeriv hN ε x v, w⟫_ℝ = ⟪v, liftEpsDeriv hN ε x w⟫_ℝ := by
  simp only [liftEpsDeriv, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    EuclideanSpace.proj, PiLp.proj_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm w (e0Vec N hN), inner_e0Vec, inner_e0Vec]
  ring

private lemma norm_liftEpsDeriv_le {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : ε ≠ 0)
    (x v : Euc N) : ‖liftEpsDeriv hN ε x v‖ ≤ ‖v‖ := by
  let α : ℝ := x ⟨0, hN⟩ / √(x ⟨0, hN⟩ ^ 2 + ε ^ 2)
  have hα : α ^ 2 ≤ 1 := by
    dsimp only [α]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    exact (div_le_one (by positivity)).2 (by linarith [sq_nonneg ε])
  have hsq : ‖liftEpsDeriv hN ε x v‖ ^ 2 = ‖v‖ ^ 2 + (α ^ 2 - 1) * v ⟨0, hN⟩ ^ 2 := by
    dsimp only [liftEpsDeriv, α]
    simp only [add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      EuclideanSpace.proj, PiLp.proj_apply]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_add_left,
      inner_add_right, inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq (e0Vec N hN), norm_e0Vec,
      real_inner_comm v (e0Vec N hN), inner_e0Vec]
    ring
  have hle : ‖liftEpsDeriv hN ε x v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (v ⟨0, hN⟩)]
  nlinarith [norm_nonneg (liftEpsDeriv hN ε x v), norm_nonneg v]

private lemma gradient_comp_liftEps {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : ε ≠ 0)
    (ψ : 𝓓((⊤ : Opens (Euc N)), ℝ)) (x : Euc N) :
    gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y)) x =
      liftEpsDeriv hN ε x (gradient (ψ : Euc N → ℝ) (liftEps hN ε x)) := by
  have hfd : HasFDerivAt (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y))
      ((fderiv ℝ (ψ : Euc N → ℝ) (liftEps hN ε x)).comp (liftEpsDeriv hN ε x)) x :=
    (ψ.contDiff.differentiable (by simp) _).hasFDerivAt.comp x (hasFDerivAt_liftEps hN hε x)
  refine ext_inner_right ℝ fun v => ?_
  rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, hfd.fderiv,
    ContinuousLinearMap.comp_apply, ← toDual_gradient, InnerProductSpace.toDual_apply_apply,
    liftEpsDeriv_isSymmetric]

private lemma testFunction_comp_liftEps {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : ε ≠ 0)
    (ψ : 𝓓((⊤ : Opens (Euc N)), ℝ)) :
    ∃ ψε : 𝓓((⊤ : Opens (Euc N)), ℝ),
      (ψε : Euc N → ℝ) = fun x => (ψ : Euc N → ℝ) (liftEps hN ε x) := by
  obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isBounded.subset_closedBall (0 : Euc N)
  have hsupp :
      tsupport (fun x => (ψ : Euc N → ℝ) (liftEps hN ε x)) ⊆ closedBall (0 : Euc N) R := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    have hmem : liftEps hN ε x ∈ closedBall (0 : Euc N) R :=
      hR (subset_tsupport _ hx)
    simp only [mem_closedBall, dist_zero_right] at hmem ⊢
    exact (norm_le_norm_liftEps hN ε x).trans hmem
  exact ⟨⟨fun x => (ψ : Euc N → ℝ) (liftEps hN ε x),
    ψ.contDiff.comp (contDiff_liftEps hN hε),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      (subset_closure.trans hsupp),
    by simp⟩, rfl⟩

private lemma integral_even_eq_two_mul_halfSpace {N : ℕ} (hN : 1 ≤ N) {F : Euc N → ℝ}
    (hFint : Integrable F volume)
    (hFeven : ∀ᵐ x ∂volume, F (lsuRefl0 N hN x) = F x) :
    ∫ x, F x = 2 * ∫ x in (upperHalfSpaceOpen N hN : Set (Euc N)), F x := by
  let H := upperHalfSpaceOpen N hN
  let Hneg := lowerHalfSpaceOpen N hN
  let R := lsuRefl0 N hN
  have hunion :
      ((H : Set (Euc N)) ∪ (Hneg : Set (Euc N))) =ᵐ[volume] (Set.univ : Set (Euc N)) := by
    refine MeasureTheory.ae_eq_univ.2 (measure_mono_null (fun x hx => ?_)
      (volume_hyperplane0_eq_zero hN))
    simp only [H, Hneg, Set.mem_compl_iff, Set.mem_union, SetLike.mem_coe,
      mem_upperHalfSpaceOpen, mem_lowerHalfSpaceOpen, not_or, not_lt] at hx
    exact le_antisymm hx.1 hx.2
  have hdisj : Disjoint (H : Set (Euc N)) (Hneg : Set (Euc N)) :=
    Set.disjoint_left.2 fun x hx1 hx2 =>
      lt_asymm (mem_upperHalfSpaceOpen hN x |>.1 hx1) (mem_lowerHalfSpaceOpen hN x |>.1 hx2)
  have htot : ∫ x, F x = (∫ x in (H : Set (Euc N)), F x) +
      (∫ x in (Hneg : Set (Euc N)), F x) := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hunion,
      setIntegral_union hdisj Hneg.isOpen.measurableSet hFint.integrableOn hFint.integrableOn]
  have hHneg : ∫ x in (Hneg : Set (Euc N)), F x = ∫ x in (H : Set (Euc N)), F x := by
    have hpre : R ⁻¹' (H : Set (Euc N)) = (Hneg : Set (Euc N)) := by
      ext x
      simp only [H, Hneg, R, Set.mem_preimage, SetLike.mem_coe, mem_upperHalfSpaceOpen,
        mem_lowerHalfSpaceOpen, reflect0_apply_zero, Right.neg_pos_iff]
    have h1 : ∫ x in (Hneg : Set (Euc N)), F (R x) = ∫ x in (Hneg : Set (Euc N)), F x :=
      integral_congr_ae (ae_restrict_of_ae hFeven)
    rw [← h1, ← hpre]
    exact R.measurePreserving.setIntegral_preimage_emb
      R.toHomeomorph.measurableEmbedding F (H : Set (Euc N))
  linarith

private lemma halfSpace_conormal_green_ibp_eps {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (A : Euc N →L[ℝ] Euc N)
    (hcomm : (lsuRefl0 N hN).toLinearIsometry.toContinuousLinearMap ∘L A =
      A ∘L (lsuRefl0 N hN).toLinearIsometry.toContinuousLinearMap)
    (u : TauCeti.Wkp volume (⊤ : Opens (Euc N)) p 2)
    (heven : compCLEWkp2L (lsuRefl0 N hN).toContinuousLinearEquiv p hpt u = u)
    (ψ : 𝓓((⊤ : Opens (Euc N)), ℝ)) {ε : ℝ} (hε : ε ≠ 0) :
    ∫ x in (upperHalfSpaceOpen N hN : Set (Euc N)),
        ⟪A (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x),
          gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y)) x⟫_ℝ =
      -∫ x in (upperHalfSpaceOpen N hN : Set (Euc N)),
        LinearMap.trace ℝ (Euc N) (A ∘L TauCeti.Wkp.iteratedGradient 1 u x) *
          (ψ : Euc N → ℝ) (liftEps hN ε x) := by
  let H := upperHalfSpaceOpen N hN
  let R := lsuRefl0 N hN
  have hR_adj : (R.toContinuousLinearEquiv : Euc N →L[ℝ] Euc N).adjoint =
      R.toLinearIsometry.toContinuousLinearMap := reflect0_adjoint hN
  have hgrad_even : (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) : Euc N → Euc N)
      =ᵐ[volume] fun x =>
        R (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) (R x)) := by
    have h1 := grad_compCLEWkp2L_ae R.toContinuousLinearEquiv hpt u
    rw [heven, Measure.restrict_univ] at h1
    refine h1.mono fun x hx => ?_
    rw [TauCeti.Wkp.firstOrder_one, ← TauCeti.Wkp.iteratedGradient_zero] at hx
    dsimp only at hx ⊢
    rw [hx, hR_adj]
    rfl
  have hhess_even : (TauCeti.Wkp.iteratedGradient 1 u : Euc N → Euc N →L[ℝ] Euc N)
      =ᵐ[volume] fun x => R.toLinearIsometry.toContinuousLinearMap ∘L
        (TauCeti.Wkp.iteratedGradient 1 u (R x)) ∘L
        R.toLinearIsometry.toContinuousLinearMap := by
    have h1 := hess_compCLEWkp2L_ae R.toContinuousLinearEquiv hpt u
    rw [heven, Measure.restrict_univ] at h1
    refine h1.mono fun x hx => ?_
    dsimp only at hx ⊢
    rw [hx, hR_adj]
    rfl
  have htr_loc : LocallyIntegrableOn (fun x => LinearMap.trace ℝ (Euc N)
      (A ∘L TauCeti.Wkp.iteratedGradient 1 u x)) (⊤ : Opens (Euc N)) volume := fun x hx => by
    obtain ⟨t, ht, hint⟩ :=
      ((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u).clm_comp A).locallyIntegrableOn_deriv
        x hx
    refine ⟨t, ht, ?_⟩
    simpa only [IntegrableOn, Function.comp_def, TauCeti.traceCLM_apply] using
      (TauCeti.traceCLM ℝ (Euc N)).integrable_comp hint
  have hcomm_fun : ∀ v, R (A v) = A (R v) := fun v => ContinuousLinearMap.ext_iff.1 hcomm v
  obtain ⟨ψε, hψε⟩ := testFunction_comp_liftEps hN hε ψ
  have hweak := ((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u).clm_comp A)
    |>.integral_inner_gradient_eq_neg_integral_smul_trace ψε
  rw [hψε] at hweak
  obtain ⟨K, hK⟩ := ψε.hasCompactSupport.isBounded.subset_closedBall (0 : Euc N)
  have hgrad_int : Integrable (fun x =>
      ⟪gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y)) x,
        A (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x)⟫_ℝ) volume := by
    have hloc : LocallyIntegrableOn (fun x => A (TauCeti.Wkp.iteratedGradient 0
        (TauCeti.Wkp.lowerOrder 1 u) x)) (⊤ : Opens (Euc N)) volume :=
      ((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u).clm_comp A).locallyIntegrableOn
    have h1 : IntegrableOn (fun x => A (TauCeti.Wkp.iteratedGradient 0
        (TauCeti.Wkp.lowerOrder 1 u) x)) (closedBall 0 K) volume :=
      LocallyIntegrableOn.integrableOn_compact_subset hloc (by simp) (isCompact_closedBall 0 K)
    have hcont : Continuous (gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y))) := by
      rw [← hψε]
      exact (ψε.contDiff.gradient_right (m := 0) (by simp)).continuous
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euc N) K).exists_bound_of_continuousOn
      hcont.continuousOn
    have hzero : ∀ x ∉ closedBall (0 : Euc N) K,
        gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y)) x = 0 := fun x hx => by
      rw [← hψε]
      have hnot : x ∉ tsupport (ψε : Euc N → ℝ) := fun hm => hx (hK hm)
      have hev : (ψε : Euc N → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
      rw [gradient, hev.fderiv_eq]
      simp
    have hdom : Integrable ((closedBall (0 : Euc N) K).indicator
        (fun x => max M 0 * ‖A (TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 u) x)‖)) volume :=
      (MeasureTheory.integrable_indicator_iff isClosed_closedBall.measurableSet).2
        (h1.norm.const_mul (max M 0))
    have hAgrad_asm : AEStronglyMeasurable (fun x => A (TauCeti.Wkp.iteratedGradient 0
        (TauCeti.Wkp.lowerOrder 1 u) x)) volume :=
      A.continuous.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable
          (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u))).mono_measure
          (by rw [Opens.coe_top, Measure.restrict_univ]))
    refine hdom.mono' (hcont.aestronglyMeasurable.inner hAgrad_asm) (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ closedBall (0 : Euc N) K
    · simp only [Set.indicator_of_mem hx]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hM x hx).trans (le_max_left _ _)) (norm_nonneg _))
    · rw [Set.indicator_of_notMem hx, hzero x hx, inner_zero_left, norm_zero]
  have htr_int : Integrable (fun x => (ψ : Euc N → ℝ) (liftEps hN ε x) •
      LinearMap.trace ℝ (Euc N) (A ∘L TauCeti.Wkp.iteratedGradient 1 u x)) volume := by
    simpa only [hψε] using ψε.integrable_smul htr_loc
  have hgrad_even_int : ∀ᵐ x ∂volume,
      ⟪gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y)) (R x),
        A (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) (R x))⟫_ℝ =
      ⟪gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y)) x,
        A (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x)⟫_ℝ := by
    have hgrad_psi_R : ∀ x,
        gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y)) (R x) =
          R (gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y)) x) := fun x => by
      have hcomp : (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y)) ∘ (R : Euc N → Euc N) =
          fun y => (ψ : Euc N → ℝ) (liftEps hN ε y) :=
        funext fun y => by simp only [Function.comp_apply, R, liftEps_reflect0]
      have hdiff : Differentiable ℝ (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y)) := by
        rw [← hψε]; exact ψε.contDiff.differentiable (by simp)
      refine ext_inner_right ℝ fun v => ?_
      have hfd := (hdiff (R x)).hasFDerivAt.comp x R.toContinuousLinearEquiv.hasFDerivAt
      rw [hcomp] at hfd
      calc ⟪gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y)) (R x), v⟫_ℝ
          = ⟪gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y)) (R x),
              R (R v)⟫_ℝ := by rw [reflect0_involutive]
        _ = ⟪gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y)) x, R v⟫_ℝ := by
            rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient,
              ← InnerProductSpace.toDual_apply_apply, toDual_gradient,
              hfd.fderiv, ContinuousLinearMap.comp_apply]
            rfl
        _ = ⟪R (gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y)) x), R (R v)⟫_ℝ :=
            (R.inner_map_map _ _).symm
        _ = ⟪R (gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y)) x), v⟫_ℝ := by
            rw [reflect0_involutive]
    filter_upwards [hgrad_even] with x hx
    rw [hgrad_psi_R x, hx, ← hcomm_fun,
      ← R.inner_map_map (gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y)) x)
        (R (A (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) (R x)))),
      reflect0_involutive]
  have htr_even_int : ∀ᵐ x ∂volume,
      (ψ : Euc N → ℝ) (liftEps hN ε (R x)) •
        LinearMap.trace ℝ (Euc N) (A ∘L TauCeti.Wkp.iteratedGradient 1 u (R x)) =
      (ψ : Euc N → ℝ) (liftEps hN ε x) •
        LinearMap.trace ℝ (Euc N) (A ∘L TauCeti.Wkp.iteratedGradient 1 u x) := by
    have hcomm' : R.toLinearIsometry.toContinuousLinearMap ∘L A =
        A ∘L R.toLinearIsometry.toContinuousLinearMap := hcomm
    have hRR : R.toLinearIsometry.toContinuousLinearMap ∘L
        R.toLinearIsometry.toContinuousLinearMap = ContinuousLinearMap.id ℝ (Euc N) :=
      ContinuousLinearMap.ext fun v => reflect0_involutive hN v
    filter_upwards [hhess_even] with x hx
    rw [liftEps_reflect0, hx]
    congr 1
    let T1 : Euc N →L[ℝ] Euc N :=
      (A ∘L TauCeti.Wkp.iteratedGradient 1 u (R x)) ∘L R.toLinearIsometry.toContinuousLinearMap
    let Rclm : Euc N →L[ℝ] Euc N := R.toLinearIsometry.toContinuousLinearMap
    calc LinearMap.trace ℝ (Euc N) (A ∘L TauCeti.Wkp.iteratedGradient 1 u (R x))
        = LinearMap.trace ℝ (Euc N) (T1 ∘L Rclm) := by
          congr 1
          simp only [T1, Rclm, ContinuousLinearMap.comp_assoc, hRR, ContinuousLinearMap.comp_id]
      _ = LinearMap.trace ℝ (Euc N) (Rclm ∘L T1) :=
          LinearMap.trace_mul_comm ℝ (T1 : Euc N →ₗ[ℝ] Euc N)
            (Rclm : Euc N →ₗ[ℝ] Euc N)
      _ = LinearMap.trace ℝ (Euc N)
            (A ∘L (Rclm ∘L TauCeti.Wkp.iteratedGradient 1 u (R x) ∘L Rclm)) := by
          congr 1
          simp only [T1, Rclm, ← ContinuousLinearMap.comp_assoc, hcomm']
  rw [integral_even_eq_two_mul_halfSpace hN hgrad_int hgrad_even_int,
    integral_even_eq_two_mul_halfSpace hN htr_int htr_even_int] at hweak
  have hL : ∫ x in (H : Set (Euc N)),
      ⟪A (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x),
        gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y)) x⟫_ℝ =
      ∫ x in (H : Set (Euc N)),
        ⟪gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN ε y)) x,
          A (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x)⟫_ℝ :=
    integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
  have hR : ∫ x in (H : Set (Euc N)),
      LinearMap.trace ℝ (Euc N) (A ∘L TauCeti.Wkp.iteratedGradient 1 u x) *
        (ψ : Euc N → ℝ) (liftEps hN ε x) =
      ∫ x in (H : Set (Euc N)),
        (ψ : Euc N → ℝ) (liftEps hN ε x) •
          LinearMap.trace ℝ (Euc N) (A ∘L TauCeti.Wkp.iteratedGradient 1 u x) :=
    integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [smul_eq_mul, mul_comm])
  rw [hL, hR]
  linarith

/-- **Conormal / Neumann Green's IBP identity on the upper half-space**: for reflection-invariant
`ũ ∈ W^{2,p}(ℝ^N)` (`1 ≤ p < ∞`), symmetric `A` commuting with `lsuRefl0`, and any test
function `ψ ∈ 𝓓(ℝ^N, ℝ)`,
`∫_H ⟪A (∇ ũ), ∇ ψ⟫ = - ∫_H tr(A D² ũ) * ψ`. -/
theorem halfSpace_conormal_green_ibp {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hcomm : (lsuRefl0 N hN).toLinearIsometry.toContinuousLinearMap ∘L A =
      A ∘L (lsuRefl0 N hN).toLinearIsometry.toContinuousLinearMap)
    (u : TauCeti.Wkp volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p 2)
    (heven : compCLEWkp2L (lsuRefl0 N hN).toContinuousLinearEquiv p hpt u = u)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ)) :
    ∫ x in (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))),
        ⟪A (TauCeti.W1p.gradient
          (TauCeti.Wkp.firstOrder 1
            (TauCeti.Wkp.restrictL (le_top : upperHalfSpaceOpen N hN ≤ ⊤) 2 u))
          x), gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
      -∫ x in (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))),
        (wkpTraceOperatorL (upperHalfSpaceOpen N hN) A p
          (TauCeti.Wkp.restrictL (le_top : upperHalfSpaceOpen N hN ≤ ⊤) 2 u) :
          EuclideanSpace ℝ (Fin N) → ℝ) x * (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x := by
  let H := upperHalfSpaceOpen N hN
  have hgrad_res : (TauCeti.W1p.gradient
      (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2 u)) : Euc N → Euc N)
    =ᵐ[volume.restrict (H : Set (Euc N))]
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) : Euc N → Euc N) := by
    have h1 : TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2 u) =
        TauCeti.W1p.restrictL (le_top : H ≤ ⊤) (TauCeti.Wkp.firstOrder 1 u) := by
      refine TauCeti.W1p.ext_value (Lp.ext ?_)
      filter_upwards [TauCeti.Wkp.value_restrictL_ae (le_top : H ≤ ⊤) 2 u,
        TauCeti.W1p.value_restrictL_ae (le_top : H ≤ ⊤)
          (TauCeti.Wkp.firstOrder 1 u)] with x h1 h2
      rw [TauCeti.Wkp.value_firstOrder, h1, ← TauCeti.Wkp.value_firstOrder, ← h2]
    rw [h1]
    exact (TauCeti.W1p.gradient_restrictL_ae (le_top : H ≤ ⊤) _).trans (by
      rw [TauCeti.Wkp.firstOrder_one, ← TauCeti.Wkp.iteratedGradient_zero])
  have htr_res : (wkpTraceOperatorL H A p (TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2 u) :
      Euc N → ℝ) =ᵐ[volume.restrict (H : Set (Euc N))]
      fun x => LinearMap.trace ℝ (Euc N) (A ∘L TauCeti.Wkp.iteratedGradient 1 u x) := by
    filter_upwards [coeFn_wkpTraceOperatorL H A (TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2 u),
      TauCeti.Wkp.iteratedGradient_restrictL_ae (le_top : H ≤ ⊤) 1 u] with x h1 h2
    rw [h1, h2]
  have hLHS_rw : ∫ x in (H : Set (Euc N)),
      ⟪A (TauCeti.W1p.gradient
        (TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2 u)) x),
        gradient (ψ : Euc N → ℝ) x⟫_ℝ =
      ∫ x in (H : Set (Euc N)),
        ⟪A (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x),
          gradient (ψ : Euc N → ℝ) x⟫_ℝ :=
    integral_congr_ae (hgrad_res.mono fun x hx => by dsimp only; rw [hx])
  have hRHS_rw : ∫ x in (H : Set (Euc N)),
      (wkpTraceOperatorL H A p (TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2 u) : Euc N → ℝ) x *
        (ψ : Euc N → ℝ) x =
      ∫ x in (H : Set (Euc N)),
        LinearMap.trace ℝ (Euc N) (A ∘L TauCeti.Wkp.iteratedGradient 1 u x) *
          (ψ : Euc N → ℝ) x :=
    integral_congr_ae (htr_res.mono fun x hx => by dsimp only; rw [hx])
  rw [hLHS_rw, hRHS_rw]
  -- Pass to the limit `ε = 1 / (n + 1) → 0⁺` via dominated convergence on `H`.
  let eps : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have heps_ne : ∀ n, eps n ≠ 0 := fun n => inv_ne_zero (by positivity)
  have heps_lim : Tendsto eps atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsq_lim_of_pos : ∀ {x : Euc N}, 0 < x ⟨0, hN⟩ →
      Tendsto (fun n => √(x ⟨0, hN⟩ ^ 2 + eps n ^ 2)) atTop (𝓝 (x ⟨0, hN⟩)) :=
    fun {x} hx0 => by
      have h1 : Tendsto (fun n => x ⟨0, hN⟩ ^ 2 + eps n ^ 2) atTop
          (𝓝 (x ⟨0, hN⟩ ^ 2 + 0 ^ 2)) :=
        tendsto_const_nhds.add (heps_lim.pow 2)
      have h2 := (Real.continuous_sqrt.tendsto _).comp h1
      simpa only [Function.comp_def, sq, mul_zero, add_zero, Real.sqrt_mul_self hx0.le] using h2
  have hlift_lim_of_pos : ∀ {x : Euc N}, 0 < x ⟨0, hN⟩ →
      Tendsto (fun n => liftEps hN (eps n) x) atTop (𝓝 x) := fun {x} hx0 => by
    dsimp only [liftEps]
    have hsub :
        Tendsto (fun n => √(x ⟨0, hN⟩ ^ 2 + eps n ^ 2) - x ⟨0, hN⟩) atTop (𝓝 0) := by
      simpa only [sub_self] using (hsq_lim_of_pos hx0).sub (tendsto_const_nhds (x := x ⟨0, hN⟩))
    have hsmul :
        Tendsto (fun n => (√(x ⟨0, hN⟩ ^ 2 + eps n ^ 2) - x ⟨0, hN⟩) • e0Vec N hN)
          atTop (𝓝 0) := by
      simpa only [zero_smul] using hsub.smul (tendsto_const_nhds (x := e0Vec N hN))
    simpa only [add_zero] using (tendsto_const_nhds (x := x)).add hsmul
  obtain ⟨R0, hR0⟩ := ψ.hasCompactSupport.isBounded.subset_closedBall (0 : Euc N)
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Euc N) R0).exists_bound_of_continuousOn
    ψ.continuous.continuousOn
  have hgradψ_cont : Continuous (gradient (ψ : Euc N → ℝ)) :=
    (ψ.contDiff.gradient_right (m := 0) (by simp)).continuous
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : Euc N) R0).exists_bound_of_continuousOn
    hgradψ_cont.continuousOn
  have hpsi_zero : ∀ x, x ∉ closedBall (0 : Euc N) R0 → (ψ : Euc N → ℝ) x = 0 :=
    fun x hx => by_contra fun hne => hx (hR0 (subset_tsupport _ hne))
  have hgrad_zero : ∀ x, x ∉ closedBall (0 : Euc N) R0 →
      gradient (ψ : Euc N → ℝ) x = 0 := fun x hx => by
    have hev : (ψ : Euc N → ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun hm => hx (hR0 hm)
    rw [gradient, hev.fderiv_eq]
    simp
  have hbound0 : ∀ x, ‖(ψ : Euc N → ℝ) x‖ ≤ max M0 0 := fun x => by
    by_cases hx : x ∈ closedBall (0 : Euc N) R0
    · exact (hM0 x hx).trans (le_max_left _ _)
    · rw [hpsi_zero x hx, norm_zero]; exact le_max_right _ _
  have hbound1 : ∀ x, ‖gradient (ψ : Euc N → ℝ) x‖ ≤ max M1 0 := fun x => by
    by_cases hx : x ∈ closedBall (0 : Euc N) R0
    · exact (hM1 x hx).trans (le_max_left _ _)
    · rw [hgrad_zero x hx, norm_zero]; exact le_max_right _ _
  have htr_loc : LocallyIntegrableOn (fun x => LinearMap.trace ℝ (Euc N)
      (A ∘L TauCeti.Wkp.iteratedGradient 1 u x)) (⊤ : Opens (Euc N)) volume := fun x hx => by
    obtain ⟨t, ht, hint⟩ :=
      ((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u).clm_comp A).locallyIntegrableOn_deriv
        x hx
    refine ⟨t, ht, ?_⟩
    simpa only [IntegrableOn, Function.comp_def, TauCeti.traceCLM_apply] using
      (TauCeti.traceCLM ℝ (Euc N)).integrable_comp hint
  have hAgrad_asm : AEStronglyMeasurable (fun x => A (TauCeti.Wkp.iteratedGradient 0
      (TauCeti.Wkp.lowerOrder 1 u) x)) (volume.restrict (H : Set (Euc N))) :=
    A.continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable
        (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u))).mono_measure
        (Measure.restrict_mono (Set.subset_univ (H : Set (Euc N))) le_rfl))
  have htr_asm : AEStronglyMeasurable (fun x => LinearMap.trace ℝ (Euc N)
      (A ∘L TauCeti.Wkp.iteratedGradient 1 u x)) (volume.restrict (H : Set (Euc N))) := by
    let T : (Euc N →L[ℝ] Euc N) →L[ℝ] ℝ :=
      (TauCeti.traceCLM ℝ (Euc N)).comp
        (ContinuousLinearMap.compL ℝ (Euc N) (Euc N) (Euc N) A)
    exact AEStronglyMeasurable.congr
      (T.continuous.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable (TauCeti.Wkp.iteratedGradient 1 u)).mono_measure
          (Measure.restrict_mono (Set.subset_univ (H : Set (Euc N))) le_rfl)))
      (ae_of_all _ fun x => by
        simp only [T, ContinuousLinearMap.comp_apply,
          TauCeti.traceCLM_apply, ContinuousLinearMap.compL_apply])
  have hL_lim : Tendsto (fun n => ∫ x in (H : Set (Euc N)),
        ⟪A (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x),
          gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN (eps n) y)) x⟫_ℝ) atTop
      (𝓝 (∫ x in (H : Set (Euc N)),
        ⟪A (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x),
          gradient (ψ : Euc N → ℝ) x⟫_ℝ)) := by
    have hdom_int : Integrable (fun x => (closedBall (0 : Euc N) R0).indicator
        (fun x => max M1 0 * ‖A (TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 u) x)‖) x) (volume.restrict (H : Set (Euc N))) := by
      have hloc : LocallyIntegrableOn (fun x => A (TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 u) x)) (⊤ : Opens (Euc N)) volume :=
        ((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u).clm_comp A).locallyIntegrableOn
      have h1 := LocallyIntegrableOn.integrableOn_compact_subset hloc (by simp)
        (isCompact_closedBall 0 R0)
      exact ((MeasureTheory.integrable_indicator_iff isClosed_closedBall.measurableSet).2
        (h1.norm.const_mul (max M1 0))).restrict
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hdom_int (fun n => ?_) ?_
    · refine hAgrad_asm.inner ?_
      obtain ⟨ψε, hψε⟩ := testFunction_comp_liftEps hN (heps_ne n) ψ
      rw [← hψε]
      exact (ψε.contDiff.gradient_right (m := 0) (by simp)).continuous.aestronglyMeasurable
    · refine ae_of_all _ fun x => ?_
      rw [gradient_comp_liftEps hN (heps_ne n) ψ x]
      by_cases hx : x ∈ closedBall (0 : Euc N) R0
      · simp only [Set.indicator_of_mem hx]
        calc ‖⟪A (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x),
                liftEpsDeriv hN (eps n) x (gradient (ψ : Euc N → ℝ)
                  (liftEps hN (eps n) x))⟫_ℝ‖
            ≤ ‖A (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x)‖ *
                ‖liftEpsDeriv hN (eps n) x (gradient (ψ : Euc N → ℝ)
                  (liftEps hN (eps n) x))‖ := norm_inner_le_norm _ _
          _ ≤ ‖A (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x)‖ *
                ‖gradient (ψ : Euc N → ℝ) (liftEps hN (eps n) x)‖ :=
              mul_le_mul_of_nonneg_left (norm_liftEpsDeriv_le hN (heps_ne n) _ _) (norm_nonneg _)
          _ ≤ ‖A (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x)‖ *
                max M1 0 :=
              mul_le_mul_of_nonneg_left (hbound1 _) (norm_nonneg _)
          _ = max M1 0 * ‖A (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x)‖ :=
              mul_comm _ _
      · rw [Set.indicator_of_notMem hx]
        have hnot : liftEps hN (eps n) x ∉ closedBall (0 : Euc N) R0 := by
          simp only [mem_closedBall, dist_zero_right, not_le] at hx ⊢
          exact hx.trans_le (norm_le_norm_liftEps hN (eps n) x)
        rw [hgrad_zero _ hnot, map_zero, inner_zero_right, norm_zero]
    · filter_upwards [ae_restrict_mem H.isOpen.measurableSet] with x hx
      have hx0 : 0 < x ⟨0, hN⟩ := mem_upperHalfSpaceOpen hN x |>.1 hx
      have hratio_lim :
          Tendsto (fun n => x ⟨0, hN⟩ / √(x ⟨0, hN⟩ ^ 2 + eps n ^ 2)) atTop (𝓝 1) := by
        simpa only [Pi.div_def, div_self hx0.ne'] using
          (tendsto_const_nhds (x := x ⟨0, hN⟩)).div (hsq_lim_of_pos hx0) hx0.ne'
      have hgv_lim : Tendsto (fun n => gradient (ψ : Euc N → ℝ) (liftEps hN (eps n) x))
          atTop (𝓝 (gradient (ψ : Euc N → ℝ) x)) :=
        (hgradψ_cont.tendsto x).comp (hlift_lim_of_pos hx0)
      have hder_lim : Tendsto (fun n => gradient (fun y => (ψ : Euc N → ℝ)
          (liftEps hN (eps n) y)) x) atTop (𝓝 (gradient (ψ : Euc N → ℝ) x)) := by
        simp_rw [fun n => gradient_comp_liftEps hN (heps_ne n) ψ x]
        dsimp only [liftEpsDeriv]
        simp only [add_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
          EuclideanSpace.proj, PiLp.proj_apply]
        have hproj_lim : Tendsto (fun n => gradient (ψ : Euc N → ℝ)
            (liftEps hN (eps n) x) ⟨0, hN⟩) atTop
            (𝓝 (gradient (ψ : Euc N → ℝ) x ⟨0, hN⟩)) :=
          ((EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).continuous.tendsto _).comp hgv_lim
        have hzero_lim : Tendsto (fun n =>
            ((x ⟨0, hN⟩ / √(x ⟨0, hN⟩ ^ 2 + eps n ^ 2) - 1) *
              gradient (ψ : Euc N → ℝ) (liftEps hN (eps n) x) ⟨0, hN⟩) • e0Vec N hN)
            atTop (𝓝 0) := by
          simpa only [sub_self, zero_mul, zero_smul] using
            ((hratio_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul hproj_lim).smul
              (tendsto_const_nhds (x := e0Vec N hN))
        simpa only [add_zero] using hgv_lim.add hzero_lim
      exact tendsto_const_nhds.inner hder_lim
  have hR_lim : Tendsto (fun n => -∫ x in (H : Set (Euc N)),
        LinearMap.trace ℝ (Euc N) (A ∘L TauCeti.Wkp.iteratedGradient 1 u x) *
          (ψ : Euc N → ℝ) (liftEps hN (eps n) x)) atTop
      (𝓝 (-∫ x in (H : Set (Euc N)),
        LinearMap.trace ℝ (Euc N) (A ∘L TauCeti.Wkp.iteratedGradient 1 u x) *
          (ψ : Euc N → ℝ) x)) := by
    refine Tendsto.neg ?_
    have hdom_int : Integrable (fun x => (closedBall (0 : Euc N) R0).indicator
        (fun x => ‖LinearMap.trace ℝ (Euc N) (A ∘L TauCeti.Wkp.iteratedGradient 1 u x)‖ *
          max M0 0) x) (volume.restrict (H : Set (Euc N))) := by
      have h1 := LocallyIntegrableOn.integrableOn_compact_subset htr_loc (by simp)
        (isCompact_closedBall 0 R0)
      exact ((MeasureTheory.integrable_indicator_iff isClosed_closedBall.measurableSet).2
        (h1.norm.mul_const (max M0 0))).restrict
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hdom_int (fun n => ?_) ?_
    · exact htr_asm.mul
        (ψ.continuous.comp (contDiff_liftEps hN (heps_ne n)).continuous).aestronglyMeasurable
    · refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ closedBall (0 : Euc N) R0
      · simp only [Set.indicator_of_mem hx, norm_mul]
        exact mul_le_mul_of_nonneg_left (hbound0 _) (norm_nonneg _)
      · rw [Set.indicator_of_notMem hx]
        have hnot : liftEps hN (eps n) x ∉ closedBall (0 : Euc N) R0 := by
          simp only [mem_closedBall, dist_zero_right, not_le] at hx ⊢
          exact hx.trans_le (norm_le_norm_liftEps hN (eps n) x)
        rw [hpsi_zero _ hnot, mul_zero, norm_zero]
    · filter_upwards [ae_restrict_mem H.isOpen.measurableSet] with x hx
      have hx0 : 0 < x ⟨0, hN⟩ := mem_upperHalfSpaceOpen hN x |>.1 hx
      exact tendsto_const_nhds.mul ((ψ.continuous.tendsto x).comp (hlift_lim_of_pos hx0))
  have hL_eq_R : (fun n => ∫ x in (H : Set (Euc N)),
      ⟪A (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u) x),
        gradient (fun y => (ψ : Euc N → ℝ) (liftEps hN (eps n) y)) x⟫_ℝ) =
      fun n => -∫ x in (H : Set (Euc N)),
        LinearMap.trace ℝ (Euc N) (A ∘L TauCeti.Wkp.iteratedGradient 1 u x) *
          (ψ : Euc N → ℝ) (liftEps hN (eps n) x) :=
    funext fun n => halfSpace_conormal_green_ibp_eps hN hpt A hcomm u heven ψ (heps_ne n)
  rw [hL_eq_R] at hL_lim
  exact tendsto_nhds_unique hL_lim hR_lim

/-- Every time slice of `halfSpaceResolventSp` satisfies the conormal Green's IBP identity on
the upper half-space whenever `e ∘ e†` commutes with `lsuRefl0`. -/
theorem halfSpaceResolventSp_conormal_green_ibp {N : ℕ} (hN : 1 ≤ N)
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (hcomm : (lsuRefl0 N hN).toLinearIsometry.toContinuousLinearMap ∘L
        ((e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
          (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint) =
      ((e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
        (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint) ∘L
        (lsuRefl0 N hN).toLinearIsometry.toContinuousLinearMap)
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure
      (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ),
        ∫ x in (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))),
            ⟪((e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
                (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint)
              (TauCeti.W1p.gradient
                (TauCeti.Wkp.firstOrder 1
                  (halfSpaceResolventSp hN e T lam hlam p hpt.ne f t)) x),
              gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
          -∫ x in (upperHalfSpaceOpen N hN : Set (EuclideanSpace ℝ (Fin N))),
            (wkpTraceOperatorL (upperHalfSpaceOpen N hN)
              ((e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
                (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint) p
              (halfSpaceResolventSp hN e T lam hlam p hpt.ne f t) :
              EuclideanSpace ℝ (Fin N) → ℝ) x *
              (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x := by
  let A : Euc N →L[ℝ] Euc N :=
    (e : Euc N →L[ℝ] Euc N) ∘L (e : Euc N →L[ℝ] Euc N).adjoint
  filter_upwards [halfSpaceResolventSp_ae hN e T lam hlam hpt.ne f,
    compCLEWkp2L_reflect0_conjResolventSp_even hN e hcomm hlam hp1 hpt f] with t ht_res ht_ev ψ
  rw [ht_res]
  exact halfSpace_conormal_green_ibp hN hpt.ne A hcomm _ ht_ev ψ

end HalfSpaceGreenIBP

end TauCeti.PDE
