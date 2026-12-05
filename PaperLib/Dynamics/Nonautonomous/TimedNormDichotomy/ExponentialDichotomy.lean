module

public import PaperLib.Dynamics.Nonautonomous.TimedNormDichotomy.EvolutionFamily

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Exponential Dichotomies with Respect to Time-Dependent Norms

This module defines invariant projection splittings, backward evolution operators along $\ker P$,
and exponential dichotomies with respect to a measurable exponentially tempered norm family
$\|\cdot\|_t$, establishes right-continuity and strong measurability of dichotomic propagators,
and verifies nontrivial contraction and hyperbolic splitting witnesses.

## Main definitions

- `PaperLib.Dynamics.kerRestrictCLM`, `PaperLib.Dynamics.timedDichotomyBack`: restriction of
  $T(t, \tau)$ to $\ker P(\tau) \to_L \ker P(t)$ and the backward evolution operator along
  $\ker P$.
- `PaperLib.Dynamics.IsTimedExponentialDichotomyWith`,
  `PaperLib.Dynamics.IsTimedExponentialDichotomy`: exponential dichotomy predicate with respect to
  $\|\cdot\|_t$ with constants $D > 0$ and $a < 0 < b$.
- `PaperLib.Dynamics.splitHyperbolicTimedEvol`, `PaperLib.Dynamics.splitHyperbolicProj`:
  hyperbolic splitting benchmark witness with nontrivial projections.

## Main results

- `PaperLib.Dynamics.isCompl_range_proj_range_complProj`,
  `PaperLib.Dynamics.range_one_sub_proj_eq_ker`,
  `PaperLib.Dynamics.isCompl_range_proj_ker_proj`: direct-sum splitting
  $X = \mathrm{Ran}\,P \oplus \ker P$.
- `PaperLib.Dynamics.IsTimedExponentialDichotomyWith.pNorm_timedDichotomyBack_le`,
  `PaperLib.Dynamics.IsTimedExponentialDichotomyWith.continuousWithinAt_Ici_proj`,
  `PaperLib.Dynamics.IsTimedExponentialDichotomyWith.stronglyMeasurable_evol_proj`,
  `PaperLib.Dynamics.IsTimedExponentialDichotomyWith.stronglyMeasurable_timedDichotomyBack`:
  backward norm estimates, right-continuity, and strong measurability of dichotomic propagators.

## References

- L. Barreira and C. Valls, *Stability of Nonautonomous Differential Equations*, Lecture Notes in
  Mathematics **1926**, Springer, Berlin, 2007, doi:10.1007/978-3-540-74775-8.
- C. Chicone and Y. Latushkin, *Evolution Semigroups in Dynamical Systems and Differential
  Equations*, Mathematical Surveys and Monographs **70**, AMS, Providence, RI, 1999,
  doi:10.1090/surv/070.
- N. V. Minh, F. Räbiger, and R. Schnaubelt, *Exponential stability, exponential expansiveness,
  and exponential dichotomy of evolution equations on the half-line*, Integral Equations Operator
  Theory **32** (1998), 332–353, doi:10.1007/BF01203774.
- K. J. Palmer, *Exponential dichotomies and transversal homoclinic points*, J. Differential
  Equations **55** (1984), 225–256, doi:10.1016/0022-0396(84)90082-2.
-/

public section

open Filter Function MeasureTheory Set
open PaperLib.MeasureTheory
open scoped NNReal Topology

namespace PaperLib.Dynamics

section ExponentialDichotomy

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Restriction of $T(t, \tau)$ to $\ker P(\tau) \to_L \ker P(t)$ when
$P(t) \circ T(t, \tau) = T(t, \tau) \circ P(\tau)$. -/
@[expose] def kerRestrictCLM (T : ℝ → ℝ → X →L[𝕜] X) (P : ℝ → X →L[𝕜] X) (t τ : ℝ)
    (hcomm : P t ∘L T t τ = T t τ ∘L P τ) :
    LinearMap.ker (P τ : X →ₗ[𝕜] X) →L[𝕜] LinearMap.ker (P t : X →ₗ[𝕜] X) :=
  ((T t τ).comp (LinearMap.ker (P τ : X →ₗ[𝕜] X)).subtypeL).codRestrict
    (LinearMap.ker (P t : X →ₗ[𝕜] X)) fun v ↦ by
      have hc := DFunLike.congr_fun hcomm (v : X)
      simp only [ContinuousLinearMap.comp_apply] at hc
      change P t (T t τ (v : X)) = 0
      rw [hc, show P τ (v : X) = 0 from v.2, map_zero]

lemma kerRestrictCLM_def (T : ℝ → ℝ → X →L[𝕜] X) (P : ℝ → X →L[𝕜] X) (t τ : ℝ)
    (hcomm : P t ∘L T t τ = T t τ ∘L P τ) :
    kerRestrictCLM T P t τ hcomm =
      ((T t τ).comp (LinearMap.ker (P τ : X →ₗ[𝕜] X)).subtypeL).codRestrict
        (LinearMap.ker (P t : X →ₗ[𝕜] X)) fun v ↦ by
          have hc := DFunLike.congr_fun hcomm (v : X)
          simp only [ContinuousLinearMap.comp_apply] at hc
          change P t (T t τ (v : X)) = 0
          rw [hc, show P τ (v : X) = 0 from v.2, map_zero] := rfl

@[simp, grind =]
lemma kerRestrictCLM_apply (T : ℝ → ℝ → X →L[𝕜] X) (P : ℝ → X →L[𝕜] X) (t τ : ℝ)
    (hcomm : P t ∘L T t τ = T t τ ∘L P τ) (v : LinearMap.ker (P τ : X →ₗ[𝕜] X)) :
    ((kerRestrictCLM T P t τ hcomm v : LinearMap.ker (P t : X →ₗ[𝕜] X)) : X) = T t τ v := rfl

section BackwardEvolution

private lemma sub_proj_mem_ker {P : X →L[𝕜] X} (hidem : P ∘L P = P) (x : X) :
    (1 - P) x ∈ LinearMap.ker (P : X →ₗ[𝕜] X) := by
  have hid := DFunLike.congr_fun hidem x
  simp only [ContinuousLinearMap.comp_apply] at hid
  simp [hid]

private lemma sub_proj_idem {P : X →L[𝕜] X} (hidem : P ∘L P = P) (x : X) :
    (1 - P) ((1 - P) x) = (1 - P) x := by
  have hid := DFunLike.congr_fun hidem x
  simp only [ContinuousLinearMap.comp_apply] at hid
  simp [hid]

variable [CompleteSpace X]

private noncomputable def kerEquivOfBijective {P₁ P₂ : X →L[𝕜] X}
    (f : LinearMap.ker (P₁ : X →ₗ[𝕜] X) →L[𝕜] LinearMap.ker (P₂ : X →ₗ[𝕜] X))
    (hbij : Function.Bijective f) :
    LinearMap.ker (P₁ : X →ₗ[𝕜] X) ≃L[𝕜] LinearMap.ker (P₂ : X →ₗ[𝕜] X) :=
  let _ : CompleteSpace (LinearMap.ker (P₁ : X →ₗ[𝕜] X)) := P₁.isClosed_ker.completeSpace_coe
  ContinuousLinearEquiv.ofBijective f
    (LinearMap.ker_eq_bot.mpr hbij.injective) (LinearMap.range_eq_top.mpr hbij.surjective)

private noncomputable def timedDichotomyBackAux (T : ℝ → ℝ → X →L[𝕜] X) (P : ℝ → X →L[𝕜] X)
    (τ t : ℝ) (h : P t ∘L P t = P t ∧
      ∃ hcomm : P t ∘L T t τ = T t τ ∘L P τ, Function.Bijective (kerRestrictCLM T P t τ hcomm)) :
    X →L[𝕜] X :=
  (LinearMap.ker (P τ : X →ₗ[𝕜] X)).subtypeL.comp
    ((kerEquivOfBijective (kerRestrictCLM T P t τ h.2.choose)
      h.2.choose_spec).symm.toContinuousLinearMap.comp
      ((1 - P t).codRestrict (LinearMap.ker (P t : X →ₗ[𝕜] X)) (sub_proj_mem_ker h.1)))

/-- Backward evolution operator $T_{\mathrm{back}}(\tau, t) : X \to_L X$ along $\ker P$: when
$P(t)$ is idempotent, $P(t) \circ T(t, \tau) = T(t, \tau) \circ P(\tau)$, and
$T(t, \tau)|_{\ker P(\tau)} : \ker P(\tau) \to \ker P(t)$ is bijective, this applies
$(T(t, \tau)|_{\ker P(\tau)})^{-1} \circ (\mathrm{Id}_X - P(t))$; otherwise it returns $0$. -/
noncomputable def timedDichotomyBack (T : ℝ → ℝ → X →L[𝕜] X) (P : ℝ → X →L[𝕜] X)
    (τ t : ℝ) : X →L[𝕜] X :=
  @dite (X →L[𝕜] X)
    (P t ∘L P t = P t ∧
      ∃ hcomm : P t ∘L T t τ = T t τ ∘L P τ, Function.Bijective (kerRestrictCLM T P t τ hcomm))
    (Classical.propDecidable _)
    (timedDichotomyBackAux T P τ t)
    (fun _ ↦ 0)

private lemma timedDichotomyBack_eq_aux {T : ℝ → ℝ → X →L[𝕜] X} {P : ℝ → X →L[𝕜] X} {τ t : ℝ}
    (h : P t ∘L P t = P t ∧
      ∃ hcomm : P t ∘L T t τ = T t τ ∘L P τ, Function.Bijective (kerRestrictCLM T P t τ hcomm)) :
    timedDichotomyBack T P τ t = timedDichotomyBackAux T P τ t h :=
  dite_eq_left (h := Classical.propDecidable _) (hc := h)

private lemma timedDichotomyBack_eq_zero {T : ℝ → ℝ → X →L[𝕜] X} {P : ℝ → X →L[𝕜] X} {τ t : ℝ}
    (h : ¬ (P t ∘L P t = P t ∧
      ∃ hcomm : P t ∘L T t τ = T t τ ∘L P τ, Function.Bijective (kerRestrictCLM T P t τ hcomm))) :
    timedDichotomyBack T P τ t = 0 :=
  dite_eq_right (h := Classical.propDecidable _) (hnc := h)

lemma timedDichotomyBack_apply_mem_ker (T : ℝ → ℝ → X →L[𝕜] X) (P : ℝ → X →L[𝕜] X)
    (τ t : ℝ) (x : X) :
    timedDichotomyBack T P τ t x ∈ LinearMap.ker (P τ : X →ₗ[𝕜] X) := by
  by_cases h : P t ∘L P t = P t ∧
      ∃ hcomm : P t ∘L T t τ = T t τ ∘L P τ, Function.Bijective (kerRestrictCLM T P t τ hcomm)
  · rw [timedDichotomyBack_eq_aux h]
    exact Submodule.coe_mem _
  · rw [timedDichotomyBack_eq_zero h]
    exact zero_mem _

@[simp]
lemma proj_timedDichotomyBack (T : ℝ → ℝ → X →L[𝕜] X) (P : ℝ → X →L[𝕜] X)
    (τ t : ℝ) (x : X) :
    P τ (timedDichotomyBack T P τ t x) = 0 :=
  timedDichotomyBack_apply_mem_ker T P τ t x

@[simp]
lemma proj_comp_timedDichotomyBack (T : ℝ → ℝ → X →L[𝕜] X) (P : ℝ → X →L[𝕜] X) (τ t : ℝ) :
    P τ ∘L timedDichotomyBack T P τ t = 0 := by
  ext x; exact proj_timedDichotomyBack T P τ t x

theorem evol_timedDichotomyBack {T : ℝ → ℝ → X →L[𝕜] X} {P : ℝ → X →L[𝕜] X} {τ t : ℝ}
    (hidem : P t ∘L P t = P t) (hcomm : P t ∘L T t τ = T t τ ∘L P τ)
    (hbij : Function.Bijective (kerRestrictCLM T P t τ hcomm)) (x : X) :
    T t τ (timedDichotomyBack T P τ t x) = (1 - P t) x := by
  have h : P t ∘L P t = P t ∧
      ∃ hc : P t ∘L T t τ = T t τ ∘L P τ, Function.Bijective (kerRestrictCLM T P t τ hc) :=
    ⟨hidem, hcomm, hbij⟩
  rw [timedDichotomyBack_eq_aux h]
  let e := kerEquivOfBijective (kerRestrictCLM T P t τ h.2.choose) h.2.choose_spec
  let w : LinearMap.ker (P t : X →ₗ[𝕜] X) := ⟨(1 - P t) x, sub_proj_mem_ker h.1 x⟩
  exact congrArg Subtype.val (e.apply_symm_apply w)

theorem evol_comp_timedDichotomyBack {T : ℝ → ℝ → X →L[𝕜] X} {P : ℝ → X →L[𝕜] X} {τ t : ℝ}
    (hidem : P t ∘L P t = P t) (hcomm : P t ∘L T t τ = T t τ ∘L P τ)
    (hbij : Function.Bijective (kerRestrictCLM T P t τ hcomm)) :
    T t τ ∘L timedDichotomyBack T P τ t = 1 - P t := by
  ext x; exact evol_timedDichotomyBack hidem hcomm hbij x

theorem eq_timedDichotomyBack_of_mem_ker {T : ℝ → ℝ → X →L[𝕜] X} {P : ℝ → X →L[𝕜] X} {τ t : ℝ}
    (hidem : P t ∘L P t = P t) (hcomm : P t ∘L T t τ = T t τ ∘L P τ)
    (hbij : Function.Bijective (kerRestrictCLM T P t τ hcomm))
    {x y : X} (hy : y ∈ LinearMap.ker (P τ : X →ₗ[𝕜] X)) (hTy : T t τ y = (1 - P t) x) :
    y = timedDichotomyBack T P τ t x := by
  let y_ker : LinearMap.ker (P τ : X →ₗ[𝕜] X) := ⟨y, hy⟩
  let b_ker : LinearMap.ker (P τ : X →ₗ[𝕜] X) :=
    ⟨timedDichotomyBack T P τ t x, timedDichotomyBack_apply_mem_ker T P τ t x⟩
  have hinj : kerRestrictCLM T P t τ hcomm y_ker = kerRestrictCLM T P t τ hcomm b_ker := by
    apply Subtype.ext
    simp only [kerRestrictCLM_apply]
    exact hTy.trans (evol_timedDichotomyBack hidem hcomm hbij x).symm
  exact congrArg Subtype.val (hbij.injective hinj)

theorem timedDichotomyBack_evol_of_mem_ker {T : ℝ → ℝ → X →L[𝕜] X} {P : ℝ → X →L[𝕜] X} {τ t : ℝ}
    (hidem : P t ∘L P t = P t) (hcomm : P t ∘L T t τ = T t τ ∘L P τ)
    (hbij : Function.Bijective (kerRestrictCLM T P t τ hcomm))
    {v : X} (hv : v ∈ LinearMap.ker (P τ : X →ₗ[𝕜] X)) :
    timedDichotomyBack T P τ t (T t τ v) = v := by
  symm
  refine eq_timedDichotomyBack_of_mem_ker hidem hcomm hbij hv ?_
  have hPtv : P t (T t τ v) = 0 := (kerRestrictCLM T P t τ hcomm ⟨v, hv⟩).2
  rw [sub_apply, one_apply_eq_self, hPtv, sub_zero]

theorem timedDichotomyBack_comp_proj (T : ℝ → ℝ → X →L[𝕜] X) (P : ℝ → X →L[𝕜] X) (τ t : ℝ) :
    timedDichotomyBack T P τ t ∘L P t = 0 := by
  by_cases h : P t ∘L P t = P t ∧
      ∃ hcomm : P t ∘L T t τ = T t τ ∘L P τ, Function.Bijective (kerRestrictCLM T P t τ hcomm)
  · ext x
    symm
    have hP : (1 - P t) (P t x) = 0 := by
      have hid := DFunLike.congr_fun h.1 x
      simp only [ContinuousLinearMap.comp_apply] at hid
      simp [hid]
    exact eq_timedDichotomyBack_of_mem_ker h.1 h.2.choose h.2.choose_spec
      (zero_mem _) (by simp [hP])
  · rw [timedDichotomyBack_eq_zero h, ContinuousLinearMap.zero_comp]

@[simp]
lemma timedDichotomyBack_apply_proj (T : ℝ → ℝ → X →L[𝕜] X) (P : ℝ → X →L[𝕜] X)
    (τ t : ℝ) (x : X) :
    timedDichotomyBack T P τ t (P t x) = 0 :=
  DFunLike.congr_fun (timedDichotomyBack_comp_proj T P τ t) x

lemma timedDichotomyBack_one_sub_proj (T : ℝ → ℝ → X →L[𝕜] X) (P : ℝ → X →L[𝕜] X)
    (τ t : ℝ) (x : X) :
    timedDichotomyBack T P τ t ((1 - P t) x) = timedDichotomyBack T P τ t x := by
  simp [map_sub]

theorem timedDichotomyBack_evol {T : ℝ → ℝ → X →L[𝕜] X} {P : ℝ → X →L[𝕜] X} {τ t : ℝ}
    (hidem_τ : P τ ∘L P τ = P τ) (hidem_t : P t ∘L P t = P t)
    (hcomm : P t ∘L T t τ = T t τ ∘L P τ)
    (hbij : Function.Bijective (kerRestrictCLM T P t τ hcomm)) (x : X) :
    timedDichotomyBack T P τ t (T t τ x) = (1 - P τ) x := by
  conv_lhs => rw [show x = P τ x + (1 - P τ) x by simp]
  have hc := DFunLike.congr_fun hcomm.symm x
  simp only [ContinuousLinearMap.comp_apply] at hc
  rw [map_add, map_add, hc, timedDichotomyBack_apply_proj, zero_add,
    timedDichotomyBack_evol_of_mem_ker hidem_t hcomm hbij (sub_proj_mem_ker hidem_τ x)]

theorem timedDichotomyBack_comp_evol {T : ℝ → ℝ → X →L[𝕜] X} {P : ℝ → X →L[𝕜] X} {τ t : ℝ}
    (hidem_τ : P τ ∘L P τ = P τ) (hidem_t : P t ∘L P t = P t)
    (hcomm : P t ∘L T t τ = T t τ ∘L P τ)
    (hbij : Function.Bijective (kerRestrictCLM T P t τ hcomm)) :
    timedDichotomyBack T P τ t ∘L T t τ = 1 - P τ := by
  ext x; exact timedDichotomyBack_evol hidem_τ hidem_t hcomm hbij x

theorem timedDichotomyBack_self {T : ℝ → ℝ → X →L[𝕜] X} {P : ℝ → X →L[𝕜] X} {t : ℝ}
    (hId : T t t = ContinuousLinearMap.id 𝕜 X) (hidem : P t ∘L P t = P t) :
    timedDichotomyBack T P t t = 1 - P t := by
  have hcomm : P t ∘L T t t = T t t ∘L P t := by
    rw [hId, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  have hbij : Function.Bijective (kerRestrictCLM T P t t hcomm) :=
    ⟨fun u v huv ↦ Subtype.ext (by simpa [hId] using congrArg Subtype.val huv),
     fun v ↦ ⟨v, Subtype.ext (by simp [hId])⟩⟩
  ext x
  exact (eq_timedDichotomyBack_of_mem_ker hidem hcomm hbij (sub_proj_mem_ker hidem x)
    (by simp [hId])).symm

theorem timedDichotomyBack_comp {T : ℝ → ℝ → X →L[𝕜] X} {P : ℝ → X →L[𝕜] X} {r s t : ℝ}
    (hcomp : T t s ∘L T s r = T t r)
    (hidem_s : P s ∘L P s = P s) (hidem_t : P t ∘L P t = P t)
    (hcomm_sr : P s ∘L T s r = T s r ∘L P r)
    (hbij_sr : Function.Bijective (kerRestrictCLM T P s r hcomm_sr))
    (hcomm_ts : P t ∘L T t s = T t s ∘L P s)
    (hbij_ts : Function.Bijective (kerRestrictCLM T P t s hcomm_ts)) :
    timedDichotomyBack T P r s ∘L timedDichotomyBack T P s t = timedDichotomyBack T P r t := by
  have hcomm_tr : P t ∘L T t r = T t r ∘L P r := by
    ext x
    have h1 := DFunLike.congr_fun hcomp x
    simp only [ContinuousLinearMap.comp_apply] at h1 ⊢
    rw [← h1]
    have hts := DFunLike.congr_fun hcomm_ts (T s r x)
    have hsr := DFunLike.congr_fun hcomm_sr x
    have h2 := DFunLike.congr_fun hcomp (P r x)
    simp only [ContinuousLinearMap.comp_apply] at hts hsr h2
    rw [hts, hsr, h2]
  have hker_comp : kerRestrictCLM T P t r hcomm_tr =
      (kerRestrictCLM T P t s hcomm_ts).comp (kerRestrictCLM T P s r hcomm_sr) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, kerRestrictCLM_apply]
    exact (DFunLike.congr_fun hcomp (v : X)).symm
  have hbij_tr : Function.Bijective (kerRestrictCLM T P t r hcomm_tr) := by
    rw [hker_comp]; exact hbij_ts.comp hbij_sr
  ext x
  simp only [ContinuousLinearMap.comp_apply]
  refine eq_timedDichotomyBack_of_mem_ker hidem_t hcomm_tr hbij_tr
    (timedDichotomyBack_apply_mem_ker T P r s _) ?_
  have hcomp_x := DFunLike.congr_fun hcomp
    (timedDichotomyBack T P r s (timedDichotomyBack T P s t x))
  simp only [ContinuousLinearMap.comp_apply] at hcomp_x
  rw [← hcomp_x, evol_timedDichotomyBack hidem_s hcomm_sr hbij_sr]
  have hsub : (1 - P s) (timedDichotomyBack T P s t x) = timedDichotomyBack T P s t x := by
    simp [proj_timedDichotomyBack T P s t x]
  rw [hsub, evol_timedDichotomyBack hidem_t hcomm_ts hbij_ts]

end BackwardEvolution

section SplittingSubspaces

/-- Complementary splitting $X = \mathrm{Ran}\,P \oplus \mathrm{Ran}(\mathrm{Id}_X - P)$ for any
continuous linear projection $P \circ P = P$. -/
theorem isCompl_range_proj_range_complProj {P : X →L[𝕜] X} (hidem : P ∘L P = P) :
    IsCompl (LinearMap.range (P : X →ₗ[𝕜] X))
      (LinearMap.range ((1 - P : X →L[𝕜] X) : X →ₗ[𝕜] X)) := by
  rw [isCompl_iff]
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff_inf_le]
    rintro x ⟨⟨y, rfl⟩, ⟨z, hz⟩⟩
    have hid_z := DFunLike.congr_fun hidem z
    simp only [ContinuousLinearMap.comp_apply] at hid_z
    simp only [ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self] at hz
    have hPz : P (P y) = P (z - P z) := congrArg P hz.symm
    rw [map_sub, hid_z, sub_self] at hPz
    have hid_y := DFunLike.congr_fun hidem y
    simp only [ContinuousLinearMap.comp_apply] at hid_y
    rw [hid_y] at hPz
    simp [hPz]
  · rw [codisjoint_iff_le_sup]
    intro x _
    rw [Submodule.mem_sup]
    exact ⟨P x, ⟨x, rfl⟩, (1 - P) x, ⟨x, rfl⟩, by simp⟩

/-- Range of $\mathrm{Id}_X - P$ equals $\ker P$ for any continuous linear projection
$P \circ P = P$. -/
theorem range_one_sub_proj_eq_ker {P : X →L[𝕜] X} (hidem : P ∘L P = P) :
    LinearMap.range ((1 - P : X →L[𝕜] X) : X →ₗ[𝕜] X) = LinearMap.ker (P : X →ₗ[𝕜] X) := by
  ext x
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self,
    LinearMap.mem_ker]
  refine ⟨?_, fun hx ↦ ⟨x, by simp [hx]⟩⟩
  rintro ⟨y, rfl⟩
  have hid_y := DFunLike.congr_fun hidem y
  simp only [ContinuousLinearMap.comp_apply] at hid_y
  simp [hid_y]

theorem isCompl_range_proj_ker_proj {P : X →L[𝕜] X} (hidem : P ∘L P = P) :
    IsCompl (LinearMap.range (P : X →ₗ[𝕜] X)) (LinearMap.ker (P : X →ₗ[𝕜] X)) := by
  rw [← range_one_sub_proj_eq_ker hidem]
  exact isCompl_range_proj_range_complProj hidem

end SplittingSubspaces

section DichotomyDefsAndProps

variable [CompleteSpace X]

/-- Exponential dichotomy with respect to a timed norm family `pNorm` relative to projections $P$
with constant $D > 0$ and exponents $a < 0 < b$. -/
@[expose] def IsTimedExponentialDichotomyWith (pNorm : ℝ → Seminorm 𝕜 X)
    (T : ℝ → ℝ → X →L[𝕜] X) (P : ℝ → X →L[𝕜] X) (D a b : ℝ) : Prop :=
  0 < D ∧ a < 0 ∧ 0 < b ∧ (∀ t, P t ∘L P t = P t) ∧
    (∀ t τ, τ ≤ t → P t ∘L T t τ = T t τ ∘L P τ) ∧
    (∀ t τ, τ ≤ t → ∀ hcomm : P t ∘L T t τ = T t τ ∘L P τ,
      Function.Bijective (kerRestrictCLM T P t τ hcomm)) ∧
    (∀ t τ, τ ≤ t → ∀ x, pNorm t (T t τ (P τ x)) ≤ D * Real.exp (a * (t - τ)) * pNorm τ x) ∧
    (∀ t τ, τ ≤ t → ∀ x,
      pNorm τ (timedDichotomyBack T P τ t ((1 - P t) x)) ≤ D * Real.exp (-b * (t - τ)) * pNorm t x)

lemma isTimedExponentialDichotomyWith_def (pNorm : ℝ → Seminorm 𝕜 X)
    (T : ℝ → ℝ → X →L[𝕜] X) (P : ℝ → X →L[𝕜] X) (D a b : ℝ) :
    IsTimedExponentialDichotomyWith pNorm T P D a b =
      (0 < D ∧ a < 0 ∧ 0 < b ∧ (∀ t, P t ∘L P t = P t) ∧
        (∀ t τ, τ ≤ t → P t ∘L T t τ = T t τ ∘L P τ) ∧
        (∀ t τ, τ ≤ t → ∀ hcomm : P t ∘L T t τ = T t τ ∘L P τ,
          Function.Bijective (kerRestrictCLM T P t τ hcomm)) ∧
        (∀ t τ, τ ≤ t → ∀ x, pNorm t (T t τ (P τ x)) ≤ D * Real.exp (a * (t - τ)) * pNorm τ x) ∧
        (∀ t τ, τ ≤ t → ∀ x, pNorm τ (timedDichotomyBack T P τ t ((1 - P t) x)) ≤
          D * Real.exp (-b * (t - τ)) * pNorm t x)) := rfl

lemma isTimedExponentialDichotomyWith_iff {pNorm : ℝ → Seminorm 𝕜 X}
    {T : ℝ → ℝ → X →L[𝕜] X} {P : ℝ → X →L[𝕜] X} {D a b : ℝ} :
    IsTimedExponentialDichotomyWith pNorm T P D a b ↔
      0 < D ∧ a < 0 ∧ 0 < b ∧ (∀ t, P t ∘L P t = P t) ∧
        (∀ t τ, τ ≤ t → P t ∘L T t τ = T t τ ∘L P τ) ∧
        (∀ t τ, τ ≤ t → ∀ hcomm : P t ∘L T t τ = T t τ ∘L P τ,
          Function.Bijective (kerRestrictCLM T P t τ hcomm)) ∧
        (∀ t τ, τ ≤ t → ∀ x, pNorm t (T t τ (P τ x)) ≤ D * Real.exp (a * (t - τ)) * pNorm τ x) ∧
        (∀ t τ, τ ≤ t → ∀ x, pNorm τ (timedDichotomyBack T P τ t ((1 - P t) x)) ≤
          D * Real.exp (-b * (t - τ)) * pNorm t x) := Iff.rfl

/-- Existential predicate asserting that `T` admits an exponential dichotomy with respect to
`pNorm`. -/
@[expose] def IsTimedExponentialDichotomy (pNorm : ℝ → Seminorm 𝕜 X)
    (T : ℝ → ℝ → X →L[𝕜] X) : Prop :=
  ∃ P D a b, IsTimedExponentialDichotomyWith pNorm T P D a b

lemma isTimedExponentialDichotomy_def (pNorm : ℝ → Seminorm 𝕜 X) (T : ℝ → ℝ → X →L[𝕜] X) :
    IsTimedExponentialDichotomy pNorm T =
      ∃ P D a b, IsTimedExponentialDichotomyWith pNorm T P D a b := rfl

lemma isTimedExponentialDichotomy_iff {pNorm : ℝ → Seminorm 𝕜 X} {T : ℝ → ℝ → X →L[𝕜] X} :
    IsTimedExponentialDichotomy pNorm T ↔
      ∃ P D a b, IsTimedExponentialDichotomyWith pNorm T P D a b := Iff.rfl

omit [CompleteSpace X] in
private lemma mul_exp_pNorm_le_of_le_one {pNorm : ℝ → Seminorm 𝕜 X} {C ε D' : ℝ}
    (hpC : IsTimedNormFamily pNorm C ε) (hD' : 0 ≤ D') {c r r₀ : ℝ}
    (hc : c ≤ 1) (hr_abs : |r| ≤ |r₀| + 1) (w : X) :
    D' * c * pNorm r w ≤ (D' * C * Real.exp (ε * (|r₀| + 1))) * ‖w‖ := by
  calc D' * c * pNorm r w
      ≤ D' * 1 * pNorm r w :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hD') (apply_nonneg (pNorm r) w)
    _ ≤ D' * (C * Real.exp (ε * |r|) * ‖w‖) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left (hpC.le_mul_exp r w) hD'
    _ ≤ D' * (C * Real.exp (ε * (|r₀| + 1)) * ‖w‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr_abs hpC.nonneg)) hpC.pos.le)
          (norm_nonneg w)) hD'
    _ = (D' * C * Real.exp (ε * (|r₀| + 1))) * ‖w‖ := by ring

omit [CompleteSpace X] in
private lemma tendsto_mul_norm_sub_evol_nhdsGE {pNorm : ℝ → Seminorm 𝕜 X}
    {T : ℝ → ℝ → X →L[𝕜] X} (hT : IsTimedEvolutionFamily pNorm T) (M r₀ : ℝ) (v : X) :
    Tendsto (fun r ↦ M * ‖v - T r r₀ v‖) (𝓝[Ici r₀] r₀) (𝓝 0) := by
  have hc : Tendsto (fun r ↦ T r r₀ v) (𝓝[Ici r₀] r₀) (𝓝 v) := by
    simpa [hT.diag_apply r₀ v] using ((hT.continuousOn_right v r₀) r₀ self_mem_Ici).tendsto
  simpa using (tendsto_const_nhds (x := M)).mul ((tendsto_const_nhds (x := v)).sub hc).norm

namespace IsTimedExponentialDichotomyWith

variable {pNorm : ℝ → Seminorm 𝕜 X} {T : ℝ → ℝ → X →L[𝕜] X} {P : ℝ → X →L[𝕜] X} {D a b : ℝ}
  (hdich : IsTimedExponentialDichotomyWith pNorm T P D a b)

include hdich

lemma D_pos : 0 < D := hdich.1

lemma a_neg : a < 0 := hdich.2.1

lemma b_pos : 0 < b := hdich.2.2.1

lemma idempotent (t : ℝ) : P t ∘L P t = P t := hdich.2.2.2.1 t

lemma comm {t τ : ℝ} (hτt : τ ≤ t) : P t ∘L T t τ = T t τ ∘L P τ := hdich.2.2.2.2.1 t τ hτt

lemma ker_bijective {t τ : ℝ} (hτt : τ ≤ t) (hcomm : P t ∘L T t τ = T t τ ∘L P τ) :
    Function.Bijective (kerRestrictCLM T P t τ hcomm) := hdich.2.2.2.2.2.1 t τ hτt hcomm

lemma forward_bound {t τ : ℝ} (hτt : τ ≤ t) (x : X) :
    pNorm t (T t τ (P τ x)) ≤ D * Real.exp (a * (t - τ)) * pNorm τ x :=
  hdich.2.2.2.2.2.2.1 t τ hτt x

lemma backward_bound {t τ : ℝ} (hτt : τ ≤ t) (x : X) :
    pNorm τ (timedDichotomyBack T P τ t ((1 - P t) x)) ≤ D * Real.exp (-b * (t - τ)) * pNorm t x :=
  hdich.2.2.2.2.2.2.2 t τ hτt x

lemma toIsTimedExponentialDichotomy : IsTimedExponentialDichotomy pNorm T := ⟨P, D, a, b, hdich⟩

/-- Pointwise time-dependent norm bound
$\|T_{\mathrm{back}}(\tau, t) x\|_\tau \le D e^{-b(t - \tau)} \|x\|_t$ for $\tau \le t$. -/
theorem pNorm_timedDichotomyBack_le {t τ : ℝ} (hτt : τ ≤ t) (x : X) :
    pNorm τ (timedDichotomyBack T P τ t x) ≤ D * Real.exp (-b * (t - τ)) * pNorm t x := by
  rw [← timedDichotomyBack_one_sub_proj T P τ t x]
  exact hdich.backward_bound hτt x

/-- Base-norm bound
$\|T_{\mathrm{back}}(\tau, t) x\| \le D C e^{-b(t - \tau) + \varepsilon |t|} \|x\|$ for
$\tau \le t$. -/
theorem norm_timedDichotomyBack_le {C ε : ℝ} (hp : IsTimedNormFamily pNorm C ε)
    {t τ : ℝ} (hτt : τ ≤ t) (x : X) :
    ‖timedDichotomyBack T P τ t x‖ ≤ D * C * Real.exp (-b * (t - τ) + ε * |t|) * ‖x‖ := by
  calc ‖timedDichotomyBack T P τ t x‖
      ≤ pNorm τ (timedDichotomyBack T P τ t x) := hp.norm_le τ _
    _ ≤ D * Real.exp (-b * (t - τ)) * pNorm t x := hdich.pNorm_timedDichotomyBack_le hτt x
    _ ≤ D * Real.exp (-b * (t - τ)) * (C * Real.exp (ε * |t|) * ‖x‖) :=
        mul_le_mul_of_nonneg_left (hp.le_mul_exp t x) (by positivity [hdich.D_pos.le])
    _ = D * C * Real.exp (-b * (t - τ) + ε * |t|) * ‖x‖ := by rw [Real.exp_add]; ring

/-- Operator norm bound
$\|T_{\mathrm{back}}(\tau, t)\| \le D C e^{-b(t - \tau) + \varepsilon |t|}$ for $\tau \le t$. -/
theorem opNorm_timedDichotomyBack_le {C ε : ℝ} (hp : IsTimedNormFamily pNorm C ε)
    {t τ : ℝ} (hτt : τ ≤ t) :
    ‖timedDichotomyBack T P τ t‖ ≤ D * C * Real.exp (-b * (t - τ) + ε * |t|) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity [hdich.D_pos.le, hp.pos.le])
    (hdich.norm_timedDichotomyBack_le hp hτt)

/-- Right-continuity of $t \mapsto P(t) v$ at every $t_0 \in \mathbb{R}$. -/
theorem continuousWithinAt_Ici_proj (hT : IsTimedEvolutionFamily pNorm T)
    (hp : HasTimedNormFamily pNorm) (t₀ : ℝ) (v : X) :
    ContinuousWithinAt (fun t ↦ P t v) (Set.Ici t₀) t₀ := by
  obtain ⟨C, ε, hpC⟩ := hp
  let M : ℝ := D * C * Real.exp (ε * (|t₀| + 1))
  have h_ev : ∀ᶠ t in 𝓝[Ici t₀] t₀,
      ‖P t v - P t₀ v‖ ≤ M * ‖v - T t t₀ v‖ + ‖T t t₀ (P t₀ v) - P t₀ v‖ := by
    filter_upwards [Icc_mem_nhdsGE (lt_add_one t₀)] with t ⟨ht₀t, _⟩
    have hc := DFunLike.congr_fun (hdich.comm ht₀t) v
    simp only [ContinuousLinearMap.comp_apply] at hc
    rw [show P t v - P t₀ v = P t (v - T t t₀ v) + (T t t₀ (P t₀ v) - P t₀ v) by
      rw [map_sub, hc]; abel]
    have hPt_bound : ∀ w : X, pNorm t (P t w) ≤ D * 1 * pNorm t w := fun w ↦ by
      have hf := hdich.forward_bound (t := t) (τ := t) le_rfl w
      simpa [hT.diag_apply t (P t w)] using hf
    have ht_abs : |t| ≤ |t₀| + 1 :=
      abs_le.mpr ⟨by linarith [neg_abs_le t₀], by linarith [le_abs_self t₀]⟩
    exact (norm_add_le _ _).trans (add_le_add_left ((hpC.norm_le t _).trans
      ((hPt_bound _).trans (mul_exp_pNorm_le_of_le_one hpC hdich.D_pos.le le_rfl ht_abs _))) _)
  have h2_lim : Tendsto (fun t ↦ ‖T t t₀ (P t₀ v) - P t₀ v‖) (𝓝[Ici t₀] t₀) (𝓝 0) := by
    have hc : Tendsto (fun t ↦ T t t₀ (P t₀ v)) (𝓝[Ici t₀] t₀) (𝓝 (P t₀ v)) := by
      simpa [hT.diag_apply t₀ (P t₀ v)] using
        ((hT.continuousOn_right (P t₀ v) t₀) t₀ self_mem_Ici).tendsto
    simpa using (hc.sub (tendsto_const_nhds (x := P t₀ v))).norm
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) h_ev
    (by simpa using (tendsto_mul_norm_sub_evol_nhdsGE hT M t₀ v).add h2_lim))

/-- Right-continuity of $r \mapsto T(t, r) P(r) v$ at any $r_0 < t$. -/
theorem continuousWithinAt_Ici_evol_proj (hT : IsTimedEvolutionFamily pNorm T)
    (hp : HasTimedNormFamily pNorm) {t r₀ : ℝ} (hr₀t : r₀ < t) (v : X) :
    ContinuousWithinAt (fun r ↦ T t r (P r v)) (Set.Ici r₀) r₀ := by
  obtain ⟨C, ε, hpC⟩ := hp
  let M : ℝ := D * C * Real.exp (ε * (|r₀| + 1))
  have h_ev : ∀ᶠ r in 𝓝[Ici r₀] r₀,
      ‖T t r (P r v) - T t r₀ (P r₀ v)‖ ≤ M * ‖v - T r r₀ v‖ := by
    filter_upwards [Ico_mem_nhdsGE (lt_min hr₀t (lt_add_one r₀))] with r ⟨hr₀r, hr_min⟩
    have hrt : r ≤ t := (hr_min.trans_le (min_le_left _ _)).le
    have hrr₁ : r ≤ r₀ + 1 := (hr_min.trans_le (min_le_right _ _)).le
    have hc := DFunLike.congr_fun (hdich.comm hr₀r) v
    simp only [ContinuousLinearMap.comp_apply] at hc
    rw [show T t r (P r v) - T t r₀ (P r₀ v) = T t r (P r (v - T r r₀ v)) by
      rw [map_sub, map_sub, hc, hT.comp_apply hr₀r hrt (P r₀ v)]]
    have hr_abs : |r| ≤ |r₀| + 1 :=
      abs_le.mpr ⟨by linarith [neg_abs_le r₀], by linarith [le_abs_self r₀]⟩
    have hexp_le : Real.exp (a * (t - r)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hdich.a_neg.le (sub_nonneg.mpr hrt))
    exact (hpC.norm_le t _).trans ((hdich.forward_bound hrt _).trans
      (mul_exp_pNorm_le_of_le_one hpC hdich.D_pos.le hexp_le hr_abs _))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) h_ev
    (tendsto_mul_norm_sub_evol_nhdsGE hT M r₀ v))

/-- Right-continuity of $r \mapsto T_{\mathrm{back}}(t, r) v$ at any $r_0 \ge t$. -/
theorem continuousWithinAt_Ici_timedDichotomyBack (hT : IsTimedEvolutionFamily pNorm T)
    (hp : HasTimedNormFamily pNorm) {t r₀ : ℝ} (htr₀ : t ≤ r₀) (v : X) :
    ContinuousWithinAt (fun r ↦ timedDichotomyBack T P t r v) (Set.Ici r₀) r₀ := by
  obtain ⟨C, ε, hpC⟩ := hp
  let M : ℝ := D * C * Real.exp (ε * (|r₀| + 1))
  have h_ev : ∀ᶠ r in 𝓝[Ici r₀] r₀,
      ‖timedDichotomyBack T P t r v - timedDichotomyBack T P t r₀ v‖ ≤ M * ‖v - T r r₀ v‖ := by
    filter_upwards [Icc_mem_nhdsGE (lt_add_one r₀)] with r ⟨hr₀r, _⟩
    have htr : t ≤ r := htr₀.trans hr₀r
    let w₀ : X := timedDichotomyBack T P t r₀ v
    let w : X := timedDichotomyBack T P t r v
    have hw_ker : w - w₀ ∈ LinearMap.ker (P t : X →ₗ[𝕜] X) :=
      sub_mem (timedDichotomyBack_apply_mem_ker T P t r v)
        (timedDichotomyBack_apply_mem_ker T P t r₀ v)
    have hTrw : T r t w = (1 - P r) v :=
      evol_timedDichotomyBack (hdich.idempotent r) (hdich.comm htr)
        (hdich.ker_bijective htr (hdich.comm htr)) v
    have hTrw₀ : T r t w₀ = (1 - P r) (T r r₀ v) := by
      have hcomp := hT.comp_apply htr₀ hr₀r w₀
      have hr₀w₀ : T r₀ t w₀ = (1 - P r₀) v :=
        evol_timedDichotomyBack (hdich.idempotent r₀) (hdich.comm htr₀)
          (hdich.ker_bijective htr₀ (hdich.comm htr₀)) v
      have hc := DFunLike.congr_fun (hdich.comm hr₀r) v
      simp only [ContinuousLinearMap.comp_apply] at hc
      rw [← hcomp, hr₀w₀, sub_apply, one_apply_eq_self, sub_apply, one_apply_eq_self, map_sub, hc]
    have hTdiff : T r t (w - w₀) = (1 - P r) ((1 - P r) (v - T r r₀ v)) := by
      rw [sub_proj_idem (hdich.idempotent r), map_sub, hTrw, hTrw₀, map_sub]
    have hdiff_eq : w - w₀ = timedDichotomyBack T P t r ((1 - P r) (v - T r r₀ v)) :=
      eq_timedDichotomyBack_of_mem_ker (hdich.idempotent r) (hdich.comm htr)
        (hdich.ker_bijective htr (hdich.comm htr)) hw_ker hTdiff
    change ‖w - w₀‖ ≤ M * ‖v - T r r₀ v‖
    rw [hdiff_eq]
    have hr_abs : |r| ≤ |r₀| + 1 :=
      abs_le.mpr ⟨by linarith [neg_abs_le r₀], by linarith [le_abs_self r₀]⟩
    have hexp_le : Real.exp (-b * (r - t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdich.b_pos.le) (sub_nonneg.mpr htr))
    exact (hpC.norm_le t _).trans ((hdich.backward_bound htr _).trans
      (mul_exp_pNorm_le_of_le_one hpC hdich.D_pos.le hexp_le hr_abs _))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) h_ev
    (tendsto_mul_norm_sub_evol_nhdsGE hT M r₀ v))

/-- Strong measurability of $r \mapsto \mathbf{1}_{(-\infty, t)}(r) T(t, r) P(r) v$ on
$\mathbb{R}$. -/
theorem stronglyMeasurable_evol_proj (hT : IsTimedEvolutionFamily pNorm T)
    (hp : HasTimedNormFamily pNorm) (t : ℝ) (v : X) :
    StronglyMeasurable (fun r : ℝ ↦ if r < t then T t r (P r v) else 0) := by
  refine stronglyMeasurable_of_continuousWithinAt_Ici fun r₀ ↦ ?_
  by_cases hr₀ : r₀ < t
  · have hev : (fun r ↦ if r < t then T t r (P r v) else 0) =ᶠ[𝓝[Ici r₀] r₀]
        fun r ↦ T t r (P r v) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr₀)] with r (hr : r < t); simp [hr]
    exact (hdich.continuousWithinAt_Ici_evol_proj hT hp hr₀ v).congr_of_eventuallyEq
      hev (by simp [hr₀])
  · have hev : (fun r ↦ if r < t then T t r (P r v) else 0) =ᶠ[𝓝[Ici r₀] r₀] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : r₀ ≤ r)
      simp [not_lt.mpr ((not_lt.mp hr₀).trans hr)]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [hr₀])

/-- Strong measurability of $r \mapsto \mathbf{1}_{[t, \infty)}(r) T_{\mathrm{back}}(t, r) v$ on
$\mathbb{R}$. -/
theorem stronglyMeasurable_timedDichotomyBack (hT : IsTimedEvolutionFamily pNorm T)
    (hp : HasTimedNormFamily pNorm) (t : ℝ) (v : X) :
    StronglyMeasurable (fun r : ℝ ↦ if t ≤ r then timedDichotomyBack T P t r v else 0) := by
  refine stronglyMeasurable_of_continuousWithinAt_Ici fun r₀ ↦ ?_
  by_cases hr₀ : t ≤ r₀
  · have hev : (fun r ↦ if t ≤ r then timedDichotomyBack T P t r v else 0) =ᶠ[𝓝[Ici r₀] r₀]
        fun r ↦ timedDichotomyBack T P t r v := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : r₀ ≤ r); simp [hr₀.trans hr]
    exact (hdich.continuousWithinAt_Ici_timedDichotomyBack hT hp hr₀ v).congr_of_eventuallyEq
      hev (by simp [hr₀])
  · have hev : (fun r ↦ if t ≤ r then timedDichotomyBack T P t r v else 0) =ᶠ[𝓝[Ici r₀] r₀]
        fun _ ↦ 0 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.mp hr₀))] with r (hr : r < t)
      simp [not_le.mpr hr]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [hr₀])

end IsTimedExponentialDichotomyWith

end DichotomyDefsAndProps

end ExponentialDichotomy

/-! ### 2. Non-vacuity benchmark witnesses -/

section NonVacuityWitnesses

variable (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma continuousOn_ofReal_exp_mul_sub' (c τ : ℝ) (v : X) (s : Set ℝ) :
    ContinuousOn (fun t ↦ (Real.exp (c * (t - τ)) : 𝕜) • v) s :=
  ((RCLike.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))).smul
    continuous_const).continuousOn

private lemma continuousOn_ofReal_exp_mul_sub_symm' (c τ : ℝ) (v : X) (s : Set ℝ) :
    ContinuousOn (fun t ↦ (Real.exp (c * (τ - t)) : 𝕜) • v) s :=
  ((RCLike.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))).smul
    continuous_const).continuousOn

/-- For $r > 0$, `expContractionTimedEvol 𝕜 X r` admits an exponential dichotomy with $P = 1$,
$D = 1$, $a = -r$, and $b = 1$. -/
theorem isTimedExponentialDichotomyWith_expContractionTimedEvol [CompleteSpace X] {r : ℝ}
    (hr : 0 < r) :
    IsTimedExponentialDichotomyWith (constTimedNormFamily 𝕜 X)
      (expContractionTimedEvol 𝕜 X r) (fun _ ↦ 1) 1 (-r) 1 := by
  refine ⟨zero_lt_one, neg_lt_zero.mpr hr, zero_lt_one, fun _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun t τ _ hcomm ↦ ⟨fun u v _ ↦ Subtype.ext ?_, fun v ↦ ⟨v, Subtype.ext ?_⟩⟩,
    fun t τ _ x ↦ ?_, fun t τ _ x ↦ ?_⟩
  · have hu : (u : X) = 0 := by simpa [LinearMap.mem_ker] using u.2
    have hv : (v : X) = 0 := by simpa [LinearMap.mem_ker] using v.2
    exact hu.trans hv.symm
  · have hv : (v : X) = 0 := by simpa [LinearMap.mem_ker] using v.2
    rw [kerRestrictCLM_apply, expContractionTimedEvol_apply, hv, smul_zero]
  · simp [expContractionTimedEvol_apply, norm_smul, abs_of_pos (Real.exp_pos _)]
  · simp only [sub_self, zero_apply, map_zero, constTimedNormFamily_apply]
    positivity

theorem isTimedExponentialDichotomy_expContractionTimedEvol [CompleteSpace X] {r : ℝ}
    (hr : 0 < r) :
    IsTimedExponentialDichotomy (constTimedNormFamily 𝕜 X) (expContractionTimedEvol 𝕜 X r) :=
  ⟨fun _ ↦ 1, 1, -r, 1, isTimedExponentialDichotomyWith_expContractionTimedEvol 𝕜 X hr⟩

/-- Hyperbolic splitting evolution family on $X \times X$ given by
$T(t, \tau)(x_1, x_2) = (e^{-(t - \tau)} x_1, e^{t - \tau} x_2)$. -/
@[expose] noncomputable def splitHyperbolicTimedEvol (t τ : ℝ) : (X × X) →L[𝕜] (X × X) :=
  ((Real.exp (-(t - τ)) : 𝕜) • ContinuousLinearMap.fst 𝕜 X X).prod
    ((Real.exp (t - τ) : 𝕜) • ContinuousLinearMap.snd 𝕜 X X)

lemma splitHyperbolicTimedEvol_def (t τ : ℝ) :
    splitHyperbolicTimedEvol 𝕜 X t τ =
      ((Real.exp (-(t - τ)) : 𝕜) • ContinuousLinearMap.fst 𝕜 X X).prod
        ((Real.exp (t - τ) : 𝕜) • ContinuousLinearMap.snd 𝕜 X X) := rfl

@[simp, grind =]
lemma splitHyperbolicTimedEvol_apply (t τ : ℝ) (p : X × X) :
    splitHyperbolicTimedEvol 𝕜 X t τ p =
      ((Real.exp (-(t - τ)) : 𝕜) • p.1, (Real.exp (t - τ) : 𝕜) • p.2) := rfl

/-- Constant projection $P(t)(x_1, x_2) = (x_1, 0)$ onto the stable factor of $X \times X$. -/
@[expose] def splitHyperbolicProj (_t : ℝ) : (X × X) →L[𝕜] (X × X) :=
  (ContinuousLinearMap.fst 𝕜 X X).prod 0

lemma splitHyperbolicProj_def (t : ℝ) :
    splitHyperbolicProj 𝕜 X t = (ContinuousLinearMap.fst 𝕜 X X).prod 0 := rfl

@[simp, grind =]
lemma splitHyperbolicProj_apply (t : ℝ) (p : X × X) :
    splitHyperbolicProj 𝕜 X t p = (p.1, 0) := rfl

theorem splitHyperbolicProj_ne_zero [Nontrivial X] (t : ℝ) :
    splitHyperbolicProj 𝕜 X t ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  intro h0
  have h := DFunLike.congr_fun h0 (v, 0)
  simp only [splitHyperbolicProj_apply, zero_apply] at h
  exact hv (congrArg Prod.fst h)

theorem splitHyperbolicProj_ne_one [Nontrivial X] (t : ℝ) :
    splitHyperbolicProj 𝕜 X t ≠ 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  intro h1
  have h := DFunLike.congr_fun h1 (0, v)
  simp only [splitHyperbolicProj_apply, one_apply_eq_self] at h
  exact hv (congrArg Prod.snd h).symm

/-- `splitHyperbolicTimedEvol 𝕜 X` is a timed evolution family with constants $K = 1$ and $a = 1$
for `constTimedNormFamily 𝕜 (X × X)`. -/
theorem isTimedEvolutionFamilyWith_splitHyperbolicTimedEvol :
    IsTimedEvolutionFamilyWith (constTimedNormFamily 𝕜 (X × X))
      (splitHyperbolicTimedEvol 𝕜 X) 1 1 := by
  refine ⟨zero_lt_one, zero_lt_one, fun t ↦ by ext p <;> simp, fun t s τ _ _ ↦ ?_,
    fun p τ ↦ ⟨?_, ?_⟩, fun t τ hτt p ↦ ?_⟩
  · ext p <;>
    · simp only [ContinuousLinearMap.comp_apply, splitHyperbolicTimedEvol_apply, smul_smul,
        ← RCLike.ofReal_mul, ← Real.exp_add]
      congr 3; ring
  · simpa [neg_sub_left] using
      (continuousOn_ofReal_exp_mul_sub' 𝕜 X (-1) τ p.1 _).prodMk
        (continuousOn_ofReal_exp_mul_sub' 𝕜 X 1 τ p.2 _)
  · simpa [neg_sub] using
      (continuousOn_ofReal_exp_mul_sub_symm' 𝕜 X (-1) τ p.1 _).prodMk
        (continuousOn_ofReal_exp_mul_sub_symm' 𝕜 X 1 τ p.2 _)
  · simp only [constTimedNormFamily_apply, splitHyperbolicTimedEvol_apply, Prod.norm_def,
      norm_smul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _), one_mul]
    have hexp_le : Real.exp (-(t - τ)) ≤ Real.exp (t - τ) := Real.exp_le_exp.mpr (by linarith)
    exact max_le
      ((mul_le_mul_of_nonneg_right hexp_le (norm_nonneg p.1)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le))
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)

theorem isTimedEvolutionFamily_splitHyperbolicTimedEvol :
    IsTimedEvolutionFamily (constTimedNormFamily 𝕜 (X × X)) (splitHyperbolicTimedEvol 𝕜 X) :=
  (isTimedEvolutionFamilyWith_splitHyperbolicTimedEvol 𝕜 X).toIsTimedEvolutionFamily

/-- `splitHyperbolicTimedEvol 𝕜 X` admits an exponential dichotomy with nontrivial projections
`splitHyperbolicProj 𝕜 X` and constants $D = 1$, $a = -1$, $b = 1$. -/
theorem isTimedExponentialDichotomyWith_splitHyperbolicTimedEvol [CompleteSpace X] :
    IsTimedExponentialDichotomyWith (constTimedNormFamily 𝕜 (X × X))
      (splitHyperbolicTimedEvol 𝕜 X) (splitHyperbolicProj 𝕜 X) 1 (-1) 1 := by
  have hidem : ∀ t, splitHyperbolicProj 𝕜 X t ∘L splitHyperbolicProj 𝕜 X t =
      splitHyperbolicProj 𝕜 X t := fun t ↦ by ext p <;> simp
  have hcomm : ∀ t τ, splitHyperbolicProj 𝕜 X t ∘L splitHyperbolicTimedEvol 𝕜 X t τ =
      splitHyperbolicTimedEvol 𝕜 X t τ ∘L splitHyperbolicProj 𝕜 X τ := fun t τ ↦ by
    ext p <;> simp
  have hbij : ∀ t τ, ∀ hc : splitHyperbolicProj 𝕜 X t ∘L splitHyperbolicTimedEvol 𝕜 X t τ =
      splitHyperbolicTimedEvol 𝕜 X t τ ∘L splitHyperbolicProj 𝕜 X τ,
      Function.Bijective (kerRestrictCLM (splitHyperbolicTimedEvol 𝕜 X)
        (splitHyperbolicProj 𝕜 X) t τ hc) := by
    intro t τ hc
    refine ⟨fun u v huv ↦ Subtype.ext ?_, fun w ↦ ?_⟩
    · have hval : splitHyperbolicTimedEvol 𝕜 X t τ u.1 =
          splitHyperbolicTimedEvol 𝕜 X t τ v.1 := congrArg Subtype.val huv
      have hu2 := u.2
      have hv2 := v.2
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, splitHyperbolicProj_apply,
        Prod.mk_eq_zero, and_true] at hu2 hv2
      have h2 : (Real.exp (t - τ) : 𝕜) • u.1.2 = (Real.exp (t - τ) : 𝕜) • v.1.2 :=
        congrArg Prod.snd hval
      have hne : (Real.exp (t - τ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      exact Prod.ext (hu2.trans hv2.symm) (smul_right_injective X hne h2)
    · have hw2 := w.2
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, splitHyperbolicProj_apply,
        Prod.mk_eq_zero, and_true] at hw2
      refine ⟨⟨(0, (Real.exp (-(t - τ)) : 𝕜) • w.1.2), by simp⟩,
        Subtype.ext (Prod.ext (by simp [hw2]) ?_)⟩
      simp only [kerRestrictCLM_apply, splitHyperbolicTimedEvol_apply, smul_smul,
        ← RCLike.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, RCLike.ofReal_one,
        one_smul]
  refine ⟨zero_lt_one, by norm_num, zero_lt_one, hidem, fun t τ _ ↦ hcomm t τ,
    fun t τ _ hc ↦ hbij t τ hc, fun t τ _ p ↦ ?_, fun t τ _ p ↦ ?_⟩
  · simp only [constTimedNormFamily_apply, splitHyperbolicProj_apply,
      splitHyperbolicTimedEvol_apply, smul_zero, Prod.norm_def, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (Real.exp_pos _), norm_zero, one_mul, neg_mul]
    exact max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le) (by positivity)
  · have hback : timedDichotomyBack (splitHyperbolicTimedEvol 𝕜 X) (splitHyperbolicProj 𝕜 X)
        τ t ((1 - splitHyperbolicProj 𝕜 X t) p) = (0, (Real.exp (-(t - τ)) : 𝕜) • p.2) := by
      symm
      refine eq_timedDichotomyBack_of_mem_ker (hidem t) (hcomm t τ)
        (hbij t τ (hcomm t τ)) (by simp) ?_
      ext
      · simp
      · simp only [splitHyperbolicTimedEvol_apply, smul_smul, ← RCLike.ofReal_mul,
          ← Real.exp_add, sub_apply, one_apply_eq_self, splitHyperbolicProj_apply,
          Prod.snd_sub, sub_zero, add_neg_cancel, Real.exp_zero, RCLike.ofReal_one, one_smul]
    rw [hback]
    simp only [constTimedNormFamily_apply, Prod.norm_def, norm_zero, norm_smul,
      RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _), one_mul]
    rw [show -(t - τ) = -1 * (t - τ) by ring]
    exact max_le (by positivity)
      (mul_le_mul_of_nonneg_left (le_max_right ‖p.1‖ ‖p.2‖) (Real.exp_pos _).le)

theorem isTimedExponentialDichotomy_splitHyperbolicTimedEvol [CompleteSpace X] :
    IsTimedExponentialDichotomy (constTimedNormFamily 𝕜 (X × X))
      (splitHyperbolicTimedEvol 𝕜 X) :=
  ⟨splitHyperbolicProj 𝕜 X, 1, -1, 1,
    isTimedExponentialDichotomyWith_splitHyperbolicTimedEvol 𝕜 X⟩

end NonVacuityWitnesses

end PaperLib.Dynamics
