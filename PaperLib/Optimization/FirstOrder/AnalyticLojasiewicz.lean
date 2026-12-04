/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.PowerField.AnalyticTame
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Multivariate Real-Analytic Łojasiewicz Gradient Inequality and Gradient Descent Convergence

Establishes the multivariate real-analytic Łojasiewicz gradient inequality via `ℝ_an`-definable
level-set minimization and Puiseux curve asymptotics, together with Absil–Mahony–Andrews full
convergence for constant-stepsize gradient descent on coercive real-analytic objectives over
finite-dimensional real inner product spaces.

## Main declarations

- `Optimization.exists_lojasiewicz_gradient_inequality_of_analyticAt`: for any finite-dimensional
  real inner product space `E` and `L : E → ℝ` real-analytic at `x₀`, there exist
  `θ ∈ Set.Ico (1 / 2 : ℝ) 1`, `C > 0`, and `r > 0` such that
  `|L x - L x₀| ^ θ ≤ C * ‖gradient L x‖` on `Metric.ball x₀ r`.
- `Optimization.gradientDescentIter`, `Optimization.gradientDescentIter_def`,
  `Optimization.gradientDescentIter_zero`, `Optimization.gradientDescentIter_succ`,
  `Optimization.gradientDescentIter_add`: constant-stepsize gradient descent trajectory and API.
- `Optimization.exists_stepsize_converges_gradientDescentIter_of_analytic`: Absil–Mahony–Andrews
  convergence theorem for coercive real-analytic objectives.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Section 1: Multivariate Real-Analytic Łojasiewicz Gradient Inequality -/

section MultivariateLojasiewicz

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ t ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hc := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
  simpa [Real.zero_rpow hp.ne'] using hc.mono_left nhdsWithin_le_nhds

private lemma exists_limit_of_isPuiseuxAtZero_bdd {h : ℝ → ℝ} {M : ℝ}
    (hh : Real.IsPuiseuxAtZero h) (hbdd : ∀ᶠ t : ℝ in 𝓝[>] 0, |h t| ≤ M) :
    ∃ L : ℝ, Tendsto h (𝓝[>] 0) (𝓝 L) := by
  by_cases h0 : h =ᶠ[𝓝[>] 0] 0
  · exact ⟨0, tendsto_const_nhds.congr' (h0.mono fun _ ht ↦ ht.symm)⟩
  · obtain ⟨q, c, hc_ne, hlim, _, _⟩ := hh.eventually_hasDerivAt_and_tendsto_logDeriv h0
    rcases lt_trichotomy (q : ℝ) 0 with hq_neg | hq_zero | hq_pos
    · exfalso
      have hp : 0 < -(q : ℝ) := neg_pos.2 hq_neg
      have h1 : Tendsto (fun t : ℝ ↦ |h t / t ^ (q : ℝ)|) (𝓝[>] 0) (𝓝 |c|) := hlim.abs
      have h2 : Tendsto (fun t : ℝ ↦ |h t / t ^ (q : ℝ)|) (𝓝[>] 0) (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
          (by simpa using (tendsto_rpow_nhdsGT_zero hp).const_mul M)
        filter_upwards [hbdd, self_mem_nhdsWithin] with t ht ht0
        have hrq : (t ^ (q : ℝ))⁻¹ = t ^ (-(q : ℝ)) := (Real.rpow_neg ht0.le (q : ℝ)).symm
        rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.2 (Real.rpow_pos_of_pos ht0 _)), hrq]
        exact mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg ht0.le _)
      exact abs_ne_zero.2 hc_ne (tendsto_nhds_unique h1 h2)
    · exact ⟨c, by simpa [hq_zero] using hlim⟩
    · refine ⟨0, ?_⟩
      simpa using ((hlim.mul (tendsto_rpow_nhdsGT_zero hq_pos)).congr' <| by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact div_mul_cancel₀ (h t) (Real.rpow_pos_of_pos ht _).ne')

private lemma exists_deriv_bound_of_isPuiseuxAtZero_tendsto_zero {h : ℝ → ℝ}
    (hh : Real.IsPuiseuxAtZero h) (hlim0 : Tendsto h (𝓝[>] 0) (𝓝 0))
    (hnz : ¬ h =ᶠ[𝓝[>] 0] 0) :
    ∃ (q : ℚ) (M : ℝ), 0 < (q : ℝ) ∧ 0 < M ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, HasDerivAt h (deriv h t) t ∧
        |deriv h t| ≤ M * t ^ ((q : ℝ) - 1) := by
  obtain ⟨q, c, hc_ne, hlim_c, hderiv_ev, hlog_lim⟩ :=
    hh.eventually_hasDerivAt_and_tendsto_logDeriv hnz
  have hq_pos : 0 < (q : ℝ) := by
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with hq0 | hq_neg
    · have hlim_c' : Tendsto h (𝓝[>] 0) (𝓝 c) := by simpa [hq0] using hlim_c
      exact hc_ne (tendsto_nhds_unique hlim_c' hlim0)
    · have hp : 0 < -(q : ℝ) := neg_pos.2 hq_neg
      have hmul : Tendsto (fun t : ℝ ↦ h t * t ^ (-(q : ℝ))) (𝓝[>] 0) (𝓝 (0 * 0)) :=
        hlim0.mul (tendsto_rpow_nhdsGT_zero hp)
      have heq : Tendsto (fun t : ℝ ↦ h t / t ^ (q : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hmul.congr' <| by
          filter_upwards [self_mem_nhdsWithin] with t ht
          rw [Real.rpow_neg ht.le, div_eq_mul_inv])
      exact hc_ne (tendsto_nhds_unique hlim_c heq)
  have h_ne : ∀ᶠ t : ℝ in 𝓝[>] 0, h t ≠ 0 := by
    filter_upwards [hlim_c.eventually_ne hc_ne, self_mem_nhdsWithin] with t ht _ h0
    exact ht (by simp [h0])
  have hd_lim : Tendsto (fun t : ℝ ↦ deriv h t / t ^ ((q : ℝ) - 1)) (𝓝[>] 0)
      (𝓝 ((q : ℝ) * c)) := by
    refine (hlog_lim.mul hlim_c).congr' ?_
    filter_upwards [h_ne, self_mem_nhdsWithin] with t hne ht0
    have hrpow : t ^ ((q : ℝ) - 1) = t ^ (q : ℝ) * t⁻¹ := Real.rpow_sub_one ht0.ne' (q : ℝ)
    have hrpos : t ^ (q : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
    have ht_ne : t ≠ 0 := ht0.ne'
    rw [hrpow]
    field_simp [hne, hrpos, ht_ne]
  refine ⟨q, |(q : ℝ) * c| + 1, hq_pos, by positivity, ?_⟩
  filter_upwards [hderiv_ev,
    hd_lim.abs.eventually (Iio_mem_nhds (lt_add_one |(q : ℝ) * c|)),
    self_mem_nhdsWithin] with t hd hlt ht0
  refine ⟨hd, ?_⟩
  have hrpos : 0 < t ^ ((q : ℝ) - 1) := Real.rpow_pos_of_pos ht0 _
  rw [abs_div, abs_of_pos hrpos, div_lt_iff₀ hrpos] at hlt
  exact hlt.le

private lemma isDefinable_levelSetMin {D : Real.OMinimalStructure} {d : ℕ}
    {B : Set (Fin d → ℝ)} {F gSq : (Fin d → ℝ) → ℝ} (t₁ : ℝ)
    (hF : D.IsDefinableFun B F) (hg : D.IsDefinableFun B gSq) :
    D.IsDefinable {z : Fin (1 + d) → ℝ |
      0 < Real.OMinimalStructure.splitLeft z 0 ∧
      Real.OMinimalStructure.splitLeft z 0 < t₁ ∧
      Real.OMinimalStructure.splitRight z ∈ B ∧
      F (Real.OMinimalStructure.splitRight z) = Real.OMinimalStructure.splitLeft z 0 ∧
      ∀ u : Fin d → ℝ, (u ∈ B ∧ F u = Real.OMinimalStructure.splitLeft z 0) →
        gSq (Real.OMinimalStructure.splitRight z) ≤ gSq u} := by
  open Real.OMinimalStructure in
  have hB : D.IsDefinable B := hF.definable_domain
  let V₁ : Set (Fin (1 + d) → ℝ) := {z | splitRight z ∈ B}
  have hV₁ : D.IsDefinable V₁ := hB.preimage_splitRight
  have hmapR₁ : D.IsDefinableMap V₁ splitRight :=
    ⟨hV₁, fun j ↦ IsDefinableFun.proj hV₁ (Fin.natAdd 1 j)⟩
  have hFR₁ : D.IsDefinableFun V₁ (fun z ↦ F (splitRight z)) :=
    hF.comp_map hmapR₁ fun _ hz ↦ hz
  have ht₁_proj : D.IsDefinableFun V₁ (fun z ↦ splitLeft z 0) :=
    IsDefinableFun.proj hV₁ (Fin.castAdd d 0)
  have hEq₁ : D.IsDefinable
      {z : Fin (1 + d) → ℝ | splitRight z ∈ B ∧ F (splitRight z) = splitLeft z 0} :=
    IsDefinable.eq_fun hFR₁ ht₁_proj
  have hIoo : D.IsDefinable {z : Fin (1 + d) → ℝ | 0 < splitLeft z 0 ∧ splitLeft z 0 < t₁} :=
    (IsDefinable.const_lt_coord D 0 (Fin.castAdd d 0)).inter
      (IsDefinable.coord_lt_const D (Fin.castAdd d 0) t₁)
  let V₂ : Set (Fin ((1 + d) + d) → ℝ) :=
    {q | splitRight (splitLeft q) ∈ B ∧ splitRight q ∈ B}
  have hV₂ : D.IsDefinable V₂ := hV₁.preimage_splitLeft.inter hB.preimage_splitRight
  have hmap_y : D.IsDefinableMap V₂ (fun q ↦ splitRight (splitLeft q)) :=
    ⟨hV₂, fun j ↦ IsDefinableFun.proj hV₂ (Fin.castAdd d (Fin.natAdd 1 j))⟩
  have hmap_u : D.IsDefinableMap V₂ splitRight :=
    ⟨hV₂, fun j ↦ IsDefinableFun.proj hV₂ (Fin.natAdd (1 + d) j)⟩
  have hFu : D.IsDefinableFun V₂ (fun q ↦ F (splitRight q)) :=
    hF.comp_map hmap_u fun _ hq ↦ hq.2
  have ht₂ : D.IsDefinableFun V₂ (fun q ↦ splitLeft (splitLeft q) 0) :=
    IsDefinableFun.proj hV₂ (Fin.castAdd d (Fin.castAdd d 0))
  have hgy : D.IsDefinableFun V₂ (fun q ↦ gSq (splitRight (splitLeft q))) :=
    hg.comp_map hmap_y fun _ hq ↦ hq.1
  have hgu : D.IsDefinableFun V₂ (fun q ↦ gSq (splitRight q)) :=
    hg.comp_map hmap_u fun _ hq ↦ hq.2
  have hPrem₂ : D.IsDefinable
      {q : Fin ((1 + d) + d) → ℝ | q ∈ V₂ ∧ F (splitRight q) = splitLeft (splitLeft q) 0} :=
    IsDefinable.eq_fun hFu ht₂
  have hConc₂ : D.IsDefinable
      {q : Fin ((1 + d) + d) → ℝ |
        q ∈ V₂ ∧ gSq (splitRight (splitLeft q)) ≤ gSq (splitRight q)} :=
    IsDefinable.le_fun hgy hgu
  have hForall : D.IsDefinable {z : Fin (1 + d) → ℝ |
      ∀ u : Fin d → ℝ, (Fin.append z u ∈ V₂ ∧ F u = splitLeft z 0) →
        (Fin.append z u ∈ V₂ ∧ gSq (splitRight z) ≤ gSq u)} := by
    refine (hPrem₂.compl.union hConc₂).forall_append.of_eq (Set.ext fun z ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, splitLeft_append, splitRight_append,
      or_iff_not_imp_left, not_not]
  refine (hIoo.inter (hEq₁.inter hForall)).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_inter_iff, mem_ofPred_eq, V₂, splitLeft_append, splitRight_append]
  refine ⟨fun ⟨⟨ht0, htt1⟩, ⟨hzB, hFz⟩, hall⟩ ↦ ⟨ht0, htt1, hzB, hFz, fun u ⟨huB, hFu_eq⟩ ↦
      (hall u ⟨⟨hzB, huB⟩, hFu_eq⟩).2⟩,
    fun ⟨ht0, htt1, hzB, hFz, hall⟩ ↦ ⟨⟨ht0, htt1⟩, ⟨hzB, hFz⟩, fun u ⟨⟨_, huB⟩, hFu_eq⟩ ↦
      ⟨⟨hzB, huB⟩, hall u ⟨huB, hFu_eq⟩⟩⟩⟩

private lemma compactBox_neg_eq_closedBall {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.compactBox (fun _ : Fin d ↦ -δ) (fun _ : Fin d ↦ δ) =
      Metric.closedBall (0 : Fin d → ℝ) δ := by
  ext y
  rw [Real.mem_compactBox_iff, Metric.mem_closedBall, dist_pi_le_iff hδ]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_le]

private lemma norm_gradient_sq_euclidean_eq {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : Fin d → ℝ) :
    ‖gradient f ((EuclideanSpace.equiv (Fin d) ℝ).symm y)‖ ^ 2 =
      ∑ i : Fin d,
        (fderiv ℝ (f ∘ (EuclideanSpace.equiv (Fin d) ℝ).symm) y (Pi.single i 1)) ^ 2 := by
  let clm := (EuclideanSpace.equiv (Fin d) ℝ).symm
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfderiv : fderiv ℝ (f ∘ clm) y (Pi.single i 1) =
      fderiv ℝ f (clm y) (clm (Pi.single i 1)) := by
    rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
  have hsingle : clm (Pi.single i (1 : ℝ)) = EuclideanSpace.single i 1 := by
    ext j; simp [clm, PiLp.single_apply]
  have hgrad : fderiv ℝ f (clm y) (EuclideanSpace.single i 1) = (gradient f (clm y)).ofLp i := by
    rw [← toDual_symm_apply, ← gradient, real_inner_comm]
    have hi := EuclideanSpace.inner_single_right i (1 : ℝ) (gradient f (clm y))
    simpa [RCLike.inner_apply, conj_trivial] using hi
  rw [hfderiv, hsingle, hgrad]

private lemma exists_one_sided_lojasiewicz_euclidean_zero {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AnalyticAt ℝ f 0) (hf0 : f 0 = 0) :
    ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1, ∃ C > 0, ∃ δ > 0,
      ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ,
        0 < f u → (f u) ^ θ ≤ C * ‖gradient f u‖ := by
  classical
  let clm : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
  let F : (Fin d → ℝ) → ℝ := f ∘ clm
  have hF0_an : AnalyticAt ℝ F 0 := by
    have hc : AnalyticAt ℝ (fun y : Fin d → ℝ ↦ clm y) 0 := clm.toContinuousLinearMap.analyticAt 0
    have hf' : AnalyticAt ℝ f (clm 0) := by simpa only [map_zero] using hf
    exact hf'.comp hc
  have hF0 : F 0 = 0 := by simp [F, hf0]
  obtain ⟨r₀, hr₀, hU_an⟩ := Metric.mem_nhds_iff.mp hF0_an.eventually_analyticAt
  let U : Set (Fin d → ℝ) := Metric.ball 0 r₀
  have hF_an : AnalyticOnNhd ℝ F U := fun y hy ↦ hU_an hy
  let gSq : (Fin d → ℝ) → ℝ := fun y ↦ ∑ i : Fin d, (fderiv ℝ F y (Pi.single i 1)) ^ 2
  have hgSq_an : AnalyticOnNhd ℝ gSq U := by
    intro y hy
    have hfd : AnalyticAt ℝ (fderiv ℝ F) y := (hF_an y hy).fderiv
    have hterm : ∀ i : Fin d,
        AnalyticAt ℝ (fun z ↦ (fderiv ℝ F z (Pi.single i 1)) ^ 2) y := by
      intro i
      let ev : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))
      have hev : AnalyticAt ℝ (fun z ↦ ev (fderiv ℝ F z)) y :=
        (ev.analyticAt (fderiv ℝ F y)).comp hfd
      have hmul : AnalyticAt ℝ (fun z ↦ ev (fderiv ℝ F z) * ev (fderiv ℝ F z)) y :=
        AnalyticAt.mul hev hev
      simpa [ev, sq] using hmul
    clear hfd
    have hind : ∀ s : Finset (Fin d),
        AnalyticAt ℝ (fun z ↦ ∑ i ∈ s, (fderiv ℝ F z (Pi.single i 1)) ^ 2) y := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using analyticAt_const
      | insert a s ha ih =>
        have hsum : (fun z ↦ ∑ i ∈ insert a s, (fderiv ℝ F z (Pi.single i 1)) ^ 2) =
            fun z ↦ (fderiv ℝ F z (Pi.single a 1)) ^ 2 +
              ∑ i ∈ s, (fderiv ℝ F z (Pi.single i 1)) ^ 2 := by
          ext z; exact Finset.sum_insert ha
        rw [hsum]
        exact (hterm a).add ih
    exact hind Finset.univ
  let δ₀ : ℝ := r₀ / 2
  have hδ₀ : 0 < δ₀ := half_pos hr₀
  let B : Set (Fin d → ℝ) := Real.compactBox (fun _ : Fin d ↦ -δ₀) (fun _ : Fin d ↦ δ₀)
  have hB_eq : B = Metric.closedBall 0 δ₀ := compactBox_neg_eq_closedBall hδ₀.le
  have hBU : B ⊆ U := by
    rw [hB_eq]
    exact Metric.closedBall_subset_ball (half_lt_self hr₀)
  let D := Real.analyticOMinimalStructure
  have hF_def : D.IsDefinableFun B F :=
    Real.OMinimalStructure.isDefinableFun_compactBox_of_analyticOnNhd
      Real.analyticOMinimalStructure_isExpansion_restrictedAnalyticFamily
      (fun _ ↦ by linarith) Metric.isOpen_ball hBU hF_an
  have hg_def : D.IsDefinableFun B gSq :=
    Real.OMinimalStructure.isDefinableFun_compactBox_of_analyticOnNhd
      Real.analyticOMinimalStructure_isExpansion_restrictedAnalyticFamily
      (fun _ ↦ by linarith) Metric.isOpen_ball hBU hgSq_an
  have h_clm_norm : ∀ u : EuclideanSpace ℝ (Fin d), ‖clm.symm u‖ ≤ ‖u‖ := fun u ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i ↦ PiLp.norm_apply_le u i
  by_cases hcl : (0 : Fin d → ℝ) ∈ closure {y ∈ B | 0 < F y}
  · obtain ⟨y₁, _, hy₁_B, hy₁_pos⟩ :
        ∃ y₁, y₁ ∈ Metric.ball (0 : Fin d → ℝ) δ₀ ∧ y₁ ∈ B ∧ 0 < F y₁ := by
      obtain ⟨y₁, hy₁_mem, hy₁_dist⟩ := Metric.mem_closure_iff.mp hcl δ₀ hδ₀
      rw [dist_comm] at hy₁_dist
      exact ⟨y₁, hy₁_dist, hy₁_mem.1, hy₁_mem.2⟩
    let t₁ : ℝ := F y₁
    have ht₁_pos : 0 < t₁ := hy₁_pos
    have hB_comp : IsCompact B := hB_eq ▸ isCompact_closedBall 0 δ₀
    have hF_cont : ContinuousOn F B := hF_an.continuousOn.mono hBU
    have hg_cont : ContinuousOn gSq B := hgSq_an.continuousOn.mono hBU
    have hmin_exists : ∀ t ∈ Set.Ioo 0 t₁,
        ∃ y ∈ B, F y = t ∧ ∀ z ∈ B, F z = t → gSq y ≤ gSq z := by
      intro t ht
      have hseg_maps : MapsTo (fun s : ℝ ↦ s • y₁) (Set.Icc 0 1) B := by
        rw [hB_eq]
        intro s hs
        have h0B : (0 : Fin d → ℝ) ∈ Metric.closedBall (0 : Fin d → ℝ) δ₀ :=
          Metric.mem_closedBall_self hδ₀.le
        have hy₁_cl : y₁ ∈ Metric.closedBall (0 : Fin d → ℝ) δ₀ := hB_eq ▸ hy₁_B
        have hconv := convex_closedBall (0 : Fin d → ℝ) δ₀ h0B hy₁_cl (sub_nonneg.2 hs.2) hs.1
          (sub_add_cancel 1 s)
        simpa only [smul_zero, zero_add] using hconv
      have hseg_cont : ContinuousOn (fun s : ℝ ↦ F (s • y₁)) (Set.Icc 0 1) :=
        hF_cont.comp (continuous_id.smul continuous_const).continuousOn hseg_maps
      have h_ivt : t ∈ (fun s : ℝ ↦ F (s • y₁)) '' Set.Icc 0 1 := by
        apply intermediate_value_Icc zero_le_one hseg_cont
        simp only [zero_smul, one_smul, hF0]
        exact ⟨ht.1.le, ht.2.le⟩
      obtain ⟨s₀, hs₀, hFs₀⟩ := h_ivt
      let St : Set (Fin d → ℝ) := {z ∈ B | F z = t}
      have hSt_ne : St.Nonempty := ⟨s₀ • y₁, hseg_maps hs₀, hFs₀⟩
      have hSt_comp : IsCompact St := by
        have hcl_st : IsClosed St :=
          hF_cont.preimage_isClosed_of_isClosed hB_comp.isClosed isClosed_singleton
        exact hB_comp.of_isClosed_subset hcl_st fun _ hz ↦ hz.1
      obtain ⟨y, ⟨hyB, hFy⟩, hy_min⟩ := hSt_comp.exists_isMinOn hSt_ne (hg_cont.mono fun _ h ↦ h.1)
      exact ⟨y, hyB, hFy, fun z hzB hFz ↦ hy_min ⟨hzB, hFz⟩⟩
    let R := {z : Fin (1 + d) → ℝ |
      0 < Real.OMinimalStructure.splitLeft z 0 ∧
      Real.OMinimalStructure.splitLeft z 0 < t₁ ∧
      Real.OMinimalStructure.splitRight z ∈ B ∧
      F (Real.OMinimalStructure.splitRight z) = Real.OMinimalStructure.splitLeft z 0 ∧
      ∀ u : Fin d → ℝ, (u ∈ B ∧ F u = Real.OMinimalStructure.splitLeft z 0) →
        gSq (Real.OMinimalStructure.splitRight z) ≤ gSq u}
    have hR_def : D.IsDefinable R := isDefinable_levelSetMin t₁ hF_def hg_def
    obtain ⟨s_map, hs_def, hs_sel⟩ :=
      Real.OMinimalStructure.exists_definableMap_skolem (D := D) (n := 1) d hR_def
    let γ : ℝ → Fin d → ℝ := fun t ↦ s_map ![t]
    have hγ_spec : ∀ t ∈ Set.Ioo 0 t₁,
        γ t ∈ B ∧ F (γ t) = t ∧ ∀ u ∈ B, F u = t → gSq (γ t) ≤ gSq u := by
      intro t ht
      obtain ⟨y, hyB, hFy, hy_min⟩ := hmin_exists t ht
      have hmem := hs_sel ![t] ⟨y, by
        simp only [R, mem_ofPred_eq, Real.OMinimalStructure.splitLeft_append,
          Real.OMinimalStructure.splitRight_append, Matrix.cons_val_zero]
        exact ⟨ht.1, ht.2, hyB, hFy, fun u ⟨huB, hFu⟩ ↦ hy_min u huB hFu⟩⟩
      simp only [R, mem_ofPred_eq, Real.OMinimalStructure.splitLeft_append,
        Real.OMinimalStructure.splitRight_append, Matrix.cons_val_zero] at hmem
      exact ⟨hmem.2.2.1, hmem.2.2.2.1, fun u huB hFu ↦ hmem.2.2.2.2 u ⟨huB, hFu⟩⟩
    have hdom_Ioo : D.IsDefinable {x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < t₁} :=
      (Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 0).inter
        (Real.OMinimalStructure.IsDefinable.coord_lt_const D 0 t₁)
    have hγ_coord_def : ∀ i : Fin d,
        D.IsDefinableFun {x : Fin 1 → ℝ | 0 < x 0 ∧ x 0 < t₁} (fun x ↦ γ (x 0) i) := by
      intro i
      refine ((hs_def.2 i).mono hdom_Ioo (subset_univ _)).congr fun x _ ↦ ?_
      have hx : ![x 0] = x := funext fun j ↦ by fin_cases j; rfl
      simp [γ, hx]
    have hγ_puis : ∀ i : Fin d, Real.IsPuiseuxAtZero (fun t ↦ γ t i) := fun i ↦
      Real.isPuiseuxAtZero_of_isDefinableFun_analytic ht₁_pos (hγ_coord_def i)
    have hγ_lim_coord : ∀ i : Fin d, ∃ z_i : ℝ, Tendsto (fun t ↦ γ t i) (𝓝[>] 0) (𝓝 z_i) := by
      intro i
      refine exists_limit_of_isPuiseuxAtZero_bdd (M := δ₀) (hγ_puis i) ?_
      filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with t ht
      have hmemB := (hγ_spec t ht).1
      rw [hB_eq, Metric.mem_closedBall, dist_pi_le_iff hδ₀.le] at hmemB
      simpa [Real.dist_eq] using hmemB i
    choose z₀ hz₀ using hγ_lim_coord
    have hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 z₀) := tendsto_pi_nhds.2 hz₀
    have hz₀_B : z₀ ∈ B := hB_comp.isClosed.mem_of_tendsto hγ_lim
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht₁_pos) fun t ht ↦ (hγ_spec t ht).1)
    have hFz₀ : F z₀ = 0 := by
      have h1 : Tendsto (F ∘ γ) (𝓝[>] 0) (𝓝 (F z₀)) :=
        ((hF_an z₀ (hBU hz₀_B)).continuousAt.tendsto).comp hγ_lim
      have h2 : Tendsto (F ∘ γ) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
          (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht₁_pos) fun t ht ↦ ((hγ_spec t ht).2.1).symm)
      exact tendsto_nhds_unique h1 h2
    let h_coord : Fin d → ℝ → ℝ := fun i t ↦ γ t i - z₀ i
    have hh_puis : ∀ i : Fin d, Real.IsPuiseuxAtZero (h_coord i) := by
      intro i
      have hsub_def := (hγ_coord_def i).sub
        (Real.OMinimalStructure.IsDefinableFun.const hdom_Ioo (z₀ i))
      exact Real.isPuiseuxAtZero_of_isDefinableFun_analytic ht₁_pos hsub_def
    have hh_lim0 : ∀ i : Fin d, Tendsto (h_coord i) (𝓝[>] 0) (𝓝 0) := fun i ↦ by
      simpa [h_coord] using (hz₀ i).sub_const (z₀ i)
    let Act : Finset (Fin d) := Finset.univ.filter fun i ↦ ¬ h_coord i =ᶠ[𝓝[>] 0] 0
    have hAct_ne : Act.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hall0 : ∀ i : Fin d, ∀ᶠ t : ℝ in 𝓝[>] 0, γ t i = z₀ i := by
        intro i
        have hi : h_coord i =ᶠ[𝓝[>] 0] 0 := by
          by_contra hni
          have hmem : i ∈ Act := Finset.mem_filter.2 ⟨Finset.mem_univ i, hni⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty i hmem
        exact hi.mono fun t ht ↦ sub_eq_zero.1 ht
      have hev_eq : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t = z₀ :=
        (Filter.eventually_all.2 hall0).mono fun t ht ↦ funext ht
      obtain ⟨t, ht_Ioo, ht_eq⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsGT ht₁_pos) hev_eq).exists
      have hFt := (hγ_spec t ht_Ioo).2.1
      rw [ht_eq, hFz₀] at hFt
      exact ht_Ioo.1.ne hFt
    have hAct_bound : ∀ i : Act, ∃ (q : ℚ) (M : ℝ), 0 < (q : ℝ) ∧ 0 < M ∧
        ∀ᶠ t : ℝ in 𝓝[>] 0, HasDerivAt (fun s ↦ γ s i.1) (deriv (fun s ↦ γ s i.1) t) t ∧
          |deriv (fun s ↦ γ s i.1) t| ≤ M * t ^ ((q : ℝ) - 1) := by
      rintro ⟨i, hi⟩
      have hnz_i : ¬ h_coord i =ᶠ[𝓝[>] 0] 0 := (Finset.mem_filter.1 hi).2
      obtain ⟨q, M, hq_pos, hM_pos, hev⟩ :=
        exists_deriv_bound_of_isPuiseuxAtZero_tendsto_zero (hh_puis i) (hh_lim0 i) hnz_i
      refine ⟨q, M, hq_pos, hM_pos, hev.mono fun t ⟨hd, hbd⟩ ↦ ?_⟩
      have hdγ : HasDerivAt (fun s ↦ γ s i) (deriv (h_coord i) t) t := by
        simpa [h_coord] using hd.add_const (z₀ i)
      rw [hdγ.deriv]
      exact ⟨hdγ, hbd⟩
    choose q_of M_of hq_pos hM_pos hAct_ev using hAct_bound
    have hInact_ev : ∀ i : Fin d, i ∉ Act →
        ∀ᶠ t : ℝ in 𝓝[>] 0, HasDerivAt (fun s ↦ γ s i) (deriv (fun s ↦ γ s i) t) t ∧
          |deriv (fun s ↦ γ s i) t| = 0 := by
      intro i hi
      have hz_ev : h_coord i =ᶠ[𝓝[>] 0] 0 := by
        by_contra hni
        exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hni⟩)
      obtain ⟨ε, hε, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hz_ev
      filter_upwards [Ioo_mem_nhdsGT hε] with t ht
      have hloc : (fun s ↦ γ s i) =ᶠ[𝓝 t] fun _ ↦ z₀ i := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact sub_eq_zero.1 (hIoo hs)
      have hd : HasDerivAt (fun s ↦ γ s i) 0 t :=
        (hasDerivAt_const t (z₀ i)).congr_of_eventuallyEq hloc
      rw [hd.deriv]
      exact ⟨hd, abs_zero⟩
    let α : ℝ := Act.attach.inf' (Act.attach_nonempty_iff.2 hAct_ne) (fun j ↦ (q_of j : ℝ))
    have hα_pos : 0 < α :=
      (Finset.lt_inf'_iff (Act.attach_nonempty_iff.2 hAct_ne)).2 fun j _ ↦ hq_pos j
    let M_max : ℝ := Act.attach.sup' (Act.attach_nonempty_iff.2 hAct_ne) M_of
    have hM_max_pos : 0 < M_max := by
      obtain ⟨j₀, hj₀⟩ := Act.attach_nonempty_iff.2 hAct_ne
      exact (hM_pos j₀).trans_le (Finset.le_sup' M_of hj₀)
    have hall_coord_ev : ∀ i : Fin d, ∀ᶠ t : ℝ in 𝓝[>] 0,
        HasDerivAt (fun s ↦ γ s i) (deriv (fun s ↦ γ s i) t) t ∧
          |deriv (fun s ↦ γ s i) t| ≤ M_max * t ^ (α - 1) := by
      intro i
      by_cases hi : i ∈ Act
      · filter_upwards [hAct_ev ⟨i, hi⟩, Ioo_mem_nhdsGT zero_lt_one] with t ⟨hd, hbd⟩ ht1
        refine ⟨hd, hbd.trans ?_⟩
        have hq_ge : α ≤ (q_of ⟨i, hi⟩ : ℝ) :=
          Finset.inf'_le (fun j ↦ (q_of j : ℝ)) (Finset.mem_attach Act ⟨i, hi⟩)
        have hM_le : M_of ⟨i, hi⟩ ≤ M_max :=
          Finset.le_sup' M_of (Finset.mem_attach Act ⟨i, hi⟩)
        exact mul_le_mul hM_le
          (Real.rpow_le_rpow_of_exponent_ge ht1.1 ht1.2.le (by linarith))
          (Real.rpow_nonneg ht1.1.le _) hM_max_pos.le
      · filter_upwards [hInact_ev i hi, self_mem_nhdsWithin] with t ⟨hd, h0⟩ ht0
        refine ⟨hd, ?_⟩
        rw [h0]
        exact mul_nonneg hM_max_pos.le (Real.rpow_nonneg ht0.le _)
    have hev_all := Filter.eventually_all.2 hall_coord_ev
    obtain ⟨η₀, hη₀_pos, hη₀_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev_all
    let η : ℝ := min η₀ (min t₁ 1)
    have hη_pos : 0 < η := lt_min hη₀_pos (lt_min ht₁_pos zero_lt_one)
    let C₁ : ℝ := (d : ℝ) * M_max + 1
    have hC₁_pos : 0 < C₁ := by positivity
    let θ : ℝ := max (1 - α) (1 / 2)
    have hθ_mem : θ ∈ Set.Ico (1 / 2 : ℝ) 1 :=
      ⟨le_max_right _ _, max_lt (by linarith) (by norm_num)⟩
    have hcurve_bound : ∀ t ∈ Set.Ioo 0 η, t ^ θ ≤ C₁ * ‖gradient f (clm (γ t))‖ := by
      intro t ht
      have ht_η₀ : t ∈ Set.Ioo 0 η₀ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
      have ht_t₁ : t ∈ Set.Ioo 0 t₁ :=
        ⟨ht.1, ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
      have ht_1 : t < 1 := ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hcoord := hη₀_sub ht_η₀
      let v : Fin d → ℝ := fun i ↦ deriv (fun s ↦ γ s i) t
      have hdγ : HasDerivAt γ v t := hasDerivAt_pi.2 fun i ↦ (hcoord i).1
      have hγB : γ t ∈ B := (hγ_spec t ht_t₁).1
      have hdF : HasFDerivAt F (fderiv ℝ F (γ t)) (γ t) :=
        (hF_an (γ t) (hBU hγB)).differentiableAt.hasFDerivAt
      have hcomp1 : HasDerivAt (F ∘ γ) (fderiv ℝ F (γ t) v) t := hdF.comp_hasDerivAt t hdγ
      have hcomp2 : HasDerivAt (F ∘ γ) 1 t := by
        refine (hasDerivAt_id t).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht_t₁.1 ht_t₁.2] with s hs
        exact (hγ_spec s hs).2.1
      have h1_eq : (1 : ℝ) = fderiv ℝ F (γ t) v := hcomp2.unique hcomp1
      have hv_sum : v = ∑ i : Fin d, v i • Pi.single i 1 := by
        ext j
        rw [Finset.sum_apply]
        simp [Pi.single_apply]
      have hinner : fderiv ℝ F (γ t) v = ⟪gradient f (clm (γ t)), clm v⟫_ℝ := by
        conv_lhs => rw [hv_sum, map_sum]
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfderiv : fderiv ℝ F (γ t) (Pi.single i 1) = (gradient f (clm (γ t))).ofLp i := by
          change fderiv ℝ (f ∘ clm) (γ t) (Pi.single i 1) = _
          rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.coe_coe]
          have hsingle : clm (Pi.single i (1 : ℝ)) = EuclideanSpace.single i 1 := by
            ext j; simp [clm, PiLp.single_apply]
          rw [hsingle, ← toDual_symm_apply, ← gradient, real_inner_comm]
          have hi := EuclideanSpace.inner_single_right i (1 : ℝ) (gradient f (clm (γ t)))
          simpa [RCLike.inner_apply, conj_trivial] using hi
        rw [map_smul, smul_eq_mul, hfderiv, RCLike.inner_apply, conj_trivial]
        rfl
      have hcs : (1 : ℝ) ≤ ‖gradient f (clm (γ t))‖ * ‖clm v‖ := by
        calc (1 : ℝ) = |⟪gradient f (clm (γ t)), clm v⟫_ℝ| := by rw [← hinner, ← h1_eq, abs_one]
          _ ≤ ‖gradient f (clm (γ t))‖ * ‖clm v‖ := abs_real_inner_le_norm _ _
      have hv_norm : ‖clm v‖ ≤ C₁ * t ^ (α - 1) := by
        have hclm_sum : clm v = ∑ i : Fin d, v i • EuclideanSpace.single i 1 := by
          conv_lhs => rw [hv_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul]
          rfl
        calc ‖clm v‖ = ‖∑ i : Fin d, v i • EuclideanSpace.single i 1‖ := by rw [hclm_sum]
          _ ≤ ∑ i : Fin d, ‖v i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
          _ = ∑ i : Fin d, |v i| := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
          _ ≤ ∑ _i : Fin d, M_max * t ^ (α - 1) := Finset.sum_le_sum fun i _ ↦ (hcoord i).2
          _ = ((d : ℝ) * M_max) * t ^ (α - 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
          _ ≤ C₁ * t ^ (α - 1) :=
              mul_le_mul_of_nonneg_right (by dsimp [C₁]; linarith) (Real.rpow_nonneg ht.1.le _)
      have h1_le : 1 ≤ C₁ * t ^ (α - 1) * ‖gradient f (clm (γ t))‖ := by
        calc (1 : ℝ) ≤ ‖gradient f (clm (γ t))‖ * ‖clm v‖ := hcs
          _ ≤ ‖gradient f (clm (γ t))‖ * (C₁ * t ^ (α - 1)) :=
              mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
          _ = C₁ * t ^ (α - 1) * ‖gradient f (clm (γ t))‖ := by ring
      have ht_pow : t ^ (1 - α) ≤ C₁ * ‖gradient f (clm (γ t))‖ := by
        have hmul := mul_le_mul_of_nonneg_left h1_le (Real.rpow_nonneg ht.1.le (1 - α))
        have hcancel : t ^ (1 - α) * (C₁ * t ^ (α - 1) * ‖gradient f (clm (γ t))‖) =
            C₁ * ‖gradient f (clm (γ t))‖ := by
          calc t ^ (1 - α) * (C₁ * t ^ (α - 1) * ‖gradient f (clm (γ t))‖)
              = C₁ * (t ^ (1 - α) * t ^ (α - 1)) * ‖gradient f (clm (γ t))‖ := by ring
            _ = C₁ * 1 * ‖gradient f (clm (γ t))‖ := by
                rw [← Real.rpow_add ht.1, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]
            _ = C₁ * ‖gradient f (clm (γ t))‖ := by ring
        rwa [mul_one, hcancel] at hmul
      calc t ^ θ ≤ t ^ (1 - α) := Real.rpow_le_rpow_of_exponent_ge ht.1 ht_1.le (le_max_left _ _)
        _ ≤ C₁ * ‖gradient f (clm (γ t))‖ := ht_pow
    obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ := Metric.mem_nhds_iff.mp
      (hf.continuousAt.eventually (Iio_mem_nhds (by rw [hf0]; exact hη_pos)))
    let δ : ℝ := min δ₀ δ₁
    have hδ_pos : 0 < δ := lt_min hδ₀ hδ₁_pos
    refine ⟨θ, hθ_mem, C₁, hC₁_pos, δ, hδ_pos, fun u hu hfu_pos ↦ ?_⟩
    have hu_δ₁ : u ∈ Metric.ball 0 δ₁ :=
      Metric.ball_subset_ball (min_le_right _ _) hu
    have hfu_lt_η : f u < η := hδ₁_lt hu_δ₁
    let y : Fin d → ℝ := clm.symm u
    have hy_B : y ∈ B := by
      rw [hB_eq, Metric.mem_closedBall, dist_zero_right]
      exact (h_clm_norm u).trans ((mem_ball_zero_iff.mp hu).le.trans (min_le_left _ _))
    have hFy_eq : F y = f u := by simp [F, y]
    have ht_Ioo : f u ∈ Set.Ioo 0 t₁ :=
      ⟨hfu_pos, hfu_lt_η.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hg_le : gSq (γ (f u)) ≤ gSq y :=
      (hγ_spec (f u) ht_Ioo).2.2 y hy_B hFy_eq
    have hg_le' : ‖gradient f (clm (γ (f u)))‖ ^ 2 ≤ ‖gradient f u‖ ^ 2 := by
      have h1 := norm_gradient_sq_euclidean_eq f (γ (f u))
      have h2 := norm_gradient_sq_euclidean_eq f y
      have hclm1 : (EuclideanSpace.equiv (Fin d) ℝ).symm (γ (f u)) = clm (γ (f u)) := rfl
      have hclm2 : (EuclideanSpace.equiv (Fin d) ℝ).symm y = u := clm.apply_symm_apply u
      rw [hclm1] at h1
      rw [hclm2] at h2
      change ∑ i : Fin d, (fderiv ℝ F (γ (f u)) (Pi.single i 1)) ^ 2 ≤
        ∑ i : Fin d, (fderiv ℝ F y (Pi.single i 1)) ^ 2 at hg_le
      linarith
    have hnorm_le : ‖gradient f (clm (γ (f u)))‖ ≤ ‖gradient f u‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hg_le'
    exact (hcurve_bound (f u) ⟨hfu_pos, hfu_lt_η⟩).trans
      (mul_le_mul_of_nonneg_left hnorm_le hC₁_pos.le)
  · obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 hcl
    let δ : ℝ := min δ₀ δ₂
    refine ⟨1 / 2, ⟨le_rfl, by norm_num⟩, 1, zero_lt_one, δ, lt_min hδ₀ hδ₂_pos,
      fun u hu hfu_pos ↦ ?_⟩
    let y : Fin d → ℝ := clm.symm u
    have hy_B : y ∈ B := by
      rw [hB_eq, Metric.mem_closedBall, dist_zero_right]
      exact (h_clm_norm u).trans ((mem_ball_zero_iff.mp hu).le.trans (min_le_left _ _))
    have hy_ball₂ : y ∈ Metric.ball 0 δ₂ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (h_clm_norm u).trans_lt ((mem_ball_zero_iff.mp hu).trans_le (min_le_right _ _))
    have hy_not_cl : y ∉ closure {z ∈ B | 0 < F z} := hball₂ hy_ball₂
    exact False.elim (hy_not_cl (subset_closure ⟨hy_B, by simpa [F, y] using hfu_pos⟩))

/-- **Multivariate Real-Analytic Łojasiewicz Gradient Inequality.**
If `E` is a finite-dimensional real inner product space and `L : E → ℝ` is real-analytic at `x₀`,
then there exist `θ ∈ Set.Ico (1 / 2 : ℝ) 1`, `C > 0`, and `r > 0` such that
`|L x - L x₀| ^ θ ≤ C * ‖gradient L x‖` for every `x ∈ Metric.ball x₀ r`. -/
theorem exists_lojasiewicz_gradient_inequality_of_analyticAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : E → ℝ} {x₀ : E} (hL : AnalyticAt ℝ L x₀) :
    ∃ θ ∈ Set.Ico (1 / 2 : ℝ) 1, ∃ C > 0, ∃ r > 0,
      ∀ x ∈ Metric.ball x₀ r, |L x - L x₀| ^ θ ≤ C * ‖gradient L x‖ := by
  set d : ℕ := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let iso : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := b.repr
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ L (x₀ + iso.symm u) - L x₀
  have hf_an : AnalyticAt ℝ f 0 := by
    have hlin : AnalyticAt ℝ (fun u : EuclideanSpace ℝ (Fin d) ↦ x₀ + iso.symm u) 0 :=
      analyticAt_const.add (iso.symm.toContinuousLinearMap.analyticAt 0)
    exact (hL.comp_of_eq hlin (by simp)).sub analyticAt_const
  have hf0 : f 0 = 0 := by simp [f]
  obtain ⟨θ₁, hθ₁, C₁, hC₁, δ₁, hδ₁, hpos⟩ :=
    exists_one_sided_lojasiewicz_euclidean_zero hf_an hf0
  obtain ⟨θ₂, hθ₂, C₂, hC₂, δ₂, hδ₂, hneg⟩ :=
    exists_one_sided_lojasiewicz_euclidean_zero (f := -f) hf_an.neg (by simp [hf0])
  obtain ⟨δ₃, hδ₃, hlt1⟩ := Metric.mem_nhds_iff.mp
    (hf_an.continuousAt.abs.eventually (Iio_mem_nhds (by simp [hf0] : |f 0| < 1)))
  let θ : ℝ := max θ₁ θ₂
  have hθ_mem : θ ∈ Set.Ico (1 / 2 : ℝ) 1 :=
    ⟨hθ₁.1.trans (le_max_left _ _), max_lt hθ₁.2 hθ₂.2⟩
  let C : ℝ := max C₁ C₂
  have hC_pos : 0 < C := lt_max_of_lt_left hC₁
  let r : ℝ := min δ₁ (min δ₂ δ₃)
  have hr_pos : 0 < r := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  refine ⟨θ, hθ_mem, C, hC_pos, r, hr_pos, fun x hx ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin d) := iso (x - x₀)
  have hu_norm : ‖u‖ < r := by
    have hx' : ‖x - x₀‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    have hnorm : ‖u‖ = ‖x - x₀‖ := iso.norm_map (x - x₀)
    rwa [hnorm]
  have hx_eq : x₀ + iso.symm u = x := by simp [u]
  have hfu_eq : f u = L x - L x₀ := by simp [f, hx_eq]
  have hgrad_norm : ‖gradient f u‖ = ‖gradient L x‖ := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv, TauCeti.norm_gradient_eq_norm_fderiv]
    have hfd1 : fderiv ℝ f u =
        (fderiv ℝ (fun y ↦ L (x₀ + y) - L x₀) (iso.symm u)).comp
          iso.symm.toContinuousLinearMap := by
      rw [show f = (fun y ↦ L (x₀ + y) - L x₀) ∘ iso.symm from rfl,
        ← LinearIsometryEquiv.coe_toContinuousLinearEquiv iso.symm,
        ContinuousLinearEquiv.comp_right_fderiv]
      rfl
    have hfd2 : fderiv ℝ (fun y ↦ L (x₀ + y) - L x₀) (iso.symm u) =
        fderiv ℝ L x := by
      have heq : (fun y ↦ L (x₀ + y) - L x₀) = fun y ↦ (L (x₀ + y)) - L x₀ := rfl
      rw [heq, fderiv_sub_const, fderiv_comp_add_left, hx_eq]
    rw [hfd1, hfd2]
    exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ iso.symm
  have habs_lt1 : |f u| < 1 :=
    hlt1 (mem_ball_zero_iff.2 (hu_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  rw [← hfu_eq, ← hgrad_norm]
  rcases lt_trichotomy (f u) 0 with hlt | heq | hgt
  · have hnu : 0 < (-f) u := neg_pos.2 hlt
    have hu₂ : u ∈ Metric.ball 0 δ₂ :=
      mem_ball_zero_iff.2 (hu_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hstep := hneg u hu₂ hnu
    have hgn : ‖gradient (-f) u‖ = ‖gradient f u‖ := by simp [TauCeti.gradient_neg]
    rw [hgn] at hstep
    rw [abs_of_neg hlt]
    have habs_neg : (-f) u < 1 := by
      have h' := habs_lt1
      rwa [abs_of_neg hlt] at h'
    calc (-f u) ^ θ ≤ (-f u) ^ θ₂ :=
          Real.rpow_le_rpow_of_exponent_ge hnu habs_neg.le (le_max_right _ _)
      _ ≤ C₂ * ‖gradient f u‖ := hstep
      _ ≤ C * ‖gradient f u‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · have hθ_pos : θ ≠ 0 := by linarith [hθ_mem.1]
    rw [heq, abs_zero, Real.zero_rpow hθ_pos]
    exact mul_nonneg hC_pos.le (norm_nonneg _)
  · have hu₁ : u ∈ Metric.ball 0 δ₁ :=
      mem_ball_zero_iff.2 (hu_norm.trans_le (min_le_left _ _))
    have hstep := hpos u hu₁ hgt
    rw [abs_of_pos hgt]
    have habs_pos : f u < 1 := by
      have h' := habs_lt1
      rwa [abs_of_pos hgt] at h'
    calc (f u) ^ θ ≤ (f u) ^ θ₁ :=
          Real.rpow_le_rpow_of_exponent_ge hgt habs_pos.le (le_max_left _ _)
      _ ≤ C₁ * ‖gradient f u‖ := hstep
      _ ≤ C * ‖gradient f u‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

end MultivariateLojasiewicz

/-! ### Section 2: Constant-Stepsize Gradient Descent & Absil–Mahony–Andrews Convergence -/

section GradientDescentConvergence

/-- Constant-stepsize gradient descent trajectory `x_{t+1} = x_t - μ • gradient L x_t`
starting from `x₀ : E`, defined as `(fun x ↦ x - μ • gradient L x)^[t] x₀`. -/
def gradientDescentIter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (μ : ℝ) (x₀ : E) (t : ℕ) : E :=
  (fun x ↦ x - μ • gradient L x)^[t] x₀

/-- Defining formula for `Optimization.gradientDescentIter`. -/
theorem gradientDescentIter_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (μ : ℝ) (x₀ : E) (t : ℕ) :
    gradientDescentIter L μ x₀ t = (fun x ↦ x - μ • gradient L x)^[t] x₀ := rfl

@[simp, grind =]
theorem gradientDescentIter_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (μ : ℝ) (x₀ : E) :
    gradientDescentIter L μ x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem gradientDescentIter_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (μ : ℝ) (x₀ : E) (t : ℕ) :
    gradientDescentIter L μ x₀ (t + 1) =
      gradientDescentIter L μ x₀ t - μ • gradient L (gradientDescentIter L μ x₀ t) :=
  Function.iterate_succ_apply' (fun x ↦ x - μ • gradient L x) t x₀

/-- Semigroup property of `Optimization.gradientDescentIter`. -/
theorem gradientDescentIter_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (μ : ℝ) (x₀ : E) (s t : ℕ) :
    gradientDescentIter L μ x₀ (s + t) =
      gradientDescentIter L μ (gradientDescentIter L μ x₀ t) s :=
  Function.iterate_add_apply (fun x ↦ x - μ • gradient L x) s t x₀

lemma exists_sublevel_compact_and_bounds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : E → ℝ} (hL : ∀ x : E, AnalyticAt ℝ L x)
    (hcoerc : Tendsto L (cocompact E) atTop) {R : ℝ} (hR : 0 < R) :
    ∃ (M R_K G B_H : ℝ),
      IsCompact {x : E | L x ≤ M} ∧ Metric.ball (0 : E) R ⊆ {x : E | L x ≤ M} ∧
      0 < R_K ∧ {x : E | L x ≤ M} ⊆ Metric.closedBall (0 : E) R_K ∧
      0 < G ∧ 0 < B_H ∧
      (∀ x : E, L x ≤ M → ‖gradient L x‖ ≤ G) ∧
      (∀ z ∈ Metric.closedBall (0 : E) (R_K + 1), ‖TauCeti.hessianOperator L z‖ ≤ B_H) ∧
      (∀ x ∈ Metric.closedBall (0 : E) (R_K + 1),
        ∀ y ∈ Metric.closedBall (0 : E) (R_K + 1),
          ‖gradient L y - gradient L x‖ ≤ B_H * ‖y - x‖) := by
  have hL_smooth : ContDiff ℝ (⊤ : ℕ∞) L :=
    contDiff_iff_contDiffAt.2 fun x ↦ (hL x).contDiffAt
  have hL_cont : Continuous L := hL_smooth.continuous
  have hgrad_c1 : ContDiff ℝ 1 (gradient L) :=
    hL_smooth.gradient_right (m := 1) (by norm_num)
  have hgrad_cont : Continuous (gradient L) := hgrad_c1.continuous
  have hhess_cont : Continuous (TauCeti.hessianOperator L) := by
    have hfderiv_cont : Continuous (fderiv ℝ (gradient L)) :=
      hgrad_c1.continuous_fderiv one_ne_zero
    simpa only [funext (TauCeti.fderiv_gradient L)] using hfderiv_cont
  have hB_comp : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hB_ne : (Metric.closedBall (0 : E) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨x_max, _, hx_max⟩ := hB_comp.exists_isMaxOn hB_ne hL_cont.continuousOn
  let M : ℝ := L x_max
  let K : Set E := {x : E | L x ≤ M}
  have hball_sub_K : Metric.ball (0 : E) R ⊆ K :=
    fun x hx ↦ hx_max (Metric.ball_subset_closedBall hx)
  have hK_ne : K.Nonempty := ⟨0, hball_sub_K (Metric.mem_ball_self hR)⟩
  have hK_closed : IsClosed K := isClosed_le hL_cont continuous_const
  obtain ⟨C_comp, hC_comp, hC_sub⟩ :=
    Filter.mem_cocompact.mp (hcoerc.eventually (eventually_gt_atTop M))
  have hK_comp : IsCompact K := hC_comp.of_isClosed_subset hK_closed fun x hx ↦ by
    by_contra hxC
    have hgt : M < L x := hC_sub hxC
    exact hgt.not_ge hx
  obtain ⟨R₀, hR₀_pos, hK_R₀⟩ := hK_comp.isBounded.exists_pos_norm_le
  have hK_sub_R₀ : K ⊆ Metric.closedBall (0 : E) R₀ := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hK_R₀ x hx
  obtain ⟨x_g, _, hxg⟩ := hK_comp.exists_isMaxOn hK_ne hgrad_cont.norm.continuousOn
  let G : ℝ := ‖gradient L x_g‖ + 1
  have hG_pos : 0 < G := by positivity
  let B_big : Set E := Metric.closedBall (0 : E) (R₀ + 1)
  have hB_big_comp : IsCompact B_big := isCompact_closedBall 0 (R₀ + 1)
  have hB_big_ne : B_big.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨z_h, _, hzh⟩ := hB_big_comp.exists_isMaxOn hB_big_ne hhess_cont.norm.continuousOn
  let B_H : ℝ := ‖TauCeti.hessianOperator L z_h‖ + 1
  have hBH_pos : 0 < B_H := by positivity
  have hBH_bound : ∀ z ∈ B_big, ‖TauCeti.hessianOperator L z‖ ≤ B_H := fun z hz ↦
    (hzh hz).trans (by dsimp [B_H]; linarith)
  have hlip : ∀ x ∈ B_big, ∀ y ∈ B_big, ‖gradient L y - gradient L x‖ ≤ B_H * ‖y - x‖ := by
    intro x hx y hy
    refine Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hgrad_c1.differentiable one_ne_zero z)
      (fun z hz ↦ ?_) (convex_closedBall 0 (R₀ + 1)) hx hy
    rw [TauCeti.fderiv_gradient]
    exact hBH_bound z hz
  exact ⟨M, R₀, G, B_H, hK_comp, hball_sub_K, hR₀_pos, hK_sub_R₀, hG_pos, hBH_pos,
    fun x hx ↦ (hxg hx).trans (by dsimp [G]; linarith), hBH_bound, hlip⟩

lemma smooth_step_sublevel_descent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : E → ℝ} (hL : Differentiable ℝ L) (hgrad_cont : Continuous (gradient L))
    {M R_K G B_H μ : ℝ}
    (hK_sub : {x : E | L x ≤ M} ⊆ Metric.closedBall (0 : E) R_K)
    (hG : ∀ x, L x ≤ M → ‖gradient L x‖ ≤ G)
    (hlip : ∀ x ∈ Metric.closedBall (0 : E) (R_K + 1),
      ∀ y ∈ Metric.closedBall (0 : E) (R_K + 1),
        ‖gradient L y - gradient L x‖ ≤ B_H * ‖y - x‖)
    (hμ_pos : 0 < μ) (hμG : μ * G < 1) (hμBH : μ * B_H < 1)
    {x : E} (hx : L x ≤ M) :
    L (x - μ • gradient L x) ≤ L x - (μ / 2) * ‖gradient L x‖ ^ 2 ∧
      L (x - μ • gradient L x) ≤ M := by
  let y : E := x - μ • gradient L x
  have hx_R : ‖x‖ ≤ R_K := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hK_sub hx
  have hstep_norm : ‖y - x‖ < 1 := by
    have h1 : y - x = -(μ • gradient L x) := by dsimp [y]; abel
    rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg hμ_pos.le]
    exact (mul_le_mul_of_nonneg_left (hG x hx) hμ_pos.le).trans_lt hμG
  have hx_big : x ∈ Metric.closedBall (0 : E) (R_K + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hy_big : y ∈ Metric.closedBall (0 : E) (R_K + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by simpa using norm_add_le x (y - x)
      _ ≤ R_K + 1 := by linarith
  let γ : ℝ → E := fun s ↦ x + s • (y - x)
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Metric.closedBall (0 : E) (R_K + 1) := by
    intro s hs
    have hconv := convex_closedBall (0 : E) (R_K + 1) hx_big hy_big
      (sub_nonneg.2 hs.2) hs.1 (by ring)
    convert hconv using 1
    simp [γ, sub_smul, smul_sub]; abel
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ L (γ τ) - τ * ⟪gradient L x, y - x⟫_ℝ)
        ⟪gradient L (γ s) - gradient L x, y - x⟫_ℝ s := by
    intro s _
    have hseg : HasDerivAt γ (y - x) s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (y - x)).const_add x
    have hf : HasFDerivAt L (innerSL ℝ (gradient L (γ s))) (γ s) :=
      (hasGradientAt_iff_hasFDerivAt.1 (hL (γ s)).hasGradientAt).congr_fderiv (by ext v; simp)
    have h1 : HasDerivAt (fun τ ↦ L (γ τ)) ⟪gradient L (γ s), y - x⟫_ℝ s := by
      simpa [Function.comp_def] using hf.comp_hasDerivAt s hseg
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ * ⟪gradient L x, y - x⟫_ℝ) ⟪gradient L x, y - x⟫_ℝ s := by
      simpa using (hasDerivAt_id' s).mul_const ⟪gradient L x, y - x⟫_ℝ
    exact (HasDerivAt.sub h1 h2).congr_deriv (by rw [inner_sub_left])
  have hint : IntervalIntegrable (fun s : ℝ ↦ ⟪gradient L (γ s) - gradient L x, y - x⟫_ℝ)
      volume 0 1 :=
    (((hgrad_cont.comp (by fun_prop)).sub continuous_const).inner
      continuous_const).intervalIntegrable 0 1
  have hftc : (L y - 1 * ⟪gradient L x, y - x⟫_ℝ) - (L x - 0 * ⟪gradient L x, y - x⟫_ℝ) =
      ∫ s in (0 : ℝ)..1, ⟪gradient L (γ s) - gradient L x, y - x⟫_ℝ := by
    simpa [γ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  have hint_le : ∫ s in (0 : ℝ)..1, ⟪gradient L (γ s) - gradient L x, y - x⟫_ℝ ≤
      ∫ s in (0 : ℝ)..1, B_H * s * ‖y - x‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on zero_le_one hint
      ((by fun_prop : Continuous fun s : ℝ ↦ B_H * s * ‖y - x‖ ^ 2).intervalIntegrable 0 1)
      fun s hs ↦ ?_
    calc ⟪gradient L (γ s) - gradient L x, y - x⟫_ℝ
        ≤ ‖gradient L (γ s) - gradient L x‖ * ‖y - x‖ := real_inner_le_norm _ _
      _ ≤ (B_H * ‖γ s - x‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (hlip x hx_big (γ s) (hγ_mem s hs)) (norm_nonneg _)
      _ = B_H * s * ‖y - x‖ ^ 2 := by
          rw [show γ s - x = s • (y - x) by simp [γ], norm_smul, Real.norm_of_nonneg hs.1]; ring
  have hint_val : ∫ s in (0 : ℝ)..1, B_H * s * ‖y - x‖ ^ 2 = (B_H / 2) * ‖y - x‖ ^ 2 := by
    calc ∫ s in (0 : ℝ)..1, B_H * s * ‖y - x‖ ^ 2
        = (B_H * ‖y - x‖ ^ 2) * ∫ s in (0 : ℝ)..1, s := by
            rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
      _ = (B_H / 2) * ‖y - x‖ ^ 2 := by rw [integral_id]; ring
  have hquad : L y ≤ L x + ⟪gradient L x, y - x⟫_ℝ + (B_H / 2) * ‖y - x‖ ^ 2 := by
    linarith [hftc, hint_le, hint_val]
  have hyx : y - x = -(μ • gradient L x) := by dsimp [y]; abel
  rw [hyx, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg hμ_pos.le, mul_pow] at hquad
  have hdesc : L y ≤ L x - (μ / 2) * ‖gradient L x‖ ^ 2 := by
    have hcoeff : (μ / 2) * ‖gradient L x‖ ^ 2 ≤
        (μ - (B_H / 2) * μ ^ 2) * ‖gradient L x‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith
    linarith
  exact ⟨hdesc, hdesc.trans (by nlinarith [sq_nonneg ‖gradient L x‖])⟩

lemma converges_of_sublevel_descent_and_analytic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : E → ℝ} (hL : ∀ x : E, AnalyticAt ℝ L x)
    {K : Set E} (hK : IsCompact K) {μ : ℝ} (hμ : 0 < μ) {x₀ : E}
    (hx_mem : ∀ t : ℕ, gradientDescentIter L μ x₀ t ∈ K)
    (hdesc : ∀ t : ℕ,
      L (gradientDescentIter L μ x₀ (t + 1)) ≤
        L (gradientDescentIter L μ x₀ t) -
          (μ / 2) * ‖gradient L (gradientDescentIter L μ x₀ t)‖ ^ 2) :
    (∃ x_star : E, Tendsto (gradientDescentIter L μ x₀) atTop (𝓝 x_star)) ∧
      Summable (fun t ↦
        ‖gradientDescentIter L μ x₀ (t + 1) - gradientDescentIter L μ x₀ t‖) ∧
      gradient L (limUnder atTop (gradientDescentIter L μ x₀)) = 0 := by
  let x : ℕ → E := gradientDescentIter L μ x₀
  have hL_smooth : ContDiff ℝ (⊤ : ℕ∞) L :=
    contDiff_iff_contDiffAt.2 fun z ↦ (hL z).contDiffAt
  have hL_cont : Continuous L := hL_smooth.continuous
  have hgrad_cont : Continuous (gradient L) :=
    (hL_smooth.gradient_right (m := 1) (by norm_num)).continuous
  obtain ⟨x_star, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hx_mem
  have hL_anti : Antitone (fun t ↦ L (x t)) :=
    antitone_nat_of_succ_le fun t ↦ by
      have ht := hdesc t
      have hsq : 0 ≤ (μ / 2) * ‖gradient L (x t)‖ ^ 2 := by positivity
      change L (x (t + 1)) ≤ L (x t)
      linarith
  have hL_bdd : BddBelow (range fun t ↦ L (x t)) := by
    obtain ⟨z_min, _, hz_min⟩ := hK.exists_isMinOn ⟨x 0, hx_mem 0⟩ hL_cont.continuousOn
    exact ⟨L z_min, by rintro _ ⟨t, rfl⟩; exact hz_min (hx_mem t)⟩
  have hL_lim_inf : Tendsto (fun t ↦ L (x t)) atTop (𝓝 (⨅ t, L (x t))) :=
    tendsto_atTop_ciInf hL_anti hL_bdd
  have hL_subseq : Tendsto (fun k ↦ L (x (φ k))) atTop (𝓝 (L x_star)) :=
    (hL_cont.tendsto x_star).comp hφ_lim
  have hL_eq : ⨅ t, L (x t) = L x_star :=
    tendsto_nhds_unique (hL_lim_inf.comp hφ_mono.tendsto_atTop) hL_subseq
  have hL_lim : Tendsto (fun t ↦ L (x t)) atTop (𝓝 (L x_star)) := hL_eq ▸ hL_lim_inf
  have hL_ge : ∀ t : ℕ, L x_star ≤ L (x t) := fun t ↦ hL_eq ▸ ciInf_le hL_bdd t
  have hgrad_star : gradient L x_star = 0 := by
    have hdiff_zero : Tendsto (fun t ↦ (L (x t) - L (x (t + 1))) / (μ / 2)) atTop (𝓝 0) := by
      have hd : Tendsto (fun t ↦ L (x t) - L (x (t + 1))) atTop (𝓝 0) := by
        simpa using hL_lim.sub (hL_lim.comp (tendsto_add_atTop_nat 1))
      simpa using hd.div_const (μ / 2)
    have hsq_zero : Tendsto (fun t ↦ ‖gradient L (x t)‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ ?_) hdiff_zero
      rw [le_div_iff₀ (half_pos hμ)]
      have ht := hdesc t
      change L (x (t + 1)) ≤ L (x t) - (μ / 2) * ‖gradient L (x t)‖ ^ 2 at ht
      linarith
    have hsub_sq : Tendsto (fun k ↦ ‖gradient L (x (φ k))‖ ^ 2) atTop
        (𝓝 (‖gradient L x_star‖ ^ 2)) :=
      (((hgrad_cont.tendsto x_star).comp hφ_lim).norm).pow 2
    have h0 : ‖gradient L x_star‖ ^ 2 = 0 :=
      tendsto_nhds_unique hsub_sq (hsq_zero.comp hφ_mono.tendsto_atTop)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 h0)
  obtain ⟨θ, hθ, C_kl, hC_kl, r_kl, hr_kl, hkl⟩ :=
    exists_lojasiewicz_gradient_inequality_of_analyticAt (hL x_star)
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  let e : ℕ → ℝ := fun t ↦ L (x t) - L x_star
  have he_nn : ∀ t : ℕ, 0 ≤ e t := fun t ↦ sub_nonneg.2 (hL_ge t)
  have he_anti : ∀ t : ℕ, e (t + 1) ≤ e t := fun t ↦ sub_le_sub_right (hL_anti (Nat.le_succ t)) _
  let ψ : ℝ → ℝ := fun s ↦ (1 - θ)⁻¹ * s ^ (1 - θ)
  have hψ_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ψ s := fun s hs ↦
    mul_nonneg (inv_nonneg.2 h1θ.le) (Real.rpow_nonneg hs _)
  have hstep_kl : ∀ t : ℕ, x t ∈ Metric.ball x_star r_kl →
      ‖x (t + 1) - x t‖ ≤ 2 * C_kl * (ψ (e t) - ψ (e (t + 1))) := by
    intro t hxt_ball
    have hstep_eq : ‖x (t + 1) - x t‖ = μ * ‖gradient L (x t)‖ := by
      have h1 : x (t + 1) - x t = -(μ • gradient L (x t)) := by
        dsimp [x]; rw [gradientDescentIter_succ]; abel
      rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg hμ.le]
    rcases (he_nn t).eq_or_lt with het0 | het_pos
    · have het1_0 : e (t + 1) = 0 := le_antisymm ((he_anti t).trans het0.symm.le) (he_nn (t + 1))
      have hdiff0 : L (x t) - L (x (t + 1)) = 0 := by dsimp [e] at het0 het1_0; linarith
      have hg0 : ‖gradient L (x t)‖ = 0 :=
        sq_eq_zero_iff.1 (by nlinarith [hdesc t, sq_nonneg ‖gradient L (x t)‖])
      rw [hstep_eq, hg0, mul_zero, ← het0, het1_0, sub_self, mul_zero]
    · have hkl_t : (e t) ^ θ ≤ C_kl * ‖gradient L (x t)‖ := by
        simpa [e, abs_of_pos het_pos] using hkl (x t) hxt_ball
      have hg_pos : 0 < ‖gradient L (x t)‖ := by
        have hpow_pos : 0 < (e t) ^ θ := Real.rpow_pos_of_pos het_pos θ
        by_contra hle
        push Not at hle
        have hg0 : ‖gradient L (x t)‖ = 0 := le_antisymm hle (norm_nonneg _)
        rw [hg0, mul_zero] at hkl_t
        exact hpow_pos.not_ge hkl_t
      have het_lt : e (t + 1) < e t := by
        have hd := hdesc t
        have hpos_sq : 0 < (μ / 2) * ‖gradient L (x t)‖ ^ 2 := by positivity
        dsimp [e]; linarith
      have hψ_cont : ContinuousOn ψ (Set.Icc (e (t + 1)) (e t)) :=
        ((Real.continuous_rpow_const h1θ.le).const_mul (1 - θ)⁻¹).continuousOn
      have hψ_deriv : ∀ s ∈ Set.Ioo (e (t + 1)) (e t), HasDerivAt ψ (s ^ (-θ)) s := by
        intro s hs
        have hs_pos : 0 < s := (he_nn (t + 1)).trans_lt hs.1
        have hd := (Real.hasDerivAt_rpow_const (x := s) (p := 1 - θ)
          (Or.inl hs_pos.ne')).const_mul (1 - θ)⁻¹
        refine hd.congr_deriv ?_
        rw [← mul_assoc, inv_mul_cancel₀ h1θ.ne', one_mul, show (1 - θ) - 1 = -θ by ring]
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ (fun s ↦ s ^ (-θ))
        het_lt hψ_cont hψ_deriv
      have hc_pos : 0 < c := (he_nn (t + 1)).trans_lt hc_mem.1
      have hsub_pos : 0 < e t - e (t + 1) := sub_pos.2 het_lt
      have hmvt : ψ (e t) - ψ (e (t + 1)) = c ^ (-θ) * (e t - e (t + 1)) := by
        rw [eq_div_iff hsub_pos.ne'] at hc_eq; linarith
      have hc_pow : (e t) ^ (-θ) ≤ c ^ (-θ) := by
        rw [Real.rpow_neg het_pos.le, Real.rpow_neg hc_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos θ)
          (Real.rpow_le_rpow hc_pos.le hc_mem.2.le (by linarith [hθ.1]))
      have hinv_kl : (C_kl * ‖gradient L (x t)‖)⁻¹ ≤ (e t) ^ (-θ) := by
        rw [Real.rpow_neg het_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos het_pos θ) hkl_t
      have hdec_e : (μ / 2) * ‖gradient L (x t)‖ ^ 2 ≤ e t - e (t + 1) := by
        dsimp [e]; linarith [hdesc t]
      have hψ_diff_ge : (2 * C_kl)⁻¹ * ‖x (t + 1) - x t‖ ≤ ψ (e t) - ψ (e (t + 1)) := by
        rw [hmvt, hstep_eq]
        calc (2 * C_kl)⁻¹ * (μ * ‖gradient L (x t)‖)
            = (C_kl * ‖gradient L (x t)‖)⁻¹ * ((μ / 2) * ‖gradient L (x t)‖ ^ 2) := by
                field_simp [hC_kl.ne', hg_pos.ne']
          _ ≤ (e t) ^ (-θ) * (e t - e (t + 1)) :=
              mul_le_mul hinv_kl hdec_e (by positivity) (Real.rpow_nonneg het_pos.le _)
          _ ≤ c ^ (-θ) * (e t - e (t + 1)) :=
              mul_le_mul_of_nonneg_right hc_pow hsub_pos.le
      have hmul := mul_le_mul_of_nonneg_left hψ_diff_ge (by positivity : 0 ≤ 2 * C_kl)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
  have hψ_lim : Tendsto (fun k ↦ dist (x (φ k)) x_star + 2 * C_kl * ψ (e (φ k))) atTop (𝓝 0) := by
    have hd0 : Tendsto (fun k ↦ dist (x (φ k)) x_star) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 hφ_lim
    have he0 : Tendsto (fun k ↦ e (φ k)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ L (x t) - L x_star) atTop (𝓝 0) := by
        simpa using hL_lim.sub_const (L x_star)
      exact h1.comp hφ_mono.tendsto_atTop
    have hψ0 : Tendsto (fun k ↦ ψ (e (φ k))) atTop (𝓝 0) := by
      have hc := (((Real.continuous_rpow_const h1θ.le).const_mul (1 - θ)⁻¹).tendsto 0).comp he0
      have hc' : Tendsto (fun k ↦ (1 - θ)⁻¹ * e (φ k) ^ (1 - θ)) atTop
          (𝓝 ((1 - θ)⁻¹ * (0 : ℝ) ^ (1 - θ))) := hc
      simpa [ψ, Real.zero_rpow h1θ.ne'] using hc'
    simpa using hd0.add (hψ0.const_mul (2 * C_kl))
  obtain ⟨k₀, hk₀⟩ := (hψ_lim.eventually (Iio_mem_nhds hr_kl)).exists
  let t₀ : ℕ := φ k₀
  have htrap : ∀ m : ℕ, x (t₀ + m) ∈ Metric.ball x_star r_kl := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | m
      · rw [Nat.add_zero, Metric.mem_ball]
        have hnn : 0 ≤ 2 * C_kl * ψ (e t₀) :=
          mul_nonneg (by positivity) (hψ_nn _ (he_nn t₀))
        linarith [hk₀]
      · have htele_x : x (t₀ + (m + 1)) - x t₀ =
            ∑ j ∈ Finset.range (m + 1), (x (t₀ + j + 1) - x (t₀ + j)) := by
          clear ih
          induction m with
          | zero => simp
          | succ r ihr =>
            rw [Finset.sum_range_succ, ← ihr, sub_add_sub_cancel']
            rw [show t₀ + (r + 1 + 1) = t₀ + (r + 1) + 1 by omega]
        have htele_ψ : ∑ j ∈ Finset.range (m + 1), (ψ (e (t₀ + j)) - ψ (e (t₀ + j + 1))) =
            ψ (e t₀) - ψ (e (t₀ + (m + 1))) := by
          clear ih htele_x
          induction m with
          | zero => simp
          | succ r ihr =>
            rw [Finset.sum_range_succ, ihr, sub_add_sub_cancel, Nat.add_assoc]
        have hsum_le : ‖x (t₀ + (m + 1)) - x t₀‖ ≤ 2 * C_kl * ψ (e t₀) := by
          calc ‖x (t₀ + (m + 1)) - x t₀‖
              ≤ ∑ j ∈ Finset.range (m + 1), ‖x (t₀ + j + 1) - x (t₀ + j)‖ := by
                rw [htele_x]; exact norm_sum_le _ _
            _ ≤ ∑ j ∈ Finset.range (m + 1), 2 * C_kl * (ψ (e (t₀ + j)) - ψ (e (t₀ + j + 1))) :=
                Finset.sum_le_sum fun j hj ↦ hstep_kl (t₀ + j) (ih j (Finset.mem_range.1 hj))
            _ = 2 * C_kl * (ψ (e t₀) - ψ (e (t₀ + (m + 1)))) := by
                rw [← Finset.mul_sum, htele_ψ]
            _ ≤ 2 * C_kl * ψ (e t₀) :=
                mul_le_mul_of_nonneg_left
                  (by linarith [hψ_nn _ (he_nn (t₀ + (m + 1)))]) (by positivity)
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖x (t₀ + (m + 1)) - x_star‖
            ≤ ‖x (t₀ + (m + 1)) - x t₀‖ + ‖x t₀ - x_star‖ := norm_sub_le_norm_sub_add_norm_sub ..
          _ ≤ 2 * C_kl * ψ (e t₀) + dist (x t₀) x_star := by rw [dist_eq_norm]; linarith
          _ < r_kl := by linarith [hk₀]
  have hsum_tail : Summable (fun m : ℕ ↦ ‖x (t₀ + m + 1) - x (t₀ + m)‖) := by
    refine summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (c := 2 * C_kl * ψ (e t₀)) fun N ↦ ?_
    have htele_ψ : ∑ j ∈ Finset.range N, (ψ (e (t₀ + j)) - ψ (e (t₀ + j + 1))) =
        ψ (e t₀) - ψ (e (t₀ + N)) := by
      induction N with
      | zero => simp
      | succ r ihr => rw [Finset.sum_range_succ, ihr, sub_add_sub_cancel, Nat.add_assoc]
    calc ∑ j ∈ Finset.range N, ‖x (t₀ + j + 1) - x (t₀ + j)‖
        ≤ ∑ j ∈ Finset.range N, 2 * C_kl * (ψ (e (t₀ + j)) - ψ (e (t₀ + j + 1))) :=
          Finset.sum_le_sum fun j _ ↦ hstep_kl (t₀ + j) (htrap j)
      _ = 2 * C_kl * (ψ (e t₀) - ψ (e (t₀ + N))) := by rw [← Finset.mul_sum, htele_ψ]
      _ ≤ 2 * C_kl * ψ (e t₀) :=
          mul_le_mul_of_nonneg_left (by linarith [hψ_nn _ (he_nn (t₀ + N))]) (by positivity)
  have hsum_full : Summable (fun t : ℕ ↦ ‖x (t + 1) - x t‖) := by
    have hshift : Summable (fun m : ℕ ↦ ‖x ((m + t₀) + 1) - x (m + t₀)‖) := by
      convert hsum_tail using 1
      ext m
      rw [show m + t₀ = t₀ + m from Nat.add_comm m t₀]
    exact (summable_nat_add_iff t₀).1 hshift
  have hcauchy : CauchySeq x :=
    cauchySeq_of_summable_dist (by
      refine hsum_full.congr fun t ↦ ?_
      rw [dist_comm, dist_eq_norm])
  obtain ⟨x_lim, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxeq_star : x_lim = x_star :=
    tendsto_nhds_unique (hx_lim.comp hφ_mono.tendsto_atTop) hφ_lim
  rw [hxeq_star] at hx_lim
  refine ⟨⟨x_star, hx_lim⟩, hsum_full, ?_⟩
  rw [hx_lim.limUnder_eq, hgrad_star]

/-- **Absil–Mahony–Andrews Convergence Theorem for Analytic Gradient Descent.**
If `L : E → ℝ` is real-analytic everywhere and coercive (`Tendsto L (cocompact E) atTop`) on a
finite-dimensional real inner product space `E`, then for every `R > 0` there exists `μ₀ > 0`
such that for every stepsize `μ ∈ Set.Ioo 0 μ₀` and every `x₀ ∈ Metric.ball 0 R`:
1. `gradientDescentIter L μ x₀` converges in `E`,
2. the step norms `‖x_{t+1} - x_t‖` are summable, and
3. `gradient L (limUnder atTop (gradientDescentIter L μ x₀)) = 0`. -/
theorem exists_stepsize_converges_gradientDescentIter_of_analytic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : E → ℝ} (hL : ∀ x : E, AnalyticAt ℝ L x)
    (hcoerc : Tendsto L (cocompact E) atTop) {R : ℝ} (hR : 0 < R) :
    ∃ μ₀ > 0, ∀ μ ∈ Set.Ioo 0 μ₀, ∀ x₀ ∈ Metric.ball (0 : E) R,
      (∃ x_star : E, Tendsto (gradientDescentIter L μ x₀) atTop (𝓝 x_star)) ∧
      Summable (fun t ↦
        ‖gradientDescentIter L μ x₀ (t + 1) - gradientDescentIter L μ x₀ t‖) ∧
      gradient L (limUnder atTop (gradientDescentIter L μ x₀)) = 0 := by
  obtain ⟨M, R_K, G, B_H, hK_comp, hball_K, _, hK_sub, _, _, hG, _, hlip⟩ :=
    exists_sublevel_compact_and_bounds hL hcoerc hR
  have hL_smooth : ContDiff ℝ (⊤ : ℕ∞) L :=
    contDiff_iff_contDiffAt.2 fun x ↦ (hL x).contDiffAt
  have hL_diff : Differentiable ℝ L := hL_smooth.differentiable (by simp)
  have hgrad_cont : Continuous (gradient L) :=
    (hL_smooth.gradient_right (m := 1) (by norm_num)).continuous
  let μ₀ : ℝ := min (G + 1)⁻¹ (B_H + 1)⁻¹
  have hμ₀_pos : 0 < μ₀ := lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  refine ⟨μ₀, hμ₀_pos, fun μ hμ x₀ hx₀ ↦ ?_⟩
  have hμG : μ * G < 1 := by
    have hlt : μ < (G + 1)⁻¹ := hμ.2.trans_le (min_le_left _ _)
    have hmul : μ * (G + 1) < 1 := by
      calc μ * (G + 1) < (G + 1)⁻¹ * (G + 1) := mul_lt_mul_of_pos_right hlt (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith [hμ.1]
  have hμBH : μ * B_H < 1 := by
    have hlt : μ < (B_H + 1)⁻¹ := hμ.2.trans_le (min_le_right _ _)
    have hmul : μ * (B_H + 1) < 1 := by
      calc μ * (B_H + 1) < (B_H + 1)⁻¹ * (B_H + 1) := mul_lt_mul_of_pos_right hlt (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith [hμ.1]
  have hx_inv : ∀ t : ℕ, gradientDescentIter L μ x₀ t ∈ {x : E | L x ≤ M} := by
    intro t
    induction t with
    | zero => exact hball_K hx₀
    | succ t ih =>
      rw [gradientDescentIter_succ]
      exact (smooth_step_sublevel_descent hL_diff hgrad_cont hK_sub hG hlip hμ.1 hμG hμBH ih).2
  have hx_desc : ∀ t : ℕ,
      L (gradientDescentIter L μ x₀ (t + 1)) ≤
        L (gradientDescentIter L μ x₀ t) -
          (μ / 2) * ‖gradient L (gradientDescentIter L μ x₀ t)‖ ^ 2 := fun t ↦ by
    rw [gradientDescentIter_succ]
    exact (smooth_step_sublevel_descent hL_diff hgrad_cont hK_sub hG hlip hμ.1 hμG hμBH
      (hx_inv t)).1
  exact converges_of_sublevel_descent_and_analytic hL hK_comp hμ.1 hx_inv hx_desc

end GradientDescentConvergence

end Optimization
