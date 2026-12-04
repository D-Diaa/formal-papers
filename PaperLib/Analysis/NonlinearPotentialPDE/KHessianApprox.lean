/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianRegularize

import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianSolver
import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeAlgebra
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianBarrier
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Classical
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Measure
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMeasure.Subharmonic
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMollify
import PaperLib.Analysis.NonlinearPotentialPDE.KHessianSubharmonic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Global $C^2$ Approximation and Local Classical Consistency for $k$-Hessian Measures

Builds on `KHessianRegularize`, `KHessianBarrier`, and `KHessianMeasure` to prove two core
foundational theorems for uniformly $(k - 1)$-convex domains $\Omega \subseteq \mathbb{R}^{n+1}$:

1. **Global $C^2$ approximation (`exists_c2_approx_of_continuousNearBoundaryZero`)**: for every
   viscosity $k$-subharmonic function $u \in \Phi^k(\Omega)$ with $u \le 0$ on $\Omega$ and
   `ContinuousNearBoundaryZero Ω (-u)`, there exists a sequence of globally $C^2$ functions
   `φSeq j : E → ℝ` with `φSeq j ≤ 0` on `Ω`, `φSeq j = 0` on `frontier Ω`, $k$-admissible
   Hessian on `Ω`, converging pointwise everywhere on `Ω` to `u`, agreeing with shifted radial
   mollifications of truncations on every compact subset of `Ω`, and converging uniformly to
   `u.toReal` on a compact collar `{x ∈ closure Ω | -c_col ≤ Ψ x}` around `frontier Ω`.
2. **Local classical consistency (`IsTrudingerWangMeasureOp.restrict_eq_of_eqOn_ball_contDiffOn`)**:
   by differentiating `pvMoll` under the integral sign (`pv_hess_moll_eq_int`) and
   passing to the vague limit along `φSeq`, any Trudinger–Wang measure operator `μOp` agrees with
   `F_k[w] dx` on any open ball `ball x₀ R ⊆ Ω` where a function `u ∈ Φ^k(Ω)` with `u ≤ 0` and
   `ContinuousNearBoundaryZero Ω (-u)` coincides with a $C^2$ function `w`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal

namespace TauCeti.PDE

section KHessianApprox

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Viscosity Helpers and Defining-Function Collar Geometry -/

/-- Truncating a viscosity $k$-subharmonic function below by a real constant preserves viscosity
$k$-subharmonicity. -/
theorem isKSubharmonicOn_max_const {k : ℕ} (hkN : k ≤ n + 1)
    {Ω : Set E} {u : E → EReal} (hu : IsKSubharmonicOn k Ω u) (c : ℝ) :
    IsKSubharmonicOn k Ω (fun x => max (u x) (c : EReal)) :=
  isKSubharmonicOn_max hu (isKSubharmonicOn_const hkN c)

private lemma upperSemicontinuousOn_add_coe {S : Set E} {u : E → EReal} {f : E → ℝ}
    (hu : UpperSemicontinuousOn u S) (hf : ContinuousOn f S) :
    UpperSemicontinuousOn (fun x => u x + (f x : EReal)) S := by
  intro x hx b hb
  by_cases htop : b = ⊤
  · subst htop
    by_cases hut : u x = ⊤
    · simp [hut] at hb
    · filter_upwards [hu x hx ⊤ (lt_top_iff_ne_top.mpr hut)] with y hy
      exact EReal.add_lt_top hy.ne (EReal.coe_ne_top _)
  · by_cases hbot : b = ⊥
    · subst hbot; exact absurd hb (not_lt_bot)
    · lift b to ℝ using ⟨htop, hbot⟩
      by_cases hub : u x = ⊥
      · have h1 := hu x hx ((b - f x - 1 : ℝ) : EReal) (by
          dsimp only; rw [hub]; exact EReal.bot_lt_coe _)
        have h2 : ∀ᶠ y in 𝓝[S] x, f y < f x + 1 :=
          (hf x hx).eventually (Iio_mem_nhds (by linarith))
        filter_upwards [h1, h2] with y hy1 hy2
        calc u y + (f y : EReal)
            < ((b - f x - 1 : ℝ) : EReal) + ((f x + 1 : ℝ) : EReal) :=
              EReal.add_lt_add_of_lt_of_le hy1 (EReal.coe_le_coe_iff.mpr hy2.le)
                (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
          _ = (b : EReal) := by rw [← EReal.coe_add]; congr 1; ring
      · have hut : u x ≠ ⊤ := fun h => by simp [h] at hb
        lift u x to ℝ using ⟨hut, hub⟩ with r hr
        have hlt : r + f x < b := by
          rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hb; exact hb
        set δ : ℝ := (b - (r + f x)) / 3
        have hδ : 0 < δ := by dsimp only [δ]; linarith
        have h1 := hu x hx ((r + δ : ℝ) : EReal) (by
          dsimp only; rw [← hr, EReal.coe_lt_coe_iff]; linarith)
        have h2 : ∀ᶠ y in 𝓝[S] x, f y < f x + δ :=
          (hf x hx).eventually (Iio_mem_nhds (by linarith))
        filter_upwards [h1, h2] with y hy1 hy2
        calc u y + (f y : EReal)
            < ((r + δ : ℝ) : EReal) + ((f x + δ : ℝ) : EReal) :=
              EReal.add_lt_add_of_lt_of_le hy1 (EReal.coe_le_coe_iff.mpr hy2.le)
                (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
          _ < (b : EReal) := by
              rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; dsimp only [δ]; linarith

/-- Adding a `C²` function with $k$-admissible Hessian preserves viscosity $k$-subharmonicity. -/
theorem isKSubharmonicOn_add_c2 {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → EReal} (hu : IsKSubharmonicOn k Ω u)
    {q : E → ℝ} (hq : ContDiffOn ℝ 2 q Ω)
    (hq_adm : ∀ x ∈ Ω, IsKAdmissibleMatrix k (euclidHessian q x)) :
    IsKSubharmonicOn k Ω (fun x => u x + (q x : EReal)) := by
  refine isKSubharmonicOn_of_touch_above hk1 hkN
    (fun _ hx => EReal.add_lt_top (hu.lt_top hx).ne (EReal.coe_ne_top _))
    (upperSemicontinuousOn_add_coe hu.upperSemicontinuousOn hq.continuousOn)
    (fun x₀ hx₀ φ hφ htouch hle => ?_)
  have hq_at := hq.contDiffAt (hΩ.mem_nhds hx₀)
  have hsub_adm : IsKAdmissibleMatrix k (euclidHessian (fun y => φ y - q y) x₀) :=
    pv_isKAdm_touch_above hk1 hkN hΩ hu hx₀ (hφ.sub hq_at)
      (by
        have h := congrArg (fun z : EReal => z - (q x₀ : EReal)) htouch
        rw [EReal.add_sub_cancel_right, ← EReal.coe_sub] at h
        exact h)
      (hle.mono fun y hy => by
        have h := add_le_add hy (le_refl (-(q y : EReal)))
        rw [← sub_eq_add_neg, EReal.add_sub_cancel_right, ← sub_eq_add_neg, ← EReal.coe_sub] at h
        exact h)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  obtain ⟨r₁, hr₁, hφ_ev⟩ := Metric.mem_nhds_iff.mp (hφ.eventually (by norm_num))
  set r₀ : ℝ := min r r₁
  have hr₀ : 0 < r₀ := lt_min hr hr₁
  have hφ_on : ContDiffOn ℝ 2 φ (ball x₀ r₀) := fun y hy =>
    (hφ_ev (ball_subset_ball (min_le_right _ _) hy)).contDiffWithinAt
  have hq_on : ContDiffOn ℝ 2 q (ball x₀ r₀) :=
    hq.mono ((ball_subset_ball (min_le_left _ _)).trans hball)
  have hhess : euclidHessian φ x₀ =
      euclidHessian (fun y => φ y - q y) x₀ + euclidHessian q x₀ := by
    rw [hessianMatrix_sub_on isOpen_ball (mem_ball_self hr₀) hφ_on hq_on, sub_add_cancel]
  rw [hhess]
  exact hsub_adm.addPV hkN (hq_adm x₀ hx₀)

/-- Any open neighborhood `V ⊇ frontier Ω` contains a defining-function boundary collar
`{x ∈ closure Ω | -c ≤ Ψ x}` for some `c > 0`. -/
theorem exists_sublevel_collar_subset {Ω V : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hV_open : IsOpen V) (hfr_sub : frontier Ω ⊆ V)
    {Ψ : E → ℝ} (hΨ_cont : Continuous Ψ) (hΨ_neg : ∀ x ∈ Ω, Ψ x < 0) :
    ∃ c : ℝ, 0 < c ∧ {x ∈ closure Ω | -c ≤ Ψ x} ⊆ V := by
  let K : Set E := closure Ω \ V
  have hK_comp : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_closure.sdiff hV_open)
      (hΩ_bdd.closure.subset sdiff_subset)
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    by_contra hxV
    have : x ∈ K := ⟨hx.1, hxV⟩
    rw [hK_empty] at this
    exact this
  · obtain ⟨x₀, hx₀K, hx₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hΨ_cont.continuousOn
    have hx₀_mem : x₀ ∈ Ω := by
      have hnot_fr : x₀ ∉ frontier Ω := fun h => hx₀K.2 (hfr_sub h)
      rw [frontier, hΩ_open.interior_eq] at hnot_fr
      by_contra hnot
      exact hnot_fr ⟨hx₀K.1, hnot⟩
    have hΨ0 : Ψ x₀ < 0 := hΨ_neg x₀ hx₀_mem
    refine ⟨(-Ψ x₀) / 2, by linarith, fun x hx => ?_⟩
    by_contra hxV
    have hle : Ψ x ≤ Ψ x₀ := hx₀_max ⟨hx.1, hxV⟩
    linarith [hx.2]

/-- Every closed sublevel set `{x ∈ closure Ω | Ψ x ≤ -c}` (`c > 0`) has a uniform positive
distance to `Ωᶜ`. -/
theorem exists_dist_pos_of_sublevel {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {Ψ : E → ℝ} (hΨ_cont : Continuous Ψ)
    (hΨ_zero : ∀ x ∈ frontier Ω, Ψ x = 0) {c : ℝ} (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ closure Ω, Ψ x ≤ -c → closedBall x r ⊆ Ω := by
  let K : Set E := {x ∈ closure Ω | Ψ x ≤ -c}
  have hK_closed : IsClosed K :=
    isClosed_closure.inter (isClosed_le hΨ_cont continuous_const)
  have hK_comp : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded hK_closed (hΩ_bdd.closure.subset fun _ h => h.1)
  have hK_sub : K ⊆ Ω := fun x hx => by
    by_contra hnot
    have hfr : x ∈ frontier Ω := by
      rw [frontier, hΩ_open.interior_eq]
      exact ⟨hx.1, hnot⟩
    linarith [hΨ_zero x hfr, hx.2]
  obtain ⟨r, hr, hthick⟩ := hK_comp.exists_thickening_subset_open hΩ_open hK_sub
  refine ⟨r / 2, half_pos hr, fun x hx hΨx y hy => hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨x, ⟨hx, hΨx⟩, ?_⟩
  have hd : dist y x ≤ r / 2 := by simpa [mem_closedBall] using hy
  linarith

/-- On any compact subset `K ⊆ Ω`, the defining function `Ψ` is bounded above by `-c` for some
`c > 0`. -/
theorem exists_sublevel_le_of_compact {Ω K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {Ψ : E → ℝ} (hΨ_cont : Continuous Ψ) (hΨ_neg : ∀ x ∈ Ω, Ψ x < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, Ψ x ≤ -c := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ h => False.elim h⟩
  · obtain ⟨x₀, hx₀K, hx₀_max⟩ := hK.exists_isMaxOn hKne hΨ_cont.continuousOn
    refine ⟨-Ψ x₀, neg_pos.mpr (hΨ_neg x₀ (hKΩ hx₀K)), fun x hx => ?_⟩
    have hle : Ψ x ≤ Ψ x₀ := hx₀_max hx
    linarith

/-! ### 2. Global $C^2$ Approximation of Functions in $\Phi^k(\Omega)$ -/

private lemma integrable_radMollifier_sub_mul {δ : ℝ} (hδ : 0 < δ) {f : E → ℝ}
    (hf_int : LocallyIntegrable f volume) (x : E) :
    Integrable (fun z : E => radMollifier (n := n) δ (x - z) * f z) volume := by
  have hcomp : IsCompact (closedBall x δ) := isCompact_closedBall x δ
  have h1 : IntegrableOn f (closedBall x δ) volume := hf_int.integrableOn_isCompact hcomp
  have hrm_cont : Continuous (fun z : E => radMollifier (n := n) δ (x - z)) :=
    (contDiff_radMollifier δ).continuous.comp (continuous_const.sub continuous_id)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hrm_cont.continuousOn
  have hmul : IntegrableOn (fun z : E => radMollifier (n := n) δ (x - z) * f z)
      (closedBall x δ) volume :=
    (h1.norm.const_mul M).mono' (hrm_cont.aestronglyMeasurable.mul h1.aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_closedBall).mpr (Filter.Eventually.of_forall fun z hz => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _)))
  refine (hmul.integrable_indicator measurableSet_closedBall).congr
    (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ closedBall x δ
  · exact indicator_of_mem hz _
  · rw [indicator_of_notMem hz]
    have hle_n : δ ≤ ‖x - z‖ := le_of_not_ge (by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hz; exact hz)
    dsimp only
    rw [radMollifier_eq_zero_of_le_norm hδ hle_n, zero_mul]

private lemma integral_radMollifier_sub {δ : ℝ} (hδ : 0 < δ) (x : E) :
    ∫ z : E, radMollifier (n := n) δ (x - z) = 1 := by
  rw [integral_sub_left_eq_self (radMollifier (n := n) δ) volume x, integral_radMollifier hδ]

private lemma mollify_le_const_of_le {δ C : ℝ} (hδ : 0 < δ) {f : E → ℝ}
    (hf_int : LocallyIntegrable f volume) (hle : ∀ y : E, f y ≤ C) (x : E) :
    pvMoll (n := n) δ f x ≤ C := by
  rw [mollify_eq_integral_sub]
  have hrm_int : Integrable (fun z : E => radMollifier (n := n) δ (x - z)) volume :=
    (integrable_radMollifier_sub_mul hδ (locallyIntegrable_const (1 : ℝ)) x).congr
      (Filter.Eventually.of_forall fun z => by simp)
  calc ∫ z : E, radMollifier (n := n) δ (x - z) * f z
      ≤ ∫ z : E, radMollifier (n := n) δ (x - z) * C :=
        integral_mono (integrable_radMollifier_sub_mul hδ hf_int x) (hrm_int.mul_const C) fun z =>
          mul_le_mul_of_nonneg_left (hle z) (radMollifier_nonneg hδ (x - z))
    _ = C := by rw [integral_mul_const, integral_radMollifier_sub hδ x, one_mul]

private lemma const_le_mollify_of_le {δ C : ℝ} (hδ : 0 < δ) {f : E → ℝ}
    (hf_int : LocallyIntegrable f volume) (hle : ∀ y : E, C ≤ f y) (x : E) :
    C ≤ pvMoll (n := n) δ f x := by
  have h : pvMoll (n := n) δ (fun y => -f y) x ≤ -C :=
    mollify_le_const_of_le (n := n) hδ (C := -C) hf_int.neg
      (fun y => neg_le_neg (hle y)) x
  have hneg : pvMoll (n := n) δ (fun y => -f y) x = -pvMoll (n := n) δ f x := by
    rw [mollify_apply, mollify_apply, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  rw [hneg] at h
  linarith

private lemma mollify_mono_pointwise {δ : ℝ} (hδ : 0 < δ) {f g : E → ℝ}
    (hf_int : LocallyIntegrable f volume) (hg_int : LocallyIntegrable g volume)
    (hle : ∀ y : E, f y ≤ g y) (x : E) :
    pvMoll (n := n) δ f x ≤ pvMoll (n := n) δ g x := by
  rw [mollify_eq_integral_sub, mollify_eq_integral_sub]
  exact integral_mono (integrable_radMollifier_sub_mul hδ hf_int x)
    (integrable_radMollifier_sub_mul hδ hg_int x) fun z =>
      mul_le_mul_of_nonneg_left (hle z) (radMollifier_nonneg hδ (x - z))

private lemma integral_radMollifier_sub_le {δ M : ℝ} (hδ : 0 < δ) {f : E → ℝ}
    (hf_int : LocallyIntegrable f volume) {x : E} {c : ℝ}
    (hbd : ∀ y : E, ‖y‖ ≤ δ → |f (x - y) - c| ≤ M) :
    |pvMoll (n := n) δ f x - c| ≤ M := by
  have h1 : ∀ y : E, ‖y‖ ≤ δ → c - M ≤ f (x - y) ∧ f (x - y) ≤ c + M := fun y hy => by
    have h := abs_le.mp (hbd y hy)
    exact ⟨by linarith, by linarith⟩
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hbd 0 (by simp [hδ.le]))
  let f' : E → ℝ := (closedBall x δ).indicator f + (closedBall x δ)ᶜ.indicator (fun _ => c)
  have hf'_eq : pvMoll (n := n) δ f x = pvMoll (n := n) δ f' x :=
    mollify_congr_closedBall hδ fun z hz => by
      dsimp only [f']
      rw [Pi.add_apply, indicator_of_mem hz, indicator_of_notMem (not_notMem.mpr hz), add_zero]
  have hf'_int : LocallyIntegrable f' volume :=
    (hf_int.indicator measurableSet_closedBall).add
      ((locallyIntegrable_const c).indicator measurableSet_closedBall.compl)
  have hhi : pvMoll (n := n) δ f' x ≤ c + M :=
    mollify_le_const_of_le hδ hf'_int (fun z => by
      dsimp only [f']
      by_cases hz : z ∈ closedBall x δ
      · rw [Pi.add_apply, indicator_of_mem hz, indicator_of_notMem (not_notMem.mpr hz), add_zero]
        have hnz : ‖x - z‖ ≤ δ := by
          rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hz; exact hz
        have h2 := (h1 (x - z) hnz).2
        rwa [sub_sub_cancel] at h2
      · rw [Pi.add_apply, indicator_of_notMem hz, indicator_of_mem hz, zero_add]
        linarith) x
  have hlo : c - M ≤ pvMoll (n := n) δ f' x :=
    const_le_mollify_of_le hδ hf'_int (fun z => by
      dsimp only [f']
      by_cases hz : z ∈ closedBall x δ
      · rw [Pi.add_apply, indicator_of_mem hz, indicator_of_notMem (not_notMem.mpr hz), add_zero]
        have hnz : ‖x - z‖ ≤ δ := by
          rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hz; exact hz
        have h2 := (h1 (x - z) hnz).1
        rwa [sub_sub_cancel] at h2
      · rw [Pi.add_apply, indicator_of_notMem hz, indicator_of_mem hz, zero_add]
        linarith) x
  rw [hf'_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma hessianMatrix_congr_eventuallyEq {f g : E → ℝ} {x : E} (h : f =ᶠ[𝓝 x] g) :
    euclidHessian f x = euclidHessian g x := by
  ext i j
  simp only [euclidHessian_apply]
  have hfd : (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
      fun y => fderiv ℝ g y (EuclideanSpace.single j 1) := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq]
  rw [hfd.fderiv_eq]

/-- **Global $C^2$ approximation of a viscosity $k$-subharmonic function vanishing continuously at
$\partial\Omega$**: constructs globally $C^2$ admissible functions `φSeq j` vanishing on
`frontier Ω`, nonpositive on `Ω`, converging pointwise everywhere on `Ω` to `u`, coinciding with
shifted mollifications of truncations on every compact subset of `Ω`, and converging uniformly on
a compact defining-function boundary collar. -/
theorem exists_c2_approx_of_continuousNearBoundaryZero {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω W : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    {Ψ : E → ℝ} (hW_sub : closure Ω ⊆ W) (hΨ_c2 : ContDiff ℝ 2 Ψ)
    (hΨ_neg : ∀ x ∈ Ω, Ψ x < 0) (hΨ_zero : ∀ x ∈ frontier Ω, Ψ x = 0)
    (hΨ_adm : ∀ x ∈ W, IsStrictKAdmPV k (euclidHessian Ψ x))
    {u : E → EReal} (hu_sub : IsKSubharmonicOn k Ω u) (hu_nonpos : ∀ x ∈ Ω, u x ≤ 0)
    (hu_bdry : ContinuousNearBoundaryZero Ω (-u)) :
    ∃ (c_col : ℝ) (φSeq : ℕ → E → ℝ) (δSeq : ℕ → ℝ),
      0 < c_col ∧
      (∀ j, 0 < δSeq j) ∧
      Tendsto δSeq atTop (𝓝 0) ∧
      (∀ j, ContDiff ℝ 2 (φSeq j)) ∧
      (∀ j, ∀ x ∈ Ω, φSeq j x ≤ 0) ∧
      (∀ j, ∀ x ∈ frontier Ω, φSeq j x = 0) ∧
      (∀ j, ∀ x ∈ Ω, IsKAdmissibleMatrix k (euclidHessian (φSeq j) x)) ∧
      (∀ x ∈ Ω, Tendsto (fun j => (φSeq j x : EReal)) atTop (𝓝 (u x))) ∧
      (∀ K : Set E, IsCompact K → K ⊆ Ω →
        ∀ᶠ j in atTop, ∀ x ∈ K,
          φSeq j x = pvMoll (n := n) (δSeq j)
            (Ω.indicator (fun y => (max (u y) (-((j : ℝ) + 1) : EReal)).toReal)) x -
            1 / ((j : ℝ) + 1)) ∧
      TendstoUniformlyOn φSeq (fun x => (u x).toReal) atTop
        {x ∈ closure Ω | -c_col ≤ Ψ x} := by
  have hΩ_open : IsOpen Ω := hΩ.isOpen
  have hΩ_bdd : Bornology.IsBounded Ω := hΩ.isBounded
  have hΨ_cont : Continuous Ψ := hΨ_c2.continuous
  have hΨ_nonpos_cl : ∀ x ∈ closure Ω, Ψ x ≤ 0 := fun x hx => by
    by_cases hmem : x ∈ Ω
    · exact (hΨ_neg x hmem).le
    · have hfr : x ∈ frontier Ω := by
        rw [frontier, hΩ_open.interior_eq]; exact ⟨hx, hmem⟩
      exact (hΨ_zero x hfr).le
  obtain ⟨V, hV_open, hfr_sub_V, hV_fin, hV_cont, hfr_zero⟩ :=
    (continuousNearBoundaryZero_iff Ω (-u)).mp hu_bdry
  have hu_fin_V : ∀ x ∈ V ∩ closure Ω, u x ≠ ⊥ ∧ u x ≠ ⊤ := fun x hx => by
    have h1 := hV_fin x hx
    refine ⟨fun hb => h1.2 ?_, fun ht => h1.1 ?_⟩
    · change -(u x) = ⊤; rw [hb]; rfl
    · change -(u x) = ⊥; rw [ht]; rfl
  have hu_zero_fr : ∀ x ∈ frontier Ω, u x = 0 := fun x hx => by
    have h1 : -(u x) = 0 := hfr_zero x hx
    calc u x = -(-(u x)) := (neg_neg _).symm
      _ = -0 := by rw [h1]
      _ = 0 := neg_zero
  have hu_nonpos_cl : ∀ x ∈ closure Ω, u x ≤ 0 := fun x hx => by
    by_cases hmem : x ∈ Ω
    · exact hu_nonpos x hmem
    · have hfr : x ∈ frontier Ω := by rw [frontier, hΩ_open.interior_eq]; exact ⟨hx, hmem⟩
      rw [hu_zero_fr x hfr]
  have hu_toReal_cont : ContinuousOn (fun x => (u x).toReal) (V ∩ closure Ω) := by
    have hu_cont : ContinuousOn u (V ∩ closure Ω) := by
      have hneg := continuous_neg.comp_continuousOn hV_cont
      exact hneg.congr fun x _ => (neg_neg (u x)).symm
    exact EReal.continuousOn_toReal.comp hu_cont (fun x hx => by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
      exact hu_fin_V x hx)
  obtain ⟨c_V, hc_V_pos, hc_V_sub⟩ :=
    exists_sublevel_collar_subset hΩ_open hΩ_bdd hV_open hfr_sub_V hΨ_cont hΨ_neg
  set c_col : ℝ := c_V / 2
  have hc_col_pos : 0 < c_col := half_pos hc_V_pos
  let K_col2 : Set E := {x ∈ closure Ω | -2 * c_col ≤ Ψ x}
  let K_col : Set E := {x ∈ closure Ω | -c_col ≤ Ψ x}
  have hK_col2_sub_V : K_col2 ⊆ V := fun x hx =>
    hc_V_sub ⟨hx.1, by dsimp only [K_col2, c_col] at hx; linarith [hx.2]⟩
  have hK_col2_comp : IsCompact K_col2 :=
    Metric.isCompact_of_isClosed_isBounded
      (isClosed_closure.inter (isClosed_le continuous_const hΨ_cont))
      (hΩ_bdd.closure.subset fun _ h => h.1)
  have hK_col2_sub_Vcl : K_col2 ⊆ V ∩ closure Ω := fun x hx => ⟨hK_col2_sub_V hx, hx.1⟩
  have hu_toReal_uc : UniformContinuousOn (fun x => (u x).toReal) K_col2 :=
    hK_col2_comp.uniformContinuousOn_of_continuous (hu_toReal_cont.mono hK_col2_sub_Vcl)
  have hcl_comp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure
  have hΨ_uc : UniformContinuousOn Ψ (closure Ω) :=
    hcl_comp.uniformContinuousOn_of_continuous hΨ_cont.continuousOn
  obtain ⟨M_col, hM_col⟩ := hK_col2_comp.exists_bound_of_continuousOn
    (hu_toReal_cont.mono hK_col2_sub_Vcl)
  have hneg_coe : ∀ m : ℕ, (-((m : ℝ) + 1) : EReal) = (((-((m : ℝ) + 1) : ℝ)) : EReal) :=
    fun m => by rw [EReal.coe_neg, EReal.coe_add, EReal.coe_one]
  -- Truncated functions `uTrunc j` and their local integrability
  let uTrunc : ℕ → E → ℝ := fun j =>
    Ω.indicator (fun y => (max (u y) (-((j : ℝ) + 1) : EReal)).toReal)
  have huTrunc_eq : ∀ (j : ℕ), ∀ x ∈ Ω,
      max (u x) (-((j : ℝ) + 1) : EReal) = (uTrunc j x : EReal) := fun j x hx => by
    dsimp only [uTrunc]
    rw [indicator_of_mem hx]
    have hne_bot : max (u x) (-((j : ℝ) + 1) : EReal) ≠ ⊥ := by
      rw [hneg_coe j]
      exact ne_of_gt ((EReal.bot_lt_coe _).trans_le (le_max_right _ _))
    have hne_top : max (u x) (-((j : ℝ) + 1) : EReal) ≠ ⊤ := by
      rw [hneg_coe j]
      exact ne_of_lt (max_lt ((hu_nonpos x hx).trans_lt (EReal.coe_lt_top 0)) (EReal.coe_lt_top _))
    exact (EReal.coe_toReal hne_top hne_bot).symm
  have huTrunc_bounds : ∀ (j : ℕ) (x : E),
      -((j : ℝ) + 1) ≤ uTrunc j x ∧ uTrunc j x ≤ 0 := fun j x => by
    dsimp only [uTrunc]
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
      have h1 : (((-((j : ℝ) + 1) : ℝ)) : EReal) ≤ max (u x) (-((j : ℝ) + 1) : EReal) := by
        rw [← hneg_coe j]; exact le_max_right _ _
      have h2 : max (u x) (-((j : ℝ) + 1) : EReal) ≤ (0 : EReal) := by
        rw [hneg_coe j]
        exact max_le (hu_nonpos x hx)
          (EReal.coe_le_coe_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]))
      rw [huTrunc_eq j x hx] at h1 h2
      dsimp only [uTrunc] at h1 h2
      rw [indicator_of_mem hx] at h1 h2
      exact ⟨EReal.coe_le_coe_iff.mp h1, EReal.coe_le_coe_iff.mp h2⟩
    · rw [indicator_of_notMem hx]
      exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) j], le_rfl⟩
  have huTrunc_abs : ∀ j, ∀ x ∈ Ω, |uTrunc j x| ≤ (j : ℝ) + 1 := fun j x _ => by
    rw [abs_le]
    exact ⟨(huTrunc_bounds j x).1, (huTrunc_bounds j x).2.trans (by positivity)⟩
  have huTrunc_usc : ∀ j, UpperSemicontinuousOn (uTrunc j) Ω := fun j => by
    have hsub := isKSubharmonicOn_max_const hkN hu_sub (-((j : ℝ) + 1))
    intro x hx c hc
    have h1 := hsub.upperSemicontinuousOn x hx (c : EReal) (by
      dsimp only; rw [← hneg_coe j, huTrunc_eq j x hx, EReal.coe_lt_coe_iff]; exact hc)
    filter_upwards [h1, self_mem_nhdsWithin] with y hy hyΩ
    rwa [← hneg_coe j, huTrunc_eq j y hyΩ, EReal.coe_lt_coe_iff] at hy
  have huTrunc_locInt : ∀ j, LocallyIntegrable (uTrunc j) volume := fun j => by
    have h := locallyIntegrable_indicator_of_upperSemicontinuousOn_bdd hΩ_open (huTrunc_usc j)
      (huTrunc_abs j)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [uTrunc]
    by_cases hx : x ∈ Ω <;> simp [hx]
  -- Parameters `η j`, `a j`, `c j`, `A j`, `c' j`, `δ j`
  let η : ℕ → ℝ := fun j => 1 / (2 * ((j : ℝ) + 1))
  have hη_pos : ∀ j, 0 < η j := fun j => by dsimp only [η]; positivity
  have hη_le_half : ∀ j, η j ≤ 1 / 2 := fun j => by
    dsimp only [η]
    have h1 : (2 : ℝ) ≤ 2 * ((j : ℝ) + 1) := by linarith
    exact one_div_le_one_div_of_le (by norm_num) h1
  let a : ℕ → ℝ := fun j => η j / 4
  have ha_pos : ∀ j, 0 < a j := fun j => by dsimp only [a]; linarith [hη_pos j]
  have hex_c : ∀ j : ℕ, ∃ c : ℝ, 0 < c ∧ c ≤ c_col / 2 ∧ c ≤ 1 / ((j : ℝ) + 1) ∧
      ∀ x ∈ closure Ω, -2 * c ≤ Ψ x → -(η j / 2) < (u x).toReal := fun j => by
    have hnbhd : ∀ q ∈ frontier Ω, ∃ r : ℝ, 0 < r ∧ ball q r ⊆ V ∧
        ∀ x ∈ ball q r ∩ closure Ω, -(η j / 2) < (u x).toReal := fun q hq => by
      obtain ⟨r₁, hr₁, hball1⟩ := Metric.isOpen_iff.mp hV_open q (hfr_sub_V hq)
      have hcont_q := hu_toReal_cont q ⟨hfr_sub_V hq, frontier_subset_closure hq⟩
      have huq0 : (u q).toReal = 0 := by rw [hu_zero_fr q hq, EReal.toReal_zero]
      have hev := hcont_q.eventually
        (Ioi_mem_nhds (show -(η j / 2) < (u q).toReal by rw [huq0]; linarith [hη_pos j]))
      obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂,
        (ball_subset_ball (min_le_left _ _)).trans hball1, fun x hx => ?_⟩
      exact hr₂_sub ⟨ball_subset_ball (min_le_right _ _) hx.1,
        ⟨hball1 (ball_subset_ball (min_le_left _ _) hx.1), hx.2⟩⟩
    choose r_fr hr_pos hr_sub hr_lt using hnbhd
    let Uj : Set E := ⋃ (q : E) (hq : q ∈ frontier Ω), ball q (r_fr q hq)
    have hUj_open : IsOpen Uj := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
    have hfr_sub_Uj : frontier Ω ⊆ Uj := fun q hq =>
      mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq, mem_ball_self (hr_pos q hq)⟩⟩
    obtain ⟨cTilde, hcTilde_pos, hcTilde_sub⟩ :=
      exists_sublevel_collar_subset hΩ_open hΩ_bdd hUj_open hfr_sub_Uj hΨ_cont hΨ_neg
    refine ⟨min (min (cTilde / 2) (c_col / 2)) (1 / ((j : ℝ) + 1)),
      lt_min (lt_min (half_pos hcTilde_pos) (half_pos hc_col_pos)) (by positivity),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _, fun x hx hΨx => ?_⟩
    have hcTilde_le : -cTilde ≤ Ψ x := by
      have hc_le : min (min (cTilde / 2) (c_col / 2)) (1 / ((j : ℝ) + 1)) ≤ cTilde / 2 :=
        (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hxU : x ∈ Uj := hcTilde_sub ⟨hx, hcTilde_le⟩
    rw [mem_iUnion₂] at hxU
    obtain ⟨q, hq, hxq⟩ := hxU
    exact hr_lt q hq x ⟨hxq, hx⟩
  choose cSeq hcSeq_pos hcSeq_col hcSeq_inv hcSeq_gt using hex_c
  let ASeq : ℕ → ℝ := fun j => ((j : ℝ) + 4) / cSeq j
  have hASeq_pos : ∀ j, 0 < ASeq j := fun j => div_pos (by positivity) (hcSeq_pos j)
  let c'Seq : ℕ → ℝ := fun j => η j / (2 * ASeq j)
  have hc'Seq_pos : ∀ j, 0 < c'Seq j := fun j => div_pos (hη_pos j) (by linarith [hASeq_pos j])
  have hc'Seq_lt : ∀ j, 3 * c'Seq j < cSeq j := fun j => by
    dsimp only [c'Seq, ASeq]
    have hc_pos : 0 < cSeq j := hcSeq_pos j
    have hη_le : η j ≤ 1 / 2 := hη_le_half j
    have hA_ge : (4 : ℝ) / cSeq j ≤ ((j : ℝ) + 4) / cSeq j :=
      div_le_div_of_nonneg_right (by linarith) hc_pos.le
    have h8 : (8 : ℝ) / cSeq j = 2 * (4 / cSeq j) := by ring
    have h2A : 8 / cSeq j ≤ 2 * (((j : ℝ) + 4) / cSeq j) := by linarith
    have h1 : 3 * (η j / (2 * (((j : ℝ) + 4) / cSeq j))) ≤
        3 * ((1 / 2) / (8 / cSeq j)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact div_le_div₀ (by norm_num) hη_le (by positivity) h2A
    have h2 : 3 * ((1 / 2) / (8 / cSeq j)) = (3 / 16 : ℝ) * cSeq j := by field_simp; ring
    linarith
  have hex_δ : ∀ j : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / ((j : ℝ) + 1) ∧
      (∀ x ∈ closure Ω, Ψ x ≤ -2 * c'Seq j → closedBall x (2 * δ) ⊆ Ω) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, dist x y ≤ δ → |Ψ x - Ψ y| ≤ cSeq j) ∧
      (∀ x ∈ K_col2, ∀ y ∈ K_col2, dist x y ≤ δ →
        |(u x).toReal - (u y).toReal| ≤ η j) :=
    fun j => by
      obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
        exists_dist_pos_of_sublevel hΩ_open hΩ_bdd hΨ_cont hΨ_zero
          (mul_pos two_pos (hc'Seq_pos j))
      obtain ⟨r₂, hr₂, hr₂_uc⟩ :=
        Metric.uniformContinuousOn_iff.mp hΨ_uc (cSeq j) (hcSeq_pos j)
      obtain ⟨r₃, hr₃, hr₃_uc⟩ :=
        Metric.uniformContinuousOn_iff.mp hu_toReal_uc (η j) (hη_pos j)
      set δ : ℝ := min (min (1 / ((j : ℝ) + 1)) (r₁ / 2)) (min (r₂ / 2) (r₃ / 2))
      have hδ_pos : 0 < δ :=
        lt_min (lt_min (by positivity) (half_pos hr₁)) (lt_min (half_pos hr₂) (half_pos hr₃))
      refine ⟨δ, hδ_pos, (min_le_left _ _).trans (min_le_left _ _), fun x hx hΨx => ?_,
        fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_⟩
      · have h2δ : 2 * δ ≤ r₁ := by
          have : δ ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
          linarith
        exact (closedBall_subset_closedBall h2δ).trans
          (hr₁_sub x hx (by linarith))
      · have hlt : dist x y < r₂ := by
          have : δ ≤ r₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
          linarith
        exact (by simpa [Real.dist_eq] using (hr₂_uc x hx y hy hlt).le)
      · have hlt : dist x y < r₃ := by
          have : δ ≤ r₃ / 2 := (min_le_right _ _).trans (min_le_right _ _)
          linarith
        exact (by simpa [Real.dist_eq] using (hr₃_uc x hx y hy hlt).le)
  choose δSeq hδ_pos hδ_inv hδ_ball hδ_Ψ hδ_u using hex_δ
  -- Define the global `C²` approximants `φSeq j`
  let φSeq : ℕ → E → ℝ := fun j x =>
    smax (a j) (pvMoll (n := n) (δSeq j) (uTrunc j) x - 2 * η j) (ASeq j * Ψ x)
  have hmoll_bounds : ∀ (j : ℕ) (x : E),
      -((j : ℝ) + 1) ≤ pvMoll (n := n) (δSeq j) (uTrunc j) x ∧
      pvMoll (n := n) (δSeq j) (uTrunc j) x ≤ 0 := fun j x =>
    ⟨const_le_mollify_of_le (hδ_pos j) (huTrunc_locInt j) (fun y => (huTrunc_bounds j y).1) x,
      mollify_le_const_of_le (hδ_pos j) (huTrunc_locInt j) (fun y => (huTrunc_bounds j y).2) x⟩
  have hφ_eq_Ψ : ∀ j x, -3 * c'Seq j ≤ Ψ x → φSeq j x = ASeq j * Ψ x :=
    fun j x hΨx => by
      dsimp only [φSeq]
      refine smax_eq_right ?_
      have h1 : pvMoll (n := n) (δSeq j) (uTrunc j) x - 2 * η j ≤ -2 * η j := by
        linarith [(hmoll_bounds j x).2]
      have h2 : ASeq j * (-3 * c'Seq j) ≤ ASeq j * Ψ x :=
        mul_le_mul_of_nonneg_left hΨx (hASeq_pos j).le
      have h3 : ASeq j * (-3 * c'Seq j) = -(3 / 2 : ℝ) * η j := by
        dsimp only [c'Seq]
        have hAne : ASeq j ≠ 0 := (hASeq_pos j).ne'
        field_simp [hAne]
      dsimp only [a]
      linarith [hη_pos j]
  have hφ_eq_moll : ∀ j x, Ψ x ≤ -cSeq j →
      φSeq j x = pvMoll (n := n) (δSeq j) (uTrunc j) x - 2 * η j := fun j x hΨx => by
    dsimp only [φSeq]
    refine smax_eq_left (ha_pos j) ?_
    have h1 : -((j : ℝ) + 1) - 1 ≤ pvMoll (n := n) (δSeq j) (uTrunc j) x - 2 * η j := by
      linarith [(hmoll_bounds j x).1, hη_le_half j]
    have h2 : ASeq j * Ψ x ≤ -((j : ℝ) + 4) := by
      calc ASeq j * Ψ x ≤ ASeq j * (-cSeq j) :=
            mul_le_mul_of_nonneg_left hΨx (hASeq_pos j).le
        _ = -((j : ℝ) + 4) := by
            dsimp only [ASeq]; field_simp [(hcSeq_pos j).ne']
    have h3 : a j ≤ 1 / 8 := by dsimp only [a]; linarith [hη_le_half j]
    linarith
  have htwo_η : ∀ j, 2 * η j = 1 / ((j : ℝ) + 1) := fun j => by
    dsimp only [η]
    have hne : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  have hδ_tendsto : Tendsto δSeq atTop (𝓝 0) :=
    squeeze_zero (fun j => (hδ_pos j).le) hδ_inv tendsto_one_div_add_atTop_nhds_zero_nat
  have hc_tendsto : Tendsto cSeq atTop (𝓝 0) :=
    squeeze_zero (fun j => (hcSeq_pos j).le) hcSeq_inv tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ_nonpos_cl : ∀ j, ∀ x ∈ closure Ω, φSeq j x ≤ 0 := fun j x hx => by
    by_cases h1 : -3 * c'Seq j ≤ Ψ x
    · rw [hφ_eq_Ψ j x h1]
      exact mul_nonpos_of_nonneg_of_nonpos (hASeq_pos j).le (hΨ_nonpos_cl x hx)
    · push Not at h1
      dsimp only [φSeq]
      have hsm := smax_le_max_add (ha_pos j) (pvMoll (n := n) (δSeq j) (uTrunc j) x - 2 * η j)
        (ASeq j * Ψ x)
      have hm_le : pvMoll (n := n) (δSeq j) (uTrunc j) x - 2 * η j ≤ -2 * η j := by
        linarith [(hmoll_bounds j x).2]
      have hAΨ_le : ASeq j * Ψ x ≤ -(3 / 2 : ℝ) * η j := by
        have hlt := mul_lt_mul_of_pos_left h1 (hASeq_pos j)
        have h3 : ASeq j * (-3 * c'Seq j) = -(3 / 2 : ℝ) * η j := by
          dsimp only [c'Seq]
          have hAne : ASeq j ≠ 0 := (hASeq_pos j).ne'
          field_simp [hAne]
        linarith
      have hmax_le : max (pvMoll (n := n) (δSeq j) (uTrunc j) x - 2 * η j) (ASeq j * Ψ x) ≤
          -(3 / 2 : ℝ) * η j := max_le (by linarith [hη_pos j]) hAΨ_le
      dsimp only [a] at hsm
      linarith [hη_pos j]
  refine ⟨c_col, φSeq, δSeq, hc_col_pos, hδ_pos, hδ_tendsto, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. Global `ContDiff ℝ 2 (φSeq j)`
  · intro j
    have hm_c2 : ContDiff ℝ 2 (pvMoll (n := n) (δSeq j) (uTrunc j)) :=
      (contDiff_pvMoll (hδ_pos j) (huTrunc_locInt j)).of_le (by norm_cast)
    exact contDiff_smax (ha_pos j) (hm_c2.sub contDiff_const) (contDiff_const.mul hΨ_c2)
  -- 2. `φSeq j x ≤ 0` on `Ω`
  · exact fun j x hx => hφ_nonpos_cl j x (subset_closure hx)
  -- 3. `φSeq j x = 0` on `frontier Ω`
  · intro j x hx
    rw [hφ_eq_Ψ j x (by rw [hΨ_zero x hx]; linarith [hc'Seq_pos j]), hΨ_zero x hx, mul_zero]
  -- 4. `IsKAdmissibleMatrix k (euclidHessian (φSeq j) x)` on `Ω`
  · intro j x hx
    have hΨ_adm_x : IsKAdmissibleMatrix k (euclidHessian (fun y => ASeq j * Ψ y) x) := by
      rw [hessianMatrix_const_mul_on isOpen_univ (mem_univ x) hΨ_c2.contDiffOn]
      exact ((hΨ_adm x (hW_sub (subset_closure hx))).isKAdmissible).smulPV (hASeq_pos j).le
    by_cases h1 : -3 * c'Seq j < Ψ x
    · have hU_open : IsOpen {y : E | -3 * c'Seq j < Ψ y} := isOpen_lt continuous_const hΨ_cont
      have hEq : φSeq j =ᶠ[𝓝 x] fun y => ASeq j * Ψ y :=
        Filter.eventually_of_mem (hU_open.mem_nhds h1) fun y hy => hφ_eq_Ψ j y hy.le
      rw [hessianMatrix_congr_eventuallyEq hEq]
      exact hΨ_adm_x
    · push Not at h1
      have hball_sub : closedBall x (2 * δSeq j) ⊆ Ω :=
        hδ_ball j x (subset_closure hx) (by linarith [hc'Seq_pos j])
      have hm_c2 : ContDiff ℝ 2 (pvMoll (n := n) (δSeq j) (uTrunc j)) :=
        (contDiff_pvMoll (hδ_pos j) (huTrunc_locInt j)).of_le (by norm_cast)
      have hm_adm :
          IsKAdmissibleMatrix k (euclidHessian (pvMoll (n := n) (δSeq j) (uTrunc j)) x) :=
        pv_isKAdm_hess_moll hk1 hkN hΩ_open
          (isKSubharmonicOn_max_const hkN hu_sub (-((j : ℝ) + 1)))
          (hδ_pos j) (by linarith [hδ_pos j] : δSeq j < 2 * δSeq j)
          (ball_subset_closedBall.trans hball_sub)
          (fun y hy => by
            rw [← hneg_coe j]; exact huTrunc_eq j y (ball_subset_closedBall.trans hball_sub hy))
          (fun y hy => huTrunc_abs j y (ball_subset_closedBall.trans hball_sub hy))
      have hm_sub_adm : IsKAdmissibleMatrix k
          (euclidHessian (fun y => pvMoll (n := n) (δSeq j) (uTrunc j) y - 2 * η j) x) := by
        have hsub_eq : (fun y => pvMoll (n := n) (δSeq j) (uTrunc j) y - 2 * η j) =
            fun y => pvMoll (n := n) (δSeq j) (uTrunc j) y + (-2 * η j) := funext fun _ => by ring
        rw [hsub_eq, euclidHessian_add_const]
        exact hm_adm
      exact isKAdmissibleMatrix_hessianMatrix_smax hkN (ha_pos j) isOpen_univ
        (hm_c2.sub contDiff_const).contDiffOn (contDiff_const.mul hΨ_c2).contDiffOn
        (mem_univ x) hm_sub_adm hΨ_adm_x
  -- 5. Pointwise convergence `φSeq j x → u x` for every `x ∈ Ω`
  · intro x hx
    obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.mp hΩ_open x hx
    have hΨx_neg : Ψ x < 0 := hΨ_neg x hx
    have hev_c : ∀ᶠ j in atTop, Ψ x ≤ -cSeq j := by
      have h1 := hc_tendsto.eventually (Iio_mem_nhds (neg_pos.mpr hΨx_neg))
      filter_upwards [h1] with j hj
      linarith
    have hev_δ : ∀ᶠ j in atTop, δSeq j < R := hδ_tendsto.eventually (Iio_mem_nhds hR)
    have hδ_nhdsGT : Tendsto δSeq atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_tendsto
        (Filter.Eventually.of_forall fun j => hδ_pos j)
    have huTrunc_anti : ∀ {m j : ℕ}, m ≤ j → ∀ y : E, uTrunc j y ≤ uTrunc m y := by
      intro m j hmj y
      dsimp only [uTrunc]
      by_cases hy : y ∈ Ω
      · rw [indicator_of_mem hy, indicator_of_mem hy]
        have hle_e : max (u y) (-((j : ℝ) + 1) : EReal) ≤ max (u y) (-((m : ℝ) + 1) : EReal) := by
          rw [hneg_coe j, hneg_coe m]
          exact max_le_max_left _ (EReal.coe_le_coe_iff.mpr (by
            have : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hmj; linarith))
        rw [huTrunc_eq j y hy, huTrunc_eq m y hy] at hle_e
        dsimp only [uTrunc] at hle_e
        rw [indicator_of_mem hy, indicator_of_mem hy] at hle_e
        exact EReal.coe_le_coe_iff.mp hle_e
      · rw [indicator_of_notMem hy, indicator_of_notMem hy]
    by_cases hbot : u x = ⊥
    · rw [hbot, EReal.tendsto_nhds_bot_iff_real]
      intro M
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 - M)
      have hm₀_eq : uTrunc m₀ x = -((m₀ : ℝ) + 1) := by
        have h1 := huTrunc_eq m₀ x hx
        rw [hbot, max_eq_right bot_le, hneg_coe m₀] at h1
        exact (EReal.coe_eq_coe_iff.mp h1).symm
      have hm₀_lim : Tendsto (fun j => pvMoll (n := n) (δSeq j) (uTrunc m₀) x) atTop
          (𝓝 (uTrunc m₀ x)) :=
        (tendsto_mollify_of_isKSubharmonicOn hk1 hkN hΩ_open
          (isKSubharmonicOn_max_const hkN hu_sub (-((m₀ : ℝ) + 1)))
          hR hballR (fun y hy => by rw [← hneg_coe m₀]; exact huTrunc_eq m₀ y (hballR hy))
          (fun y hy => huTrunc_abs m₀ y (hballR hy))).comp hδ_nhdsGT
      have hm₀_lt : uTrunc m₀ x < M := by rw [hm₀_eq]; linarith
      filter_upwards [hev_c, eventually_ge_atTop m₀, hm₀_lim.eventually (Iio_mem_nhds hm₀_lt)]
        with j hjc hjm hjlt
      rw [EReal.coe_lt_coe_iff, hφ_eq_moll j x hjc]
      have hmono := mollify_mono_pointwise (hδ_pos j) (huTrunc_locInt j) (huTrunc_locInt m₀)
        (huTrunc_anti hjm) x
      linarith [hη_pos j]
    · have htop : u x ≠ ⊤ := (hu_sub.lt_top hx).ne
      lift u x to ℝ using ⟨htop, hbot⟩ with r hr
      refine (continuous_coe_real_ereal.tendsto r).comp ?_
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt (-r)
      have htrunc_eq_r : ∀ j, m₀ ≤ j → uTrunc j x = r := fun j hmj => by
        have h1 := huTrunc_eq j x hx
        have hle : (-((j : ℝ) + 1) : EReal) ≤ (r : EReal) := by
          rw [hneg_coe j]
          exact EReal.coe_le_coe_iff.mpr (by
            have : (m₀ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hmj; linarith)
        rw [← hr, max_eq_left hle] at h1
        exact (EReal.coe_eq_coe_iff.mp h1).symm
      have hm₀_lim : Tendsto (fun j => pvMoll (n := n) (δSeq j) (uTrunc m₀) x - 2 * η j)
          atTop (𝓝 r) := by
        have h1 : Tendsto (fun j => pvMoll (n := n) (δSeq j) (uTrunc m₀) x) atTop (𝓝 r) := by
          rw [← htrunc_eq_r m₀ le_rfl]
          exact (tendsto_mollify_of_isKSubharmonicOn hk1 hkN hΩ_open
            (isKSubharmonicOn_max_const hkN hu_sub (-((m₀ : ℝ) + 1)))
            hR hballR (fun y hy => by rw [← hneg_coe m₀]; exact huTrunc_eq m₀ y (hballR hy))
            (fun y hy => huTrunc_abs m₀ y (hballR hy))).comp hδ_nhdsGT
        have h2 : Tendsto (fun j => 2 * η j) atTop (𝓝 0) := by
          simp_rw [htwo_η]; exact tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using h1.sub h2
      have hlo_lim : Tendsto (fun j => r - 2 * η j) atTop (𝓝 r) := by
        have h2 : Tendsto (fun j => 2 * η j) atTop (𝓝 0) := by
          simp_rw [htwo_η]; exact tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hm₀_lim ?_ ?_
      · filter_upwards [hev_c, hev_δ, eventually_ge_atTop m₀] with j hjc hjδ hjm
        rw [hφ_eq_moll j x hjc]
        have hle := le_mollify_of_isKSubharmonicOn hk1 hkN hΩ_open
          (isKSubharmonicOn_max_const hkN hu_sub (-((j : ℝ) + 1)))
          (hδ_pos j) hjδ hballR
          (fun y hy => by rw [← hneg_coe j]; exact huTrunc_eq j y (hballR hy))
          (fun y hy => huTrunc_abs j y (hballR hy))
        rw [htrunc_eq_r j hjm] at hle
        linarith
      · filter_upwards [hev_c, eventually_ge_atTop m₀] with j hjc hjm
        rw [hφ_eq_moll j x hjc]
        have hmono := mollify_mono_pointwise (hδ_pos j) (huTrunc_locInt j) (huTrunc_locInt m₀)
          (huTrunc_anti hjm) x
        linarith
  -- 6. Compact agreement with shifted mollifications
  · intro K hK hKΩ
    obtain ⟨c_K, hc_K_pos, hc_K_le⟩ := exists_sublevel_le_of_compact hK hKΩ hΨ_cont hΨ_neg
    filter_upwards [hc_tendsto.eventually (Iio_mem_nhds hc_K_pos)] with j hj x hx
    rw [hφ_eq_moll j x (by linarith [hc_K_le x hx]), htwo_η j]
  -- 7. Uniform convergence on the compact collar `K_col = {x ∈ closure Ω | -c_col ≤ Ψ x}`
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt M_col
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (3 / (2 * ε))
    refine Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun j hj x hx => ?_⟩
    have hj1 : (N₁ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hj)
    have hj2 : (N₂ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hj)
    have h3η : 3 * η j < ε := by
      dsimp only [η]
      have hpos : (0 : ℝ) < 2 * ((j : ℝ) + 1) := by positivity
      rw [show 3 * (1 / (2 * ((j : ℝ) + 1))) = 3 / (2 * ((j : ℝ) + 1)) by ring, div_lt_iff₀ hpos]
      have h2ε : 3 / (2 * ε) < (j : ℝ) + 1 := by linarith
      have h3 := (div_lt_iff₀ (mul_pos two_pos hε)).mp h2ε
      linarith
    have huTrunc_Kcol2 : ∀ z ∈ K_col2 ∩ Ω, uTrunc j z = (u z).toReal := fun z hz => by
      dsimp only [uTrunc]
      rw [indicator_of_mem hz.2]
      have hbd := hM_col z hz.1
      rw [Real.norm_eq_abs, abs_le] at hbd
      have hfin := hu_fin_V z (hK_col2_sub_Vcl hz.1)
      have huz : u z = ((u z).toReal : EReal) := (EReal.coe_toReal hfin.2 hfin.1).symm
      have hle : (-((j : ℝ) + 1) : EReal) ≤ u z := by
        rw [huz, hneg_coe j, EReal.coe_le_coe_iff]; linarith
      rw [max_eq_left hle]
    rw [Real.dist_eq, abs_sub_comm]
    refine lt_of_le_of_lt ?_ h3η
    by_cases hΨ_le : Ψ x ≤ -cSeq j
    · rw [hφ_eq_moll j x hΨ_le]
      have hball_x : closedBall x (2 * δSeq j) ⊆ Ω :=
        hδ_ball j x hx.1 (by linarith [hc'Seq_lt j, hc'Seq_pos j])
      have hmoll_diff : |pvMoll (n := n) (δSeq j) (uTrunc j) x - (u x).toReal| ≤ η j := by
        refine integral_radMollifier_sub_le (hδ_pos j) (huTrunc_locInt j) fun y hy => ?_
        have hxy_Ω : x - y ∈ Ω := hball_x (by
          rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith [hδ_pos j])
        have hxy_dist : dist (x - y) x ≤ δSeq j := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy
        have hΨ_diff := hδ_Ψ j (x - y) (subset_closure hxy_Ω) x hx.1 hxy_dist
        have hxy_Kcol2 : x - y ∈ K_col2 := ⟨subset_closure hxy_Ω, by
          have := (abs_le.mp hΨ_diff).1
          have := hcSeq_col j
          linarith [hx.2]⟩
        have hx_Kcol2 : x ∈ K_col2 := ⟨hx.1, by linarith [hx.2, hc_col_pos]⟩
        rw [huTrunc_Kcol2 (x - y) ⟨hxy_Kcol2, hxy_Ω⟩]
        exact hδ_u j (x - y) hxy_Kcol2 x hx_Kcol2 hxy_dist
      have htri := abs_add_le (pvMoll (n := n) (δSeq j) (uTrunc j) x - (u x).toReal) (-2 * η j)
      have heq : (pvMoll (n := n) (δSeq j) (uTrunc j) x - (u x).toReal) + -2 * η j =
          pvMoll (n := n) (δSeq j) (uTrunc j) x - 2 * η j - (u x).toReal := by ring
      have h2η : |-2 * η j| = 2 * η j := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (hη_pos j)]
      rw [heq, h2η] at htri
      linarith
    · push Not at hΨ_le
      have hux_gt : -(η j / 2) < (u x).toReal :=
        hcSeq_gt j x hx.1 (by linarith [hcSeq_pos j])
      have hux_le : (u x).toReal ≤ 0 := by
        have hfin := hu_fin_V x ⟨hK_col2_sub_V ⟨hx.1, by linarith [hx.2, hc_col_pos]⟩, hx.1⟩
        have hle := hu_nonpos_cl x hx.1
        rw [← EReal.coe_toReal hfin.2 hfin.1] at hle
        exact EReal.coe_le_coe_iff.mp hle
      have hφ_le : φSeq j x ≤ 0 := hφ_nonpos_cl j x hx.1
      have hφ_ge : -(5 / 2 : ℝ) * η j ≤ φSeq j x := by
        by_cases h1 : -3 * c'Seq j ≤ Ψ x
        · rw [hφ_eq_Ψ j x h1]
          have h3 : ASeq j * (-3 * c'Seq j) = -(3 / 2 : ℝ) * η j := by
            dsimp only [c'Seq]
            have hAne : ASeq j ≠ 0 := (hASeq_pos j).ne'
            field_simp [hAne]
          have hmul := mul_le_mul_of_nonneg_left h1 (hASeq_pos j).le
          linarith [hη_pos j]
        · push Not at h1
          have hball_x : closedBall x (2 * δSeq j) ⊆ Ω :=
            hδ_ball j x hx.1 (by linarith [hc'Seq_pos j])
          have hm_ge : -(η j / 2) ≤ pvMoll (n := n) (δSeq j) (uTrunc j) x := by
            have hbd_m := integral_radMollifier_sub_le (hδ_pos j) (huTrunc_locInt j) (x := x)
              (c := -(η j / 4)) (M := η j / 4) fun y hy => by
              have hxy_Ω : x - y ∈ Ω := hball_x (by
                rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
                linarith [hδ_pos j])
              have hxy_dist : dist (x - y) x ≤ δSeq j := by
                rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy
              have hΨ_diff := hδ_Ψ j (x - y) (subset_closure hxy_Ω) x hx.1 hxy_dist
              have hΨ_xy : -2 * cSeq j ≤ Ψ (x - y) := by
                have := (abs_le.mp hΨ_diff).1
                linarith
              have hxy_Kcol2 : x - y ∈ K_col2 := ⟨subset_closure hxy_Ω, by
                have := hcSeq_col j; linarith⟩
              have hgt := hcSeq_gt j (x - y) (subset_closure hxy_Ω) hΨ_xy
              rw [huTrunc_Kcol2 (x - y) ⟨hxy_Kcol2, hxy_Ω⟩]
              have hle0 : (u (x - y)).toReal ≤ 0 := by
                have hfin := hu_fin_V (x - y) (hK_col2_sub_Vcl hxy_Kcol2)
                have hle := hu_nonpos (x - y) hxy_Ω
                rw [← EReal.coe_toReal hfin.2 hfin.1] at hle
                exact EReal.coe_le_coe_iff.mp hle
              rw [abs_le]
              exact ⟨by linarith, by linarith⟩
            linarith [(abs_le.mp hbd_m).1]
          dsimp only [φSeq]
          have hle_smax := (le_max_left _ _).trans (max_le_smax (ha_pos j)
            (pvMoll (n := n) (δSeq j) (uTrunc j) x - 2 * η j) (ASeq j * Ψ x))
          linarith
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩

/-! ### 3. Differentiating `pvMoll` Under the Integral and Local Classical Consistency -/

/-- First-order differentiation under the integral sign for `pvMoll δ g` when `g` is `C¹` on
`ball x₀ R` and `x ∈ ball x₀ (R - δ)`. -/
theorem partialDeriv_mollify_eq_integral {x₀ : E} {R δ : ℝ} (hδ : 0 < δ)
    {g : E → ℝ} (hg : ContDiffOn ℝ 1 g (ball x₀ R))
    (i : Fin (n + 1)) {x : E} (hx : x ∈ ball x₀ (R - δ)) :
    khPartDeriv (n := n) i (pvMoll (n := n) δ g) x =
      ∫ y : E, radMollifier (n := n) δ y * khPartDeriv (n := n) i g (x - y) := by
  have hx_lt : ‖x - x₀‖ < R - δ := by simpa [mem_ball, dist_eq_norm] using hx
  set ε : ℝ := (R - δ - ‖x - x₀‖) / 2
  have hε_pos : 0 < ε := half_pos (sub_pos.mpr hx_lt)
  set rK : ℝ := ‖x - x₀‖ + ε + δ
  have hrK_lt : rK < R := by dsimp only [rK, ε]; linarith
  have hK_sub : closedBall x₀ rK ⊆ ball x₀ R := closedBall_subset_ball hrK_lt
  have hK_comp : IsCompact (closedBall x₀ rK) := isCompact_closedBall x₀ rK
  have hsub_K : ∀ z ∈ ball x ε, ∀ y ∈ closedBall (0 : E) δ, z - y ∈ closedBall x₀ rK := by
    intro z hz y hy
    rw [mem_closedBall, dist_eq_norm]
    have hzx : ‖z - x‖ < ε := by simpa [mem_ball, dist_eq_norm] using hz
    have hyδ : ‖y‖ ≤ δ := by simpa [mem_closedBall_zero_iff] using hy
    calc ‖(z - y) - x₀‖ = ‖(z - x) + (x - x₀) - y‖ := by abel_nf
      _ ≤ ‖(z - x) + (x - x₀)‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ ‖z - x‖ + ‖x - x₀‖ + ‖y‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ rK := by dsimp only [rK]; linarith
  have hg_fderiv_cont : ContinuousOn (fderiv ℝ g) (ball x₀ R) :=
    (hg.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl).congr fun z hz =>
      (fderivWithin_of_isOpen isOpen_ball hz).symm
  obtain ⟨M', hM'⟩ := hK_comp.exists_bound_of_continuousOn (hg_fderiv_cont.mono hK_sub)
  have hM'_nn : 0 ≤ M' := by
    have hx_in : x ∈ closedBall x₀ rK := by
      rw [mem_closedBall, dist_eq_norm]; dsimp only [rK]; linarith [hε_pos, hδ]
    exact (norm_nonneg _).trans (hM' x hx_in)
  let F : E → E → ℝ := fun z y => radMollifier (n := n) δ y * g (z - y)
  let F' : E → E → E →L[ℝ] ℝ := fun z y => radMollifier (n := n) δ y • fderiv ℝ g (z - y)
  have hF_cont : ∀ z ∈ ball x ε, Continuous (F z) := fun z hz => by
    rw [continuous_iff_continuousAt]
    intro y₀
    by_cases hy₀ : ‖y₀‖ < δ + ε / 2
    · have hball_y : z - y₀ ∈ ball x₀ R := by
        rw [mem_ball, dist_eq_norm]
        have hzx : ‖z - x‖ < ε := by simpa [mem_ball, dist_eq_norm] using hz
        calc ‖(z - y₀) - x₀‖ = ‖(z - x) + (x - x₀) - y₀‖ := by abel_nf
          _ ≤ ‖z - x‖ + ‖x - x₀‖ + ‖y₀‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ < R := by dsimp only [ε] at hzx hy₀ ⊢; linarith
      exact (contDiff_radMollifier δ).continuous.continuousAt.mul
        ((hg.continuousOn.continuousAt (isOpen_ball.mem_nhds hball_y)).comp
          (continuous_const.sub continuous_id).continuousAt)
    · push Not at hy₀
      have hU : IsOpen {y : E | δ < ‖y‖} := isOpen_lt continuous_const continuous_norm
      have hev : F z =ᶠ[𝓝 y₀] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hU.mem_nhds (show δ < ‖y₀‖ by linarith)) fun y hy => by
          dsimp only [F]; rw [radMollifier_eq_zero_of_le_norm hδ hy.le, zero_mul]
      exact continuousAt_const.congr hev.symm
  have hF'_cont : ∀ z ∈ ball x ε, Continuous (F' z) := fun z hz => by
    rw [continuous_iff_continuousAt]
    intro y₀
    by_cases hy₀ : ‖y₀‖ < δ + ε / 2
    · have hball_y : z - y₀ ∈ ball x₀ R := by
        rw [mem_ball, dist_eq_norm]
        have hzx : ‖z - x‖ < ε := by simpa [mem_ball, dist_eq_norm] using hz
        calc ‖(z - y₀) - x₀‖ = ‖(z - x) + (x - x₀) - y₀‖ := by abel_nf
          _ ≤ ‖z - x‖ + ‖x - x₀‖ + ‖y₀‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ < R := by dsimp only [ε] at hzx hy₀ ⊢; linarith
      exact (contDiff_radMollifier δ).continuous.continuousAt.smul
        ((hg_fderiv_cont.continuousAt (isOpen_ball.mem_nhds hball_y)).comp
          (continuous_const.sub continuous_id).continuousAt)
    · push Not at hy₀
      have hU : IsOpen {y : E | δ < ‖y‖} := isOpen_lt continuous_const continuous_norm
      have hev : F' z =ᶠ[𝓝 y₀] fun _ => (0 : E →L[ℝ] ℝ) :=
        Filter.eventually_of_mem (hU.mem_nhds (show δ < ‖y₀‖ by linarith)) fun y hy => by
          dsimp only [F']; rw [radMollifier_eq_zero_of_le_norm hδ hy.le, zero_smul]
      exact continuousAt_const.congr hev.symm
  have hF_int_x : Integrable (F x) volume :=
    (hF_cont x (mem_ball_self hε_pos)).integrable_of_hasCompactSupport
      (hasCompactSupport_radMollifier hδ).mul_right
  have hF'_int_x : Integrable (F' x) volume :=
    (hF'_cont x (mem_ball_self hε_pos)).integrable_of_hasCompactSupport
      ((hasCompactSupport_radMollifier hδ).smul_right)
  have hbound_int : Integrable (fun y : E => radMollifier (n := n) δ y * M') volume :=
    ((contDiff_radMollifier δ).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radMollifier hδ)).mul_const M'
  have hderiv : HasFDerivAt (fun z : E => ∫ y : E, F z y) (∫ y : E, F' x y) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (isOpen_ball.mem_nhds (mem_ball_self hε_pos))
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε_pos)) fun z hz =>
        (hF_cont z hz).aestronglyMeasurable)
      hF_int_x (hF'_cont x (mem_ball_self hε_pos)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y z hz => ?_) hbound_int
      (Filter.Eventually.of_forall fun y z hz => ?_)
    · dsimp only [F']
      by_cases hy : ‖y‖ ≤ δ
      · rw [norm_smul, Real.norm_of_nonneg (radMollifier_nonneg hδ y)]
        exact mul_le_mul_of_nonneg_left
          (hM' (z - y) (hsub_K z hz y (by simpa [mem_closedBall_zero_iff] using hy)))
          (radMollifier_nonneg hδ y)
      · rw [radMollifier_eq_zero_of_le_norm hδ (le_of_not_ge hy), zero_smul, norm_zero, zero_mul]
    · by_cases hy : ‖y‖ < δ
      · have hzy : z - y ∈ ball x₀ R := hK_sub (hsub_K z hz y (by
          simpa [mem_closedBall_zero_iff] using hy.le))
        have hg_diff : HasFDerivAt g (fderiv ℝ g (z - y)) (z - y) :=
          ((hg.differentiableOn one_ne_zero).differentiableAt
            (isOpen_ball.mem_nhds hzy)).hasFDerivAt
        have hcomp := hg_diff.comp z ((hasFDerivAt_id z).sub_const y)
        rw [ContinuousLinearMap.comp_id] at hcomp
        exact hcomp.const_mul (radMollifier (n := n) δ y)
      · have hzero : radMollifier (n := n) δ y = 0 :=
          radMollifier_eq_zero_of_le_norm hδ (not_lt.mp hy)
        have hFeq : (fun w : E => F w y) = fun _ => (0 : ℝ) :=
          funext fun w => by dsimp only [F]; rw [hzero, zero_mul]
        rw [hFeq]
        dsimp only [F']
        rw [hzero, zero_smul]
        exact hasFDerivAt_const 0 z
  have hmoll_eq : pvMoll (n := n) δ g = fun z => ∫ y : E, F z y :=
    funext fun z => mollify_apply δ g z
  rw [khPartDeriv_def, hmoll_eq, hderiv.fderiv,
    ContinuousLinearMap.integral_apply hF'_int_x (EuclideanSpace.single i 1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only [F']
  rw [smul_apply, smul_eq_mul, khPartDeriv_def]

/-- Second-order differentiation under the integral sign for `pvMoll δ f` when `f` is `C²` on
`ball x₀ R` and `x ∈ ball x₀ (R - δ)`. -/
theorem pv_hess_moll_eq_int {x₀ : E} {R δ : ℝ} (hδ : 0 < δ)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f (ball x₀ R))
    {x : E} (hx : x ∈ ball x₀ (R - δ)) (i j : Fin (n + 1)) :
    euclidHessian (pvMoll (n := n) δ f) x i j =
      ∫ y : E, radMollifier (n := n) δ y * euclidHessian f (x - y) i j := by
  have hf1 : ContDiffOn ℝ 1 f (ball x₀ R) := hf.of_le (by norm_num)
  have hpd_eq : khPartDeriv (n := n) j (pvMoll (n := n) δ f) =ᶠ[𝓝 x]
      pvMoll (n := n) δ (khPartDeriv (n := n) j f) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun z hz => by
      rw [partialDeriv_mollify_eq_integral hδ hf1 j hz, mollify_apply]
  have hpd_c1 : ContDiffOn ℝ 1 (khPartDeriv (n := n) j f) (ball x₀ R) := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) (ball x₀ R) :=
      (hf.fderivWithin isOpen_ball.uniqueDiffOn (by norm_num)).congr fun z hz =>
        (fderivWithin_of_isOpen isOpen_ball hz).symm
    let heval := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))
    exact (heval.contDiff.comp_contDiffOn hfd).congr fun z _ => by
      rw [khPartDeriv_def]; rfl
  rw [hessianMatrix_eq_partialDeriv, khPartDeriv_def, hpd_eq.fderiv_eq, ← khPartDeriv_def,
    partialDeriv_mollify_eq_integral hδ hpd_c1 i hx]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [hessianMatrix_eq_partialDeriv]

/-- Continuity of the Hessian matrix `euclidHessian w` on an open set `U` for any `C²` function. -/
theorem continuousOn_hessianMatrix_of_contDiffOn {U : Set E} (hU : IsOpen U) {w : E → ℝ}
    (hw : ContDiffOn ℝ 2 w U) : ContinuousOn (euclidHessian w) U := by
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  have hpd_c1 : ContDiffOn ℝ 1 (khPartDeriv (n := n) j w) U := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ w) U :=
      (hw.fderivWithin hU.uniqueDiffOn (by norm_num)).congr fun z hz =>
        (fderivWithin_of_isOpen hU hz).symm
    let heval := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))
    exact (heval.contDiff.comp_contDiffOn hfd).congr fun z _ => by
      rw [khPartDeriv_def]; rfl
  have hfd2 : ContinuousOn (fderiv ℝ (khPartDeriv (n := n) j w)) U :=
    (hpd_c1.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun z hz =>
      (fderivWithin_of_isOpen hU hz).symm
  have hclm := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous
  exact (hclm.comp_continuousOn hfd2).congr fun z _ => by
    rw [hessianMatrix_eq_partialDeriv, khPartDeriv_def]; rfl

/-- **Local classical consistency of a Trudinger–Wang measure operator**: if `u ∈ Φ^k(Ω)` obeys
`u ≤ 0`, `ContinuousNearBoundaryZero Ω (-u)`, and agrees with a `C²` function `w` on an open
ball `ball x₀ R ⊆ Ω`, then `(μOp u).restrict (ball x₀ R)` equals `F_k[w] dx` restricted to
`ball x₀ R`. -/
theorem IsTrudingerWangMeasureOp.restrict_eq_of_eqOn_ball_contDiffOn {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ n + 1) {Ω : Set E} (hΩ : IsUniformlyKMinusOneConvexDomain k Ω)
    {μOp : (E → EReal) → Measure E} (hTW : IsTrudingerWangMeasureOp k Ω μOp)
    {u : E → EReal} (hu_phi : u ∈ PhiKSubharmonic k Ω) (hu_nonpos : ∀ x ∈ Ω, u x ≤ 0)
    (hu_bdry : ContinuousNearBoundaryZero Ω (-u))
    {x₀ : E} {R : ℝ} (hR : 0 < R) (hball : ball x₀ R ⊆ Ω)
    {w : E → ℝ} (hw_c2 : ContDiffOn ℝ 2 w (ball x₀ R))
    (hu_eq : ∀ x ∈ ball x₀ R, u x = (w x : EReal)) :
    (μOp u).restrict (ball x₀ R) =
      (volume.withDensity fun x => ENNReal.ofReal (kHessianOp k w x)).restrict (ball x₀ R) := by
  have hΩ_open : IsOpen Ω := hΩ.isOpen
  have hu_sub : IsKSubharmonicOn k Ω u := (mem_phiKSubharmonic_iff u).mp hu_phi |>.1
  obtain ⟨W, Ψ, _, hW_sub, hΨ_c2, hΨ_neg, hΨ_zero, hΨ_adm⟩ :=
    exists_strict_kSubharmonic_defining hk1 hkN hΩ
  obtain ⟨_, φSeq, δSeq, _, hδ_pos, hδ_tendsto, hφ_c2, hφ_nonpos, _, hφ_adm, hφ_pt,
      hφ_moll, _⟩ :=
    exists_c2_approx_of_continuousNearBoundaryZero hk1 hkN hΩ hW_sub hΨ_c2 hΨ_neg
      hΨ_zero hΨ_adm hu_sub hu_nonpos hu_bdry
  have hφ_phi : ∀ j, (fun x => (φSeq j x : EReal)) ∈ PhiKSubharmonic k Ω := fun j =>
    (mem_phiKSubharmonic_iff _).mpr
      ⟨isKSubharmonicOn_of_contDiffOn_isKAdmissible hk1 hkN hΩ_open
          (hφ_c2 j).contDiffOn (hφ_adm j),
        let ⟨x, hx⟩ := hΩ.nonempty; ⟨x, hx, EReal.coe_ne_bot _⟩⟩
  have hφ_class : ∀ j, (μOp (fun x => (φSeq j x : EReal))).restrict Ω =
      (volume.withDensity fun x => ENNReal.ofReal (kHessianOp k (φSeq j) x)).restrict Ω :=
    fun j => hTW.classical_consistent (hφ_phi j) (hφ_c2 j).contDiffOn (fun _ _ => rfl)
  have hφ_vague_Ω : TendstoVaguelyOn Ω (fun j => μOp (fun x => (φSeq j x : EReal))) (μOp u) :=
    hTW.tendstoVaguelyOn hφ_phi hu_phi
      (fun K _ hKΩ => ⟨0, fun j x hx => EReal.coe_le_coe_iff.mpr (hφ_nonpos j x (hKΩ hx))⟩)
      ((ae_restrict_iff' hΩ_open.measurableSet).mpr (Filter.Eventually.of_forall hφ_pt))
  have hw_H_cont : ContinuousOn (euclidHessian w) (ball x₀ R) :=
    continuousOn_hessianMatrix_of_contDiffOn isOpen_ball hw_c2
  have hw_F_cont : ContinuousOn (kHessianOp k w) (ball x₀ R) :=
    ((cont_pvElemSymm k).comp_continuousOn hw_H_cont).congr fun _ _ =>
      kHessianOp_def k w _
  have hw_adm : ∀ x ∈ ball x₀ R, IsKAdmissibleMatrix k (euclidHessian w x) :=
    isKAdmissibleMatrix_of_isKSubharmonicOn hk1 hkN isOpen_ball hw_c2
      ((isKSubharmonicOn_congr fun x hx => hu_eq x hx).mp
        (isKSubharmonicOn_mono_set hball hu_sub))
  have hw_F_nn : ∀ x ∈ ball x₀ R, 0 ≤ kHessianOp k w x := fun x hx => by
    rw [kHessianOp_def]
    exact ((isKAdmissibleMatrix_iff k _).mp (hw_adm x hx)).2 k hk1 le_rfl
  refine eq_restrict_of_tendstoVaguelyOn isOpen_ball
    (μSeq := fun j => μOp (fun x => (φSeq j x : EReal)))
    (fun K hK hKsub => hTW.measure_compact_lt_top hu_phi hK (hKsub.trans hball))
    (fun K hK hKsub => ?_) ?_ ?_
  -- Finite on compact subsets of `ball x₀ R`
  · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hw_F_cont.mono hKsub)
    rw [withDensity_apply _ hK.measurableSet]
    have hle : ∫⁻ x in K, ENNReal.ofReal (kHessianOp k w x) ∂volume ≤
        ENNReal.ofReal (max M 0) * volume K := by
      calc ∫⁻ x in K, ENNReal.ofReal (kHessianOp k w x) ∂volume
          ≤ ∫⁻ _ in K, ENNReal.ofReal (max M 0) ∂volume :=
            setLIntegral_mono' hK.measurableSet fun x hx => by
              have hMx : |kHessianOp k w x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
              exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hMx.trans (le_max_left M 0)))
        _ = ENNReal.ofReal (max M 0) * volume K := setLIntegral_const K _
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)
  -- Vague convergence on `ball x₀ R` to `μOp u`
  · rw [tendstoVaguelyOn_iff]
    intro χ hχ_sub
    have hsub_Ω : tsupport χ ⊆ Ω := hχ_sub.trans hball
    have hcongr : ∀ η : Measure E,
        ∫ x in ball x₀ R, χ x ∂η = ∫ x in Ω, χ x ∂η := fun η => by
      symm
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        hΩ_open.measurableSet.nullMeasurableSet hball ?_
      filter_upwards with x hx
      exact image_eq_zero_of_notMem_tsupport fun h => hx.2 (hχ_sub h)
    simp_rw [hcongr]
    exact (tendstoVaguelyOn_iff ..).mp hφ_vague_Ω χ hsub_Ω
  -- Vague convergence on `ball x₀ R` to `F_k[w] dx`
  · rw [tendstoVaguelyOn_iff]
    intro χ hχ_sub
    have hχ_comp : IsCompact (tsupport χ) := χ.hasCompactSupport
    have hex_r : ∃ r : ℝ, 0 < r ∧ r < R ∧ tsupport χ ⊆ closedBall x₀ r := by
      rcases (tsupport χ).eq_empty_or_nonempty with hemp | hne
      · exact ⟨R / 2, half_pos hR, half_lt_self hR, by rw [hemp]; exact empty_subset _⟩
      · obtain ⟨y₀, hy₀, hy₀_max⟩ :=
          hχ_comp.exists_isMaxOn hne (continuous_id.dist continuous_const).continuousOn
        have hlt : dist y₀ x₀ < R := by simpa [mem_ball] using hχ_sub hy₀
        refine ⟨(dist y₀ x₀ + R) / 2,
          by linarith [dist_nonneg (x := y₀) (y := x₀)], by linarith, fun x hx => ?_⟩
        have hle : dist x x₀ ≤ dist y₀ x₀ := hy₀_max hx
        rw [mem_closedBall]; linarith
    obtain ⟨r, hr_pos, hr_lt, hχ_ball⟩ := hex_r
    set r₁ : ℝ := (r + R) / 2
    set r₂ : ℝ := (r + r₁) / 2
    have hr_r₂ : r < r₂ := by dsimp only [r₂, r₁]; linarith
    have hr₂_r₁ : r₂ < r₁ := by dsimp only [r₂, r₁]; linarith
    have hr₁_R : r₁ < R := by dsimp only [r₁]; linarith
    have hK₁_sub : closedBall x₀ r₁ ⊆ ball x₀ R := closedBall_subset_ball hr₁_R
    have hK₂_sub : closedBall x₀ r₂ ⊆ Ω :=
      (closedBall_subset_ball (hr₂_r₁.trans hr₁_R)).trans hball
    obtain ⟨Mw, hMw⟩ := (isCompact_closedBall x₀ r₁).exists_bound_of_continuousOn
      (hw_c2.continuousOn.mono hK₁_sub)
    obtain ⟨N_w, hN_w⟩ := exists_nat_gt Mw
    have hneg_coe : ∀ m : ℕ,
        (-((m : ℝ) + 1) : EReal) = (((-((m : ℝ) + 1) : ℝ)) : EReal) :=
      fun m => by rw [EReal.coe_neg, EReal.coe_add, EReal.coe_one]
    -- Eventually `euclidHessian (φSeq j)` is mollified `euclidHessian w` on `closedBall x₀ r`
    have hev_hess : ∀ᶠ j in atTop, ∀ x ∈ closedBall x₀ r,
        ∀ a b : Fin (n + 1), euclidHessian (φSeq j) x a b =
          ∫ y : E, radMollifier (n := n) (δSeq j) y * euclidHessian w (x - y) a b := by
      filter_upwards [hφ_moll (closedBall x₀ r₂) (isCompact_closedBall x₀ r₂) hK₂_sub,
        eventually_ge_atTop N_w,
        hδ_tendsto.eventually (Iio_mem_nhds (sub_pos.mpr hr₂_r₁))]
        with j hjm hjn hjδ x hx a b
      have hx_open : x ∈ ball x₀ r₂ := closedBall_subset_ball hr_r₂ hx
      have hEq_nbhd : φSeq j =ᶠ[𝓝 x]
          fun z => pvMoll (n := n) (δSeq j) w z - 1 / ((j : ℝ) + 1) := by
        filter_upwards [isOpen_ball.mem_nhds hx_open] with z hz
        rw [hjm z (ball_subset_closedBall hz)]
        congr 1
        refine mollify_congr_closedBall (hδ_pos j) fun y hy => ?_
        have hy_K₁ : y ∈ closedBall x₀ r₁ := by
          rw [mem_closedBall, dist_eq_norm] at hy ⊢
          have hz_lt : ‖z - x₀‖ < r₂ := by simpa [mem_ball, dist_eq_norm] using hz
          calc ‖y - x₀‖ = ‖(y - z) + (z - x₀)‖ := by abel_nf
            _ ≤ ‖y - z‖ + ‖z - x₀‖ := norm_add_le _ _
            _ ≤ r₁ := by linarith
        have hy_Ω : y ∈ Ω := hball (hK₁_sub hy_K₁)
        rw [indicator_of_mem hy_Ω, hu_eq y (hK₁_sub hy_K₁)]
        have hbd := (abs_le.mp (by simpa [Real.norm_eq_abs] using hMw y hy_K₁)).1
        have hle : (-((j : ℝ) + 1) : EReal) ≤ (w y : EReal) := by
          rw [hneg_coe j]
          exact EReal.coe_le_coe_iff.mpr (by
            have : (N_w : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hjn; linarith)
        rw [max_eq_left hle, EReal.toReal_coe]
      have hhess_eq := hessianMatrix_congr_eventuallyEq hEq_nbhd
      have hsub_eq : (fun z => pvMoll (n := n) (δSeq j) w z - 1 / ((j : ℝ) + 1)) =
          fun z => pvMoll (n := n) (δSeq j) w z + (-(1 / ((j : ℝ) + 1))) := funext fun _ => by ring
      rw [hhess_eq, hsub_eq, euclidHessian_add_const]
      have hx_in : x ∈ ball x₀ (R - δSeq j) := by
        rw [mem_ball, dist_eq_norm]
        have hx_le : ‖x - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
        linarith
      exact pv_hess_moll_eq_int (hδ_pos j) hw_c2 hx_in a b
    -- View Hessian matrices in the normed space `Fin (n + 1) → Fin (n + 1) → ℝ`
    let H_w : E → (Fin (n + 1) → Fin (n + 1) → ℝ) := fun x a b => euclidHessian w x a b
    let H_φ : ℕ → E → (Fin (n + 1) → Fin (n + 1) → ℝ) := fun j x a b => euclidHessian (φSeq j) x a b
    have hHw_cont : ContinuousOn H_w (ball x₀ R) :=
      continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b =>
        (continuous_apply b).comp_continuousOn ((continuous_apply a).comp_continuousOn hw_H_cont)
    have hH_unif : TendstoUniformlyOn H_φ H_w atTop (closedBall x₀ r) := by
      have hw_H_uc : UniformContinuousOn H_w (closedBall x₀ r₁) :=
        (isCompact_closedBall x₀ r₁).uniformContinuousOn_of_continuous (hHw_cont.mono hK₁_sub)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨ρ, hρ_pos, hρ_uc⟩ := Metric.uniformContinuousOn_iff.mp hw_H_uc (ε / 2) (half_pos hε)
      filter_upwards [hev_hess,
        hδ_tendsto.eventually
          (Iio_mem_nhds (lt_min (sub_pos.mpr (hr_r₂.trans hr₂_r₁)) hρ_pos))]
        with j hjh hjδ x hx
      have hjδ_r : δSeq j < r₁ - r := lt_of_lt_of_le hjδ (min_le_left _ _)
      have hjδ_ρ : δSeq j < ρ := lt_of_lt_of_le hjδ (min_le_right _ _)
      rw [dist_comm, dist_pi_lt_iff hε]
      intro a
      rw [dist_pi_lt_iff hε]
      intro b
      dsimp only [H_φ, H_w]
      rw [Real.dist_eq, hjh x hx a b]
      have h1 : euclidHessian w x a b =
          ∫ y : E, radMollifier (n := n) (δSeq j) y * euclidHessian w x a b := by
        rw [integral_mul_const, integral_radMollifier (hδ_pos j), one_mul]
      have hrm_int : Integrable (radMollifier (n := n) (δSeq j)) volume :=
        (contDiff_radMollifier (δSeq j)).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_radMollifier (hδ_pos j))
      have hint1 : Integrable (fun y : E =>
          radMollifier (n := n) (δSeq j) y * euclidHessian w (x - y) a b) volume := by
        have hcont_fn : Continuous (fun y : E =>
            radMollifier (n := n) (δSeq j) y * euclidHessian w (x - y) a b) := by
          rw [continuous_iff_continuousAt]
          intro y₀
          by_cases hy₀ : ‖y₀‖ < (r₁ - r + δSeq j) / 2
          · have hmem : x - y₀ ∈ ball x₀ R := by
              rw [mem_ball, dist_eq_norm]
              have hx_le : ‖x - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
              calc ‖(x - y₀) - x₀‖ = ‖(x - x₀) - y₀‖ := by abel_nf
                _ ≤ ‖x - x₀‖ + ‖y₀‖ := norm_sub_le _ _
                _ < R := by linarith
            have hcomp_c : ContinuousAt (fun z => euclidHessian w z a b) (x - y₀) :=
              (continuous_apply b).continuousAt.comp
                ((continuous_apply a).continuousAt.comp
                  (hHw_cont.continuousAt (isOpen_ball.mem_nhds hmem)))
            exact (contDiff_radMollifier (δSeq j)).continuous.continuousAt.mul
              (hcomp_c.comp (continuous_const.sub continuous_id).continuousAt)
          · push Not at hy₀
            have hU : IsOpen {y : E | δSeq j < ‖y‖} := isOpen_lt continuous_const continuous_norm
            have hev : (fun y : E => radMollifier (n := n) (δSeq j) y *
                euclidHessian w (x - y) a b) =ᶠ[𝓝 y₀] fun _ => 0 :=
              Filter.eventually_of_mem (hU.mem_nhds (show δSeq j < ‖y₀‖ by linarith)) fun y hy => by
                dsimp only
                rw [radMollifier_eq_zero_of_le_norm (hδ_pos j) (le_of_lt hy), zero_mul]
            exact continuousAt_const.congr hev.symm
        exact hcont_fn.integrable_of_hasCompactSupport
          (hasCompactSupport_radMollifier (hδ_pos j)).mul_right
      rw [h1, ← integral_sub hint1 (hrm_int.mul_const _)]
      have hsub_fn : (fun y : E => radMollifier (n := n) (δSeq j) y * euclidHessian w (x - y) a b -
            radMollifier (n := n) (δSeq j) y * euclidHessian w x a b) =
          fun y => radMollifier (n := n) (δSeq j) y *
            (euclidHessian w (x - y) a b - euclidHessian w x a b) := funext fun _ => by ring
      rw [hsub_fn]
      have hpt_le : ∀ y : E,
          ‖radMollifier (n := n) (δSeq j) y *
              (euclidHessian w (x - y) a b - euclidHessian w x a b)‖ ≤
            radMollifier (n := n) (δSeq j) y * (ε / 2) := fun y => by
        by_cases hy : ‖y‖ < δSeq j
        · rw [norm_mul, Real.norm_of_nonneg (radMollifier_nonneg (hδ_pos j) y), Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ?_ (radMollifier_nonneg (hδ_pos j) y)
          have hxy_K₁ : x - y ∈ closedBall x₀ r₁ := by
            rw [mem_closedBall, dist_eq_norm]
            have hx_le : ‖x - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
            calc ‖(x - y) - x₀‖ = ‖(x - x₀) - y‖ := by abel_nf
              _ ≤ ‖x - x₀‖ + ‖y‖ := norm_sub_le _ _
              _ ≤ r₁ := by linarith
          have hx_K₁ : x ∈ closedBall x₀ r₁ :=
            closedBall_subset_closedBall (hr_r₂.trans hr₂_r₁).le hx
          have hlt := hρ_uc (x - y) hxy_K₁ x hx_K₁ (by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy.trans hjδ_ρ)
          exact ((dist_le_pi_dist (H_w (x - y) a) (H_w x a) b).trans
            (dist_le_pi_dist (H_w (x - y)) (H_w x) a)).trans hlt.le
        · rw [radMollifier_eq_zero_of_le_norm (hδ_pos j) (not_lt.mp hy), zero_mul, norm_zero,
            zero_mul]
      have hnorm : |∫ y : E, radMollifier (n := n) (δSeq j) y *
          (euclidHessian w (x - y) a b - euclidHessian w x a b)| ≤ ε / 2 :=
        calc |∫ y : E, radMollifier (n := n) (δSeq j) y *
              (euclidHessian w (x - y) a b - euclidHessian w x a b)|
            ≤ ∫ y : E, ‖radMollifier (n := n) (δSeq j) y *
                (euclidHessian w (x - y) a b - euclidHessian w x a b)‖ := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ y : E, radMollifier (n := n) (δSeq j) y * (ε / 2) :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (hrm_int.mul_const _) (Filter.Eventually.of_forall hpt_le)
          _ = ε / 2 := by rw [integral_mul_const, integral_radMollifier (hδ_pos j), one_mul]
      linarith
    have hF_unif : TendstoUniformlyOn (fun j x => kHessianOp k (φSeq j) x) (kHessianOp k w)
        atTop (closedBall x₀ r) := by
      -- Bound image inside a compact ball in `Fin (n + 1) → Fin (n + 1) → ℝ`
      obtain ⟨MH, hMH⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
        (hHw_cont.mono (closedBall_subset_ball hr_lt))
      let MB : Set (Fin (n + 1) → Fin (n + 1) → ℝ) := closedBall 0 (max MH 0 + 1)
      have hMB_comp : IsCompact MB := isCompact_closedBall _ _
      have helem_cont : Continuous (fun A : Fin (n + 1) → Fin (n + 1) → ℝ =>
          elemSymmMatrix (N := n + 1) k (Matrix.of A)) :=
        (cont_pvElemSymm k).comp
          (continuous_pi fun a => continuous_pi fun b =>
            (continuous_apply b).comp (continuous_apply a))
      have helem_uc : UniformContinuousOn (fun A : Fin (n + 1) → Fin (n + 1) → ℝ =>
          elemSymmMatrix (N := n + 1) k (Matrix.of A)) MB :=
        hMB_comp.uniformContinuousOn_of_continuous helem_cont.continuousOn
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨γ, hγ_pos, hγ_uc⟩ := Metric.uniformContinuousOn_iff.mp helem_uc ε hε
      have hH_ev := (Metric.tendstoUniformlyOn_iff.mp hH_unif) (min γ 1) (lt_min hγ_pos one_pos)
      filter_upwards [hH_ev] with j hj x hx
      have hdist_lt : dist (H_w x) (H_φ j x) < min γ 1 := hj x hx
      have hwx_MB : H_w x ∈ MB := by
        rw [mem_closedBall_zero_iff]
        exact (hMH x hx).trans ((le_max_left MH 0).trans (by linarith))
      have hφx_MB : H_φ j x ∈ MB := by
        rw [mem_closedBall_zero_iff]
        calc ‖H_φ j x‖
            ≤ ‖H_w x‖ + dist (H_w x) (H_φ j x) := by
              rw [dist_eq_norm, norm_sub_rev]
              have h := norm_le_norm_add_norm_sub' (H_φ j x) (H_w x)
              linarith
          _ ≤ max MH 0 + 1 := by
              have h1 := (hMH x hx).trans (le_max_left MH 0)
              have h2 := hdist_lt.le.trans (min_le_right γ 1)
              linarith
      rw [kHessianOp_def, kHessianOp_def]
      exact hγ_uc (H_w x) hwx_MB (H_φ j x) hφx_MB
        (hdist_lt.trans_le (min_le_left γ 1))
    have hφ_F_cont : ∀ j, Continuous (kHessianOp k (φSeq j)) := fun j => by
      have hH : Continuous (euclidHessian (φSeq j)) :=
        continuousOn_univ.mp
          (continuousOn_hessianMatrix_of_contDiffOn isOpen_univ (hφ_c2 j).contDiffOn)
      exact ((cont_pvElemSymm k).comp hH).congr fun _ => (kHessianOp_def _ _ _).symm
    -- Rewrite the integrals on `ball x₀ R` as Lebesgue integrals on `closedBall x₀ r`
    have h_lhs_eq : ∀ j, ∫ x in ball x₀ R, χ x ∂(μOp (fun y => (φSeq j y : EReal))) =
        ∫ x in closedBall x₀ r, kHessianOp k (φSeq j) x * χ x ∂volume := fun j => by
      have hrest : (μOp (fun y => (φSeq j y : EReal))).restrict (ball x₀ R) =
          (volume.withDensity fun x => ENNReal.ofReal (kHessianOp k (φSeq j) x)).restrict
            (ball x₀ R) := by
        rw [← Measure.restrict_restrict_of_subset hball, hφ_class j,
          Measure.restrict_restrict_of_subset hball]
      have hmeas_φ :
          AEMeasurable (fun x => ENNReal.ofReal (kHessianOp k (φSeq j) x))
            (volume.restrict (ball x₀ R)) :=
        (ENNReal.continuous_ofReal.comp (hφ_F_cont j)).measurable.aemeasurable.restrict
      rw [hrest, setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hmeas_φ
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) χ measurableSet_ball]
      have hzero_diff :
          ∫ x in ball x₀ R, (ENNReal.ofReal (kHessianOp k (φSeq j) x)).toReal • χ x =
          ∫ x in closedBall x₀ r, (ENNReal.ofReal (kHessianOp k (φSeq j) x)).toReal • χ x := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          measurableSet_ball.nullMeasurableSet (closedBall_subset_ball hr_lt) ?_
        filter_upwards with x hx
        rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hχ_ball h), smul_zero]
      rw [hzero_diff]
      refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
      have hnn : 0 ≤ kHessianOp k (φSeq j) x := by
        rw [kHessianOp_def]
        exact ((isKAdmissibleMatrix_iff k _).mp
          (hφ_adm j x (hball (closedBall_subset_ball hr_lt hx)))).2 k hk1 le_rfl
      rw [ENNReal.toReal_ofReal hnn, smul_eq_mul]
    have h_rhs_eq : ∫ x in ball x₀ R, χ x ∂(volume.withDensity fun x =>
          ENNReal.ofReal (kHessianOp k w x)) =
        ∫ x in closedBall x₀ r, kHessianOp k w x * χ x ∂volume := by
      have hmeas_w :
          AEMeasurable (fun x => ENNReal.ofReal (kHessianOp k w x))
            (volume.restrict (ball x₀ R)) :=
        (ENNReal.continuous_ofReal.comp_continuousOn hw_F_cont).aemeasurable measurableSet_ball
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hmeas_w
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) χ measurableSet_ball]
      have hzero_diff : ∫ x in ball x₀ R, (ENNReal.ofReal (kHessianOp k w x)).toReal • χ x
          = ∫ x in closedBall x₀ r, (ENNReal.ofReal (kHessianOp k w x)).toReal • χ x := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          measurableSet_ball.nullMeasurableSet (closedBall_subset_ball hr_lt) ?_
        filter_upwards with x hx
        rw [image_eq_zero_of_notMem_tsupport fun h => hx.2 (hχ_ball h), smul_zero]
      rw [hzero_diff]
      refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
      rw [ENNReal.toReal_ofReal (hw_F_nn x (closedBall_subset_ball hr_lt hx)), smul_eq_mul]
    simp_rw [h_lhs_eq]
    rw [h_rhs_eq]
    -- Uniform convergence of integrands on compact `closedBall x₀ r` implies integral convergence
    obtain ⟨Mχ, hMχ⟩ :=
      (isCompact_closedBall x₀ r).exists_bound_of_continuousOn χ.continuous.continuousOn
    have hMχ_nn : 0 ≤ Mχ := (norm_nonneg _).trans (hMχ x₀ (mem_closedBall_self hr_pos.le))
    have hvol_fin : volume (closedBall x₀ r) < ⊤ := (isCompact_closedBall x₀ r).measure_lt_top
    rw [Metric.tendsto_atTop]
    intro ε hε
    set V_r : ℝ := (volume (closedBall x₀ r)).toReal
    have hVr_nn : 0 ≤ V_r := ENNReal.toReal_nonneg
    set δ_int : ℝ := ε / (2 * (Mχ + 1) * (V_r + 1))
    have hδ_int_pos : 0 < δ_int := by dsimp only [δ_int]; positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hF_unif) δ_int hδ_int_pos)
    refine ⟨N, fun j hj => ?_⟩
    have hint_φ :
        IntegrableOn (fun x => kHessianOp k (φSeq j) x * χ x) (closedBall x₀ r) volume :=
      ((hφ_F_cont j).mul χ.continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ r)
    have hint_w : IntegrableOn (fun x => kHessianOp k w x * χ x) (closedBall x₀ r) volume :=
      ((hw_F_cont.mono (closedBall_subset_ball hr_lt)).mul
        χ.continuous.continuousOn).integrableOn_compact (isCompact_closedBall x₀ r)
    rw [Real.dist_eq, ← integral_sub hint_φ hint_w]
    have hsub_eq : (fun x => kHessianOp k (φSeq j) x * χ x - kHessianOp k w x * χ x) =
        fun x => (kHessianOp k (φSeq j) x - kHessianOp k w x) * χ x := funext fun _ => by ring
    rw [hsub_eq]
    have hbound_pt : ∀ x ∈ closedBall x₀ r,
        ‖(kHessianOp k (φSeq j) x - kHessianOp k w x) * χ x‖ ≤ δ_int * Mχ := fun x hx => by
      rw [norm_mul, Real.norm_eq_abs]
      have h1 : |kHessianOp k (φSeq j) x - kHessianOp k w x| ≤ δ_int := by
        rw [abs_sub_comm]; exact (by simpa [Real.dist_eq] using (hN j hj x hx).le)
      exact mul_le_mul h1 (hMχ x hx) (norm_nonneg _) hδ_int_pos.le
    have hnorm_le :
        |∫ x in closedBall x₀ r, (kHessianOp k (φSeq j) x - kHessianOp k w x) * χ x| ≤
        (δ_int * Mχ) * V_r := by
      calc |∫ x in closedBall x₀ r, (kHessianOp k (φSeq j) x - kHessianOp k w x) * χ x|
          ≤ ∫ x in closedBall x₀ r,
              ‖(kHessianOp k (φSeq j) x - kHessianOp k w x) * χ x‖ := by
            rw [← Real.norm_eq_abs]
            exact norm_integral_le_integral_norm _
        _ ≤ ∫ _ in closedBall x₀ r, (δ_int * Mχ) := by
            refine integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (integrableOn_const hvol_fin.ne) ?_
            exact (ae_restrict_iff' measurableSet_closedBall).mpr
              (Filter.Eventually.of_forall hbound_pt)
        _ = (δ_int * Mχ) * V_r := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    have hlt : (δ_int * Mχ) * V_r < ε := by
      have h1 : δ_int * Mχ * V_r ≤ δ_int * (Mχ + 1) * (V_r + 1) := by
        nlinarith [hδ_int_pos, hMχ_nn, hVr_nn]
      have h2 : δ_int * (Mχ + 1) * (V_r + 1) = ε / 2 := by
        dsimp only [δ_int]
        have hne1 : (Mχ + 1 : ℝ) ≠ 0 := by linarith
        have hne2 : (V_r + 1 : ℝ) ≠ 0 := by linarith
        field_simp [hne1, hne2]
      linarith
    exact hnorm_le.trans_lt hlt

end KHessianApprox

end TauCeti.PDE
