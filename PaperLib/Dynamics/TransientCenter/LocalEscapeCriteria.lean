module

public import PaperLib.Dynamics.TransientCenter.EscapeCriteria
public import PaperLib.Dynamics.TransientCenter.LocalStructure

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Compactness.Compact

/-!
# Finite-Time Escape Criteria and Transport Estimates for Maximal Local Flows

This module lifts the sufficient finite-time escape criteria ($\alpha$-criterion, squared-speed
comparison criterion, and bounded auxiliary-function criterion) and the level-hitting transport
bridge to the canonical open-domain maximal local flow `Dynamics.localFlow` of a vector field
`f : E → E`. It also provides reusable slow-invariance non-explosion helpers via compact closure or
linear growth inside `Dynamics.regDomain f`, together with concrete finite-time blow-up witnesses
on `ℝ` (`x' = x + x ^ 3`) under standard Lean axioms.

## Main declarations

- `Dynamics.mem_localFlowInterval_and_mem_of_slow_invariant_compact`,
  `Dynamics.mem_localFlowInterval_and_mem_of_slow_invariant_linearGrowth`: domain-membership and
  trapping upgrades for slowly invariant open sets `W` with `closure W ⊆ regDomain f`.
- `Dynamics.localSlowExitTime_le_of_alpha_criterion`,
  `Dynamics.localSlowExitTime_lt_top_of_alpha_criterion`,
  `Dynamics.isLocalTransientCenter_of_alpha_criterion`: local-flow $\alpha$-criterion.
- `Dynamics.localSlowExitTime_lt_top_of_comparison_criterion`,
  `Dynamics.isLocalTransientCenter_of_comparison_criterion`: local-flow squared-speed comparison
  criterion.
- `Dynamics.localSlowExitTime_le_of_auxiliary_criterion`,
  `Dynamics.localSlowExitTime_lt_top_of_auxiliary_criterion`,
  `Dynamics.isLocalTransientCenter_of_auxiliary_criterion`,
  `Dynamics.notMem_of_local_auxiliary_criterion`,
  `Dynamics.mem_frontier_of_local_auxiliary_criterion`: local-flow auxiliary-function criterion and
  frontier localization.
- `Dynamics.min_localSlowExitTime_localLevelHitTime_le`,
  `Dynamics.localSlowExitTime_lt_top_of_localLevelHitTime_escape`: local-flow transport bound and
  level-hitting escape bridge.
- `Dynamics.not_exists_isFlowOf_add_cube`,
  `Dynamics.isLocalTransientCenter_add_cube_zero`,
  `Dynamics.not_isLocalTransientCenter_add_cube_const`: finite-time blow-up witnesses for
  `x' = x + x ^ 3` under standard Lean axioms.
-/

@[expose] public section

open Filter Function Metric Set
open PaperLib.Dynamics
open scoped ContDiff ENNReal Topology

namespace Dynamics

section PrivateHelpers

private lemma exists_gt_of_ofReal_lt {a : ℝ} (ha : 0 ≤ a) {b : ℝ≥0∞}
    (hab : ENNReal.ofReal a < b) :
    ∃ t : ℝ, a < t ∧ ENNReal.ofReal t < b := by
  by_cases hb : b = ⊤
  · subst hb; exact ⟨a + 1, by linarith, ENNReal.ofReal_lt_top⟩
  · set r : ℝ := b.toReal
    have hr : ENNReal.ofReal r = b := ENNReal.ofReal_toReal hb
    have hlt : a < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha).mp (hr.symm ▸ hab)
    refine ⟨(a + r) / 2, by linarith, ?_⟩
    rw [← hr]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

private lemma linear_lower_bound_of_hasDerivAt_ge {u : ℝ → ℝ} {c t : ℝ} (ht : 0 ≤ t)
    (hderiv : ∀ τ ∈ Icc 0 t, ∃ d : ℝ, HasDerivAt u d τ ∧ c ≤ d) :
    u 0 + c * t ≤ u t := by
  let w : ℝ → ℝ := fun τ ↦ u τ - c * τ
  have hw_deriv : ∀ τ ∈ Icc 0 t, ∃ d : ℝ, HasDerivAt w (d - c) τ ∧ 0 ≤ d - c := fun τ hτ ↦ by
    obtain ⟨d, hd, hcd⟩ := hderiv τ hτ
    have hcτ : HasDerivAt (fun s ↦ c * s) c τ := by
      simpa only [mul_one] using (hasDerivAt_id' τ).const_mul c
    exact ⟨d, hd.sub hcτ, sub_nonneg.mpr hcd⟩
  have hw_cont : ContinuousOn w (Icc 0 t) := fun τ hτ ↦
    (hw_deriv τ hτ).choose_spec.1.continuousAt.continuousWithinAt
  have hw_diff : DifferentiableOn ℝ w (interior (Icc 0 t)) := fun τ hτ ↦
    (hw_deriv τ (interior_subset hτ)).choose_spec.1.differentiableAt.differentiableWithinAt
  have hw_nonneg : ∀ τ ∈ interior (Icc 0 t), 0 ≤ deriv w τ := fun τ hτ ↦ by
    obtain ⟨_, hd, hge⟩ := hw_deriv τ (interior_subset hτ)
    rwa [hd.deriv]
  have hle := monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hw_cont hw_diff hw_nonneg
    ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [w, mul_zero, sub_zero] at hle; linarith

private lemma mem_of_slow_invariant_on_localFlowInterval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {W : Set E} {T : ℝ≥0∞} {z : E} (hW : IsOpen W) (hzW : z ∈ W)
    (hstep : ∀ τ : ℝ, 0 < τ → τ ∈ localFlowInterval f z → ENNReal.ofReal τ < T →
      (∀ s ∈ Ico 0 τ, localFlow f s z ∈ W) → localFlow f τ z ∈ W)
    {t : ℝ} (htT : ENNReal.ofReal t < T) :
    ∀ s ∈ localFlowInterval f z ∩ Icc 0 t, localFlow f s z ∈ W := by
  intro s₁ hs₁
  by_contra hnot
  let B : Set ℝ := {s : ℝ | s ∈ localFlowInterval f z ∩ Icc 0 t ∧ localFlow f s z ∉ W}
  have hB_ne : B.Nonempty := ⟨s₁, hs₁, hnot⟩
  have hB_bdd : BddBelow B := ⟨0, fun _ hs ↦ hs.1.2.1⟩
  let τ : ℝ := sInf B
  have hτ0 : 0 ≤ τ := le_csInf hB_ne fun _ hs ↦ hs.1.2.1
  have hτ_le_s₁ : τ ≤ s₁ := csInf_le hB_bdd ⟨hs₁, hnot⟩
  have hτ_le_t : τ ≤ t := hτ_le_s₁.trans hs₁.2.2
  have h0J : (0 : ℝ) ∈ localFlowInterval f z := zero_mem_localFlowInterval_of_mem hs₁.1
  have hτJ : τ ∈ localFlowInterval f z :=
    (ordConnected_localFlowInterval f z).out h0J hs₁.1 ⟨hτ0, hτ_le_s₁⟩
  have hτT : ENNReal.ofReal τ < T := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hτ_le_t) htT
  have hbefore : ∀ s ∈ Ico 0 τ, localFlow f s z ∈ W := fun s hs ↦ by
    by_contra hsW
    have hsJ : s ∈ localFlowInterval f z :=
      (ordConnected_localFlowInterval f z).out h0J hτJ ⟨hs.1, hs.2.le⟩
    exact not_lt_of_ge (csInf_le hB_bdd ⟨⟨hsJ, hs.1, hs.2.le.trans hτ_le_t⟩, hsW⟩) hs.2
  have hτW : localFlow f τ z ∈ W := by
    rcases eq_or_lt_of_le hτ0 with h0_eq | hτ_pos
    · simpa only [← h0_eq, localFlow_zero] using hzW
    · exact hstep τ hτ_pos hτJ hτT hbefore
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((hasDerivAt_localFlow hτJ).continuousAt.preimage_mem_nhds (hW.mem_nhds hτW))
  obtain ⟨s, hsB, hs_lt⟩ := exists_lt_of_csInf_lt hB_ne (by linarith : τ < τ + δ)
  have hdist : dist s τ < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hB_bdd hsB))]; linarith
  exact hsB.2 (hball hdist)

end PrivateHelpers

/-! ### Slow-invariance domain-membership and non-explosion helpers -/

section SlowInvarianceHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Slow-invariance trapping via compact closure**: if an open set `W` has compact closure inside
`regDomain f` and a trajectory from `z ∈ W` cannot reach `∂W` strictly before `T : ℝ≥0∞` while
defined, then for every `0 ≤ t` with `ENNReal.ofReal t < T` we have both
`t ∈ localFlowInterval f z` and `localFlow f t z ∈ W`. -/
theorem mem_localFlowInterval_and_mem_of_slow_invariant_compact [CompleteSpace E]
    {f : E → E} {W : Set E} {T : ℝ≥0∞} {z : E}
    (hW : IsOpen W) (hK : IsCompact (closure W)) (hWU : closure W ⊆ regDomain f) (hzW : z ∈ W)
    (hstep : ∀ τ : ℝ, 0 < τ → τ ∈ localFlowInterval f z → ENNReal.ofReal τ < T →
      (∀ s ∈ Ico 0 τ, localFlow f s z ∈ W) → localFlow f τ z ∈ W)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : ENNReal.ofReal t < T) :
    t ∈ localFlowInterval f z ∧ localFlow f t z ∈ W := by
  have hmem := mem_of_slow_invariant_on_localFlowInterval hW hzW hstep htT
  have hIcc : Icc 0 t ⊆ localFlowInterval f z :=
    Icc_subset_localFlowInterval_of_isCompact hK hWU (hWU (subset_closure hzW)) ht0
      fun s hs ↦ subset_closure (hmem s hs)
  exact ⟨hIcc ⟨ht0, le_rfl⟩, hmem t ⟨hIcc ⟨ht0, le_rfl⟩, ht0, le_rfl⟩⟩

/-- **Slow-invariance trapping via linear growth on a proper space**: if an open set `W` satisfies
`closure W ⊆ regDomain f` and `‖f y‖ ≤ M * (1 + ‖y‖)` on `closure W`, and a trajectory from `z ∈ W`
cannot reach `∂W` strictly before `T : ℝ≥0∞` while defined, then for every `0 ≤ t` with
`ENNReal.ofReal t < T` we have both `t ∈ localFlowInterval f z` and `localFlow f t z ∈ W`. -/
theorem mem_localFlowInterval_and_mem_of_slow_invariant_linearGrowth [ProperSpace E]
    {f : E → E} {W : Set E} {M : ℝ} {T : ℝ≥0∞} {z : E}
    (hW : IsOpen W) (hWU : closure W ⊆ regDomain f)
    (hlin : ∀ y ∈ closure W, ‖f y‖ ≤ M * (1 + ‖y‖)) (hzW : z ∈ W)
    (hstep : ∀ τ : ℝ, 0 < τ → τ ∈ localFlowInterval f z → ENNReal.ofReal τ < T →
      (∀ s ∈ Ico 0 τ, localFlow f s z ∈ W) → localFlow f τ z ∈ W)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : ENNReal.ofReal t < T) :
    t ∈ localFlowInterval f z ∧ localFlow f t z ∈ W := by
  have _ : CompleteSpace E := inferInstance
  have hmem := mem_of_slow_invariant_on_localFlowInterval hW hzW hstep htT
  have hgb_cont : Continuous (gronwallBound ‖z‖ M M) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_gronwallBound ‖z‖ M M r).continuousAt
  obtain ⟨r₀, _, hr₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ht0⟩ hgb_cont.continuousOn
  let R : ℝ := gronwallBound ‖z‖ M M r₀
  let K : Set E := closure W ∩ closedBall (0 : E) R
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset
      (isClosed_closure.inter isClosed_closedBall) inter_subset_right
  have hIcc : Icc 0 t ⊆ localFlowInterval f z := by
    refine Icc_subset_localFlowInterval_of_isCompact hK (inter_subset_left.trans hWU)
      (hWU (subset_closure hzW)) ht0 fun s hs ↦ ⟨subset_closure (hmem s hs), ?_⟩
    have h0J : (0 : ℝ) ∈ localFlowInterval f z := zero_mem_localFlowInterval_of_mem hs.1
    have hsub_J : Icc 0 s ⊆ localFlowInterval f z := fun u hu ↦
      (ordConnected_localFlowInterval f z).out h0J hs.1 hu
    have hnorm := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun u ↦ localFlow f u z) (f' := fun u ↦ f (localFlow f u z))
      (δ := ‖z‖) (K := M) (ε := M) (a := 0) (b := s)
      (fun u hu ↦ (hasDerivAt_localFlow (hsub_J hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hasDerivAt_localFlow (hsub_J ⟨hu.1, hu.2.le⟩)).hasDerivWithinAt)
      (by simp only [localFlow_zero, le_rfl])
      (fun u hu ↦ by
        have huW : localFlow f u z ∈ closure W :=
          subset_closure (hmem u ⟨hsub_J ⟨hu.1, hu.2.le⟩, hu.1, hu.2.le.trans hs.2.2⟩)
        linarith [hlin _ huW])
      s ⟨hs.2.1, le_rfl⟩
    rw [sub_zero] at hnorm
    exact mem_closedBall_zero_iff.mpr (hnorm.trans (hr₀_max hs.2))
  exact ⟨hIcc ⟨ht0, le_rfl⟩, hmem t ⟨hIcc ⟨ht0, le_rfl⟩, ht0, le_rfl⟩⟩

end SlowInvarianceHelpers

/-! ### Local exponential factorization ($\alpha$-criterion) -/

section LocalAlphaCriterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise quantitative upper bound on `localSlowExitTime` under the $\alpha$-criterion. -/
theorem localSlowExitTime_le_of_alpha_criterion
    {f : E → E} {v : E → ℝ} {W : Set E} {α : E → ℝ} {m S : ℝ} {z : E}
    (hW : IsOpen W) (hg : DifferentiableOn ℝ (orbitalDeriv f v) W)
    (hm : 0 < m) (hgz_pos : 0 < |orbitalDeriv f v z|) (hgz_le : |orbitalDeriv f v z| ≤ S)
    (hinv : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < localSlowExitTime f (orbitalDeriv f v) S z →
      t ∈ localFlowInterval f z ∧ localFlow f t z ∈ W)
    (hα : ∀ y ∈ W, |orbitalDeriv f v y| ≤ S →
      orbitalDeriv f (orbitalDeriv f v) y = α y * orbitalDeriv f v y ∧ m ≤ α y) :
    localSlowExitTime f (orbitalDeriv f v) S z ≤
      ENNReal.ofReal (Real.log (S / |orbitalDeriv f v z|) / m) := by
  have htstar_nonneg : 0 ≤ Real.log (S / |orbitalDeriv f v z|) / m :=
    div_nonneg (Real.log_nonneg ((one_le_div hgz_pos).mpr hgz_le)) hm.le
  by_contra hlt; push Not at hlt
  obtain ⟨t, ht_gt, ht_lt⟩ := exists_gt_of_ofReal_lt htstar_nonneg hlt
  have ht_nonneg : 0 ≤ t := htstar_nonneg.trans ht_gt.le
  let G : ℝ → ℝ := fun τ ↦ orbitalDeriv f v (localFlow f τ z)
  let u : ℝ → ℝ := fun τ ↦ G τ ^ 2 * Real.exp (-2 * m * τ)
  have hu_ge : u 0 + 0 * t ≤ u t := by
    refine linear_lower_bound_of_hasDerivAt_ge ht_nonneg fun τ hτ ↦ ?_
    have hτ_lt : ENNReal.ofReal τ < localSlowExitTime f (orbitalDeriv f v) S z :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hτ.2) ht_lt
    obtain ⟨hτJ, hφW⟩ := hinv τ hτ.1 hτ_lt
    have hG_le : |G τ| ≤ S := abs_le_of_ofReal_lt_localSlowExitTime hτ.1 hτJ hτ_lt
    have hG_deriv : HasDerivAt G (orbitalDeriv f (orbitalDeriv f v) (localFlow f τ z)) τ :=
      hasDerivAt_comp_orbitalDeriv_localFlow hτJ (hg.differentiableAt (hW.mem_nhds hφW))
    obtain ⟨hfac, hαm⟩ := hα (localFlow f τ z) hφW hG_le
    have hGsq_deriv : HasDerivAt (fun s ↦ G s ^ 2) (2 * G τ * (α (localFlow f τ z) * G τ)) τ := by
      have hmul := hG_deriv.mul hG_deriv
      have hsq : (fun s ↦ G s ^ 2) = fun s ↦ G s * G s := funext fun s ↦ sq (G s)
      rw [hsq, hfac] at *; convert hmul using 1; ring
    have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (-2 * m * s))
        (Real.exp (-2 * m * τ) * (-2 * m)) τ :=
      (Real.hasDerivAt_exp (-2 * m * τ)).comp τ
        (by simpa only [mul_one] using (hasDerivAt_id' τ).const_mul (-2 * m))
    have hu_deriv : HasDerivAt u
        (2 * (α (localFlow f τ z) - m) * G τ ^ 2 * Real.exp (-2 * m * τ)) τ := by
      convert hGsq_deriv.mul hexp_deriv using 1; ring
    have hsub_nonneg : 0 ≤ α (localFlow f τ z) - m := sub_nonneg.mpr hαm
    exact ⟨_, hu_deriv, by positivity⟩
  have hu0 : u 0 = orbitalDeriv f v z ^ 2 := by
    simp only [u, G, localFlow_zero, mul_zero, Real.exp_zero, mul_one]
  have hGt_le : |G t| ≤ S :=
    abs_le_of_ofReal_lt_localSlowExitTime ht_nonneg (hinv t ht_nonneg ht_lt).1 ht_lt
  have hGtsq_le : G t ^ 2 ≤ S ^ 2 := by
    rw [← sq_abs (G t)]; exact pow_le_pow_left₀ (abs_nonneg _) hGt_le 2
  have hsq_bound : orbitalDeriv f v z ^ 2 * Real.exp (2 * m * t) ≤ S ^ 2 := by
    have h1 : orbitalDeriv f v z ^ 2 ≤ G t ^ 2 * Real.exp (-2 * m * t) := by
      simpa only [hu0, zero_mul, add_zero, u] using hu_ge
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * m * t)).le
    rw [mul_assoc (G t ^ 2), ← Real.exp_add, show -2 * m * t + 2 * m * t = 0 by ring,
      Real.exp_zero, mul_one] at h2
    exact h2.trans hGtsq_le
  have hlin_bound : |orbitalDeriv f v z| * Real.exp (m * t) ≤ S := by
    have hS_nonneg : 0 ≤ S := (abs_nonneg _).trans hgz_le
    have hlhs_nonneg : 0 ≤ |orbitalDeriv f v z| * Real.exp (m * t) :=
      mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    have hsq_eq : (|orbitalDeriv f v z| * Real.exp (m * t)) ^ 2 =
        orbitalDeriv f v z ^ 2 * Real.exp (2 * m * t) := by
      rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; congr 2; ring
    nlinarith [sq_nonneg (|orbitalDeriv f v z| * Real.exp (m * t) - S)]
  have hexp_le : Real.exp (m * t) ≤ S / |orbitalDeriv f v z| :=
    (le_div_iff₀ hgz_pos).mpr (by rwa [mul_comm])
  have hmt_le : m * t ≤ Real.log (S / |orbitalDeriv f v z|) := by
    rw [← Real.log_exp (m * t)]; exact Real.log_le_log (Real.exp_pos _) hexp_le
  linarith [(le_div_iff₀ hm).mpr (by rwa [mul_comm] : t * m ≤ Real.log (S / |orbitalDeriv f v z|))]

/-- Pointwise finite-time escape under the local $\alpha$-criterion. -/
theorem localSlowExitTime_lt_top_of_alpha_criterion
    {f : E → E} {v : E → ℝ} {W : Set E} {α : E → ℝ} {m S : ℝ} {z : E}
    (hW : IsOpen W) (hg : DifferentiableOn ℝ (orbitalDeriv f v) W)
    (hm : 0 < m) (hgz_pos : 0 < |orbitalDeriv f v z|) (hgz_le : |orbitalDeriv f v z| ≤ S)
    (hinv : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < localSlowExitTime f (orbitalDeriv f v) S z →
      t ∈ localFlowInterval f z ∧ localFlow f t z ∈ W)
    (hα : ∀ y ∈ W, |orbitalDeriv f v y| ≤ S →
      orbitalDeriv f (orbitalDeriv f v) y = α y * orbitalDeriv f v y ∧ m ≤ α y) :
    localSlowExitTime f (orbitalDeriv f v) S z < ⊤ :=
  lt_of_le_of_lt (localSlowExitTime_le_of_alpha_criterion hW hg hm hgz_pos hgz_le hinv hα)
    ENNReal.ofReal_lt_top

/-- Local $\alpha$-criterion for `IsLocalTransientCenter`. -/
theorem isLocalTransientCenter_of_alpha_criterion [CompleteSpace E]
    {f : E → E} {v : E → ℝ} {W : Set E} {α : E → ℝ} {m S : ℝ} {x : E}
    (hIci : Ici 0 ⊆ localFlowInterval f x)
    (hzero : ∀ t ≥ 0, orbitalDeriv f v (localFlow f t x) = 0)
    (hg_cont : ∀ z ∈ regDomain f, ContinuousAt (orbitalDeriv f v) z)
    (hW : IsOpen W) (hg_diff : DifferentiableOn ℝ (orbitalDeriv f v) W)
    (hm : 0 < m) (hS : 0 < S)
    (hA1 : ∀ V ∈ 𝓝 x, ∃ z ∈ V ∩ W, 0 < |orbitalDeriv f v z| ∧ |orbitalDeriv f v z| ≤ S)
    (hA2 : ∀ z ∈ W, |orbitalDeriv f v z| ≤ S →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < localSlowExitTime f (orbitalDeriv f v) S z →
        t ∈ localFlowInterval f z ∧ localFlow f t z ∈ W)
    (hA3 : ∀ y ∈ W, |orbitalDeriv f v y| ≤ S →
      orbitalDeriv f (orbitalDeriv f v) y = α y * orbitalDeriv f v y ∧ m ≤ α y) :
    IsLocalTransientCenter f v x :=
  isLocalTransientCenter_of_forall_nhds_localSlowExitTime_lt_top hIci hzero hg_cont hS fun V hV ↦ by
    obtain ⟨z, ⟨hzV, hzW⟩, hgz_pos, hgz_le⟩ := hA1 V hV
    exact ⟨z, hzV,
      localSlowExitTime_lt_top_of_alpha_criterion hW hg_diff hm hgz_pos hgz_le
        (hA2 z hzW hgz_le) hA3⟩

end LocalAlphaCriterion

/-! ### Local nonlinear comparison criterion -/

section LocalComparisonCriterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise finite-time escape under the local squared-speed comparison criterion. -/
theorem localSlowExitTime_lt_top_of_comparison_criterion
    {f : E → E} {v : E → ℝ} {W : Set E} {χ : ℝ → ℝ} {S : ℝ} {z : E}
    (hW : IsOpen W) (hg2 : DifferentiableOn ℝ (fun y ↦ (orbitalDeriv f v y) ^ 2) W)
    (hχ_cont : ContinuousOn χ (Ioc 0 (S ^ 2)))
    (hχ_pos : ∀ r ∈ Ioc 0 (S ^ 2), 0 < χ r)
    (hgz_pos : 0 < |orbitalDeriv f v z|)
    (hinv : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < localSlowExitTime f (orbitalDeriv f v) S z →
      t ∈ localFlowInterval f z ∧ localFlow f t z ∈ W)
    (hχ : ∀ y ∈ W, 0 < |orbitalDeriv f v y| → |orbitalDeriv f v y| ≤ S →
      χ ((orbitalDeriv f v y) ^ 2) ≤ orbitalDeriv f (fun w ↦ (orbitalDeriv f v w) ^ 2) y) :
    localSlowExitTime f (orbitalDeriv f v) S z < ⊤ := by
  by_contra hnot
  have htop : localSlowExitTime f (orbitalDeriv f v) S z = ⊤ :=
    by_contra fun hne ↦ hnot (lt_top_iff_ne_top.mpr hne)
  let X : ℝ → ℝ := fun t ↦ (orbitalDeriv f v (localFlow f t z)) ^ 2
  have hmem : ∀ t : ℝ, 0 ≤ t → t ∈ localFlowInterval f z ∧ localFlow f t z ∈ W := fun t ht ↦
    hinv t ht (htop ▸ ENNReal.ofReal_lt_top)
  have habs_le : ∀ t : ℝ, 0 ≤ t → |orbitalDeriv f v (localFlow f t z)| ≤ S := fun t ht ↦
    (localSlowExitTime_eq_top_iff f (orbitalDeriv f v) S z).mp htop t ht (hmem t ht).1
  have hX_le : ∀ t : ℝ, 0 ≤ t → X t ≤ S ^ 2 := fun t ht ↦ by
    change (orbitalDeriv f v (localFlow f t z)) ^ 2 ≤ S ^ 2
    rw [← sq_abs (orbitalDeriv f v (localFlow f t z))]
    exact pow_le_pow_left₀ (abs_nonneg _) (habs_le t ht) 2
  have hX_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt X (orbitalDeriv f (fun w ↦ (orbitalDeriv f v w) ^ 2) (localFlow f t z)) t :=
    fun t ht ↦ hasDerivAt_comp_orbitalDeriv_localFlow (hmem t ht).1
      (hg2.differentiableAt (hW.mem_nhds (hmem t ht).2))
  have hX0_pos : 0 < X 0 := by
    simpa only [X, localFlow_zero, sq_pos_iff, ne_eq, ← abs_pos] using hgz_pos
  have hX_pos : ∀ t : ℝ, 0 ≤ t → 0 < X t := by
    by_contra hnotpos; push Not at hnotpos
    obtain ⟨t₁, ht₁, hXt₁⟩ := hnotpos
    let Z : Set ℝ := {t : ℝ | 0 ≤ t ∧ X t = 0}
    have hZ_ne : Z.Nonempty := ⟨t₁, ht₁, le_antisymm hXt₁ (sq_nonneg _)⟩
    have hZ_bdd : BddBelow Z := ⟨0, fun _ ht ↦ ht.1⟩
    let τ : ℝ := sInf Z
    have hτ_nonneg : 0 ≤ τ := le_csInf hZ_ne fun _ ht ↦ ht.1
    have hX_before : ∀ s ∈ Ico 0 τ, 0 < X s := fun s hs ↦ by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (csInf_le hZ_bdd ⟨hs.1, le_antisymm hle (sq_nonneg _)⟩) hs.2
    have hXτ_zero : X τ = 0 := by
      by_contra hne
      have hpos : 0 < X τ := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
        ((hX_deriv τ hτ_nonneg).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos))
      obtain ⟨t, htZ, ht_lt⟩ := exists_lt_of_csInf_lt hZ_ne (by linarith : τ < τ + δ)
      have hdist : dist t τ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hZ_bdd htZ))]; linarith
      have hXt_pos : 0 < X t := hball hdist
      linarith [htZ.2]
    have hX_cont : ContinuousOn X (Icc 0 τ) := fun s hs ↦
      (hX_deriv s hs.1).continuousAt.continuousWithinAt
    have hX_diff : DifferentiableOn ℝ X (interior (Icc 0 τ)) := fun s hs ↦
      (hX_deriv s (interior_subset hs).1).differentiableAt.differentiableWithinAt
    have hX_nonneg : ∀ s ∈ interior (Icc 0 τ), 0 ≤ deriv X s := fun s hs ↦ by
      rw [interior_Icc] at hs
      have hs0 : 0 ≤ s := hs.1.le
      have hXs_pos : 0 < X s := hX_before s ⟨hs0, hs.2⟩
      have habs_pos : 0 < |orbitalDeriv f v (localFlow f s z)| := by
        simpa only [X, sq_pos_iff, ne_eq, ← abs_pos] using hXs_pos
      rw [(hX_deriv s hs0).deriv]
      exact (lt_of_lt_of_le (hχ_pos (X s) ⟨hXs_pos, hX_le s hs0⟩)
        (hχ (localFlow f s z) (hmem s hs0).2 habs_pos (habs_le s hs0))).le
    have hle := monotoneOn_of_deriv_nonneg (convex_Icc 0 τ) hX_cont hX_diff hX_nonneg
      ⟨le_rfl, hτ_nonneg⟩ ⟨hτ_nonneg, le_rfl⟩ hτ_nonneg
    linarith
  have hX_ge_X0 : ∀ t : ℝ, 0 ≤ t → X 0 ≤ X t := fun t ht ↦ by
    have h := linear_lower_bound_of_hasDerivAt_ge (u := X) (c := 0) ht fun s hs ↦ by
      have hXs_pos : 0 < X s := hX_pos s hs.1
      have habs_pos : 0 < |orbitalDeriv f v (localFlow f s z)| := by
        simpa only [X, sq_pos_iff, ne_eq, ← abs_pos] using hXs_pos
      exact ⟨_, hX_deriv s hs.1, (lt_of_lt_of_le (hχ_pos (X s) ⟨hXs_pos, hX_le s hs.1⟩)
        (hχ (localFlow f s z) (hmem s hs.1).2 habs_pos (habs_le s hs.1))).le⟩
    linarith
  have hsub_Ioc : Icc (X 0) (S ^ 2) ⊆ Ioc 0 (S ^ 2) := fun _ hr ↦ ⟨hX0_pos.trans_le hr.1, hr.2⟩
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨X 0, le_rfl, hX_le 0 le_rfl⟩ (hχ_cont.mono hsub_Ioc)
  let k : ℝ := χ r₀
  have hk_pos : 0 < k := hχ_pos r₀ (hsub_Ioc hr₀_mem)
  have hX_lin : ∀ t : ℝ, 0 ≤ t → X 0 + k * t ≤ X t := fun t ht ↦
    linear_lower_bound_of_hasDerivAt_ge ht fun s hs ↦ by
      have hXs_pos : 0 < X s := hX_pos s hs.1
      have habs_pos : 0 < |orbitalDeriv f v (localFlow f s z)| := by
        simpa only [X, sq_pos_iff, ne_eq, ← abs_pos] using hXs_pos
      exact ⟨_, hX_deriv s hs.1, (hr₀_min ⟨hX_ge_X0 s hs.1, hX_le s hs.1⟩).trans
        (hχ (localFlow f s z) (hmem s hs.1).2 habs_pos (habs_le s hs.1))⟩
  let t₂ : ℝ := (S ^ 2 - X 0) / k + 1
  have ht₂_nonneg : 0 ≤ t₂ := by
    have : 0 ≤ S ^ 2 - X 0 := sub_nonneg.mpr (hX_le 0 le_rfl); positivity
  have hbound := hX_lin t₂ ht₂_nonneg
  have hval : X 0 + k * t₂ = S ^ 2 + k := by dsimp only [t₂]; field_simp [hk_pos.ne']; ring
  linarith [hX_le t₂ ht₂_nonneg]

/-- Local squared-speed comparison criterion for `IsLocalTransientCenter`. -/
theorem isLocalTransientCenter_of_comparison_criterion [CompleteSpace E]
    {f : E → E} {v : E → ℝ} {W : Set E} {χ : ℝ → ℝ} {S : ℝ} {x : E}
    (hIci : Ici 0 ⊆ localFlowInterval f x)
    (hzero : ∀ t ≥ 0, orbitalDeriv f v (localFlow f t x) = 0)
    (hg_cont : ∀ z ∈ regDomain f, ContinuousAt (orbitalDeriv f v) z)
    (hW : IsOpen W) (hg2 : DifferentiableOn ℝ (fun y ↦ (orbitalDeriv f v y) ^ 2) W)
    (hS : 0 < S) (hχ_cont : ContinuousOn χ (Ioc 0 (S ^ 2)))
    (hχ_pos : ∀ r ∈ Ioc 0 (S ^ 2), 0 < χ r)
    (hB1 : ∀ V ∈ 𝓝 x, ∃ z ∈ V ∩ W, 0 < |orbitalDeriv f v z| ∧ |orbitalDeriv f v z| ≤ S)
    (hB2 : ∀ z ∈ W, |orbitalDeriv f v z| ≤ S →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < localSlowExitTime f (orbitalDeriv f v) S z →
        t ∈ localFlowInterval f z ∧ localFlow f t z ∈ W)
    (hB3 : ∀ y ∈ W, 0 < |orbitalDeriv f v y| → |orbitalDeriv f v y| ≤ S →
      χ ((orbitalDeriv f v y) ^ 2) ≤ orbitalDeriv f (fun w ↦ (orbitalDeriv f v w) ^ 2) y) :
    IsLocalTransientCenter f v x :=
  isLocalTransientCenter_of_forall_nhds_localSlowExitTime_lt_top hIci hzero hg_cont hS fun V hV ↦ by
    obtain ⟨z, ⟨hzV, hzW⟩, hgz_pos, hgz_le⟩ := hB1 V hV
    exact ⟨z, hzV,
      localSlowExitTime_lt_top_of_comparison_criterion hW hg2 hχ_cont hχ_pos hgz_pos
        (hB2 z hzW hgz_le) hB3⟩

end LocalComparisonCriterion

/-! ### Local auxiliary-function escape criterion -/

section LocalAuxiliaryCriterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise quantitative upper bound on `localSlowExitTime` under the auxiliary-function
criterion. -/
theorem localSlowExitTime_le_of_auxiliary_criterion
    {f : E → E} {v Λ : E → ℝ} {W : Set E} {S c m : ℝ} {z : E}
    (hW : IsOpen W) (hΛ : DifferentiableOn ℝ Λ W)
    (hc : 0 < c) (hzW : z ∈ W) (hgz_le : |orbitalDeriv f v z| ≤ S)
    (hinv : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < localSlowExitTime f (orbitalDeriv f v) S z →
      t ∈ localFlowInterval f z ∧ localFlow f t z ∈ W)
    (hC3 : ∀ y ∈ W, |orbitalDeriv f v y| ≤ S → Λ y ≤ m ∧ c ≤ orbitalDeriv f Λ y) :
    localSlowExitTime f (orbitalDeriv f v) S z ≤ ENNReal.ofReal ((m - Λ z) / c) := by
  have htstar_nonneg : 0 ≤ (m - Λ z) / c :=
    div_nonneg (sub_nonneg.mpr (hC3 z hzW hgz_le).1) hc.le
  by_contra hlt; push Not at hlt
  obtain ⟨t, ht_gt, ht_lt⟩ := exists_gt_of_ofReal_lt htstar_nonneg hlt
  have ht_nonneg : 0 ≤ t := htstar_nonneg.trans ht_gt.le
  have hlin : Λ (localFlow f 0 z) + c * t ≤ Λ (localFlow f t z) :=
    linear_lower_bound_of_hasDerivAt_ge ht_nonneg fun τ hτ ↦ by
      have hτ_lt : ENNReal.ofReal τ < localSlowExitTime f (orbitalDeriv f v) S z :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hτ.2) ht_lt
      obtain ⟨hτJ, hφW⟩ := hinv τ hτ.1 hτ_lt
      exact ⟨_, hasDerivAt_comp_orbitalDeriv_localFlow hτJ (hΛ.differentiableAt (hW.mem_nhds hφW)),
        (hC3 (localFlow f τ z) hφW (abs_le_of_ofReal_lt_localSlowExitTime hτ.1 hτJ hτ_lt)).2⟩
  obtain ⟨htJ, htW⟩ := hinv t ht_nonneg ht_lt
  have hΛt_le : Λ (localFlow f t z) ≤ m :=
    (hC3 (localFlow f t z) htW (abs_le_of_ofReal_lt_localSlowExitTime ht_nonneg htJ ht_lt)).1
  rw [localFlow_zero] at hlin
  linarith [(div_lt_iff₀ hc).mp ht_gt]

/-- Pointwise finite-time escape under the local auxiliary-function criterion. -/
theorem localSlowExitTime_lt_top_of_auxiliary_criterion
    {f : E → E} {v Λ : E → ℝ} {W : Set E} {S c m : ℝ} {z : E}
    (hW : IsOpen W) (hΛ : DifferentiableOn ℝ Λ W)
    (hc : 0 < c) (hzW : z ∈ W) (hgz_le : |orbitalDeriv f v z| ≤ S)
    (hinv : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < localSlowExitTime f (orbitalDeriv f v) S z →
      t ∈ localFlowInterval f z ∧ localFlow f t z ∈ W)
    (hC3 : ∀ y ∈ W, |orbitalDeriv f v y| ≤ S → Λ y ≤ m ∧ c ≤ orbitalDeriv f Λ y) :
    localSlowExitTime f (orbitalDeriv f v) S z < ⊤ :=
  lt_of_le_of_lt (localSlowExitTime_le_of_auxiliary_criterion hW hΛ hc hzW hgz_le hinv hC3)
    ENNReal.ofReal_lt_top

/-- Local auxiliary-function criterion for `IsLocalTransientCenter`. -/
theorem isLocalTransientCenter_of_auxiliary_criterion [CompleteSpace E]
    {f : E → E} {v Λ : E → ℝ} {W : Set E} {S c m : ℝ} {x : E}
    (hIci : Ici 0 ⊆ localFlowInterval f x)
    (hzero : ∀ t ≥ 0, orbitalDeriv f v (localFlow f t x) = 0)
    (hg_cont : ∀ z ∈ regDomain f, ContinuousAt (orbitalDeriv f v) z)
    (hW : IsOpen W) (hΛ : DifferentiableOn ℝ Λ W) (hc : 0 < c) (hS : 0 < S)
    (hC1 : ∀ V ∈ 𝓝 x, ∃ z ∈ V ∩ W, |orbitalDeriv f v z| ≤ S)
    (hC2 : ∀ z ∈ W, |orbitalDeriv f v z| ≤ S →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < localSlowExitTime f (orbitalDeriv f v) S z →
        t ∈ localFlowInterval f z ∧ localFlow f t z ∈ W)
    (hC3 : ∀ y ∈ W, |orbitalDeriv f v y| ≤ S → Λ y ≤ m ∧ c ≤ orbitalDeriv f Λ y) :
    IsLocalTransientCenter f v x :=
  isLocalTransientCenter_of_forall_nhds_localSlowExitTime_lt_top hIci hzero hg_cont hS fun V hV ↦ by
    obtain ⟨z, ⟨hzV, hzW⟩, hgz_le⟩ := hC1 V hV
    exact ⟨z, hzV,
      localSlowExitTime_lt_top_of_auxiliary_criterion hW hΛ hc hzW hgz_le (hC2 z hzW hgz_le) hC3⟩

/-- Under the local auxiliary-function criterion, a forward candidate `x` cannot lie in `W`. -/
theorem notMem_of_local_auxiliary_criterion
    {f : E → E} {v Λ : E → ℝ} {W : Set E} {S c m : ℝ} {x : E}
    (hzero : ∀ t ≥ 0, orbitalDeriv f v (localFlow f t x) = 0)
    (hW : IsOpen W) (hΛ : DifferentiableOn ℝ Λ W) (hc : 0 < c) (hS : 0 ≤ S)
    (hC2 : ∀ z ∈ W, |orbitalDeriv f v z| ≤ S →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < localSlowExitTime f (orbitalDeriv f v) S z →
        t ∈ localFlowInterval f z ∧ localFlow f t z ∈ W)
    (hC3 : ∀ y ∈ W, |orbitalDeriv f v y| ≤ S → Λ y ≤ m ∧ c ≤ orbitalDeriv f Λ y) :
    x ∉ W := by
  intro hxW
  have hgx_le : |orbitalDeriv f v x| ≤ S := by
    have h0 := hzero 0 le_rfl; rw [localFlow_zero] at h0; rwa [h0, abs_zero]
  have htop : localSlowExitTime f (orbitalDeriv f v) S x = ⊤ :=
    (localSlowExitTime_eq_top_iff f (orbitalDeriv f v) S x).mpr fun t ht0 _ ↦ by
      rw [hzero t ht0, abs_zero]; exact hS
  exact lt_irrefl ⊤ (htop ▸ localSlowExitTime_lt_top_of_auxiliary_criterion hW hΛ hc hxW hgx_le
    (hC2 x hxW hgx_le) hC3)

/-- Under the local auxiliary-function criterion, `x` lies on the frontier `∂W` of `W`. -/
theorem mem_frontier_of_local_auxiliary_criterion
    {f : E → E} {v Λ : E → ℝ} {W : Set E} {S c m : ℝ} {x : E}
    (hzero : ∀ t ≥ 0, orbitalDeriv f v (localFlow f t x) = 0)
    (hW : IsOpen W) (hΛ : DifferentiableOn ℝ Λ W) (hc : 0 < c) (hS : 0 ≤ S)
    (hC1 : ∀ V ∈ 𝓝 x, ∃ z ∈ V ∩ W, |orbitalDeriv f v z| ≤ S)
    (hC2 : ∀ z ∈ W, |orbitalDeriv f v z| ≤ S →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < localSlowExitTime f (orbitalDeriv f v) S z →
        t ∈ localFlowInterval f z ∧ localFlow f t z ∈ W)
    (hC3 : ∀ y ∈ W, |orbitalDeriv f v y| ≤ S → Λ y ≤ m ∧ c ≤ orbitalDeriv f Λ y) :
    x ∈ frontier W := by
  refine ⟨mem_closure_iff_nhds.mpr fun V hV ↦ let ⟨z, hzVW, _⟩ := hC1 V hV; ⟨z, hzVW⟩, ?_⟩
  rw [hW.interior_eq]
  exact notMem_of_local_auxiliary_criterion hzero hW hΛ hc hS hC2 hC3

end LocalAuxiliaryCriterion

/-! ### Local transport bound and level-hitting escape bridge -/

section LocalTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local transport bound on `min (localSlowExitTime ...) (localLevelHitTime ...)`. -/
theorem min_localSlowExitTime_localLevelHitTime_le
    {f : E → E} {v ψ : E → ℝ} {R : Set E} {S κ c : ℝ} {z₀ : E}
    (hR : IsOpen R) (hψ : DifferentiableOn ℝ ψ R) (hc : 0 < c) (hψz : ψ z₀ < κ)
    (hL2 : ∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal t < min (localSlowExitTime f (orbitalDeriv f v) S z₀)
        (localLevelHitTime f ψ κ z₀) → t ∈ localFlowInterval f z₀ ∧ localFlow f t z₀ ∈ R)
    (hDψ : ∀ y ∈ R, |orbitalDeriv f v y| ≤ S → ψ y < κ → c ≤ orbitalDeriv f ψ y) :
    min (localSlowExitTime f (orbitalDeriv f v) S z₀) (localLevelHitTime f ψ κ z₀) ≤
      ENNReal.ofReal ((κ - ψ z₀) / c) := by
  have htstar_nonneg : 0 ≤ (κ - ψ z₀) / c := div_nonneg (sub_nonneg.mpr hψz.le) hc.le
  by_contra hlt; push Not at hlt
  obtain ⟨t, ht_gt, ht_lt⟩ := exists_gt_of_ofReal_lt htstar_nonneg hlt
  have ht_nonneg : 0 ≤ t := htstar_nonneg.trans ht_gt.le
  have hlin : ψ (localFlow f 0 z₀) + c * t ≤ ψ (localFlow f t z₀) :=
    linear_lower_bound_of_hasDerivAt_ge ht_nonneg fun τ hτ ↦ by
      have hτ_lt : ENNReal.ofReal τ <
          min (localSlowExitTime f (orbitalDeriv f v) S z₀) (localLevelHitTime f ψ κ z₀) :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hτ.2) ht_lt
      obtain ⟨hτJ, hφR⟩ := hL2 τ hτ.1 hτ_lt
      have hg_le : |orbitalDeriv f v (localFlow f τ z₀)| ≤ S :=
        abs_le_of_ofReal_lt_localSlowExitTime hτ.1 hτJ (lt_of_lt_of_le hτ_lt (min_le_left _ _))
      have hψ_lt : ψ (localFlow f τ z₀) < κ :=
        lt_of_ofReal_lt_localLevelHitTime hτ.1 hτJ (lt_of_lt_of_le hτ_lt (min_le_right _ _))
      exact ⟨_, hasDerivAt_comp_orbitalDeriv_localFlow hτJ (hψ.differentiableAt (hR.mem_nhds hφR)),
        hDψ (localFlow f τ z₀) hφR hg_le hψ_lt⟩
  obtain ⟨htJ, -⟩ := hL2 t ht_nonneg ht_lt
  have hψt_lt : ψ (localFlow f t z₀) < κ :=
    lt_of_ofReal_lt_localLevelHitTime ht_nonneg htJ (lt_of_lt_of_le ht_lt (min_le_right _ _))
  rw [localFlow_zero] at hlin
  linarith [(div_lt_iff₀ hc).mp ht_gt]

/-- Finite-time escape bridge via `localLevelHitTime_attained` and `localSlowExitTime_shift_le`. -/
theorem localSlowExitTime_lt_top_of_localLevelHitTime_escape
    {f : E → E} {g ψ : E → ℝ} {S κ : ℝ} {z₀ : E}
    (hmin : min (localSlowExitTime f g S z₀) (localLevelHitTime f ψ κ z₀) < ⊤)
    (hψ : ∀ y ∈ regDomain f, ContinuousAt ψ y) (hψz : ψ z₀ < κ)
    (hesc : ∀ t : ℝ, 0 < t → t ∈ localFlowInterval f z₀ → ψ (localFlow f t z₀) = κ →
      (∀ s ∈ Ico 0 t, s ∈ localFlowInterval f z₀ ∧ ψ (localFlow f s z₀) < κ) →
      (∀ s : ℝ, 0 ≤ s → s ∈ localFlowInterval f z₀ → |g (localFlow f s z₀)| ≤ S) →
      localSlowExitTime f g S (localFlow f t z₀) < ⊤) :
    localSlowExitTime f g S z₀ < ⊤ := by
  by_contra hnot
  have htop : localSlowExitTime f g S z₀ = ⊤ :=
    by_contra fun hne ↦ hnot (lt_top_iff_ne_top.mpr hne)
  have hhit_fin : localLevelHitTime f ψ κ z₀ < ⊤ := by
    simpa only [htop, min_eq_right le_top] using hmin
  obtain ⟨hτ_pos, hτJ, hτ_eq, hτ_before⟩ := localLevelHitTime_attained hψ hψz hhit_fin
  have hslow_all := (localSlowExitTime_eq_top_iff f g S z₀).mp htop
  have htail := hesc _ hτ_pos hτJ hτ_eq hτ_before hslow_all
  have hlt := lt_of_le_of_lt (localSlowExitTime_shift_le g S hτ_pos.le hτJ)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, htail⟩)
  exact lt_irrefl ⊤ (htop ▸ hlt)

end LocalTransport

/-! ### Finite-Time Blow-Up Witnesses (`x' = x + x ^ 3`) -/

section Witnesses

/-- Finite-time blow-up witness: the polynomial vector field `x' = x + x ^ 3` on `ℝ` generates no
global flow `Flow ℝ ℝ`. -/
theorem not_exists_isFlowOf_add_cube :
    ¬ ∃ φ : Flow ℝ ℝ, IsFlowOf φ (fun x : ℝ ↦ x + x ^ 3) := by
  rintro ⟨φ, hφ⟩
  let γ : ℝ → ℝ := fun t ↦ φ t 1
  have hγ0 : γ 0 = 1 := φ.map_zero_apply 1
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (γ t + γ t ^ 3) t := fun t ↦ isFlowOf_iff.mp hφ 1 t
  have hγ_half : ∀ t ≥ 0, (1 / 2 : ℝ) < γ t := by
    by_contra hnot; push Not at hnot
    obtain ⟨t₁, ht₁, hle₁⟩ := hnot
    let B : Set ℝ := {t : ℝ | 0 ≤ t ∧ γ t ≤ 1 / 2}
    have hB_ne : B.Nonempty := ⟨t₁, ht₁, hle₁⟩
    have hB_bdd : BddBelow B := ⟨0, fun _ ht ↦ ht.1⟩
    let τ : ℝ := sInf B
    have hτ0 : 0 ≤ τ := le_csInf hB_ne fun _ ht ↦ ht.1
    have hbefore : ∀ s ∈ Ico 0 τ, (1 / 2 : ℝ) < γ s := fun s hs ↦ by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (csInf_le hB_bdd ⟨hs.1, hle⟩) hs.2
    have hγτ_le : γ τ ≤ 1 / 2 := by
      by_contra hgt; push Not at hgt
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
        ((hγ_deriv τ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt))
      obtain ⟨t, htB, ht_lt⟩ := exists_lt_of_csInf_lt hB_ne (by linarith : τ < τ + δ)
      have hdist : dist t τ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hB_bdd htB))]; linarith
      have : (1 / 2 : ℝ) < γ t := hball hdist
      linarith [htB.2]
    have hmono : MonotoneOn γ (Icc 0 τ) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 τ)
        (fun s _ ↦ (hγ_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hγ_deriv s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [interior_Icc] at hs
          have hgt := hbefore s ⟨hs.1.le, hs.2⟩
          rw [(hγ_deriv s).deriv]; positivity
    have hle := hmono ⟨le_rfl, hτ0⟩ ⟨hτ0, le_rfl⟩ hτ0
    linarith
  let u : ℝ → ℝ := fun t ↦ 0 - (γ t)⁻¹
  have hu_ge : u 0 + (1 / 2 : ℝ) * 3 ≤ u 3 :=
    linear_lower_bound_of_hasDerivAt_ge (by norm_num : (0 : ℝ) ≤ 3) fun t ht ↦ by
      have hpos : 0 < γ t := by linarith [hγ_half t ht.1]
      have hd : HasDerivAt u (0 - -(γ t ^ 2)⁻¹ * (γ t + γ t ^ 3)) t :=
        (hasDerivAt_const t (0 : ℝ)).sub ((hasDerivAt_inv hpos.ne').comp t (hγ_deriv t))
      refine ⟨_, hd, ?_⟩
      have hrewrite : 0 - -(γ t ^ 2)⁻¹ * (γ t + γ t ^ 3) = (γ t + γ t ^ 3) / γ t ^ 2 := by ring
      rw [hrewrite, le_div_iff₀ (sq_pos_of_pos hpos)]
      nlinarith [hγ_half t ht.1, sq_nonneg (γ t)]
  have hu0 : u 0 = -1 := by simp [u, hγ0]
  have hu3_neg : u 3 < 0 := by
    dsimp only [u]; linarith [inv_pos.mpr (by linarith [hγ_half 3 (by norm_num)] : 0 < γ 3)]
  linarith

/-- Active blow-up witness: despite finite-time blow-up, `0` is a local `id`-transient center for
`x' = x + x ^ 3` on `ℝ`, verified via `isLocalTransientCenter_of_alpha_criterion` and
`mem_localFlowInterval_and_mem_of_slow_invariant_compact` on `Ioo (-1) 1`. -/
theorem isLocalTransientCenter_add_cube_zero :
    IsLocalTransientCenter (fun x : ℝ ↦ x + x ^ 3) id 0 := by
  let f : ℝ → ℝ := fun x ↦ x + x ^ 3
  have hf_cd : ContDiff ℝ 1 f := contDiff_id.add (contDiff_id.pow 3)
  have hobs : orbitalDeriv f id = f := funext fun y ↦ by
    rw [orbitalDeriv_def, fderiv_id, ContinuousLinearMap.id_apply]
  have hobs2 : ∀ y : ℝ, orbitalDeriv f (orbitalDeriv f id) y = (1 + 3 * y ^ 2) * f y := fun y ↦ by
    rw [hobs, orbitalDeriv_def]
    have hd : HasDerivAt f (1 + 3 * y ^ 2) y :=
      (hasDerivAt_id y).add (by simpa using hasDerivAt_pow 3 y)
    rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  obtain ⟨huniv0, hflow0⟩ := localFlow_eq_of_equilibrium hf_cd.contDiffAt
    (by simp [f] : f 0 = 0)
  refine isLocalTransientCenter_of_alpha_criterion (W := Ioo (-1 : ℝ) 1)
    (α := fun y ↦ 1 + 3 * y ^ 2) (m := 1) (S := 1 / 2)
    (fun t _ ↦ huniv0 ▸ mem_univ t)
    (fun t _ ↦ by simp [hobs, hflow0 t, f])
    (fun z hz ↦ continuousAt_orbitalDeriv_of_mem_regDomain contDiff_id hz)
    isOpen_Ioo (hobs ▸ hf_cd.differentiable one_ne_zero |>.differentiableOn)
    zero_lt_one (by norm_num) ?_ ?_
    (fun y _ _ ↦ ⟨by rw [hobs2 y, hobs], by nlinarith [sq_nonneg y]⟩)
  · intro V hV
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
    let z : ℝ := min (δ / 2) (1 / 4)
    have hz_pos : 0 < z := lt_min (half_pos hδ) (by norm_num)
    have hz_le : z ≤ 1 / 4 := min_le_right _ _
    have hzV : z ∈ V := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hz_pos]
      linarith [min_le_left (δ / 2) (1 / 4)]
    have hz_cube : z ^ 3 ≤ z := by
      have hz_sq : z ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hz_sq hz_pos.le]
    refine ⟨z, ⟨hzV, by linarith, by linarith⟩, ?_, ?_⟩
    · rw [hobs, abs_of_pos (by dsimp [f]; positivity)]; dsimp [f]; positivity
    · rw [hobs, abs_of_pos (by dsimp [f]; positivity)]; dsimp [f]; linarith
  · intro z hzW _ t ht0 ht_lt
    refine mem_localFlowInterval_and_mem_of_slow_invariant_compact isOpen_Ioo
      (closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1) ▸ isCompact_Icc)
      (fun y _ ↦ mem_regDomain_iff.mpr hf_cd.contDiffAt) hzW
      (fun τ hτ_pos hτJ hτ_lt _ ↦ ?_) ht0 ht_lt
    have habs := abs_le_of_ofReal_lt_localSlowExitTime hτ_pos.le hτJ hτ_lt
    rw [hobs] at habs
    obtain ⟨h1, h2⟩ := abs_le.mp habs
    dsimp only [f] at h1 h2
    set u : ℝ := localFlow f τ z
    constructor
    · have : (u + 1) * ((u - 1 / 2) ^ 2 + 7 / 4) = u + u ^ 3 + 2 := by ring
      nlinarith [sq_nonneg (u - 1 / 2)]
    · have : (1 - u) * ((u + 1 / 2) ^ 2 + 7 / 4) = 2 - (u + u ^ 3) := by ring
      nlinarith [sq_nonneg (u + 1 / 2)]

/-- Negative witness: for the constant observable `0`, `0` is not a local transient center of
`x' = x + x ^ 3`. -/
theorem not_isLocalTransientCenter_add_cube_const :
    ¬ IsLocalTransientCenter (fun x : ℝ ↦ x + x ^ 3) (fun _ : ℝ ↦ 0) 0 := by
  rintro ⟨S, hS, htc⟩
  obtain ⟨ξ, -, htp⟩ :=
    htc (S / 2) (half_pos hS) (half_lt_self hS) 1 zero_lt_one univ Filter.univ_mem
  obtain ⟨t, -, -, hgt⟩ :=
    (localSlowExitTime_lt_top_iff _ _ _ _).mp (isLocalTransientPoint_iff.mp htp).2
  rw [orbitalDeriv_const, abs_zero] at hgt; linarith

end Witnesses

end Dynamics
