/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.WeakKAM.Evolutive

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

/-!
# Peierls Barrier and Projected Aubry Set

Develops the Peierls barrier `Dynamics.peierlsBarrier`, its uniform Lipschitz, triangle, and
viscosity properties, the projected Aubry set `Dynamics.projectedAubrySet`, and the Aubry
uniqueness / comparison principle at Mañé's critical value on compact finite-dimensional smooth
Riemannian manifolds without boundary.

## Main declarations

- `Dynamics.peierlsBarrier`, `Dynamics.projectedAubrySet`: Peierls barrier and projected Aubry set.
- `Dynamics.exists_lipschitzWith_minimalAction_ge_one`,
  `Dynamics.exists_abs_minimalAction_add_criticalValue_le`,
  `Dynamics.isBoundedUnder_ge_minimalAction_add_criticalValue`,
  `Dynamics.isCoboundedUnder_ge_minimalAction_add_criticalValue`: uniform Lipschitzness, two-sided
  bounds for $t \ge 1$, and finiteness guards on the defining `liminf`.
- `Dynamics.peierlsBarrier_lipschitzWith_fst`, `Dynamics.peierlsBarrier_lipschitzWith_snd`,
  `Dynamics.peierlsBarrier_lipschitzWith`, `Dynamics.continuous_peierlsBarrier`,
  `Dynamics.peierlsBarrier_triangle`, `Dynamics.peierlsBarrier_self_nonneg`,
  `Dynamics.sub_le_peierlsBarrier_of_isStationaryHJSubsolution`,
  `Dynamics.isStationaryHJSolution_peierlsBarrier`,
  `Dynamics.isStationaryHJSubsolution_neg_peierlsBarrier`: analytic and viscosity properties.
- `Dynamics.mem_projectedAubrySet_of_tendsto_isBackwardCalibratedCurve`,
  `Dynamics.projectedAubrySet_nonempty`, `Dynamics.isClosed_projectedAubrySet`,
  `Dynamics.isCompact_projectedAubrySet`, `Dynamics.le_of_le_on_projectedAubrySet`: $\alpha$-limit
  points, non-emptiness, compactness, and the Aubry uniqueness / comparison principle.
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold NNReal

noncomputable section

namespace Dynamics

section Helpers

private lemma lipschitzWith_of_one_side {α : Type*} [PseudoMetricSpace α] {f : α → ℝ}
    {K : ℝ≥0} (h : ∀ a b : α, f a - f b ≤ K * dist a b) : LipschitzWith K f :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, abs_le]
    exact ⟨by have h2 := h b a; rw [dist_comm] at h2; linarith, h a b⟩

private lemma tendsto_add_atTop_atTop {t s : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hs : Tendsto s atTop atTop) : Tendsto (fun n ↦ t n + s n) atTop atTop :=
  tendsto_atTop.mpr fun b ↦ by
    filter_upwards [ht.eventually_ge_atTop (b / 2), hs.eventually_ge_atTop (b / 2)] with n h1 h2
    linarith

private lemma liminf_le_of_tendsto_atTop {f : ℝ → ℝ} {t : ℕ → ℝ} {a : ℝ}
    (ht : Tendsto t atTop atTop) (hft : Tendsto (fun n ↦ f (t n)) atTop (𝓝 a))
    (hbdd : IsBoundedUnder (· ≥ ·) atTop f) : Filter.liminf f atTop ≤ a := by
  rw [Filter.liminf_eq]; obtain ⟨m, hm⟩ := hbdd
  exact csSup_le ⟨m, by simpa using hm⟩ fun _ hb ↦ ge_of_tendsto hft (ht.eventually hb)

private lemma isCoboundedUnder_ge_of_abs_le {f : ℝ → ℝ} {C : ℝ}
    (hbound : ∀ t : ℝ, 1 ≤ t → |f t| ≤ C) : IsCoboundedUnder (· ≥ ·) atTop f := by
  refine ⟨C, fun a ha ↦ ?_⟩; obtain ⟨M, hM⟩ := eventually_atTop.mp ha
  exact (hM (max M 1) (le_max_left _ _)).trans (abs_le.mp (hbound _ (le_max_right _ _))).2

private lemma exists_seq_tendsto_liminf_atTop {f : ℝ → ℝ} {C : ℝ}
    (hbound : ∀ t : ℝ, 1 ≤ t → |f t| ≤ C) (T₀ : ℝ) :
    ∃ t : ℕ → ℝ, (∀ n, max T₀ 1 ≤ t n) ∧ Tendsto t atTop atTop ∧
      Tendsto (fun n ↦ f (t n)) atTop (𝓝 (Filter.liminf f atTop)) := by
  set L := Filter.liminf f atTop; have hcobdd := isCoboundedUnder_ge_of_abs_le hbound
  have hex : ∀ n : ℕ, ∃ r : ℝ,
      max (max T₀ 1) (n : ℝ) ≤ r ∧ f r < L + 1 / ((n : ℝ) + 1) := fun n ↦ by
    by_contra hnot; push Not at hnot
    have hge : L + 1 / ((n : ℝ) + 1) ≤ Filter.liminf f atTop := by
      rw [Filter.liminf_eq]
      exact le_csSup hcobdd (eventually_atTop.mpr ⟨max (max T₀ 1) (n : ℝ), hnot⟩)
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  choose t ht_ge ht_lt using hex
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_max_right (max T₀ 1) (n : ℝ)).trans (ht_ge n))
      tendsto_natCast_atTop_atTop
  refine ⟨t, fun n ↦ (le_max_left _ _).trans (ht_ge n), ht_top,
    Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨a, ha_ev, ha_gt⟩ := exists_lt_of_lt_csSup
    (⟨-C, eventually_atTop.mpr ⟨1, fun s hs ↦ (abs_le.mp (hbound s hs)).1⟩⟩ :
      {a : ℝ | ∀ᶠ s in atTop, a ≤ f s}.Nonempty)
    (show L - ε < sSup _ by rw [← Filter.liminf_eq]; linarith)
  have h_upper : ∀ᶠ n in atTop, f (t n) < L + ε := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ (ht_lt n).trans ?_⟩
    have h1 : 1 / ((n : ℝ) + 1) < ε := (div_lt_iff₀ (by positivity)).mpr <| by
      have hN' : 1 / ε < (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
      rwa [div_lt_iff₀ hε, mul_comm] at hN'
    linarith
  filter_upwards [(ht_top.eventually ha_ev).mono fun _ hn ↦ ha_gt.trans_le hn, h_upper] with
    n h1 h2
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma liminf_sub_liminf_le {f g : ℝ → ℝ} {C D : ℝ}
    (hf : ∀ t : ℝ, 1 ≤ t → |f t| ≤ C) (hg : ∀ t : ℝ, 1 ≤ t → |g t| ≤ C)
    (hdiff : ∀ t : ℝ, 1 ≤ t → f t - g t ≤ D) :
    Filter.liminf f atTop - Filter.liminf g atTop ≤ D := by
  obtain ⟨t, ht_ge, ht_top, hgt⟩ := exists_seq_tendsto_liminf_atTop hg 1
  rw [sub_le_iff_le_add, Filter.liminf_eq]
  refine csSup_le ⟨-C, eventually_atTop.mpr ⟨1, fun r hr ↦ (abs_le.mp (hf r hr)).1⟩⟩
    fun b hb ↦ ge_of_tendsto (tendsto_const_nhds.add hgt) ?_
  filter_upwards [ht_top.eventually hb] with n hn
  linarith [hdiff (t n) ((le_max_right (1 : ℝ) 1).trans (ht_ge n))]

end Helpers

/-! ### Peierls barrier and projected Aubry set definitions -/

section PeierlsDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] (I : ModelWithCorners ℝ E H_mod)
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H_mod M]

/-- The **Peierls barrier** $h(x, y) := \liminf_{t \to +\infty} (h_t(x, y) + c(H) t)$. -/
def peierlsBarrier (H : CotangentBundle I M → ℝ) (x y : M) : ℝ :=
  Filter.liminf
    (fun t : ℝ ↦ minimalAction I (fenchelLagrangianBundle I H) t x y + criticalValue I H * t)
    atTop

lemma peierlsBarrier_def (H : CotangentBundle I M → ℝ) :
    peierlsBarrier I H = fun x y ↦ Filter.liminf
      (fun t : ℝ ↦ minimalAction I (fenchelLagrangianBundle I H) t x y + criticalValue I H * t)
      atTop := rfl

@[simp, grind =]
lemma peierlsBarrier_apply (H : CotangentBundle I M → ℝ) (x y : M) :
    peierlsBarrier I H x y = Filter.liminf
      (fun t : ℝ ↦ minimalAction I (fenchelLagrangianBundle I H) t x y + criticalValue I H * t)
      atTop := rfl

/-- The **projected Aubry set** $\mathcal{A}_L := \{x \in M : h(x, x) = 0\}$. -/
def projectedAubrySet (H : CotangentBundle I M → ℝ) : Set M :=
  {x : M | peierlsBarrier I H x x = 0}

lemma projectedAubrySet_def (H : CotangentBundle I M → ℝ) :
    projectedAubrySet I H = {x : M | peierlsBarrier I H x x = 0} := rfl

variable {I}

@[simp, grind =]
lemma mem_projectedAubrySet_iff {H : CotangentBundle I M → ℝ} {x : M} :
    x ∈ projectedAubrySet I H ↔ peierlsBarrier I H x x = 0 := Iff.rfl

end PeierlsDefs

/-! ### Properties of the Peierls barrier -/

section PeierlsProperties

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private lemma fenchelLagrangianBundle_props {H : CotangentBundle I M → ℝ}
    (hH_cont : Continuous H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    Continuous (fenchelLagrangianBundle I H) ∧
      IsFiberConvexLagrangian I (fenchelLagrangianBundle I H) ∧
      IsFiberSuperlinearLagrangian I (fenchelLagrangianBundle I H) :=
  ⟨continuous_fenchelLagrangianBundle hH_cont hH_sup,
    isFiberConvexLagrangian_fenchelLagrangianBundle hH_cont hH_sup,
    isFiberSuperlinearLagrangian_fenchelLagrangianBundle hH_cont hH_sup⟩

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private lemma minimalAction_le_curveAction_of_le {L : TangentBundle I M → ℝ}
    (hL_cont : Continuous L) (hL_sup : IsFiberSuperlinearLagrangian I L) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → M} (hγ : IsActionAdmissibleOn I L γ a b) :
    minimalAction I L (b - a) (γ a) (γ b) ≤ curveAction I L γ a b := by
  have hadm' := isActionAdmissibleOn_comp_add_right (a := 0) (b := b - a) (τ := a)
    (by simpa only [zero_add, sub_add_cancel] using hγ)
  have hact' : curveAction I L (fun s ↦ γ (s + a)) 0 (b - a) = curveAction I L γ a b := by
    simpa only [zero_add, sub_add_cancel] using curveAction_comp_add_right L γ 0 (b - a) a
  exact (minimalAction_le_curveAction hL_cont hL_sup (sub_nonneg.mpr hab) hadm'
    (by simp) (by simp [sub_add_cancel])).trans_eq hact'

/-- **Uniform spatial Lipschitz regularity of `minimalAction` for all `t ≥ 1`.** -/
theorem exists_lipschitzWith_minimalAction_ge_one {L : TangentBundle I M → ℝ}
    (hL_conv : IsFiberConvexLagrangian I L) (hL_cont : Continuous L)
    (hL_sup : IsFiberSuperlinearLagrangian I L) :
    ∃ K : ℝ≥0, ∀ t : ℝ, 1 ≤ t →
      (∀ y : M, LipschitzWith K (fun x ↦ minimalAction I L t x y)) ∧
      (∀ x : M, LipschitzWith K (fun y ↦ minimalAction I L t x y)) := by
  obtain ⟨K₁, hK₁⟩ := exists_lipschitzWith_minimalAction_fst hL_conv hL_cont hL_sup one_pos le_rfl
  obtain ⟨K₂, hK₂⟩ := exists_lipschitzWith_minimalAction_snd hL_conv hL_cont hL_sup one_pos le_rfl
  refine ⟨max K₁ K₂, fun t ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_gt
  · exact ⟨fun y ↦ (hK₁ 1 ⟨le_rfl, le_rfl⟩ y).weaken (le_max_left _ _),
      fun x ↦ (hK₂ 1 ⟨le_rfl, le_rfl⟩ x).weaken (le_max_right _ _)⟩
  · have hsub : 0 < t - 1 := sub_pos.mpr ht_gt
    refine ⟨fun y ↦ lipschitzWith_of_one_side fun a b ↦ ?_,
      fun x ↦ lipschitzWith_of_one_side fun a b ↦ ?_⟩
    · obtain ⟨z, hz⟩ := exists_minimalAction_add_eq hL_conv hL_cont hL_sup one_pos hsub b y
      have hle := minimalAction_add_le hL_cont hL_sup one_pos hsub a y z
      rw [add_sub_cancel] at hz hle
      have hlip := ((hK₁ 1 ⟨le_rfl, le_rfl⟩ z).weaken (le_max_left K₁ K₂)).dist_le_mul a b
      rw [Real.dist_eq] at hlip; linarith [(abs_le.mp hlip).2]
    · obtain ⟨z, hz⟩ := exists_minimalAction_add_eq hL_conv hL_cont hL_sup hsub one_pos x b
      have hle := minimalAction_add_le hL_cont hL_sup hsub one_pos x a z
      rw [sub_add_cancel] at hz hle
      have hlip := ((hK₂ 1 ⟨le_rfl, le_rfl⟩ z).weaken (le_max_right K₁ K₂)).dist_le_mul a b
      rw [Real.dist_eq] at hlip; linarith [(abs_le.mp hlip).2]

private lemma sub_le_minimalAction_add_of_subsolution
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {c : ℝ} {u : M → ℝ} (hu : IsStationaryHJSubsolution I H c u) {t : ℝ} (ht : 0 < t)
    (x y : M) :
    u y - u x ≤ minimalAction I (fenchelLagrangianBundle I H) t x y + c * t := by
  obtain ⟨hL_cont, hL_conv, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  obtain ⟨γ, hγ, h0, hgt, hmin⟩ :=
    exists_minimizer_minimalAction hL_conv hL_cont hL_sup ht x y
  have hdom := hu.sub_le_curveAction_add hH_cont hH_conv hH_sup ht.le hγ
  rwa [h0, hgt, sub_zero, hmin] at hdom

/-- **Uniform two-sided bound on `minimalAction I L t x y + criticalValue I H * t` (`t ≥ 1`).** -/
theorem exists_abs_minimalAction_add_criticalValue_le
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ x y : M,
      |minimalAction I (fenchelLagrangianBundle I H) t x y + criticalValue I H * t| ≤ C := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, le_rfl, fun _ _ x ↦ (hM.false x).elim⟩
  have : Nonempty M := ⟨x₀⟩; set c := criticalValue I H; set L := fenchelLagrangianBundle I H
  obtain ⟨hL_cont, hL_conv, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  obtain ⟨u, hu⟩ := exists_isStationaryHJSolution_criticalValue hH_cont hH_sup
  obtain ⟨u_max, -, hu_max⟩ := (isCompact_univ (X := M)).exists_isMaxOn
    ⟨x₀, mem_univ x₀⟩ hu.1.continuous.abs.continuousOn
  let B_u : ℝ := |u u_max|; have hBu : ∀ z : M, |u z| ≤ B_u := fun z ↦ hu_max (mem_univ z)
  obtain ⟨K, hK⟩ := exists_lipschitzWith_minimalAction_ge_one hL_conv hL_cont hL_sup
  obtain ⟨D, hD⟩ := (isCompact_univ (X := M)).isBounded.subset_closedBall x₀
  let M₁ : ℝ := |minimalAction I L 1 x₀ x₀| + 2 * (K : ℝ) * max D 0
  have hM₁ : ∀ x y : M, |minimalAction I L 1 x y| ≤ M₁ := fun x y ↦ by
    have h1 := ((hK 1 le_rfl).1 y).dist_le_mul x x₀
    have h2 := ((hK 1 le_rfl).2 x₀).dist_le_mul y x₀
    have hK1 := mul_le_mul_of_nonneg_left
      ((mem_closedBall.mp (hD (mem_univ x))).trans (le_max_left D 0)) K.coe_nonneg
    have hK2 := mul_le_mul_of_nonneg_left
      ((mem_closedBall.mp (hD (mem_univ y))).trans (le_max_left D 0)) K.coe_nonneg
    rw [Real.dist_eq, abs_le] at h1 h2; dsimp only [M₁]; rw [abs_le]
    exact ⟨by linarith [h1.1, h2.1, neg_abs_le (minimalAction I L 1 x₀ x₀)],
      by linarith [h1.2, h2.2, le_abs_self (minimalAction I L 1 x₀ x₀)]⟩
  have hBu0 : 0 ≤ B_u := abs_nonneg _; have hM₁0 : 0 ≤ M₁ := by positivity
  refine ⟨M₁ + |c| + 2 * B_u, by positivity, fun t ht x y ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have hsub := sub_le_minimalAction_add_of_subsolution hH_cont hH_conv hH_sup hu.1
      (one_pos.trans_le ht) x y
    linarith [(abs_le.mp (hBu x)).2, (abs_le.mp (hBu y)).1, abs_nonneg c]
  · rcases ht.eq_or_lt with rfl | ht_gt
    · linarith [(abs_le.mp (hM₁ x y)).2, le_abs_self c]
    · obtain ⟨γ, hγ0, hγ_back⟩ :=
        ((isStationaryHJSolution_iff_exists_isBackwardCalibratedCurve hH_cont hH_conv hH_sup).mp
          hu).2 y
      have hsub_pos : 0 < t - 1 := sub_pos.mpr ht_gt; have hcal := hγ_back.on_neg_zero hsub_pos.le
      have hle := minimalAction_le_curveAction_of_le hL_cont hL_sup (by linarith) hcal.admissible
      have hcal_eq := hcal.action_eq; rw [sub_neg_eq_add, zero_add, hγ0] at hle hcal_eq
      have hadd := minimalAction_add_le hL_cont hL_sup one_pos hsub_pos x y (γ (-(t - 1)))
      rw [add_sub_cancel] at hadd
      linarith [(abs_le.mp (hM₁ x (γ (-(t - 1))))).2, (abs_le.mp (hBu y)).2,
        (abs_le.mp (hBu (γ (-(t - 1))))).1, le_abs_self c]

/-- Finiteness lower-bound guard for `Dynamics.peierlsBarrier`. -/
theorem isBoundedUnder_ge_minimalAction_add_criticalValue
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (x y : M) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun t : ℝ ↦
        minimalAction I (fenchelLagrangianBundle I H) t x y + criticalValue I H * t) :=
  let ⟨C, _, hC⟩ := exists_abs_minimalAction_add_criticalValue_le hH_cont hH_conv hH_sup
  ⟨-C, eventually_atTop.mpr ⟨1, fun t ht ↦ (abs_le.mp (hC t ht x y)).1⟩⟩

/-- Finiteness coboundedness guard for `Dynamics.peierlsBarrier`. -/
theorem isCoboundedUnder_ge_minimalAction_add_criticalValue
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (x y : M) :
    IsCoboundedUnder (· ≥ ·) atTop
      (fun t : ℝ ↦
        minimalAction I (fenchelLagrangianBundle I H) t x y + criticalValue I H * t) :=
  let ⟨_, _, hC⟩ := exists_abs_minimalAction_add_criticalValue_le hH_cont hH_conv hH_sup
  isCoboundedUnder_ge_of_abs_le fun t ht ↦ hC t ht x y

/-- Uniform Lipschitz continuity of `Dynamics.peierlsBarrier` in its first variable. -/
theorem peierlsBarrier_lipschitzWith_fst
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    ∃ K : ℝ≥0, ∀ y : M, LipschitzWith K (fun x ↦ peierlsBarrier I H x y) := by
  obtain ⟨hL_cont, hL_conv, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  obtain ⟨K, hK⟩ := exists_lipschitzWith_minimalAction_ge_one hL_conv hL_cont hL_sup
  obtain ⟨C, -, hC⟩ := exists_abs_minimalAction_add_criticalValue_le hH_cont hH_conv hH_sup
  refine ⟨K, fun y ↦ lipschitzWith_of_one_side fun a b ↦
    liminf_sub_liminf_le (fun t ht ↦ hC t ht a y) (fun t ht ↦ hC t ht b y) fun t ht ↦ ?_⟩
  have hlip := ((hK t ht).1 y).dist_le_mul a b; rw [Real.dist_eq] at hlip
  linarith [(abs_le.mp hlip).2]

/-- Uniform Lipschitz continuity of `Dynamics.peierlsBarrier` in its second variable. -/
theorem peierlsBarrier_lipschitzWith_snd
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    ∃ K : ℝ≥0, ∀ x : M, LipschitzWith K (fun y ↦ peierlsBarrier I H x y) := by
  obtain ⟨hL_cont, hL_conv, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  obtain ⟨K, hK⟩ := exists_lipschitzWith_minimalAction_ge_one hL_conv hL_cont hL_sup
  obtain ⟨C, -, hC⟩ := exists_abs_minimalAction_add_criticalValue_le hH_cont hH_conv hH_sup
  refine ⟨K, fun x ↦ lipschitzWith_of_one_side fun a b ↦
    liminf_sub_liminf_le (fun t ht ↦ hC t ht x a) (fun t ht ↦ hC t ht x b) fun t ht ↦ ?_⟩
  have hlip := ((hK t ht).2 x).dist_le_mul a b; rw [Real.dist_eq] at hlip
  linarith [(abs_le.mp hlip).2]

/-- Joint Lipschitz continuity of `Dynamics.peierlsBarrier` on `M × M`. -/
theorem peierlsBarrier_lipschitzWith
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    ∃ K : ℝ≥0, LipschitzWith K (Function.uncurry (peierlsBarrier I H)) := by
  obtain ⟨K₁, hK₁⟩ := peierlsBarrier_lipschitzWith_fst hH_cont hH_conv hH_sup
  obtain ⟨K₂, hK₂⟩ := peierlsBarrier_lipschitzWith_snd hH_cont hH_conv hH_sup
  refine ⟨K₁ + K₂, LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ ?_⟩
  have h1 := (hK₁ p₁.2).dist_le_mul p₁.1 p₂.1; have h2 := (hK₂ p₂.1).dist_le_mul p₁.2 p₂.2
  have htri := dist_triangle (peierlsBarrier I H p₁.1 p₁.2)
    (peierlsBarrier I H p₂.1 p₁.2) (peierlsBarrier I H p₂.1 p₂.2)
  have hd1 : dist p₁.1 p₂.1 ≤ dist p₁ p₂ := le_max_left _ _
  have hd2 : dist p₁.2 p₂.2 ≤ dist p₁ p₂ := le_max_right _ _
  change dist (peierlsBarrier I H p₁.1 p₁.2) (peierlsBarrier I H p₂.1 p₂.2) ≤
    ((K₁ + K₂ : ℝ≥0) : ℝ) * dist p₁ p₂
  calc dist (peierlsBarrier I H p₁.1 p₁.2) (peierlsBarrier I H p₂.1 p₂.2)
      ≤ K₁ * dist p₁.1 p₂.1 + K₂ * dist p₁.2 p₂.2 := htri.trans (add_le_add h1 h2)
    _ ≤ ((K₁ + K₂ : ℝ≥0) : ℝ) * dist p₁ p₂ := by push_cast; rw [add_mul]; gcongr

/-- Joint continuity of `Dynamics.peierlsBarrier` on `M × M`. -/
theorem continuous_peierlsBarrier
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    Continuous (Function.uncurry (peierlsBarrier I H)) :=
  let ⟨_, hK⟩ := peierlsBarrier_lipschitzWith hH_cont hH_conv hH_sup; hK.continuous

/-- **Triangle inequality for the Peierls barrier.** -/
theorem peierlsBarrier_triangle
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (x y z : M) :
    peierlsBarrier I H x z ≤ peierlsBarrier I H x y + peierlsBarrier I H y z := by
  obtain ⟨hL_cont, -, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  obtain ⟨C, -, hC⟩ := exists_abs_minimalAction_add_criticalValue_le hH_cont hH_conv hH_sup
  obtain ⟨t, ht_ge, ht_top, ht_lim⟩ :=
    exists_seq_tendsto_liminf_atTop (fun r hr ↦ hC r hr x y) 1
  obtain ⟨s, hs_ge, hs_top, hs_lim⟩ :=
    exists_seq_tendsto_liminf_atTop (fun r hr ↦ hC r hr y z) 1
  rw [peierlsBarrier_apply, peierlsBarrier_apply, peierlsBarrier_apply, Filter.liminf_eq]
  refine csSup_le ⟨-C, eventually_atTop.mpr ⟨1, fun r hr ↦ (abs_le.mp (hC r hr x z)).1⟩⟩
    fun b hb ↦ ge_of_tendsto (ht_lim.add hs_lim) ?_
  filter_upwards [(tendsto_add_atTop_atTop ht_top hs_top).eventually hb] with n hn
  have ht1 : 0 < t n := one_pos.trans_le ((le_max_right (1 : ℝ) 1).trans (ht_ge n))
  have hs1 : 0 < s n := one_pos.trans_le ((le_max_right (1 : ℝ) 1).trans (hs_ge n))
  linarith [minimalAction_add_le hL_cont hL_sup ht1 hs1 x z y]

/-- Every stationary viscosity subsolution `u` at `criticalValue I H` satisfies
`u y - u x ≤ peierlsBarrier I H x y`. -/
theorem sub_le_peierlsBarrier_of_isStationaryHJSubsolution
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {u : M → ℝ} (hu : IsStationaryHJSubsolution I H (criticalValue I H) u) (x y : M) :
    u y - u x ≤ peierlsBarrier I H x y := by
  rw [peierlsBarrier_apply, Filter.liminf_eq]
  refine le_csSup (isCoboundedUnder_ge_minimalAction_add_criticalValue hH_cont hH_conv hH_sup x y)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  exact sub_le_minimalAction_add_of_subsolution hH_cont hH_conv hH_sup hu (one_pos.trans_le ht) x y

/-- Nonnegativity of the Peierls barrier on the diagonal: `0 ≤ peierlsBarrier I H x x`. -/
theorem peierlsBarrier_self_nonneg
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (x : M) :
    0 ≤ peierlsBarrier I H x x := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨u, hu⟩ := exists_isStationaryHJSolution_criticalValue hH_cont hH_sup
  simpa using sub_le_peierlsBarrier_of_isStationaryHJSubsolution hH_cont hH_conv hH_sup hu.1 x x

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private lemma isCompact_bdd_lip_bcf (C : ℝ) (K : ℝ≥0) :
    IsCompact {f : M →ᵇ ℝ | (∀ z, |f z| ≤ C) ∧ LipschitzWith K f} := by
  set S : Set (M →ᵇ ℝ) := {f | (∀ z, |f z| ≤ C) ∧ LipschitzWith K f}
  have hclosed : IsClosed S := by
    rw [show S = (⋂ z : M, {f : M →ᵇ ℝ | |f z| ≤ C}) ∩
        ⋂ p : M × M, {f : M →ᵇ ℝ | dist (f p.1) (f p.2) ≤ K * dist p.1 p.2} by
      ext f; simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iInter,
        lipschitzWith_iff_dist_le_mul, Prod.forall]]
    exact (isClosed_iInter fun z ↦ isClosed_le
      ((continuous_apply z).comp BoundedContinuousFunction.continuous_coe).abs
      continuous_const).inter (isClosed_iInter fun p ↦ isClosed_le
      (((continuous_apply p.1).comp BoundedContinuousFunction.continuous_coe).dist
        ((continuous_apply p.2).comp BoundedContinuousFunction.continuous_coe)) continuous_const)
  have hequi : Equicontinuous (fun f : S ↦ (f.1 : M → ℝ)) := by
    rw [Equicontinuous]; intro z; rw [Metric.equicontinuousAt_iff]; intro ε hε
    refine ⟨ε / ((K : ℝ) + 1), by positivity, fun w hw ⟨f, hf⟩ ↦ ?_⟩
    calc dist (f z) (f w) ≤ K * dist z w := hf.2.dist_le_mul z w
      _ = K * dist w z := by rw [dist_comm]
      _ ≤ K * (ε / ((K : ℝ) + 1)) := mul_le_mul_of_nonneg_left hw.le K.coe_nonneg
      _ < ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one (K : ℝ)) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  exact BoundedContinuousFunction.arzela_ascoli₂ (Icc (-C) C) isCompact_Icc S hclosed
    (fun f z hf ↦ abs_le.mp (hf.1 z)) hequi

/-- For every fixed `y : M`, `x ↦ peierlsBarrier I H y x` is a stationary viscosity solution
at `criticalValue I H`. -/
theorem isStationaryHJSolution_peierlsBarrier
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (y : M) :
    IsStationaryHJSolution I H (criticalValue I H) (peierlsBarrier I H y) := by
  set c := criticalValue I H; set L := fenchelLagrangianBundle I H
  obtain ⟨hL_cont, hL_conv, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  obtain ⟨Kh, hKh⟩ := peierlsBarrier_lipschitzWith_snd hH_cont hH_conv hH_sup
  have hcont_h : Continuous (peierlsBarrier I H y) := (hKh y).continuous
  refine (isStationaryHJSolution_iff_manifoldLaxOleinik hH_cont hH_conv hH_sup).mpr
    ⟨hcont_h, fun s hs x ↦ ?_⟩
  rcases hs.eq_or_lt with rfl | hs_pos; · simp
  obtain ⟨C, -, hC⟩ := exists_abs_minimalAction_add_criticalValue_le hH_cont hH_conv hH_sup
  obtain ⟨K, hK⟩ := exists_lipschitzWith_minimalAction_ge_one hL_conv hL_cont hL_sup
  have hlo_eq : ∀ t : ℝ, 1 ≤ t →
      manifoldLaxOleinik I L s (fun z ↦ minimalAction I L t y z + c * t) x + c * s =
        minimalAction I L (t + s) y x + c * (t + s) := fun t ht ↦ by
    have ht_pos : 0 < t := one_pos.trans_le ht
    have hbdd_g : BddBelow (range fun z ↦ minimalAction I L t y z + c * t) :=
      ⟨-C, by rintro _ ⟨z, rfl⟩; exact (abs_le.mp (hC t ht y z)).1⟩
    obtain ⟨z₀, hz₀⟩ := exists_minimalAction_add_eq hL_conv hL_cont hL_sup ht_pos hs_pos y x
    refine le_antisymm ?_ ?_
    · linarith [manifoldLaxOleinik_le_add_minimalAction hL_cont hL_sup hs_pos hbdd_g x z₀]
    · rw [← sub_le_iff_le_add, manifoldLaxOleinik_of_pos I L hs_pos]
      refine le_csInf ⟨_, ⟨x, rfl⟩⟩ fun _ ⟨z, hz⟩ ↦ ?_
      rw [hz]; linarith [minimalAction_add_le hL_cont hL_sup ht_pos hs_pos y x z]
  refine le_antisymm ?_ ?_
  · obtain ⟨r, hr_ge, hr_top, hr_lim⟩ :=
      exists_seq_tendsto_liminf_atTop (fun t ht ↦ hC t ht y x) (s + 1)
    let t : ℕ → ℝ := fun n ↦ r n - s
    have ht_ge1 : ∀ n, 1 ≤ t n := fun n ↦ by
      have h := (le_max_left (s + 1) 1).trans (hr_ge n); dsimp only [t]; linarith
    have ht_top : Tendsto t atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-s) hr_top).congr fun n ↦ (sub_eq_add_neg _ _).symm
    let gn : ℕ → M →ᵇ ℝ := fun n ↦ BoundedContinuousFunction.mkOfCompact
      ⟨fun z ↦ minimalAction I L (t n) y z + c * t n,
        ((hK (t n) (ht_ge1 n)).2 y).continuous.add continuous_const⟩
    have hgn_mem : ∀ n, gn n ∈ {f : M →ᵇ ℝ | (∀ z, |f z| ≤ C) ∧ LipschitzWith K f} :=
      fun n ↦ ⟨fun z ↦ hC (t n) (ht_ge1 n) y z, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
        change dist (minimalAction I L (t n) y z₁ + c * t n)
          (minimalAction I L (t n) y z₂ + c * t n) ≤ K * dist z₁ z₂
        rw [dist_add_right]; exact ((hK (t n) (ht_ge1 n)).2 y).dist_le_mul z₁ z₂⟩
    obtain ⟨g, -, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_bdd_lip_bcf (M := M) C K).tendsto_subseq hgn_mem
    have hg_unif : TendstoUniformly (fun k z ↦ (gn (φ k)) z) (g : M → ℝ) atTop :=
      BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hφ_tend
    have h_le_g : ∀ z : M, peierlsBarrier I H y z ≤ g z := fun z ↦
      liminf_le_of_tendsto_atTop (ht_top.comp hφ_mono.tendsto_atTop) (hg_unif.tendsto_at z)
        (isBoundedUnder_ge_minimalAction_add_criticalValue hH_cont hH_conv hH_sup y z)
    obtain ⟨z_h, -, hz_h⟩ :=
      (isCompact_univ (X := M)).exists_isMinOn ⟨x, mem_univ x⟩ hcont_h.continuousOn
    obtain ⟨z_g, -, hz_g⟩ :=
      (isCompact_univ (X := M)).exists_isMinOn ⟨x, mem_univ x⟩ g.continuous.continuousOn
    have hbdd_h : BddBelow (range (peierlsBarrier I H y)) :=
      ⟨peierlsBarrier I H y z_h, by rintro _ ⟨z, rfl⟩; exact hz_h (mem_univ z)⟩
    have hbdd_g : BddBelow (range (g : M → ℝ)) :=
      ⟨g z_g, by rintro _ ⟨z, rfl⟩; exact hz_g (mem_univ z)⟩
    have hlo_lim : Tendsto (fun k ↦ manifoldLaxOleinik I L s (gn (φ k)) x + c * s) atTop
        (𝓝 (manifoldLaxOleinik I L s g x + c * s)) := by
      refine Tendsto.add (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_) tendsto_const_nhds
      filter_upwards [Metric.tendstoUniformly_iff.mp hg_unif (ε / 2) (half_pos hε)] with k hk
      rw [Real.dist_eq]
      have habs := abs_manifoldLaxOleinik_sub_le hL_cont hL_sup s hbdd_g
        (w := gn (φ k)) (C := ε / 2) (fun z ↦ by simpa [Real.dist_eq] using (hk z).le) x
      rw [abs_sub_comm] at habs; exact habs.trans_lt (half_lt_self hε)
    have hlo_eq_r : (fun k ↦ manifoldLaxOleinik I L s (gn (φ k)) x + c * s) =
        fun k ↦ minimalAction I L (r (φ k)) y x + c * r (φ k) := by
      ext k; exact (hlo_eq (t (φ k)) (ht_ge1 (φ k))).trans (by simp [t])
    rw [hlo_eq_r] at hlo_lim
    have heq_lim := tendsto_nhds_unique hlo_lim (hr_lim.comp hφ_mono.tendsto_atTop)
    rw [← peierlsBarrier_apply] at heq_lim
    linarith [manifoldLaxOleinik_mono hL_cont hL_sup s hbdd_h h_le_g x]
  · obtain ⟨z₀, hz₀⟩ :=
      exists_eq_add_minimalAction_manifoldLaxOleinik hL_conv hL_cont hL_sup hs_pos hcont_h x
    obtain ⟨t, ht_ge, ht_top, ht_lim⟩ :=
      exists_seq_tendsto_liminf_atTop (fun r hr ↦ hC r hr y z₀) 1
    rw [peierlsBarrier_apply, Filter.liminf_eq]
    refine csSup_le ⟨-C, eventually_atTop.mpr ⟨1, fun r hr ↦ (abs_le.mp (hC r hr y x)).1⟩⟩
      fun b hb ↦ ?_
    have hev : ∀ᶠ n in atTop,
        b ≤ (minimalAction I L (t n) y z₀ + c * t n) + minimalAction I L s z₀ x + c * s := by
      filter_upwards [(tendsto_atTop_add_const_right atTop s ht_top).eventually hb] with n hn
      have ht1 : 0 < t n := one_pos.trans_le ((le_max_right (1 : ℝ) 1).trans (ht_ge n))
      linarith [minimalAction_add_le hL_cont hL_sup ht1 hs_pos y x z₀]
    have hlim := ge_of_tendsto ((ht_lim.add tendsto_const_nhds).add tendsto_const_nhds) hev
    rw [← peierlsBarrier_apply] at hlim; rw [hz₀]; linarith

/-- For every fixed `y : M`, `x ↦ -peierlsBarrier I H x y` is a stationary viscosity subsolution
at `criticalValue I H`. -/
theorem isStationaryHJSubsolution_neg_peierlsBarrier
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    (y : M) :
    IsStationaryHJSubsolution I H (criticalValue I H) (fun x ↦ -peierlsBarrier I H x y) := by
  set c := criticalValue I H; set L := fenchelLagrangianBundle I H
  obtain ⟨hL_cont, -, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  obtain ⟨Kh, hKh⟩ := peierlsBarrier_lipschitzWith_fst hH_cont hH_conv hH_sup
  refine isStationaryHJSubsolution_of_domination hH_cont hH_conv hH_sup (hKh y).continuous.neg
    fun a b hab γ hγ ↦ ?_
  rcases hab.eq_or_lt with rfl | hlt; · simp [curveAction_apply]
  have hba_pos : 0 < b - a := sub_pos.mpr hlt
  have hmin_le := minimalAction_le_curveAction_of_le hL_cont hL_sup hab hγ
  obtain ⟨C, -, hC⟩ := exists_abs_minimalAction_add_criticalValue_le hH_cont hH_conv hH_sup
  obtain ⟨t, ht_ge, ht_top, ht_lim⟩ :=
    exists_seq_tendsto_liminf_atTop (fun r hr ↦ hC r hr (γ b) y) 1
  suffices hle : peierlsBarrier I H (γ a) y ≤
      curveAction I L γ a b + c * (b - a) + peierlsBarrier I H (γ b) y by linarith
  rw [peierlsBarrier_apply, peierlsBarrier_apply, Filter.liminf_eq]
  refine csSup_le
    ⟨-C, eventually_atTop.mpr ⟨1, fun r hr ↦ (abs_le.mp (hC r hr (γ a) y)).1⟩⟩
    fun b' hb' ↦ ge_of_tendsto (tendsto_const_nhds.add ht_lim) ?_
  filter_upwards [(tendsto_atTop_add_const_left atTop (b - a) ht_top).eventually hb'] with n hn
  have ht1 : 0 < t n := one_pos.trans_le ((le_max_right (1 : ℝ) 1).trans (ht_ge n))
  linarith [minimalAction_add_le hL_cont hL_sup hba_pos ht1 (γ a) y (γ b)]

end PeierlsProperties

/-! ### Projected Aubry set and Aubry uniqueness / comparison principle -/

section AubryUniqueness

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H_mod : Type*} [TopologicalSpace H_mod] {I : ModelWithCorners ℝ E H_mod} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_mod M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Every $\alpha$-limit point of a backward `u`-calibrated curve (for a stationary subsolution
`u` at `criticalValue I H`) belongs to `projectedAubrySet I H`. -/
theorem mem_projectedAubrySet_of_tendsto_isBackwardCalibratedCurve
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {u : M → ℝ} (hu : IsStationaryHJSubsolution I H (criticalValue I H) u)
    {γ : ℝ → M} (hγ : IsBackwardCalibratedCurve I (fenchelLagrangianBundle I H)
      (criticalValue I H) u γ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {z : M}
    (hz : Tendsto (fun j ↦ γ (-t j)) atTop (𝓝 z)) :
    z ∈ projectedAubrySet I H := by
  obtain ⟨hL_cont, hL_conv, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  have hex_ge : ∀ (m : ℕ) (B : ℝ), ∃ n : ℕ, m < n ∧ B ≤ t n := fun m B ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_ge_atTop B)
    exact ⟨max N (m + 1), Nat.lt_of_succ_le (le_max_right _ _), hN _ (le_max_left _ _)⟩
  have h0_ex : ∃ n : ℕ, (0 : ℝ) ≤ t n := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (0 : ℝ))
    exact ⟨N, hN N le_rfl⟩
  let φ : ℕ → ℕ :=
    Nat.rec h0_ex.choose fun j prev ↦ (hex_ge prev (t prev + (j : ℝ) + 1)).choose
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
    (hex_ge (φ j) (t (φ j) + (j : ℝ) + 1)).choose_spec.1
  have hφ_step : ∀ j : ℕ, t (φ j) + (j : ℝ) + 1 ≤ t (φ (j + 1)) := fun j ↦
    (hex_ge (φ j) (t (φ j) + (j : ℝ) + 1)).choose_spec.2
  have hφ_nonneg : ∀ j : ℕ, 0 ≤ t (φ j) := fun j ↦ by
    induction j with
    | zero => exact h0_ex.choose_spec
    | succ j ih => linarith [hφ_step j, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  let Δ : ℕ → ℝ := fun j ↦ t (φ (j + 1)) - t (φ j)
  have hΔ_ge1 : ∀ j : ℕ, 1 ≤ Δ j := fun j ↦ by
    dsimp only [Δ]; linarith [hφ_step j, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hΔ_top : Tendsto Δ atTop atTop :=
    tendsto_atTop_mono (fun j ↦ by dsimp only [Δ]; linarith [hφ_step j])
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  obtain ⟨K, hK⟩ := exists_lipschitzWith_minimalAction_ge_one hL_conv hL_cont hL_sup
  obtain ⟨C, -, hC⟩ := exists_abs_minimalAction_add_criticalValue_le hH_cont hH_conv hH_sup
  have hz1 : Tendsto (fun j ↦ γ (-t (φ j))) atTop (𝓝 z) := hz.comp hφ_strict.tendsto_atTop
  have hz2 : Tendsto (fun j ↦ γ (-t (φ (j + 1)))) atTop (𝓝 z) :=
    hz1.comp (tendsto_add_atTop_nat 1)
  have hrhs_lim : Tendsto (fun j ↦ (u (γ (-t (φ j))) - u (γ (-t (φ (j + 1))))) +
      (K : ℝ) * dist z (γ (-t (φ (j + 1)))) + (K : ℝ) * dist z (γ (-t (φ j))))
      atTop (𝓝 0) := by
    have h1 := (hu.continuous.continuousAt.tendsto.comp hz1).sub
      (hu.continuous.continuousAt.tendsto.comp hz2)
    have h2 : Tendsto (fun j ↦ (K : ℝ) * dist z (γ (-t (φ (j + 1))))) atTop (𝓝 ((K : ℝ) * 0)) :=
      tendsto_const_nhds.mul (by simpa [dist_self] using (tendsto_const_nhds (x := z)).dist hz2)
    have h3 : Tendsto (fun j ↦ (K : ℝ) * dist z (γ (-t (φ j)))) atTop (𝓝 ((K : ℝ) * 0)) :=
      tendsto_const_nhds.mul (by simpa [dist_self] using (tendsto_const_nhds (x := z)).dist hz1)
    simpa only [Function.comp_apply, sub_self, mul_zero, add_zero] using (h1.add h2).add h3
  have hle_zero : peierlsBarrier I H z z ≤ 0 := by
    rw [peierlsBarrier_apply, Filter.liminf_eq]
    refine csSup_le ⟨-C, eventually_atTop.mpr ⟨1, fun r hr ↦ (abs_le.mp (hC r hr z z)).1⟩⟩
      fun b hb ↦ ge_of_tendsto hrhs_lim ?_
    filter_upwards [hΔ_top.eventually hb] with j hj
    have hle_t : -t (φ (j + 1)) ≤ -t (φ j) := by linarith [hΔ_ge1 j]
    have hcal := hγ.on_Icc hH_cont hH_conv hH_sup hu hle_t (neg_nonpos.mpr (hφ_nonneg j))
    have hsub_eq : -t (φ j) - -t (φ (j + 1)) = Δ j := by dsimp only [Δ]; ring
    have hmin_le := minimalAction_le_curveAction_of_le hL_cont hL_sup hle_t hcal.admissible
    have hcal_eq := hcal.action_eq; rw [hsub_eq] at hmin_le hcal_eq
    have hlip1 := ((hK (Δ j) (hΔ_ge1 j)).1 (γ (-t (φ j)))).dist_le_mul z (γ (-t (φ (j + 1))))
    have hlip2 := ((hK (Δ j) (hΔ_ge1 j)).2 z).dist_le_mul z (γ (-t (φ j)))
    rw [Real.dist_eq] at hlip1 hlip2; linarith [(abs_le.mp hlip1).2, (abs_le.mp hlip2).2]
  exact le_antisymm hle_zero (peierlsBarrier_self_nonneg hH_cont hH_conv hH_sup z)

/-- The projected Aubry set `projectedAubrySet I H` is nonempty. -/
theorem projectedAubrySet_nonempty [Nonempty M]
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    (projectedAubrySet I H).Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨u, hu⟩ := exists_isStationaryHJSolution_criticalValue hH_cont hH_sup
  obtain ⟨γ, -, hγ_back⟩ :=
    ((isStationaryHJSolution_iff_exists_isBackwardCalibratedCurve hH_cont hH_conv hH_sup).mp
      hu).2 x₀
  obtain ⟨z, -, φ, hφ_mono, hz⟩ := (isCompact_univ (X := M)).tendsto_subseq
    (x := fun n : ℕ ↦ γ (-(n : ℝ))) fun _ ↦ mem_univ _
  exact ⟨z, mem_projectedAubrySet_of_tendsto_isBackwardCalibratedCurve hH_cont hH_conv hH_sup
    hu.1 hγ_back (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop) hz⟩

/-- The projected Aubry set `projectedAubrySet I H` is closed in `M`. -/
theorem isClosed_projectedAubrySet
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    IsClosed (projectedAubrySet I H) := by
  obtain ⟨K₁, hK₁⟩ := peierlsBarrier_lipschitzWith_fst hH_cont hH_conv hH_sup
  obtain ⟨K₂, hK₂⟩ := peierlsBarrier_lipschitzWith_snd hH_cont hH_conv hH_sup
  have hdiag : LipschitzWith (K₁ + K₂) (fun x : M ↦ peierlsBarrier I H x x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have h1 := (hK₁ x).dist_le_mul x y; have h2 := (hK₂ y).dist_le_mul x y
      have htri := dist_triangle (peierlsBarrier I H x x) (peierlsBarrier I H y x)
        (peierlsBarrier I H y y)
      push_cast; rw [add_mul]; linarith
  rw [projectedAubrySet_def]; exact isClosed_eq hdiag.continuous continuous_const

/-- The projected Aubry set `projectedAubrySet I H` is compact in `M`. -/
theorem isCompact_projectedAubrySet
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H) :
    IsCompact (projectedAubrySet I H) :=
  (isClosed_projectedAubrySet hH_cont hH_conv hH_sup).isCompact

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
private lemma isCalibratedCurveOn_of_eqOn_Ici
    {L : TangentBundle I M → ℝ} {c : ℝ} {u : M → ℝ} {γ₁ γ₂ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hcal : IsCalibratedCurveOn I L c u γ₁ a b)
    (heq : ∀ s : ℝ, a ≤ s → γ₂ s = γ₁ s) :
    IsCalibratedCurveOn I L c u γ₂ a b := by
  have hAC : AbsolutelyContinuousOnInterval γ₂ a b :=
    hcal.admissible.1.congr fun s hs ↦ by rw [uIcc_of_le hab] at hs; exact (heq s hs.1).symm
  have hvel : ∀ s : ℝ, a < s → curveVelocityLift I γ₂ s = curveVelocityLift I γ₁ s :=
    fun s hs ↦ by
      have hev : γ₂ =ᶠ[𝓝 s] γ₁ :=
        Filter.eventually_of_mem (Ioi_mem_nhds hs) fun r hr ↦ heq r hr.le
      have h := (nhdsWithin_univ s ▸ hev).curveVelocityLiftWithin_eq (I := I) (heq s hs.le)
      simpa only [curveVelocityLiftWithin_univ] using h
  have hint : IntervalIntegrable (fun s ↦ L (curveVelocityLift I γ₂ s)) volume a b := by
    refine hcal.admissible.2.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
    filter_upwards with s hs; exact congrArg L (hvel s hs.1).symm
  have hact : curveAction I L γ₂ a b = curveAction I L γ₁ a b := by
    rw [curveAction_apply, curveAction_apply]; refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hab]; filter_upwards with s hs; exact congrArg L (hvel s hs.1)
  refine ⟨⟨hAC, hint⟩, ?_⟩; rw [heq b hab, heq a le_rfl, hact]; exact hcal.action_eq

/-- **Aubry uniqueness / comparison principle:** if `wSub ≤ wSup` on `projectedAubrySet I H`
for a stationary viscosity subsolution `wSub` and supersolution `wSup` at `criticalValue I H`,
then `wSub ≤ wSup` everywhere on `M`. -/
theorem le_of_le_on_projectedAubrySet
    {H : CotangentBundle I M → ℝ} (hH_cont : Continuous H)
    (hH_conv : IsFiberConvexHamiltonian I H) (hH_sup : IsFiberSuperlinearHamiltonian I H)
    {wSub wSup : M → ℝ} (hwSub : IsStationaryHJSubsolution I H (criticalValue I H) wSub)
    (hwSup : IsStationaryHJSupersolution I H (criticalValue I H) wSup)
    (hle : ∀ x ∈ projectedAubrySet I H, wSub x ≤ wSup x) :
    ∀ x : M, wSub x ≤ wSup x := by
  set c := criticalValue I H; set L := fenchelLagrangianBundle I H
  obtain ⟨hL_cont, hL_conv, hL_sup⟩ := fenchelLagrangianBundle_props hH_cont hH_sup
  by_contra hnot; push Not at hnot; obtain ⟨x_bad, hx_bad⟩ := hnot
  obtain ⟨x₀, -, hx₀_max⟩ := (isCompact_univ (X := M)).exists_isMaxOn
    ⟨x_bad, mem_univ x_bad⟩ (hwSub.continuous.sub hwSup.continuous).continuousOn
  let M₀ : ℝ := wSub x₀ - wSup x₀; let K₀ : Set M := {x : M | wSub x - M₀ = wSup x}
  have hK₀_closed : IsClosed K₀ :=
    isClosed_eq (hwSub.continuous.sub continuous_const) hwSup.continuous
  have hx₀_mem : x₀ ∈ K₀ := by change wSub x₀ - M₀ = wSup x₀; dsimp only [M₀]; ring
  have hstep : ∀ x ∈ K₀,
      ∃ (y : M) (σ : ℝ → M),
        y ∈ K₀ ∧ σ 0 = y ∧ σ 1 = x ∧ IsCalibratedCurveOn I L c wSub σ 0 1 := fun x hx ↦ by
    have hlo_le := manifoldLaxOleinik_add_le_of_isStationaryHJSupersolution
      hH_cont hH_conv hH_sup hwSup zero_le_one x
    obtain ⟨σ, hadm, hσ1, hmin⟩ :=
      exists_minimizer_manifoldLaxOleinik hL_conv hL_cont hL_sup one_pos hwSup.continuous x
    have hdom := hwSub.sub_le_curveAction_add hH_cont hH_conv hH_sup zero_le_one hadm
    have hmax_y : wSub (σ 0) - wSup (σ 0) ≤ M₀ := hx₀_max (mem_univ (σ 0))
    have hx_eq : wSub x - M₀ = wSup x := hx; rw [hσ1, sub_zero] at hdom
    exact ⟨σ 0, σ, by change wSub (σ 0) - M₀ = wSup (σ 0); linarith, rfl, hσ1, hadm,
      by rw [hσ1, sub_zero]; linarith⟩
  let nextPt : {x : M // x ∈ K₀} → {x : M // x ∈ K₀} := fun x ↦
    ⟨(hstep x.1 x.2).choose, (hstep x.1 x.2).choose_spec.choose_spec.1⟩
  let nextSeg : {x : M // x ∈ K₀} → ℝ → M := fun x ↦ (hstep x.1 x.2).choose_spec.choose
  let pt : ℕ → {x : M // x ∈ K₀} := Nat.rec ⟨x₀, hx₀_mem⟩ fun _ prev ↦ nextPt prev
  let γn : ℕ → ℝ → M := Nat.rec (fun _ ↦ x₀) fun k prev s ↦
    if s ≤ -(k : ℝ) then nextSeg (pt k) (s + ((k : ℝ) + 1)) else prev s
  have hγn_at : ∀ k : ℕ, γn k (-(k : ℝ)) = (pt k).1 := fun k ↦ by
    induction k with
    | zero => simp [γn, pt]
    | succ k _ =>
      change (if -((k + 1 : ℕ) : ℝ) ≤ -(k : ℝ) then
        nextSeg (pt k) (-((k + 1 : ℕ) : ℝ) + ((k : ℝ) + 1))
        else γn k (-((k + 1 : ℕ) : ℝ))) = (pt (k + 1)).1
      rw [ite_eq_left (by push_cast; linarith),
        show -((k + 1 : ℕ) : ℝ) + ((k : ℝ) + 1) = 0 by push_cast; ring]
      exact (hstep (pt k).1 (pt k).2).choose_spec.choose_spec.2.1
  have hγn_step_eq : ∀ (k : ℕ) (s : ℝ), -(k : ℝ) ≤ s → γn (k + 1) s = γn k s :=
    fun k s hs ↦ by
      change (if s ≤ -(k : ℝ) then nextSeg (pt k) (s + ((k : ℝ) + 1)) else γn k s) = γn k s
      rcases hs.eq_or_lt with rfl | hlt
      · rw [ite_eq_left le_rfl, show -(k : ℝ) + ((k : ℝ) + 1) = 1 by ring, hγn_at k]
        exact (hstep (pt k).1 (pt k).2).choose_spec.choose_spec.2.2.1
      · rw [ite_eq_right hlt.not_ge]
  have hγn_mono_eq :
      ∀ {k m : ℕ} {s : ℝ}, k ≤ m → -(k : ℝ) ≤ s → γn m s = γn k s :=
    fun {k m s} hkm hs ↦ by
      induction hkm with
      | refl => rfl
      | @step m' hm' ih =>
        exact (hγn_step_eq m' s (by linarith [(Nat.cast_le.mpr hm' : (k : ℝ) ≤ m')])).trans ih
  have hγn_cal : ∀ k : ℕ, IsCalibratedCurveOn I L c wSub (γn k) (-(k : ℝ)) 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hseg_cal : IsCalibratedCurveOn I L c wSub
          (fun s ↦ nextSeg (pt k) (s + ((k : ℝ) + 1))) (-((k + 1 : ℕ) : ℝ)) (-(k : ℝ)) :=
        IsCalibratedCurveOn.comp_add_right
          (a := -((k + 1 : ℕ) : ℝ)) (b := -(k : ℝ)) (τ := (k : ℝ) + 1)
          (by
            have hraw := (hstep (pt k).1 (pt k).2).choose_spec.choose_spec.2.2.2
            rwa [show -((k + 1 : ℕ) : ℝ) + ((k : ℝ) + 1) = 0 by push_cast; ring,
              show -(k : ℝ) + ((k : ℝ) + 1) = 1 by ring])
      have hjoin : nextSeg (pt k) (-(k : ℝ) + ((k : ℝ) + 1)) = γn k (-(k : ℝ)) := by
        rw [show -(k : ℝ) + ((k : ℝ) + 1) = 1 by ring, hγn_at k]
        exact (hstep (pt k).1 (pt k).2).choose_spec.choose_spec.2.2.1
      exact hseg_cal.piecewise (by push_cast; linarith) (by simp) ih hjoin
  let γ : ℝ → M := fun s ↦ γn (Nat.ceil (-s)) s
  have hγ_eq : ∀ (k : ℕ) (s : ℝ), -(k : ℝ) ≤ s → γ s = γn k s := fun k s hs ↦
    (hγn_mono_eq (Nat.ceil_le.mpr (by linarith)) (by linarith [Nat.le_ceil (-s)])).symm
  have hγ_back : IsBackwardCalibratedCurve I L c wSub γ := fun t ht ↦
    (isCalibratedCurveOn_of_eqOn_Ici (by simp) (hγn_cal (Nat.ceil t))
      (hγ_eq (Nat.ceil t))).mono hH_cont hH_conv hH_sup hwSub
        (by linarith [Nat.le_ceil t]) (neg_nonpos.mpr ht) le_rfl
  obtain ⟨z, -, φ, hφ_mono, hz⟩ :=
    (isCompact_univ (X := M)).tendsto_subseq (x := fun k : ℕ ↦ (pt k).1) fun _ ↦ mem_univ _
  have hz_γ : Tendsto (fun j ↦ γ (-(φ j : ℝ))) atTop (𝓝 z) := hz.congr fun j ↦ by
    dsimp only [Function.comp_apply]; rw [hγ_eq (φ j) (-(φ j : ℝ)) le_rfl, hγn_at (φ j)]
  have hz_aubry := mem_projectedAubrySet_of_tendsto_isBackwardCalibratedCurve hH_cont hH_conv hH_sup
    hwSub hγ_back (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop) hz_γ
  have hz_K₀ : z ∈ K₀ :=
    hK₀_closed.mem_of_tendsto hz (Eventually.of_forall fun j ↦ (pt (φ j)).2)
  have hle_z := hle z hz_aubry
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (sub_pos.mpr hx_bad) (hx₀_max (mem_univ x_bad))
  change wSub z - M₀ = wSup z at hz_K₀; linarith

end AubryUniqueness

end Dynamics

end
