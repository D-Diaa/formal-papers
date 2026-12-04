/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FrobeniusSystem.Integrability
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Global Real-Analytic Extension Across Convex Domains for Frobenius Systems

This module upgrades the local real-analytic Frobenius integrability theorem from
`PaperLib.Analysis.PDE.FrobeniusSystem.Integrability` to global real-analytic extension results
on arbitrary convex subsets $S \subseteq \mathbb{R}^n$, together with sharpness counterexamples.

## Main declarations

* `PDE.exists_analyticOnNhd_frobenius_of_raySolOn_convex`: any ray-differentiable solution of a
  compatible real-analytic Frobenius system on a convex set $S \subseteq \mathbb{R}^n$ extends to
  a jointly real-analytic classical solution on a connected open neighborhood $U \supseteq S$,
  uniquely determined on $S$ by its value at any basepoint $s_0 \in S$.
* `PDE.exists_analyticOnNhd_frobenius_of_radial_ode_convex`: if a compatible real-analytic
  Frobenius system admits finite radial ODE trajectories on $[0, 1]$ from $(s_0, x_0) \in \Omega$
  to every point of a convex set $S \ni s_0$, then those radial terminal values assemble into a
  real-analytic classical solution on a connected open neighborhood $U \supseteq S$.
* `PDE.frobenius_everywhere_incompatible` and
  `PDE.frobenius_pointwise_compatible_not_integrable`: sharpness counterexamples showing that
  everywhere-incompatible systems admit no local classical solutions on any nonempty open set,
  and that compatibility along a single solution sheet $\{x = 0\}$ does not yield local
  solvability off that sheet.
-/

public section

open Filter Metric Set Topology

namespace PDE

/-! ### 1. Global Real-Analytic Gluing of Ray Solutions on Convex Sets -/

section ConvexRayExtension

/-- If two open balls centered at points `s₁, s₂` of a convex set `S` overlap, their intersection
already contains a convex combination of `s₁` and `s₂` lying in `S`. -/
private lemma exists_mem_ball_inter_ball_inter_convex
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set F} (hS : Convex ℝ S) {s₁ s₂ : F} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hne : (Metric.ball s₁ δ₁ ∩ Metric.ball s₂ δ₂).Nonempty) :
    ∃ w ∈ S, w ∈ Metric.ball s₁ δ₁ ∧ w ∈ Metric.ball s₂ δ₂ := by
  obtain ⟨z, hz₁, hz₂⟩ := hne
  have hsum_pos : 0 < δ₁ + δ₂ := add_pos hδ₁ hδ₂
  have hdist : ‖s₂ - s₁‖ < δ₁ + δ₂ := by
    rw [← dist_eq_norm]
    calc dist s₂ s₁ ≤ dist s₂ z + dist z s₁ := dist_triangle s₂ z s₁
      _ = dist z s₁ + dist z s₂ := by rw [dist_comm s₂ z, add_comm]
      _ < δ₁ + δ₂ := add_lt_add (Metric.mem_ball.mp hz₁) (Metric.mem_ball.mp hz₂)
  let a : ℝ := δ₂ / (δ₁ + δ₂)
  let b : ℝ := δ₁ / (δ₁ + δ₂)
  have ha : 0 < a := div_pos hδ₂ hsum_pos
  have hb : 0 < b := div_pos hδ₁ hsum_pos
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← add_div, add_comm δ₂ δ₁, div_self hsum_pos.ne']
  let w : F := a • s₁ + b • s₂
  refine ⟨w, hS hs₁ hs₂ ha.le hb.le hab, ?_, ?_⟩
  · have hw₁ : w - s₁ = b • (s₂ - s₁) := by
      calc a • s₁ + b • s₂ - s₁ = a • s₁ + b • s₂ - (a + b) • s₁ := by rw [hab, one_smul]
        _ = b • (s₂ - s₁) := by rw [add_smul, smul_sub]; abel
    rw [Metric.mem_ball, dist_eq_norm, hw₁, norm_smul, Real.norm_of_nonneg hb.le]
    calc b * ‖s₂ - s₁‖ < b * (δ₁ + δ₂) := mul_lt_mul_of_pos_left hdist hb
      _ = δ₁ := div_mul_cancel₀ δ₁ hsum_pos.ne'
  · have hw₂ : w - s₂ = a • (s₁ - s₂) := by
      calc a • s₁ + b • s₂ - s₂ = a • s₁ + b • s₂ - (a + b) • s₂ := by rw [hab, one_smul]
        _ = a • (s₁ - s₂) := by rw [add_smul, smul_sub]; abel
    rw [Metric.mem_ball, dist_eq_norm, hw₂, norm_smul, Real.norm_of_nonneg ha.le, norm_sub_rev]
    calc a * ‖s₂ - s₁‖ < a * (δ₁ + δ₂) := mul_lt_mul_of_pos_left hdist ha
      _ = δ₂ := div_mul_cancel₀ δ₂ hsum_pos.ne'

/-- An indexed union of preconnected sets, each meeting a fixed nonempty preconnected subset `S`
contained in the union, is connected. -/
private lemma isConnected_iUnion_of_isPreconnected
    {α : Type*} [TopologicalSpace α] {S : Set α}
    (hSne : S.Nonempty) (hSpre : IsPreconnected S)
    {B : S → Set α} (hB_pre : ∀ p : S, IsPreconnected (B p)) (hB_mem : ∀ p : S, p.1 ∈ B p) :
    IsConnected (⋃ p : S, B p) := by
  let U : Set α := ⋃ p : S, B p
  have hSU : S ⊆ U := fun s hs ↦ Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hB_mem ⟨s, hs⟩⟩
  refine ⟨hSne.mono hSU, isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  intro V₁ V₂ hV₁ hV₂ hUV hdisj
  have hS_disj : S ∩ (V₁ ∩ V₂) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hSU hx.1, hx.2⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp hSpre V₁ V₂ hV₁ hV₂ (hSU.trans hUV) hS_disj with
    hSV₁ | hSV₂
  · refine Or.inl (Set.iUnion_subset fun p ↦ ?_)
    have hBp_disj : B p ∩ (V₁ ∩ V₂) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨Set.mem_iUnion.mpr ⟨p, hx.1⟩, hx.2⟩
    rcases isPreconnected_iff_subset_of_disjoint.mp (hB_pre p) V₁ V₂ hV₁ hV₂
        ((Set.subset_iUnion B p).trans hUV) hBp_disj with hBp₁ | hBp₂
    · exact hBp₁
    · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hBp_disj p.1
        ⟨hB_mem p, hSV₁ p.2, hBp₂ (hB_mem p)⟩)
  · refine Or.inr (Set.iUnion_subset fun p ↦ ?_)
    have hBp_disj : B p ∩ (V₁ ∩ V₂) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨Set.mem_iUnion.mpr ⟨p, hx.1⟩, hx.2⟩
    rcases isPreconnected_iff_subset_of_disjoint.mp (hB_pre p) V₁ V₂ hV₁ hV₂
        ((Set.subset_iUnion B p).trans hUV) hBp_disj with hBp₁ | hBp₂
    · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hBp_disj p.1
        ⟨hB_mem p, hBp₁ (hB_mem p), hSV₂ p.2⟩)
    · exact hBp₂

/-- **Global real-analytic extension of ray solutions across convex domains.** Let `Ω` be open,
let `V` be jointly real-analytic and Frobenius compatible on `Ω`, and let `S ⊆ (Fin n → ℝ)` be
convex. Every ray-differentiable solution `X` of `∂_{s_i} X = V_i(s, X)` on `S` extends to a
real-analytic classical solution `X_ext` on an open neighborhood `U ⊇ S` (which is connected
whenever `S` is nonempty), and any ray-differentiable solution on `S` agreeing with `X` at a
single point `s₀ ∈ S` agrees with `X_ext` throughout `S`. -/
theorem exists_analyticOnNhd_frobenius_of_raySolOn_convex
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {S : Set (Fin n → ℝ)} {X : (Fin n → ℝ) → E}
    (hΩ : IsOpen Ω) (hV : ∀ i : Fin n, AnalyticOnNhd ℝ (V i) Ω)
    (hcomp : IsFrobeniusCompatibleOn V Ω)
    (hS : Convex ℝ S) (hX : IsFrobeniusSystemRaySolOn Ω V X S) :
    ∃ U : Set (Fin n → ℝ), ∃ X_ext : (Fin n → ℝ) → E,
      IsOpen U ∧ S ⊆ U ∧ (S.Nonempty → IsConnected U) ∧
      AnalyticOnNhd ℝ X_ext U ∧
      IsFrobeniusSystemSolOn Ω V X_ext U ∧
      Set.EqOn X_ext X S ∧
      ∀ ⦃Y : (Fin n → ℝ) → E⦄ ⦃s₀ : Fin n → ℝ⦄,
        IsFrobeniusSystemRaySolOn Ω V Y S → s₀ ∈ S → Y s₀ = X s₀ → Set.EqOn Y X_ext S := by
  classical
  have hloc : ∀ p : S, ∃ δ > 0, ∃ X_loc : (Fin n → ℝ) → E,
      AnalyticOnNhd ℝ X_loc (Metric.ball p.1 δ) ∧
      IsFrobeniusSystemSolOn Ω V X_loc (Metric.ball p.1 δ) ∧ X_loc p.1 = X p.1 :=
    fun p ↦ exists_analyticAt_frobenius_local hΩ hV hcomp (hX.mem_domain p.2)
  let δ : S → ℝ := fun p ↦ Classical.choose (hloc p)
  have hδ_spec : ∀ p : S, 0 < δ p ∧ ∃ X_loc : (Fin n → ℝ) → E,
      AnalyticOnNhd ℝ X_loc (Metric.ball p.1 (δ p)) ∧
      IsFrobeniusSystemSolOn Ω V X_loc (Metric.ball p.1 (δ p)) ∧ X_loc p.1 = X p.1 :=
    fun p ↦ Classical.choose_spec (hloc p)
  have hδ_pos : ∀ p : S, 0 < δ p := fun p ↦ (hδ_spec p).1
  let X_loc : S → (Fin n → ℝ) → E := fun p ↦ Classical.choose (hδ_spec p).2
  have hX_loc_spec : ∀ p : S,
      AnalyticOnNhd ℝ (X_loc p) (Metric.ball p.1 (δ p)) ∧
      IsFrobeniusSystemSolOn Ω V (X_loc p) (Metric.ball p.1 (δ p)) ∧ X_loc p p.1 = X p.1 :=
    fun p ↦ Classical.choose_spec (hδ_spec p).2
  have hagree_S : ∀ p : S, Set.EqOn (X_loc p) X (Metric.ball p.1 (δ p) ∩ S) := fun p ↦ by
    have hmem_p : p.1 ∈ Metric.ball p.1 (δ p) ∩ S := ⟨Metric.mem_ball_self (hδ_pos p), p.2⟩
    exact eqOn_frobenius_raySolOn_of_starConvex hΩ hV
      (((convex_ball p.1 (δ p)).inter hS).starConvex hmem_p) hmem_p
      ((hX_loc_spec p).2.1.raySolOn_of_subset Set.inter_subset_left)
      (hX.mono Set.inter_subset_right) (hX_loc_spec p).2.2
  have hcompat : ∀ (p q : S) {z : Fin n → ℝ},
      z ∈ Metric.ball p.1 (δ p) → z ∈ Metric.ball q.1 (δ q) → X_loc p z = X_loc q z := by
    intro p q z hzp hzq
    obtain ⟨w, hwS, hwp, hwq⟩ := exists_mem_ball_inter_ball_inter_convex hS p.2 q.2
      (hδ_pos p) (hδ_pos q) ⟨z, hzp, hzq⟩
    have hconn : IsConnected (Metric.ball p.1 (δ p) ∩ Metric.ball q.1 (δ q)) :=
      ((convex_ball p.1 (δ p)).inter (convex_ball q.1 (δ q))).isConnected ⟨w, hwp, hwq⟩
    have hw_eq : X_loc p w = X_loc q w :=
      (hagree_S p ⟨hwp, hwS⟩).trans (hagree_S q ⟨hwq, hwS⟩).symm
    exact eqOn_frobenius_of_connected hΩ hV
      (Metric.isOpen_ball.inter Metric.isOpen_ball) hconn ⟨hwp, hwq⟩
      ((hX_loc_spec p).2.1.mono Set.inter_subset_left)
      ((hX_loc_spec q).2.1.mono Set.inter_subset_right) hw_eq ⟨hzp, hzq⟩
  let U : Set (Fin n → ℝ) := ⋃ p : S, Metric.ball p.1 (δ p)
  have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hSU : S ⊆ U := fun s hs ↦
    Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hδ_pos ⟨s, hs⟩)⟩
  let X_ext : (Fin n → ℝ) → E := fun z ↦
    if hz : z ∈ U then X_loc (Classical.choose (Set.mem_iUnion.mp hz)) z else X z
  have heq_ball : ∀ p : S, Set.EqOn X_ext (X_loc p) (Metric.ball p.1 (δ p)) := by
    intro p z hzp
    have hzU : z ∈ U := Set.mem_iUnion.mpr ⟨p, hzp⟩
    simp only [X_ext, hzU, ↓reduceDIte]
    exact hcompat (Classical.choose (Set.mem_iUnion.mp hzU)) p
      (Classical.choose_spec (Set.mem_iUnion.mp hzU)) hzp
  have hX_ext_an : AnalyticOnNhd ℝ X_ext U := by
    intro z hzU
    obtain ⟨p, hzp⟩ := Set.mem_iUnion.mp hzU
    exact ((hX_loc_spec p).1 z hzp).congr
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hzp) (heq_ball p).symm)
  have hX_ext_sol : IsFrobeniusSystemSolOn Ω V X_ext U := by
    rw [isFrobeniusSystemSolOn_def]
    intro z hzU
    obtain ⟨p, hzp⟩ := Set.mem_iUnion.mp hzU
    have hsol_p :=
      IsFrobeniusSystemSolOn.congr Metric.isOpen_ball (hX_loc_spec p).2.1 (heq_ball p)
    exact ⟨hsol_p.mem_domain hzp, hsol_p.hasFDerivAt hzp⟩
  have hX_ext_eq : Set.EqOn X_ext X S := fun s hs ↦ by
    let p : S := ⟨s, hs⟩
    exact (heq_ball p (Metric.mem_ball_self (hδ_pos p))).trans (hX_loc_spec p).2.2
  refine ⟨U, X_ext, hU_open, hSU, fun hSne ↦ ?_, hX_ext_an, hX_ext_sol, hX_ext_eq, ?_⟩
  · exact isConnected_iUnion_of_isPreconnected hSne hS.isPreconnected
      (fun p ↦ (convex_ball p.1 (δ p)).isPreconnected)
      (fun p ↦ Metric.mem_ball_self (hδ_pos p))
  · intro Y s₀ hY hs₀ hY0
    exact eqOn_frobenius_raySolOn_of_starConvex hΩ hV (hS.starConvex hs₀) hs₀ hY
      (hX_ext_sol.raySolOn_of_subset hSU) (hY0.trans (hX_ext_eq hs₀).symm)

end ConvexRayExtension

/-! ### 2. Global Real-Analytic Extension from Finite Radial ODE Trajectories -/

section RadialODEExtension

/-- The radial segment `t ↦ (1 - t) • s₀ + t • p` for `t ∈ [0, 1]` in any real vector space is
convex. -/
private lemma convex_raySegment {F : Type*} [AddCommGroup F] [Module ℝ F] (s₀ p : F) :
    Convex ℝ ((fun t : ℝ ↦ (1 - t) • s₀ + t • p) '' Set.Icc (0 : ℝ) 1) := by
  rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
  refine ⟨a * t₁ + b * t₂, (convex_Icc (0 : ℝ) 1) ht₁ ht₂ ha hb hab, ?_⟩
  dsimp only
  have h1 : 1 - (a * t₁ + b * t₂) = a * (1 - t₁) + b * (1 - t₂) := by linear_combination -hab
  rw [h1, add_smul, add_smul, mul_smul, mul_smul, mul_smul, mul_smul, smul_add, smul_add]
  abel

/-- Reparametrizing a radial ODE trajectory `y` along a nondegenerate ray segment `[s₀, p]`
(`p ≠ s₀`) produces a ray-differentiable Frobenius solution on the segment. -/
private lemma isRaySolOn_raySegment_of_ne
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {s₀ p : Fin n → ℝ} {y : ℝ → E} (hp_ne : p ≠ s₀)
    (hy_cont : ContinuousOn y (Set.Icc (0 : ℝ) 1))
    (hy_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • s₀ + t • p, y t) ∈ Ω)
    (hy_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt y
        (∑ i : Fin n, (p i - s₀ i) • V i ((1 - t) • s₀ + t • p, y t))
        (Set.Icc (0 : ℝ) 1) t) :
    ∃ W : (Fin n → ℝ) → E,
      IsFrobeniusSystemRaySolOn Ω V W
        ((fun t : ℝ ↦ (1 - t) • s₀ + t • p) '' Set.Icc (0 : ℝ) 1) ∧
      W s₀ = y 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hp_ne
  have hdiff_ne : p i₀ - s₀ i₀ ≠ 0 := sub_ne_zero.mpr hi₀
  let γ : ℝ → Fin n → ℝ := fun t ↦ (1 - t) • s₀ + t • p
  let seg : Set (Fin n → ℝ) := γ '' Set.Icc (0 : ℝ) 1
  let τ_map : (Fin n → ℝ) → ℝ := fun s ↦ (s i₀ - s₀ i₀) / (p i₀ - s₀ i₀)
  have hτ_left : ∀ t : ℝ, τ_map (γ t) = t := fun t ↦ by
    dsimp only [τ_map, γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hnum : (1 - t) * s₀ i₀ + t * p i₀ - s₀ i₀ = t * (p i₀ - s₀ i₀) := by ring
    rw [hnum, mul_div_cancel_right₀ t hdiff_ne]
  have hτ_cont : Continuous τ_map := by fun_prop
  have hτ_maps : Set.MapsTo τ_map seg (Set.Icc (0 : ℝ) 1) := by
    rintro _ ⟨t, ht, rfl⟩
    rwa [hτ_left]
  let W : (Fin n → ℝ) → E := fun s ↦ y (τ_map s)
  refine ⟨W, ?_, ?_⟩
  · rw [isFrobeniusSystemRaySolOn_def]
    refine ⟨hy_cont.comp hτ_cont.continuousOn hτ_maps, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      dsimp only [W]
      rw [hτ_left]
      exact hy_mem t ht
    · intro a b hseg t ht
      obtain ⟨t_a, hta, rfl⟩ : ∃ τ ∈ Set.Icc (0 : ℝ) 1, γ τ = a := by
        simpa [seg, γ] using hseg 0 ⟨le_rfl, zero_le_one⟩
      obtain ⟨t_b, htb, rfl⟩ : ∃ τ ∈ Set.Icc (0 : ℝ) 1, γ τ = b := by
        simpa [seg, γ] using hseg 1 ⟨zero_le_one, le_rfl⟩
      let α : ℝ → ℝ := fun τ ↦ (1 - τ) * t_a + τ * t_b
      have hα_maps : Set.MapsTo α (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
        fun τ hτ ↦ (convex_Icc (0 : ℝ) 1) hta htb (sub_nonneg.mpr hτ.2) hτ.1 (sub_add_cancel 1 τ)
      have hγ_α : ∀ τ : ℝ, (1 - τ) • γ t_a + τ • γ t_b = γ (α τ) := fun τ ↦ by
        ext i
        dsimp only [γ, α, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hα_deriv : HasDerivWithinAt α (t_b - t_a) (Set.Icc (0 : ℝ) 1) t := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) * t_a) (-t_a) t := by
          simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const t_a
        have h2 : HasDerivAt (fun τ : ℝ ↦ τ * t_b) t_b t := by
          simpa using (hasDerivAt_id t).mul_const t_b
        have hsum : HasDerivAt α (t_b - t_a) t := by
          simpa [α, sub_eq_add_neg, add_comm] using h1.fun_add h2
        exact hsum.hasDerivWithinAt
      have hcomp := (hy_deriv (α t) (hα_maps ht)).scomp t hα_deriv hα_maps
      have hfn_eq : (fun τ : ℝ ↦ W ((1 - τ) • γ t_a + τ • γ t_b)) = (y ∘ α) := by
        ext τ
        dsimp only [W, Function.comp_apply]
        rw [hγ_α τ, hτ_left]
      have hval_eq : (t_b - t_a) • ∑ i : Fin n,
          (p i - s₀ i) • V i (γ (α t), y (α t)) =
          ∑ i : Fin n, ((γ t_b) i - (γ t_a) i) •
            V i ((1 - t) • γ t_a + t • γ t_b, W ((1 - t) • γ t_a + t • γ t_b)) := by
        rw [Finset.smul_sum, hγ_α t]
        dsimp only [W]
        rw [hτ_left]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]
        congr 1
        dsimp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rwa [← hfn_eq, hval_eq] at hcomp
  · have hs₀_eq : s₀ = γ 0 := by simp [γ]
    dsimp only [W]
    rw [hs₀_eq, hτ_left 0]

/-- Around any ray segment `[s₀, p]` admitting a radial ODE trajectory, there exists an open
neighborhood `U_p` of the entire segment carrying a classical Frobenius solution initialized at
`(s₀, x₀)`. -/
private lemma exists_open_sol_around_raySegment
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {s₀ p : Fin n → ℝ} {x₀ : E} {y : ℝ → E}
    (hΩ : IsOpen Ω) (hV : ∀ i : Fin n, AnalyticOnNhd ℝ (V i) Ω)
    (hcomp : IsFrobeniusCompatibleOn V Ω) (hp₀ : (s₀, x₀) ∈ Ω)
    (hy_cont : ContinuousOn y (Set.Icc (0 : ℝ) 1)) (hy0 : y 0 = x₀)
    (hy_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • s₀ + t • p, y t) ∈ Ω)
    (hy_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt y
        (∑ i : Fin n, (p i - s₀ i) • V i ((1 - t) • s₀ + t • p, y t))
        (Set.Icc (0 : ℝ) 1) t) :
    ∃ U_p : Set (Fin n → ℝ), ∃ Z_p : (Fin n → ℝ) → E,
      IsOpen U_p ∧
      ((fun t : ℝ ↦ (1 - t) • s₀ + t • p) '' Set.Icc (0 : ℝ) 1) ⊆ U_p ∧
      IsFrobeniusSystemSolOn Ω V Z_p U_p ∧ Z_p s₀ = x₀ := by
  rcases eq_or_ne p s₀ with rfl | hp_ne
  · obtain ⟨δ, hδ, Z, _, hZ_sol, hZ0⟩ := exists_analyticAt_frobenius_local hΩ hV hcomp hp₀
    refine ⟨Metric.ball p δ, Z, Metric.isOpen_ball, ?_, hZ_sol, hZ0⟩
    rintro _ ⟨t, _, rfl⟩
    dsimp only
    have hseg_const : (1 - t) • p + t • p = p := by
      rw [sub_smul, one_smul, sub_add_cancel]
    rw [hseg_const]
    exact Metric.mem_ball_self hδ
  · obtain ⟨W, hW_ray, hW0⟩ := isRaySolOn_raySegment_of_ne hp_ne hy_cont hy_mem hy_deriv
    obtain ⟨U_p, Z_p, hUp_open, hseg_sub, _, _, hZp_sol, hZp_eq, _⟩ :=
      exists_analyticOnNhd_frobenius_of_raySolOn_convex hΩ hV hcomp
        (convex_raySegment s₀ p) hW_ray
    have hs₀_mem : s₀ ∈ (fun t : ℝ ↦ (1 - t) • s₀ + t • p) '' Set.Icc (0 : ℝ) 1 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    exact ⟨U_p, Z_p, hUp_open, hseg_sub, hZp_sol, (hZp_eq hs₀_mem).trans (hW0.trans hy0)⟩

/-- Any classical Frobenius solution on an open set containing the ray segment `[s₀, q]` agrees at
`q` with the terminal value `y 1` of any radial ODE trajectory initialized at `Z s₀`. -/
private lemma eq_radial_trajectory_of_solOn
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {U : Set (Fin n → ℝ)} {Z : (Fin n → ℝ) → E} {s₀ q : Fin n → ℝ} {y : ℝ → E}
    (hΩ : IsOpen Ω) (hV : ∀ i : Fin n, AnalyticOnNhd ℝ (V i) Ω)
    (hZ_sol : IsFrobeniusSystemSolOn Ω V Z U)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • s₀ + t • q ∈ U)
    (hy_cont : ContinuousOn y (Set.Icc (0 : ℝ) 1)) (hy0 : y 0 = Z s₀)
    (hy_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt y
        (∑ i : Fin n, (q i - s₀ i) • V i ((1 - t) • s₀ + t • q, y t))
        (Set.Icc (0 : ℝ) 1) t) :
    Z q = y 1 := by
  let γ : ℝ → Fin n → ℝ := fun t ↦ (1 - t) • s₀ + t • q
  have hγ_cont : Continuous γ := by fun_prop
  let U_t : Set (ℝ × E) := {w | (γ w.1, w.2) ∈ Ω}
  let G_t : ℝ × E → E := fun w ↦ ∑ i : Fin n, (q i - s₀ i) • V i (γ w.1, w.2)
  have hU_t : IsOpen U_t := hΩ.preimage ((hγ_cont.comp continuous_fst).prodMk continuous_snd)
  have hG_t : AnalyticOnNhd ℝ G_t U_t := fun w hw ↦ by
    dsimp only [G_t]
    refine Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
    have h1 : AnalyticAt ℝ (fun u : ℝ × E ↦ u.1) w := analyticAt_fst
    have h2 : AnalyticAt ℝ (fun u : ℝ × E ↦ u.2) w := analyticAt_snd
    have hmap : AnalyticAt ℝ (fun u : ℝ × E ↦ (γ u.1, u.2)) w :=
      (((analyticAt_const.sub h1).smul analyticAt_const).add (h1.smul analyticAt_const)).prod h2
    exact analyticAt_const.smul ((hV i _ hw).comp_of_eq hmap rfl)
  have hZ_ray := hZ_sol.raySolOn_of_subset Subset.rfl
  have heq := eqOn_Icc_of_hasDerivWithinAt_analyticOnNhd (a := 0) (b := 1) (t₀ := 0)
    ⟨le_rfl, zero_le_one⟩ hU_t hG_t
    (hZ_sol.continuousOn.comp hγ_cont.continuousOn hseg) hy_cont
    (fun t ht ↦ hZ_sol.mem_domain (hseg t ht)) (by simp [γ, hy0])
    (fun t ht ↦ hZ_ray.hasDerivWithinAt hseg ht) hy_deriv
  simpa [γ] using heq ⟨zero_le_one, le_rfl⟩

/-- **Global real-analytic extension from radial ODE trajectories across convex domains.** Let `Ω`
be open, let `V` be jointly real-analytic and Frobenius compatible on `Ω`, and let
`S ⊆ (Fin n → ℝ)` be convex with `s₀ ∈ S` and `(s₀, x₀) ∈ Ω`. If along every ray from `s₀` to
`s ∈ S` the radial ODE admits a continuous trajectory `y : [0, 1] → E` in `Ω` starting at `x₀`,
then there exist a connected open neighborhood `U ⊇ S` and a real-analytic classical Frobenius
solution `X` on `U` satisfying `X s₀ = x₀` and `X s = y 1` for every radial trajectory `y`. -/
theorem exists_analyticOnNhd_frobenius_of_radial_ode_convex
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set ((Fin n → ℝ) × E)} {V : Fin n → (Fin n → ℝ) × E → E}
    {S : Set (Fin n → ℝ)} {s₀ : Fin n → ℝ} {x₀ : E}
    (hΩ : IsOpen Ω) (hV : ∀ i : Fin n, AnalyticOnNhd ℝ (V i) Ω)
    (hcomp : IsFrobeniusCompatibleOn V Ω)
    (hS : Convex ℝ S) (hs₀ : s₀ ∈ S) (hp₀ : (s₀, x₀) ∈ Ω)
    (hrad : ∀ s ∈ S, ∃ y : ℝ → E,
      ContinuousOn y (Set.Icc (0 : ℝ) 1) ∧ y 0 = x₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • s₀ + t • s, y t) ∈ Ω) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt y
          (∑ i : Fin n, (s i - s₀ i) • V i ((1 - t) • s₀ + t • s, y t))
          (Set.Icc (0 : ℝ) 1) t)) :
    ∃ U : Set (Fin n → ℝ), ∃ X : (Fin n → ℝ) → E,
      IsOpen U ∧ S ⊆ U ∧ IsConnected U ∧
      AnalyticOnNhd ℝ X U ∧
      IsFrobeniusSystemSolOn Ω V X U ∧
      X s₀ = x₀ ∧
      ∀ ⦃s : Fin n → ℝ⦄ ⦃y : ℝ → E⦄, s ∈ S →
        ContinuousOn y (Set.Icc (0 : ℝ) 1) → y 0 = x₀ →
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt y
            (∑ i : Fin n, (s i - s₀ i) • V i ((1 - t) • s₀ + t • s, y t))
            (Set.Icc (0 : ℝ) 1) t) →
        X s = y 1 := by
  classical
  let y_rad : ∀ s ∈ S, ℝ → E := fun s hs ↦ Classical.choose (hrad s hs)
  have hy_spec : ∀ (s : Fin n → ℝ) (hs : s ∈ S),
      ContinuousOn (y_rad s hs) (Set.Icc (0 : ℝ) 1) ∧ y_rad s hs 0 = x₀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • s₀ + t • s, y_rad s hs t) ∈ Ω) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (y_rad s hs)
          (∑ i : Fin n, (s i - s₀ i) • V i ((1 - t) • s₀ + t • s, y_rad s hs t))
          (Set.Icc (0 : ℝ) 1) t) :=
    fun s hs ↦ Classical.choose_spec (hrad s hs)
  let X₀ : (Fin n → ℝ) → E := fun s ↦ if hs : s ∈ S then y_rad s hs 1 else x₀
  have hloc_agree : ∀ p ∈ S, ∃ r_p > 0, ∃ Z_p : (Fin n → ℝ) → E,
      IsFrobeniusSystemSolOn Ω V Z_p (Metric.ball p r_p) ∧
      Set.EqOn X₀ Z_p (Metric.ball p r_p ∩ S) := by
    intro p hp
    obtain ⟨hy_c, hy_0, hy_m, hy_d⟩ := hy_spec p hp
    obtain ⟨U_p, Z_p, hUp_open, hseg_sub, hZp_sol, hZp0⟩ :=
      exists_open_sol_around_raySegment hΩ hV hcomp hp₀ hy_c hy_0 hy_m hy_d
    have hseg_comp : IsCompact ((fun t : ℝ ↦ (1 - t) • s₀ + t • p) '' Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.image (by fun_prop)
    obtain ⟨r_p, hr_p, hthick⟩ := hseg_comp.exists_thickening_subset_open hUp_open hseg_sub
    have hray_in : ∀ {q : Fin n → ℝ}, q ∈ Metric.ball p r_p →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • s₀ + t • q ∈ U_p := by
      intro q hq t ht
      refine hthick (Metric.mem_thickening_iff.mpr ⟨(1 - t) • s₀ + t • p, ⟨t, ht, rfl⟩, ?_⟩)
      have hdiff : ((1 - t) • s₀ + t • q) - ((1 - t) • s₀ + t • p) = t • (q - p) := by
        ext i; simp [smul_eq_mul]; ring
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hq)
    have hball_sub : Metric.ball p r_p ⊆ U_p := fun q hq ↦ by
      simpa using hray_in hq 1 ⟨zero_le_one, le_rfl⟩
    refine ⟨r_p, hr_p, Z_p, hZp_sol.mono hball_sub, fun q hq ↦ ?_⟩
    have hqS : q ∈ S := hq.2
    simp only [X₀, hqS, ↓reduceDIte]
    obtain ⟨hq_c, hq_0, _, hq_d⟩ := hy_spec q hqS
    exact (eq_radial_trajectory_of_solOn hΩ hV hZp_sol (hray_in hq.1)
      hq_c (hq_0.trans hZp0.symm) hq_d).symm
  have hX₀_ray : IsFrobeniusSystemRaySolOn Ω V X₀ S := by
    refine isFrobeniusSystemRaySolOn_of_hasFDerivWithinAt (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · obtain ⟨r_p, hr_p, Z_p, hZp_sol, hZp_eq⟩ := hloc_agree p hp
      rw [hZp_eq ⟨Metric.mem_ball_self hr_p, hp⟩]
      exact hZp_sol.mem_domain (Metric.mem_ball_self hr_p)
    · obtain ⟨r_p, hr_p, Z_p, hZp_sol, hZp_eq⟩ := hloc_agree p hp
      have hp_mem : p ∈ Metric.ball p r_p ∩ S := ⟨Metric.mem_ball_self hr_p, hp⟩
      have hev : X₀ =ᶠ[𝓝[S] p] Z_p :=
        Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin S (Metric.ball_mem_nhds p hr_p))
          fun q hq ↦ hZp_eq ⟨hq.2, hq.1⟩
      rw [hZp_eq hp_mem]
      exact (hZp_sol.hasFDerivAt hp_mem.1).hasFDerivWithinAt.congr_of_eventuallyEq hev
        (hZp_eq hp_mem)
  obtain ⟨U, X, hU_open, hSU, hU_conn, hX_an, hX_sol, hX_eq, _⟩ :=
    exists_analyticOnNhd_frobenius_of_raySolOn_convex hΩ hV hcomp hS hX₀_ray
  have hXs₀ : X s₀ = x₀ := by
    obtain ⟨hy_c, hy_0, _, hy_d⟩ := hy_spec s₀ hs₀
    have hX₀_s₀ : X₀ s₀ = y_rad s₀ hs₀ 1 := by simp only [X₀, hs₀, ↓reduceDIte]
    have hy_const : y_rad s₀ hs₀ 1 = x₀ :=
      (eqOn_Icc_of_hasDerivWithinAt_analyticOnNhd (U := {w : ℝ × E | (s₀, w.2) ∈ Ω})
        (G := fun _ ↦ 0) (a := 0) (b := 1) (t₀ := 0) ⟨le_rfl, zero_le_one⟩
        (hΩ.preimage (continuous_const.prodMk continuous_snd))
        (fun _ _ ↦ analyticAt_const)
        continuousOn_const hy_c (fun _ _ ↦ hp₀) hy_0.symm
        (fun t _ ↦ hasDerivWithinAt_const t (Set.Icc 0 1) x₀)
        (fun t ht ↦ by
          have h := hy_d t ht
          have hzero : (∑ i : Fin n, (s₀ i - s₀ i) •
              V i ((1 - t) • s₀ + t • s₀, y_rad s₀ hs₀ t)) = 0 := by simp
          rwa [hzero] at h)
        ⟨zero_le_one, le_rfl⟩).symm
    rw [hX_eq hs₀, hX₀_s₀, hy_const]
  refine ⟨U, X, hU_open, hSU, hU_conn ⟨s₀, hs₀⟩, hX_an, hX_sol, hXs₀, ?_⟩
  intro s y hs hy_c hy_0 hy_d
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • s₀ + t • s ∈ U := fun t ht ↦
    hSU (hS hs₀ hs (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
  exact eq_radial_trajectory_of_solOn hΩ hV hX_sol hseg hy_c (hy_0.trans hXs₀.symm) hy_d

end RadialODEExtension

/-! ### 3. Sharpness Counterexamples -/

section Counterexamples

/-- Horizontal constancy and vertical derivative comparison for any classical solution of a 2D
system with vanishing first component `V 0 = 0` on an open ball `Metric.ball s₀ δ`. -/
private lemma snd_eq_of_fst_zero_solOn
    {V : Fin 2 → (Fin 2 → ℝ) × ℝ → ℝ} {X : (Fin 2 → ℝ) → ℝ}
    {s₀ : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hV0 : ∀ p, V 0 p = 0)
    (hsol : IsFrobeniusSystemSolOn Set.univ V X (Metric.ball s₀ δ)) :
    V 1 (s₀ + ![δ / 2, 0], X s₀) = V 1 (s₀, X s₀) := by
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hε_lt : ε < δ := half_lt_self hδ
  have hmem_ball : ∀ {t u : ℝ}, |t| ≤ ε → |u| < ε → s₀ + ![t, u] ∈ Metric.ball s₀ δ := by
    intro t u ht hu
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hδ]
    intro i
    fin_cases i
    · simpa [Real.norm_eq_abs] using ht.trans_lt hε_lt
    · simpa [Real.norm_eq_abs] using hu.trans hε_lt
  have hhoriz_eq : ∀ u ∈ Metric.ball (0 : ℝ) ε, X (s₀ + ![ε, u]) = X (s₀ + ![0, u]) := by
    intro u hu
    have hu_abs : |u| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hu
    let w : ℝ → ℝ := fun τ ↦ X (s₀ + ![τ, u]) - X (s₀ + ![0, u])
    have hw_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) ε, HasDerivAt w 0 τ := by
      intro τ hτ
      have hτ_abs : |τ| ≤ ε := by rw [abs_of_nonneg hτ.1]; exact hτ.2
      have hmem : s₀ + ![τ, u] ∈ Metric.ball s₀ δ := hmem_ball hτ_abs hu_abs
      have hline_eq : (fun r : ℝ ↦ s₀ + ![r, u]) =
          fun r : ℝ ↦ (s₀ + ![0, u]) + r • (![1, 0] : Fin 2 → ℝ) := by
        funext r
        refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
          simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            smul_eq_mul] <;> ring
      have hline : HasDerivAt (fun r : ℝ ↦ s₀ + ![r, u]) ![1, 0] τ := by
        rw [hline_eq]
        simpa using ((hasDerivAt_id τ).smul_const (![1, 0] : Fin 2 → ℝ)).const_add (s₀ + ![0, u])
      have hcomp := (hsol.hasFDerivAt hmem).comp_hasDerivAt τ hline
      have hzero : frobeniusDerivCLM V (s₀ + ![τ, u]) (X (s₀ + ![τ, u])) ![1, 0] = 0 := by
        simp [frobeniusDerivCLM_apply, Fin.sum_univ_two, hV0]
      rw [hzero] at hcomp
      simpa [w] using hcomp.sub_const (X (s₀ + ![0, u]))
    have hw0 := eq_zero_of_hasDerivAt_linear_Icc (A := fun _ ↦ 0) hε.le le_rfl
      (fun τ hτ ↦ (hw_deriv τ hτ).continuousAt.continuousWithinAt) (by simp [w])
      (fun _ _ ↦ by simp) (fun τ hτ ↦ by simpa using hw_deriv τ hτ) ε ⟨hε.le, le_rfl⟩
    exact sub_eq_zero.mp hw0
  have hvert_deriv : ∀ t : ℝ, |t| ≤ ε →
      HasDerivAt (fun u : ℝ ↦ X (s₀ + ![t, u])) (V 1 (s₀ + ![t, 0], X (s₀ + ![t, 0]))) 0 := by
    intro t ht
    have hmem : s₀ + ![t, 0] ∈ Metric.ball s₀ δ := hmem_ball ht (by simpa using hε)
    have hline_eq : (fun u : ℝ ↦ s₀ + ![t, u]) =
        fun u : ℝ ↦ (s₀ + ![t, 0]) + u • (![0, 1] : Fin 2 → ℝ) := by
      funext u
      refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
        simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul] <;> ring
    have hline : HasDerivAt (fun u : ℝ ↦ s₀ + ![t, u]) ![0, 1] 0 := by
      rw [hline_eq]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (![0, 1] : Fin 2 → ℝ)).const_add
        (s₀ + ![t, 0])
    have hcomp := (hsol.hasFDerivAt hmem).comp_hasDerivAt 0 hline
    have hval : frobeniusDerivCLM V (s₀ + ![t, 0]) (X (s₀ + ![t, 0])) ![0, 1] =
        V 1 (s₀ + ![t, 0], X (s₀ + ![t, 0])) := by
      simp [frobeniusDerivCLM_apply, Fin.sum_univ_two]
    rwa [hval] at hcomp
  have hd_left := hvert_deriv ε (by rw [abs_of_pos hε])
  have hd_right := hvert_deriv 0 (by simp [hε.le])
  have hev : (fun u : ℝ ↦ X (s₀ + ![ε, u])) =ᶠ[𝓝 (0 : ℝ)] (fun u : ℝ ↦ X (s₀ + ![0, u])) :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 hε) hhoriz_eq
  have heq_deriv := (hd_left.congr_of_eventuallyEq hev.symm).unique hd_right
  have hs₀_zero : s₀ + ![0, 0] = s₀ := by
    ext i; fin_cases i <;> simp
  have hX_eps : X (s₀ + ![ε, 0]) = X s₀ := by
    have h0 := hhoriz_eq 0 (Metric.mem_ball_self hε)
    rwa [hs₀_zero] at h0
  rw [hs₀_zero, hX_eps] at heq_deriv
  exact heq_deriv

/-- The real-analytic system `V₀(s, x) = 0`, `V₁(s, x) = s₀` on `(Fin 2 → ℝ) × ℝ` fails
`IsFrobeniusCompatibleAt` at every point and admits no classical solution on any nonempty open
subset `U ⊆ (Fin 2 → ℝ)`. -/
theorem frobenius_everywhere_incompatible :
    let V : Fin 2 → (Fin 2 → ℝ) × ℝ → ℝ := ![fun _ ↦ 0, fun p ↦ p.1 0]
    (∀ i : Fin 2, AnalyticOnNhd ℝ (V i) Set.univ) ∧
    (∀ p : (Fin 2 → ℝ) × ℝ, ¬ IsFrobeniusCompatibleAt V p) ∧
    ∀ ⦃U : Set (Fin 2 → ℝ)⦄ ⦃X : (Fin 2 → ℝ) → ℝ⦄,
      IsOpen U → U.Nonempty → ¬ IsFrobeniusSystemSolOn Set.univ V X U := by
  intro V
  refine ⟨?_, ?_, ?_⟩
  · intro i p _
    fin_cases i
    · exact analyticAt_const
    · exact ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).analyticAt p.1).comp analyticAt_fst
  · rintro ⟨s, x⟩ hcomp
    rw [isFrobeniusCompatibleAt_def] at hcomp
    have h10 := hcomp 1 0
    have hs1 : fderiv ℝ (fun σ : Fin 2 → ℝ ↦ σ 0) s =
        ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt (x := s)).fderiv
    simp [V, hs1, fderiv_const_apply] at h10
  · rintro U X hU ⟨s₀, hs₀⟩ hsol
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU s₀ hs₀
    have heq := snd_eq_of_fst_zero_solOn hδ (fun _ ↦ rfl) (hsol.mono hball)
    dsimp only [V] at heq
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply] at heq
    linarith

/-- The real-analytic system `V₀(s, x) = 0`, `V₁(s, x) = s₀ * x` on `(Fin 2 → ℝ) × ℝ` is Frobenius
compatible precisely along the hyperplane `{p | p.2 = 0}` and admits the global zero solution
`X = 0`, yet fails `IsFrobeniusCompatibleOn` on `Set.univ` and admits no local classical solution
through `(0, 1)`. -/
theorem frobenius_pointwise_compatible_not_integrable :
    let V : Fin 2 → (Fin 2 → ℝ) × ℝ → ℝ := ![fun _ ↦ 0, fun p ↦ p.1 0 * p.2]
    (∀ i : Fin 2, AnalyticOnNhd ℝ (V i) Set.univ) ∧
    (∀ p : (Fin 2 → ℝ) × ℝ, IsFrobeniusCompatibleAt V p ↔ p.2 = 0) ∧
    IsFrobeniusSystemSolOn Set.univ V (fun _ ↦ 0) Set.univ ∧
    ¬ IsFrobeniusCompatibleOn V Set.univ ∧
    ∀ ⦃U : Set (Fin 2 → ℝ)⦄ ⦃X : (Fin 2 → ℝ) → ℝ⦄,
      IsOpen U → (0 : Fin 2 → ℝ) ∈ U → X 0 = 1 → ¬ IsFrobeniusSystemSolOn Set.univ V X U := by
  intro V
  have hV_an : ∀ i : Fin 2, AnalyticOnNhd ℝ (V i) Set.univ := by
    intro i p _
    fin_cases i
    · exact analyticAt_const
    · exact (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).analyticAt p.1).comp
        analyticAt_fst).mul analyticAt_snd
  have hcomp_iff : ∀ p : (Fin 2 → ℝ) × ℝ, IsFrobeniusCompatibleAt V p ↔ p.2 = 0 := by
    rintro ⟨s, x⟩
    rw [isFrobeniusCompatibleAt_def]
    have hs1 : fderiv ℝ (fun σ : Fin 2 → ℝ ↦ σ 0 * x) s =
        x • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) := by
      have hd : HasFDerivAt (fun σ : Fin 2 → ℝ ↦ σ 0 * x)
          (x • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) s := by
        simpa [mul_comm] using
          ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).hasFDerivAt (x := s)).mul_const x
      exact hd.fderiv
    have hx1 : fderiv ℝ (fun y : ℝ ↦ s 0 * y) x = (s 0) • ContinuousLinearMap.id ℝ ℝ := by
      simpa using ((hasFDerivAt_id x).const_mul (s 0)).fderiv
    refine ⟨fun h ↦ ?_, fun hx i j ↦ ?_⟩
    · have h10 := h 1 0
      simpa [V, hs1, hx1, fderiv_const_apply] using h10
    · subst hx
      fin_cases i <;> fin_cases j <;> simp [V, fderiv_const_apply]
  have hzero_sol : IsFrobeniusSystemSolOn Set.univ V (fun _ ↦ 0) Set.univ := by
    rw [isFrobeniusSystemSolOn_def]
    intro s _
    refine ⟨trivial, ?_⟩
    have hclm : frobeniusDerivCLM V s 0 = 0 := by
      ext h
      simp [frobeniusDerivCLM_apply, Fin.sum_univ_two, V]
    rw [hclm]
    exact hasFDerivAt_const (0 : ℝ) s
  have hnot_comp : ¬ IsFrobeniusCompatibleOn V Set.univ := by
    rw [isFrobeniusCompatibleOn_def]
    intro hall
    have h01 := (hcomp_iff (0, 1)).mp (hall (0, 1) trivial)
    norm_num at h01
  refine ⟨hV_an, hcomp_iff, hzero_sol, hnot_comp, ?_⟩
  intro U X hU h0U hX0 hsol
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
  have heq := snd_eq_of_fst_zero_solOn hδ (fun _ ↦ rfl) (hsol.mono hball)
  dsimp only [V] at heq
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_add, hX0, mul_one, Pi.zero_apply]
    at heq
  linarith

end Counterexamples

end PDE
