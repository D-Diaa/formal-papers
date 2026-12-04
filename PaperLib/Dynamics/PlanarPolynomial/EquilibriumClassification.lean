/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.PlanarPolynomial.LinearClassification
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import PaperLib.Analysis.ODE.PeanoDissipative

/-!
# Planar Equilibrium Classification, Lyapunov Stability, and Matrix Normal-Form Primitives

Qualitative phase-portrait predicates for planar equilibria, strict Lyapunov asymptotic stability
and repelling criteria, $2 \times 2$ Jacobian matrix equilibrium predicates, and diagonal/ODE
normal-form building blocks for planar singular-point classification.

## Main declarations

- `PaperLib.Dynamics.IsSaddlePortraitAt`, `PaperLib.Dynamics.IsAttractingNodePortraitAt`,
  `PaperLib.Dynamics.IsRepellingNodePortraitAt`, `PaperLib.Dynamics.IsAttractingFocusPortraitAt`,
  `PaperLib.Dynamics.IsRepellingFocusPortraitAt`, `PaperLib.Dynamics.IsCuspAt`,
  `PaperLib.Dynamics.IsSaddleNodeAt`, `PaperLib.Dynamics.HasOneHyperbolicOneEllipticSectorAt`,
  `PaperLib.Dynamics.IsLocallyAsymptoticallyStableAt`, `PaperLib.Dynamics.IsLocallyRepellingAt`:
  qualitative phase-portrait and stability predicates.
- `PaperLib.Dynamics.isLocallyAsymptoticallyStableAt_of_lyapunov`,
  `PaperLib.Dynamics.isLocallyRepellingAt_of_lyapunov`: strict Lyapunov function criteria for local
  asymptotic stability and repelling equilibria.
- `PaperLib.Dynamics.planarDerivMatrix`, `PaperLib.Dynamics.IsHyperbolicSaddleAt`,
  `PaperLib.Dynamics.IsAttractingNodeAt`, `PaperLib.Dynamics.IsRepellingNodeAt`,
  `PaperLib.Dynamics.IsAttractingFocusAt`, `PaperLib.Dynamics.IsRepellingFocusAt`,
  `PaperLib.Dynamics.IsLinearCenterAt`: $2 \times 2$ Jacobian matrix and analytic equilibrium
  predicates.
- `PaperLib.Dynamics.matToPlanarCLM`, `PaperLib.Dynamics.fderiv_eq_matToPlanarCLM`,
  `PaperLib.Dynamics.charpoly_roots_re_ne_zero_of_det_trace`,
  `PaperLib.Dynamics.linearEquivOfDetNeZero`, `PaperLib.Dynamics.linearConj_symm_of_matrix_eq`,
  `PaperLib.Dynamics.exists_diag_matrix_conj`, `PaperLib.Dynamics.linear_ode_const_or_ne_zero`,
  `PaperLib.Dynamics.diag_saddle_equiv_stdSaddle`,
  `PaperLib.Dynamics.diag_attractingNode_equiv_stdAttractingNode`: $2 \times 2$ normal-form and
  topological-conjugacy primitives.
-/

public section

open Dynamics Filter Metric NormedSpace Set Topology
open scoped NNReal

namespace PaperLib.Dynamics

/-! ### 1. Qualitative phase-portrait and stability predicates -/

/-- A planar vector field `V` has a topological saddle portrait at `x₀` if it is locally
topologically equivalent at `x₀` to `stdSaddleField` at `0`. -/
@[expose] def IsSaddlePortraitAt (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Prop :=
  LocallyTopologicallyEquivalentAt V x₀ stdSaddleField 0

theorem isSaddlePortraitAt_iff (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    IsSaddlePortraitAt V x₀ ↔ LocallyTopologicallyEquivalentAt V x₀ stdSaddleField 0 :=
  Iff.rfl

/-- A planar vector field `V` has an attracting topological node portrait at `x₀` if it is locally
topologically equivalent at `x₀` to `stdAttractingNodeField` at `0`. -/
@[expose] def IsAttractingNodePortraitAt (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Prop :=
  LocallyTopologicallyEquivalentAt V x₀ stdAttractingNodeField 0

theorem isAttractingNodePortraitAt_iff (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    IsAttractingNodePortraitAt V x₀ ↔
      LocallyTopologicallyEquivalentAt V x₀ stdAttractingNodeField 0 :=
  Iff.rfl

/-- A planar vector field `V` has a repelling topological node portrait at `x₀` if it is locally
topologically equivalent at `x₀` to `stdRepellingNodeField` at `0`. -/
@[expose] def IsRepellingNodePortraitAt (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Prop :=
  LocallyTopologicallyEquivalentAt V x₀ stdRepellingNodeField 0

theorem isRepellingNodePortraitAt_iff (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    IsRepellingNodePortraitAt V x₀ ↔
      LocallyTopologicallyEquivalentAt V x₀ stdRepellingNodeField 0 :=
  Iff.rfl

/-- A planar vector field `V` has an attracting topological focus portrait at `x₀` if it is locally
topologically equivalent at `x₀` to `stdAttractingFocusField` at `0`. -/
@[expose] def IsAttractingFocusPortraitAt (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Prop :=
  LocallyTopologicallyEquivalentAt V x₀ stdAttractingFocusField 0

theorem isAttractingFocusPortraitAt_iff (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    IsAttractingFocusPortraitAt V x₀ ↔
      LocallyTopologicallyEquivalentAt V x₀ stdAttractingFocusField 0 :=
  Iff.rfl

/-- A planar vector field `V` has a repelling topological focus portrait at `x₀` if it is locally
topologically equivalent at `x₀` to `stdRepellingFocusField` at `0`. -/
@[expose] def IsRepellingFocusPortraitAt (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Prop :=
  LocallyTopologicallyEquivalentAt V x₀ stdRepellingFocusField 0

theorem isRepellingFocusPortraitAt_iff (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    IsRepellingFocusPortraitAt V x₀ ↔
      LocallyTopologicallyEquivalentAt V x₀ stdRepellingFocusField 0 :=
  Iff.rfl

/-- A planar vector field `V` has a nilpotent cusp at `x₀` if it is locally topologically
equivalent at `x₀` to `stdCuspField` at `0`. -/
@[expose] def IsCuspAt (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Prop :=
  LocallyTopologicallyEquivalentAt V x₀ stdCuspField 0

theorem isCuspAt_iff (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    IsCuspAt V x₀ ↔ LocallyTopologicallyEquivalentAt V x₀ stdCuspField 0 :=
  Iff.rfl

/-- A planar vector field `V` has a saddle-node at `x₀` if it is locally topologically
equivalent at `x₀` to `stdSaddleNodeField` at `0`. -/
@[expose] def IsSaddleNodeAt (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Prop :=
  LocallyTopologicallyEquivalentAt V x₀ stdSaddleNodeField 0

theorem isSaddleNodeAt_iff (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    IsSaddleNodeAt V x₀ ↔ LocallyTopologicallyEquivalentAt V x₀ stdSaddleNodeField 0 :=
  Iff.rfl

/-- A planar vector field `V` has one hyperbolic and one elliptic sector at `x₀` if it is locally
topologically equivalent at `x₀` to `stdHyperbolicEllipticField` at `0`. -/
@[expose] def HasOneHyperbolicOneEllipticSectorAt (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Prop :=
  LocallyTopologicallyEquivalentAt V x₀ stdHyperbolicEllipticField 0

theorem hasOneHyperbolicOneEllipticSectorAt_iff (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    HasOneHyperbolicOneEllipticSectorAt V x₀ ↔
      LocallyTopologicallyEquivalentAt V x₀ stdHyperbolicEllipticField 0 :=
  Iff.rfl

/-- An equilibrium `x₀` of a planar vector field `V` is locally asymptotically stable if it is
Lyapunov stable over all finite-time forward integral curves on `[0, T]`, admits forward integral
curves on `[0, ∞)` from every point in a neighborhood of `x₀`, and all such global forward integral
curves converge to `x₀`. -/
@[expose] def IsLocallyAsymptoticallyStableAt (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Prop :=
  V x₀ = 0 ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x ∈ Metric.ball x₀ δ, ∀ T ≥ 0, ∀ γ : ℝ → ℝ × ℝ,
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt γ (V (γ t)) (Icc 0 T) t) → γ 0 = x →
        ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ Metric.ball x₀ ε) ∧
    (∃ δ₀ > 0, ∀ x ∈ Metric.ball x₀ δ₀,
      (∃ γ : ℝ → ℝ × ℝ, γ 0 = x ∧ ∀ t ≥ 0, HasDerivWithinAt γ (V (γ t)) (Ici 0) t) ∧
      (∀ γ : ℝ → ℝ × ℝ, (∀ t ≥ 0, HasDerivWithinAt γ (V (γ t)) (Ici 0) t) → γ 0 = x →
        Tendsto γ atTop (𝓝 x₀)))

/-- An equilibrium `x₀` of a planar vector field `V` is locally repelling if it is locally
asymptotically stable for the time-reversed vector field `-V`. -/
@[expose] def IsLocallyRepellingAt (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Prop :=
  IsLocallyAsymptoticallyStableAt (fun x ↦ -V x) x₀

theorem isLocallyRepellingAt_iff (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    IsLocallyRepellingAt V x₀ ↔ IsLocallyAsymptoticallyStableAt (fun x ↦ -V x) x₀ :=
  Iff.rfl

/-! ### 2. Strict Lyapunov stability and repelling criteria -/

private lemma exists_pos_min_on_compact {s : Set (ℝ × ℝ)} (hs : IsCompact s) (hne : s.Nonempty)
    {f : (ℝ × ℝ) → ℝ} (hf : ContinuousOn f s) (hpos : ∀ y ∈ s, 0 < f y) :
    ∃ m > 0, ∀ y ∈ s, m ≤ f y := by
  obtain ⟨y₀, hy₀, hmin⟩ := hs.exists_isMinOn hne hf
  exact ⟨f y₀, hpos y₀ hy₀, fun y hy ↦ hmin hy⟩

private lemma hasDerivWithinAt_singleton_Icc (γ : ℝ → ℝ × ℝ) (d : ℝ × ℝ) (a : ℝ) :
    HasDerivWithinAt γ d (Icc a a) a := by
  rw [Icc_self, hasDerivWithinAt_iff_tendsto, nhdsWithin_singleton]
  exact tendsto_const_nhds.congr' (by simp [Filter.EventuallyEq])

private lemma hasDerivWithinAt_glue_Icc {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (hγ₁ : ∀ t ∈ Icc a b, HasDerivWithinAt γ₁ (V (γ₁ t)) (Icc a b) t)
    (hγ₂ : ∀ t ∈ Icc b c, HasDerivWithinAt γ₂ (V (γ₂ t)) (Icc b c) t)
    (hjoin : γ₁ b = γ₂ b) :
    let γ : ℝ → ℝ × ℝ := fun t ↦ if t ≤ b then γ₁ t else γ₂ t
    (∀ t ≤ b, γ t = γ₁ t) ∧
    (∀ t ∈ Icc b c, γ t = γ₂ t) ∧
    (∀ t ∈ Icc a c, HasDerivWithinAt γ (V (γ t)) (Icc a c) t) := by
  intro γ
  have hle : ∀ t ≤ b, γ t = γ₁ t := fun t ht ↦ ite_eq_left ht
  have hge : ∀ t ∈ Icc b c, γ t = γ₂ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp [γ, hjoin]
    · simp [γ, not_le.mpr hlt]
  refine ⟨hle, hge, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · have hmem : Icc a b ∈ 𝓝[Icc a c] t :=
      mem_of_superset (inter_mem_nhdsWithin (Icc a c) (Iio_mem_nhds hlt))
        fun u hu ↦ ⟨hu.1.1, hu.2.le⟩
    have hd1 : HasDerivWithinAt γ (V (γ t)) (Icc a b) t := by
      have hd := (hγ₁ t ⟨ht.1, hlt.le⟩).congr (fun u hu ↦ hle u hu.2) (hle t hlt.le)
      simpa [hle t hlt.le] using hd
    exact hd1.mono_of_mem_nhdsWithin hmem
  · have h1 : HasDerivWithinAt γ (V (γ t)) (Icc a t) t := by
      have hd := (hγ₁ t ⟨hab, le_rfl⟩).congr (fun u hu ↦ hle u hu.2) (hle t le_rfl)
      simpa [hle t le_rfl] using hd
    have h2 : HasDerivWithinAt γ (V (γ t)) (Icc t c) t := by
      have hd := (hγ₂ t ⟨le_rfl, hbc⟩).congr (fun u hu ↦ hge u hu)
        (hge t ⟨le_rfl, hbc⟩)
      simpa [hge t ⟨le_rfl, hbc⟩] using hd
    simpa [Icc_union_Icc_eq_Icc hab hbc] using h1.union h2
  · have hmem : Icc b c ∈ 𝓝[Icc a c] t :=
      mem_of_superset (inter_mem_nhdsWithin (Icc a c) (Ioi_mem_nhds hgt))
        fun u hu ↦ ⟨hu.2.le, hu.1.2⟩
    have hd2 : HasDerivWithinAt γ (V (γ t)) (Icc b c) t := by
      have hd := (hγ₂ t ⟨hgt.le, ht.2⟩).congr (fun u hu ↦ hge u hu) (hge t ⟨hgt.le, ht.2⟩)
      simpa [hge t ⟨hgt.le, ht.2⟩] using hd
    exact hd2.mono_of_mem_nhdsWithin hmem

/-- **Strict Lyapunov stability theorem**: if `V` is continuous on `closedBall x₀ r` with
`V x₀ = 0`, and `W, D` are continuous with `W x₀ = 0`, `W(x) > 0` and `D(x) > 0` on
`closedBall x₀ r \ {x₀}` (`D x₀ = 0` is not required), and `W` decreases along every finite-time
forward integral curve inside `closedBall x₀ r` at rate `D(γ(t))`, then `x₀` is locally
asymptotically stable. -/
theorem isLocallyAsymptoticallyStableAt_of_lyapunov
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ} (hV0 : V x₀ = 0)
    {r : ℝ} (hr : 0 < r) (hV_cont : ContinuousOn V (Metric.closedBall x₀ r))
    {W D : (ℝ × ℝ) → ℝ}
    (hW_cont : Continuous W) (hW0 : W x₀ = 0)
    (hW_pos : ∀ x ∈ Metric.closedBall x₀ r, x ≠ x₀ → 0 < W x)
    (hD_cont : Continuous D)
    (hD_pos : ∀ x ∈ Metric.closedBall x₀ r, x ≠ x₀ → 0 < D x)
    (hdec : ∀ T ≥ 0, ∀ γ : ℝ → ℝ × ℝ,
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt γ (V (γ t)) (Icc 0 T) t) →
      (∀ t ∈ Icc (0 : ℝ) T, γ t ∈ Metric.closedBall x₀ r) →
      ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun s ↦ W (γ s)) (-D (γ t)) (Icc 0 T) t) :
    IsLocallyAsymptoticallyStableAt V x₀ := by
  have hlyap : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Metric.ball x₀ δ, ∀ T ≥ 0, ∀ γ : ℝ → ℝ × ℝ,
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt γ (V (γ t)) (Icc 0 T) t) → γ 0 = x →
      ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ Metric.ball x₀ ε := by
    intro ε hε
    let ρ : ℝ := min (ε / 2) (r / 2)
    have hρ : 0 < ρ := lt_min (half_pos hε) (half_pos hr)
    have hρ_lt_ε : ρ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hρ_le_r : ρ ≤ r := le_trans (min_le_right _ _) (half_le_self hr.le)
    let S : Set (ℝ × ℝ) := Metric.sphere x₀ ρ
    have hS_comp : IsCompact S := isCompact_sphere x₀ ρ
    have hS_ne : S.Nonempty := NormedSpace.sphere_nonempty.mpr hρ.le
    obtain ⟨m, hm, hm_le⟩ := exists_pos_min_on_compact hS_comp hS_ne hW_cont.continuousOn
      fun y hy ↦ hW_pos y (Metric.sphere_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hρ_le_r) hy)
        (fun h0 ↦ by rw [h0, Metric.mem_sphere, dist_self] at hy; exact hρ.ne hy)
    have hcont0 : ContinuousAt W x₀ := hW_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcont0
    obtain ⟨δ₁, hδ₁, hδ₁W⟩ := hcont0 m hm
    refine ⟨min δ₁ (ρ / 2), lt_min hδ₁ (half_pos hρ), fun x hx T_end hT_end γ hγ hx0 t ht ↦ ?_⟩
    have hx_lt_ρ : dist x x₀ < ρ :=
      lt_of_lt_of_le (lt_of_lt_of_le hx (min_le_right _ _)) (half_le_self hρ.le)
    have hWx_lt : W x < m := by
      have h1 := hδ₁W (lt_of_lt_of_le hx (min_le_left _ _))
      rw [hW0, Real.dist_eq, sub_zero] at h1
      exact lt_of_le_of_lt (le_abs_self _) h1
    suffices hstay : dist (γ t) x₀ < ρ from Metric.mem_ball.mpr (hstay.trans hρ_lt_ε)
    by_contra hexit
    rw [not_lt] at hexit
    have hγ_cont : ContinuousOn γ (Icc 0 T_end) :=
      fun s hs ↦ (hγ s hs).continuousWithinAt
    have hdist_contOn : ContinuousOn (fun s : ℝ ↦ dist (γ s) x₀) (Icc 0 t) := by
      simp only [dist_eq_norm]
      exact ((hγ_cont.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const).norm
    obtain ⟨t₁, ht₁, hdist_t₁⟩ :=
      intermediate_value_Icc ht.1 hdist_contOn ⟨hx0 ▸ hx_lt_ρ.le, hexit⟩
    let φ : ℝ → ℝ := fun s ↦ dist (γ (max 0 (min s t))) x₀
    have hclamp_cont : Continuous (fun s : ℝ ↦ max 0 (min s t)) :=
      continuous_const.max (continuous_id.min continuous_const)
    have hclamp_mem : ∀ s : ℝ, max 0 (min s t) ∈ Icc (0 : ℝ) T_end := fun s ↦
      ⟨le_max_left _ _, max_le hT_end ((min_le_right _ _).trans ht.2)⟩
    have hφ_cont : Continuous φ :=
      (hγ_cont.comp_continuous hclamp_cont hclamp_mem).dist continuous_const
    have hφ_eq : ∀ s ∈ Icc (0 : ℝ) t, φ s = dist (γ s) x₀ := fun s hs ↦ by
      simp [φ, min_eq_left hs.2, max_eq_right hs.1]
    let E : Set ℝ := {s ∈ Icc (0 : ℝ) t | ρ ≤ φ s}
    have hE_ne : E.Nonempty := ⟨t₁, ht₁, by rw [hφ_eq t₁ ht₁]; exact hdist_t₁.ge⟩
    have hE_closed : IsClosed E := isClosed_Icc.inter (isClosed_le continuous_const hφ_cont)
    let T : ℝ := sInf E
    have hT_mem : T ∈ E := hE_closed.csInf_mem hE_ne ⟨0, fun s hs ↦ hs.1.1⟩
    have hT_Icc : T ∈ Icc (0 : ℝ) t := hT_mem.1
    have hT_ge_ρ : ρ ≤ φ T := hT_mem.2
    have hT_pos : 0 < T := by
      rcases eq_or_lt_of_le hT_Icc.1 with h0 | hpos
      · have hle : ρ ≤ φ 0 := h0 ▸ hT_ge_ρ
        rw [hφ_eq 0 ⟨le_rfl, ht.1⟩, hx0] at hle
        linarith
      · exact hpos
    have hT_le : ∀ s ∈ Icc (0 : ℝ) T, dist (γ s) x₀ ≤ ρ := by
      intro s hs
      by_cases hsT : s = T
      · subst hsT
        by_contra hgt
        rw [not_le] at hgt
        have hev : ∀ᶠ u in 𝓝 T, ρ < φ u := by
          refine hφ_cont.continuousAt.eventually (lt_mem_nhds ?_)
          rwa [hφ_eq T hT_Icc]
        obtain ⟨δu, hδu, hball⟩ := Metric.eventually_nhds_iff.mp hev
        let u := max 0 (T - δu / 2)
        have hu_lt : u < T := max_lt hT_pos (by linarith)
        have hu_ge : ρ ≤ φ u := by
          refine (hball (y := u) ?_).le
          rw [Real.dist_eq, abs_lt]
          exact ⟨by have : T - δu / 2 ≤ u := le_max_right _ _; linarith, by linarith⟩
        have hu_mem : u ∈ E := ⟨⟨le_max_left _ _, hu_lt.le.trans hT_Icc.2⟩, hu_ge⟩
        have hE_bdd : BddBelow E := ⟨0, fun z hz ↦ hz.1.1⟩
        exact not_lt.mpr (csInf_le hE_bdd hu_mem) hu_lt
      · have hs_lt : s < T := lt_of_le_of_ne hs.2 hsT
        by_contra hgt
        rw [not_le] at hgt
        have hs_mem : s ∈ E :=
          ⟨⟨hs.1, hs_lt.le.trans hT_Icc.2⟩, by
            rw [hφ_eq s ⟨hs.1, hs_lt.le.trans hT_Icc.2⟩]
            exact hgt.le⟩
        have hE_bdd : BddBelow E := ⟨0, fun z hz ↦ hz.1.1⟩
        exact not_lt.mpr (csInf_le hE_bdd hs_mem) hs_lt
    have hT_eq : dist (γ T) x₀ = ρ := by
      refine le_antisymm (hT_le T ⟨hT_Icc.1, le_rfl⟩) ?_
      rwa [hφ_eq T hT_Icc] at hT_ge_ρ
    have hT_le_end : T ≤ T_end := hT_Icc.2.trans ht.2
    have hγ_T : ∀ s ∈ Icc (0 : ℝ) T, HasDerivWithinAt γ (V (γ s)) (Icc 0 T) s := fun s hs ↦
      (hγ s (Icc_subset_Icc_right hT_le_end hs)).mono (Icc_subset_Icc_right hT_le_end)
    have hball_r : ∀ s ∈ Icc (0 : ℝ) T, γ s ∈ Metric.closedBall x₀ r := fun s hs ↦
      Metric.mem_closedBall.mpr ((hT_le s hs).trans hρ_le_r)
    have hantitone : AntitoneOn (fun s ↦ W (γ s)) (Icc (0 : ℝ) T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (hW_cont.comp_continuousOn (hγ_cont.mono (Icc_subset_Icc_right hT_le_end)))
        (fun s hs ↦ ((hdec T hT_Icc.1 γ hγ_T hball_r s (interior_subset hs)).hasDerivAt
          (by rw [interior_Icc] at hs
              exact Icc_mem_nhds hs.1 hs.2)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_)
      have hsIcc : s ∈ Icc (0 : ℝ) T := interior_subset hs
      rw [interior_Icc] at hs
      have hd0 := (hdec T hT_Icc.1 γ hγ_T hball_r s hsIcc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      rw [hd0.deriv, neg_nonpos]
      by_cases hxeq : γ s = x₀
      · rw [hxeq]
        by_contra hneg
        rw [not_le] at hneg
        rw [hxeq] at hd0
        have hW_min : IsLocalMin (fun u ↦ W (γ u)) s := by
          refine Filter.Eventually.mono (Icc_mem_nhds hs.1 hs.2) fun u hu ↦ ?_
          dsimp only
          rw [hxeq, hW0]
          by_cases hu0 : γ u = x₀
          · rw [hu0, hW0]
          · exact (hW_pos (γ u) (hball_r u hu) hu0).le
        have hd_zero := hW_min.hasDerivAt_eq_zero hd0
        linarith
      · exact (hD_pos (γ s) (hball_r s hsIcc) hxeq).le
    have hWT_le : W (γ T) ≤ W (γ 0) := hantitone ⟨le_rfl, hT_Icc.1⟩ ⟨hT_Icc.1, le_rfl⟩ hT_Icc.1
    have hWT_ge : m ≤ W (γ T) := hm_le (γ T) (Metric.mem_sphere.mpr hT_eq)
    rw [hx0] at hWT_le
    linarith
  refine ⟨hV0, hlyap, ?_⟩
  obtain ⟨δ₀, hδ₀, hδ₀_stay⟩ := hlyap (r / 2) (half_pos hr)
  have hcb_ne : (Metric.closedBall x₀ r).Nonempty := ⟨x₀, Metric.mem_closedBall_self hr.le⟩
  obtain ⟨yM, _, hyM⟩ :=
    (isCompact_closedBall x₀ r).exists_isMaxOn hcb_ne hV_cont.norm
  let M : ℝ := ‖V yM‖
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hM_bound : ∀ y ∈ Metric.closedBall x₀ r, ‖V y‖ ≤ M := fun y hy ↦ hyM hy
  let τ : ℝ := (r / 4) / (M + 1)
  have hτ_pos : 0 < τ := div_pos (by linarith) (by linarith)
  have hMτ : M * τ ≤ r / 4 := by
    dsimp [τ]
    calc M * ((r / 4) / (M + 1))
        = (M / (M + 1)) * (r / 4) := by ring
      _ ≤ 1 * (r / 4) := mul_le_mul_of_nonneg_right
          ((div_le_one (by linarith)).mpr (by linarith)) (by linarith)
      _ = r / 4 := one_mul _
  have hstep : ∀ (t₀ : ℝ) (y : ℝ × ℝ), y ∈ Metric.ball x₀ (r / 2) →
      ∃ α : ℝ → ℝ × ℝ, α t₀ = y ∧
        ∀ t ∈ Icc t₀ (t₀ + τ), HasDerivWithinAt α (V (α t)) (Icc t₀ (t₀ + τ)) t := by
    intro t₀ y hy
    have hsub : Metric.closedBall y (r / 4) ⊆ Metric.closedBall x₀ r := by
      intro z hz
      rw [Metric.mem_closedBall] at hz ⊢
      have hy_dist : dist y x₀ < r / 2 := Metric.mem_ball.mp hy
      linarith [dist_triangle z y x₀]
    have hcont_prod : ContinuousOn (Function.uncurry fun (_ : ℝ) (z : ℝ × ℝ) ↦ V z)
        (Icc t₀ (t₀ + τ) ×ˢ Metric.closedBall y (r / 4)) :=
      (hV_cont.mono hsub).comp continuousOn_snd fun _ h ↦ h.2
    obtain ⟨α, _, hα0, _, hαd⟩ := ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
      (f := fun _ z ↦ V z) (tmin := t₀) (tmax := t₀ + τ) (t₀ := t₀) (a := r / 4) (L := M)
      (x₀ := y) ⟨le_rfl, le_add_of_nonneg_right hτ_pos.le⟩ (by linarith) hM_nonneg
      (by simpa [max_eq_left hτ_pos.le] using hMτ) hcont_prod
      (fun _ _ z hz ↦ hM_bound z (hsub hz))
    exact ⟨α, hα0, hαd⟩
  refine ⟨δ₀, hδ₀, fun x hx ↦ ⟨?_, fun γ hγ hx0 ↦ Metric.tendsto_atTop.mpr fun η hη ↦ ?_⟩⟩
  · let P : ℕ → Type := fun n ↦
      { f : ℝ → ℝ × ℝ // f 0 = x ∧
        (∀ t ∈ Icc (0 : ℝ) ((n : ℝ) * τ), HasDerivWithinAt f (V (f t)) (Icc 0 ((n : ℝ) * τ)) t) ∧
        f ((n : ℝ) * τ) ∈ Metric.ball x₀ (r / 2) }
    let stepRec : ∀ n : ℕ, P n → P (n + 1) := fun n ⟨fn, hfn0, hfn_d, hfn_ball⟩ ↦ by
      choose α hα0 hαd using hstep ((n : ℝ) * τ) (fn ((n : ℝ) * τ)) hfn_ball
      let g : ℝ → ℝ × ℝ := fun t ↦ if t ≤ (n : ℝ) * τ then fn t else α t
      have hglue := hasDerivWithinAt_glue_Icc (mul_nonneg (Nat.cast_nonneg n) hτ_pos.le)
        (le_add_of_nonneg_right hτ_pos.le) hfn_d hαd hα0.symm
      have hg0 : g 0 = x := by
        simpa [g, hglue.1 0 (mul_nonneg (Nat.cast_nonneg n) hτ_pos.le)] using hfn0
      have hgn1 : ((n + 1 : ℕ) : ℝ) * τ = (n : ℝ) * τ + τ := by push_cast; ring
      have hgd : ∀ t ∈ Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) * τ),
          HasDerivWithinAt g (V (g t)) (Icc 0 (((n + 1 : ℕ) : ℝ) * τ)) t := by
        rw [hgn1]; exact hglue.2.2
      have hg_ball : g (((n + 1 : ℕ) : ℝ) * τ) ∈ Metric.ball x₀ (r / 2) :=
        hδ₀_stay x hx (((n + 1 : ℕ) : ℝ) * τ)
          (mul_nonneg (Nat.cast_nonneg _) hτ_pos.le) g hgd hg0 _
          ⟨mul_nonneg (Nat.cast_nonneg _) hτ_pos.le, le_rfl⟩
      exact ⟨g, hg0, hgd, hg_ball⟩
    let fnSeq : ∀ n : ℕ, P n := Nat.rec
      ⟨fun _ ↦ x, rfl,
        fun t ht ↦ by
          rw [Nat.cast_zero, zero_mul] at ht
          have ht0 : t = 0 := le_antisymm ht.2 ht.1
          subst ht0
          rw [Nat.cast_zero, zero_mul]
          exact hasDerivWithinAt_singleton_Icc (fun _ ↦ x) (V x) 0,
        hδ₀_stay x hx 0 le_rfl (fun _ ↦ x)
          (fun t ht ↦ by
            have ht0 : t = 0 := le_antisymm ht.2 ht.1
            subst ht0
            exact hasDerivWithinAt_singleton_Icc (fun _ ↦ x) (V x) 0)
          rfl 0 ⟨le_rfl, le_rfl⟩⟩
      stepRec
    have hagree : ∀ m n : ℕ, n ≤ m → ∀ t ≤ (n : ℝ) * τ, (fnSeq m).1 t = (fnSeq n).1 t := by
      intro m
      induction m with
      | zero =>
        intro n hn t ht
        have hn0 : n = 0 := Nat.le_zero.mp hn
        subst hn0; rfl
      | succ m ih =>
        intro n hn t ht
        rcases eq_or_lt_of_le hn with rfl | hlt
        · rfl
        · have hnm : n ≤ m := Nat.lt_succ_iff.mp hlt
          have ht_le_m : t ≤ (m : ℝ) * τ := ht.trans (by
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm) hτ_pos.le)
          have hstep_eq : (fnSeq (m + 1)).1 t = (fnSeq m).1 t := by
            change (if t ≤ (m : ℝ) * τ then (fnSeq m).1 t else _) = (fnSeq m).1 t
            exact ite_eq_left ht_le_m
          exact hstep_eq.trans (ih n hnm t ht)
    let γ : ℝ → ℝ × ℝ := fun t ↦ (fnSeq (Nat.floor (max t 0 / τ) + 1)).1 t
    refine ⟨γ, ?_, fun t ht ↦ ?_⟩
    · exact (fnSeq (Nat.floor (max 0 0 / τ) + 1)).2.1
    · let N : ℕ := Nat.floor (t / τ) + 1
      have hN_gt : t < (N : ℝ) * τ := by
        have hlt : t / τ < (N : ℝ) := by
          dsimp [N]; push_cast
          exact Nat.lt_floor_add_one (t / τ)
        exact (div_lt_iff₀ hτ_pos).mp hlt
      have hagree_N : ∀ s ∈ Ico (0 : ℝ) ((N : ℝ) * τ), γ s = (fnSeq N).1 s := by
        intro s hs
        let k : ℕ := Nat.floor (max s 0 / τ) + 1
        have hs_lt : s / τ < (N : ℝ) := (div_lt_iff₀ hτ_pos).mpr hs.2
        have hk_le : k ≤ N := by
          dsimp [k]
          have hfl : Nat.floor (max s 0 / τ) < N := by
            rw [max_eq_left hs.1]
            exact (Nat.floor_lt (div_nonneg hs.1 hτ_pos.le)).mpr hs_lt
          exact Nat.succ_le_of_lt hfl
        have hs_le_k : s ≤ (k : ℝ) * τ := by
          have hlt : s / τ < (k : ℝ) := by
            dsimp [k]; push_cast
            rw [max_eq_left hs.1]
            exact Nat.lt_floor_add_one (s / τ)
          exact ((div_lt_iff₀ hτ_pos).mp hlt).le
        exact hagree N k hk_le s hs_le_k |>.symm
      have hmem_nhds : Ico (0 : ℝ) ((N : ℝ) * τ) ∈ 𝓝[Ici (0 : ℝ)] t :=
        mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hN_gt))
          fun u hu ↦ ⟨hu.1, hu.2⟩
      have hdN : HasDerivWithinAt (fnSeq N).1 (V ((fnSeq N).1 t)) (Ico 0 ((N : ℝ) * τ)) t :=
        ((fnSeq N).2.2.1 t ⟨ht, hN_gt.le⟩).mono Ico_subset_Icc_self
      have hdγ : HasDerivWithinAt γ (V (γ t)) (Ico 0 ((N : ℝ) * τ)) t := by
        have hd := hdN.congr hagree_N (hagree_N t ⟨ht, hN_gt⟩)
        simpa [hagree_N t ⟨ht, hN_gt⟩] using hd
      exact hdγ.mono_of_mem_nhdsWithin hmem_nhds
  · let ρ₁ : ℝ := min (η / 2) (r / 2)
    have hρ₁ : 0 < ρ₁ := lt_min (half_pos hη) (half_pos hr)
    obtain ⟨δ₁, hδ₁, hδ₁_stay⟩ := hlyap ρ₁ hρ₁
    let δ₁' : ℝ := min δ₁ (r / 2)
    have hδ₁' : 0 < δ₁' := lt_min hδ₁ (half_pos hr)
    have hγ_stay_r2 : ∀ t ≥ 0, γ t ∈ Metric.ball x₀ (r / 2) := fun t ht ↦
      hδ₀_stay x hx t ht γ (fun s hs ↦ (hγ s hs.1).mono Icc_subset_Ici_self) hx0 t ⟨ht, le_rfl⟩
    have hexists_enter : ∃ T₀ ≥ 0, γ T₀ ∈ Metric.ball x₀ δ₁' := by
      by_contra hno
      push Not at hno
      let A : Set (ℝ × ℝ) := Metric.closedBall x₀ (r / 2) \ Metric.ball x₀ δ₁'
      have hA_comp : IsCompact A := (isCompact_closedBall x₀ (r / 2)).diff Metric.isOpen_ball
      have hγ_in_A : ∀ t ≥ 0, γ t ∈ A := fun t ht ↦
        ⟨Metric.ball_subset_closedBall (hγ_stay_r2 t ht), hno t ht⟩
      have hA_ne : A.Nonempty := ⟨γ 0, hγ_in_A 0 le_rfl⟩
      obtain ⟨κ, hκ, hκ_le⟩ := exists_pos_min_on_compact hA_comp hA_ne hD_cont.continuousOn
        fun y hy ↦ hD_pos y (Metric.closedBall_subset_closedBall (half_le_self hr.le) hy.1)
          (fun hy0 ↦ hy.2 (hy0 ▸ Metric.mem_ball_self hδ₁'))
      let T : ℝ := max 0 ((W x + 1) / κ)
      have hT_nonneg : 0 ≤ T := le_max_left _ _
      have hγ_T : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt γ (V (γ t)) (Icc 0 T) t := fun t ht ↦
        (hγ t ht.1).mono Icc_subset_Ici_self
      have hball_r : ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ Metric.closedBall x₀ r := fun t ht ↦
        Metric.closedBall_subset_closedBall (half_le_self hr.le) (hγ_in_A t ht.1).1
      have hγ_cont : ContinuousOn γ (Ici 0) :=
        fun s hs ↦ (hγ s hs).continuousWithinAt
      have hantitone : AntitoneOn (fun s ↦ W (γ s) + κ * s) (Icc (0 : ℝ) T) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
          ((hW_cont.comp_continuousOn (hγ_cont.mono Icc_subset_Ici_self)).add
            (continuous_const.mul continuous_id).continuousOn)
          (fun s hs ↦ (((hdec T hT_nonneg γ hγ_T hball_r s (interior_subset hs)).hasDerivAt
            (by rw [interior_Icc] at hs; exact Icc_mem_nhds hs.1 hs.2)).add
            ((hasDerivAt_id s).const_mul κ)).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ ?_)
        have hsIcc : s ∈ Icc (0 : ℝ) T := interior_subset hs
        rw [interior_Icc] at hs
        have hwd := (hdec T hT_nonneg γ hγ_T hball_r s hsIcc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
        have hd : HasDerivAt (fun u ↦ W (γ u) + κ * u) (-D (γ s) + κ * 1) s :=
          hwd.add ((hasDerivAt_id s).const_mul κ)
        rw [hd.deriv]
        have hD_ge : κ ≤ D (γ s) := hκ_le (γ s) (hγ_in_A s hsIcc.1)
        linarith
      have hle := hantitone ⟨le_rfl, hT_nonneg⟩ ⟨hT_nonneg, le_rfl⟩ hT_nonneg
      simp only [mul_zero, add_zero, hx0] at hle
      have hWT_nonneg : 0 ≤ W (γ T) := by
        by_cases hγT : γ T = x₀
        · rw [hγT, hW0]
        · exact (hW_pos (γ T) (hball_r T ⟨hT_nonneg, le_rfl⟩) hγT).le
      have hκT : W x + 1 ≤ κ * T := by
        have h1 : (W x + 1) / κ ≤ T := le_max_right _ _
        exact (div_le_iff₀' hκ).mp h1
      linarith
    obtain ⟨T₀, hT₀, hγT₀⟩ := hexists_enter
    refine ⟨T₀, fun t ht ↦ ?_⟩
    let γ_shift : ℝ → ℝ × ℝ := fun s ↦ γ (T₀ + s)
    have hsub : t - T₀ ≥ 0 := sub_nonneg.mpr ht
    have hγ_shift : ∀ s ∈ Icc (0 : ℝ) (t - T₀),
        HasDerivWithinAt γ_shift (V (γ_shift s)) (Icc 0 (t - T₀)) s := fun s hs ↦ by
      have h1' : HasDerivWithinAt γ (V (γ (T₀ + s))) (Ici 0) (T₀ + s) :=
        hγ (T₀ + s) (add_nonneg hT₀ hs.1)
      have h2 : HasDerivWithinAt (fun u : ℝ ↦ T₀ + u) 1 (Icc 0 (t - T₀)) s := by
        simpa using (hasDerivWithinAt_id s (Icc 0 (t - T₀))).const_add T₀
      have hcomp : HasDerivWithinAt (γ ∘ fun u : ℝ ↦ T₀ + u) ((1 : ℝ) • V (γ (T₀ + s)))
          (Icc 0 (t - T₀)) s :=
        HasDerivWithinAt.scomp s h1' h2 (fun u hu ↦ add_nonneg hT₀ hu.1)
      simpa [γ_shift, Function.comp_def, one_smul] using hcomp
    have hmem := hδ₁_stay (γ T₀) (Metric.ball_subset_ball (min_le_left _ _) hγT₀)
      (t - T₀) hsub γ_shift hγ_shift (by simp [γ_shift]) (t - T₀) ⟨hsub, le_rfl⟩
    simp only [γ_shift, add_sub_cancel] at hmem
    exact lt_of_lt_of_le hmem (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)).le

/-- **Strict Lyapunov repelling theorem**: if `W` satisfies the strict Lyapunov conditions for the
time-reversed vector field `-V`, then `x₀` is locally repelling for `V`. -/
theorem isLocallyRepellingAt_of_lyapunov
    {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ} (hV0 : V x₀ = 0)
    {r : ℝ} (hr : 0 < r) (hV_cont : ContinuousOn V (Metric.closedBall x₀ r))
    {W D : (ℝ × ℝ) → ℝ}
    (hW_cont : Continuous W) (hW0 : W x₀ = 0)
    (hW_pos : ∀ x ∈ Metric.closedBall x₀ r, x ≠ x₀ → 0 < W x)
    (hD_cont : Continuous D)
    (hD_pos : ∀ x ∈ Metric.closedBall x₀ r, x ≠ x₀ → 0 < D x)
    (hdec : ∀ T ≥ 0, ∀ γ : ℝ → ℝ × ℝ,
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt γ (-V (γ t)) (Icc 0 T) t) →
      (∀ t ∈ Icc (0 : ℝ) T, γ t ∈ Metric.closedBall x₀ r) →
      ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun s ↦ W (γ s)) (-D (γ t)) (Icc 0 T) t) :
    IsLocallyRepellingAt V x₀ :=
  isLocallyAsymptoticallyStableAt_of_lyapunov (by simp [hV0]) hr hV_cont.neg
    hW_cont hW0 hW_pos hD_cont hD_pos hdec

example : IsLocallyAsymptoticallyStableAt (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) (0, 0) := by
  refine isLocallyAsymptoticallyStableAt_of_lyapunov (r := 1)
    (W := fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
    (D := fun p : ℝ × ℝ ↦ 2 * (p.1 ^ 2 + p.2 ^ 2))
    (by simp) one_pos (continuous_fst.neg.prodMk continuous_snd.neg).continuousOn
    ((continuous_fst.pow 2).add (continuous_snd.pow 2)) (by simp)
    (fun p _ hne ↦ by
      rcases not_and_or.mp (mt Prod.ext_iff.mpr hne) with h1 | h2
      · exact add_pos_of_pos_of_nonneg (sq_pos_iff.mpr h1) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr h2))
    (continuous_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2)))
    (fun p _ hne ↦ by
      rcases not_and_or.mp (mt Prod.ext_iff.mpr hne) with h1 | h2
      · exact mul_pos two_pos (add_pos_of_pos_of_nonneg (sq_pos_iff.mpr h1) (sq_nonneg _))
      · exact mul_pos two_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr h2)))
    (fun T _ γ hγ _ t ht ↦ by
      have h1 : HasDerivWithinAt (fun s ↦ (γ s).1) (-(γ t).1) (Icc 0 T) t :=
        (hasFDerivAt_fst.comp_hasDerivWithinAt t (hγ t ht)).congr_deriv rfl
      have h2 : HasDerivWithinAt (fun s ↦ (γ s).2) (-(γ t).2) (Icc 0 T) t :=
        (hasFDerivAt_snd.comp_hasDerivWithinAt t (hγ t ht)).congr_deriv rfl
      exact ((h1.pow 2).add (h2.pow 2)).congr_deriv (by ring))

example : ¬ IsLocallyAsymptoticallyStableAt
    (fun p : ℝ × ℝ ↦ (p.1 + p.1 ^ 3, p.2 + p.2 ^ 3)) (0, 0) := by
  rintro ⟨_, _, δ₀, hδ₀, hattr⟩
  let x : ℝ × ℝ := (δ₀ / 2, 0)
  have hx : x ∈ Metric.ball (0, 0) δ₀ := by
    rw [Metric.mem_ball, ← Prod.zero_eq_mk, dist_zero_right, Prod.norm_def]
    simp only [x, Real.norm_eq_abs, abs_of_pos (half_pos hδ₀), abs_zero,
      max_eq_left (half_pos hδ₀).le]
    exact half_lt_self hδ₀
  obtain ⟨⟨γ, hγ0, hγ⟩, hconv⟩ := hattr x hx
  have htend := hconv γ hγ hγ0
  have hγ_cont : ContinuousOn γ (Ici 0) := fun s hs ↦ (hγ s hs).continuousWithinAt
  have hg_deriv : ∀ s > 0,
      HasDerivAt (fun u ↦ Real.exp (-u) * (γ u).1)
        (Real.exp (-s) * (γ s).1 ^ 3) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-s) * (-1)) s :=
      ((hasDerivAt_id s).neg).exp
    have hγs : HasDerivAt γ ((γ s).1 + (γ s).1 ^ 3, (γ s).2 + (γ s).2 ^ 3) s :=
      (hγ s hs.le).hasDerivAt (Ici_mem_nhds hs)
    have h2 : HasDerivAt (fun u ↦ (γ u).1) ((γ s).1 + (γ s).1 ^ 3) s :=
      (hasFDerivAt_fst.comp_hasDerivAt s hγs).congr_deriv rfl
    convert h1.mul h2 using 1
    ring
  have hnonneg : ∀ t ≥ 0, 0 ≤ (γ t).1 := by
    by_contra hneg_ex
    push Not at hneg_ex
    obtain ⟨t₁, ht₁, hlt0⟩ := hneg_ex
    let E : Set ℝ := {s ∈ Icc (0 : ℝ) t₁ | (γ s).1 ≤ 0}
    have hE_ne : E.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, hlt0.le⟩
    have hφ_cont : Continuous (fun s ↦ (γ (max 0 (min s t₁))).1) :=
      continuous_fst.comp (hγ_cont.comp_continuous
        (continuous_const.max (continuous_id.min continuous_const))
        fun s ↦ le_max_left _ _)
    have hE_eq : E = Icc (0 : ℝ) t₁ ∩ {s | (γ (max 0 (min s t₁))).1 ≤ 0} := by
      ext s
      simp only [E, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨hs, hle⟩ ↦ ⟨hs, by simpa [min_eq_left hs.2, max_eq_right hs.1] using hle⟩,
        fun ⟨hs, hle⟩ ↦ ⟨hs, by simpa [min_eq_left hs.2, max_eq_right hs.1] using hle⟩⟩
    have hE_closed : IsClosed E := by
      rw [hE_eq]
      exact isClosed_Icc.inter (isClosed_le hφ_cont continuous_const)
    have hE_bdd : BddBelow E := ⟨0, fun _ hz ↦ hz.1.1⟩
    let T : ℝ := sInf E
    have hT_mem : T ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
    have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1.1 fun h0 ↦ by
      have h0le : (γ 0).1 ≤ 0 := h0 ▸ hT_mem.2
      rw [hγ0] at h0le
      dsimp [x] at h0le
      linarith
    have hpos_on : ∀ s ∈ Ico (0 : ℝ) T, 0 < (γ s).1 := fun s hs ↦ by
      by_contra hle
      rw [not_lt] at hle
      have hs_mem : s ∈ E := ⟨⟨hs.1, hs.2.le.trans hT_mem.1.2⟩, hle⟩
      exact (not_lt.mpr (csInf_le hE_bdd hs_mem)) hs.2
    let g : ℝ → ℝ := fun s ↦ Real.exp (-s) * (γ s).1
    have hg_mono : MonotoneOn g (Icc (0 : ℝ) T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
        ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
          (continuous_fst.comp_continuousOn (hγ_cont.mono Icc_subset_Ici_self)))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (hg_deriv s hs.1).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_)
      rw [interior_Icc] at hs
      rw [(hg_deriv s hs.1).deriv]
      exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (hpos_on s ⟨hs.1.le, hs.2⟩).le 3)
    have hle := hg_mono ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
    dsimp [g] at hle
    rw [neg_zero, Real.exp_zero, one_mul, hγ0] at hle
    dsimp [x] at hle
    have hT_nonpos : Real.exp (-T) * (γ T).1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hT_mem.2
    linarith
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s) * (γ s).1
  have hg_mono : MonotoneOn g (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
        (continuous_fst.comp_continuousOn hγ_cont))
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        exact (hg_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        rw [(hg_deriv s hs).deriv]
        exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (hnonneg s hs.le) 3))
  have hge : ∀ t ≥ 0, δ₀ / 2 ≤ (γ t).1 := fun t ht ↦ by
    have hle := hg_mono (mem_Ici.mpr le_rfl) ht ht
    dsimp [g] at hle
    rw [neg_zero, Real.exp_zero, one_mul, hγ0] at hle
    dsimp [x] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos t).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact le_trans (by
      simpa using mul_le_mul_of_nonneg_right (Real.one_le_exp ht) (half_pos hδ₀).le) hmul
  have htend_fst : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 0) := by
    simpa [Function.comp_def] using continuous_fst.continuousAt.tendsto.comp htend
  have hge0 : δ₀ / 2 ≤ (0 : ℝ) := ge_of_tendsto htend_fst (eventually_atTop.mpr ⟨0, hge⟩)
  linarith

/-! ### 3. Planar Jacobian matrix and analytic equilibrium predicates -/

/-- The $2 \times 2$ Jacobian matrix of a planar vector field `V` at `x₀`. -/
@[expose] noncomputable def planarDerivMatrix (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![(fderiv ℝ V x₀ (1, 0)).1, (fderiv ℝ V x₀ (0, 1)).1;
     (fderiv ℝ V x₀ (1, 0)).2, (fderiv ℝ V x₀ (0, 1)).2]

theorem planarDerivMatrix_def (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    planarDerivMatrix V x₀ =
      !![(fderiv ℝ V x₀ (1, 0)).1, (fderiv ℝ V x₀ (0, 1)).1;
         (fderiv ℝ V x₀ (1, 0)).2, (fderiv ℝ V x₀ (0, 1)).2] :=
  rfl

theorem planarDerivMatrix_trace (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    (planarDerivMatrix V x₀).trace =
      (fderiv ℝ V x₀ (1, 0)).1 + (fderiv ℝ V x₀ (0, 1)).2 := by
  simp [planarDerivMatrix, Matrix.trace_fin_two]

theorem planarDerivMatrix_det (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    (planarDerivMatrix V x₀).det =
      (fderiv ℝ V x₀ (1, 0)).1 * (fderiv ℝ V x₀ (0, 1)).2 -
        (fderiv ℝ V x₀ (0, 1)).1 * (fderiv ℝ V x₀ (1, 0)).2 := by
  simp [planarDerivMatrix, Matrix.det_fin_two]

/-- Analytic hyperbolic saddle condition: $V(x_0) = 0$, $V$ is $C^1$ at $x_0$, and
$\det DV(x_0) < 0$. -/
@[expose] def IsHyperbolicSaddleAt (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Prop :=
  V x₀ = 0 ∧ ContDiffAt ℝ 1 V x₀ ∧ (planarDerivMatrix V x₀).det < 0

/-- Analytic attracting node condition: $V(x_0) = 0$, $V$ is $C^1$ at $x_0$, $\det DV(x_0) > 0$,
$\mathrm{tr}(DV(x_0))^2 - 4\det DV(x_0) \ge 0$, and $\mathrm{tr}(DV(x_0)) < 0$. -/
@[expose] def IsAttractingNodeAt (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Prop :=
  V x₀ = 0 ∧ ContDiffAt ℝ 1 V x₀ ∧
    0 < (planarDerivMatrix V x₀).det ∧
    0 ≤ (planarDerivMatrix V x₀).trace ^ 2 - 4 * (planarDerivMatrix V x₀).det ∧
    (planarDerivMatrix V x₀).trace < 0

/-- Analytic repelling node condition: $V(x_0) = 0$, $V$ is $C^1$ at $x_0$, $\det DV(x_0) > 0$,
$\mathrm{tr}(DV(x_0))^2 - 4\det DV(x_0) \ge 0$, and $\mathrm{tr}(DV(x_0)) > 0$. -/
@[expose] def IsRepellingNodeAt (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Prop :=
  V x₀ = 0 ∧ ContDiffAt ℝ 1 V x₀ ∧
    0 < (planarDerivMatrix V x₀).det ∧
    0 ≤ (planarDerivMatrix V x₀).trace ^ 2 - 4 * (planarDerivMatrix V x₀).det ∧
    0 < (planarDerivMatrix V x₀).trace

/-- Analytic attracting focus condition: $V(x_0) = 0$, $V$ is $C^1$ at $x_0$, $\det DV(x_0) > 0$,
$\mathrm{tr}(DV(x_0))^2 - 4\det DV(x_0) < 0$, and $\mathrm{tr}(DV(x_0)) < 0$. -/
@[expose] def IsAttractingFocusAt (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Prop :=
  V x₀ = 0 ∧ ContDiffAt ℝ 1 V x₀ ∧
    0 < (planarDerivMatrix V x₀).det ∧
    (planarDerivMatrix V x₀).trace ^ 2 - 4 * (planarDerivMatrix V x₀).det < 0 ∧
    (planarDerivMatrix V x₀).trace < 0

/-- Analytic repelling focus condition: $V(x_0) = 0$, $V$ is $C^1$ at $x_0$, $\det DV(x_0) > 0$,
$\mathrm{tr}(DV(x_0))^2 - 4\det DV(x_0) < 0$, and $\mathrm{tr}(DV(x_0)) > 0$. -/
@[expose] def IsRepellingFocusAt (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Prop :=
  V x₀ = 0 ∧ ContDiffAt ℝ 1 V x₀ ∧
    0 < (planarDerivMatrix V x₀).det ∧
    (planarDerivMatrix V x₀).trace ^ 2 - 4 * (planarDerivMatrix V x₀).det < 0 ∧
    0 < (planarDerivMatrix V x₀).trace

/-- Analytic linear center condition: $V(x_0) = 0$, $V$ is $C^1$ at $x_0$, $\det DV(x_0) > 0$,
and $\mathrm{tr}(DV(x_0)) = 0$. -/
@[expose] def IsLinearCenterAt (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) : Prop :=
  V x₀ = 0 ∧ ContDiffAt ℝ 1 V x₀ ∧
    0 < (planarDerivMatrix V x₀).det ∧
    (planarDerivMatrix V x₀).trace = 0

/-! ### 4. Planar hyperbolic singular point classification -/

/-- The continuous linear endomorphism of `ℝ × ℝ` induced by a $2 \times 2$ real matrix `M`. -/
@[expose] noncomputable def matToPlanarCLM (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  { toFun := fun v ↦ (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)
    map_add' := fun u v ↦ Prod.ext (by dsimp; ring) (by dsimp; ring)
    map_smul' := fun c v ↦ Prod.ext (by dsimp; ring) (by dsimp; ring)
    cont := by
      refine Continuous.prodMk ?_ ?_ <;>
        exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd) }

@[simp]
theorem matToPlanarCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
    matToPlanarCLM M v = (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2) :=
  rfl

/-- Expresses `fderiv ℝ V x₀` on `ℝ × ℝ` via `matToPlanarCLM (planarDerivMatrix V x₀)`. -/
theorem fderiv_eq_matToPlanarCLM (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) :
    fderiv ℝ V x₀ = matToPlanarCLM (planarDerivMatrix V x₀) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  ext <;> simp [matToPlanarCLM, planarDerivMatrix, mul_comm]

private lemma aeval_charpoly_fderiv_eq (V : (ℝ × ℝ) → (ℝ × ℝ)) (x₀ : ℝ × ℝ) (z : ℂ) :
    Polynomial.aeval z
        ((fderiv ℝ V x₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly =
      z ^ 2 - (planarDerivMatrix V x₀).trace * z + (planarDerivMatrix V x₀).det := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (e.symm.conj ((fderiv ℝ V x₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) =
      planarDerivMatrix V x₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e, planarDerivMatrix]
  rw [← LinearEquiv.charpoly_conj e.symm, ← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℝ (Fin 2)),
    hmat, Matrix.charpoly_fin_two]
  simp only [map_add, map_sub, map_mul, Polynomial.aeval_X_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, Complex.coe_algebraMap]

/-- Every complex eigenvalue of `fderiv ℝ V x₀` has nonzero real part whenever either
`det DV(x₀) < 0` or `det DV(x₀) > 0` and `tr DV(x₀) ≠ 0`. -/
theorem charpoly_roots_re_ne_zero_of_det_trace {V : (ℝ × ℝ) → (ℝ × ℝ)} {x₀ : ℝ × ℝ}
    (h : (planarDerivMatrix V x₀).det < 0 ∨
      (0 < (planarDerivMatrix V x₀).det ∧ (planarDerivMatrix V x₀).trace ≠ 0)) :
    ∀ z : ℂ,
      Polynomial.aeval z
        ((fderiv ℝ V x₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly = 0 →
      z.re ≠ 0 := by
  intro z hz hre
  rw [aeval_charpoly_fderiv_eq] at hz
  have him := congrArg Complex.im hz
  have hre_eq := congrArg Complex.re hz
  simp only [sq, Complex.mul_re, Complex.mul_im, hre, zero_mul, sub_zero, zero_sub,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, add_zero, Complex.zero_re, Complex.zero_im] at him hre_eq
  rcases h with hdet_neg | ⟨hdet_pos, htr_ne⟩
  · nlinarith [sq_nonneg z.im]
  · have him0 : z.im = 0 := by
      have htr_im : (planarDerivMatrix V x₀).trace * z.im = 0 := by linarith
      exact (mul_eq_zero.mp htr_im).resolve_left htr_ne
    rw [him0] at hre_eq
    linarith

/-- The continuous linear automorphism of `ℝ × ℝ` defined by an invertible $2 \times 2$ matrix. -/
@[expose] noncomputable def linearEquivOfDetNeZero (P : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : P.det ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  { toFun := fun v ↦ (P 0 0 * v.1 + P 0 1 * v.2, P 1 0 * v.1 + P 1 1 * v.2)
    invFun := fun w ↦
      (P.det⁻¹ * (P 1 1 * w.1 - P 0 1 * w.2), P.det⁻¹ * (-P 1 0 * w.1 + P 0 0 * w.2))
    map_add' := fun u v ↦ Prod.ext (by dsimp; ring) (by dsimp; ring)
    map_smul' := fun c v ↦ Prod.ext (by dsimp; ring) (by dsimp; ring)
    left_inv := fun v ↦ by
      have hd : P 0 0 * P 1 1 - P 0 1 * P 1 0 = P.det := (Matrix.det_fin_two P).symm
      ext <;> dsimp <;> field_simp [hdet]
      · linear_combination v.1 * hd
      · linear_combination v.2 * hd
    right_inv := fun w ↦ by
      have hd : P 0 0 * P 1 1 - P 0 1 * P 1 0 = P.det := (Matrix.det_fin_two P).symm
      ext <;> dsimp <;> field_simp [hdet]
      · linear_combination w.1 * hd
      · linear_combination w.2 * hd
    continuous_toFun := by
      refine Continuous.prodMk ?_ ?_ <;>
        exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)
    continuous_invFun :=
      (continuous_const.mul ((continuous_const.mul continuous_fst).sub
        (continuous_const.mul continuous_snd))).prodMk
        (continuous_const.mul ((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd))) }

@[simp]
theorem linearEquivOfDetNeZero_apply (P : Matrix (Fin 2) (Fin 2) ℝ) (hdet : P.det ≠ 0)
    (v : ℝ × ℝ) :
    linearEquivOfDetNeZero P hdet v = (P 0 0 * v.1 + P 0 1 * v.2, P 1 0 * v.1 + P 1 1 * v.2) :=
  rfl

@[simp]
theorem linearEquivOfDetNeZero_symm_apply (P : Matrix (Fin 2) (Fin 2) ℝ) (hdet : P.det ≠ 0)
    (w : ℝ × ℝ) :
    (linearEquivOfDetNeZero P hdet).symm w =
      (P.det⁻¹ * (P 1 1 * w.1 - P 0 1 * w.2), P.det⁻¹ * (-P 1 0 * w.1 + P 0 0 * w.2)) :=
  rfl

private lemma linearConj_of_matrix_eq (M N P : Matrix (Fin 2) (Fin 2) ℝ) (hdet : P.det ≠ 0)
    (hMP : M * P = P * N) :
    ∀ v : ℝ × ℝ,
      (linearEquivOfDetNeZero P hdet).symm (matToPlanarCLM M (linearEquivOfDetNeZero P hdet v)) =
        matToPlanarCLM N v := by
  intro v
  apply (linearEquivOfDetNeZero P hdet).injective
  rw [(linearEquivOfDetNeZero P hdet).apply_symm_apply]
  have h00 := congrFun (congrFun hMP 0) 0
  have h01 := congrFun (congrFun hMP 0) 1
  have h10 := congrFun (congrFun hMP 1) 0
  have h11 := congrFun (congrFun hMP 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  ext <;> dsimp [linearEquivOfDetNeZero, matToPlanarCLM]
  · linear_combination v.1 * h00 + v.2 * h01
  · linear_combination v.1 * h10 + v.2 * h11

/-- Matrix similarity `M * P = P * N` yields linear conjugacy of `matToPlanarCLM M` and
`matToPlanarCLM N` via `(linearEquivOfDetNeZero P hdet).symm`. -/
theorem linearConj_symm_of_matrix_eq (M N P : Matrix (Fin 2) (Fin 2) ℝ) (hdet : P.det ≠ 0)
    (hMP : M * P = P * N) :
    ∀ w : ℝ × ℝ,
      (linearEquivOfDetNeZero P hdet).symm (matToPlanarCLM M w) =
        matToPlanarCLM N ((linearEquivOfDetNeZero P hdet).symm w) := by
  intro w
  simpa only [(linearEquivOfDetNeZero P hdet).apply_symm_apply] using
    linearConj_of_matrix_eq M N P hdet hMP ((linearEquivOfDetNeZero P hdet).symm w)

/-- Diagonalization of a real $2 \times 2$ matrix with positive discriminant
$\mathrm{tr}(M)^2 - 4\det(M) > 0$. -/
theorem exists_diag_matrix_conj {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdisc : 0 < M.trace ^ 2 - 4 * M.det) :
    let lam₁ : ℝ := (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
    let lam₂ : ℝ := (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det ≠ 0 ∧ M * P = P * Matrix.diagonal ![lam₁, lam₂] := by
  intro lam₁ lam₂
  have hsq : Real.sqrt (M.trace ^ 2 - 4 * M.det) ^ 2 = M.trace ^ 2 - 4 * M.det :=
    Real.sq_sqrt hdisc.le
  have hsqrt_pos : 0 < Real.sqrt (M.trace ^ 2 - 4 * M.det) := Real.sqrt_pos.mpr hdisc
  have hne : lam₁ ≠ lam₂ := by dsimp [lam₁, lam₂]; linarith
  have htr : M 0 0 + M 1 1 = M.trace := (Matrix.trace_fin_two M).symm
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = M.det := (Matrix.det_fin_two M).symm
  have hchar₁ : lam₁ ^ 2 - M.trace * lam₁ + M.det = 0 := by
    dsimp [lam₁]; linear_combination (1 / 4 : ℝ) * hsq
  have hchar₂ : lam₂ ^ 2 - M.trace * lam₂ + M.det = 0 := by
    dsimp [lam₂]; linear_combination (1 / 4 : ℝ) * hsq
  by_cases h01 : M 0 1 ≠ 0
  · refine ⟨!![M 0 1, M 0 1; lam₁ - M 0 0, lam₂ - M 0 0], ?_, ?_⟩
    · rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      intro h0
      exact hne (by
        have hmul : M 0 1 * (lam₂ - lam₁) = 0 := by linear_combination h0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h01) |>.symm)
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · ring
      · linear_combination -hdet - hchar₁ + lam₁ * htr
      · linear_combination -hdet - hchar₂ + lam₂ * htr
  · push Not at h01
    simp only [h01, zero_mul, sub_zero] at hdet
    by_cases h10 : M 1 0 ≠ 0
    · refine ⟨!![lam₁ - M 1 1, lam₂ - M 1 1; M 1 0, M 1 0], ?_, ?_⟩
      · rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        intro h0
        exact hne (by
          have hmul : M 1 0 * (lam₁ - lam₂) = 0 := by linear_combination h0
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h10))
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, h01]
        · linear_combination -hdet - hchar₁ + lam₁ * htr
        · linear_combination -hdet - hchar₂ + lam₂ * htr
        · ring
        · ring
    · push Not at h10
      have hdisc_eq : (M 0 0 - M 1 1) ^ 2 = M.trace ^ 2 - 4 * M.det := by
        linear_combination (M 0 0 + M 1 1 + M.trace) * htr - 4 * hdet
      rcases le_or_gt (M 1 1) (M 0 0) with hle | hgt
      · have hsqrt_eq : Real.sqrt (M.trace ^ 2 - 4 * M.det) = M 0 0 - M 1 1 := by
          rw [← hdisc_eq, Real.sqrt_sq (sub_nonneg.mpr hle)]
        have hlam₁ : lam₁ = M 0 0 := by dsimp [lam₁]; linarith
        have hlam₂ : lam₂ = M 1 1 := by dsimp [lam₂]; linarith
        refine ⟨1, by simp, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, hlam₁, hlam₂]
      · have hsqrt_eq : Real.sqrt (M.trace ^ 2 - 4 * M.det) = M 1 1 - M 0 0 := by
          rw [← hdisc_eq, ← neg_sub, neg_sq, Real.sqrt_sq (sub_nonneg.mpr hgt.le)]
        have hlam₁ : lam₁ = M 1 1 := by dsimp [lam₁]; linarith
        have hlam₂ : lam₂ = M 0 0 := by dsimp [lam₂]; linarith
        refine ⟨!![0, 1; 1, 0], by rw [Matrix.det_fin_two]; norm_num, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, hlam₁, hlam₂]

private noncomputable def signedPowHomeo (p : ℝ) (hp : 0 < p) : ℝ ≃ₜ ℝ where
  toFun x := if 0 ≤ x then x ^ p else -((-x) ^ p)
  invFun y := if 0 ≤ y then y ^ p⁻¹ else -((-y) ^ p⁻¹)
  left_inv x := by
    dsimp only
    split_ifs with hx1 hx2 hx3
    · exact Real.rpow_rpow_inv hx1 hp.ne'
    · exfalso; exact hx2 (Real.rpow_nonneg hx1 p)
    · exfalso
      have hpos : 0 < (-x) ^ p := Real.rpow_pos_of_pos (neg_pos.mpr (not_le.mp hx1)) p
      linarith
    · rw [neg_neg, Real.rpow_rpow_inv (neg_nonneg.mpr (not_le.mp hx1).le) hp.ne', neg_neg]
  right_inv y := by
    have hpinv : 0 < p⁻¹ := inv_pos.mpr hp
    dsimp only
    split_ifs with hy1 hy2 hy3
    · exact Real.rpow_inv_rpow hy1 hp.ne'
    · exfalso; exact hy2 (Real.rpow_nonneg hy1 p⁻¹)
    · exfalso
      have hpos : 0 < (-y) ^ p⁻¹ := Real.rpow_pos_of_pos (neg_pos.mpr (not_le.mp hy1)) p⁻¹
      linarith
    · rw [neg_neg, Real.rpow_inv_rpow (neg_nonneg.mpr (not_le.mp hy1).le) hp.ne', neg_neg]
  continuous_toFun := by
    have h1 : Continuous fun x : ℝ ↦ x ^ p :=
      (continuous_id : Continuous fun x : ℝ ↦ x).rpow_const fun _ ↦ Or.inr hp.le
    have h2 : Continuous fun x : ℝ ↦ -((-x) ^ p) :=
      (continuous_id.neg.rpow_const fun _ ↦ Or.inr hp.le).neg
    refine Continuous.if ?_ h1 h2
    intro a ha
    have ha0 : a = 0 := by
      change a ∈ frontier (Ici (0 : ℝ)) at ha
      rw [frontier_Ici] at ha
      exact Set.mem_singleton_iff.mp ha
    simp [ha0, Real.zero_rpow hp.ne']
  continuous_invFun := by
    have hpinv : 0 < p⁻¹ := inv_pos.mpr hp
    have h1 : Continuous fun y : ℝ ↦ y ^ p⁻¹ :=
      (continuous_id : Continuous fun y : ℝ ↦ y).rpow_const fun _ ↦ Or.inr hpinv.le
    have h2 : Continuous fun y : ℝ ↦ -((-y) ^ p⁻¹) :=
      (continuous_id.neg.rpow_const fun _ ↦ Or.inr hpinv.le).neg
    refine Continuous.if ?_ h1 h2
    intro a ha
    have ha0 : a = 0 := by
      change a ∈ frontier (Ici (0 : ℝ)) at ha
      rw [frontier_Ici] at ha
      exact Set.mem_singleton_iff.mp ha
    simp [ha0, Real.zero_rpow hpinv.ne']

private lemma signedPowHomeo_zero (p : ℝ) (hp : 0 < p) : signedPowHomeo p hp 0 = 0 := by
  dsimp [signedPowHomeo]
  simp [Real.zero_rpow hp.ne']

/-- A solution of the scalar linear ODE `g'(t) = c * g(t)` on an open convex interval `I`
either vanishes identically on `I` or is nowhere zero on `I`. -/
theorem linear_ode_const_or_ne_zero {I : Set ℝ} (hI_open : IsOpen I) (hI : Convex ℝ I)
    {g : ℝ → ℝ} {c : ℝ} (hg : ∀ t ∈ I, HasDerivAt g (c * g t) t) :
    (∀ t ∈ I, g t = 0) ∨ (∀ t ∈ I, g t ≠ 0) := by
  by_cases hex : ∃ t₀ ∈ I, g t₀ = 0
  · obtain ⟨t₀, ht₀, hg0⟩ := hex
    left
    intro t ht
    let h : ℝ → ℝ := fun s ↦ Real.exp (-c * s) * g s
    have hh : ∀ s ∈ I, HasDerivAt h 0 s := fun s hs ↦ by
      have h1 : HasDerivAt (fun u ↦ Real.exp (-c * u)) (Real.exp (-c * s) * (-c * 1)) s :=
        ((hasDerivAt_id s).const_mul (-c)).exp
      convert h1.mul (hg s hs) using 1
      ring
    have hconst : h t = h t₀ := hI.is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hh s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hh s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (hI_open.uniqueDiffWithinAt hs)]
        simp)
      ht ht₀
    dsimp [h] at hconst
    rw [hg0, mul_zero] at hconst
    exact (mul_eq_zero.mp hconst).resolve_left (Real.exp_ne_zero _)
  · push Not at hex
    exact Or.inr hex

private lemma hasDerivAt_signedPowHomeo_of_ode {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {g : ℝ → ℝ} {p c s₀ : ℝ} (hp : 0 < p) (hcs : s₀ ∈ I)
    (hg : ∀ t ∈ I, HasDerivAt g (c * g t) t) :
    HasDerivAt (fun t ↦ signedPowHomeo p hp (g t)) (p * c * signedPowHomeo p hp (g s₀)) s₀ := by
  rcases linear_ode_const_or_ne_zero hI_open hI_conv hg with hzero | hne
  · have hev : (fun t ↦ signedPowHomeo p hp (g t)) =ᶠ[𝓝 s₀] fun _ ↦ 0 := by
      filter_upwards [hI_open.mem_nhds hcs] with t ht
      rw [hzero t ht, signedPowHomeo_zero]
    rw [hzero s₀ hcs, signedPowHomeo_zero, mul_zero]
    exact (hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq hev
  · have hs0_ne : g s₀ ≠ 0 := hne s₀ hcs
    rcases lt_or_gt_of_ne hs0_ne with hneg | hpos
    · have hev : (fun t ↦ signedPowHomeo p hp (g t)) =ᶠ[𝓝 s₀] fun t ↦ -((-g t) ^ p) := by
        have hlt : ∀ᶠ t in 𝓝 s₀, g t < 0 := (hg s₀ hcs).continuousAt.eventually (gt_mem_nhds hneg)
        filter_upwards [hlt] with t ht
        dsimp [signedPowHomeo]
        simp [not_le.mpr ht]
      have hrpow := ((hg s₀ hcs).neg.rpow_const (p := p) (Or.inl (neg_ne_zero.mpr hs0_ne))).neg
      have hval : -(-(c * g s₀) * p * (-g s₀) ^ (p - 1)) =
          p * c * signedPowHomeo p hp (g s₀) := by
        dsimp [signedPowHomeo]
        simp only [not_le.mpr hneg, ↓reduceIte]
        have hsplit : (-g s₀) ^ p = (-g s₀) ^ (p - 1) * (-g s₀) := by
          conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add (neg_pos.mpr hneg),
            Real.rpow_one]
        rw [hsplit]; ring
      exact (hrpow.congr_deriv hval).congr_of_eventuallyEq hev
    · have hev : (fun t ↦ signedPowHomeo p hp (g t)) =ᶠ[𝓝 s₀] fun t ↦ (g t) ^ p := by
        have hgt : ∀ᶠ t in 𝓝 s₀, 0 < g t := (hg s₀ hcs).continuousAt.eventually (lt_mem_nhds hpos)
        filter_upwards [hgt] with t ht
        dsimp [signedPowHomeo]
        simp [ht.le]
      have hrpow := (hg s₀ hcs).rpow_const (p := p) (Or.inl hs0_ne)
      have hval : (c * g s₀) * p * g s₀ ^ (p - 1) = p * c * signedPowHomeo p hp (g s₀) := by
        dsimp [signedPowHomeo]
        simp only [hpos.le, ↓reduceIte]
        have hsplit : g s₀ ^ p = g s₀ ^ (p - 1) * g s₀ := by
          conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
        rw [hsplit]; ring
      exact (hrpow.congr_deriv hval).congr_of_eventuallyEq hev

/-- Topological equivalence of any diagonal saddle `diag(lam₁, lam₂)` (`lam₁ > 0 > lam₂`) to
`stdSaddleField`. -/
theorem diag_saddle_equiv_stdSaddle {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : lam₂ < 0) :
    LocallyTopologicallyEquivalentAt (matToPlanarCLM (Matrix.diagonal ![lam₁, lam₂])) 0
      stdSaddleField 0 := by
  have hp₁ : 0 < lam₁⁻¹ := inv_pos.mpr h1
  have hp₂ : 0 < (-lam₂)⁻¹ := inv_pos.mpr (neg_pos.mpr h2)
  let h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    (signedPowHomeo lam₁⁻¹ hp₁).prodCongr (signedPowHomeo (-lam₂)⁻¹ hp₂)
  refine ⟨univ, univ, h, Homeomorph.refl ℝ, isOpen_univ, isOpen_univ, mem_univ 0, mem_univ 0,
    Prod.ext (signedPowHomeo_zero _ _) (signedPowHomeo_zero _ _),
    image_univ_of_surjective h.surjective, strictMono_id, rfl, ?_, ?_⟩
  · intro I γ ⟨hI_open, hI_conv⟩ ⟨hγd, _⟩
    simp only [Homeomorph.refl_symm, Homeomorph.refl_apply, image_id]
    refine ⟨fun s hs ↦ ?_, mapsTo_univ _ _⟩
    have h1d : ∀ t ∈ I, HasDerivAt (fun u ↦ (γ u).1) (lam₁ * (γ t).1) t := fun t ht ↦
      (hasFDerivAt_fst.comp_hasDerivAt t (hγd t ht)).congr_deriv (by simp [matToPlanarCLM])
    have h2d : ∀ t ∈ I, HasDerivAt (fun u ↦ (γ u).2) (lam₂ * (γ t).2) t := fun t ht ↦
      (hasFDerivAt_snd.comp_hasDerivAt t (hγd t ht)).congr_deriv (by simp [matToPlanarCLM])
    have hd1 : HasDerivAt (fun u ↦ signedPowHomeo lam₁⁻¹ hp₁ (γ u).1)
        (stdSaddleField (h (γ s))).1 s :=
      (hasDerivAt_signedPowHomeo_of_ode hI_open hI_conv hp₁ hs h1d).congr_deriv
        (by simp only [h, Homeomorph.coe_prodCongr, Prod.map_fst, stdSaddleField_apply,
          inv_mul_cancel₀ h1.ne', one_mul])
    have hd2 : HasDerivAt (fun u ↦ signedPowHomeo (-lam₂)⁻¹ hp₂ (γ u).2)
        (stdSaddleField (h (γ s))).2 s :=
      (hasDerivAt_signedPowHomeo_of_ode hI_open hI_conv hp₂ hs h2d).congr_deriv
        (by simp only [h, Homeomorph.coe_prodCongr, Prod.map_snd, stdSaddleField_apply,
          inv_neg, neg_mul, inv_mul_cancel₀ h2.ne, one_mul])
    dsimp [h]
    exact hd1.prodMk hd2
  · intro J η ⟨hJ_open, hJ_conv⟩ ⟨hηd, _⟩
    simp only [Homeomorph.refl_symm, Homeomorph.refl_apply, image_id]
    refine ⟨fun s hs ↦ ?_, mapsTo_univ _ _⟩
    have h1d : ∀ t ∈ J, HasDerivAt (fun u ↦ (η u).1) ((1 : ℝ) * (η t).1) t := fun t ht ↦
      (hasFDerivAt_fst.comp_hasDerivAt t (hηd t ht)).congr_deriv (by simp [stdSaddleField_apply])
    have h2d : ∀ t ∈ J, HasDerivAt (fun u ↦ (η u).2) ((-1 : ℝ) * (η t).2) t := fun t ht ↦
      (hasFDerivAt_snd.comp_hasDerivAt t (hηd t ht)).congr_deriv (by simp [stdSaddleField_apply])
    have hq₁ : 0 < (lam₁⁻¹)⁻¹ := inv_pos.mpr hp₁
    have hq₂ : 0 < ((-lam₂)⁻¹)⁻¹ := inv_pos.mpr hp₂
    have hd1 : HasDerivAt (fun u ↦ signedPowHomeo (lam₁⁻¹)⁻¹ hq₁ (η u).1)
        ((matToPlanarCLM (Matrix.diagonal ![lam₁, lam₂])) (h.symm (η s))).1 s :=
      (hasDerivAt_signedPowHomeo_of_ode hJ_open hJ_conv hq₁ hs h1d).congr_deriv (by
        dsimp [h, signedPowHomeo]
        simp only [Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
          Matrix.cons_val_zero, inv_inv, zero_mul, add_zero]
        ring)
    have hd2 : HasDerivAt (fun u ↦ signedPowHomeo ((-lam₂)⁻¹)⁻¹ hq₂ (η u).2)
        ((matToPlanarCLM (Matrix.diagonal ![lam₁, lam₂])) (h.symm (η s))).2 s :=
      (hasDerivAt_signedPowHomeo_of_ode hJ_open hJ_conv hq₂ hs h2d).congr_deriv (by
        dsimp [h, signedPowHomeo]
        simp only [Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
          Matrix.cons_val_one, Matrix.cons_val_fin_one, inv_inv, zero_mul, zero_add]
        ring)
    dsimp [h]
    exact hd1.prodMk hd2

/-- Topological equivalence of any diagonal attracting node `diag(lam₁, lam₂)` (`lam₁, lam₂ < 0`)
to `stdAttractingNodeField`. -/
theorem diag_attractingNode_equiv_stdAttractingNode {lam₁ lam₂ : ℝ}
    (h1 : lam₁ < 0) (h2 : lam₂ < 0) :
    LocallyTopologicallyEquivalentAt (matToPlanarCLM (Matrix.diagonal ![lam₁, lam₂])) 0
      stdAttractingNodeField 0 := by
  have hp₁ : 0 < (-lam₁)⁻¹ := inv_pos.mpr (neg_pos.mpr h1)
  have hp₂ : 0 < (-lam₂)⁻¹ := inv_pos.mpr (neg_pos.mpr h2)
  let h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    (signedPowHomeo (-lam₁)⁻¹ hp₁).prodCongr (signedPowHomeo (-lam₂)⁻¹ hp₂)
  refine ⟨univ, univ, h, Homeomorph.refl ℝ, isOpen_univ, isOpen_univ, mem_univ 0, mem_univ 0,
    Prod.ext (signedPowHomeo_zero _ _) (signedPowHomeo_zero _ _),
    image_univ_of_surjective h.surjective, strictMono_id, rfl, ?_, ?_⟩
  · intro I γ ⟨hI_open, hI_conv⟩ ⟨hγd, _⟩
    simp only [Homeomorph.refl_symm, Homeomorph.refl_apply, image_id]
    refine ⟨fun s hs ↦ ?_, mapsTo_univ _ _⟩
    have h1d : ∀ t ∈ I, HasDerivAt (fun u ↦ (γ u).1) (lam₁ * (γ t).1) t := fun t ht ↦
      (hasFDerivAt_fst.comp_hasDerivAt t (hγd t ht)).congr_deriv (by simp [matToPlanarCLM])
    have h2d : ∀ t ∈ I, HasDerivAt (fun u ↦ (γ u).2) (lam₂ * (γ t).2) t := fun t ht ↦
      (hasFDerivAt_snd.comp_hasDerivAt t (hγd t ht)).congr_deriv (by simp [matToPlanarCLM])
    have hd1 : HasDerivAt (fun u ↦ signedPowHomeo (-lam₁)⁻¹ hp₁ (γ u).1)
        (stdAttractingNodeField (h (γ s))).1 s :=
      (hasDerivAt_signedPowHomeo_of_ode hI_open hI_conv hp₁ hs h1d).congr_deriv
        (by simp only [h, Homeomorph.coe_prodCongr, Prod.map_fst, stdAttractingNodeField_apply,
          inv_neg, neg_mul, inv_mul_cancel₀ h1.ne, one_mul])
    have hd2 : HasDerivAt (fun u ↦ signedPowHomeo (-lam₂)⁻¹ hp₂ (γ u).2)
        (stdAttractingNodeField (h (γ s))).2 s :=
      (hasDerivAt_signedPowHomeo_of_ode hI_open hI_conv hp₂ hs h2d).congr_deriv
        (by simp only [h, Homeomorph.coe_prodCongr, Prod.map_snd, stdAttractingNodeField_apply,
          inv_neg, neg_mul, inv_mul_cancel₀ h2.ne, one_mul])
    dsimp [h]
    exact hd1.prodMk hd2
  · intro J η ⟨hJ_open, hJ_conv⟩ ⟨hηd, _⟩
    simp only [Homeomorph.refl_symm, Homeomorph.refl_apply, image_id]
    refine ⟨fun s hs ↦ ?_, mapsTo_univ _ _⟩
    have h1d : ∀ t ∈ J, HasDerivAt (fun u ↦ (η u).1) ((-1 : ℝ) * (η t).1) t := fun t ht ↦
      (hasFDerivAt_fst.comp_hasDerivAt t (hηd t ht)).congr_deriv
        (by simp [stdAttractingNodeField_apply])
    have h2d : ∀ t ∈ J, HasDerivAt (fun u ↦ (η u).2) ((-1 : ℝ) * (η t).2) t := fun t ht ↦
      (hasFDerivAt_snd.comp_hasDerivAt t (hηd t ht)).congr_deriv
        (by simp [stdAttractingNodeField_apply])
    have hq₁ : 0 < ((-lam₁)⁻¹)⁻¹ := inv_pos.mpr hp₁
    have hq₂ : 0 < ((-lam₂)⁻¹)⁻¹ := inv_pos.mpr hp₂
    have hd1 : HasDerivAt (fun u ↦ signedPowHomeo ((-lam₁)⁻¹)⁻¹ hq₁ (η u).1)
        ((matToPlanarCLM (Matrix.diagonal ![lam₁, lam₂])) (h.symm (η s))).1 s :=
      (hasDerivAt_signedPowHomeo_of_ode hJ_open hJ_conv hq₁ hs h1d).congr_deriv (by
        dsimp [h, signedPowHomeo]
        simp only [Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
          Matrix.cons_val_zero, inv_inv, zero_mul, add_zero]
        ring)
    have hd2 : HasDerivAt (fun u ↦ signedPowHomeo ((-lam₂)⁻¹)⁻¹ hq₂ (η u).2)
        ((matToPlanarCLM (Matrix.diagonal ![lam₁, lam₂])) (h.symm (η s))).2 s :=
      (hasDerivAt_signedPowHomeo_of_ode hJ_open hJ_conv hq₂ hs h2d).congr_deriv (by
        dsimp [h, signedPowHomeo]
        simp only [Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
          Matrix.cons_val_one, Matrix.cons_val_fin_one, inv_inv, zero_mul, zero_add]
        ring)
    dsimp [h]
    exact hd1.prodMk hd2

end PaperLib.Dynamics
