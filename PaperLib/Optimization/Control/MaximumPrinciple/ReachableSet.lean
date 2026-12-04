/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.ODE.Inhomogeneous

/-!
# Convexity and Hyperplane Separation of Linear Reachable Sets and Bang-Bang Witnesses

This module establishes the geometry of continuous-time linear reachable sets in real Hilbert
spaces along piecewise-`C¹` trajectories and concrete bang-bang switching examples on `[0, 1]`,
all proved under standard Lean axioms:

- **Linear reachable sets (`PaperLib.Optimization.Control.linearReachableSet`)**: monotonicity in
  the control constraint set (`PaperLib.Optimization.Control.linearReachableSet_mono`), convexity
  under convex control constraints (`PaperLib.Optimization.Control.convex_linearReachableSet`), and
  nonemptiness on complete Hilbert spaces
  (`PaperLib.Optimization.Control.nonempty_linearReachableSet`).
- **Backward adjoint Duhamel pairing and separation**: backward adjoint exponential identity
  (`PaperLib.Optimization.Control.inner_adjoint_exp_add_integral_eq`), geometric Hahn–Banach
  hyperplane separation via `exp ((b - t) • A.adjoint) η`
  (`PaperLib.Optimization.Control.exists_adjoint_hyperplane_separating_linearReachableSet`), and
  equivalence between terminal pairing maximization and linear control integral maximization:
`PaperLib.Optimization.Control.forall_inner_le_iff_forall_integral_inner_le_of_linearReachableSet`.
- **Concrete scalar bang-bang and tent-switching examples on `[0, 1]`**: optimality of the
  constant bang-bang process `(t ↦ t, t ↦ 1)` over the piecewise-`C¹` tent switching control
  `t ↦ min t (1 - t)`, infeasibility of `u = 2`, exact identification of the scalar unit
  reachable set `[-1, 1]`, and strict margin-`1` separation from `z = 2`.

## Main definitions

- `PaperLib.Optimization.Control.linearReachableSet`: piecewise-`C¹` reachable set at time `b` for
  the autonomous linear control system `x' = A x + B u` on `[a, b]` starting at `x₀` with
  `Ω`-valued controls.

## Main results

- `PaperLib.Optimization.Control.linearReachableSet_def`,
  `PaperLib.Optimization.Control.mem_linearReachableSet_iff`,
  `PaperLib.Optimization.Control.linearReachableSet_mono`,
  `PaperLib.Optimization.Control.convex_linearReachableSet`,
  `PaperLib.Optimization.Control.nonempty_linearReachableSet`: membership, monotonicity, convexity,
  and nonemptiness of continuous-time linear reachable sets.
- `PaperLib.Optimization.Control.inner_adjoint_exp_add_integral_eq`,
  `PaperLib.Optimization.Control.exists_adjoint_hyperplane_separating_linearReachableSet`, and
`PaperLib.Optimization.Control.forall_inner_le_iff_forall_integral_inner_le_of_linearReachableSet`:
  backward adjoint pairing identity, maximal-reachability hyperplane separation, and terminal vs.
  control-integral maximization equivalence.
- `PaperLib.Optimization.Control.isPiecewiseAdmissibleProcess_bangBangOpt`,
  `PaperLib.Optimization.Control.isPiecewiseC1On_tentSwitch`,
  `PaperLib.Optimization.Control.isPiecewiseAdmissibleProcess_tentSwitch`,
  `PaperLib.Optimization.Control.not_isPiecewiseAdmissibleProcess_bangBangInvalid`,
  `PaperLib.Optimization.Control.exists_isPiecewiseAdmissibleProcess_and_not`,
  `PaperLib.Optimization.Control.bolzaCost_bangBangOpt_eq`,
  `PaperLib.Optimization.Control.bolzaCost_tentSwitch_eq`,
  `PaperLib.Optimization.Control.bolzaCost_bangBangOpt_lt_tentSwitch`,
  `PaperLib.Optimization.Control.bolzaCost_bangBangOpt_le_of_admissible`,
  `PaperLib.Optimization.Control.linearReachableSet_scalar_unit`,
  `PaperLib.Optimization.Control.scalar_unit_separated_from_two`: concrete bang-bang, tent
  switching, reachable-set identification, and hyperplane-separation theorems on `[0, 1]`.

## References

* L. S. Pontryagin, V. G. Boltyanskii, R. V. Gamkrelidze, and E. F. Mishchenko,
  *The Mathematical Theory of Optimal Processes*, Interscience Publishers, John Wiley & Sons, 1962,
  Ch. I & Ch. III.
* E. B. Lee and L. Markus, *Foundations of Optimal Control Theory*, John Wiley & Sons, 1967, Ch. 2.
* [W. Rudin, *Functional Analysis*][rudin1991], 2nd ed., McGraw-Hill, 1991, Ch. 3,
  ISBN 0-07-054236-8, Zbl 0867.46001.
* [B. Simon, *Convexity: An Analytic Viewpoint*][simon2011], Cambridge University Press, 2011,
  doi:10.1017/CBO9780511910135.
* [S. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004], Cambridge University
  Press, 2004, ISBN 978-0-521-83378-3.
* [T. Hytönen, J. van Neerven, M. Veraar, and L. Weis,
  *Analysis in Banach Spaces*][Hytonen_VanNeerven_Veraar_Wies_2016], Springer Cham, 2016,
  ISBN 978-3-319-48520-1, doi:10.1007/978-3-319-48520-1.

## Tags

optimal control, reachable set, Pontryagin maximum principle, hyperplane separation, bang-bang
-/

public section

open MeasureTheory NormedSpace Set
open Dynamics

namespace PaperLib.Optimization.Control

/-! ### Convexity and hyperplane separation of continuous-time linear reachable sets -/

section ReachableSet

/-- The **piecewise-`C¹` reachable set** at time `b` for the autonomous linear control system
`x' = A x + B u` on `[a, b]` starting at `x₀` with `Ω`-valued controls. -/
@[expose]
def linearReachableSet {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) (Ω : Set U) (a b : ℝ) (x₀ : H) : Set H :=
  {y : H | ∃ (x : ℝ → H) (u : ℝ → U),
    IsPiecewiseAdmissibleProcess (fun _ x u ↦ A x + B u) (fun _ _ _ ↦ 0) Ω a b x₀ x u ∧ x b = y}

/-- Definitional unfolding of `PaperLib.Optimization.Control.linearReachableSet`. -/
lemma linearReachableSet_def {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) (Ω : Set U) (a b : ℝ) (x₀ : H) :
    linearReachableSet A B Ω a b x₀ =
      {y : H | ∃ (x : ℝ → H) (u : ℝ → U),
        IsPiecewiseAdmissibleProcess (fun _ x u ↦ A x + B u) (fun _ _ _ ↦ 0) Ω a b x₀ x u ∧
          x b = y} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.Control.linearReachableSet`. -/
lemma mem_linearReachableSet_iff {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : H →L[ℝ] H} {B : U →L[ℝ] H} {Ω : Set U} {a b : ℝ} {x₀ y : H} :
    y ∈ linearReachableSet A B Ω a b x₀ ↔
      ∃ (x : ℝ → H) (u : ℝ → U),
        IsPiecewiseAdmissibleProcess (fun _ x u ↦ A x + B u) (fun _ _ _ ↦ 0) Ω a b x₀ x u ∧
          x b = y :=
  Iff.rfl

/-- Monotonicity of `PaperLib.Optimization.Control.linearReachableSet` under inclusion of the
control constraint set `Ω₁ ⊆ Ω₂`. -/
@[gcongr]
theorem linearReachableSet_mono {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : H →L[ℝ] H} {B : U →L[ℝ] H} {Ω₁ Ω₂ : Set U} (hΩ : Ω₁ ⊆ Ω₂) (a b : ℝ) (x₀ : H) :
    linearReachableSet A B Ω₁ a b x₀ ⊆ linearReachableSet A B Ω₂ a b x₀ := by
  rintro y ⟨x, u, hadm, rfl⟩
  obtain ⟨hx_a, hx_cont, hu_mem, hf_int, hL_int, F, hdx⟩ :=
    isPiecewiseAdmissibleProcess_iff.mp hadm
  exact ⟨x, u, isPiecewiseAdmissibleProcess_iff.mpr
    ⟨hx_a, hx_cont, fun t ht ↦ hΩ (hu_mem t ht), hf_int, hL_int, F, hdx⟩, rfl⟩

/-- **Convexity of linear reachable sets.** If the control constraint set `Ω ⊆ U` is convex, then
`linearReachableSet A B Ω a b x₀` is a convex subset of `H`. -/
theorem convex_linearReachableSet
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) {Ω : Set U} (hΩ : Convex ℝ Ω) (a b : ℝ) (x₀ : H) :
    Convex ℝ (linearReachableSet A B Ω a b x₀) := by
  classical
  rintro y₁ ⟨x₁, u₁, hadm₁, rfl⟩ y₂ ⟨x₂, u₂, hadm₂, rfl⟩ α β hα hβ hαβ
  obtain ⟨hx₁_a, hx₁_cont, hu₁_mem, hf₁_int, -, F₁, hdx₁⟩ :=
    isPiecewiseAdmissibleProcess_iff.mp hadm₁
  obtain ⟨hx₂_a, hx₂_cont, hu₂_mem, hf₂_int, -, F₂, hdx₂⟩ :=
    isPiecewiseAdmissibleProcess_iff.mp hadm₂
  let x : ℝ → H := fun t ↦ α • x₁ t + β • x₂ t
  let u : ℝ → U := fun t ↦ α • u₁ t + β • u₂ t
  refine ⟨x, u, isPiecewiseAdmissibleProcess_iff.mpr
    ⟨?_, ?_, ?_, ?_, intervalIntegrable_const, F₁ ∪ F₂, ?_⟩, rfl⟩
  · dsimp [x]; rw [hx₁_a, hx₂_a, ← add_smul, hαβ, one_smul]
  · exact (hx₁_cont.const_smul α).add (hx₂_cont.const_smul β)
  · exact fun t ht ↦ hΩ (hu₁_mem t ht) (hu₂_mem t ht) hα hβ hαβ
  · refine ((hf₁_int.smul α).add (hf₂_int.smul β)).congr fun t _ ↦ ?_
    dsimp only [Pi.smul_apply, x, u]
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    module
  · intro t ht
    have hlin : A (x t) + B (u t) =
        α • (A (x₁ t) + B (u₁ t)) + β • (A (x₂ t) + B (u₂ t)) := by
      dsimp [x, u]; rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]; module
    rw [hlin]
    exact (HasDerivAt.const_smul α
      (hdx₁ t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left F₂ h))⟩)).add
      (HasDerivAt.const_smul β
        (hdx₂ t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right F₁ h))⟩))

/-- **Nonemptiness of linear reachable sets.** On a complete real Hilbert space `H`, if `Ω` is
nonempty, then `linearReachableSet A B Ω a b x₀` is nonempty (witnessed by the global solution of
`x' = A x + B u₀` for any constant control `u₀ ∈ Ω`). -/
theorem nonempty_linearReachableSet
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) {Ω : Set U} (hΩ : Ω.Nonempty) (a b : ℝ) (x₀ : H) :
    (linearReachableSet A B Ω a b x₀).Nonempty := by
  obtain ⟨u₀, hu₀⟩ := hΩ
  obtain ⟨x, ⟨hx_a, hdx⟩, -⟩ :=
    A.existsUnique_hasDerivAt_add (f := fun _ ↦ B u₀) continuous_const x₀ a
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hdx t).continuousAt
  refine ⟨x b, x, fun _ ↦ u₀, isPiecewiseAdmissibleProcess_iff.mpr ⟨hx_a, hx_cont.continuousOn,
    fun _ _ ↦ hu₀, ((A.continuous.comp hx_cont).add continuous_const).intervalIntegrable a b,
    intervalIntegrable_const, ∅, fun t _ ↦ hdx t⟩, rfl⟩

private lemma hasDerivAt_backward_adjoint_exp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (b : ℝ) (η : H) (t : ℝ) :
    HasDerivAt (fun s ↦ exp ((b - s) • A.adjoint) η)
      (-(A.adjoint (exp ((b - t) • A.adjoint) η))) t := by
  have happ := ((hasDerivAt_exp_smul_const' A.adjoint (b - t)).scomp t
    ((hasDerivAt_id t).const_sub b)).clm_apply (hasDerivAt_const t η)
  simpa using happ

/-- **Backward adjoint Duhamel pairing identity.** Along `p t = exp ((b - t) • A.adjoint) η`, every
piecewise admissible linear process `(x, u)` on `[a, b]` (`a ≤ b`) satisfies
`inner ℝ (p a) x₀ + ∫ t in a..b, inner ℝ (p t) (B (u t)) = inner ℝ η (x b)`. -/
theorem inner_adjoint_exp_add_integral_eq
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : H →L[ℝ] H} {B : U →L[ℝ] H} {Ω : Set U} {a b : ℝ} (hab : a ≤ b) {x₀ : H} (η : H)
    {x : ℝ → H} {u : ℝ → U}
    (hadm : IsPiecewiseAdmissibleProcess (fun _ x u ↦ A x + B u) (fun _ _ _ ↦ 0) Ω a b x₀ x u) :
    let p : ℝ → H := fun t ↦ exp ((b - t) • A.adjoint) η
    inner ℝ (p a) x₀ + (∫ t in a..b, inner ℝ (p t) (B (u t))) = inner ℝ η (x b) := by
  obtain ⟨hx_a, hx_cont, -, hf_int, -, F, hdx⟩ := isPiecewiseAdmissibleProcess_iff.mp hadm
  intro p
  have hp_deriv : ∀ t : ℝ, HasDerivAt p (-(A.adjoint (p t))) t :=
    hasDerivAt_backward_adjoint_exp A b η
  have hp_cont : Continuous p := continuous_iff_continuousAt.mpr fun t ↦ (hp_deriv t).continuousAt
  have hp'_int : IntervalIntegrable (fun t ↦ -(A.adjoint (p t))) volume a b :=
    (A.adjoint.continuous.comp hp_cont).neg.intervalIntegrable a b
  have hibp := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset
    hab hx_cont hp_cont.continuousOn hf_int hp'_int hdx (fun t _ ↦ hp_deriv t)
  have hp_b : p b = η := by simp [p]
  rw [hp_b, hx_a] at hibp
  have hpoint (t : ℝ) :
      inner ℝ (p t) (A (x t) + B (u t)) + inner ℝ (-(A.adjoint (p t))) (x t) =
        inner ℝ (p t) (B (u t)) := by
    rw [inner_add_right, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]; ring
  simp_rw [hpoint] at hibp
  linarith

/-- **Maximal-reachability adjoint hyperplane separation.** Let `H` be a complete real Hilbert
space, `a ≤ b`, `Ω ⊆ U` nonempty and convex, and `z ∉ closure (linearReachableSet A B Ω a b x₀)`.
Then there exist `η : H` (`η ≠ 0`) and `γ > 0` such that along `p t = exp ((b - t) • A.adjoint) η`
(`p b = η`, `p' t = -A.adjoint (p t)`), every piecewise admissible `(x, u)` satisfies
`inner ℝ (p a) x₀ + ∫ t in a..b, inner ℝ (p t) (B (u t)) = inner ℝ η (x b)` and
`inner ℝ η (x b) ≤ inner ℝ η z - γ`. -/
theorem exists_adjoint_hyperplane_separating_linearReachableSet
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : H →L[ℝ] H} {B : U →L[ℝ] H} {Ω : Set U} {a b : ℝ} (hab : a ≤ b)
    (hΩ_conv : Convex ℝ Ω) (hΩ_ne : Ω.Nonempty) {x₀ z : H}
    (hz : z ∉ closure (linearReachableSet A B Ω a b x₀)) :
    ∃ (η : H) (γ : ℝ), η ≠ 0 ∧ 0 < γ ∧
      let p : ℝ → H := fun t ↦ exp ((b - t) • A.adjoint) η
      p b = η ∧ (∀ t : ℝ, HasDerivAt p (-(A.adjoint (p t))) t) ∧
      ∀ (x : ℝ → H) (u : ℝ → U),
        IsPiecewiseAdmissibleProcess (fun _ x u ↦ A x + B u) (fun _ _ _ ↦ 0) Ω a b x₀ x u →
          inner ℝ (p a) x₀ + (∫ t in a..b, inner ℝ (p t) (B (u t))) = inner ℝ η (x b) ∧
            inner ℝ η (x b) ≤ inner ℝ η z - γ := by
  let R := linearReachableSet A B Ω a b x₀
  have hR_conv : Convex ℝ R := convex_linearReachableSet A B hΩ_conv a b x₀
  have hR_ne : R.Nonempty := nonempty_linearReachableSet A B hΩ_ne a b x₀
  obtain ⟨f, α, hR_lt, hz_gt⟩ :=
    geometric_hahn_banach_closed_point hR_conv.closure isClosed_closure hz
  let η : H := (InnerProductSpace.toDual ℝ H).symm f
  have hη_ne : η ≠ 0 := by
    obtain ⟨y₀, hy₀⟩ := hR_ne
    intro h0
    have hlt : f y₀ < f z := (hR_lt y₀ (subset_closure hy₀)).trans hz_gt
    rw [← InnerProductSpace.toDual_symm_apply, ← InnerProductSpace.toDual_symm_apply] at hlt
    change inner ℝ η y₀ < inner ℝ η z at hlt
    simp [h0] at hlt
  refine ⟨η, f z - α, hη_ne, sub_pos.mpr hz_gt, by simp, hasDerivAt_backward_adjoint_exp A b η,
    fun x u hadm ↦ ⟨inner_adjoint_exp_add_integral_eq hab η hadm, ?_⟩⟩
  have hxb_lt : f (x b) < α := hR_lt (x b) (subset_closure ⟨x, u, hadm, rfl⟩)
  have hη_xb : inner ℝ η (x b) = f (x b) := InnerProductSpace.toDual_symm_apply
  have hη_z : inner ℝ η z = f z := InnerProductSpace.toDual_symm_apply
  linarith

/-- **Equivalence between terminal pairing maximization and linear control integral maximization.**
For any terminal costate `η : H` and `p t = exp ((b - t) • A.adjoint) η`, an admissible process
`(x_star, u_star)` maximizes `inner ℝ η (x b)` over `linearReachableSet A B Ω a b x₀` if and only if
it maximizes `∫ t in a..b, inner ℝ (p t) (B (u t))` over all piecewise admissible processes. -/
theorem forall_inner_le_iff_forall_integral_inner_le_of_linearReachableSet
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : H →L[ℝ] H} {B : U →L[ℝ] H} {Ω : Set U} {a b : ℝ} (hab : a ≤ b) {x₀ : H} (η : H)
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsPiecewiseAdmissibleProcess (fun _ x u ↦ A x + B u) (fun _ _ _ ↦ 0) Ω a b x₀
      x_star u_star) :
    let p : ℝ → H := fun t ↦ exp ((b - t) • A.adjoint) η
    (∀ y ∈ linearReachableSet A B Ω a b x₀, inner ℝ η y ≤ inner ℝ η (x_star b)) ↔
      ∀ (x : ℝ → H) (u : ℝ → U),
        IsPiecewiseAdmissibleProcess (fun _ x u ↦ A x + B u) (fun _ _ _ ↦ 0) Ω a b x₀ x u →
        (∫ t in a..b, inner ℝ (p t) (B (u t))) ≤ ∫ t in a..b, inner ℝ (p t) (B (u_star t)) := by
  intro p
  have hstar := inner_adjoint_exp_add_integral_eq hab η hadm_star
  refine ⟨fun hmax x u hadm ↦ ?_, fun hmax y ⟨x, u, hadm, hy⟩ ↦ ?_⟩
  · have hx := inner_adjoint_exp_add_integral_eq hab η hadm
    have hle := hmax (x b) ⟨x, u, hadm, rfl⟩
    linarith
  · subst hy
    have hx := inner_adjoint_exp_add_integral_eq hab η hadm
    have hle := hmax x u hadm
    linarith

end ReachableSet

/-! ### Concrete bang-bang maximum-reach and piecewise-`C¹` tent switching examples -/

section BangBangExamples

/-- The bang-bang pair `(t ↦ t, t ↦ 1)` is a piecewise admissible process on `[0, 1]` for scalar
dynamics `f t x u = u`, zero running cost, initial state `0`, and control constraint `[-1, 1]`. -/
theorem isPiecewiseAdmissibleProcess_bangBangOpt :
    IsPiecewiseAdmissibleProcess (fun (_ : ℝ) (_ u : ℝ) ↦ u) (fun _ _ _ ↦ 0)
      (Icc (-1 : ℝ) 1) 0 1 0 (fun t ↦ t) (fun _ ↦ 1) :=
  isPiecewiseAdmissibleProcess_iff.mpr
    ⟨rfl, continuousOn_id, fun _ _ ↦ ⟨by norm_num, le_rfl⟩, intervalIntegrable_const,
      intervalIntegrable_const, ∅, fun t _ ↦ hasDerivAt_id t⟩

/-- The tent trajectory `t ↦ min t (1 - t)` is `TauCeti.IsPiecewiseC1On` on `[0, 1]` with interior
corner breakpoint `{1 / 2}`. -/
theorem isPiecewiseC1On_tentSwitch :
    TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ min t (1 - t)) 0 1 := by
  have h1 : TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ t) 0 (1 / 2) := .of_contDiffOn contDiffOn_id
  have h2 : TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ 1 - t) (1 / 2) 1 :=
    .of_contDiffOn (contDiffOn_const.sub contDiffOn_id)
  refine (h1.if_le h2 (by norm_num) (by norm_num) (by norm_num)).congr fun t _ ↦ ?_
  dsimp only
  by_cases hle : t ≤ 1 / 2
  · rw [ite_eq_left hle, min_eq_left (by linarith)]
  · rw [ite_eq_right hle, min_eq_right (by linarith)]

/-- The tent switching trajectory `t ↦ min t (1 - t)` driven by the bang-bang switching control
`if t ≤ 1 / 2 then 1 else -1` is a piecewise admissible process on `[0, 1]` with breakpoint
`{1 / 2}`. -/
theorem isPiecewiseAdmissibleProcess_tentSwitch :
    IsPiecewiseAdmissibleProcess (fun (_ : ℝ) (_ u : ℝ) ↦ u) (fun _ _ _ ↦ 0)
      (Icc (-1 : ℝ) 1) 0 1 0 (fun t ↦ min t (1 - t))
      (fun t ↦ if t ≤ 1 / 2 then (1 : ℝ) else -1) := by
  refine IsPiecewiseAdmissibleProcess.of_isPiecewiseC1On (by norm_num) (by simp)
    isPiecewiseC1On_tentSwitch (fun t _ ↦ ?_) intervalIntegrable_const
    (F := {(1 / 2 : ℝ)}) (fun t ht ↦ ?_)
  · by_cases hle : t ≤ 1 / 2
    · rw [ite_eq_left hle]; exact ⟨by norm_num, le_rfl⟩
    · rw [ite_eq_right hle]; exact ⟨le_rfl, by norm_num⟩
  · have hne : t ≠ 1 / 2 := by simpa using ht.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_left hlt.le]
      refine ((hasDerivAt_id t).congr_of_eventuallyEq ?_).deriv
      filter_upwards [gt_mem_nhds hlt] with _ hs using min_eq_left (by linarith)
    · rw [ite_eq_right (not_le.mpr hgt)]
      refine (((hasDerivAt_id t).const_sub (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
      filter_upwards [lt_mem_nhds hgt] with _ hs using min_eq_right (by linarith)

/-- Out-of-bounds example: the control `u = 2` with trajectory `t ↦ 2 * t` is **not** a
piecewise admissible process for `Ω = [-1, 1]` on `[0, 1]`. -/
theorem not_isPiecewiseAdmissibleProcess_bangBangInvalid :
    ¬ IsPiecewiseAdmissibleProcess (fun (_ : ℝ) (_ u : ℝ) ↦ u) (fun _ _ _ ↦ 0)
        (Icc (-1 : ℝ) 1) 0 1 0 (fun t ↦ 2 * t) (fun _ ↦ 2) := by
  intro hadm
  have hmem := (isPiecewiseAdmissibleProcess_iff.mp hadm).2.2.1 0 ⟨le_rfl, zero_le_one⟩
  norm_num at hmem

/-- Existence of both a piecewise admissible process and a non-admissible pair for
`Dynamics.IsPiecewiseAdmissibleProcess` on the state space `ℝ` with `Ω = [-1, 1]`. -/
theorem exists_isPiecewiseAdmissibleProcess_and_not :
    (∃ (x u : ℝ → ℝ),
      IsPiecewiseAdmissibleProcess (fun (_ : ℝ) (_ u : ℝ) ↦ u) (fun _ _ _ ↦ 0)
        (Icc (-1 : ℝ) 1) 0 1 0 x u) ∧
    (∃ (x u : ℝ → ℝ),
      ¬ IsPiecewiseAdmissibleProcess (fun (_ : ℝ) (_ u : ℝ) ↦ u) (fun _ _ _ ↦ 0)
          (Icc (-1 : ℝ) 1) 0 1 0 x u) :=
  ⟨⟨_, _, isPiecewiseAdmissibleProcess_bangBangOpt⟩,
   ⟨_, _, not_isPiecewiseAdmissibleProcess_bangBangInvalid⟩⟩

/-- Optimal Bolza cost `-1` of `(t ↦ t, t ↦ 1)` for terminal objective `Φ x = -x` on `[0, 1]`. -/
theorem bolzaCost_bangBangOpt_eq :
    bolzaCost (fun (_ : ℝ) (_ _ : ℝ) ↦ (0 : ℝ)) (fun x : ℝ ↦ -x) 0 1
      (fun t ↦ t) (fun _ ↦ 1) = -1 := by
  simp only [bolzaCost_apply, intervalIntegral.integral_zero, zero_add]

/-- Suboptimal Bolza cost `0` of the tent switching process on `[0, 1]`. -/
theorem bolzaCost_tentSwitch_eq :
    bolzaCost (fun (_ : ℝ) (_ _ : ℝ) ↦ (0 : ℝ)) (fun x : ℝ ↦ -x) 0 1
      (fun t ↦ min t (1 - t)) (fun t ↦ if t ≤ 1 / 2 then (1 : ℝ) else -1) = 0 := by
  simp only [bolzaCost_apply, intervalIntegral.integral_zero, zero_add]
  norm_num

/-- Strict Bolza cost separation `-1 < 0` between the optimal bang-bang control and the tent
switching control on `[0, 1]`. -/
theorem bolzaCost_bangBangOpt_lt_tentSwitch :
    bolzaCost (fun (_ : ℝ) (_ _ : ℝ) ↦ (0 : ℝ)) (fun x : ℝ ↦ -x) 0 1
      (fun t ↦ t) (fun _ ↦ 1) <
    bolzaCost (fun (_ : ℝ) (_ _ : ℝ) ↦ (0 : ℝ)) (fun x : ℝ ↦ -x) 0 1
      (fun t ↦ min t (1 - t)) (fun t ↦ if t ≤ 1 / 2 then (1 : ℝ) else -1) := by
  rw [bolzaCost_bangBangOpt_eq, bolzaCost_tentSwitch_eq]; norm_num

/-- Certification via `bolzaCost_le_of_pontryagin_free_endpoint` (with constant costate `p t = -1`)
that `(t ↦ t, t ↦ 1)` globally minimizes `bolzaCost 0 (-id) 0 1` over all piecewise admissible
processes on `[0, 1]` with `Ω = [-1, 1]`. -/
theorem bolzaCost_bangBangOpt_le_of_admissible {x u : ℝ → ℝ}
    (hadm : IsPiecewiseAdmissibleProcess (fun (_ : ℝ) (_ u : ℝ) ↦ u) (fun _ _ _ ↦ 0)
      (Icc (-1 : ℝ) 1) 0 1 0 x u) :
    -1 ≤ bolzaCost (fun (_ : ℝ) (_ _ : ℝ) ↦ (0 : ℝ)) (fun z : ℝ ↦ -z) 0 1 x u := by
  rw [← bolzaCost_bangBangOpt_eq]
  refine bolzaCost_le_of_pontryagin_free_endpoint zero_le_one
    isPiecewiseAdmissibleProcess_bangBangOpt (p := fun _ ↦ (-1 : ℝ)) (p' := fun _ ↦ (0 : ℝ))
    (F_p := ∅) continuousOn_const intervalIntegrable_const
    (fun t _ ↦ hasDerivAt_const t (-1 : ℝ))
    (fun _ _ v hv ↦ ?_) (fun _ _ _ _ _ ↦ ?_) (fun y ↦ ?_) hadm
  · simp only [pontryaginHamiltonian_apply, RCLike.inner_apply, RCLike.conj_to_real]
    linarith [hv.2]
  · simp only [pontryaginHamiltonian_apply, zero_add, inner_zero_left, sub_self, neg_zero, le_rfl]
  · simp only [RCLike.inner_apply, RCLike.conj_to_real]; linarith

/-- Exact identification of the scalar unit-control reachable set on `[0, 1]`:
`linearReachableSet 0 (ContinuousLinearMap.id ℝ ℝ) (Icc (-1) 1) 0 1 0 = Icc (-1) 1`. -/
theorem linearReachableSet_scalar_unit :
    linearReachableSet (0 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ ℝ)
      (Icc (-1 : ℝ) 1) 0 1 0 = Icc (-1 : ℝ) 1 := by
  ext y
  rw [mem_linearReachableSet_iff]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, u, hadm, rfl⟩
    have hadm' : IsPiecewiseAdmissibleProcess (fun (_ : ℝ) (_ u : ℝ) ↦ u) (fun _ _ _ ↦ 0)
        (Icc (-1 : ℝ) 1) 0 1 0 x u := by
      simpa only [zero_apply, zero_add, ContinuousLinearMap.id_apply] using hadm
    have hupper : -1 ≤ -x 1 := by
      simpa only [bolzaCost_apply, intervalIntegral.integral_zero, zero_add] using
        bolzaCost_bangBangOpt_le_of_admissible hadm'
    have hadm_neg : IsPiecewiseAdmissibleProcess (fun (_ : ℝ) (_ v : ℝ) ↦ v) (fun _ _ _ ↦ 0)
        (Icc (-1 : ℝ) 1) 0 1 0 (fun t ↦ -x t) (fun t ↦ -u t) := by
      obtain ⟨hx0, hxc, hum, hfi, -, F, hdx⟩ := isPiecewiseAdmissibleProcess_iff.mp hadm'
      refine isPiecewiseAdmissibleProcess_iff.mpr
        ⟨by simp [hx0], hxc.neg, fun t ht ↦ ⟨by linarith [(hum t ht).2],
          by linarith [(hum t ht).1]⟩, hfi.neg, intervalIntegrable_const, F,
          fun t ht ↦ (hdx t ht).neg⟩
    have hlower : -1 ≤ -(-x 1) := by
      simpa only [bolzaCost_apply, intervalIntegral.integral_zero, zero_add] using
        bolzaCost_bangBangOpt_le_of_admissible hadm_neg
    exact ⟨by linarith, by linarith⟩
  · refine ⟨fun t ↦ t * y, fun _ ↦ y, isPiecewiseAdmissibleProcess_iff.mpr
      ⟨by simp, (continuous_id.mul continuous_const).continuousOn,
      fun _ _ ↦ hy, by simp, intervalIntegrable_const, ∅,
      fun t _ ↦ ?_⟩, by simp⟩
    simpa using (hasDerivAt_id t).mul_const y

/-- Explicit separation of `z = 2` from the closure of the scalar reachable set on `[0, 1]`
by costate `η = 1` with margin `1`. -/
theorem scalar_unit_separated_from_two :
    (2 : ℝ) ∉ closure (linearReachableSet (0 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ ℝ)
      (Icc (-1 : ℝ) 1) 0 1 0) ∧
    ∀ y ∈ linearReachableSet (0 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ ℝ)
      (Icc (-1 : ℝ) 1) 0 1 0, inner ℝ (1 : ℝ) y ≤ inner ℝ (1 : ℝ) (2 : ℝ) - 1 := by
  rw [linearReachableSet_scalar_unit, isClosed_Icc.closure_eq]
  refine ⟨fun h ↦ by norm_num at h, fun y hy ↦ ?_⟩
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  linarith [hy.2]

end BangBangExamples

end PaperLib.Optimization.Control
