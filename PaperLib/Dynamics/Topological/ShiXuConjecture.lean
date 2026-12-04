/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Topological.AlmostWeakSpecification
public import PaperLib.Dynamics.Topological.ExpansiveActionExt
public import PaperLib.Topology.Dimension.CoveringDimension

/-!
# Quadratic Box-Separation Property and the Shi–Xu Question

This module formalizes the quadratic box-separation property `Dynamics.HasQuadraticBoxSeparation`
for additive `(Fin k → ℤ)`-actions on pseudometric spaces, proves its finite-box witness
characterization, Meyerovitch–Tsukamoto linear box-separation consequence, and metric expansivity
implication on metric spaces, states the open quadratic expansive action question of Enhui Shi and
Hui Xu (*A dynamical argument for a Ramsey property*, 2021, Question 3.1) as the canonical
open-problem predicate `Dynamics.ShiXuQuadraticExpansiveQuestion`, and establishes positive and
negative sharpness witnesses on `Bool` and `Set.Icc (0 : ℝ) 1`.

Within PaperLib, all theorems in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), while the open Shi–Xu question is stated as a
canonical `Prop` predicate.

## Main definitions

- `Dynamics.HasQuadraticBoxSeparation` (with `Dynamics.hasQuadraticBoxSeparation_def` and
  `Dynamics.hasQuadraticBoxSeparation_iff`): quadratic box-separation property with base `α > 1`
  over centered integer cubes `Dynamics.intBox k n`.
- `Dynamics.ShiXuQuadraticExpansiveQuestion` (with `Dynamics.shiXuQuadraticExpansiveQuestion_def`
  and `Dynamics.shiXuQuadraticExpansiveQuestion_iff`): open quadratic expansive action question of
  Shi and Xu (2021) asking whether a compact infinite-dimensional metric space admits a jointly
  continuous expansive `ℤ²`-action satisfying quadratic box separation.

## Main results

- `Dynamics.hasQuadraticBoxSeparation_iff_exists`,
  `Dynamics.HasQuadraticBoxSeparation.one_lt`,
  `Dynamics.HasQuadraticBoxSeparation.exists_mem_intBox`: base-bound projection and pointwise
  `intBox` witness characterization.
- `Dynamics.HasQuadraticBoxSeparation.linear_of_one_le`,
  `Dynamics.HasQuadraticBoxSeparation.isExpansiveAddActionWith`,
  `Dynamics.HasQuadraticBoxSeparation.isExpansiveAddAction`: implication from quadratic box
  separation to linear box separation (`n ≥ 1`) and to metric expansivity with constant
  `1 / (5 * α)` on metric spaces.
- `Dynamics.hasQuadraticBoxSeparation_trivial_bool`,
  `Dynamics.not_hasQuadraticBoxSeparation_of_trivial_unitInterval`: positive discrete witness on
  `Bool` at `α = 2` and negative witness on `Set.Icc (0 : ℝ) 1`.

## References

- [R. Engelking, *General Topology*][engelking1989], 2nd ed., Sigma Series in Pure Mathematics,
  Vol. 6, Heldermann Verlag, Berlin, 1989, ISBN 3-88538-006-4, MR1039321.
- [J. R. Munkres, *Topology*][Munkres2000], 2nd ed., Prentice Hall, Inc., Upper Saddle River, NJ,
  2000, ISBN 0-13-181629-2.
- T. Meyerovitch and M. Tsukamoto, *Expansive multiparameter actions and mean dimension*,
  Trans. Amer. Math. Soc. **371** (2019), no. 10, 7275–7299.
- E. Shi and H. Xu, *A dynamical argument for a Ramsey property*, preprint (2021), Question 3.1.

## Tags

topological dynamics, expansive action, quadratic box separation, covering dimension,
Shi-Xu question
-/

public section

namespace Dynamics

/-! ### 1. Quadratic Box-Separation Property on Pseudometric Spaces -/

section PseudoMetricQuadraticBoxSeparation

/-- The quadratic box-separation property with base `α : ℝ` for an additive `(Fin k → ℤ)`-action on
a pseudometric space `X`: `1 < α` and for every integer `n ≥ 1` and all distinct points `x, y : X`
at distance at least `α ^ (-((n ^ 2 : ℕ) : ℤ))`, the maximum separation over `Dynamics.intBox k n`
is at least `1 / (4 * α)`. -/
@[expose] def HasQuadraticBoxSeparation (k : ℕ) (α : ℝ) (X : Type*) [PseudoMetricSpace X]
    [VAdd (Fin k → ℤ) X] : Prop :=
  1 < α ∧ ∀ n : ℕ, 1 ≤ n → ∀ ⦃x y : X⦄, x ≠ y →
    α ^ (-((n ^ 2 : ℕ) : ℤ)) ≤ dist x y →
    1 / (4 * α) ≤ (intBox k n).sup' (nonempty_intBox k n) (fun v ↦ dist (v +ᵥ x) (v +ᵥ y))

/-- Definitional unfolding of `Dynamics.HasQuadraticBoxSeparation`. -/
lemma hasQuadraticBoxSeparation_def (k : ℕ) (α : ℝ) (X : Type*) [PseudoMetricSpace X]
    [VAdd (Fin k → ℤ) X] :
    HasQuadraticBoxSeparation k α X =
      (1 < α ∧ ∀ n : ℕ, 1 ≤ n → ∀ ⦃x y : X⦄, x ≠ y →
        α ^ (-((n ^ 2 : ℕ) : ℤ)) ≤ dist x y →
        1 / (4 * α) ≤
          (intBox k n).sup' (nonempty_intBox k n) (fun v ↦ dist (v +ᵥ x) (v +ᵥ y))) := rfl

/-- Characterization of `Dynamics.HasQuadraticBoxSeparation`. -/
lemma hasQuadraticBoxSeparation_iff {k : ℕ} {α : ℝ} {X : Type*} [PseudoMetricSpace X]
    [VAdd (Fin k → ℤ) X] :
    HasQuadraticBoxSeparation k α X ↔
      1 < α ∧ ∀ n : ℕ, 1 ≤ n → ∀ ⦃x y : X⦄, x ≠ y →
        α ^ (-((n ^ 2 : ℕ) : ℤ)) ≤ dist x y →
        1 / (4 * α) ≤
          (intBox k n).sup' (nonempty_intBox k n) (fun v ↦ dist (v +ᵥ x) (v +ᵥ y)) := Iff.rfl

/-- Every base `α` witnessing `Dynamics.HasQuadraticBoxSeparation k α X` satisfies `1 < α`. -/
theorem HasQuadraticBoxSeparation.one_lt {k : ℕ} {α : ℝ} {X : Type*} [PseudoMetricSpace X]
    [VAdd (Fin k → ℤ) X] (h : HasQuadraticBoxSeparation k α X) : 1 < α :=
  h.1

/-- Pointwise witness characterization of `Dynamics.HasQuadraticBoxSeparation`: on each finite
nonempty box `Dynamics.intBox k n`, the `Finset.sup'` lower bound `1 / (4 * α)` is equivalent to
the existence of `v ∈ intBox k n` separating `v +ᵥ x` and `v +ᵥ y` by at least `1 / (4 * α)`. -/
theorem hasQuadraticBoxSeparation_iff_exists {k : ℕ} {α : ℝ} {X : Type*} [PseudoMetricSpace X]
    [VAdd (Fin k → ℤ) X] :
    HasQuadraticBoxSeparation k α X ↔
      1 < α ∧ ∀ n : ℕ, 1 ≤ n → ∀ ⦃x y : X⦄, x ≠ y →
        α ^ (-((n ^ 2 : ℕ) : ℤ)) ≤ dist x y →
        ∃ v ∈ intBox k n, 1 / (4 * α) ≤ dist (v +ᵥ x) (v +ᵥ y) := by
  rw [hasQuadraticBoxSeparation_iff]
  exact and_congr_right' (forall₂_congr fun n _ ↦ forall₂_congr fun x y ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ Finset.le_sup'_iff _)

/-- Given `h : HasQuadraticBoxSeparation k α X`, an integer `n ≥ 1`, and distinct points `x, y : X`
satisfying `α ^ (-((n ^ 2 : ℕ) : ℤ)) ≤ dist x y`, there exists `v ∈ intBox k n` with
`1 / (4 * α) ≤ dist (v +ᵥ x) (v +ᵥ y)`. -/
theorem HasQuadraticBoxSeparation.exists_mem_intBox {k : ℕ} {α : ℝ} {X : Type*}
    [PseudoMetricSpace X] [VAdd (Fin k → ℤ) X] (h : HasQuadraticBoxSeparation k α X) {n : ℕ}
    (hn : 1 ≤ n) {x y : X} (hne : x ≠ y) (hdist : α ^ (-((n ^ 2 : ℕ) : ℤ)) ≤ dist x y) :
    ∃ v ∈ intBox k n, 1 / (4 * α) ≤ dist (v +ᵥ x) (v +ᵥ y) :=
  (hasQuadraticBoxSeparation_iff_exists.mp h).2 n hn hne hdist

/-- Quadratic box separation implies Meyerovitch–Tsukamoto linear box separation for every integer
`n ≥ 1`: since `α > 1` and `n ≤ n ^ 2`, any distinct points `x, y : X` satisfying
`α ^ (-(n : ℤ)) ≤ dist x y` also satisfy `α ^ (-((n ^ 2 : ℕ) : ℤ)) ≤ dist x y`. -/
theorem HasQuadraticBoxSeparation.linear_of_one_le {k : ℕ} {α : ℝ} {X : Type*}
    [PseudoMetricSpace X] [VAdd (Fin k → ℤ) X] (h : HasQuadraticBoxSeparation k α X) {n : ℕ}
    (hn : 1 ≤ n) {x y : X} (hne : x ≠ y) (hdist : α ^ (-(n : ℤ)) ≤ dist x y) :
    (∃ v ∈ intBox k n, 1 / (4 * α) ≤ dist (v +ᵥ x) (v +ᵥ y)) ∧
      1 / (4 * α) ≤
        (intBox k n).sup' (nonempty_intBox k n) (fun v ↦ dist (v +ᵥ x) (v +ᵥ y)) := by
  have hn_sq : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  have hpow : α ^ (-((n ^ 2 : ℕ) : ℤ)) ≤ α ^ (-(n : ℤ)) :=
    zpow_le_zpow_right₀ h.one_lt.le (neg_le_neg (Nat.cast_le.mpr hn_sq))
  have hquad : α ^ (-((n ^ 2 : ℕ) : ℤ)) ≤ dist x y := hpow.trans hdist
  exact ⟨h.exists_mem_intBox hn hne hquad, h.2 n hn hne hquad⟩

end PseudoMetricQuadraticBoxSeparation

/-! ### 2. Metric Expansivity Consequence on Metric Spaces -/

section MetricExpansivityFromQuadratic

/-- On a metric space `X`, `Dynamics.HasQuadraticBoxSeparation k α X` implies additive metric
expansivity with explicit constant `1 / (5 * α)`. -/
theorem HasQuadraticBoxSeparation.isExpansiveAddActionWith {k : ℕ} {α : ℝ} {X : Type*}
    [MetricSpace X] [VAdd (Fin k → ℤ) X] (h : HasQuadraticBoxSeparation k α X) :
    IsExpansiveAddActionWith (Fin k → ℤ) (1 / (5 * α)) X := by
  have hα_gt_one : 1 < α := h.one_lt
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt_one
  refine ⟨by positivity, fun x y hne ↦ ?_⟩
  have hd_pos : 0 < dist x y := dist_pos.mpr hne
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (dist x y)⁻¹ hα_gt_one
  let n : ℕ := m + 1
  have hn : 1 ≤ n := Nat.le_add_left 1 m
  have hpow_gt : (dist x y)⁻¹ < α ^ n :=
    hm.trans_le (pow_le_pow_right₀ hα_gt_one.le (Nat.le_succ m))
  have hdist_ge : α ^ (-(n : ℤ)) ≤ dist x y := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_of_inv_le₀ hd_pos hpow_gt.le
  obtain ⟨⟨v, -, hv⟩, -⟩ := h.linear_of_one_le hn hne hdist_ge
  have hlt : 1 / (5 * α) < 1 / (4 * α) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  exact ⟨v, hlt.trans_le hv⟩

/-- On a metric space `X`, `Dynamics.HasQuadraticBoxSeparation k α X` implies existential additive
metric expansivity `Dynamics.IsExpansiveAddAction (Fin k → ℤ) X`. -/
theorem HasQuadraticBoxSeparation.isExpansiveAddAction {k : ℕ} {α : ℝ} {X : Type*} [MetricSpace X]
    [VAdd (Fin k → ℤ) X] (h : HasQuadraticBoxSeparation k α X) :
    IsExpansiveAddAction (Fin k → ℤ) X :=
  h.isExpansiveAddActionWith.isExpansiveAddAction

end MetricExpansivityFromQuadratic

/-! ### 3. The Shi–Xu Quadratic Expansive `ℤ^2`-Action Question -/

section ShiXuQuestion

/-- **Shi–Xu Quadratic Expansive `ℤ^2`-Action Question** (Enhui Shi and Hui Xu, *A dynamical
argument for a Ramsey property*, 2021): asks whether there exist a compact metric space `X` of
infinite Lebesgue covering dimension (`coveringDim X = ⊤`), a jointly continuous expansive additive
`(Fin 2 → ℤ)`-action on `X`, and a real base `α > 1` satisfying
`Dynamics.HasQuadraticBoxSeparation 2 α X`. -/
@[expose] def ShiXuQuadraticExpansiveQuestion : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : AddAction (Fin 2 → ℤ) X),
    ContinuousVAdd (Fin 2 → ℤ) X ∧
    coveringDim X = ⊤ ∧
    IsExpansiveAddAction (Fin 2 → ℤ) X ∧
    ∃ α : ℝ, HasQuadraticBoxSeparation 2 α X

/-- Definitional unfolding of `Dynamics.ShiXuQuadraticExpansiveQuestion`. -/
lemma shiXuQuadraticExpansiveQuestion_def :
    ShiXuQuadraticExpansiveQuestion =
      ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : AddAction (Fin 2 → ℤ) X),
        ContinuousVAdd (Fin 2 → ℤ) X ∧
        coveringDim X = ⊤ ∧
        IsExpansiveAddAction (Fin 2 → ℤ) X ∧
        ∃ α : ℝ, HasQuadraticBoxSeparation 2 α X := rfl

/-- Characterization of `Dynamics.ShiXuQuadraticExpansiveQuestion`. -/
lemma shiXuQuadraticExpansiveQuestion_iff :
    ShiXuQuadraticExpansiveQuestion ↔
      ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : AddAction (Fin 2 → ℤ) X),
        ContinuousVAdd (Fin 2 → ℤ) X ∧
        coveringDim X = ⊤ ∧
        IsExpansiveAddAction (Fin 2 → ℤ) X ∧
        ∃ α : ℝ, HasQuadraticBoxSeparation 2 α X := Iff.rfl

end ShiXuQuestion

/-! ### 4. Positive and Negative Sharpness Witnesses -/

section Witnesses

/-- **Positive witness**: on `Bool` equipped with `Dynamics.boolDiscreteMetricSpace`, any trivial
additive `(Fin k → ℤ)`-action (`v +ᵥ b = b`) satisfies
`Dynamics.HasQuadraticBoxSeparation k 2 Bool`. -/
theorem hasQuadraticBoxSeparation_trivial_bool {k : ℕ} (inst : VAdd (Fin k → ℤ) Bool)
    (hfix : let _ := inst; ∀ (v : Fin k → ℤ) (b : Bool), v +ᵥ b = b) :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    let _ := inst
    HasQuadraticBoxSeparation k 2 Bool := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  let _ := inst
  rw [hasQuadraticBoxSeparation_iff_exists]
  refine ⟨by norm_num, fun n _ x y hne _ ↦ ⟨0, zero_mem_intBox k n, ?_⟩⟩
  rw [hfix, hfix]
  have hd1 : dist x y = 1 := by
    cases x <;> cases y <;> first | exact absurd rfl hne | rfl
  rw [hd1]
  norm_num

/-- **Negative witness**: on `Set.Icc (0 : ℝ) 1`, any trivial additive `(Fin k → ℤ)`-action
(`v +ᵥ x = x`) fails `Dynamics.HasQuadraticBoxSeparation k α (Set.Icc (0 : ℝ) 1)` for every `k : ℕ`
and `α : ℝ`. -/
theorem not_hasQuadraticBoxSeparation_of_trivial_unitInterval {k : ℕ} {α : ℝ}
    (inst : VAdd (Fin k → ℤ) (Set.Icc (0 : ℝ) 1))
    (hfix : let _ := inst; ∀ (v : Fin k → ℤ) (x : Set.Icc (0 : ℝ) 1), v +ᵥ x = x) :
    let _ := inst
    ¬ HasQuadraticBoxSeparation k α (Set.Icc (0 : ℝ) 1) :=
  fun h ↦ not_isExpansiveAddAction_of_trivial_unitInterval hfix h.isExpansiveAddAction

-- Concrete non-vacuous witnesses instantiating the trivial `(Fin 2 → ℤ)`-actions on `Bool`
-- and `Set.Icc (0 : ℝ) 1`.
example :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    let _ : VAdd (Fin 2 → ℤ) Bool := ⟨fun _ b ↦ b⟩
    HasQuadraticBoxSeparation 2 2 Bool :=
  hasQuadraticBoxSeparation_trivial_bool ⟨fun _ b ↦ b⟩ fun _ _ ↦ rfl

example (α : ℝ) :
    let _ : VAdd (Fin 2 → ℤ) (Set.Icc (0 : ℝ) 1) := ⟨fun _ x ↦ x⟩
    ¬ HasQuadraticBoxSeparation 2 α (Set.Icc (0 : ℝ) 1) :=
  not_hasQuadraticBoxSeparation_of_trivial_unitInterval ⟨fun _ x ↦ x⟩ fun _ _ ↦ rfl

end Witnesses

end Dynamics

end
