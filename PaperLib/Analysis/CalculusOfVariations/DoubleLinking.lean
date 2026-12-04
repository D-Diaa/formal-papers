/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval

import PaperLib.Dynamics.FixedPoints.EuclideanDegree
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Schechter Contracting Homeomorphisms and Double Linking Theory

This module develops Schechter's contracting homeomorphism class $\mathcal{H}$, one-sided linking,
and symmetric double linking on arbitrary real normed spaces, together with two fundamental double
linking geometries (Examples 1 and 7 of Schechter, *Linking Methods in Critical Point Theory*,
Section 2.6). All results are proved unconditionally under standard Lean axioms.

1. **Schechter's contracting homeomorphism class**
   (`PaperLib.Analysis.CalculusOfVariations.IsSchechterHomotopy`): continuous deformations
   $\gamma \in C([0, 1] \times X, X)$ starting at the identity, acting as global homeomorphisms of
   $X$ for $t \in [0, 1)$ with a jointly continuous inverse on $[0, 1) \times X$, and collapsing
   $X$ at $t = 1$ to a single point $u_0 \in X$ uniformly on bounded subsets of $X$. Includes the
   canonical radial contraction `PaperLib.Analysis.CalculusOfVariations.radialContractMap` and the
   half-interval isotopy concatenation `PaperLib.Analysis.CalculusOfVariations.concatDeformation`,
   together with stability under concatenation with global homeomorphism isotopies and conjugation
   by continuous linear equivalences and translations.
2. **Schechter linking and double linking**
   (`PaperLib.Analysis.CalculusOfVariations.SchechterLinks`,
   `PaperLib.Analysis.CalculusOfVariations.SchechterDoubleLinks`): intersection properties along
   $\mathcal{H}$ at positive times $t \in (0, 1]$, monotonicity, nonemptiness, minimax energy
   separation inequalities, invariance under continuous linear equivalences, and strict asymmetry
   separating one-sided linking from double linking.
3. **Two-point versus sphere double linking**
   (`PaperLib.Analysis.CalculusOfVariations.schechterDoubleLinks_pair_sphere`,
   `PaperLib.Analysis.CalculusOfVariations.schechterDoubleLinks_pair_sphere_center`): for
   $0 < R < \|\xi_0\|$, the pair $\{0, \xi_0\}$ and the sphere $S(0, R)$ double-link in every
   real normed space $X$ (and more generally $\{x_1, x_2\}$ and $S(c, R)$ whenever
   $\|x_1 - c\| < R < \|x_2 - c\|$).
4. **Finite-dimensional sphere versus split half-cylinder double linking**
   (`PaperLib.Analysis.CalculusOfVariations.schechterDoubleLinks_sphere_halfCylinder`): given a
   continuous linear projection $P \colon X \to X$ with finite-dimensional range
   $V = \mathrm{im}(P)$, a unit vector $e \in V$, and $0 < r < R$, the sphere
   $A = \{v \in V : \|v\| = r\}$ and the split half-cylinder
   $B = \{w \in \ker P : \|w\| \le R\} \cup$
   $\{w + s e : w \in \ker P,\, s \ge 0,\, \|w + s e\| = R\}$ are nonempty, closed, and bounded and
   form a double linking pair, proved via Hahn--Banach splitting and the Euclidean Brouwer degree.

## Main definitions

- `PaperLib.Analysis.CalculusOfVariations.concatDeformation`: half-interval concatenation of an
  ambient homeomorphism isotopy with a member of $\mathcal{H}$.
- `PaperLib.Analysis.CalculusOfVariations.IsSchechterHomotopy`,
  `PaperLib.Analysis.CalculusOfVariations.IsSchechterHomotopy.homeomorph`: Schechter's contracting
  homeomorphism class $\mathcal{H}$ and slice homeomorphisms.
- `PaperLib.Analysis.CalculusOfVariations.radialContractMap`: canonical radial contraction
  $(t, u) \mapsto (1 - t) u$ in $\mathcal{H}$.
- `PaperLib.Analysis.CalculusOfVariations.SchechterLinks`,
  `PaperLib.Analysis.CalculusOfVariations.SchechterDoubleLinks`: Schechter linking and double
  linking relations.

## Main results

- `PaperLib.Analysis.CalculusOfVariations.isSchechterHomotopy_radialContractMap`,
  `PaperLib.Analysis.CalculusOfVariations.isSchechterHomotopy_concatDeformation`,
  `PaperLib.Analysis.CalculusOfVariations.IsSchechterHomotopy.translate`,
  `PaperLib.Analysis.CalculusOfVariations.IsSchechterHomotopy.conjContinuousLinearEquiv`,
  `PaperLib.Analysis.CalculusOfVariations.not_isSchechterHomotopy_snd`,
  `PaperLib.Analysis.CalculusOfVariations.not_isSchechterHomotopy_const`,
  `PaperLib.Analysis.CalculusOfVariations.exists_concatDeformation_isSchechterHomotopy_ne_zero`:
  closure properties and non-triviality of $\mathcal{H}$.
- `PaperLib.Analysis.CalculusOfVariations.SchechterLinks.mono`,
  `PaperLib.Analysis.CalculusOfVariations.SchechterLinks.nonempty_left`,
  `PaperLib.Analysis.CalculusOfVariations.SchechterLinks.nonempty_right`,
  `PaperLib.Analysis.CalculusOfVariations.SchechterLinks.exists_le_comp`,
  `PaperLib.Analysis.CalculusOfVariations.SchechterLinks.exists_comp_le`,
  `PaperLib.Analysis.CalculusOfVariations.SchechterDoubleLinks.symm`,
  `PaperLib.Analysis.CalculusOfVariations.SchechterDoubleLinks.disjoint`,
  `PaperLib.Analysis.CalculusOfVariations.SchechterDoubleLinks.image_continuousLinearEquiv`:
  structural properties and minimax bounds for linking and double linking.
- `PaperLib.Analysis.CalculusOfVariations.schechterLinks_sphere_of_mem_ball`,
  `PaperLib.Analysis.CalculusOfVariations.schechterDoubleLinks_pair_sphere_center`,
  `PaperLib.Analysis.CalculusOfVariations.schechterDoubleLinks_pair_sphere`,
  `PaperLib.Analysis.CalculusOfVariations.schechterLinks_sphere_singleton_zero`,
  `PaperLib.Analysis.CalculusOfVariations.not_schechterLinks_singleton_zero_sphere`,
  `PaperLib.Analysis.CalculusOfVariations.not_schechterDoubleLinks_singleton_zero_sphere`:
  two-point versus sphere double linking and strict one-sided asymmetry.
- `PaperLib.Analysis.CalculusOfVariations.isCompact_projFixed_inter_sphere`,
  `PaperLib.Analysis.CalculusOfVariations.isClosed_splitHalfCylinder`,
  `PaperLib.Analysis.CalculusOfVariations.isBounded_splitHalfCylinder`,
  `PaperLib.Analysis.CalculusOfVariations.schechterDoubleLinks_sphere_halfCylinder`:
  compactness/closedness/boundedness and Brouwer-degree double linking of a finite-dimensional
  subspace sphere with a complementary split half-cylinder.

## References

* M. Schechter, *Linking Methods in Critical Point Theory*, Birkhäuser Boston, 1999, Section 2.6,
  Examples 1 and 7.
* [W. Rudin, *Functional Analysis*][rudin1991] (1991), 2nd ed., McGraw-Hill, Ch. 3,
  ISBN 0-07-054236-8, Zbl 0867.46001.
* [A. Hatcher, *Algebraic Topology*][hatcher02] (2002), Cambridge University Press, Section 2.2,
  ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

calculus of variations, linking, double linking, Schechter homotopy, Brouwer degree
-/

public section

open Set Topology

namespace PaperLib.Analysis.CalculusOfVariations

/-! ### Concatenation of unit-interval deformations -/

section ConcatDeformation

variable {X : Type*} [TopologicalSpace X]

/-- Half-interval concatenation of two continuous deformations `σ, γ : C(unitInterval × X, X)`.
When `γ (0, u) = u` for all `u : X`, `concatDeformation σ γ (s, u)` runs `σ (2 s, u)` for
`s ∈ [0, 1 / 2]` and `σ (1, γ (2 s - 1, u))` for `s ∈ [1 / 2, 1]`, agreeing at `s = 1 / 2` with
value `σ (1, u)`; otherwise it defaults to `σ`. -/
noncomputable def concatDeformation (σ γ : C(unitInterval × X, X)) : C(unitInterval × X, X) := by
  classical
  exact if hγ : ∀ u : X, γ (0, u) = u then
    ⟨fun p ↦ if (p.1 : ℝ) ≤ 1 / 2 then
        σ (projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)), p.2)
      else
        σ (1, γ (projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1), p.2)), by
      refine Continuous.if_le (by fun_prop) (by fun_prop)
        (continuous_subtype_val.comp continuous_fst) continuous_const ?_
      rintro ⟨s, u⟩ hs
      have h1 : projIcc 0 1 zero_le_one (2 * (s : ℝ)) = 1 := by
        apply projIcc_of_right_le; linarith
      have h0 : projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1) = 0 := by
        apply projIcc_of_le_left; linarith
      rw [h1, h0, hγ u]⟩
  else σ

/-- Pointwise definitional formula for `PaperLib.Analysis.CalculusOfVariations.concatDeformation`
under `∀ u, γ (0, u) = u`. -/
theorem concatDeformation_def (σ γ : C(unitInterval × X, X)) (hγ : ∀ u : X, γ (0, u) = u)
    (p : unitInterval × X) :
    concatDeformation σ γ p =
      if (p.1 : ℝ) ≤ 1 / 2 then
        σ (projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)), p.2)
      else
        σ (1, γ (projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1), p.2)) := by
  simp only [concatDeformation, dite_eq_left hγ, ContinuousMap.coe_mk]

/-- Guarded fallback value of `PaperLib.Analysis.CalculusOfVariations.concatDeformation` when
`¬ ∀ u, γ (0, u) = u`. -/
theorem concatDeformation_of_not_forall (σ γ : C(unitInterval × X, X))
    (hγ : ¬ ∀ u : X, γ (0, u) = u) : concatDeformation σ γ = σ := by
  simp only [concatDeformation, dite_eq_right hγ]

/-- Evaluation of `PaperLib.Analysis.CalculusOfVariations.concatDeformation σ γ` on `[0, 1 / 2]`. -/
theorem concatDeformation_of_le_half (σ γ : C(unitInterval × X, X))
    (hγ : ∀ u : X, γ (0, u) = u) {s : unitInterval} (hs : (s : ℝ) ≤ 1 / 2) (u : X) :
    concatDeformation σ γ (s, u) = σ (⟨2 * (s : ℝ), by linarith [s.2.1], by linarith⟩, u) := by
  rw [concatDeformation_def σ γ hγ, ite_eq_left hs,
    projIcc_of_mem zero_le_one ⟨by linarith [s.2.1], by linarith⟩]

/-- Evaluation of `PaperLib.Analysis.CalculusOfVariations.concatDeformation σ γ` on `[1 / 2, 1]`. -/
theorem concatDeformation_of_half_le (σ γ : C(unitInterval × X, X))
    (hγ : ∀ u : X, γ (0, u) = u) {s : unitInterval} (hs : 1 / 2 ≤ (s : ℝ)) (u : X) :
    concatDeformation σ γ (s, u) =
      σ (1, γ (⟨2 * (s : ℝ) - 1, by linarith, by linarith [s.2.2]⟩, u)) := by
  rw [concatDeformation_def σ γ hγ]
  rcases hs.eq_or_lt with hEq | hlt
  · rw [ite_eq_left hEq.symm.le]
    have h1 : projIcc 0 1 zero_le_one (2 * (s : ℝ)) = 1 := by
      apply projIcc_of_right_le; linarith
    have h0 : (⟨2 * (s : ℝ) - 1, by linarith, by linarith [s.2.2]⟩ : unitInterval) = 0 := by
      ext; simp [← hEq]
    rw [h1, h0, hγ u]
  · rw [ite_eq_right hlt.not_ge, projIcc_of_mem zero_le_one ⟨by linarith, by linarith [s.2.2]⟩]

/-- At `s = 0`, `PaperLib.Analysis.CalculusOfVariations.concatDeformation σ γ` evaluates to
`σ (0, u)`. -/
@[simp, grind =]
theorem concatDeformation_zero (σ γ : C(unitInterval × X, X)) (u : X) :
    concatDeformation σ γ (0, u) = σ (0, u) := by
  by_cases hγ : ∀ v : X, γ (0, v) = v
  · have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simpa using concatDeformation_of_le_half σ γ hγ (s := 0) h0 u
  · rw [concatDeformation_of_not_forall σ γ hγ]

/-- At `s = 1 / 2`, `PaperLib.Analysis.CalculusOfVariations.concatDeformation σ γ` evaluates to
`σ (1, u)` when `γ (0, ·) = id`. -/
theorem concatDeformation_half (σ γ : C(unitInterval × X, X)) (hγ : ∀ u : X, γ (0, u) = u)
    (u : X) : concatDeformation σ γ (⟨1 / 2, by norm_num⟩, u) = σ (1, u) := by
  have h := concatDeformation_of_le_half σ γ hγ (s := ⟨1 / 2, by norm_num⟩) le_rfl u
  refine h.trans (congrArg σ ?_)
  ext <;> simp

/-- At `s = 1`, `PaperLib.Analysis.CalculusOfVariations.concatDeformation σ γ` evaluates to
`σ (1, γ (1, u))` when `γ (0, ·) = id`. -/
theorem concatDeformation_one (σ γ : C(unitInterval × X, X)) (hγ : ∀ u : X, γ (0, u) = u)
    (u : X) : concatDeformation σ γ (1, u) = σ (1, γ (1, u)) := by
  have h1 : (1 / 2 : ℝ) ≤ ((1 : unitInterval) : ℝ) := by norm_num
  have h := concatDeformation_of_half_le σ γ hγ h1 u
  refine h.trans (congrArg (fun z ↦ σ (1, γ (z, u))) ?_)
  ext; norm_num

end ConcatDeformation

/-! ### Schechter's contracting homeomorphism class -/

section SchechterHomotopyDefs

private lemma icoZero_toUnitInterval_eq_zero :
    (⟨(⟨0, left_mem_Ico.mpr zero_lt_one⟩ : Ico (0 : ℝ) 1).1,
      (left_mem_Ico.mpr zero_lt_one).1,
      (left_mem_Ico.mpr zero_lt_one).2.le⟩ : unitInterval) = 0 := by
  ext; rfl

variable {X : Type*} [NormedAddCommGroup X]

/-- Schechter's contracting homeomorphism class $\mathcal{H}$ on a normed additive group `X`: a
continuous map `γ : C(unitInterval × X, X)` satisfies `IsSchechterHomotopy γ` if
1. `γ (0, u) = u` for all `u : X`;
2. for every `t ∈ [0, 1)`, `γ (t, ·)` is a global homeomorphism of `X` with a jointly continuous
   inverse `inv : Set.Ico (0 : ℝ) 1 × X → X`; and
3. there exists `u₀ : X` such that `γ (1, u) = u₀` for all `u : X` and `γ (t, u) → u₀` as `t → 1⁻`
   uniformly on every bounded subset `S ⊆ X`. -/
def IsSchechterHomotopy (γ : C(unitInterval × X, X)) : Prop :=
  (∀ u : X, γ (0, u) = u) ∧
    (∃ inv : Ico (0 : ℝ) 1 × X → X, Continuous inv ∧
      (∀ t : Ico (0 : ℝ) 1, ∀ u : X, inv (t, γ (⟨t.1, t.2.1, t.2.2.le⟩, u)) = u) ∧
      (∀ t : Ico (0 : ℝ) 1, ∀ y : X, γ (⟨t.1, t.2.1, t.2.2.le⟩, inv (t, y)) = y)) ∧
    (∃ u₀ : X, (∀ u : X, γ (1, u) = u₀) ∧
      ∀ S : Set X, Bornology.IsBounded S → ∀ ε > 0, ∃ δ > 0,
        ∀ t : unitInterval, 1 - δ < (t : ℝ) → ∀ u ∈ S, ‖γ (t, u) - u₀‖ < ε)

/-- Definitional equality for `PaperLib.Analysis.CalculusOfVariations.IsSchechterHomotopy`. -/
theorem isSchechterHomotopy_def (γ : C(unitInterval × X, X)) :
    IsSchechterHomotopy γ =
      ((∀ u : X, γ (0, u) = u) ∧
        (∃ inv : Ico (0 : ℝ) 1 × X → X, Continuous inv ∧
          (∀ t : Ico (0 : ℝ) 1, ∀ u : X, inv (t, γ (⟨t.1, t.2.1, t.2.2.le⟩, u)) = u) ∧
          (∀ t : Ico (0 : ℝ) 1, ∀ y : X, γ (⟨t.1, t.2.1, t.2.2.le⟩, inv (t, y)) = y)) ∧
        (∃ u₀ : X, (∀ u : X, γ (1, u) = u₀) ∧
          ∀ S : Set X, Bornology.IsBounded S → ∀ ε > 0, ∃ δ > 0,
            ∀ t : unitInterval, 1 - δ < (t : ℝ) → ∀ u ∈ S, ‖γ (t, u) - u₀‖ < ε)) := by
  rfl

/-- Logical equivalence unfolding `PaperLib.Analysis.CalculusOfVariations.IsSchechterHomotopy` into
its three axioms. -/
theorem isSchechterHomotopy_iff {γ : C(unitInterval × X, X)} :
    IsSchechterHomotopy γ ↔
      (∀ u : X, γ (0, u) = u) ∧
        (∃ inv : Ico (0 : ℝ) 1 × X → X, Continuous inv ∧
          (∀ t : Ico (0 : ℝ) 1, ∀ u : X, inv (t, γ (⟨t.1, t.2.1, t.2.2.le⟩, u)) = u) ∧
          (∀ t : Ico (0 : ℝ) 1, ∀ y : X, γ (⟨t.1, t.2.1, t.2.2.le⟩, inv (t, y)) = y)) ∧
        (∃ u₀ : X, (∀ u : X, γ (1, u) = u₀) ∧
          ∀ S : Set X, Bornology.IsBounded S → ∀ ε > 0, ∃ δ > 0,
            ∀ t : unitInterval, 1 - δ < (t : ℝ) → ∀ u ∈ S, ‖γ (t, u) - u₀‖ < ε) := by
  rfl

/-- Initial-time identity property `γ (0, u) = u` for
`PaperLib.Analysis.CalculusOfVariations.IsSchechterHomotopy`. -/
theorem IsSchechterHomotopy.apply_zero {γ : C(unitInterval × X, X)} (hγ : IsSchechterHomotopy γ)
    (u : X) : γ (0, u) = u :=
  hγ.1 u

/-- Existence of a jointly continuous inverse on `[0, 1) × X` for
`PaperLib.Analysis.CalculusOfVariations.IsSchechterHomotopy`. -/
theorem IsSchechterHomotopy.exists_continuous_inv {γ : C(unitInterval × X, X)}
    (hγ : IsSchechterHomotopy γ) :
    ∃ inv : Ico (0 : ℝ) 1 × X → X, Continuous inv ∧
      (∀ t : Ico (0 : ℝ) 1, ∀ u : X, inv (t, γ (⟨t.1, t.2.1, t.2.2.le⟩, u)) = u) ∧
      (∀ t : Ico (0 : ℝ) 1, ∀ y : X, γ (⟨t.1, t.2.1, t.2.2.le⟩, inv (t, y)) = y) :=
  hγ.2.1

/-- For each `t ∈ [0, 1)`, the slice `u ↦ γ (t, u)` of a Schechter homotopy is a global
homeomorphism of `X`. -/
noncomputable def IsSchechterHomotopy.homeomorph {γ : C(unitInterval × X, X)}
    (hγ : IsSchechterHomotopy γ) (t : Ico (0 : ℝ) 1) : X ≃ₜ X where
  toFun u := γ (⟨t.1, t.2.1, t.2.2.le⟩, u)
  invFun y := hγ.exists_continuous_inv.choose (t, y)
  left_inv u := hγ.exists_continuous_inv.choose_spec.2.1 t u
  right_inv y := hγ.exists_continuous_inv.choose_spec.2.2 t y
  continuous_toFun := γ.continuous.comp (continuous_const.prodMk continuous_id)
  continuous_invFun :=
    hγ.exists_continuous_inv.choose_spec.1.comp (continuous_const.prodMk continuous_id)

/-- Pointwise forward evaluation of `IsSchechterHomotopy.homeomorph`. -/
@[simp, grind =]
theorem IsSchechterHomotopy.homeomorph_apply {γ : C(unitInterval × X, X)}
    (hγ : IsSchechterHomotopy γ) (t : Ico (0 : ℝ) 1) (u : X) :
    hγ.homeomorph t u = γ (⟨t.1, t.2.1, t.2.2.le⟩, u) := by
  rfl

/-- Terminal collapse and bounded-set uniform convergence for
`PaperLib.Analysis.CalculusOfVariations.IsSchechterHomotopy`. -/
theorem IsSchechterHomotopy.exists_terminal {γ : C(unitInterval × X, X)}
    (hγ : IsSchechterHomotopy γ) :
    ∃ u₀ : X, (∀ u : X, γ (1, u) = u₀) ∧
      ∀ S : Set X, Bornology.IsBounded S → ∀ ε > 0, ∃ δ > 0,
        ∀ t : unitInterval, 1 - δ < (t : ℝ) → ∀ u ∈ S, ‖γ (t, u) - u₀‖ < ε :=
  hγ.2.2

/-- A Schechter homotopy is constant across all `u : X` at `t = 1`. -/
theorem IsSchechterHomotopy.apply_one_eq {γ : C(unitInterval × X, X)} (hγ : IsSchechterHomotopy γ)
    (u v : X) : γ (1, u) = γ (1, v) := by
  obtain ⟨u₀, hu₀, -⟩ := hγ.exists_terminal
  rw [hu₀ u, hu₀ v]

/-- Concatenating a global homeomorphism isotopy `σ : C(unitInterval × X, X)` satisfying
`σ (0, ·) = id` with a Schechter homotopy `γ` produces a Schechter homotopy. -/
theorem isSchechterHomotopy_concatDeformation {σ γ : C(unitInterval × X, X)}
    (hσ₀ : ∀ u : X, σ (0, u) = u)
    (hσ_inv : ∃ inv : unitInterval × X → X, Continuous inv ∧
      (∀ t : unitInterval, ∀ u : X, inv (t, σ (t, u)) = u) ∧
      (∀ t : unitInterval, ∀ y : X, σ (t, inv (t, y)) = y))
    (hγ : IsSchechterHomotopy γ) :
    IsSchechterHomotopy (concatDeformation σ γ) := by
  obtain ⟨σInv, hσInv_cont, hσInv_left, hσInv_right⟩ := hσ_inv
  obtain ⟨hγ₀, ⟨γInv, hγInv_cont, hγInv_left, hγInv_right⟩, ⟨u₀, hγ₁, hγ_unif⟩⟩ := hγ
  -- Step 1: Initial identity at `s = 0`
  refine ⟨fun u ↦ by rw [concatDeformation_zero, hσ₀], ?_, ?_⟩
  -- Step 2: Jointly continuous inverse on `[0, 1) × X`
  · let rMap : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1 := fun s ↦
      ⟨max 0 (2 * s.1 - 1), le_max_left _ _, max_lt zero_lt_one (by linarith [s.2.2])⟩
    have hrMap_cont : Continuous rMap := Continuous.subtype_mk (by fun_prop) _
    classical
    let inv : Ico (0 : ℝ) 1 × X → X := fun p ↦
      if p.1.1 ≤ 1 / 2 then
        σInv (projIcc 0 1 zero_le_one (2 * p.1.1), p.2)
      else
        γInv (rMap p.1, σInv (1, p.2))
    have hinv_cont : Continuous inv := by
      refine Continuous.if_le (by fun_prop) (by fun_prop)
        (continuous_subtype_val.comp continuous_fst) continuous_const ?_
      rintro ⟨s, y⟩ hs
      have h1 : projIcc 0 1 zero_le_one (2 * s.1) = 1 := by
        apply projIcc_of_right_le; linarith
      have hr0 : rMap s = ⟨0, left_mem_Ico.mpr zero_lt_one⟩ := by
        ext; dsimp only [rMap]; rw [hs]; norm_num
      rw [h1, hr0]
      have hz := hγInv_left ⟨0, left_mem_Ico.mpr zero_lt_one⟩ (σInv (1, y))
      rw [icoZero_toUnitInterval_eq_zero, hγ₀] at hz
      exact hz.symm
    have hrMap_of_gt : ∀ (s : Ico (0 : ℝ) 1) (hlt : 1 / 2 < s.1),
        rMap s = ⟨2 * s.1 - 1, by linarith, by linarith [s.2.2]⟩ := by
      intro s hlt
      ext; dsimp only [rMap]; exact max_eq_right (by linarith)
    refine ⟨inv, hinv_cont, fun s u ↦ ?_, fun s y ↦ ?_⟩
    · by_cases hs : s.1 ≤ 1 / 2
      · dsimp only [inv]
        rw [ite_eq_left hs, concatDeformation_of_le_half σ γ hγ₀ hs,
          projIcc_of_mem zero_le_one ⟨by linarith [s.2.1], by linarith⟩, hσInv_left]
      · have hlt : 1 / 2 < s.1 := lt_of_not_ge hs
        dsimp only [inv]
        rw [ite_eq_right hs, concatDeformation_of_half_le σ γ hγ₀ hlt.le,
          hσInv_left, hrMap_of_gt s hlt]
        exact hγInv_left ⟨2 * s.1 - 1, by linarith, by linarith [s.2.2]⟩ u
    · by_cases hs : s.1 ≤ 1 / 2
      · dsimp only [inv]
        rw [ite_eq_left hs, concatDeformation_of_le_half σ γ hγ₀ hs,
          projIcc_of_mem zero_le_one ⟨by linarith [s.2.1], by linarith⟩, hσInv_right]
      · have hlt : 1 / 2 < s.1 := lt_of_not_ge hs
        dsimp only [inv]
        rw [ite_eq_right hs, concatDeformation_of_half_le σ γ hγ₀ hlt.le, hrMap_of_gt s hlt]
        have hright := hγInv_right ⟨2 * s.1 - 1, by linarith, by linarith [s.2.2]⟩ (σInv (1, y))
        rw [hright, hσInv_right]
  -- Step 3: Terminal collapse and uniform convergence on bounded sets as `s → 1⁻`
  · refine ⟨σ (1, u₀), fun u ↦ by rw [concatDeformation_one σ γ hγ₀, hγ₁], fun S hS ε hε ↦ ?_⟩
    have hσ1_cont : ContinuousAt (fun z : X ↦ σ (1, z)) u₀ :=
      (σ.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
    obtain ⟨ε', hε', hσ_ball⟩ := Metric.continuousAt_iff.mp hσ1_cont ε hε
    obtain ⟨δ', hδ', hγ_ball⟩ := hγ_unif S hS ε' hε'
    refine ⟨min (δ' / 2) (1 / 2), by positivity, fun s hs u hu ↦ ?_⟩
    have hs_half : 1 / 2 ≤ (s : ℝ) := by linarith [min_le_right (δ' / 2) (1 / 2)]
    rw [concatDeformation_of_half_le σ γ hγ₀ hs_half]
    have hr_gt : 1 - δ' < 2 * (s : ℝ) - 1 := by linarith [min_le_left (δ' / 2) (1 / 2)]
    have hdist := hγ_ball ⟨2 * (s : ℝ) - 1, by linarith, by linarith [s.2.2]⟩ hr_gt u hu
    simpa only [dist_eq_norm] using hσ_ball (by rwa [dist_eq_norm])

/-- Conjugating a Schechter homotopy by translation `u ↦ u + x₀` preserves
`PaperLib.Analysis.CalculusOfVariations.IsSchechterHomotopy`. -/
theorem IsSchechterHomotopy.translate {γ : C(unitInterval × X, X)} (hγ : IsSchechterHomotopy γ)
    (x₀ : X) :
    IsSchechterHomotopy
      ⟨fun p ↦ γ (p.1, p.2 + x₀) - x₀,
        (γ.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub
          continuous_const⟩ := by
  obtain ⟨hγ₀, ⟨inv, hinv_cont, hinv_l, hinv_r⟩, ⟨u₀, hγ₁, hγ_unif⟩⟩ := hγ
  refine ⟨fun u ↦ by simp [hγ₀], ?_, ?_⟩
  · refine ⟨fun p ↦ inv (p.1, p.2 + x₀) - x₀,
      (hinv_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub
        continuous_const,
      fun t u ↦ by simp [hinv_l], fun t y ↦ by simp [hinv_r]⟩
  · refine ⟨u₀ - x₀, fun u ↦ by simp [hγ₁], fun S hS ε hε ↦ ?_⟩
    have hS' : Bornology.IsBounded ((· + x₀) '' S) :=
      (isometry_add_right x₀).lipschitzWith.isBounded_image hS
    obtain ⟨δ, hδ, hball⟩ := hγ_unif ((· + x₀) '' S) hS' ε hε
    refine ⟨δ, hδ, fun t ht u hu ↦ ?_⟩
    simpa only [ContinuousMap.coe_mk, sub_sub_sub_cancel_right] using
      hball t ht (u + x₀) (mem_image_of_mem _ hu)

/-- On any nontrivial normed group `X`, the second-projection homotopy `(t, u) ↦ u` does not
belong to `PaperLib.Analysis.CalculusOfVariations.IsSchechterHomotopy` because it does not collapse
`X` at `t = 1`. -/
theorem not_isSchechterHomotopy_snd [Nontrivial X] :
    ¬ IsSchechterHomotopy (ContinuousMap.snd : C(unitInterval × X, X)) := by
  intro hγ
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (hγ.apply_one_eq x y)

/-- On any nontrivial normed group `X`, no constant map belongs to
`PaperLib.Analysis.CalculusOfVariations.IsSchechterHomotopy`. -/
theorem not_isSchechterHomotopy_const [Nontrivial X] (c : X) :
    ¬ IsSchechterHomotopy (ContinuousMap.const (unitInterval × X) c) := by
  intro hγ
  obtain ⟨x, hx⟩ := exists_ne c
  exact hx (hγ.apply_zero x).symm

end SchechterHomotopyDefs

section RadialContraction

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The canonical radial contraction `radialContractMap : C(unitInterval × X, X)` given by
`(t, u) ↦ (1 - t) • u`. -/
def radialContractMap : C(unitInterval × X, X) where
  toFun p := (1 - (p.1 : ℝ)) • p.2
  continuous_toFun := by fun_prop

/-- Definitional equality for `PaperLib.Analysis.CalculusOfVariations.radialContractMap`. -/
theorem radialContractMap_def :
    (radialContractMap : C(unitInterval × X, X)) =
      ⟨fun p ↦ (1 - (p.1 : ℝ)) • p.2, by fun_prop⟩ := by
  rfl

/-- Pointwise evaluation of `PaperLib.Analysis.CalculusOfVariations.radialContractMap`. -/
theorem radialContractMap_apply (p : unitInterval × X) :
    radialContractMap p = (1 - (p.1 : ℝ)) • p.2 := by
  rfl

/-- At `t = 0`, `PaperLib.Analysis.CalculusOfVariations.radialContractMap` is the identity on
`X`. -/
@[simp, grind =]
theorem radialContractMap_zero (u : X) : radialContractMap (0, u) = u := by
  simp [radialContractMap_apply]

/-- At `t = 1`, `PaperLib.Analysis.CalculusOfVariations.radialContractMap` collapses every vector
to `0`. -/
@[simp, grind =]
theorem radialContractMap_one (u : X) : radialContractMap (1, u) = 0 := by
  simp [radialContractMap_apply]

/-- The canonical radial contraction `(t, u) ↦ (1 - t) • u` satisfies
`PaperLib.Analysis.CalculusOfVariations.IsSchechterHomotopy` on every real normed space `X`. -/
theorem isSchechterHomotopy_radialContractMap :
    IsSchechterHomotopy (radialContractMap (X := X)) := by
  refine ⟨radialContractMap_zero, ?_, ?_⟩
  · let inv : Ico (0 : ℝ) 1 × X → X := fun p ↦ (1 - p.1.1)⁻¹ • p.2
    have hne : ∀ p : Ico (0 : ℝ) 1 × X, 1 - p.1.1 ≠ 0 := fun p ↦ sub_ne_zero.mpr p.1.2.2.ne'
    have hcont : Continuous inv :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).inv₀ hne).smul
        continuous_snd
    refine ⟨inv, hcont, fun t u ↦ ?_, fun t y ↦ ?_⟩
    · dsimp only [inv]
      rw [radialContractMap_apply, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr t.2.2.ne'), one_smul]
    · dsimp only [inv]
      rw [radialContractMap_apply, smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr t.2.2.ne'), one_smul]
  · refine ⟨0, radialContractMap_one, fun S hS ε hε ↦ ?_⟩
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hS
    let B : ℝ := max M 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    refine ⟨ε / B, div_pos hε hB_pos, fun t ht u hu ↦ ?_⟩
    have h1t_nn : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have h1t_lt : 1 - (t : ℝ) < ε / B := by linarith
    have hu_le : ‖u‖ ≤ B := (hM u hu).trans (le_max_left M 1)
    rw [radialContractMap_apply, sub_zero, norm_smul, Real.norm_of_nonneg h1t_nn]
    calc (1 - (t : ℝ)) * ‖u‖ ≤ (1 - (t : ℝ)) * B := mul_le_mul_of_nonneg_left hu_le h1t_nn
      _ < (ε / B) * B := mul_lt_mul_of_pos_right h1t_lt hB_pos
      _ = ε := div_mul_cancel₀ ε hB_pos.ne'

/-- Schechter's class $\mathcal{H}$ is nonempty on every real normed space `X`. -/
theorem exists_isSchechterHomotopy : ∃ γ : C(unitInterval × X, X), IsSchechterHomotopy γ :=
  ⟨radialContractMap, isSchechterHomotopy_radialContractMap⟩

/-- Conjugating a Schechter homotopy by a continuous linear equivalence `L : X ≃L[ℝ] Y` yields a
Schechter homotopy on `Y`. -/
theorem IsSchechterHomotopy.conjContinuousLinearEquiv {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {γ : C(unitInterval × X, X)} (hγ : IsSchechterHomotopy γ)
    (L : X ≃L[ℝ] Y) :
    IsSchechterHomotopy
      ⟨fun p ↦ L (γ (p.1, L.symm p.2)),
        L.continuous.comp (γ.continuous.comp
          (continuous_fst.prodMk (L.symm.continuous.comp continuous_snd)))⟩ := by
  obtain ⟨hγ₀, ⟨inv, hinv_cont, hinv_l, hinv_r⟩, ⟨u₀, hγ₁, hγ_unif⟩⟩ := hγ
  refine ⟨fun y ↦ by simp [hγ₀], ?_, ?_⟩
  · refine ⟨fun p ↦ L (inv (p.1, L.symm p.2)),
      L.continuous.comp (hinv_cont.comp
        (continuous_fst.prodMk (L.symm.continuous.comp continuous_snd))),
      fun t y ↦ by simp [hinv_l], fun t z ↦ by simp [hinv_r]⟩
  · refine ⟨L u₀, fun y ↦ by simp [hγ₁], fun S hS ε hε ↦ ?_⟩
    let C : ℝ := max ‖(L : X →L[ℝ] Y)‖ 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
    have hS' : Bornology.IsBounded (L.symm '' S) :=
      (L.symm : Y →L[ℝ] X).lipschitzWith.isBounded_image hS
    obtain ⟨δ, hδ, hball⟩ := hγ_unif (L.symm '' S) hS' (ε / C) (div_pos hε hC_pos)
    refine ⟨δ, hδ, fun t ht y hy ↦ ?_⟩
    dsimp only [ContinuousMap.coe_mk]
    rw [← map_sub L]
    have hlt := hball t ht (L.symm y) (mem_image_of_mem _ hy)
    calc ‖L (γ (t, L.symm y) - u₀)‖
        ≤ ‖(L : X →L[ℝ] Y)‖ * ‖γ (t, L.symm y) - u₀‖ := (L : X →L[ℝ] Y).le_opNorm _
      _ ≤ C * ‖γ (t, L.symm y) - u₀‖ := mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg _)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hlt hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'

/-- On any nontrivial real normed space `X`, there exist a global homeomorphism isotopy `σ` and a
nonzero vector `v₀ ≠ 0` such that `concatDeformation σ radialContractMap` is a Schechter homotopy
collapsing `X` to `v₀` at `t = 1`. -/
theorem exists_concatDeformation_isSchechterHomotopy_ne_zero [Nontrivial X] :
    ∃ (σ : C(unitInterval × X, X)) (v₀ : X),
      v₀ ≠ 0 ∧ IsSchechterHomotopy (concatDeformation σ radialContractMap) ∧
      ∀ u : X, concatDeformation σ radialContractMap (1, u) = v₀ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : X)
  let σ : C(unitInterval × X, X) := ⟨fun p ↦ p.2 + (p.1 : ℝ) • v₀, by fun_prop⟩
  have hσ_inv : ∃ inv : unitInterval × X → X, Continuous inv ∧
      (∀ t : unitInterval, ∀ u : X, inv (t, σ (t, u)) = u) ∧
      (∀ t : unitInterval, ∀ y : X, σ (t, inv (t, y)) = y) :=
    ⟨fun p ↦ p.2 - (p.1 : ℝ) • v₀, by fun_prop, fun t u ↦ by simp [σ], fun t y ↦ by simp [σ]⟩
  refine ⟨σ, v₀, hv₀, isSchechterHomotopy_concatDeformation (fun u ↦ by simp [σ]) hσ_inv
    isSchechterHomotopy_radialContractMap, fun u ↦ ?_⟩
  rw [concatDeformation_one σ radialContractMap radialContractMap_zero, radialContractMap_one]
  simp [σ]

end RadialContraction

/-! ### Schechter linking and double linking -/

section LinkingDefs

variable {X : Type*} [NormedAddCommGroup X]

/-- A subset `A` *links* a subset `B` with respect to Schechter's contracting homeomorphism class
$\mathcal{H}$ if `A` and `B` are disjoint and every `γ` satisfying `IsSchechterHomotopy γ` carries
some point of `A` into `B` at some strictly positive time `t ∈ (0, 1]`. -/
def SchechterLinks (A B : Set X) : Prop :=
  Disjoint A B ∧
    ∀ γ : C(unitInterval × X, X), IsSchechterHomotopy γ →
      ∃ t : unitInterval, 0 < (t : ℝ) ∧ ∃ u ∈ A, γ (t, u) ∈ B

/-- Definitional equality for `PaperLib.Analysis.CalculusOfVariations.SchechterLinks`. -/
theorem schechterLinks_def (A B : Set X) :
    SchechterLinks A B =
      (Disjoint A B ∧ ∀ γ : C(unitInterval × X, X), IsSchechterHomotopy γ →
        ∃ t : unitInterval, 0 < (t : ℝ) ∧ ∃ u ∈ A, γ (t, u) ∈ B) := by
  rfl

/-- Characterization of `PaperLib.Analysis.CalculusOfVariations.SchechterLinks`. -/
theorem schechterLinks_iff {A B : Set X} :
    SchechterLinks A B ↔
      Disjoint A B ∧ ∀ γ : C(unitInterval × X, X), IsSchechterHomotopy γ →
        ∃ t : unitInterval, 0 < (t : ℝ) ∧ ∃ u ∈ A, γ (t, u) ∈ B := by
  rfl

/-- Disjointness of a Schechter linking pair. -/
theorem SchechterLinks.disjoint {A B : Set X} (h : SchechterLinks A B) : Disjoint A B :=
  h.1

/-- Positive-time intersection witness along any `γ` in Schechter's class $\mathcal{H}$. -/
theorem SchechterLinks.exists_mem {A B : Set X} (h : SchechterLinks A B)
    {γ : C(unitInterval × X, X)} (hγ : IsSchechterHomotopy γ) :
    ∃ t : unitInterval, 0 < (t : ℝ) ∧ ∃ u ∈ A, γ (t, u) ∈ B :=
  h.2 γ hγ

/-- Monotonicity of `PaperLib.Analysis.CalculusOfVariations.SchechterLinks` under enlarging
`A ⊆ A'` and `B ⊆ B'` while preserving disjointness. -/
theorem SchechterLinks.mono {A A' B B' : Set X} (h : SchechterLinks A B)
    (hA : A ⊆ A') (hB : B ⊆ B') (hdisj : Disjoint A' B') : SchechterLinks A' B' :=
  ⟨hdisj, fun γ hγ ↦ by
    obtain ⟨t, ht, u, huA, hγB⟩ := h.2 γ hγ
    exact ⟨t, ht, u, hA huA, hB hγB⟩⟩

/-- Minimax lower-bound witness: if `A` links `B` and `b ≤ f x` for all `x ∈ B`, then every
Schechter homotopy `γ` attains at least `b` at some point `(t, u) ∈ (0, 1] × A`. -/
theorem SchechterLinks.exists_le_comp {α : Type*} [Preorder α] {A B : Set X}
    (h : SchechterLinks A B) {f : X → α} {b : α} (hb : ∀ x ∈ B, b ≤ f x)
    {γ : C(unitInterval × X, X)} (hγ : IsSchechterHomotopy γ) :
    ∃ t : unitInterval, 0 < (t : ℝ) ∧ ∃ u ∈ A, b ≤ f (γ (t, u)) := by
  obtain ⟨t, ht, u, hu, hB⟩ := h.2 γ hγ
  exact ⟨t, ht, u, hu, hb _ hB⟩

/-- Dual minimax upper-bound witness: if `B` links `A` and `f x ≤ a` for all `x ∈ A`, then every
Schechter homotopy `γ` attains at most `a` at some point `(t, v) ∈ (0, 1] × B`. -/
theorem SchechterLinks.exists_comp_le {α : Type*} [Preorder α] {A B : Set X}
    (h : SchechterLinks B A) {f : X → α} {a : α} (ha : ∀ x ∈ A, f x ≤ a)
    {γ : C(unitInterval × X, X)} (hγ : IsSchechterHomotopy γ) :
    ∃ t : unitInterval, 0 < (t : ℝ) ∧ ∃ v ∈ B, f (γ (t, v)) ≤ a := by
  obtain ⟨t, ht, v, hv, hA⟩ := h.2 γ hγ
  exact ⟨t, ht, v, hv, ha _ hA⟩

/-- Two subsets `A, B ⊆ X` form a *Schechter double linking pair* if `A` links `B` and `B` links
`A` with respect to $\mathcal{H}$. -/
def SchechterDoubleLinks (A B : Set X) : Prop :=
  SchechterLinks A B ∧ SchechterLinks B A

/-- Definitional equality for `PaperLib.Analysis.CalculusOfVariations.SchechterDoubleLinks`. -/
theorem schechterDoubleLinks_def (A B : Set X) :
    SchechterDoubleLinks A B = (SchechterLinks A B ∧ SchechterLinks B A) := by
  rfl

/-- Characterization of `PaperLib.Analysis.CalculusOfVariations.SchechterDoubleLinks`. -/
theorem schechterDoubleLinks_iff {A B : Set X} :
    SchechterDoubleLinks A B ↔ SchechterLinks A B ∧ SchechterLinks B A := by
  rfl

/-- Forward linking component of `PaperLib.Analysis.CalculusOfVariations.SchechterDoubleLinks`. -/
theorem SchechterDoubleLinks.links {A B : Set X} (h : SchechterDoubleLinks A B) :
    SchechterLinks A B :=
  h.1

/-- Reverse linking component of `PaperLib.Analysis.CalculusOfVariations.SchechterDoubleLinks`. -/
theorem SchechterDoubleLinks.links_symm {A B : Set X} (h : SchechterDoubleLinks A B) :
    SchechterLinks B A :=
  h.2

/-- Symmetry of `PaperLib.Analysis.CalculusOfVariations.SchechterDoubleLinks`. -/
@[symm]
theorem SchechterDoubleLinks.symm {A B : Set X} (h : SchechterDoubleLinks A B) :
    SchechterDoubleLinks B A :=
  ⟨h.2, h.1⟩

/-- Symmetry equivalence for `PaperLib.Analysis.CalculusOfVariations.SchechterDoubleLinks`. -/
theorem schechterDoubleLinks_comm {A B : Set X} :
    SchechterDoubleLinks A B ↔ SchechterDoubleLinks B A :=
  ⟨SchechterDoubleLinks.symm, SchechterDoubleLinks.symm⟩

/-- Any Schechter double linking pair is disjoint. -/
theorem SchechterDoubleLinks.disjoint {A B : Set X} (h : SchechterDoubleLinks A B) :
    Disjoint A B :=
  h.1.disjoint

private lemma avoid_of_disjoint_of_forall_pos {A B : Set X} {γ : C(unitInterval × X, X)}
    (hγ₀ : ∀ u : X, γ (0, u) = u) (hdisj : Disjoint A B)
    (hno : ∀ t : unitInterval, 0 < (t : ℝ) → ∀ a ∈ A, γ (t, a) ∉ B)
    (t : unitInterval) {a : X} (ha : a ∈ A) : γ (t, a) ∉ B := by
  rcases (unitInterval.nonneg t).eq_or_lt with ht0 | ht_pos
  · have ht : t = 0 := Subtype.ext ht0.symm
    rw [ht, hγ₀]
    exact fun hB ↦ hdisj.le_bot ⟨ha, hB⟩
  · exact hno t ht_pos a ha

end LinkingDefs

section LinkingNormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If `SchechterLinks A B` on a real normed space, then `A` is nonempty. -/
theorem SchechterLinks.nonempty_left {A B : Set X} (h : SchechterLinks A B) : A.Nonempty := by
  obtain ⟨_, -, u, hu, -⟩ := h.2 radialContractMap isSchechterHomotopy_radialContractMap
  exact ⟨u, hu⟩

/-- If `SchechterLinks A B` on a real normed space, then `B` is nonempty. -/
theorem SchechterLinks.nonempty_right {A B : Set X} (h : SchechterLinks A B) : B.Nonempty := by
  obtain ⟨t, -, u, -, hB⟩ := h.2 radialContractMap isSchechterHomotopy_radialContractMap
  exact ⟨radialContractMap (t, u), hB⟩

/-- Invariance of `PaperLib.Analysis.CalculusOfVariations.SchechterLinks` under continuous linear
equivalences. -/
theorem SchechterLinks.image_continuousLinearEquiv {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {A B : Set X} (h : SchechterLinks A B) (L : X ≃L[ℝ] Y) :
    SchechterLinks (L '' A) (L '' B) := by
  refine ⟨Set.disjoint_image_of_injective L.injective h.disjoint, fun γ hγ ↦ ?_⟩
  obtain ⟨t, ht, u, hu, hB⟩ := h.2 _ (hγ.conjContinuousLinearEquiv L.symm)
  refine ⟨t, ht, L u, mem_image_of_mem L hu, ?_⟩
  dsimp only [ContinuousMap.coe_mk] at hB
  rw [L.symm_symm] at hB
  exact ⟨L.symm (γ (t, L u)), hB, L.apply_symm_apply _⟩

/-- Invariance of `PaperLib.Analysis.CalculusOfVariations.SchechterDoubleLinks` under continuous
linear equivalences. -/
theorem SchechterDoubleLinks.image_continuousLinearEquiv {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {A B : Set X} (h : SchechterDoubleLinks A B) (L : X ≃L[ℝ] Y) :
    SchechterDoubleLinks (L '' A) (L '' B) :=
  ⟨h.1.image_continuousLinearEquiv L, h.2.image_continuousLinearEquiv L⟩

/-! ### Theorem 1: Two-point versus sphere double linking (Schechter Example 1, §2.6) -/

omit [NormedSpace ℝ X] in
/-- Any nonempty sphere `Metric.sphere c R` links every disjoint subset `A ⊆ X` that contains a
point `x₁ ∈ Metric.ball c R`: tracking the preimage curve `t ↦ γ(t, ·)⁻¹(x₁)` keeps it trapped
inside the bounded ball `Metric.ball c R` by connectedness of `[0, 1)`, forcing the terminal
collapse point of `γ` to equal `x₁ ∈ A`. -/
theorem schechterLinks_sphere_of_mem_ball {c x₁ : X} {R : ℝ} {A : Set X}
    (hdisj : Disjoint (Metric.sphere c R) A) (hsph : (Metric.sphere c R).Nonempty)
    (hx₁A : x₁ ∈ A) (hx₁B : x₁ ∈ Metric.ball c R) :
    SchechterLinks (Metric.sphere c R) A := by
  refine ⟨hdisj, fun γ hγ ↦ ?_⟩
  by_contra! hno
  obtain ⟨hγ₀, ⟨inv, hinv_cont, hinv_l, hinv_r⟩, ⟨u₀, hγ₁, hγ_unif⟩⟩ := hγ
  -- Step 1: Extend avoidance of `A` (and `x₁`) to all `t ∈ [0, 1]`
  have havoid : ∀ (t : unitInterval), ∀ b ∈ Metric.sphere c R, γ (t, b) ≠ x₁ := fun t b hb hEq ↦
    avoid_of_disjoint_of_forall_pos hγ₀ hdisj hno t hb (hEq ▸ hx₁A)
  -- Step 2: Keep the preimage curve `q(t) = inv(t, x₁)` inside `Metric.ball c R` on `[0, 1)`
  let q : Ico (0 : ℝ) 1 → X := fun t ↦ inv (t, x₁)
  have hq_cont : Continuous q := hinv_cont.comp (continuous_id.prodMk continuous_const)
  let t₀ : Ico (0 : ℝ) 1 := ⟨0, left_mem_Ico.mpr zero_lt_one⟩
  have hq₀ : q t₀ = x₁ := by
    have h := hinv_l t₀ x₁
    rwa [icoZero_toUnitInterval_eq_zero, hγ₀] at h
  have hq_ne : ∀ t : Ico (0 : ℝ) 1, ‖q t - c‖ ≠ R := by
    intro t hnorm
    have hmem : q t ∈ Metric.sphere c R := by rwa [Metric.mem_sphere, dist_eq_norm]
    exact havoid ⟨t.1, t.2.1, t.2.2.le⟩ (q t) hmem (hinv_r t x₁)
  have hq_ball : ∀ t : Ico (0 : ℝ) 1, q t ∈ Metric.ball c R := by
    intro t
    rw [Metric.mem_ball, dist_eq_norm]
    by_contra! hge
    have : PreconnectedSpace (Ico (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ico
    have hf_cont : Continuous (fun s : Ico (0 : ℝ) 1 ↦ ‖q s - c‖) :=
      (hq_cont.sub continuous_const).norm
    have h0_lt : ‖q t₀ - c‖ < R := by simpa only [hq₀, Metric.mem_ball, dist_eq_norm] using hx₁B
    obtain ⟨s, hs⟩ := intermediate_value_univ t₀ t hf_cont ⟨h0_lt.le, hge⟩
    exact hq_ne s hs
  -- Step 3: Uniform convergence on `Metric.ball c R` forces `u₀ = x₁ ∈ A`
  have hu₀_eq : u₀ = x₁ := by
    by_contra hne
    have hε : 0 < ‖x₁ - u₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    obtain ⟨δ, hδ, hball⟩ := hγ_unif (Metric.ball c R) Metric.isBounded_ball ‖x₁ - u₀‖ hε
    let s : Ico (0 : ℝ) 1 :=
      ⟨max 0 (1 - δ / 2), le_max_left _ _, max_lt zero_lt_one (by linarith)⟩
    have hs_gt : 1 - δ < s.1 := by linarith [le_max_right (0 : ℝ) (1 - δ / 2)]
    have hlt := hball ⟨s.1, s.2.1, s.2.2.le⟩ hs_gt (q s) (hq_ball s)
    rw [hinv_r s x₁] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨b₀, hb₀⟩ := hsph
  exact hno 1 zero_lt_one b₀ hb₀ (by rw [hγ₁ b₀, hu₀_eq]; exact hx₁A)

/-- **Two-point versus sphere double linking (general center).** In any real normed space `X`, if
`‖x₁ - c‖ < R` and `R < ‖x₂ - c‖`, then the two-point set `{x₁, x₂}` and the sphere
`Metric.sphere c R` form a Schechter double linking pair. -/
theorem schechterDoubleLinks_pair_sphere_center {c x₁ x₂ : X} {R : ℝ}
    (hx₁ : ‖x₁ - c‖ < R) (hx₂ : R < ‖x₂ - c‖) :
    SchechterDoubleLinks ({x₁, x₂} : Set X) (Metric.sphere c R) := by
  have hR_pos : 0 < R := (norm_nonneg _).trans_lt hx₁
  have hx₂_pos : 0 < ‖x₂ - c‖ := hR_pos.trans hx₂
  have hdisj : Disjoint ({x₁, x₂} : Set X) (Metric.sphere c R) := by
    rw [disjoint_left]
    rintro x (rfl | rfl) hx <;> rw [Metric.mem_sphere, dist_eq_norm] at hx
    · exact hx₁.ne hx
    · exact hx₂.ne' hx
  refine ⟨⟨hdisj, fun γ hγ ↦ ?_⟩, ?_⟩
  -- Step 1: `{x₁, x₂}` links `Metric.sphere c R` by the intermediate-value theorem
  · obtain ⟨hγ₀, -, ⟨u₀, hγ₁, -⟩⟩ := hγ
    rcases le_or_gt R ‖u₀ - c‖ with hRu₀ | hRu₀
    · let g : ℝ → ℝ := fun s ↦ ‖γ (projIcc 0 1 zero_le_one s, x₁) - c‖
      have hg_cont : Continuous g := by fun_prop
      have hg0 : g 0 = ‖x₁ - c‖ := by simp [g, hγ₀]
      have hg1 : g 1 = ‖u₀ - c‖ := by simp [g, hγ₁]
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn
        ⟨hg0 ▸ hx₁.le, hg1 ▸ hRu₀⟩
      have hmem : γ (⟨s, hs⟩, x₁) ∈ Metric.sphere c R := by
        rw [Metric.mem_sphere, dist_eq_norm]
        simpa only [g, projIcc_of_mem zero_le_one hs] using hgs
      have hs_pos : 0 < s := hs.1.lt_of_ne' fun hs0 ↦ by
        subst hs0; exact hx₁.ne (hg0 ▸ hgs)
      exact ⟨⟨s, hs⟩, hs_pos, x₁, Or.inl rfl, hmem⟩
    · let g : ℝ → ℝ := fun s ↦ ‖γ (projIcc 0 1 zero_le_one s, x₂) - c‖
      have hg_cont : Continuous g := by fun_prop
      have hg0 : g 0 = ‖x₂ - c‖ := by simp [g, hγ₀]
      have hg1 : g 1 = ‖u₀ - c‖ := by simp [g, hγ₁]
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' zero_le_one hg_cont.continuousOn
        ⟨hg1 ▸ hRu₀.le, hg0 ▸ hx₂.le⟩
      have hmem : γ (⟨s, hs⟩, x₂) ∈ Metric.sphere c R := by
        rw [Metric.mem_sphere, dist_eq_norm]
        simpa only [g, projIcc_of_mem zero_le_one hs] using hgs
      have hs_pos : 0 < s := hs.1.lt_of_ne' fun hs0 ↦ by
        subst hs0; exact hx₂.ne' (hg0 ▸ hgs)
      exact ⟨⟨s, hs⟩, hs_pos, x₂, Or.inr rfl, hmem⟩
  -- Step 2: `Metric.sphere c R` links `{x₁, x₂}` since `x₁ ∈ Metric.ball c R`
  · have hsph : (Metric.sphere c R).Nonempty := by
      refine ⟨c + (R / ‖x₂ - c‖) • (x₂ - c), ?_⟩
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_pos hR_pos hx₂_pos).le, div_mul_cancel₀ R hx₂_pos.ne']
    exact schechterLinks_sphere_of_mem_ball hdisj.symm hsph (Or.inl rfl)
      (by rwa [Metric.mem_ball, dist_eq_norm])

/-- **Two-point versus sphere double linking.** In any real normed space `X`, for `0 < R` and
`ξ₀ : X` with `R < ‖ξ₀‖`, the pair `{0, ξ₀}` and the sphere `Metric.sphere 0 R` form a Schechter
double linking pair. -/
theorem schechterDoubleLinks_pair_sphere {R : ℝ} {ξ₀ : X} (hR : 0 < R) (hξ : R < ‖ξ₀‖) :
    SchechterDoubleLinks ({0, ξ₀} : Set X) (Metric.sphere 0 R) :=
  schechterDoubleLinks_pair_sphere_center (by simpa using hR) (by simpa using hξ)

/-- One-sided linking: on any nontrivial real normed space `X`, `Metric.sphere 0 R` links `{0}` for
every `0 < R`. -/
theorem schechterLinks_sphere_singleton_zero [Nontrivial X] {R : ℝ} (hR : 0 < R) :
    SchechterLinks (Metric.sphere (0 : X) R) {0} := by
  have hdisj : Disjoint (Metric.sphere (0 : X) R) {0} := by
    simp [hR.ne]
  exact schechterLinks_sphere_of_mem_ball hdisj (NormedSpace.sphere_nonempty.mpr hR.le)
    (mem_singleton 0) (Metric.mem_ball_self hR)

/-- Negative linking result: for `0 < R`, the singleton `{0}` does not link `Metric.sphere 0 R`
because `radialContractMap` fixes `0` for all `t ∈ [0, 1]`. -/
theorem not_schechterLinks_singleton_zero_sphere {R : ℝ} (hR : 0 < R) :
    ¬ SchechterLinks ({0} : Set X) (Metric.sphere 0 R) := by
  intro h
  obtain ⟨t, -, u, rfl, hmem⟩ := h.2 radialContractMap isSchechterHomotopy_radialContractMap
  simp only [radialContractMap_apply, smul_zero, Metric.mem_sphere, dist_zero_right,
    norm_zero] at hmem
  exact hR.ne hmem

/-- Negative double-linking result: for `0 < R`, `{0}` and `Metric.sphere 0 R` do not form a
Schechter double linking pair (strictly separating `SchechterLinks` from `SchechterDoubleLinks` when
`X` is nontrivial). -/
theorem not_schechterDoubleLinks_singleton_zero_sphere {R : ℝ} (hR : 0 < R) :
    ¬ SchechterDoubleLinks ({0} : Set X) (Metric.sphere 0 R) :=
  fun h ↦ not_schechterLinks_singleton_zero_sphere hR h.1

/-! ### Theorem 2: Finite-dimensional sphere versus split half-cylinder (Schechter Example 7) -/

/-- Auxiliary nonlinear splitting map `ψ x = (P x - ℓ(P x) e) - max(‖x‖ - R, -ℓ(P x)) e` whose zero
locus characterizes the split half-cylinder. -/
private def halfCylinderDetector (P : X →L[ℝ] X) (ℓ : StrongDual ℝ X) (e : X) (R : ℝ) (x : X) : X :=
  (P x - ℓ (P x) • e) + (-max (‖x‖ - R) (-ℓ (P x))) • e

private lemma continuous_halfCylinderDetector (P : X →L[ℝ] X) (ℓ : StrongDual ℝ X) (e : X)
    (R : ℝ) : Continuous (halfCylinderDetector P ℓ e R) := by
  unfold halfCylinderDetector
  fun_prop

private lemma halfCylinderDetector_mem_range {P : X →L[ℝ] X} {e : X} (heP : P e = e)
    (ℓ : StrongDual ℝ X) (R : ℝ) (x : X) :
    halfCylinderDetector P ℓ e R x ∈ LinearMap.range (P : X →ₗ[ℝ] X) := by
  have heV : e ∈ LinearMap.range (P : X →ₗ[ℝ] X) := ⟨e, heP⟩
  exact Submodule.add_mem _ (Submodule.sub_mem _ ⟨x, rfl⟩ (Submodule.smul_mem _ _ heV))
    (Submodule.smul_mem _ _ heV)

private lemma apply_dual_halfCylinderDetector {P : X →L[ℝ] X} {ℓ : StrongDual ℝ X} {e : X}
    (hℓe : ℓ e = 1) (R : ℝ) (x : X) :
    ℓ (halfCylinderDetector P ℓ e R x) = -max (‖x‖ - R) (-ℓ (P x)) := by
  simp [halfCylinderDetector, map_add, map_sub, map_smul, smul_eq_mul, hℓe]

private lemma halfCylinderDetector_eq_zero_iff {P : X →L[ℝ] X} (hP : P.comp P = P)
    {ℓ : StrongDual ℝ X} {e : X} (heP : P e = e) (hℓe : ℓ e = 1) (R : ℝ) (x : X) :
    halfCylinderDetector P ℓ e R x = 0 ↔
      x ∈ {w : X | P w = 0 ∧ ‖w‖ ≤ R} ∪
        {u : X | ∃ w : X, P w = 0 ∧ ∃ s : ℝ, 0 ≤ s ∧ u = w + s • e ∧ ‖u‖ = R} := by
  have hP_idem : ∀ y : X, P (P y) = P y := fun y ↦ DFunLike.congr_fun hP y
  constructor
  · intro h0
    have hm : max (‖x‖ - R) (-ℓ (P x)) = 0 := by
      have hℓ0 := congrArg ℓ h0
      rw [apply_dual_halfCylinderDetector hℓe, map_zero, neg_eq_zero] at hℓ0
      exact hℓ0
    have hPx : P x = ℓ (P x) • e := by
      rw [halfCylinderDetector, hm, neg_zero, zero_smul, add_zero, sub_eq_zero] at h0
      exact h0
    have hxR : ‖x‖ ≤ R := sub_nonpos.mp ((le_max_left (‖x‖ - R) (-ℓ (P x))).trans_eq hm)
    have hs_nn : 0 ≤ ℓ (P x) := neg_nonpos.mp ((le_max_right (‖x‖ - R) (-ℓ (P x))).trans_eq hm)
    rcases max_choice (‖x‖ - R) (-ℓ (P x)) with hmax | hmax
    · right
      have hnorm_eq : ‖x‖ = R := sub_eq_zero.mp (hmax.symm.trans hm)
      refine ⟨x - P x, by rw [map_sub, hP_idem, sub_self], ℓ (P x), hs_nn, ?_, hnorm_eq⟩
      rw [← hPx, sub_add_cancel]
    · left
      have hs0 : ℓ (P x) = 0 := neg_eq_zero.mp (hmax.symm.trans hm)
      rw [hs0, zero_smul] at hPx
      exact ⟨hPx, hxR⟩
  · rintro (⟨hPx, hxR⟩ | ⟨w, hPw, s, hs, rfl, hnorm⟩)
    · have hm : max (‖x‖ - R) 0 = 0 := max_eq_right (sub_nonpos.mpr hxR)
      simp [halfCylinderDetector, hPx, hm]
    · have hPx : P (w + s • e) = s • e := by rw [map_add, hPw, map_smul, heP, zero_add]
      have hℓP : ℓ (P (w + s • e)) = s := by rw [hPx, map_smul, hℓe, smul_eq_mul, mul_one]
      have hm : max (‖w + s • e‖ - R) (-s) = 0 := by
        rw [hnorm, sub_self]
        exact max_eq_left (neg_nonpos.mpr hs)
      simp only [halfCylinderDetector]
      rw [hℓP, hPx, hm, neg_zero, zero_smul, add_zero, sub_self]

private lemma linear_homotopy_halfCylinderDetector_ne_zero {P : X →L[ℝ] X}
    {ℓ : StrongDual ℝ X} {e : X} (he_norm : ‖e‖ = 1) (hℓe : ℓ e = 1)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {v : X} (hvP : P v = v) (hv_norm : ‖v‖ = r) :
    (1 - θ) • v + θ • halfCylinderDetector P ℓ e R v ≠ 0 := by
  intro hEq
  let m : ℝ := -max (r - R) (-ℓ v)
  have hdet : halfCylinderDetector P ℓ e R v = (v - ℓ v • e) + m • e := by
    simp only [halfCylinderDetector, hvP, hv_norm, m]
  have hℓ_eq : (1 - θ) * ℓ v + θ * m = 0 := by
    have happ := congrArg ℓ hEq
    rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul,
      apply_dual_halfCylinderDetector hℓe, hvP, hv_norm] at happ
    exact happ
  have hsub : v - ℓ v • e = 0 := by
    have hEq' : (1 - θ) • (v - ℓ v • e) + θ • (v - ℓ v • e) +
        ((1 - θ) * ℓ v + θ * m) • e = 0 := by
      rw [hdet] at hEq
      calc
        (1 - θ) • (v - ℓ v • e) + θ • (v - ℓ v • e) + ((1 - θ) * ℓ v + θ * m) • e
            = (1 - θ) • v + θ • ((v - ℓ v • e) + m • e) := by
              simp only [smul_sub, smul_add, add_smul, mul_smul]
              abel
        _ = 0 := hEq
    rw [hℓ_eq, zero_smul, add_zero, ← add_smul, sub_add_cancel, one_smul] at hEq'
    exact hEq'
  have hv_eq : v = ℓ v • e := sub_eq_zero.mp hsub
  have habs : |ℓ v| = r := by
    have hn := congrArg norm hv_eq
    rwa [hv_norm, norm_smul, Real.norm_eq_abs, he_norm, mul_one, eq_comm] at hn
  rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
  · have hm_pos : 0 < m := by
      dsimp only [m]
      rw [hpos, neg_pos]
      exact max_lt (sub_neg.mpr hrR) (neg_neg_of_pos hr)
    rcases (sub_nonneg.mpr hθ.2).eq_or_lt with hθ1 | hθ1
    · have hθ_eq : θ = 1 := by linarith
      rw [hθ_eq, sub_self, zero_mul, zero_add, one_mul] at hℓ_eq
      exact hm_pos.ne' hℓ_eq
    · have h1 : 0 < (1 - θ) * r := mul_pos hθ1 hr
      have h2 : 0 ≤ θ * m := mul_nonneg hθ.1 hm_pos.le
      rw [hpos] at hℓ_eq
      linarith
  · have hm_eq : m = -r := by
      dsimp only [m]
      rw [hneg, neg_neg, max_eq_right (by linarith : r - R ≤ r)]
    rw [hneg, hm_eq] at hℓ_eq
    linarith

private lemma frontier_image_ball_mem_projSphere {P : X →L[ℝ] X}
    (hP_idem : ∀ x : X, P (P x) = P x)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eV : LinearMap.range (P : X →ₗ[ℝ] X) ≃L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    ∀ y ∈ frontier (eV.toHomeomorph '' Metric.ball (0 : LinearMap.range (P : X →ₗ[ℝ] X)) r),
      (eV.symm y : X) ∈ {v : X | P v = v ∧ ‖v‖ = r} := by
  rw [← eV.toHomeomorph.image_frontier,
    frontier_ball (0 : LinearMap.range (P : X →ₗ[ℝ] X)) hr.ne']
  rintro _ ⟨v, hv, rfl⟩
  have hv_eq : eV.symm (eV.toHomeomorph v) = v := eV.symm_apply_apply v
  rw [hv_eq]
  obtain ⟨x, hx⟩ := v.2
  have hPv : P (v : X) = (v : X) := by rw [← hx]; exact hP_idem x
  exact ⟨hPv, by simpa [Metric.mem_sphere, dist_zero_right] using hv⟩

private lemma brouwerDegree_halfCylinderDetector_eq_one {P : X →L[ℝ] X}
    (hP_idem : ∀ x : X, P (P x) = P x) {ℓ : StrongDual ℝ X} {e : X}
    (heP : P e = e) (he_norm : ‖e‖ = 1) (hℓe : ℓ e = 1) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    [FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X))] :
    let V := LinearMap.range (P : X →ₗ[ℝ] X)
    let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
    let eV : V ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
    let U : Set E := eV.toHomeomorph '' Metric.ball (0 : V) r
    let ψV : X → V := fun x ↦
      ⟨halfCylinderDetector P ℓ e R x, halfCylinderDetector_mem_range heP ℓ R x⟩
    Dynamics.brouwerDegree (fun y ↦ eV (ψV (eV.symm y : X))) U 0 = 1 := by
  intro V E eV U ψV
  have hU_open : IsOpen U := eV.toHomeomorph.isOpen_image.mpr Metric.isOpen_ball
  have hU_bdd : Bornology.IsBounded U :=
    (eV : V →L[ℝ] E).lipschitzWith.isBounded_image Metric.isBounded_ball
  have h0_U : (0 : E) ∈ U := ⟨0, Metric.mem_ball_self hr, map_zero eV⟩
  have hψV_cont : Continuous ψV := (continuous_halfCylinderDetector P ℓ e R).subtype_mk _
  let f₀ : E → E := fun y ↦ eV (ψV (eV.symm y : X))
  have hf₀_cont : Continuous f₀ :=
    eV.continuous.comp (hψV_cont.comp (continuous_subtype_val.comp eV.symm.continuous))
  have hhom : Dynamics.brouwerDegree f₀ U 0 = Dynamics.brouwerDegree id U 0 := by
    refine Dynamics.brouwerDegree_eq_of_straightLine_notMem_frontier hU_open hU_bdd
      continuousOn_id hf₀_cont.continuousOn fun θ hθ y hy hEq ↦ ?_
    obtain ⟨hvP, hvr⟩ := frontier_image_ball_mem_projSphere hP_idem eV hr y hy
    have hX : (1 - θ) • (eV.symm y : X) + θ • halfCylinderDetector P ℓ e R (eV.symm y) = 0 := by
      have hV := congrArg (fun z : E ↦ (eV.symm z : X)) hEq
      simpa only [f₀, id_eq, map_add, map_smul, map_zero, Submodule.coe_add, Submodule.coe_smul,
        Submodule.coe_zero, eV.symm_apply_apply] using hV
    exact linear_homotopy_halfCylinderDetector_ne_zero he_norm hℓe hr hrR hθ hvP hvr hX
  rw [hhom, Dynamics.brouwerDegree_id hU_open hU_bdd h0_U]

private lemma schechterLinks_projSphere_halfCylinder {P : X →L[ℝ] X} (hP : P.comp P = P)
    [FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X))] {ℓ : StrongDual ℝ X} {e : X}
    (heP : P e = e) (he_norm : ‖e‖ = 1) (hℓe : ℓ e = 1) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hdisj : Disjoint
      {v : X | P v = v ∧ ‖v‖ = r}
      ({w : X | P w = 0 ∧ ‖w‖ ≤ R} ∪
        {u : X | ∃ w : X, P w = 0 ∧ ∃ s : ℝ, 0 ≤ s ∧ u = w + s • e ∧ ‖u‖ = R})) :
    SchechterLinks
      {v : X | P v = v ∧ ‖v‖ = r}
      ({w : X | P w = 0 ∧ ‖w‖ ≤ R} ∪
        {u : X | ∃ w : X, P w = 0 ∧ ∃ s : ℝ, 0 ≤ s ∧ u = w + s • e ∧ ‖u‖ = R}) := by
  let A : Set X := {v : X | P v = v ∧ ‖v‖ = r}
  let B : Set X := {w : X | P w = 0 ∧ ‖w‖ ≤ R} ∪
    {u : X | ∃ w : X, P w = 0 ∧ ∃ s : ℝ, 0 ≤ s ∧ u = w + s • e ∧ ‖u‖ = R}
  have hP_idem : ∀ x : X, P (P x) = P x := fun x ↦ DFunLike.congr_fun hP x
  have hre_A : r • e ∈ A :=
    ⟨by rw [map_smul, heP], by rw [norm_smul, Real.norm_of_nonneg hr.le, he_norm, mul_one]⟩
  let V : Submodule ℝ X := LinearMap.range (P : X →ₗ[ℝ] X)
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let eV : V ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let U : Set E := eV.toHomeomorph '' Metric.ball (0 : V) r
  have hU_open : IsOpen U := eV.toHomeomorph.isOpen_image.mpr Metric.isOpen_ball
  have hU_bdd : Bornology.IsBounded U :=
    (eV : V →L[ℝ] E).lipschitzWith.isBounded_image Metric.isBounded_ball
  let ψV : X → V := fun x ↦
    ⟨halfCylinderDetector P ℓ e R x, halfCylinderDetector_mem_range heP ℓ R x⟩
  have hψV_cont : Continuous ψV := (continuous_halfCylinderDetector P ℓ e R).subtype_mk _
  have hψV_zero : ∀ x : X, ψV x = 0 ↔ x ∈ B := fun x ↦
    Subtype.ext_iff.trans (halfCylinderDetector_eq_zero_iff hP heP hℓe R x)
  let f₀ : E → E := fun y ↦ eV (ψV (eV.symm y : X))
  have hdeg_f₀ : Dynamics.brouwerDegree f₀ U 0 = 1 :=
    brouwerDegree_halfCylinderDetector_eq_one hP_idem heP he_norm hℓe hr hrR
  refine ⟨hdisj, fun γ hγ ↦ ?_⟩
  by_contra! hno
  obtain ⟨hγ₀, -, ⟨u₀, hγ₁, -⟩⟩ := hγ
  -- Step 1: Extend avoidance of `B` to all `t ∈ [0, 1]`
  have havoid : ∀ (t : unitInterval), ∀ v ∈ A, γ (t, v) ∉ B := fun t v hv ↦
    avoid_of_disjoint_of_forall_pos hγ₀ hdisj hno t hv
  -- Step 2: Apply Brouwer degree homotopy invariance to `H(t, y) = eV (ψV (γ(t, eV⁻¹ y)))`
  let H : ℝ → E → E := fun t y ↦ eV (ψV (γ (projIcc 0 1 zero_le_one t, (eV.symm y : X))))
  have hH_cont : Continuous (Function.uncurry H) := by
    refine eV.continuous.comp (hψV_cont.comp (γ.continuous.comp ?_))
    exact (continuous_projIcc.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (eV.symm.continuous.comp continuous_snd))
  have hH_fr : ∀ t ∈ Icc (0 : ℝ) 1, (0 : E) ∉ H t '' frontier U := by
    rintro t ht ⟨y, hy, hEq⟩
    have hzero : ψV (γ (⟨t, ht⟩, (eV.symm y : X))) = 0 := by
      have h1 := eV.injective (hEq.trans (map_zero eV).symm)
      rwa [projIcc_of_mem zero_le_one ht] at h1
    exact havoid ⟨t, ht⟩ (eV.symm y)
      (frontier_image_ball_mem_projSphere hP_idem eV hr y hy) ((hψV_zero _).mp hzero)
  have hH₀ : H 0 = f₀ := by
    ext y
    simp only [H, f₀, projIcc_left]
    have h0_eq : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : unitInterval) = 0 := rfl
    rw [h0_eq, hγ₀]
  have hH₁ : H 1 = fun _ ↦ eV (ψV u₀) := by
    ext y
    simp only [H, projIcc_right]
    have h1_eq : (⟨1, right_mem_Icc.mpr zero_le_one⟩ : unitInterval) = 1 := rfl
    rw [h1_eq, hγ₁]
  have hdeg₁ : Dynamics.brouwerDegree (H 1) U 0 = 1 := by
    rw [Dynamics.brouwerDegree_homotopy_invariant_one hU_open hU_bdd hH_cont.continuousOn
      continuousOn_const hH_fr, hH₀, hdeg_f₀]
  -- Step 3: Kronecker existence forces `u₀ ∈ B`, contradicting `γ(1, r • e) = u₀`
  obtain ⟨y, -, hy0⟩ := Dynamics.exists_mem_and_eq_of_brouwerDegree_ne_zero hU_open hU_bdd
    (hH₁ ▸ continuousOn_const) (hH_fr 1 (right_mem_Icc.mpr zero_le_one)) (by omega)
  rw [hH₁] at hy0
  have hu₀_B : u₀ ∈ B := (hψV_zero u₀).mp (eV.injective (hy0.trans (map_zero eV).symm))
  exact hno 1 zero_lt_one (r • e) hre_A (by rw [hγ₁]; exact hu₀_B)

/-- For a continuous linear operator `P : X →L[ℝ] X` with finite-dimensional range, the sphere
`{v : X | P v = v ∧ ‖v‖ = r}` inside the fixed subspace of `P` is compact. -/
theorem isCompact_projFixed_inter_sphere (P : X →L[ℝ] X)
    [FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X))] (r : ℝ) :
    IsCompact {v : X | P v = v ∧ ‖v‖ = r} := by
  let V : Submodule ℝ X := LinearMap.range (P : X →ₗ[ℝ] X)
  have hsub : {v : X | P v = v ∧ ‖v‖ = r} ⊆ Subtype.val '' Metric.sphere (0 : V) r := by
    rintro v ⟨hvP, hvr⟩
    exact ⟨⟨v, v, hvP⟩, by simpa [Metric.mem_sphere, dist_zero_right] using hvr, rfl⟩
  have hcl : IsClosed {v : X | P v = v ∧ ‖v‖ = r} :=
    (isClosed_eq P.continuous continuous_id).inter (isClosed_eq continuous_norm continuous_const)
  exact ((isCompact_sphere (0 : V) r).image continuous_subtype_val).of_isClosed_subset hcl hsub

private lemma schechterLinks_halfCylinder_projSphere {P : X →L[ℝ] X} (hP : P.comp P = P)
    [FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X))] {ℓ : StrongDual ℝ X} {e : X}
    (heP : P e = e) (he_norm : ‖e‖ = 1) (hℓe : ℓ e = 1) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hdisj : Disjoint
      {v : X | P v = v ∧ ‖v‖ = r}
      ({w : X | P w = 0 ∧ ‖w‖ ≤ R} ∪
        {u : X | ∃ w : X, P w = 0 ∧ ∃ s : ℝ, 0 ≤ s ∧ u = w + s • e ∧ ‖u‖ = R})) :
    SchechterLinks
      ({w : X | P w = 0 ∧ ‖w‖ ≤ R} ∪
        {u : X | ∃ w : X, P w = 0 ∧ ∃ s : ℝ, 0 ≤ s ∧ u = w + s • e ∧ ‖u‖ = R})
      {v : X | P v = v ∧ ‖v‖ = r} := by
  let A : Set X := {v : X | P v = v ∧ ‖v‖ = r}
  let B : Set X := {w : X | P w = 0 ∧ ‖w‖ ≤ R} ∪
    {u : X | ∃ w : X, P w = 0 ∧ ∃ s : ℝ, 0 ≤ s ∧ u = w + s • e ∧ ‖u‖ = R}
  have hP_idem : ∀ x : X, P (P x) = P x := fun x ↦ DFunLike.congr_fun hP x
  have hre_A : r • e ∈ A :=
    ⟨by rw [map_smul, heP], by rw [norm_smul, Real.norm_of_nonneg hr.le, he_norm, mul_one]⟩
  let V : Submodule ℝ X := LinearMap.range (P : X →ₗ[ℝ] X)
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let eV : V ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let U : Set E := eV.toHomeomorph '' Metric.ball (0 : V) r
  have hU_open : IsOpen U := eV.toHomeomorph.isOpen_image.mpr Metric.isOpen_ball
  have hU_bdd : Bornology.IsBounded U :=
    (eV : V →L[ℝ] E).lipschitzWith.isBounded_image Metric.isBounded_ball
  let ψV : X → V := fun x ↦
    ⟨halfCylinderDetector P ℓ e R x, halfCylinderDetector_mem_range heP ℓ R x⟩
  have hψV_cont : Continuous ψV := (continuous_halfCylinderDetector P ℓ e R).subtype_mk _
  have hψV_zero : ∀ x : X, ψV x = 0 ↔ x ∈ B := fun x ↦
    Subtype.ext_iff.trans (halfCylinderDetector_eq_zero_iff hP heP hℓe R x)
  let f₀ : E → E := fun y ↦ eV (ψV (eV.symm y : X))
  have hdeg_f₀ : Dynamics.brouwerDegree f₀ U 0 = 1 :=
    brouwerDegree_halfCylinderDetector_eq_one hP_idem heP he_norm hℓe hr hrR
  refine ⟨hdisj.symm, fun γ hγ ↦ ?_⟩
  by_contra! hno
  obtain ⟨hγ₀, ⟨inv, hinv_cont, hinv_l, hinv_r⟩, ⟨u₀, hγ₁, hγ_unif⟩⟩ := hγ
  -- Step 1: Separate `u₀ ∉ A` from compact `A` and pick `t₀ < 1` collapsing `closedBall 0 R`
  have havoid : ∀ (t : unitInterval), ∀ b ∈ B, γ (t, b) ∉ A := fun t b hb ↦
    avoid_of_disjoint_of_forall_pos hγ₀ hdisj.symm hno t hb
  have h0_B : (0 : X) ∈ B := Or.inl ⟨map_zero P, by rw [norm_zero]; linarith⟩
  have hu₀_not_A : u₀ ∉ A := by rw [← hγ₁ 0]; exact havoid 1 0 h0_B
  have hA_comp : IsCompact A := isCompact_projFixed_inter_sphere P r
  obtain ⟨v₀, hv₀_A, hv₀_min⟩ := hA_comp.exists_isMinOn ⟨r • e, hre_A⟩
    (continuous_id.sub continuous_const).norm.continuousOn
  let δ₀ : ℝ := ‖v₀ - u₀‖
  have hδ₀_pos : 0 < δ₀ := norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq ↦ hu₀_not_A (hEq ▸ hv₀_A))
  obtain ⟨η, hη_pos, hη_ball⟩ :=
    hγ_unif (Metric.closedBall 0 R) Metric.isBounded_closedBall δ₀ hδ₀_pos
  let t₀ : ℝ := max 0 (1 - η / 2)
  have ht₀_nn : 0 ≤ t₀ := le_max_left _ _
  have ht₀_lt : t₀ < 1 := max_lt zero_lt_one (by linarith)
  have ht₀_gt : 1 - η < t₀ := by linarith [le_max_right (0 : ℝ) (1 - η / 2)]
  -- Step 2: Inverse homotopy `K(s, y) = eV (ψV (inv(s * t₀, eV⁻¹ y)))` gives `deg(K 1, U, 0) = 1`
  let τ : ℝ → Ico (0 : ℝ) 1 := fun s ↦
    ⟨(projIcc 0 1 zero_le_one s : ℝ) * t₀,
      mul_nonneg (projIcc 0 1 zero_le_one s).2.1 ht₀_nn,
      (mul_le_of_le_one_left ht₀_nn (projIcc 0 1 zero_le_one s).2.2).trans_lt ht₀_lt⟩
  have hτ_cont : Continuous τ := Continuous.subtype_mk (by fun_prop) _
  let K : ℝ → E → E := fun s y ↦ eV (ψV (inv (τ s, (eV.symm y : X))))
  have hK_cont : Continuous (Function.uncurry K) := by
    refine eV.continuous.comp (hψV_cont.comp (hinv_cont.comp ?_))
    exact (hτ_cont.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (eV.symm.continuous.comp continuous_snd))
  have hK_fr : ∀ s ∈ Icc (0 : ℝ) 1, (0 : E) ∉ K s '' frontier U := by
    rintro s - ⟨y, hy, hEq⟩
    have hb_B : inv (τ s, (eV.symm y : X)) ∈ B :=
      (hψV_zero _).mp (eV.injective (hEq.trans (map_zero eV).symm))
    have hhit : γ (⟨(τ s).1, (τ s).2.1, (τ s).2.2.le⟩, inv (τ s, (eV.symm y : X))) ∈ A := by
      rw [hinv_r]
      exact frontier_image_ball_mem_projSphere hP_idem eV hr y hy
    exact havoid _ _ hb_B hhit
  have hK₀ : K 0 = f₀ := by
    ext y
    have hτ₀ : τ 0 = ⟨0, left_mem_Ico.mpr zero_lt_one⟩ := by ext; simp [τ]
    have hinv₀ : inv (⟨0, left_mem_Ico.mpr zero_lt_one⟩, (eV.symm y : X)) = (eV.symm y : X) := by
      have h := hinv_l ⟨0, left_mem_Ico.mpr zero_lt_one⟩ (eV.symm y : X)
      rwa [icoZero_toUnitInterval_eq_zero, hγ₀] at h
    simp only [K, f₀, hτ₀, hinv₀]
  have hdeg_K₁ : Dynamics.brouwerDegree (K 1) U 0 = 1 := by
    rw [Dynamics.brouwerDegree_homotopy_invariant_one hU_open hU_bdd hK_cont.continuousOn
      continuousOn_const hK_fr, hK₀, hdeg_f₀]
  -- Step 3: Straight-line homotopy from `K 1` to constant `eV (-e)` yields `deg(K 1, U, 0) = 0`
  let negE : V := ⟨-e, Submodule.neg_mem _ ⟨e, heP⟩⟩
  let g₁ : E → E := fun _ ↦ eV negE
  have hK₁_cont : Continuous (K 1) := hK_cont.comp (continuous_const.prodMk continuous_id)
  have hdeg_g₁ : Dynamics.brouwerDegree g₁ U 0 = Dynamics.brouwerDegree (K 1) U 0 := by
    refine Dynamics.brouwerDegree_eq_of_straightLine_notMem_frontier hU_open hU_bdd
      hK₁_cont.continuousOn continuousOn_const fun θ hθ y hy hEq ↦ ?_
    have hv_A : (eV.symm y : X) ∈ A := frontier_image_ball_mem_projSphere hP_idem eV hr y hy
    have hτ₁ : τ 1 = ⟨t₀, ht₀_nn, ht₀_lt⟩ := by ext; simp [τ]
    let x : X := inv (⟨t₀, ht₀_nn, ht₀_lt⟩, (eV.symm y : X))
    have hx_gt : R < ‖x‖ := by
      by_contra! hx_le
      have hx_cb : x ∈ Metric.closedBall (0 : X) R := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      have hlt := hη_ball ⟨t₀, ht₀_nn, ht₀_lt.le⟩ ht₀_gt x hx_cb
      rw [hinv_r ⟨t₀, ht₀_nn, ht₀_lt⟩ (eV.symm y : X)] at hlt
      exact hlt.not_ge (hv₀_min hv_A)
    have hℓ_neg : ℓ (halfCylinderDetector P ℓ e R x) < 0 := by
      rw [apply_dual_halfCylinderDetector hℓe, neg_neg_iff_pos]
      exact (sub_pos.mpr hx_gt).trans_le (le_max_left _ _)
    have hℓ_comb : (1 - θ) * ℓ (halfCylinderDetector P ℓ e R x) + θ * (-1) = 0 := by
      have hX := congrArg (fun z : E ↦ ℓ (eV.symm z : X)) hEq
      simpa only [K, g₁, negE, ψV, x, hτ₁, map_add, map_smul, map_neg, map_zero,
        Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero, eV.symm_apply_apply,
        smul_eq_mul, hℓe] using hX
    rcases (sub_nonneg.mpr hθ.2).eq_or_lt with hθ1 | hθ1
    · have hθ_eq : θ = 1 := by linarith
      rw [hθ_eq] at hℓ_comb; norm_num at hℓ_comb
    · have h1 : (1 - θ) * ℓ (halfCylinderDetector P ℓ e R x) < 0 :=
        mul_neg_of_pos_of_neg hθ1 hℓ_neg
      have h2 : θ * (-1) ≤ 0 := by linarith [hθ.1]
      linarith
  have hdeg_zero : Dynamics.brouwerDegree g₁ U 0 = 0 := by
    refine Dynamics.brouwerDegree_eq_zero_of_notMem_image_closure hU_open hU_bdd
      continuousOn_const ?_
    rintro ⟨_, _, hEq⟩
    have hneg0 : negE = 0 := eV.injective (Eq.trans hEq (map_zero eV).symm)
    have he0 : (-e : X) = 0 := congrArg Subtype.val hneg0
    rw [neg_eq_zero] at he0
    simp [he0] at he_norm
  omega

/-- For any continuous linear projection `P : X →L[ℝ] X` (`P.comp P = P`), unit vector `e` with
`P e = e`, and radius `R : ℝ`, the split half-cylinder
`{w | P w = 0 ∧ ‖w‖ ≤ R} ∪ {u | ∃ w, P w = 0 ∧ ∃ s ≥ 0, u = w + s • e ∧ ‖u‖ = R}` is closed. -/
theorem isClosed_splitHalfCylinder {P : X →L[ℝ] X} (hP : P.comp P = P)
    {e : X} (heP : P e = e) (he_norm : ‖e‖ = 1) (R : ℝ) :
    IsClosed ({w : X | P w = 0 ∧ ‖w‖ ≤ R} ∪
      {u : X | ∃ w : X, P w = 0 ∧ ∃ s : ℝ, 0 ≤ s ∧ u = w + s • e ∧ ‖u‖ = R}) := by
  obtain ⟨ℓ, -, hℓe⟩ := exists_dual_vector ℝ e (by rw [he_norm]; exact one_ne_zero)
  rw [he_norm] at hℓe
  have hpre : ({w : X | P w = 0 ∧ ‖w‖ ≤ R} ∪
      {u : X | ∃ w : X, P w = 0 ∧ ∃ s : ℝ, 0 ≤ s ∧ u = w + s • e ∧ ‖u‖ = R}) =
      halfCylinderDetector P ℓ e R ⁻¹' {0} := by
    ext x; exact (halfCylinderDetector_eq_zero_iff hP heP hℓe R x).symm
  rw [hpre]
  exact isClosed_singleton.preimage (continuous_halfCylinderDetector P ℓ e R)

/-- The split half-cylinder of radius `R` is bounded in `X`. -/
theorem isBounded_splitHalfCylinder (P : X →L[ℝ] X) (e : X) (R : ℝ) :
    Bornology.IsBounded ({w : X | P w = 0 ∧ ‖w‖ ≤ R} ∪
      {u : X | ∃ w : X, P w = 0 ∧ ∃ s : ℝ, 0 ≤ s ∧ u = w + s • e ∧ ‖u‖ = R}) := by
  refine Metric.isBounded_closedBall (x := (0 : X)) (r := R) |>.subset ?_
  rintro x (⟨-, hxR⟩ | ⟨-, -, -, -, -, hxR⟩) <;>
    simp [Metric.mem_closedBall, dist_zero_right, hxR]

/-- **Finite-dimensional sphere versus split half-cylinder double linking.** Let `P : X →L[ℝ] X` be
a continuous linear projection (`P.comp P = P`) on a real normed space `X` with finite-dimensional
range `LinearMap.range (P : X →ₗ[ℝ] X)`, let `e : X` satisfy `P e = e` and `‖e‖ = 1`, and let
`0 < r` and `r < R`. Then the sphere `A = {v : X | P v = v ∧ ‖v‖ = r}` and the split half-cylinder
`B = {w : X | P w = 0 ∧ ‖w‖ ≤ R} ∪ {u : X | ∃ w, P w = 0 ∧ ∃ s ≥ 0, u = w + s • e ∧ ‖u‖ = R}`
form a Schechter double linking pair. -/
theorem schechterDoubleLinks_sphere_halfCylinder {P : X →L[ℝ] X} (hP : P.comp P = P)
    [FiniteDimensional ℝ (LinearMap.range (P : X →ₗ[ℝ] X))] {e : X} (heP : P e = e)
    (he_norm : ‖e‖ = 1) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    SchechterDoubleLinks
      {v : X | P v = v ∧ ‖v‖ = r}
      ({w : X | P w = 0 ∧ ‖w‖ ≤ R} ∪
        {u : X | ∃ w : X, P w = 0 ∧ ∃ s : ℝ, 0 ≤ s ∧ u = w + s • e ∧ ‖u‖ = R}) := by
  have hdisj : Disjoint
      {v : X | P v = v ∧ ‖v‖ = r}
      ({w : X | P w = 0 ∧ ‖w‖ ≤ R} ∪
        {u : X | ∃ w : X, P w = 0 ∧ ∃ s : ℝ, 0 ≤ s ∧ u = w + s • e ∧ ‖u‖ = R}) := by
    rw [disjoint_left]
    rintro v ⟨hvP, hvr⟩ (⟨hv0, -⟩ | ⟨-, -, -, -, -, hvR⟩)
    · rw [hvP] at hv0; rw [hv0, norm_zero] at hvr; exact hr.ne hvr
    · exact hrR.ne (hvr.symm.trans hvR)
  obtain ⟨ℓ, -, hℓe⟩ := exists_dual_vector ℝ e (by rw [he_norm]; exact one_ne_zero)
  rw [he_norm] at hℓe
  change ℓ e = 1 at hℓe
  exact ⟨schechterLinks_projSphere_halfCylinder hP heP he_norm hℓe hr hrR hdisj,
    schechterLinks_halfCylinder_projSphere hP heP he_norm hℓe hr hrR hdisj⟩

end LinkingNormedSpace

/-! ### Private sanity realizations on Euclidean 3-space -/

section EuclideanRealizations

private theorem schechterDoubleLinks_pair_sphere_euclidean_fin_three :
    SchechterDoubleLinks
      ({0, (2 : ℝ) • EuclideanSpace.single (0 : Fin 3) 1} : Set (EuclideanSpace ℝ (Fin 3)))
      (Metric.sphere 0 1) := by
  refine schechterDoubleLinks_pair_sphere zero_lt_one ?_
  rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single]
  norm_num

private theorem schechterDoubleLinks_sphere_halfCylinder_euclidean_fin_three :
    let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 3) 1) +
        (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 3) 1)
    let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
    P (EuclideanSpace.single (2 : Fin 3) 1) = 0 ∧
      SchechterDoubleLinks
        {v : EuclideanSpace ℝ (Fin 3) | P v = v ∧ ‖v‖ = 1}
        ({w : EuclideanSpace ℝ (Fin 3) | P w = 0 ∧ ‖w‖ ≤ 2} ∪
          {u : EuclideanSpace ℝ (Fin 3) |
            ∃ w : EuclideanSpace ℝ (Fin 3), P w = 0 ∧
              ∃ s : ℝ, 0 ≤ s ∧ u = w + s • e ∧ ‖u‖ = 2}) := by
  intro P e
  have hP : P.comp P = P := by
    ext x i
    fin_cases i <;> simp [P]
  have heP : P e = e := by
    ext i
    fin_cases i <;> simp [P, e]
  have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hker : P (EuclideanSpace.single (2 : Fin 3) 1) = 0 := by
    ext i
    fin_cases i <;> simp [P]
  exact ⟨hker, schechterDoubleLinks_sphere_halfCylinder hP heP he_norm zero_lt_one one_lt_two⟩

private theorem not_schechterDoubleLinks_singleton_zero_sphere_euclidean_fin_three :
    SchechterLinks (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {0} ∧
      ¬ SchechterLinks ({0} : Set (EuclideanSpace ℝ (Fin 3))) (Metric.sphere 0 1) ∧
      ¬ SchechterDoubleLinks ({0} : Set (EuclideanSpace ℝ (Fin 3))) (Metric.sphere 0 1) :=
  ⟨schechterLinks_sphere_singleton_zero zero_lt_one,
    not_schechterLinks_singleton_zero_sphere zero_lt_one,
    not_schechterDoubleLinks_singleton_zero_sphere zero_lt_one⟩

end EuclideanRealizations

end PaperLib.Analysis.CalculusOfVariations
