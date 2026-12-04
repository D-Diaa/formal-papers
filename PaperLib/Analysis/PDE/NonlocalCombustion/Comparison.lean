module

public import PaperLib.Analysis.PDE.NonlocalCombustion.Kernel
public import PaperLib.Analysis.PDE.NonlocalCombustion.Operator
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Whole-Space Nonlocal Parabolic Comparison Principles and Level-Set Bounds

Classical parabolic comparison theory and level-set propagation lower bounds on $\mathbb{R}$ for
nonlocal reaction--diffusion equations
$$\partial_t u(t, x) = \mathcal{D}_J[u(t, \cdot)](x) + f\bigl(u(t, x)\bigr)$$
driven by a symmetric heavy-tailed jump kernel $J$ of order $s \in (0, 1/2]$:

1. **Classical parabolic subsolutions, supersolutions, and solutions (`IsNonlocalSubsolutionOn`,
   `IsNonlocalSupersolutionOn`, `IsNonlocalSolutionOn`, `IsNonlocalSubsolutionIci`,
   `IsNonlocalSupersolutionIci`, `IsNonlocalSolutionIci`)**: bounded continuous profiles on
   $[t_0, T] \times \mathbb{R}$ or $[t_0, \infty) \times \mathbb{R}$ with time derivatives on
   $(t_0, T]$ (left-hand derivative at $T$) or $(t_0, \infty)$ and principal-value nonlocal
   operators `HasNonlocalDiffOp`, together with projections, constructors, and spatial translation
   invariance.
2. **Logarithmic spatial barrier (`nonlocalLogBarrier`)**: $\phi(x) = \log(2 + x^2)$, derivative
   bounds $|\phi'| \le 1$ and $|\phi''| \le 1$, global increment bound
   $|\phi(x + z) - \phi(x)| \le \log(2 + z^2)$, tail integrability of $\log(2 + z^2) J(z)$ for
   $s > 0$, principal-value existence `HasNonlocalDiffOp J nonlocalLogBarrier`, and uniform bound
   $|\mathcal{D}_J[\phi]| \le C_\phi$.
3. **Whole-space parabolic comparison principle (`nonlocal_parabolic_comparison_Icc`,
   `nonlocal_parabolic_comparison_Ici`)**: comparison for one-sided Lipschitz and locally Lipschitz
   reactions, $[0, 1]$ range invariance (`nonlocal_parabolic_range_Icc`), and spatial monotonicity
   preservation (`nonlocal_parabolic_antitone_space`).
4. **Leading-edge superlevel sets (`leadingLevelSet`)**: superlevel inclusion, boundedness above
   from $\limsup_{x \to +\infty}$, and propagation lower bounds `leadingLevelSet_ge_of_subsolution`.

## Main declarations

* `PaperLib.NonlocalCombustion.IsNonlocalSubsolutionOn`,
  `PaperLib.NonlocalCombustion.IsNonlocalSupersolutionOn`,
  `PaperLib.NonlocalCombustion.IsNonlocalSolutionOn`,
  `PaperLib.NonlocalCombustion.IsNonlocalSubsolutionIci`,
  `PaperLib.NonlocalCombustion.IsNonlocalSupersolutionIci`,
  `PaperLib.NonlocalCombustion.IsNonlocalSolutionIci`.
* `PaperLib.NonlocalCombustion.nonlocalLogBarrier`,
  `PaperLib.NonlocalCombustion.nonlocalLogBarrier_nonneg`,
  `PaperLib.NonlocalCombustion.tendsto_nonlocalLogBarrier_cocompact`,
  `PaperLib.NonlocalCombustion.contDiff_nonlocalLogBarrier`,
  `PaperLib.NonlocalCombustion.abs_deriv_nonlocalLogBarrier_le`,
  `PaperLib.NonlocalCombustion.abs_deriv2_nonlocalLogBarrier_le`,
  `PaperLib.NonlocalCombustion.abs_nonlocalLogBarrier_add_sub_le`,
  `PaperLib.NonlocalCombustion.integrableOn_log_two_add_sq_mul_J`,
  `PaperLib.NonlocalCombustion.exists_hasNonlocalDiffOp_nonlocalLogBarrier_le`.
* `PaperLib.NonlocalCombustion.nonlocal_parabolic_comparison_Icc_of_oneSided`,
  `PaperLib.NonlocalCombustion.nonlocal_parabolic_comparison_Icc`,
  `PaperLib.NonlocalCombustion.nonlocal_parabolic_comparison_Icc_of_lipschitzOn`,
  `PaperLib.NonlocalCombustion.nonlocal_parabolic_comparison_Ici`,
  `PaperLib.NonlocalCombustion.nonlocal_parabolic_range_Icc`,
  `PaperLib.NonlocalCombustion.nonlocal_parabolic_antitone_space`.
* `PaperLib.NonlocalCombustion.leadingLevelSet`,
  `PaperLib.NonlocalCombustion.leadingLevelSet_def`,
  `PaperLib.NonlocalCombustion.leadingLevelSet_ge_of_subsolution`,
  `PaperLib.NonlocalCombustion.bddAbove_superlevel_of_limsup_lt`.
-/

public section

noncomputable section

namespace PaperLib.NonlocalCombustion

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Classical Nonlocal Parabolic Subsolutions, Supersolutions, and Solutions -/

section SubSupersolutions

/-- Rewrites an existential `HasNonlocalDiffOp` upper bound in terms of `nonlocalDiffOp`. -/
theorem exists_hasNonlocalDiffOp_and_le_iff {J u : ℝ → ℝ} {x a b : ℝ} :
    (∃ L, HasNonlocalDiffOp J u x L ∧ a ≤ L + b) ↔
      (∃ L, HasNonlocalDiffOp J u x L) ∧ a ≤ nonlocalDiffOp J u x + b :=
  ⟨fun ⟨L, hL, h⟩ ↦ ⟨⟨L, hL⟩, hL.eq_nonlocalDiffOp.symm ▸ h⟩,
   fun ⟨⟨L, hL⟩, h⟩ ↦ ⟨L, hL, hL.eq_nonlocalDiffOp ▸ h⟩⟩

/-- Rewrites an existential `HasNonlocalDiffOp` lower bound in terms of `nonlocalDiffOp`. -/
theorem exists_hasNonlocalDiffOp_and_ge_iff {J u : ℝ → ℝ} {x a b : ℝ} :
    (∃ L, HasNonlocalDiffOp J u x L ∧ L + b ≤ a) ↔
      (∃ L, HasNonlocalDiffOp J u x L) ∧ nonlocalDiffOp J u x + b ≤ a :=
  ⟨fun ⟨L, hL, h⟩ ↦ ⟨⟨L, hL⟩, hL.eq_nonlocalDiffOp.symm ▸ h⟩,
   fun ⟨⟨L, hL⟩, h⟩ ↦ ⟨L, hL, hL.eq_nonlocalDiffOp ▸ h⟩⟩

/-- Rewrites an existential `HasNonlocalDiffOp` equality in terms of `nonlocalDiffOp`. -/
theorem exists_hasNonlocalDiffOp_and_eq_iff {J u : ℝ → ℝ} {x a b : ℝ} :
    (∃ L, HasNonlocalDiffOp J u x L ∧ a = L + b) ↔
      (∃ L, HasNonlocalDiffOp J u x L) ∧ a = nonlocalDiffOp J u x + b :=
  ⟨fun ⟨L, hL, h⟩ ↦ ⟨⟨L, hL⟩, hL.eq_nonlocalDiffOp.symm ▸ h⟩,
   fun ⟨⟨L, hL⟩, h⟩ ↦ ⟨L, hL, hL.eq_nonlocalDiffOp ▸ h⟩⟩

/-- Classical nonlocal parabolic subsolution predicate on `[t₀, T] × ℝ` (using `derivWithin`
over `Icc t₀ T`, capturing the left-hand derivative at `t = T`). -/
def IsNonlocalSubsolutionOn (J f : ℝ → ℝ) (t₀ T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ univ) ∧
    (∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M) ∧
    ∀ t ∈ Ioc t₀ T, ∀ x,
      DifferentiableWithinAt ℝ (fun τ ↦ u τ x) (Icc t₀ T) t ∧
        (∃ L, HasNonlocalDiffOp J (u t) x L ∧
          derivWithin (fun τ ↦ u τ x) (Icc t₀ T) t ≤ L + f (u t x))

/-- Definitional expansion of `IsNonlocalSubsolutionOn`. -/
theorem isNonlocalSubsolutionOn_def (J f : ℝ → ℝ) (t₀ T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsNonlocalSubsolutionOn J f t₀ T u =
      (ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ univ) ∧
        (∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M) ∧
        ∀ t ∈ Ioc t₀ T, ∀ x,
          DifferentiableWithinAt ℝ (fun τ ↦ u τ x) (Icc t₀ T) t ∧
            (∃ L, HasNonlocalDiffOp J (u t) x L ∧
              derivWithin (fun τ ↦ u τ x) (Icc t₀ T) t ≤ L + f (u t x))) := by rfl

/-- Characterization of `IsNonlocalSubsolutionOn`. -/
@[grind =]
theorem isNonlocalSubsolutionOn_iff {J f : ℝ → ℝ} {t₀ T : ℝ} {u : ℝ → ℝ → ℝ} :
    IsNonlocalSubsolutionOn J f t₀ T u ↔
      ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ univ) ∧
        (∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M) ∧
        ∀ t ∈ Ioc t₀ T, ∀ x,
          DifferentiableWithinAt ℝ (fun τ ↦ u τ x) (Icc t₀ T) t ∧
            (∃ L, HasNonlocalDiffOp J (u t) x L ∧
              derivWithin (fun τ ↦ u τ x) (Icc t₀ T) t ≤ L + f (u t x)) := by rfl

/-- Classical nonlocal parabolic supersolution predicate on `[t₀, T] × ℝ`. -/
def IsNonlocalSupersolutionOn (J f : ℝ → ℝ) (t₀ T : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ univ) ∧
    (∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |v t x| ≤ M) ∧
    ∀ t ∈ Ioc t₀ T, ∀ x,
      DifferentiableWithinAt ℝ (fun τ ↦ v τ x) (Icc t₀ T) t ∧
        (∃ L, HasNonlocalDiffOp J (v t) x L ∧
          L + f (v t x) ≤ derivWithin (fun τ ↦ v τ x) (Icc t₀ T) t)

/-- Definitional expansion of `IsNonlocalSupersolutionOn`. -/
theorem isNonlocalSupersolutionOn_def (J f : ℝ → ℝ) (t₀ T : ℝ) (v : ℝ → ℝ → ℝ) :
    IsNonlocalSupersolutionOn J f t₀ T v =
      (ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ univ) ∧
        (∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |v t x| ≤ M) ∧
        ∀ t ∈ Ioc t₀ T, ∀ x,
          DifferentiableWithinAt ℝ (fun τ ↦ v τ x) (Icc t₀ T) t ∧
            (∃ L, HasNonlocalDiffOp J (v t) x L ∧
              L + f (v t x) ≤ derivWithin (fun τ ↦ v τ x) (Icc t₀ T) t)) := by rfl

/-- Characterization of `IsNonlocalSupersolutionOn`. -/
@[grind =]
theorem isNonlocalSupersolutionOn_iff {J f : ℝ → ℝ} {t₀ T : ℝ} {v : ℝ → ℝ → ℝ} :
    IsNonlocalSupersolutionOn J f t₀ T v ↔
      ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ univ) ∧
        (∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |v t x| ≤ M) ∧
        ∀ t ∈ Ioc t₀ T, ∀ x,
          DifferentiableWithinAt ℝ (fun τ ↦ v τ x) (Icc t₀ T) t ∧
            (∃ L, HasNonlocalDiffOp J (v t) x L ∧
              L + f (v t x) ≤ derivWithin (fun τ ↦ v τ x) (Icc t₀ T) t) := by rfl

/-- Classical nonlocal parabolic solution predicate on `[t₀, T] × ℝ`. -/
def IsNonlocalSolutionOn (J f : ℝ → ℝ) (t₀ T : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsNonlocalSubsolutionOn J f t₀ T u ∧ IsNonlocalSupersolutionOn J f t₀ T u

/-- Definitional expansion of `IsNonlocalSolutionOn`. -/
theorem isNonlocalSolutionOn_def (J f : ℝ → ℝ) (t₀ T : ℝ) (u : ℝ → ℝ → ℝ) :
    IsNonlocalSolutionOn J f t₀ T u =
      (IsNonlocalSubsolutionOn J f t₀ T u ∧ IsNonlocalSupersolutionOn J f t₀ T u) := by rfl

/-- Characterization of `IsNonlocalSolutionOn`. -/
@[grind =]
theorem isNonlocalSolutionOn_iff {J f : ℝ → ℝ} {t₀ T : ℝ} {u : ℝ → ℝ → ℝ} :
    IsNonlocalSolutionOn J f t₀ T u ↔
      IsNonlocalSubsolutionOn J f t₀ T u ∧ IsNonlocalSupersolutionOn J f t₀ T u := by rfl

/-- Equality characterization of `IsNonlocalSolutionOn`. -/
theorem isNonlocalSolutionOn_iff_eq {J f : ℝ → ℝ} {t₀ T : ℝ} {u : ℝ → ℝ → ℝ} :
    IsNonlocalSolutionOn J f t₀ T u ↔
      ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ univ) ∧
        (∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M) ∧
        ∀ t ∈ Ioc t₀ T, ∀ x,
          DifferentiableWithinAt ℝ (fun τ ↦ u τ x) (Icc t₀ T) t ∧
            (∃ L, HasNonlocalDiffOp J (u t) x L ∧
              derivWithin (fun τ ↦ u τ x) (Icc t₀ T) t = L + f (u t x)) := by
  rw [isNonlocalSolutionOn_iff, isNonlocalSubsolutionOn_iff, isNonlocalSupersolutionOn_iff]
  refine ⟨fun ⟨⟨hc, hb, hs⟩, ⟨_, _, hp⟩⟩ ↦ ⟨hc, hb, fun t ht x ↦ ?_⟩,
    fun ⟨hc, hb, he⟩ ↦ ⟨⟨hc, hb, fun t ht x ↦ ?_⟩, ⟨hc, hb, fun t ht x ↦ ?_⟩⟩⟩
  · obtain ⟨hd, L₁, hL₁, hle⟩ := hs t ht x
    obtain ⟨_, L₂, hL₂, hge⟩ := hp t ht x
    exact ⟨hd, L₁, hL₁, le_antisymm hle ((hL₁.unique hL₂) ▸ hge)⟩
  · obtain ⟨hd, L, hL, h⟩ := he t ht x; exact ⟨hd, L, hL, h.le⟩
  · obtain ⟨hd, L, hL, h⟩ := he t ht x; exact ⟨hd, L, hL, h.ge⟩

/-- Classical nonlocal parabolic subsolution predicate on `[t₀, ∞) × ℝ`, bounded on every compact
time slab `[t₀, T] × ℝ`. -/
def IsNonlocalSubsolutionIci (J f : ℝ → ℝ) (t₀ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Ici t₀ ×ˢ univ) ∧
    (∀ T, ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M) ∧
    ∀ t ∈ Ioi t₀, ∀ x,
      DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
        (∃ L, HasNonlocalDiffOp J (u t) x L ∧ deriv (fun τ ↦ u τ x) t ≤ L + f (u t x))

/-- Definitional expansion of `IsNonlocalSubsolutionIci`. -/
theorem isNonlocalSubsolutionIci_def (J f : ℝ → ℝ) (t₀ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsNonlocalSubsolutionIci J f t₀ u =
      (ContinuousOn (Function.uncurry u) (Ici t₀ ×ˢ univ) ∧
        (∀ T, ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M) ∧
        ∀ t ∈ Ioi t₀, ∀ x,
          DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
            (∃ L, HasNonlocalDiffOp J (u t) x L ∧ deriv (fun τ ↦ u τ x) t ≤ L + f (u t x))) := by
  rfl

/-- Characterization of `IsNonlocalSubsolutionIci`. -/
@[grind =]
theorem isNonlocalSubsolutionIci_iff {J f : ℝ → ℝ} {t₀ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsNonlocalSubsolutionIci J f t₀ u ↔
      ContinuousOn (Function.uncurry u) (Ici t₀ ×ˢ univ) ∧
        (∀ T, ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M) ∧
        ∀ t ∈ Ioi t₀, ∀ x,
          DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
            (∃ L, HasNonlocalDiffOp J (u t) x L ∧ deriv (fun τ ↦ u τ x) t ≤ L + f (u t x)) := by
  rfl

/-- Classical nonlocal parabolic supersolution predicate on `[t₀, ∞) × ℝ`, bounded on every compact
time slab `[t₀, T] × ℝ`. -/
def IsNonlocalSupersolutionIci (J f : ℝ → ℝ) (t₀ : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry v) (Ici t₀ ×ˢ univ) ∧
    (∀ T, ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |v t x| ≤ M) ∧
    ∀ t ∈ Ioi t₀, ∀ x,
      DifferentiableAt ℝ (fun τ ↦ v τ x) t ∧
        (∃ L, HasNonlocalDiffOp J (v t) x L ∧ L + f (v t x) ≤ deriv (fun τ ↦ v τ x) t)

/-- Definitional expansion of `IsNonlocalSupersolutionIci`. -/
theorem isNonlocalSupersolutionIci_def (J f : ℝ → ℝ) (t₀ : ℝ) (v : ℝ → ℝ → ℝ) :
    IsNonlocalSupersolutionIci J f t₀ v =
      (ContinuousOn (Function.uncurry v) (Ici t₀ ×ˢ univ) ∧
        (∀ T, ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |v t x| ≤ M) ∧
        ∀ t ∈ Ioi t₀, ∀ x,
          DifferentiableAt ℝ (fun τ ↦ v τ x) t ∧
            (∃ L, HasNonlocalDiffOp J (v t) x L ∧ L + f (v t x) ≤ deriv (fun τ ↦ v τ x) t)) := by
  rfl

/-- Characterization of `IsNonlocalSupersolutionIci`. -/
@[grind =]
theorem isNonlocalSupersolutionIci_iff {J f : ℝ → ℝ} {t₀ : ℝ} {v : ℝ → ℝ → ℝ} :
    IsNonlocalSupersolutionIci J f t₀ v ↔
      ContinuousOn (Function.uncurry v) (Ici t₀ ×ˢ univ) ∧
        (∀ T, ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |v t x| ≤ M) ∧
        ∀ t ∈ Ioi t₀, ∀ x,
          DifferentiableAt ℝ (fun τ ↦ v τ x) t ∧
            (∃ L, HasNonlocalDiffOp J (v t) x L ∧ L + f (v t x) ≤ deriv (fun τ ↦ v τ x) t) := by
  rfl

/-- Classical nonlocal parabolic solution predicate on `[t₀, ∞) × ℝ`, bounded on every compact
time slab `[t₀, T] × ℝ`. -/
def IsNonlocalSolutionIci (J f : ℝ → ℝ) (t₀ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsNonlocalSubsolutionIci J f t₀ u ∧ IsNonlocalSupersolutionIci J f t₀ u

/-- Definitional expansion of `IsNonlocalSolutionIci`. -/
theorem isNonlocalSolutionIci_def (J f : ℝ → ℝ) (t₀ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsNonlocalSolutionIci J f t₀ u =
      (IsNonlocalSubsolutionIci J f t₀ u ∧ IsNonlocalSupersolutionIci J f t₀ u) := by rfl

/-- Characterization of `IsNonlocalSolutionIci`. -/
@[grind =]
theorem isNonlocalSolutionIci_iff {J f : ℝ → ℝ} {t₀ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsNonlocalSolutionIci J f t₀ u ↔
      IsNonlocalSubsolutionIci J f t₀ u ∧ IsNonlocalSupersolutionIci J f t₀ u := by rfl

/-- Equality characterization of `IsNonlocalSolutionIci`. -/
theorem isNonlocalSolutionIci_iff_eq {J f : ℝ → ℝ} {t₀ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsNonlocalSolutionIci J f t₀ u ↔
      ContinuousOn (Function.uncurry u) (Ici t₀ ×ˢ univ) ∧
        (∀ T, ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M) ∧
        ∀ t ∈ Ioi t₀, ∀ x,
          DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
            (∃ L, HasNonlocalDiffOp J (u t) x L ∧
              deriv (fun τ ↦ u τ x) t = L + f (u t x)) := by
  rw [isNonlocalSolutionIci_iff, isNonlocalSubsolutionIci_iff, isNonlocalSupersolutionIci_iff]
  refine ⟨fun ⟨⟨hc, hb, hs⟩, ⟨_, _, hp⟩⟩ ↦ ⟨hc, hb, fun t ht x ↦ ?_⟩,
    fun ⟨hc, hb, he⟩ ↦ ⟨⟨hc, hb, fun t ht x ↦ ?_⟩, ⟨hc, hb, fun t ht x ↦ ?_⟩⟩⟩
  · obtain ⟨hd, L₁, hL₁, hle⟩ := hs t ht x
    obtain ⟨_, L₂, hL₂, hge⟩ := hp t ht x
    exact ⟨hd, L₁, hL₁, le_antisymm hle ((hL₁.unique hL₂) ▸ hge)⟩
  · obtain ⟨hd, L, hL, h⟩ := he t ht x; exact ⟨hd, L, hL, h.le⟩
  · obtain ⟨hd, L, hL, h⟩ := he t ht x; exact ⟨hd, L, hL, h.ge⟩

private lemma continuous_space_of_mem {S : Set ℝ} {t : ℝ} {u : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry u) (S ×ˢ univ)) (ht : t ∈ S) : Continuous (u t) := by
  have hcomp : Continuous (fun x : ℝ ↦ Function.uncurry u (t, x)) :=
    hc.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩
  simpa [Function.uncurry] using hcomp

private lemma continuousOn_comp_add {S : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry u) (S ×ˢ univ)) (a : ℝ) :
    ContinuousOn (Function.uncurry (fun t x ↦ u t (x + a))) (S ×ˢ univ) :=
  hc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
    fun _ hp ↦ ⟨hp.1, mem_univ _⟩

/-- Joint continuity on `[t₀, T] × ℝ` for a subsolution. -/
theorem IsNonlocalSubsolutionOn.continuousOn {J f : ℝ → ℝ} {t₀ T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSubsolutionOn J f t₀ T u) :
    ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ univ) := hu.1

/-- Uniform boundedness on `[t₀, T] × ℝ` for a subsolution. -/
theorem IsNonlocalSubsolutionOn.bdd {J f : ℝ → ℝ} {t₀ T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSubsolutionOn J f t₀ T u) :
    ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M := hu.2.1

/-- Spatial continuity of `u t` for `t ∈ [t₀, T]`. -/
theorem IsNonlocalSubsolutionOn.continuous_space {J f : ℝ → ℝ} {t₀ T t : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSubsolutionOn J f t₀ T u) (ht : t ∈ Icc t₀ T) : Continuous (u t) :=
  continuous_space_of_mem hu.continuousOn ht

/-- Time differentiability within `[t₀, T]` for `t ∈ (t₀, T]`. -/
theorem IsNonlocalSubsolutionOn.differentiableWithinAt {J f : ℝ → ℝ} {t₀ T t : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsNonlocalSubsolutionOn J f t₀ T u) (ht : t ∈ Ioc t₀ T) (x : ℝ) :
    DifferentiableWithinAt ℝ (fun τ ↦ u τ x) (Icc t₀ T) t := (hu.2.2 t ht x).1

/-- Interior time differentiability for `t ∈ (t₀, T)`. -/
theorem IsNonlocalSubsolutionOn.differentiableAt_of_mem_Ioo {J f : ℝ → ℝ} {t₀ T t : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsNonlocalSubsolutionOn J f t₀ T u) (ht : t ∈ Ioo t₀ T) (x : ℝ) :
    DifferentiableAt ℝ (fun τ ↦ u τ x) t :=
  (hu.differentiableWithinAt ⟨ht.1, ht.2.le⟩ x).differentiableAt (Icc_mem_nhds ht.1 ht.2)

/-- Existence of `HasNonlocalDiffOp` for a subsolution on `(t₀, T] × ℝ`. -/
theorem IsNonlocalSubsolutionOn.exists_hasNonlocalDiffOp {J f : ℝ → ℝ} {t₀ T t : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsNonlocalSubsolutionOn J f t₀ T u) (ht : t ∈ Ioc t₀ T) (x : ℝ) :
    ∃ L, HasNonlocalDiffOp J (u t) x L :=
  let ⟨L, hL, _⟩ := (hu.2.2 t ht x).2; ⟨L, hL⟩

/-- Subsolution differential inequality using `derivWithin` and `nonlocalDiffOp`. -/
theorem IsNonlocalSubsolutionOn.derivWithin_le {J f : ℝ → ℝ} {t₀ T t : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSubsolutionOn J f t₀ T u) (ht : t ∈ Ioc t₀ T) (x : ℝ) :
    derivWithin (fun τ ↦ u τ x) (Icc t₀ T) t ≤ nonlocalDiffOp J (u t) x + f (u t x) :=
  (exists_hasNonlocalDiffOp_and_le_iff.mp (hu.2.2 t ht x).2).2

/-- Interior subsolution inequality using `deriv` and `nonlocalDiffOp`. -/
theorem IsNonlocalSubsolutionOn.deriv_le_of_mem_Ioo {J f : ℝ → ℝ} {t₀ T t : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSubsolutionOn J f t₀ T u) (ht : t ∈ Ioo t₀ T) (x : ℝ) :
    deriv (fun τ ↦ u τ x) t ≤ nonlocalDiffOp J (u t) x + f (u t x) := by
  have heq := (hu.differentiableAt_of_mem_Ioo ht x).derivWithin
    ((uniqueDiffOn_Icc (ht.1.trans ht.2)) t ⟨ht.1.le, ht.2.le⟩)
  exact heq ▸ hu.derivWithin_le ⟨ht.1, ht.2.le⟩ x

/-- Constructs `IsNonlocalSubsolutionOn` from `DifferentiableAt` on `(t₀, T]`. -/
theorem IsNonlocalSubsolutionOn.of_differentiableAt {J f : ℝ → ℝ} {t₀ T : ℝ} {u : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry u) (Icc t₀ T ×ˢ univ))
    (hbdd : ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M)
    (hsub : ∀ t ∈ Ioc t₀ T, ∀ x,
      DifferentiableAt ℝ (fun τ ↦ u τ x) t ∧
        (∃ L, HasNonlocalDiffOp J (u t) x L ∧ deriv (fun τ ↦ u τ x) t ≤ L + f (u t x))) :
    IsNonlocalSubsolutionOn J f t₀ T u := by
  refine ⟨hc, hbdd, fun t ht x ↦ ?_⟩
  obtain ⟨hd, L, hL, hle⟩ := hsub t ht x
  have huq := uniqueDiffOn_Icc (ht.1.trans_le ht.2) t ⟨ht.1.le, ht.2⟩
  exact ⟨hd.differentiableWithinAt, L, hL, (hd.derivWithin huq).symm ▸ hle⟩

/-- Spatial translation invariance of `IsNonlocalSubsolutionOn`. -/
theorem IsNonlocalSubsolutionOn.comp_add {J f : ℝ → ℝ} {t₀ T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSubsolutionOn J f t₀ T u) (a : ℝ) :
    IsNonlocalSubsolutionOn J f t₀ T (fun t x ↦ u t (x + a)) :=
  ⟨continuousOn_comp_add hu.continuousOn a,
    let ⟨M, hM⟩ := hu.bdd; ⟨M, fun t ht x ↦ hM t ht (x + a)⟩,
    fun t ht x ↦ let ⟨hd, L, hL, h⟩ := hu.2.2 t ht (x + a); ⟨hd, L, hL.comp_add, h⟩⟩

/-- Constant profile `fun _ _ ↦ c` is a subsolution on `[t₀, T]` whenever `0 ≤ f c`. -/
theorem IsNonlocalSubsolutionOn.of_const {J f : ℝ → ℝ} {t₀ T c : ℝ} (hc : 0 ≤ f c) :
    IsNonlocalSubsolutionOn J f t₀ T (fun _ _ ↦ c) := by
  refine ⟨continuousOn_const, ⟨|c|, fun _ _ _ ↦ le_rfl⟩, fun t ht x ↦ ?_⟩
  have huq := uniqueDiffOn_Icc (ht.1.trans_le ht.2) t ⟨ht.1.le, ht.2⟩
  refine ⟨differentiableWithinAt_const c, 0, HasNonlocalDiffOp.const J c x, ?_⟩
  simpa [(hasDerivWithinAt_const t (Icc t₀ T) c).derivWithin huq] using hc

/-- Joint continuity on `[t₀, T] × ℝ` for a supersolution. -/
theorem IsNonlocalSupersolutionOn.continuousOn {J f : ℝ → ℝ} {t₀ T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsNonlocalSupersolutionOn J f t₀ T v) :
    ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ univ) := hv.1

/-- Uniform boundedness on `[t₀, T] × ℝ` for a supersolution. -/
theorem IsNonlocalSupersolutionOn.bdd {J f : ℝ → ℝ} {t₀ T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsNonlocalSupersolutionOn J f t₀ T v) :
    ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |v t x| ≤ M := hv.2.1

/-- Spatial continuity of `v t` for `t ∈ [t₀, T]`. -/
theorem IsNonlocalSupersolutionOn.continuous_space {J f : ℝ → ℝ} {t₀ T t : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsNonlocalSupersolutionOn J f t₀ T v) (ht : t ∈ Icc t₀ T) : Continuous (v t) :=
  continuous_space_of_mem hv.continuousOn ht

/-- Time differentiability within `[t₀, T]` for `t ∈ (t₀, T]`. -/
theorem IsNonlocalSupersolutionOn.differentiableWithinAt {J f : ℝ → ℝ} {t₀ T t : ℝ}
    {v : ℝ → ℝ → ℝ} (hv : IsNonlocalSupersolutionOn J f t₀ T v) (ht : t ∈ Ioc t₀ T) (x : ℝ) :
    DifferentiableWithinAt ℝ (fun τ ↦ v τ x) (Icc t₀ T) t := (hv.2.2 t ht x).1

/-- Interior time differentiability for `t ∈ (t₀, T)`. -/
theorem IsNonlocalSupersolutionOn.differentiableAt_of_mem_Ioo {J f : ℝ → ℝ} {t₀ T t : ℝ}
    {v : ℝ → ℝ → ℝ} (hv : IsNonlocalSupersolutionOn J f t₀ T v) (ht : t ∈ Ioo t₀ T) (x : ℝ) :
    DifferentiableAt ℝ (fun τ ↦ v τ x) t :=
  (hv.differentiableWithinAt ⟨ht.1, ht.2.le⟩ x).differentiableAt (Icc_mem_nhds ht.1 ht.2)

/-- Existence of `HasNonlocalDiffOp` for a supersolution on `(t₀, T] × ℝ`. -/
theorem IsNonlocalSupersolutionOn.exists_hasNonlocalDiffOp {J f : ℝ → ℝ} {t₀ T t : ℝ}
    {v : ℝ → ℝ → ℝ} (hv : IsNonlocalSupersolutionOn J f t₀ T v) (ht : t ∈ Ioc t₀ T) (x : ℝ) :
    ∃ L, HasNonlocalDiffOp J (v t) x L :=
  let ⟨L, hL, _⟩ := (hv.2.2 t ht x).2; ⟨L, hL⟩

/-- Supersolution differential inequality using `derivWithin` and `nonlocalDiffOp`. -/
theorem IsNonlocalSupersolutionOn.le_derivWithin {J f : ℝ → ℝ} {t₀ T t : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsNonlocalSupersolutionOn J f t₀ T v) (ht : t ∈ Ioc t₀ T) (x : ℝ) :
    nonlocalDiffOp J (v t) x + f (v t x) ≤ derivWithin (fun τ ↦ v τ x) (Icc t₀ T) t :=
  (exists_hasNonlocalDiffOp_and_ge_iff.mp (hv.2.2 t ht x).2).2

/-- Interior supersolution inequality using `deriv` and `nonlocalDiffOp`. -/
theorem IsNonlocalSupersolutionOn.le_deriv_of_mem_Ioo {J f : ℝ → ℝ} {t₀ T t : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsNonlocalSupersolutionOn J f t₀ T v) (ht : t ∈ Ioo t₀ T) (x : ℝ) :
    nonlocalDiffOp J (v t) x + f (v t x) ≤ deriv (fun τ ↦ v τ x) t := by
  have heq := (hv.differentiableAt_of_mem_Ioo ht x).derivWithin
    ((uniqueDiffOn_Icc (ht.1.trans ht.2)) t ⟨ht.1.le, ht.2.le⟩)
  exact heq ▸ hv.le_derivWithin ⟨ht.1, ht.2.le⟩ x

/-- Constructs `IsNonlocalSupersolutionOn` from `DifferentiableAt` on `(t₀, T]`. -/
theorem IsNonlocalSupersolutionOn.of_differentiableAt {J f : ℝ → ℝ} {t₀ T : ℝ} {v : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry v) (Icc t₀ T ×ˢ univ))
    (hbdd : ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |v t x| ≤ M)
    (hsup : ∀ t ∈ Ioc t₀ T, ∀ x,
      DifferentiableAt ℝ (fun τ ↦ v τ x) t ∧
        (∃ L, HasNonlocalDiffOp J (v t) x L ∧ L + f (v t x) ≤ deriv (fun τ ↦ v τ x) t)) :
    IsNonlocalSupersolutionOn J f t₀ T v := by
  refine ⟨hc, hbdd, fun t ht x ↦ ?_⟩
  obtain ⟨hd, L, hL, hge⟩ := hsup t ht x
  have huq := uniqueDiffOn_Icc (ht.1.trans_le ht.2) t ⟨ht.1.le, ht.2⟩
  exact ⟨hd.differentiableWithinAt, L, hL, (hd.derivWithin huq).symm ▸ hge⟩

/-- Spatial translation invariance of `IsNonlocalSupersolutionOn`. -/
theorem IsNonlocalSupersolutionOn.comp_add {J f : ℝ → ℝ} {t₀ T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsNonlocalSupersolutionOn J f t₀ T v) (a : ℝ) :
    IsNonlocalSupersolutionOn J f t₀ T (fun t x ↦ v t (x + a)) :=
  ⟨continuousOn_comp_add hv.continuousOn a,
    let ⟨M, hM⟩ := hv.bdd; ⟨M, fun t ht x ↦ hM t ht (x + a)⟩,
    fun t ht x ↦ let ⟨hd, L, hL, h⟩ := hv.2.2 t ht (x + a); ⟨hd, L, hL.comp_add, h⟩⟩

/-- Constant profile `fun _ _ ↦ c` is a supersolution on `[t₀, T]` whenever `f c ≤ 0`. -/
theorem IsNonlocalSupersolutionOn.of_const {J f : ℝ → ℝ} {t₀ T c : ℝ} (hc : f c ≤ 0) :
    IsNonlocalSupersolutionOn J f t₀ T (fun _ _ ↦ c) := by
  refine ⟨continuousOn_const, ⟨|c|, fun _ _ _ ↦ le_rfl⟩, fun t ht x ↦ ?_⟩
  have huq := uniqueDiffOn_Icc (ht.1.trans_le ht.2) t ⟨ht.1.le, ht.2⟩
  refine ⟨differentiableWithinAt_const c, 0, HasNonlocalDiffOp.const J c x, ?_⟩
  simpa [(hasDerivWithinAt_const t (Icc t₀ T) c).derivWithin huq] using hc

/-- Subsolution projection from `IsNonlocalSolutionOn`. -/
theorem IsNonlocalSolutionOn.subsolution {J f : ℝ → ℝ} {t₀ T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSolutionOn J f t₀ T u) : IsNonlocalSubsolutionOn J f t₀ T u := hu.1

/-- Supersolution projection from `IsNonlocalSolutionOn`. -/
theorem IsNonlocalSolutionOn.supersolution {J f : ℝ → ℝ} {t₀ T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSolutionOn J f t₀ T u) : IsNonlocalSupersolutionOn J f t₀ T u := hu.2

/-- Spatial translation invariance of `IsNonlocalSolutionOn`. -/
theorem IsNonlocalSolutionOn.comp_add {J f : ℝ → ℝ} {t₀ T : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSolutionOn J f t₀ T u) (a : ℝ) :
    IsNonlocalSolutionOn J f t₀ T (fun t x ↦ u t (x + a)) :=
  ⟨hu.subsolution.comp_add a, hu.supersolution.comp_add a⟩

/-- Joint continuity on `[t₀, ∞) × ℝ` for a half-line subsolution. -/
theorem IsNonlocalSubsolutionIci.continuousOn {J f : ℝ → ℝ} {t₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSubsolutionIci J f t₀ u) :
    ContinuousOn (Function.uncurry u) (Ici t₀ ×ˢ univ) := hu.1

/-- Boundedness on every compact time slab `[t₀, T] × ℝ` for a half-line subsolution. -/
theorem IsNonlocalSubsolutionIci.bdd {J f : ℝ → ℝ} {t₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSubsolutionIci J f t₀ u) (T : ℝ) :
    ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |u t x| ≤ M := hu.2.1 T

/-- Spatial continuity of `u t` for `t ∈ [t₀, ∞)`. -/
theorem IsNonlocalSubsolutionIci.continuous_space {J f : ℝ → ℝ} {t₀ t : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSubsolutionIci J f t₀ u) (ht : t ∈ Ici t₀) : Continuous (u t) :=
  continuous_space_of_mem hu.continuousOn ht

/-- Time differentiability on `(t₀, ∞)` for a half-line subsolution. -/
theorem IsNonlocalSubsolutionIci.differentiableAt {J f : ℝ → ℝ} {t₀ t : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSubsolutionIci J f t₀ u) (ht : t ∈ Ioi t₀) (x : ℝ) :
    DifferentiableAt ℝ (fun τ ↦ u τ x) t := (hu.2.2 t ht x).1

/-- Existence of `HasNonlocalDiffOp` for a half-line subsolution. -/
theorem IsNonlocalSubsolutionIci.exists_hasNonlocalDiffOp {J f : ℝ → ℝ} {t₀ t : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsNonlocalSubsolutionIci J f t₀ u) (ht : t ∈ Ioi t₀) (x : ℝ) :
    ∃ L, HasNonlocalDiffOp J (u t) x L :=
  let ⟨L, hL, _⟩ := (hu.2.2 t ht x).2; ⟨L, hL⟩

/-- Half-line subsolution inequality using `deriv` and `nonlocalDiffOp`. -/
theorem IsNonlocalSubsolutionIci.deriv_le {J f : ℝ → ℝ} {t₀ t : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSubsolutionIci J f t₀ u) (ht : t ∈ Ioi t₀) (x : ℝ) :
    deriv (fun τ ↦ u τ x) t ≤ nonlocalDiffOp J (u t) x + f (u t x) :=
  (exists_hasNonlocalDiffOp_and_le_iff.mp (hu.2.2 t ht x).2).2

/-- Restriction of a half-line subsolution to `[t₀, T] × ℝ`. -/
theorem IsNonlocalSubsolutionIci.isNonlocalSubsolutionOn {J f : ℝ → ℝ} {t₀ : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsNonlocalSubsolutionIci J f t₀ u) (T : ℝ) :
    IsNonlocalSubsolutionOn J f t₀ T u :=
  IsNonlocalSubsolutionOn.of_differentiableAt
    (hu.continuousOn.mono fun _ hp ↦ ⟨hp.1.1, mem_univ _⟩)
    (hu.bdd T) (fun t ht x ↦ hu.2.2 t ht.1 x)

/-- Spatial translation invariance of `IsNonlocalSubsolutionIci`. -/
theorem IsNonlocalSubsolutionIci.comp_add {J f : ℝ → ℝ} {t₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSubsolutionIci J f t₀ u) (a : ℝ) :
    IsNonlocalSubsolutionIci J f t₀ (fun t x ↦ u t (x + a)) :=
  ⟨continuousOn_comp_add hu.continuousOn a,
    fun T ↦ let ⟨M, hM⟩ := hu.bdd T; ⟨M, fun t ht x ↦ hM t ht (x + a)⟩,
    fun t ht x ↦ let ⟨hd, L, hL, h⟩ := hu.2.2 t ht (x + a); ⟨hd, L, hL.comp_add, h⟩⟩

/-- Constant profile `fun _ _ ↦ c` is a half-line subsolution whenever `0 ≤ f c`. -/
theorem IsNonlocalSubsolutionIci.of_const {J f : ℝ → ℝ} {t₀ c : ℝ} (hc : 0 ≤ f c) :
    IsNonlocalSubsolutionIci J f t₀ (fun _ _ ↦ c) :=
  ⟨continuousOn_const, fun _ ↦ ⟨|c|, fun _ _ _ ↦ le_rfl⟩, fun _ _ x ↦
    ⟨differentiableAt_const c, 0, HasNonlocalDiffOp.const J c x, by simpa using hc⟩⟩

/-- Joint continuity on `[t₀, ∞) × ℝ` for a half-line supersolution. -/
theorem IsNonlocalSupersolutionIci.continuousOn {J f : ℝ → ℝ} {t₀ : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsNonlocalSupersolutionIci J f t₀ v) :
    ContinuousOn (Function.uncurry v) (Ici t₀ ×ˢ univ) := hv.1

/-- Boundedness on every compact time slab `[t₀, T] × ℝ` for a half-line supersolution. -/
theorem IsNonlocalSupersolutionIci.bdd {J f : ℝ → ℝ} {t₀ : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsNonlocalSupersolutionIci J f t₀ v) (T : ℝ) :
    ∃ M, ∀ t ∈ Icc t₀ T, ∀ x, |v t x| ≤ M := hv.2.1 T

/-- Spatial continuity of `v t` for `t ∈ [t₀, ∞)`. -/
theorem IsNonlocalSupersolutionIci.continuous_space {J f : ℝ → ℝ} {t₀ t : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsNonlocalSupersolutionIci J f t₀ v) (ht : t ∈ Ici t₀) : Continuous (v t) :=
  continuous_space_of_mem hv.continuousOn ht

/-- Time differentiability on `(t₀, ∞)` for a half-line supersolution. -/
theorem IsNonlocalSupersolutionIci.differentiableAt {J f : ℝ → ℝ} {t₀ t : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsNonlocalSupersolutionIci J f t₀ v) (ht : t ∈ Ioi t₀) (x : ℝ) :
    DifferentiableAt ℝ (fun τ ↦ v τ x) t := (hv.2.2 t ht x).1

/-- Existence of `HasNonlocalDiffOp` for a half-line supersolution. -/
theorem IsNonlocalSupersolutionIci.exists_hasNonlocalDiffOp {J f : ℝ → ℝ} {t₀ t : ℝ}
    {v : ℝ → ℝ → ℝ} (hv : IsNonlocalSupersolutionIci J f t₀ v) (ht : t ∈ Ioi t₀) (x : ℝ) :
    ∃ L, HasNonlocalDiffOp J (v t) x L :=
  let ⟨L, hL, _⟩ := (hv.2.2 t ht x).2; ⟨L, hL⟩

/-- Half-line supersolution inequality using `deriv` and `nonlocalDiffOp`. -/
theorem IsNonlocalSupersolutionIci.le_deriv {J f : ℝ → ℝ} {t₀ t : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsNonlocalSupersolutionIci J f t₀ v) (ht : t ∈ Ioi t₀) (x : ℝ) :
    nonlocalDiffOp J (v t) x + f (v t x) ≤ deriv (fun τ ↦ v τ x) t :=
  (exists_hasNonlocalDiffOp_and_ge_iff.mp (hv.2.2 t ht x).2).2

/-- Restriction of a half-line supersolution to `[t₀, T] × ℝ`. -/
theorem IsNonlocalSupersolutionIci.isNonlocalSupersolutionOn {J f : ℝ → ℝ} {t₀ : ℝ}
    {v : ℝ → ℝ → ℝ} (hv : IsNonlocalSupersolutionIci J f t₀ v) (T : ℝ) :
    IsNonlocalSupersolutionOn J f t₀ T v :=
  IsNonlocalSupersolutionOn.of_differentiableAt
    (hv.continuousOn.mono fun _ hp ↦ ⟨hp.1.1, mem_univ _⟩)
    (hv.bdd T) (fun t ht x ↦ hv.2.2 t ht.1 x)

/-- Spatial translation invariance of `IsNonlocalSupersolutionIci`. -/
theorem IsNonlocalSupersolutionIci.comp_add {J f : ℝ → ℝ} {t₀ : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : IsNonlocalSupersolutionIci J f t₀ v) (a : ℝ) :
    IsNonlocalSupersolutionIci J f t₀ (fun t x ↦ v t (x + a)) :=
  ⟨continuousOn_comp_add hv.continuousOn a,
    fun T ↦ let ⟨M, hM⟩ := hv.bdd T; ⟨M, fun t ht x ↦ hM t ht (x + a)⟩,
    fun t ht x ↦ let ⟨hd, L, hL, h⟩ := hv.2.2 t ht (x + a); ⟨hd, L, hL.comp_add, h⟩⟩

/-- Constant profile `fun _ _ ↦ c` is a half-line supersolution whenever `f c ≤ 0`. -/
theorem IsNonlocalSupersolutionIci.of_const {J f : ℝ → ℝ} {t₀ c : ℝ} (hc : f c ≤ 0) :
    IsNonlocalSupersolutionIci J f t₀ (fun _ _ ↦ c) :=
  ⟨continuousOn_const, fun _ ↦ ⟨|c|, fun _ _ _ ↦ le_rfl⟩, fun _ _ x ↦
    ⟨differentiableAt_const c, 0, HasNonlocalDiffOp.const J c x, by simpa using hc⟩⟩

/-- Subsolution projection from `IsNonlocalSolutionIci`. -/
theorem IsNonlocalSolutionIci.subsolution {J f : ℝ → ℝ} {t₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSolutionIci J f t₀ u) : IsNonlocalSubsolutionIci J f t₀ u := hu.1

/-- Supersolution projection from `IsNonlocalSolutionIci`. -/
theorem IsNonlocalSolutionIci.supersolution {J f : ℝ → ℝ} {t₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSolutionIci J f t₀ u) : IsNonlocalSupersolutionIci J f t₀ u := hu.2

/-- Restriction of a half-line solution to `[t₀, T] × ℝ`. -/
theorem IsNonlocalSolutionIci.isNonlocalSolutionOn {J f : ℝ → ℝ} {t₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSolutionIci J f t₀ u) (T : ℝ) :
    IsNonlocalSolutionOn J f t₀ T u :=
  ⟨hu.subsolution.isNonlocalSubsolutionOn T, hu.supersolution.isNonlocalSupersolutionOn T⟩

/-- Spatial translation invariance of `IsNonlocalSolutionIci`. -/
theorem IsNonlocalSolutionIci.comp_add {J f : ℝ → ℝ} {t₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsNonlocalSolutionIci J f t₀ u) (a : ℝ) :
    IsNonlocalSolutionIci J f t₀ (fun t x ↦ u t (x + a)) :=
  ⟨hu.subsolution.comp_add a, hu.supersolution.comp_add a⟩

end SubSupersolutions

/-! ### 2. Logarithmic Spatial Barrier and Uniform Operator Bound -/

section LogBarrier

/-- Logarithmic spatial barrier `φ(x) = log (2 + x ^ 2)` used for whole-space comparison. -/
def nonlocalLogBarrier (x : ℝ) : ℝ := Real.log (2 + x ^ 2)

/-- Definitional formula for `nonlocalLogBarrier`. -/
theorem nonlocalLogBarrier_def (x : ℝ) :
    nonlocalLogBarrier x = Real.log (2 + x ^ 2) := by rfl

/-- Evaluation of `nonlocalLogBarrier` at `0`. -/
@[simp, grind =]
theorem nonlocalLogBarrier_zero : nonlocalLogBarrier 0 = Real.log 2 := by
  simp [nonlocalLogBarrier_def]

/-- Even symmetry of `nonlocalLogBarrier`. -/
@[simp, grind =]
theorem nonlocalLogBarrier_neg (x : ℝ) : nonlocalLogBarrier (-x) = nonlocalLogBarrier x := by
  simp [nonlocalLogBarrier_def]

/-- Strict positivity `0 < nonlocalLogBarrier x`. -/
theorem nonlocalLogBarrier_pos (x : ℝ) : 0 < nonlocalLogBarrier x := by
  rw [nonlocalLogBarrier_def]
  exact Real.log_pos (by linarith [sq_nonneg x])

/-- Nonnegativity `0 ≤ nonlocalLogBarrier x`. -/
theorem nonlocalLogBarrier_nonneg (x : ℝ) : 0 ≤ nonlocalLogBarrier x :=
  (nonlocalLogBarrier_pos x).le

/-- Coercivity of `nonlocalLogBarrier` along `cocompact ℝ`. -/
theorem tendsto_nonlocalLogBarrier_cocompact :
    Tendsto nonlocalLogBarrier (cocompact ℝ) atTop := by
  have hsq : Tendsto (fun x : ℝ ↦ 2 + x ^ 2) (cocompact ℝ) atTop := by
    have hnorm : Tendsto (fun x : ℝ ↦ x ^ 2) (cocompact ℝ) atTop := by
      have h1 : Tendsto (fun x : ℝ ↦ ‖x‖ ^ 2) (cocompact ℝ) atTop :=
        (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
      simpa [Real.norm_eq_abs, sq_abs] using h1
    exact tendsto_atTop_add_const_left _ 2 hnorm
  exact (Real.tendsto_log_atTop.comp hsq).congr (fun x ↦ (nonlocalLogBarrier_def x).symm)

/-- Explicit spatial coercivity bound for `nonlocalLogBarrier`. -/
theorem exists_ge_nonlocalLogBarrier (R : ℝ) :
    ∃ K > 0, ∀ x, K ≤ |x| → R ≤ nonlocalLogBarrier x := by
  refine ⟨Real.exp (max R 0) + 1, by positivity, fun x hx ↦ ?_⟩
  have hsq : Real.exp R ≤ 2 + x ^ 2 := by
    have h1 : Real.exp R ≤ Real.exp (max R 0) := Real.exp_le_exp.2 (le_max_left R 0)
    have h2 : Real.exp (max R 0) ≤ (Real.exp (max R 0)) ^ 2 :=
      le_self_pow₀ (Real.one_le_exp (le_max_right R 0)) two_ne_zero
    have h3 : (Real.exp (max R 0)) ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith : Real.exp (max R 0) ≤ |x|) 2
    linarith
  rw [nonlocalLogBarrier_def, ← Real.log_exp R]
  exact Real.log_le_log (Real.exp_pos R) hsq

private lemma two_add_sq_pos (x : ℝ) : 0 < 2 + x ^ 2 := by
  linarith [sq_nonneg x]

/-- Smoothness (`ContDiff ℝ 2`) of `nonlocalLogBarrier`. -/
theorem contDiff_nonlocalLogBarrier : ContDiff ℝ 2 nonlocalLogBarrier := by
  change ContDiff ℝ 2 (fun x : ℝ ↦ Real.log (2 + x ^ 2))
  exact (contDiff_const.add (contDiff_id.pow 2)).log (fun x ↦ (two_add_sq_pos x).ne')

/-- First derivative formula for `nonlocalLogBarrier`. -/
theorem hasDerivAt_nonlocalLogBarrier (x : ℝ) :
    HasDerivAt nonlocalLogBarrier (2 * x / (2 + x ^ 2)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 2
  rw [show nonlocalLogBarrier = fun y : ℝ ↦ Real.log (2 + y ^ 2) from funext nonlocalLogBarrier_def]
  simpa [div_eq_mul_inv] using h1.log (two_add_sq_pos x).ne'

/-- Explicit formula for `deriv nonlocalLogBarrier x`. -/
theorem deriv_nonlocalLogBarrier (x : ℝ) :
    deriv nonlocalLogBarrier x = 2 * x / (2 + x ^ 2) :=
  (hasDerivAt_nonlocalLogBarrier x).deriv

/-- Second derivative formula for `nonlocalLogBarrier`. -/
theorem hasDerivAt_deriv_nonlocalLogBarrier (x : ℝ) :
    HasDerivAt (deriv nonlocalLogBarrier) (2 * (2 - x ^ 2) / (2 + x ^ 2) ^ 2) x := by
  rw [show deriv nonlocalLogBarrier = fun y : ℝ ↦ 2 * y / (2 + y ^ 2) from
    funext deriv_nonlocalLogBarrier]
  have hnum : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have hden : HasDerivAt (fun y : ℝ ↦ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 2
  convert hnum.div hden (two_add_sq_pos x).ne' using 1
  ring

/-- Explicit formula for `deriv (deriv nonlocalLogBarrier) x`. -/
theorem deriv2_nonlocalLogBarrier (x : ℝ) :
    deriv (deriv nonlocalLogBarrier) x = 2 * (2 - x ^ 2) / (2 + x ^ 2) ^ 2 :=
  (hasDerivAt_deriv_nonlocalLogBarrier x).deriv

/-- Uniform first-derivative bound `|deriv nonlocalLogBarrier x| ≤ 1`. -/
theorem abs_deriv_nonlocalLogBarrier_le (x : ℝ) :
    |deriv nonlocalLogBarrier x| ≤ 1 := by
  rw [deriv_nonlocalLogBarrier, abs_div, abs_of_pos (two_add_sq_pos x),
    div_le_one (two_add_sq_pos x), abs_mul, abs_of_pos zero_lt_two]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

/-- Uniform second-derivative bound `|deriv (deriv nonlocalLogBarrier) x| ≤ 1`. -/
theorem abs_deriv2_nonlocalLogBarrier_le (x : ℝ) :
    |deriv (deriv nonlocalLogBarrier) x| ≤ 1 := by
  rw [deriv2_nonlocalLogBarrier, abs_div, abs_of_pos (sq_pos_of_pos (two_add_sq_pos x)),
    div_le_one (sq_pos_of_pos (two_add_sq_pos x)), abs_mul, abs_of_pos zero_lt_two]
  have h1 : 2 * |2 - x ^ 2| ≤ 2 * (2 + x ^ 2) :=
    mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [sq_nonneg x], by linarith [sq_nonneg x]⟩)
      zero_le_two
  exact h1.trans (by nlinarith [sq_nonneg x])

private lemma nonlocalLogBarrier_add_sub_le (x z : ℝ) :
    nonlocalLogBarrier (x + z) - nonlocalLogBarrier x ≤ Real.log (2 + z ^ 2) := by
  have hprod : 2 + (x + z) ^ 2 ≤ (2 + x ^ 2) * (2 + z ^ 2) := by
    nlinarith [sq_nonneg (x - z), sq_nonneg (x * z)]
  have hlog := Real.log_le_log (two_add_sq_pos (x + z)) hprod
  rw [Real.log_mul (two_add_sq_pos x).ne' (two_add_sq_pos z).ne'] at hlog
  simp only [nonlocalLogBarrier_def]
  linarith

/-- Global increment bound `|φ(x + z) - φ(x)| ≤ log (2 + z ^ 2)` for `nonlocalLogBarrier`. -/
theorem abs_nonlocalLogBarrier_add_sub_le (x z : ℝ) :
    |nonlocalLogBarrier (x + z) - nonlocalLogBarrier x| ≤ Real.log (2 + z ^ 2) := by
  rw [abs_le]
  refine ⟨?_, nonlocalLogBarrier_add_sub_le x z⟩
  have hrev := nonlocalLogBarrier_add_sub_le (x + z) (-z)
  rw [show x + z + -z = x by ring, neg_sq] at hrev
  linarith

private lemma integrableOn_J_annulus {J : ℝ → ℝ} {δ r : ℝ} (hδ : 0 < δ)
    (hJloc : IntegrableOn (fun z : ℝ ↦ J z * z ^ 2) (Icc (-r) r) volume) :
    IntegrableOn J {z : ℝ | δ ≤ |z| ∧ |z| ≤ r} volume := by
  let A : Set ℝ := {z : ℝ | δ ≤ |z| ∧ |z| ≤ r}
  have hA_meas : MeasurableSet A :=
    (measurableSet_Ici.preimage continuous_abs.measurable).inter
      (measurableSet_Iic.preimage continuous_abs.measurable)
  have hJloc_A : IntegrableOn (fun z : ℝ ↦ J z * z ^ 2) A volume :=
    hJloc.mono_set fun _ hz ↦ abs_le.mp hz.2
  have hJ_meas : AEStronglyMeasurable J (volume.restrict A) := by
    refine (hJloc_A.aestronglyMeasurable.mul
      ((continuous_id.pow 2).measurable.inv).aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem hA_meas] with z hz
    have hzne : z ≠ 0 := fun h0 ↦ by
      have h0A : δ ≤ 0 := by simpa [A, h0] using hz.1
      linarith
    simp [pow_ne_zero 2 hzne]
  refine (hJloc_A.norm.const_mul ((δ ^ 2)⁻¹)).mono' hJ_meas ?_
  filter_upwards [ae_restrict_mem hA_meas] with z hz
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_sq]
  have hδz : δ ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ hδ.le hz.1 2
  have hδ2_pos : 0 < δ ^ 2 := pow_pos hδ 2
  calc
    |J z| = (δ ^ 2)⁻¹ * (|J z| * δ ^ 2) := by field_simp
    _ ≤ (δ ^ 2)⁻¹ * (|J z| * z ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδz (abs_nonneg _))
        (inv_nonneg.mpr hδ2_pos.le)

/-- Exterior integrability of any nonlocal jump kernel `J` of order `s > 0` on `{z | r ≤ |z|}`
for every `r > 0`. -/
theorem IsNonlocalJumpKernel.integrableOn_abs_ge_of_pos {s J₀ J₁ R₀ r : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s) (hr : 0 < r) :
    IntegrableOn J {z : ℝ | r ≤ |z|} volume := by
  rcases le_or_gt 1 r with hr1 | _hr1
  · exact (hJ.integrableOn_abs_ge hs le_rfl).mono_set fun _ hz ↦ hr1.trans hz
  · have hJA := integrableOn_J_annulus hr hJ.integrableOn_mul_sq
    have htail : IntegrableOn J {z : ℝ | 1 < |z|} volume :=
      (hJ.integrableOn_abs_ge hs le_rfl).mono_set fun _ hz ↦ (mem_ofPred_eq.mp hz).le
    refine (hJA.union htail).mono_set fun z hz ↦ ?_
    rcases le_or_gt |z| 1 with hz1 | hz1
    · exact Or.inl ⟨hz, hz1⟩
    · exact Or.inr hz1

private lemma real_log_le_rpow_div {y p : ℝ} (hy : 0 < y) (hp : 0 < p) :
    Real.log y ≤ y ^ p / p := by
  have h1 : Real.log (y ^ p) ≤ y ^ p - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy p)
  rw [Real.log_rpow hy p] at h1
  exact (le_div_iff₀' hp).2 (by linarith)

/-- Exterior integrability of `z ↦ log (2 + z ^ 2) * J z` on `{z | 1 < |z|}` for any nonlocal
jump kernel `J` of order `s > 0`. -/
theorem integrableOn_log_two_add_sq_mul_J {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s) :
    IntegrableOn (fun z : ℝ ↦ Real.log (2 + z ^ 2) * J z) {z : ℝ | 1 < |z|} volume := by
  have hs2 : 0 < s / 2 := half_pos hs
  have hint_Ioi : IntegrableOn (fun z : ℝ ↦ (1 : ℝ) / |z| ^ (1 + s)) (Ioi 1) volume := by
    refine (integrableOn_inv_rpow_Ioi hs2 one_pos).congr_fun (fun z hz ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos (zero_lt_one.trans hz), show 1 + 2 * (s / 2) = 1 + s by ring]
  have hint_Iio : IntegrableOn (fun z : ℝ ↦ (1 : ℝ) / |z| ^ (1 + s)) (Iio (-1)) volume :=
    ((integrableOn_inv_abs_rpow_Iic hs2 one_pos).congr_fun
      (fun z _ ↦ by rw [show 1 + 2 * (s / 2) = 1 + s by ring]) measurableSet_Iic).mono_set
      Iio_subset_Iic_self
  have hint_tail : IntegrableOn (fun z : ℝ ↦ (1 : ℝ) / |z| ^ (1 + s)) {z : ℝ | 1 < |z|} volume := by
    refine (hint_Iio.union hint_Ioi).mono_set fun z hz ↦ ?_
    rcases lt_abs.mp (mem_ofPred_eq.mp hz) with h | h
    · exact Or.inr (mem_Ioi.2 h)
    · exact Or.inl (mem_Iio.2 (by linarith))
  let C : ℝ := 2 * (3 : ℝ) ^ (s / 2) / s * J₀
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ Real.log (2 + z ^ 2) * J z)
      (volume.restrict {z : ℝ | 1 < |z|}) :=
    (contDiff_nonlocalLogBarrier.continuous.aestronglyMeasurable.restrict).mul
      hJ.aestronglyMeasurable.restrict
  refine (hint_tail.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.preimage continuous_abs.measurable)] with z hz
  have hz1 : 1 ≤ |z| := le_of_lt hz
  have hz_pos : 0 < |z| := zero_lt_one.trans hz
  have hlog_nn : 0 ≤ Real.log (2 + z ^ 2) := nonlocalLogBarrier_nonneg z
  rw [Real.norm_of_nonneg (mul_nonneg hlog_nn (hJ.nonneg z))]
  have h3z : 2 + z ^ 2 ≤ 3 * |z| ^ 2 := by
    have hsq1 : 1 ≤ |z| ^ 2 := one_le_pow₀ hz1
    rw [← sq_abs z]; linarith
  have hlog_le : Real.log (2 + z ^ 2) ≤ (2 * (3 : ℝ) ^ (s / 2) / s) * |z| ^ s := by
    have h1 := Real.log_le_log (two_add_sq_pos z) h3z
    have h2 := real_log_le_rpow_div (by positivity : 0 < 3 * |z| ^ 2) hs2
    have hpow : (3 * |z| ^ 2) ^ (s / 2) = (3 : ℝ) ^ (s / 2) * |z| ^ s := by
      rw [Real.mul_rpow (by positivity) (sq_nonneg |z|),
        show |z| ^ (2 : ℕ) = |z| ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_mul hz_pos.le, show (2 : ℝ) * (s / 2) = s by ring]
    rw [hpow] at h2
    calc
      Real.log (2 + z ^ 2) ≤ Real.log (3 * |z| ^ 2) := h1
      _ ≤ (3 : ℝ) ^ (s / 2) * |z| ^ s / (s / 2) := h2
      _ = (2 * (3 : ℝ) ^ (s / 2) / s) * |z| ^ s := by ring
  have hrpow_div : |z| ^ s / |z| ^ (1 + 2 * s) = 1 / |z| ^ (1 + s) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hz_pos.le, ← Real.rpow_add hz_pos,
      show s + -(1 + 2 * s) = -(1 + s) by ring, Real.rpow_neg hz_pos.le, one_div]
  calc
    Real.log (2 + z ^ 2) * J z
        ≤ ((2 * (3 : ℝ) ^ (s / 2) / s) * |z| ^ s) * (J₀ / |z| ^ (1 + 2 * s)) :=
      mul_le_mul hlog_le (hJ.le_upper hz1) (hJ.nonneg z) (by positivity)
    _ = C * (|z| ^ s / |z| ^ (1 + 2 * s)) := by dsimp only [C]; ring
    _ = C * ((1 : ℝ) / |z| ^ (1 + s)) := by rw [hrpow_div]

/-- Integrability of `(nonlocalLogBarrier (x + z) - nonlocalLogBarrier x) * J z` on `{z | δ ≤ |z|}`
for every `x : ℝ` and `δ > 0`. -/
theorem integrableOn_nonlocalLogBarrier_diff_mul_J {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s) (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun z : ℝ ↦ (nonlocalLogBarrier (x + z) - nonlocalLogBarrier x) * J z)
      {z : ℝ | δ ≤ |z|} volume := by
  have hmeas : AEStronglyMeasurable
      (fun z : ℝ ↦ (nonlocalLogBarrier (x + z) - nonlocalLogBarrier x) * J z)
      (volume.restrict {z : ℝ | δ ≤ |z|}) :=
    (((contDiff_nonlocalLogBarrier.continuous.comp (continuous_const.add continuous_id)).sub
      continuous_const).aestronglyMeasurable.restrict).mul hJ.aestronglyMeasurable.restrict
  have hlog_near : IntegrableOn (fun z : ℝ ↦ Real.log (2 + z ^ 2) * J z)
      {z : ℝ | δ ≤ |z| ∧ |z| ≤ 1} volume := by
    have hJA : IntegrableOn J {z : ℝ | δ ≤ |z| ∧ |z| ≤ 1} volume :=
      (hJ.integrableOn_abs_ge_of_pos hs hδ).mono_set fun _ hz ↦ hz.1
    have hmeasA : AEStronglyMeasurable (fun z : ℝ ↦ Real.log (2 + z ^ 2) * J z)
        (volume.restrict {z : ℝ | δ ≤ |z| ∧ |z| ≤ 1}) :=
      (contDiff_nonlocalLogBarrier.continuous.aestronglyMeasurable.restrict).mul
        hJ.aestronglyMeasurable.restrict
    refine (hJA.norm.const_mul (Real.log 3)).mono' hmeasA ?_
    filter_upwards [ae_restrict_mem ((measurableSet_Ici.preimage continuous_abs.measurable).inter
      (measurableSet_Iic.preimage continuous_abs.measurable))] with z hz
    have hnn : 0 ≤ Real.log (2 + z ^ 2) * J z :=
      mul_nonneg (nonlocalLogBarrier_nonneg z) (hJ.nonneg z)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hJ.nonneg z)]
    have hle : Real.log (2 + z ^ 2) ≤ Real.log 3 :=
      Real.log_le_log (two_add_sq_pos z) (by linarith [(sq_le_one_iff_abs_le_one z).2 hz.2])
    exact mul_le_mul_of_nonneg_right hle (hJ.nonneg z)
  have hlog_union : IntegrableOn (fun z : ℝ ↦ Real.log (2 + z ^ 2) * J z)
      {z : ℝ | δ ≤ |z|} volume := by
    refine (hlog_near.union (integrableOn_log_two_add_sq_mul_J hJ hs)).mono_set fun z hz ↦ ?_
    rcases le_or_gt |z| 1 with hz1 | hz1
    · exact Or.inl ⟨hz, hz1⟩
    · exact Or.inr hz1
  refine hlog_union.mono' hmeas ?_
  refine ae_of_all _ fun z ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg z)]
  exact mul_le_mul_of_nonneg_right (abs_nonlocalLogBarrier_add_sub_le x z) (hJ.nonneg z)

private lemma setIntegral_odd_annulus_eq_zero {J : ℝ → ℝ}
    (hJsymm : ∀ z, J (-z) = J z) (c δ r : ℝ) :
    ∫ z in {z : ℝ | δ ≤ |z| ∧ |z| ≤ r}, (c * z) * J z = 0 := by
  let s : Set ℝ := {z : ℝ | δ ≤ |z| ∧ |z| ≤ r}
  have hs : MeasurableSet s :=
    (measurableSet_Ici.preimage continuous_abs.measurable).inter
      (measurableSet_Iic.preimage continuous_abs.measurable)
  rw [← integral_indicator hs]
  refine MeasureTheory.integral_eq_zero_of_odd fun z ↦ ?_
  have hmem : -z ∈ s ↔ z ∈ s := by simp [s, abs_neg]
  by_cases hz : z ∈ s
  · simp only [indicator_of_mem hz, indicator_of_mem (hmem.mpr hz), hJsymm]; ring
  · simp [indicator_of_notMem hz, indicator_of_notMem (fun h ↦ hz (hmem.mp h))]

/-- Principal-value existence and near/far splitting representation for possibly unbounded $C^2$
functions whose exterior difference $(u(x + z) - u(x)) J(z)$ is integrable on $\{|z| > r\}$. -/
theorem hasNonlocalDiffOp_of_contDiff_two_of_tail {J u : ℝ → ℝ} {x r : ℝ}
    (hJsymm : ∀ z, J (-z) = J z) (hr : 0 < r)
    (hJloc : IntegrableOn (fun z ↦ J z * z ^ 2) (Icc (-r) r) volume)
    (hu_c2 : ContDiff ℝ 2 u)
    (hu_tail : IntegrableOn (fun z ↦ (u (x + z) - u x) * J z) {z | r < |z|} volume) :
    HasNonlocalDiffOp J u x
      ((∫ z in Icc (-r) r, (u (x + z) - u x - deriv u x * z) * J z) +
        (∫ z in {z | r < |z|}, (u (x + z) - u x) * J z)) := by
  rw [hasNonlocalDiffOp_iff]
  let g : ℝ → ℝ := fun z ↦ (u (x + z) - u x - deriv u x * z) * J z
  let h : ℝ → ℝ := fun z ↦ (u (x + z) - u x) * J z
  have hg_int : IntegrableOn g (Icc (-r) r) volume := integrableOn_taylor_mul_J hJloc hu_c2
  have hsplit : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      nonlocalDiffTrunc J δ u x =
        (∫ z in {z : ℝ | δ ≤ |z| ∧ |z| ≤ r}, g z) + ∫ z in {z | r < |z|}, h z := by
    filter_upwards [Ioc_mem_nhdsGT hr] with δ ⟨hδ0, hδr⟩
    let A : Set ℝ := {z : ℝ | δ ≤ |z| ∧ |z| ≤ r}
    have hA_meas : MeasurableSet A :=
      (measurableSet_Ici.preimage continuous_abs.measurable).inter
        (measurableSet_Iic.preimage continuous_abs.measurable)
    have hJA : IntegrableOn J A volume := integrableOn_J_annulus hδ0 hJloc
    have hlin_int : IntegrableOn (fun z ↦ (deriv u x * z) * J z) A volume := by
      have hcont : ContinuousOn (fun z ↦ deriv u x * z) A :=
        (continuous_const.mul continuous_id).continuousOn
      refine (hJA.norm.const_mul (|deriv u x| * r)).mono'
        ((hcont.aestronglyMeasurable hA_meas).mul hJA.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hA_meas] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hz.2 (abs_nonneg _)) (abs_nonneg _)
    have hg_A : IntegrableOn g A volume := hg_int.mono_set fun _ hz ↦ abs_le.mp hz.2
    have hfun : h = fun z ↦ g z + (deriv u x * z) * J z := by ext z; dsimp only [g, h]; ring
    have hh_A : IntegrableOn h A volume := by rw [hfun]; exact hg_A.add hlin_int
    have hunion : {z : ℝ | δ ≤ |z|} = A ∪ {z : ℝ | r < |z|} := by
      ext z; simp only [A, mem_ofPred_eq, mem_union]
      exact ⟨fun h ↦ (le_or_gt |z| r).imp (fun hle ↦ ⟨h, hle⟩) id,
        fun h ↦ h.elim And.left fun hgt ↦ hδr.trans hgt.le⟩
    have hdisj : Disjoint A {z : ℝ | r < |z|} :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge h₁.2 h₂
    rw [nonlocalDiffTrunc_def, hunion, setIntegral_union hdisj
      (measurableSet_Ioi.preimage continuous_abs.measurable) hh_A hu_tail]
    congr 1
    rw [show (∫ z in A, h z) = (∫ z in A, g z) + ∫ z in A, (deriv u x * z) * J z by
      rw [hfun, integral_add hg_A hlin_int],
      setIntegral_odd_annulus_eq_zero hJsymm (deriv u x) δ r, add_zero]
  refine Tendsto.congr' (hsplit.mono fun _ hδ ↦ hδ.symm) (Tendsto.add ?_ tendsto_const_nhds)
  have hIcc_meas : MeasurableSet (Icc (-r) r) := measurableSet_Icc
  have hA_meas : ∀ δ : ℝ, MeasurableSet {z : ℝ | δ ≤ |z| ∧ |z| ≤ r} := fun _ ↦
    (measurableSet_Ici.preimage continuous_abs.measurable).inter
      (measurableSet_Iic.preimage continuous_abs.measurable)
  simp_rw [← integral_indicator (hA_meas _), ← integral_indicator hIcc_meas]
  have hg_ind : Integrable ((Icc (-r) r).indicator g) volume :=
    (integrable_indicator_iff hIcc_meas).mpr hg_int
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ ‖(Icc (-r) r).indicator g z‖)
    (.of_forall fun δ ↦ ?_) (.of_forall fun δ ↦ ae_of_all _ fun z ↦ ?_) hg_ind.norm ?_
  · have hind : {z : ℝ | δ ≤ |z| ∧ |z| ≤ r}.indicator g =
        {z : ℝ | δ ≤ |z| ∧ |z| ≤ r}.indicator ((Icc (-r) r).indicator g) := by
      ext z; by_cases hz : z ∈ {z : ℝ | δ ≤ |z| ∧ |z| ≤ r}
      · have hzI : z ∈ Icc (-r) r := abs_le.mp hz.2
        simp [indicator_of_mem hz, indicator_of_mem hzI]
      · simp [indicator_of_notMem hz]
    rw [hind]; exact hg_ind.aestronglyMeasurable.indicator (hA_meas δ)
  · by_cases hz : z ∈ {z : ℝ | δ ≤ |z| ∧ |z| ≤ r}
    · have hzI : z ∈ Icc (-r) r := abs_le.mp hz.2
      simp [indicator_of_mem hz, indicator_of_mem hzI]
    · simp [indicator_of_notMem hz]
  · refine ae_of_all _ fun z ↦ ?_
    by_cases hz0 : z = 0
    · subst hz0; have h0 : g 0 = 0 := by simp [g]
      rw [show (Icc (-r) r).indicator g 0 = 0 by simp [indicator_apply, h0]]
      exact tendsto_const_nhds.congr'
        (eventually_of_mem self_mem_nhdsWithin fun δ _ ↦ by simp [indicator_apply, h0])
    · by_cases hzr : |z| ≤ r
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr hz0)] with δ hδ
        have hzI : z ∈ Icc (-r) r := abs_le.mp hzr
        rw [indicator_of_mem hzI,
          indicator_of_mem (show z ∈ {z : ℝ | δ ≤ |z| ∧ |z| ≤ r} from ⟨hδ.2.le, hzr⟩)]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with δ _
        rw [indicator_of_notMem (fun (h : z ∈ Icc (-r) r) ↦ hzr (abs_le.mpr h)),
          indicator_of_notMem (fun (h : z ∈ {z : ℝ | δ ≤ |z| ∧ |z| ≤ r}) ↦ hzr h.2)]

/-- Existence and uniform bound of the principal-value nonlocal operator applied to the logarithmic
spatial barrier `nonlocalLogBarrier` for any nonlocal jump kernel `J` of order `s > 0`. -/
theorem exists_hasNonlocalDiffOp_nonlocalLogBarrier_le {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s) :
    ∃ C_φ > 0, ∀ x : ℝ, ∃ Lφ, HasNonlocalDiffOp J nonlocalLogBarrier x Lφ ∧ |Lφ| ≤ C_φ := by
  let C_φ : ℝ := J₁ + ∫ z in {z : ℝ | 1 < |z|}, Real.log (2 + z ^ 2) * J z
  have hlog_nn : 0 ≤ ∫ z in {z : ℝ | 1 < |z|}, Real.log (2 + z ^ 2) * J z :=
    setIntegral_nonneg (measurableSet_Ioi.preimage continuous_abs.measurable) fun z _ ↦
      mul_nonneg (nonlocalLogBarrier_nonneg z) (hJ.nonneg z)
  refine ⟨C_φ, by linarith [hJ.J₁_pos], fun x ↦ ?_⟩
  let g : ℝ → ℝ := fun z ↦
    (nonlocalLogBarrier (x + z) - nonlocalLogBarrier x - deriv nonlocalLogBarrier x * z) * J z
  let h : ℝ → ℝ := fun z ↦ (nonlocalLogBarrier (x + z) - nonlocalLogBarrier x) * J z
  have htail_log := integrableOn_log_two_add_sq_mul_J hJ hs
  have hh_tail : IntegrableOn h {z : ℝ | 1 < |z|} volume :=
    (integrableOn_nonlocalLogBarrier_diff_mul_J hJ hs x zero_lt_one).mono_set
      fun _ hz ↦ (mem_ofPred_eq.mp hz).le
  have hop := hasNonlocalDiffOp_of_contDiff_two_of_tail hJ.symm one_pos hJ.integrableOn_mul_sq
    contDiff_nonlocalLogBarrier hh_tail
  refine ⟨(∫ z in Icc (-1) 1, g z) + ∫ z in {z : ℝ | 1 < |z|}, h z, hop, ?_⟩
  have hg_int : IntegrableOn g (Icc (-1) 1) volume :=
    integrableOn_taylor_mul_J hJ.integrableOn_mul_sq contDiff_nonlocalLogBarrier
  have hL1 : |∫ z in Icc (-1) 1, g z| ≤ J₁ := by
    have hbound : ∫ z in Icc (-1) 1, ‖g z‖ ≤ ∫ z in Icc (-1) 1, (1 / 2 : ℝ) * (J z * z ^ 2) := by
      refine setIntegral_mono_on hg_int.norm (hJ.integrableOn_mul_sq.const_mul (1 / 2))
        measurableSet_Icc fun z hz ↦ ?_
      have htay := abs_taylor_second_le_of_abs_deriv2_le contDiff_nonlocalLogBarrier
        (fun ξ _ ↦ abs_deriv2_nonlocalLogBarrier_le (x + ξ)) hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg z)]
      calc
        |nonlocalLogBarrier (x + z) - nonlocalLogBarrier x - deriv nonlocalLogBarrier x * z| * J z
            ≤ ((1 / 2 : ℝ) * z ^ 2) * J z := mul_le_mul_of_nonneg_right htay (hJ.nonneg z)
        _ = (1 / 2 : ℝ) * (J z * z ^ 2) := by ring
    calc
      |∫ z in Icc (-1) 1, g z| = ‖∫ z in Icc (-1) 1, g z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z in Icc (-1) 1, ‖g z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z in Icc (-1) 1, (1 / 2 : ℝ) * (J z * z ^ 2) := hbound
      _ = (1 / 2 : ℝ) * ∫ z in Icc (-1) 1, J z * z ^ 2 := integral_const_mul _ _
      _ ≤ (1 / 2 : ℝ) * (2 * J₁) := mul_le_mul_of_nonneg_left hJ.integral_mul_sq_le (by norm_num)
      _ = J₁ := by ring
  have hL2 : |∫ z in {z : ℝ | 1 < |z|}, h z| ≤
      ∫ z in {z : ℝ | 1 < |z|}, Real.log (2 + z ^ 2) * J z := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on hh_tail.norm htail_log
      (measurableSet_Ioi.preimage continuous_abs.measurable) fun z _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg z)]
    exact mul_le_mul_of_nonneg_right (abs_nonlocalLogBarrier_add_sub_le x z) (hJ.nonneg z)
  exact (abs_add_le _ _).trans (add_le_add hL1 hL2)

end LogBarrier

/-! ### 3. Whole-Space Nonlocal Parabolic Comparison Principle -/

section ComparisonPrinciple

private lemma nonneg_of_isMaxOn_Icc_of_hasDerivWithinAt {g : ℝ → ℝ} {t₀ t_star T g' : ℝ}
    (ht₀ : t₀ < t_star) (hT : t_star ≤ T)
    (hmax : ∀ τ ∈ Icc t₀ T, g τ ≤ g t_star)
    (hg : HasDerivWithinAt g g' (Icc t₀ T) t_star) :
    0 ≤ g' := by
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hg
  have hsub : Ico t₀ t_star ⊆ Icc t₀ T \ {t_star} := fun _ hτ ↦
    ⟨⟨hτ.1, hτ.2.le.trans hT⟩, hτ.2.ne⟩
  have htend : Tendsto (slope g t_star) (𝓝[<] t_star) (𝓝 g') :=
    hslope.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT ht₀) hsub))
  refine ge_of_tendsto htend ?_
  filter_upwards [Ico_mem_nhdsLT ht₀] with τ hτ
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax τ ⟨hτ.1, hτ.2.le.trans hT⟩))
    (sub_neg.mpr hτ.2).le

private lemma eventually_integrableOn_diff_mul_J_of_continuous_bdd {s J₀ J₁ R₀ : ℝ} {J u : ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s) (x : ℝ)
    (hcont : Continuous u) (hbdd : ∃ M, ∀ y, |u y| ≤ M) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun z ↦ (u (x + z) - u x) * J z) {z | δ ≤ |z|} volume := by
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact integrableOn_diff_mul_J_tail_Ici (hJ.integrableOn_abs_ge_of_pos hs hδ)
    hcont.aestronglyMeasurable hbdd

private lemma hasNonlocalDiffOp_comparison_aux {s J₀ J₁ R₀ : ℝ} {J : ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {x_star E ε c₀ Lu Lv Lφ : ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s)
    (hu_c : Continuous u₀) (hv_c : Continuous v₀)
    (hu_b : ∃ Mu, ∀ y, |u₀ y| ≤ Mu) (hv_b : ∃ Mv, ∀ y, |v₀ y| ≤ Mv)
    (hLu : HasNonlocalDiffOp J u₀ x_star Lu) (hLv : HasNonlocalDiffOp J v₀ x_star Lv)
    (hLφ : HasNonlocalDiffOp J nonlocalLogBarrier x_star Lφ) :
    HasNonlocalDiffOp J (fun y ↦ E * (u₀ y - v₀ y) - ε * nonlocalLogBarrier y - c₀)
      x_star (E * (Lu - Lv) - ε * Lφ) := by
  obtain ⟨Mu, hMu⟩ := hu_b
  obtain ⟨Mv, hMv⟩ := hv_b
  have hu_int := eventually_integrableOn_diff_mul_J_of_continuous_bdd hJ hs x_star hu_c ⟨Mu, hMu⟩
  have hv_int := eventually_integrableOn_diff_mul_J_of_continuous_bdd hJ hs x_star hv_c ⟨Mv, hMv⟩
  have hE_op := (hLu.sub hLv hu_int hv_int).const_mul E
  have hε_op := hLφ.const_mul ε
  have hE_int : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun z ↦ ((E * (u₀ (x_star + z) - v₀ (x_star + z))) -
        E * (u₀ x_star - v₀ x_star)) * J z) {z | δ ≤ |z|} volume :=
    eventually_integrableOn_diff_mul_J_of_continuous_bdd hJ hs x_star
      (u := fun y ↦ E * (u₀ y - v₀ y))
      (continuous_const.mul (hu_c.sub hv_c))
      ⟨|E| * (Mu + Mv), fun y ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (add_le_add (hMu y) (hMv y))) (abs_nonneg E)⟩
  have hε_int : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun z ↦ (ε * nonlocalLogBarrier (x_star + z) -
        ε * nonlocalLogBarrier x_star) * J z) {z | δ ≤ |z|} volume := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact ((integrableOn_nonlocalLogBarrier_diff_mul_J hJ hs x_star hδ).const_mul ε).congr
      (ae_of_all _ fun z ↦ by ring)
  have hsub := (hE_op.sub hε_op hE_int hε_int).add_const (-c₀)
  have heq : (fun y ↦ E * (u₀ y - v₀ y) - ε * nonlocalLogBarrier y + -c₀) =
      fun y ↦ E * (u₀ y - v₀ y) - ε * nonlocalLogBarrier y - c₀ := by
    ext y; ring
  rwa [heq] at hsub

/-- Whole-space nonlocal parabolic comparison principle on `[t₀, T] × ℝ` under a one-sided
Lipschitz growth condition on `f`. -/
theorem nonlocal_parabolic_comparison_Icc_of_oneSided {s J₀ J₁ R₀ : ℝ} {J f : ℝ → ℝ}
    {t₀ T L : ℝ} {u v : ℝ → ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s) (hL : 0 ≤ L)
    (hu : IsNonlocalSubsolutionOn J f t₀ T u)
    (hv : IsNonlocalSupersolutionOn J f t₀ T v)
    (hf : ∀ t ∈ Ioc t₀ T, ∀ x, v t x < u t x → f (u t x) - f (v t x) ≤ L * (u t x - v t x))
    (hinit : ∀ x, u t₀ x ≤ v t₀ x) :
    ∀ t ∈ Icc t₀ T, ∀ x, u t x ≤ v t x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, x₁, hgt₁⟩ := hcon
  obtain ⟨Mu, hMu⟩ := hu.bdd
  obtain ⟨Mv, hMv⟩ := hv.bdd
  let M : ℝ := max (Mu + Mv) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdiff_le : ∀ t ∈ Icc t₀ T, ∀ x, u t x - v t x ≤ M := fun t ht x ↦ by
    have h1 := (abs_le.mp (hMu t ht x)).2
    have h2 := (abs_le.mp (hMv t ht x)).1
    exact (by linarith : u t x - v t x ≤ Mu + Mv).trans (le_max_left _ _)
  obtain ⟨Cφ, hCφ_pos, hφ_op⟩ := exists_hasNonlocalDiffOp_nonlocalLogBarrier_le hJ hs
  let lam : ℝ := L + 1
  let A : ℝ := Real.exp (-lam * (t₁ - t₀)) * (u t₁ x₁ - v t₁ x₁)
  have hA_pos : 0 < A := mul_pos (Real.exp_pos _) (sub_pos.mpr hgt₁)
  let B : ℝ := nonlocalLogBarrier x₁ + Cφ * (t₁ - t₀)
  have hB_nn : 0 ≤ B := add_nonneg (nonlocalLogBarrier_nonneg x₁)
    (mul_nonneg hCφ_pos.le (sub_nonneg.mpr ht₁.1))
  let ε : ℝ := A / (2 * (B + 1))
  have hε_pos : 0 < ε := div_pos hA_pos (by positivity)
  let w : ℝ → ℝ → ℝ := fun t x ↦
    Real.exp (-lam * (t - t₀)) * (u t x - v t x) - ε * nonlocalLogBarrier x - ε * Cφ * (t - t₀)
  have hw1_pos : 0 < w t₁ x₁ := by
    have hεB : ε * B < A := by
      have hB_lt : B / (2 * (B + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      calc
        ε * B = A * (B / (2 * (B + 1))) := by dsimp only [ε]; ring
        _ < A * 1 := mul_lt_mul_of_pos_left hB_lt hA_pos
        _ = A := mul_one A
    have _heq : w t₁ x₁ = A - ε * B := by dsimp only [w, A, B]; ring
    linarith
  have hw_le_M : ∀ t ∈ Icc t₀ T, ∀ x, w t x ≤ M - ε * nonlocalLogBarrier x := fun t ht x ↦ by
    have hexp_le : Real.exp (-lam * (t - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr ht.1))
    have hprod_le : Real.exp (-lam * (t - t₀)) * (u t x - v t x) ≤ M := by
      rcases le_total (u t x - v t x) 0 with hneg | hpos
      · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg).trans hM_pos.le
      · calc
          Real.exp (-lam * (t - t₀)) * (u t x - v t x) ≤ 1 * (u t x - v t x) :=
            mul_le_mul_of_nonneg_right hexp_le hpos
          _ ≤ M := by linarith [hdiff_le t ht x]
    have htail_nn : 0 ≤ ε * Cφ * (t - t₀) :=
      mul_nonneg (mul_nonneg hε_pos.le hCφ_pos.le) (sub_nonneg.mpr ht.1)
    dsimp only [w]; linarith
  obtain ⟨K, _, hK⟩ := exists_ge_nonlocalLogBarrier (M / ε + 1)
  let R : ℝ := max K (|x₁| + 1)
  have hx₁_mem : x₁ ∈ Icc (-R) R := abs_le.mp (by linarith [le_max_right K (|x₁| + 1)])
  have hw_out : ∀ t ∈ Icc t₀ T, ∀ x, x ∉ Icc (-R) R → w t x < 0 := fun t ht x hx ↦ by
    have hRx : R < |x| := by by_contra hle; exact hx (abs_le.mp (not_lt.mp hle))
    have hφx : M / ε + 1 ≤ nonlocalLogBarrier x := hK x ((le_max_left K (|x₁| + 1)).trans hRx.le)
    have hεφ : M + ε ≤ ε * nonlocalLogBarrier x := by
      calc
        M + ε = ε * (M / ε + 1) := by field_simp
        _ ≤ ε * nonlocalLogBarrier x := mul_le_mul_of_nonneg_left hφx hε_pos.le
    linarith [hw_le_M t ht x]
  have hw_cont : ContinuousOn (Function.uncurry w) (Icc t₀ T ×ˢ univ) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-lam * (p.1 - t₀))) := by fun_prop
    have h2 : Continuous (fun p : ℝ × ℝ ↦ ε * nonlocalLogBarrier p.2) :=
      continuous_const.mul (contDiff_nonlocalLogBarrier.continuous.comp continuous_snd)
    have h3 : Continuous (fun p : ℝ × ℝ ↦ ε * Cφ * (p.1 - t₀)) := by fun_prop
    have hfull := ((h1.continuousOn.mul (hu.continuousOn.sub hv.continuousOn)).sub
      h2.continuousOn).sub h3.continuousOn
    have heq : Function.uncurry w = fun p : ℝ × ℝ ↦ Real.exp (-lam * (p.1 - t₀)) *
        (Function.uncurry u p - Function.uncurry v p) -
        ε * nonlocalLogBarrier p.2 - ε * Cφ * (p.1 - t₀) := rfl
    rwa [heq]
  let _S : Set (ℝ × ℝ) := Icc t₀ T ×ˢ Icc (-R) R
  obtain ⟨⟨t_star, x_star⟩, hmem_S, hmax_S⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(t₁, x₁), ht₁, hx₁_mem⟩ (hw_cont.mono fun _ hp ↦ ⟨hp.1, mem_univ _⟩)
  have hmax_all : ∀ t ∈ Icc t₀ T, ∀ x, w t x ≤ w t_star x_star := fun t ht x ↦ by
    by_cases hx : x ∈ Icc (-R) R
    · exact hmax_S (mk_mem_prod ht hx)
    · exact (hw_out t ht x hx).le.trans (hw1_pos.le.trans (hmax_S (mk_mem_prod ht₁ hx₁_mem)))
  have hw_star_pos : 0 < w t_star x_star := hw1_pos.trans_le (hmax_S (mk_mem_prod ht₁ hx₁_mem))
  have ht_star_ne : t_star ≠ t₀ := by
    intro heq
    have h0 : w t_star x_star ≤ 0 := by
      rw [heq]
      dsimp only [w]
      have h1 := sub_nonpos.mpr (hinit x_star)
      have h2 := mul_nonneg hε_pos.le (nonlocalLogBarrier_nonneg x_star)
      simp only [sub_self, mul_zero, Real.exp_zero, one_mul]; linarith
    linarith
  have ht_star_Ioc : t_star ∈ Ioc t₀ T :=
    ⟨lt_of_le_of_ne hmem_S.1.1 ht_star_ne.symm, hmem_S.1.2⟩
  have huv_gt : v t_star x_star < u t_star x_star := by
    have h1 := mul_nonneg hε_pos.le (nonlocalLogBarrier_nonneg x_star)
    have h2 := mul_nonneg (mul_nonneg hε_pos.le hCφ_pos.le) (sub_nonneg.mpr hmem_S.1.1)
    have h3 : 0 < Real.exp (-lam * (t_star - t₀)) * (u t_star x_star - v t_star x_star) := by
      dsimp only [w] at hw_star_pos; linarith
    have h4 : 0 < u t_star x_star - v t_star x_star :=
      (mul_pos_iff.mp h3).elim (fun h ↦ h.2) (fun h ↦ ((Real.exp_pos _).not_ge h.1.le).elim)
    linarith
  let E : ℝ := Real.exp (-lam * (t_star - t₀))
  have hE_pos : 0 < E := Real.exp_pos _
  let du : ℝ := derivWithin (fun τ ↦ u τ x_star) (Icc t₀ T) t_star
  let dv : ℝ := derivWithin (fun τ ↦ v τ x_star) (Icc t₀ T) t_star
  obtain ⟨Lu, hLu_op, hLu_ineq⟩ := (hu.2.2 t_star ht_star_Ioc x_star).2
  obtain ⟨Lv, hLv_op, hLv_ineq⟩ := (hv.2.2 t_star ht_star_Ioc x_star).2
  have hw_time_deriv : HasDerivWithinAt (fun τ ↦ w τ x_star)
      (-lam * E * (u t_star x_star - v t_star x_star) + E * (du - dv) - ε * Cφ)
      (Icc t₀ T) t_star := by
    have hexp_d : HasDerivWithinAt (fun τ ↦ Real.exp (-lam * (τ - t₀))) (-lam * E)
        (Icc t₀ T) t_star := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ -lam * (τ - t₀)) (-lam) t_star := by
        simpa using ((hasDerivAt_id t_star).sub_const t₀).const_mul (-lam)
      have hcomp := (hlin.exp).hasDerivWithinAt (s := Icc t₀ T)
      convert hcomp using 1
      dsimp only [E]; ring
    have huv_d : HasDerivWithinAt (fun τ ↦ u τ x_star - v τ x_star) (du - dv)
        (Icc t₀ T) t_star :=
      (hu.differentiableWithinAt ht_star_Ioc x_star).hasDerivWithinAt.sub
        (hv.differentiableWithinAt ht_star_Ioc x_star).hasDerivWithinAt
    have hdrift_d : HasDerivWithinAt (fun τ : ℝ ↦ ε * Cφ * (τ - t₀)) (ε * Cφ)
        (Icc t₀ T) t_star := by
      simpa using (((hasDerivAt_id t_star).sub_const t₀).const_mul (ε * Cφ)).hasDerivWithinAt
    convert ((hexp_d.mul huv_d).sub (hasDerivWithinAt_const _ _ _)).sub hdrift_d using 1
    dsimp only [E, du, dv]; ring
  have htime_nonneg := nonneg_of_isMaxOn_Icc_of_hasDerivWithinAt ht_star_Ioc.1 ht_star_Ioc.2
    (fun τ hτ ↦ hmax_all τ hτ x_star) hw_time_deriv
  obtain ⟨Lφ, hLφ_op, hLφ_abs⟩ := hφ_op x_star
  have hw_op : HasNonlocalDiffOp J (w t_star) x_star (E * (Lu - Lv) - ε * Lφ) :=
    hasNonlocalDiffOp_comparison_aux hJ hs (hu.continuous_space hmem_S.1)
      (hv.continuous_space hmem_S.1) ⟨Mu, hMu t_star hmem_S.1⟩ ⟨Mv, hMv t_star hmem_S.1⟩
      hLu_op hLv_op hLφ_op
  have hEL_le : E * (Lu - Lv) ≤ ε * Cφ := by
    have h0 := hw_op.nonpos_of_isMax hJ.nonneg (fun y ↦ hmax_all t_star hmem_S.1 y)
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hLφ_abs).2 hε_pos.le
    linarith
  have hdt_bound : du - dv ≤ (Lu - Lv) + L * (u t_star x_star - v t_star x_star) := by
    have hf_bound := hf t_star ht_star_Ioc x_star huv_gt
    dsimp only [du, dv]; linarith
  have hEdt_bound : E * (du - dv) ≤ E * (Lu - Lv) + L * E * (u t_star x_star - v t_star x_star) :=
    (mul_le_mul_of_nonneg_left hdt_bound hE_pos.le).trans_eq (by ring)
  have hpos_term : 0 < E * (u t_star x_star - v t_star x_star) :=
    mul_pos hE_pos (sub_pos.mpr huv_gt)
  dsimp only [lam] at htime_nonneg
  linarith

/-- Whole-space nonlocal parabolic comparison principle on `[t₀, T] × ℝ` for a reaction `f`
that is Lipschitz on a closed interval `[a, b]` containing all values of `u` and `v`. -/
theorem nonlocal_parabolic_comparison_Icc_of_lipschitzOn {s J₀ J₁ R₀ : ℝ} {J f : ℝ → ℝ}
    {t₀ T a b : ℝ} {K : NNReal} {u v : ℝ → ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s)
    (hf : LipschitzOnWith K f (Icc a b))
    (hu : IsNonlocalSubsolutionOn J f t₀ T u)
    (hv : IsNonlocalSupersolutionOn J f t₀ T v)
    (hu_range : ∀ t ∈ Icc t₀ T, ∀ x, u t x ∈ Icc a b)
    (hv_range : ∀ t ∈ Icc t₀ T, ∀ x, v t x ∈ Icc a b)
    (hinit : ∀ x, u t₀ x ≤ v t₀ x) :
    ∀ t ∈ Icc t₀ T, ∀ x, u t x ≤ v t x := by
  refine nonlocal_parabolic_comparison_Icc_of_oneSided hJ hs K.coe_nonneg hu hv ?_ hinit
  intro t ht x hgt
  have hmem_t : t ∈ Icc t₀ T := ⟨ht.1.le, ht.2⟩
  have hle := hf.le_add_mul (hu_range t hmem_t x) (hv_range t hmem_t x)
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)] at hle
  linarith

/-- Whole-space nonlocal parabolic comparison principle on `[t₀, T] × ℝ` for any reaction `f`
that is Lipschitz on every bounded interval. -/
theorem nonlocal_parabolic_comparison_Icc {s J₀ J₁ R₀ : ℝ} {J f : ℝ → ℝ}
    {t₀ T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s)
    (hf : ∀ a b : ℝ, ∃ K : NNReal, LipschitzOnWith K f (Icc a b))
    (hu : IsNonlocalSubsolutionOn J f t₀ T u)
    (hv : IsNonlocalSupersolutionOn J f t₀ T v)
    (hinit : ∀ x, u t₀ x ≤ v t₀ x) :
    ∀ t ∈ Icc t₀ T, ∀ x, u t x ≤ v t x := by
  obtain ⟨Mu, hMu⟩ := hu.bdd
  obtain ⟨Mv, hMv⟩ := hv.bdd
  obtain ⟨K, hK⟩ := hf (-max Mu Mv) (max Mu Mv)
  exact nonlocal_parabolic_comparison_Icc_of_lipschitzOn hJ hs hK hu hv
    (fun t ht x ↦ abs_le.mp ((hMu t ht x).trans (le_max_left Mu Mv)))
    (fun t ht x ↦ abs_le.mp ((hMv t ht x).trans (le_max_right Mu Mv))) hinit

/-- Whole-space nonlocal parabolic comparison principle on `[t₀, ∞) × ℝ` under a one-sided
Lipschitz growth condition on `f`. -/
theorem nonlocal_parabolic_comparison_Ici_of_oneSided {s J₀ J₁ R₀ : ℝ} {J f : ℝ → ℝ}
    {t₀ L : ℝ} {u v : ℝ → ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s) (hL : 0 ≤ L)
    (hu : IsNonlocalSubsolutionIci J f t₀ u)
    (hv : IsNonlocalSupersolutionIci J f t₀ v)
    (hf : ∀ t ∈ Ioi t₀, ∀ x, v t x < u t x → f (u t x) - f (v t x) ≤ L * (u t x - v t x))
    (hinit : ∀ x, u t₀ x ≤ v t₀ x) :
    ∀ t ≥ t₀, ∀ x, u t x ≤ v t x := fun t ht x ↦
  nonlocal_parabolic_comparison_Icc_of_oneSided hJ hs hL
    (hu.isNonlocalSubsolutionOn t) (hv.isNonlocalSupersolutionOn t)
    (fun τ hτ y hgt ↦ hf τ hτ.1 y hgt) hinit t ⟨ht, le_rfl⟩ x

/-- Whole-space nonlocal parabolic comparison principle on `[t₀, ∞) × ℝ` for any reaction `f`
that is Lipschitz on every bounded interval. -/
theorem nonlocal_parabolic_comparison_Ici {s J₀ J₁ R₀ : ℝ} {J f : ℝ → ℝ}
    {t₀ : ℝ} {u v : ℝ → ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s)
    (hf : ∀ a b : ℝ, ∃ K : NNReal, LipschitzOnWith K f (Icc a b))
    (hu : IsNonlocalSubsolutionIci J f t₀ u)
    (hv : IsNonlocalSupersolutionIci J f t₀ v)
    (hinit : ∀ x, u t₀ x ≤ v t₀ x) :
    ∀ t ≥ t₀, ∀ x, u t x ≤ v t x := fun t ht x ↦
  nonlocal_parabolic_comparison_Icc hJ hs hf
    (hu.isNonlocalSubsolutionOn t) (hv.isNonlocalSupersolutionOn t) hinit t ⟨ht, le_rfl⟩ x

/-- Maximum principle invariance of `[0, 1]` on `[t₀, ∞) × ℝ` for classical solutions bounded on
compact time slabs `[t₀, T]`. -/
theorem nonlocal_parabolic_range_Icc {s J₀ J₁ R₀ : ℝ} {J f : ℝ → ℝ}
    {t₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s)
    (hf : ∀ a b : ℝ, ∃ K : NNReal, LipschitzOnWith K f (Icc a b))
    (hf0 : 0 ≤ f 0) (hf1 : f 1 ≤ 0)
    (hu : IsNonlocalSolutionIci J f t₀ u)
    (hinit : ∀ x, u t₀ x ∈ Icc 0 1) :
    ∀ t ≥ t₀, ∀ x, u t x ∈ Icc 0 1 := fun t ht x ↦
  ⟨nonlocal_parabolic_comparison_Ici hJ hs hf (IsNonlocalSubsolutionIci.of_const hf0)
      hu.supersolution (fun y ↦ (hinit y).1) t ht x,
   nonlocal_parabolic_comparison_Ici hJ hs hf hu.subsolution
      (IsNonlocalSupersolutionIci.of_const hf1) (fun y ↦ (hinit y).2) t ht x⟩

/-- Maximum principle invariance of `[0, 1]` on `[t₀, T] × ℝ` for classical solutions. -/
theorem nonlocal_parabolic_range_Icc_on {s J₀ J₁ R₀ : ℝ} {J f : ℝ → ℝ}
    {t₀ T : ℝ} {u : ℝ → ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s)
    (hf : ∀ a b : ℝ, ∃ K : NNReal, LipschitzOnWith K f (Icc a b))
    (hf0 : 0 ≤ f 0) (hf1 : f 1 ≤ 0)
    (hu : IsNonlocalSolutionOn J f t₀ T u)
    (hinit : ∀ x, u t₀ x ∈ Icc 0 1) :
    ∀ t ∈ Icc t₀ T, ∀ x, u t x ∈ Icc 0 1 := fun t ht x ↦
  ⟨nonlocal_parabolic_comparison_Icc hJ hs hf (IsNonlocalSubsolutionOn.of_const hf0)
      hu.supersolution (fun y ↦ (hinit y).1) t ht x,
   nonlocal_parabolic_comparison_Icc hJ hs hf hu.subsolution
      (IsNonlocalSupersolutionOn.of_const hf1) (fun y ↦ (hinit y).2) t ht x⟩

/-- Spatial monotonicity preservation: if `x ↦ u t₀ x` is antitone and `u` is a classical solution
on `[t₀, ∞) × ℝ`, then `x ↦ u t x` remains antitone for every `t ≥ t₀`. -/
theorem nonlocal_parabolic_antitone_space {s J₀ J₁ R₀ : ℝ} {J f : ℝ → ℝ}
    {t₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s)
    (hf : ∀ a b : ℝ, ∃ K : NNReal, LipschitzOnWith K f (Icc a b))
    (hu : IsNonlocalSolutionIci J f t₀ u)
    (hinit : Antitone (u t₀)) :
    ∀ t ≥ t₀, Antitone (u t) := by
  intro t ht x₁ x₂ hx
  have hle := nonlocal_parabolic_comparison_Ici hJ hs hf
    (hu.subsolution.comp_add (x₂ - x₁)) hu.supersolution
    (fun y ↦ hinit (le_add_of_nonneg_right (sub_nonneg.mpr hx))) t ht x₁
  simpa using hle

end ComparisonPrinciple

/-! ### 4. Leading-Edge Superlevel Sets and Propagation Lower Bounds -/

section LevelSets

/-- Leading-edge `lam`-superlevel position `sSup {x : ℝ | lam ≤ u t x}` at time `t`. -/
def leadingLevelSet (u : ℝ → ℝ → ℝ) (lam t : ℝ) : ℝ :=
  sSup {x : ℝ | lam ≤ u t x}

/-- Definitional formula for `leadingLevelSet`. -/
theorem leadingLevelSet_def (u : ℝ → ℝ → ℝ) (lam t : ℝ) :
    leadingLevelSet u lam t = sSup {x : ℝ | lam ≤ u t x} := by rfl

/-- Superlevel-set inclusion `{x | lam ≤ sub t x} ⊆ {x | lam ≤ u t x}` from pointwise comparison
`sub t x ≤ u t x`. -/
theorem superlevelSet_subset_of_le {sub u : ℝ → ℝ → ℝ} {lam t : ℝ}
    (hsub : ∀ x, sub t x ≤ u t x) :
    {x : ℝ | lam ≤ sub t x} ⊆ {x : ℝ | lam ≤ u t x} :=
  fun x hx ↦ hx.trans (hsub x)

/-- Lower bound `X ≤ leadingLevelSet u lam t` from `lam ≤ u t X` and `BddAbove`. -/
theorem le_leadingLevelSet {u : ℝ → ℝ → ℝ} {lam t X : ℝ}
    (hX : lam ≤ u t X) (hbdd : BddAbove {x : ℝ | lam ≤ u t x}) :
    X ≤ leadingLevelSet u lam t := by
  rw [leadingLevelSet_def]
  exact le_csSup hbdd hX

/-- Monotonicity of `leadingLevelSet` under pointwise ordering `sub t x ≤ u t x`. -/
theorem leadingLevelSet_le_leadingLevelSet {sub u : ℝ → ℝ → ℝ} {lam t : ℝ}
    (hsub : ∀ x, sub t x ≤ u t x) (hne : {x : ℝ | lam ≤ sub t x}.Nonempty)
    (hbdd : BddAbove {x : ℝ | lam ≤ u t x}) :
    leadingLevelSet sub lam t ≤ leadingLevelSet u lam t := by
  rw [leadingLevelSet_def, leadingLevelSet_def]
  exact csSup_le_csSup hbdd hne (superlevelSet_subset_of_le hsub)

/-- Subsolution propagation lower bound on the leading-edge superlevel set: if `sub t ≤ u t`,
`lam ≤ sub t X`, and `{x | lam ≤ u t x}` is bounded above, then `X ≤ leadingLevelSet u lam t`. -/
theorem leadingLevelSet_ge_of_subsolution {sub u : ℝ → ℝ → ℝ} {lam t X : ℝ}
    (hsub : ∀ x, sub t x ≤ u t x) (hX : lam ≤ sub t X)
    (hbdd : BddAbove {x : ℝ | lam ≤ u t x}) :
    X ≤ leadingLevelSet u lam t :=
  le_leadingLevelSet (hX.trans (hsub X)) hbdd

/-- Boundedness above of `{x | lam ≤ u t x}` whenever `u t x < lam` eventually as `x → +∞`. -/
theorem bddAbove_superlevel_of_eventually_lt {u : ℝ → ℝ → ℝ} {lam t : ℝ}
    (hlt : ∀ᶠ x in atTop, u t x < lam) :
    BddAbove {x : ℝ | lam ≤ u t x} := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp hlt
  refine ⟨R, fun x hx ↦ ?_⟩
  by_contra hgt
  exact (not_le_of_gt (hR x (lt_of_not_ge hgt).le)) hx

/-- Boundedness above of `{x | lam ≤ u t x}` when `u t` is bounded above near `+∞` and satisfies
`limsup (u t) atTop < lam`. -/
theorem bddAbove_superlevel_of_limsup_lt {u : ℝ → ℝ → ℝ} {lam t : ℝ}
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (u t))
    (hlim : limsup (u t) atTop < lam) :
    BddAbove {x : ℝ | lam ≤ u t x} :=
  bddAbove_superlevel_of_eventually_lt (eventually_lt_of_limsup_lt hlim hbdd)

/-- Subsolution propagation lower bound on `[t₀, T] × ℝ` combining
`nonlocal_parabolic_comparison_Icc` with `leadingLevelSet_ge_of_subsolution`. -/
theorem leadingLevelSet_ge_of_comparison_Icc {s J₀ J₁ R₀ : ℝ} {J f : ℝ → ℝ}
    {t₀ T lam t X : ℝ} {sub u : ℝ → ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s)
    (hf : ∀ a b : ℝ, ∃ K : NNReal, LipschitzOnWith K f (Icc a b))
    (hsub : IsNonlocalSubsolutionOn J f t₀ T sub)
    (hu : IsNonlocalSupersolutionOn J f t₀ T u)
    (hinit : ∀ x, sub t₀ x ≤ u t₀ x)
    (ht : t ∈ Icc t₀ T) (hX : lam ≤ sub t X)
    (hbdd : BddAbove {x : ℝ | lam ≤ u t x}) :
    X ≤ leadingLevelSet u lam t :=
  leadingLevelSet_ge_of_subsolution
    (nonlocal_parabolic_comparison_Icc hJ hs hf hsub hu hinit t ht) hX hbdd

/-- Subsolution propagation lower bound on `[t₀, ∞) × ℝ` combining
`nonlocal_parabolic_comparison_Ici` with `leadingLevelSet_ge_of_subsolution`. -/
theorem leadingLevelSet_ge_of_comparison_Ici {s J₀ J₁ R₀ : ℝ} {J f : ℝ → ℝ}
    {t₀ lam t X : ℝ} {sub u : ℝ → ℝ → ℝ}
    (hJ : IsNonlocalJumpKernel s J₀ J₁ R₀ J) (hs : 0 < s)
    (hf : ∀ a b : ℝ, ∃ K : NNReal, LipschitzOnWith K f (Icc a b))
    (hsub : IsNonlocalSubsolutionIci J f t₀ sub)
    (hu : IsNonlocalSupersolutionIci J f t₀ u)
    (hinit : ∀ x, sub t₀ x ≤ u t₀ x)
    (ht : t₀ ≤ t) (hX : lam ≤ sub t X)
    (hbdd : BddAbove {x : ℝ | lam ≤ u t x}) :
    X ≤ leadingLevelSet u lam t :=
  leadingLevelSet_ge_of_subsolution
    (nonlocal_parabolic_comparison_Ici hJ hs hf hsub hu hinit t ht) hX hbdd

end LevelSets

end PaperLib.NonlocalCombustion
