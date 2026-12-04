module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Truncated Mellin Transforms, Languid Screens, and Distributional Asymptotics

This module develops foundational complex-analytic and distributional definitions used in
explicit-formula Mellin inversion, fractal zeta function theory (Lapidus--van Frankenhuijsen,
Lapidus--Radunović--Žubrinić), and self-similar scaling laws:

1. **Complex half-planes and vertical strips**: `MeasureTheory.halfPlane`,
   `MeasureTheory.openVerticalStrip`, and `MeasureTheory.closedVerticalStrip`, together with
   openness, closedness, and inclusion lemmas.
2. **Doubly-truncated Mellin transforms**: `MeasureTheory.truncatedMellin` on bounded half-open
   intervals `(α, β]`, its identification with `mellin` of an indicator function for `0 ≤ α`,
   linearity, congruence, and interval splitting.
3. **Languid screens and windows**: `MeasureTheory.LanguidScreen`, its contour `curve`,
   closed right-hand `window`, supremum abscissa `supVal`, and constant vertical screen
   `LanguidScreen.constScreen`.
4. **Admissible height sequences and languidity**: `MeasureTheory.IsAdmissibleHeightSeq`,
   horizontal and vertical polynomial-growth bounds `MeasureTheory.SatisfiesLanguidL1` and
   `MeasureTheory.SatisfiesLanguidL2`, `MeasureTheory.IsLanguidOn`,
   `MeasureTheory.IsStronglyLanguid`, `MeasureTheory.IsJointlyLanguid`, and
   `MeasureTheory.IsAdmissibleRemainder`, together with monotonicity in the growth exponent and
   the deduction of languidity on arbitrarily far-left screens from strong languidity.
5. **Scaling equations, iterated primitives, Pochhammer symbols, interval Schwartz spaces, and
   symmetric residue sums**: `MeasureTheory.HasAlphaScalingLaw`,
   `MeasureTheory.HasInducedDecomposition`, `MeasureTheory.iteratedPrim`,
   `MeasureTheory.pochhammerComplex`, `MeasureTheory.IsIntervalSchwartz`,
   `MeasureTheory.rescaleTestFn`, `MeasureTheory.IsDistBigO`, `MeasureTheory.HasSymmetricSum`,
   and `MeasureTheory.HasSymmetricResidueSum`.
6. **Non-vacuity witnesses**: explicit verification on `LanguidScreen.constScreen`,
   `MeasureTheory.standardHeightSeq`, the constant function `1`, the zero test function, and
   compactly supported smooth bump functions (`ContDiffBump`) in `IsIntervalSchwartz`.

## Main declarations

- `MeasureTheory.halfPlane`, `MeasureTheory.openVerticalStrip`,
  `MeasureTheory.closedVerticalStrip`: half-planes and vertical strips in `ℂ`.
- `MeasureTheory.truncatedMellin`: doubly-truncated Mellin transform on `Set.Ioc α β`.
- `MeasureTheory.LanguidScreen`, `MeasureTheory.LanguidScreen.constScreen`: bounded Lipschitz
  screens with associated curves, windows, and supremum abscissae.
- `MeasureTheory.IsAdmissibleHeightSeq`, `MeasureTheory.SatisfiesLanguidL1`,
  `MeasureTheory.SatisfiesLanguidL2`, `MeasureTheory.IsLanguidOn`,
  `MeasureTheory.IsStronglyLanguid`, `MeasureTheory.IsJointlyLanguid`,
  `MeasureTheory.IsAdmissibleRemainder`: languidity conditions for meromorphic Mellin transforms.
- `MeasureTheory.HasAlphaScalingLaw`, `MeasureTheory.HasInducedDecomposition`,
  `MeasureTheory.iteratedPrim`, `MeasureTheory.pochhammerComplex`,
  `MeasureTheory.IsIntervalSchwartz`, `MeasureTheory.rescaleTestFn`,
  `MeasureTheory.IsDistBigO`, `MeasureTheory.HasSymmetricSum`,
  `MeasureTheory.HasSymmetricResidueSum`: scaling laws, primitives, Pochhammer quotients,
  interval test functions, distributional asymptotics, and symmetric residue sums.
-/

public section

namespace MeasureTheory

open Asymptotics Filter Set Topology

/-! ### 1. Complex half-planes and vertical strips -/

/-- The open right half-plane `{s : ℂ | σ < s.re}` to the right of abscissa `σ`. -/
def halfPlane (σ : ℝ) : Set ℂ :=
  {s : ℂ | σ < s.re}

theorem halfPlane_def (σ : ℝ) : halfPlane σ = {s : ℂ | σ < s.re} := by rfl

@[simp]
theorem mem_halfPlane {σ : ℝ} {s : ℂ} : s ∈ halfPlane σ ↔ σ < s.re := by rfl

/-- Every open right half-plane `halfPlane σ` is an open subset of `ℂ`. -/
theorem isOpen_halfPlane (σ : ℝ) : IsOpen (halfPlane σ) :=
  isOpen_lt continuous_const Complex.continuous_re

/-- Right half-planes are antitone in their abscissa: if `σ₂ ≤ σ₁`, then
`halfPlane σ₁ ⊆ halfPlane σ₂`. -/
theorem halfPlane_subset_halfPlane {σ₁ σ₂ : ℝ} (h : σ₂ ≤ σ₁) :
    halfPlane σ₁ ⊆ halfPlane σ₂ :=
  fun _ hs ↦ lt_of_le_of_lt h hs

/-- The open vertical strip `{s : ℂ | a < s.re ∧ s.re < b}` between abscissae `a` and `b`. -/
def openVerticalStrip (a b : ℝ) : Set ℂ :=
  {s : ℂ | a < s.re ∧ s.re < b}

theorem openVerticalStrip_def (a b : ℝ) :
    openVerticalStrip a b = {s : ℂ | a < s.re ∧ s.re < b} := by rfl

@[simp]
theorem mem_openVerticalStrip {a b : ℝ} {s : ℂ} :
    s ∈ openVerticalStrip a b ↔ a < s.re ∧ s.re < b := by rfl

/-- Every open vertical strip `openVerticalStrip a b` is open in `ℂ`. -/
theorem isOpen_openVerticalStrip (a b : ℝ) : IsOpen (openVerticalStrip a b) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

/-- The closed vertical strip `{s : ℂ | a ≤ s.re ∧ s.re ≤ b}` between abscissae `a` and `b`. -/
def closedVerticalStrip (a b : ℝ) : Set ℂ :=
  {s : ℂ | a ≤ s.re ∧ s.re ≤ b}

theorem closedVerticalStrip_def (a b : ℝ) :
    closedVerticalStrip a b = {s : ℂ | a ≤ s.re ∧ s.re ≤ b} := by rfl

@[simp]
theorem mem_closedVerticalStrip {a b : ℝ} {s : ℂ} :
    s ∈ closedVerticalStrip a b ↔ a ≤ s.re ∧ s.re ≤ b := by rfl

/-- Every closed vertical strip `closedVerticalStrip a b` is closed in `ℂ`. -/
theorem isClosed_closedVerticalStrip (a b : ℝ) : IsClosed (closedVerticalStrip a b) :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le Complex.continuous_re continuous_const)

/-- An open vertical strip is contained in its right half-plane `halfPlane a`. -/
theorem openVerticalStrip_subset_halfPlane (a b : ℝ) :
    openVerticalStrip a b ⊆ halfPlane a :=
  fun _ hs ↦ hs.1

/-- An open vertical strip is contained in the corresponding closed vertical strip. -/
theorem openVerticalStrip_subset_closedVerticalStrip (a b : ℝ) :
    openVerticalStrip a b ⊆ closedVerticalStrip a b :=
  fun _ hs ↦ ⟨le_of_lt hs.1, le_of_lt hs.2⟩

/-! ### 2. Doubly-truncated Mellin transforms -/

section TruncatedMellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The doubly-truncated Mellin transform of `f : ℝ → E` over the half-open interval `(α, β]`,
defined by `∫ t in Set.Ioc α β, (t : ℂ) ^ (s - 1) • f t`. -/
noncomputable def truncatedMellin (α β : ℝ) (f : ℝ → E) (s : ℂ) : E :=
  ∫ t in Set.Ioc α β, (t : ℂ) ^ (s - 1) • f t

theorem truncatedMellin_def (α β : ℝ) (f : ℝ → E) :
    truncatedMellin α β f = fun s ↦ ∫ t in Set.Ioc α β, (t : ℂ) ^ (s - 1) • f t := by rfl

theorem truncatedMellin_apply (α β : ℝ) (f : ℝ → E) (s : ℂ) :
    truncatedMellin α β f s = ∫ t in Set.Ioc α β, (t : ℂ) ^ (s - 1) • f t := by rfl

/-- When `0 ≤ α`, the doubly-truncated Mellin transform over `(α, β]` agrees with the Mellin
transform of the indicator function `(Set.Ioc α β).indicator f`. -/
theorem truncatedMellin_eq_mellin_indicator {α : ℝ} (hα : 0 ≤ α) (β : ℝ) (f : ℝ → E) (s : ℂ) :
    truncatedMellin α β f s = mellin ((Set.Ioc α β).indicator f) s := by
  have hsub : Set.Ioc α β ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ lt_of_le_of_lt hα ht.1
  rw [truncatedMellin_apply, mellin]
  have hind :
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • (Set.Ioc α β).indicator f t) =
        (Set.Ioc α β).indicator (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • f t) := by
    ext t
    by_cases ht : t ∈ Set.Ioc α β
    · simp [Set.indicator_of_mem ht]
    · simp [Set.indicator_of_notMem ht]
  rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr hsub]

/-- The doubly-truncated Mellin transform of the zero function vanishes identically. -/
@[simp]
theorem truncatedMellin_zero (α β : ℝ) (s : ℂ) :
    truncatedMellin α β (fun _ : ℝ ↦ (0 : E)) s = 0 := by
  simp [truncatedMellin_apply]

/-- The doubly-truncated Mellin transform over an empty interval `(α, β]` with `β ≤ α` vanishes. -/
theorem truncatedMellin_eq_zero_of_le {α β : ℝ} (h : β ≤ α) (f : ℝ → E) (s : ℂ) :
    truncatedMellin α β f s = 0 := by
  rw [truncatedMellin_apply, Set.Ioc_eq_empty_of_le h, MeasureTheory.setIntegral_empty]

/-- If `f` and `g` agree on `Set.Ioc α β`, then their doubly-truncated Mellin transforms agree. -/
theorem truncatedMellin_congr_Ioc {α β : ℝ} {f g : ℝ → E}
    (h : ∀ t ∈ Set.Ioc α β, f t = g t) (s : ℂ) :
    truncatedMellin α β f s = truncatedMellin α β g s := by
  rw [truncatedMellin_apply, truncatedMellin_apply]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [h t ht]

/-- Additivity of the doubly-truncated Mellin transform under integrability of both summands. -/
theorem truncatedMellin_add {α β : ℝ} {f g : ℝ → E} {s : ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • f t) (Set.Ioc α β))
    (hg : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • g t) (Set.Ioc α β)) :
    truncatedMellin α β (fun t ↦ f t + g t) s =
      truncatedMellin α β f s + truncatedMellin α β g s := by
  simp only [truncatedMellin_apply, smul_add]
  exact MeasureTheory.integral_add hf hg

/-- Complex scalar homogeneity of the doubly-truncated Mellin transform. -/
theorem truncatedMellin_const_smul (α β : ℝ) (c : ℂ) (f : ℝ → E) (s : ℂ) :
    truncatedMellin α β (fun t ↦ c • f t) s = c • truncatedMellin α β f s := by
  simp only [truncatedMellin_apply, smul_comm _ c]
  exact MeasureTheory.integral_smul c _

/-- Domain additivity of the doubly-truncated Mellin transform across an intermediate point
`α ≤ γ ≤ β`. -/
theorem truncatedMellin_split {α β γ : ℝ} (hαγ : α ≤ γ) (hγβ : γ ≤ β) {f : ℝ → E} {s : ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • f t) (Set.Ioc α β)) :
    truncatedMellin α β f s = truncatedMellin α γ f s + truncatedMellin γ β f s := by
  have hunion : Set.Ioc α γ ∪ Set.Ioc γ β = Set.Ioc α β := Set.Ioc_union_Ioc_eq_Ioc hαγ hγβ
  have hdisj : Disjoint (Set.Ioc α γ) (Set.Ioc γ β) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hf₁ : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • f t) (Set.Ioc α γ) :=
    hf.mono_set (Set.Ioc_subset_Ioc_right hγβ)
  have hf₂ : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • f t) (Set.Ioc γ β) :=
    hf.mono_set (Set.Ioc_subset_Ioc_left hαγ)
  rw [truncatedMellin_apply, truncatedMellin_apply, truncatedMellin_apply, ← hunion]
  exact MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hf₁ hf₂

end TruncatedMellin

/-! ### 3. Languid screens and windows -/

/-- A bounded, globally Lipschitz contour function `τ ↦ S(τ)` parameterizing a vertical-like
screen `{S(τ) + i τ | τ ∈ ℝ}` in `ℂ`. -/
structure LanguidScreen where
  /-- The horizontal coordinate `S(τ)` as a function of the vertical height `τ ∈ ℝ`. -/
  toFun : ℝ → ℝ
  /-- Global boundedness of the screen abscissa. -/
  bounded : ∃ M : ℝ, ∀ τ : ℝ, |toFun τ| ≤ M
  /-- Global Lipschitz regularity of the screen profile. -/
  lipschitz : ∃ L : NNReal, LipschitzWith L toFun

namespace LanguidScreen

/-- The underlying profile function of a languid screen is continuous. -/
theorem continuous (S : LanguidScreen) : Continuous S.toFun := by
  rcases S.lipschitz with ⟨L, hL⟩
  exact hL.continuous

/-- The range of a languid screen profile is bounded above. -/
theorem bddAbove (S : LanguidScreen) : BddAbove (Set.range S.toFun) := by
  rcases S.bounded with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨τ, rfl⟩
  exact (le_abs_self _).trans (hM τ)

/-- The range of a languid screen profile is bounded below. -/
theorem bddBelow (S : LanguidScreen) : BddBelow (Set.range S.toFun) := by
  rcases S.bounded with ⟨M, hM⟩
  refine ⟨-M, ?_⟩
  rintro _ ⟨τ, rfl⟩
  exact neg_le_of_abs_le (hM τ)

/-- The curve `{s : ℂ | s.re = S.toFun s.im}` traced out by a languid screen `S`. -/
def curve (S : LanguidScreen) : Set ℂ :=
  {s : ℂ | s.re = S.toFun s.im}

theorem curve_def (S : LanguidScreen) : S.curve = {s : ℂ | s.re = S.toFun s.im} := by rfl

@[simp]
theorem mem_curve {S : LanguidScreen} {s : ℂ} : s ∈ S.curve ↔ s.re = S.toFun s.im := by rfl

/-- The curve of a languid screen is closed in `ℂ`. -/
theorem isClosed_curve (S : LanguidScreen) : IsClosed S.curve :=
  isClosed_eq Complex.continuous_re (S.continuous.comp Complex.continuous_im)

/-- The closed window `{s : ℂ | S.toFun s.im ≤ s.re}` lying to the right of a languid screen. -/
def window (S : LanguidScreen) : Set ℂ :=
  {s : ℂ | S.toFun s.im ≤ s.re}

theorem window_def (S : LanguidScreen) : S.window = {s : ℂ | S.toFun s.im ≤ s.re} := by rfl

@[simp]
theorem mem_window {S : LanguidScreen} {s : ℂ} : s ∈ S.window ↔ S.toFun s.im ≤ s.re := by rfl

/-- The window of a languid screen is closed in `ℂ`. -/
theorem isClosed_window (S : LanguidScreen) : IsClosed S.window :=
  isClosed_le (S.continuous.comp Complex.continuous_im) Complex.continuous_re

/-- The curve of a languid screen is contained in its window. -/
theorem curve_subset_window (S : LanguidScreen) : S.curve ⊆ S.window :=
  fun _ hs ↦ le_of_eq hs.symm

/-- The supremum abscissa `⨆ τ : ℝ, S.toFun τ` of a languid screen `S`. -/
noncomputable def supVal (S : LanguidScreen) : ℝ :=
  ⨆ τ : ℝ, S.toFun τ

theorem supVal_def (S : LanguidScreen) : S.supVal = ⨆ τ : ℝ, S.toFun τ := by rfl

/-- Every value `S.toFun τ` is bounded above by `S.supVal`. -/
theorem le_supVal (S : LanguidScreen) (τ : ℝ) : S.toFun τ ≤ S.supVal :=
  le_ciSup S.bddAbove τ

/-- Every right half-plane `halfPlane σ` with `S.supVal ≤ σ` lies inside `S.window`. -/
theorem halfPlane_subset_window (S : LanguidScreen) {σ : ℝ} (hσ : S.supVal ≤ σ) :
    halfPlane σ ⊆ S.window :=
  fun s hs ↦ ((S.le_supVal s.im).trans hσ).trans (le_of_lt hs)

/-- The vertical languid screen at constant real abscissa `σ`. -/
def constScreen (σ : ℝ) : LanguidScreen where
  toFun := fun _ ↦ σ
  bounded := ⟨|σ|, fun _ ↦ le_rfl⟩
  lipschitz := ⟨0, LipschitzWith.const σ⟩

@[simp]
theorem constScreen_toFun (σ τ : ℝ) : (constScreen σ).toFun τ = σ := by rfl

@[simp]
theorem constScreen_supVal (σ : ℝ) : (constScreen σ).supVal = σ := by
  simp [supVal_def]

/-- The window of `constScreen σ` is the closed right half-plane `{s : ℂ | σ ≤ s.re}`. -/
theorem constScreen_window (σ : ℝ) : (constScreen σ).window = {s : ℂ | σ ≤ s.re} := by rfl

/-- The curve of `constScreen σ` is the vertical line `{s : ℂ | s.re = σ}`. -/
theorem constScreen_curve (σ : ℝ) : (constScreen σ).curve = {s : ℂ | s.re = σ} := by rfl

end LanguidScreen

/-! ### 4. Admissible height sequences and languidity predicates -/

/-- A doubly-infinite sequence `τ : ℤ → ℝ` is an admissible height sequence if `τ(n) → +∞` and
`τ(-n) → -∞` as `n → ∞` in `ℕ`, with `τ(-n) < 0 < τ(n)` for every `n > 0`. -/
def IsAdmissibleHeightSeq (τ : ℤ → ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ τ n) atTop atTop ∧
  Tendsto (fun n : ℕ ↦ τ (-(n : ℤ))) atTop atBot ∧
  ∀ n : ℕ, 0 < n → τ (-(n : ℤ)) < 0 ∧ 0 < τ n

theorem isAdmissibleHeightSeq_iff (τ : ℤ → ℝ) :
    IsAdmissibleHeightSeq τ ↔
      Tendsto (fun n : ℕ ↦ τ n) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ τ (-(n : ℤ))) atTop atBot ∧
      ∀ n : ℕ, 0 < n → τ (-(n : ℤ)) < 0 ∧ 0 < τ n := Iff.rfl

/-- Horizontal polynomial-growth condition **L1** for `f` along screen `S`, exponent `κ`,
abscissa `D`, and admissible height sequence `τ`. -/
def SatisfiesLanguidL1 (f : ℂ → ℂ) (S : LanguidScreen) (κ D : ℝ) (τ : ℤ → ℝ) : Prop :=
  IsAdmissibleHeightSeq τ ∧
  ∃ C > 0, ∃ β > D, ∀ n : ℤ, ∀ σ : ℝ, S.toFun (τ n) ≤ σ → σ ≤ β →
    ‖f ((σ : ℂ) + (τ n : ℂ) * Complex.I)‖ ≤ C * (|τ n| + 1) ^ κ

theorem satisfiesLanguidL1_iff (f : ℂ → ℂ) (S : LanguidScreen) (κ D : ℝ) (τ : ℤ → ℝ) :
    SatisfiesLanguidL1 f S κ D τ ↔
      IsAdmissibleHeightSeq τ ∧
      ∃ C > 0, ∃ β > D, ∀ n : ℤ, ∀ σ : ℝ, S.toFun (τ n) ≤ σ → σ ≤ β →
        ‖f ((σ : ℂ) + (τ n : ℂ) * Complex.I)‖ ≤ C * (|τ n| + 1) ^ κ := Iff.rfl

/-- Vertical polynomial-growth condition **L2** for `f` along screen `S` with exponent `κ`. -/
def SatisfiesLanguidL2 (f : ℂ → ℂ) (S : LanguidScreen) (κ : ℝ) : Prop :=
  ∃ C > 0, ∀ τ : ℝ, 1 ≤ |τ| →
    ‖f ((S.toFun τ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * |τ| ^ κ

theorem satisfiesLanguidL2_iff (f : ℂ → ℂ) (S : LanguidScreen) (κ : ℝ) :
    SatisfiesLanguidL2 f S κ ↔
      ∃ C > 0, ∀ τ : ℝ, 1 ≤ |τ| →
        ‖f ((S.toFun τ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * |τ| ^ κ := Iff.rfl

/-- A function `f : ℂ → ℂ` is languid of exponent `κ` on screen `S` relative to abscissa `D`
if it is holomorphic on `halfPlane D`, meromorphic on an open neighborhood of `S.window`, and
satisfies both **L1** (for some admissible height sequence) and **L2**. -/
def IsLanguidOn (f : ℂ → ℂ) (S : LanguidScreen) (κ D : ℝ) : Prop :=
  DifferentiableOn ℂ f (halfPlane D) ∧
  (∃ U : Set ℂ, IsOpen U ∧ S.window ⊆ U ∧ MeromorphicOn f U) ∧
  (∃ τ : ℤ → ℝ, SatisfiesLanguidL1 f S κ D τ) ∧
  SatisfiesLanguidL2 f S κ

theorem isLanguidOn_iff (f : ℂ → ℂ) (S : LanguidScreen) (κ D : ℝ) :
    IsLanguidOn f S κ D ↔
      DifferentiableOn ℂ f (halfPlane D) ∧
      (∃ U : Set ℂ, IsOpen U ∧ S.window ⊆ U ∧ MeromorphicOn f U) ∧
      (∃ τ : ℤ → ℝ, SatisfiesLanguidL1 f S κ D τ) ∧
      SatisfiesLanguidL2 f S κ := Iff.rfl

/-- A function `f : ℂ → ℂ` is strongly languid of exponent `κ` relative to abscissa `D` if it is
holomorphic on `halfPlane D`, meromorphic on `ℂ`, and admits a uniformly Lipschitz sequence of
screens receding to `-∞` along which **L1** holds and **L2** holds with exponential-in-abscissa
control. -/
def IsStronglyLanguid (f : ℂ → ℂ) (κ D : ℝ) : Prop :=
  DifferentiableOn ℂ f (halfPlane D) ∧
  MeromorphicOn f Set.univ ∧
  ∃ S : ℕ → LanguidScreen,
    (∃ L : NNReal, ∀ m, LipschitzWith L (S m).toFun) ∧
    Tendsto (fun m ↦ (S m).supVal) atTop atBot ∧
    (∀ m, ∃ τ : ℤ → ℝ, SatisfiesLanguidL1 f (S m) κ D τ) ∧
    (∃ C > 0, ∃ B > 0, ∀ m : ℕ, ∀ τ : ℝ,
      ‖f (((S m).toFun τ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
        C * B ^ |(S m).toFun τ| * (|τ| + 1) ^ κ)

theorem isStronglyLanguid_iff (f : ℂ → ℂ) (κ D : ℝ) :
    IsStronglyLanguid f κ D ↔
      DifferentiableOn ℂ f (halfPlane D) ∧
      MeromorphicOn f Set.univ ∧
      ∃ S : ℕ → LanguidScreen,
        (∃ L : NNReal, ∀ m, LipschitzWith L (S m).toFun) ∧
        Tendsto (fun m ↦ (S m).supVal) atTop atBot ∧
        (∀ m, ∃ τ : ℤ → ℝ, SatisfiesLanguidL1 f (S m) κ D τ) ∧
        (∃ C > 0, ∃ B > 0, ∀ m : ℕ, ∀ τ : ℝ,
          ‖f (((S m).toFun τ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤
            C * B ^ |(S m).toFun τ| * (|τ| + 1) ^ κ) := Iff.rfl

/-- Two functions `f, g : ℂ → ℂ` are jointly languid on screen `S` with exponent `κ` and
abscissae `σ₀, D` if `S` lies strictly to the right of `σ₀`, `f` is holomorphic on `halfPlane D`
and meromorphic near `S.window`, `g` is holomorphic on `halfPlane σ₀`, both satisfy **L1** along
a common admissible height sequence, and both satisfy **L2** on `S`. -/
def IsJointlyLanguid (f g : ℂ → ℂ) (S : LanguidScreen) (κ σ₀ D : ℝ) : Prop :=
  (∀ τ : ℝ, σ₀ < S.toFun τ) ∧
  DifferentiableOn ℂ f (halfPlane D) ∧
  DifferentiableOn ℂ g (halfPlane σ₀) ∧
  (∃ U : Set ℂ, IsOpen U ∧ S.window ⊆ U ∧ MeromorphicOn f U) ∧
  (∃ τ : ℤ → ℝ, SatisfiesLanguidL1 f S κ D τ ∧ SatisfiesLanguidL1 g S κ D τ) ∧
  SatisfiesLanguidL2 f S κ ∧
  SatisfiesLanguidL2 g S κ

theorem isJointlyLanguid_iff (f g : ℂ → ℂ) (S : LanguidScreen) (κ σ₀ D : ℝ) :
    IsJointlyLanguid f g S κ σ₀ D ↔
      (∀ τ : ℝ, σ₀ < S.toFun τ) ∧
      DifferentiableOn ℂ f (halfPlane D) ∧
      DifferentiableOn ℂ g (halfPlane σ₀) ∧
      (∃ U : Set ℂ, IsOpen U ∧ S.window ⊆ U ∧ MeromorphicOn f U) ∧
      (∃ τ : ℤ → ℝ, SatisfiesLanguidL1 f S κ D τ ∧ SatisfiesLanguidL1 g S κ D τ) ∧
      SatisfiesLanguidL2 f S κ ∧
      SatisfiesLanguidL2 g S κ := Iff.rfl

/-- A remainder function `R : ℝ → ℂ` is admissible relative to `zetaL`, cutoff `δ`, abscissae
`σ₀, D`, and screen `S` if `zetaL` and `truncatedMellin 0 δ R` are jointly languid of exponent
`0` on `S`. -/
def IsAdmissibleRemainder (zetaL : ℂ → ℂ) (R : ℝ → ℂ) (δ σ₀ D : ℝ) (S : LanguidScreen) : Prop :=
  IsJointlyLanguid zetaL (truncatedMellin 0 δ R) S 0 σ₀ D

theorem isAdmissibleRemainder_iff (zetaL : ℂ → ℂ) (R : ℝ → ℂ) (δ σ₀ D : ℝ) (S : LanguidScreen) :
    IsAdmissibleRemainder zetaL R δ σ₀ D S ↔
      IsJointlyLanguid zetaL (truncatedMellin 0 δ R) S 0 σ₀ D := Iff.rfl

/-- Condition **L1** is monotone in the growth exponent `κ`. -/
theorem SatisfiesLanguidL1.mono_exponent {f : ℂ → ℂ} {S : LanguidScreen} {κ₁ κ₂ D : ℝ}
    {τ : ℤ → ℝ} (h : SatisfiesLanguidL1 f S κ₁ D τ) (hκ : κ₁ ≤ κ₂) :
    SatisfiesLanguidL1 f S κ₂ D τ := by
  rcases h with ⟨hτ, C, hC, β, hβ, hbound⟩
  refine ⟨hτ, C, hC, β, hβ, fun n σ hσ₁ hσ₂ ↦ (hbound n σ hσ₁ hσ₂).trans ?_⟩
  have h1 : (1 : ℝ) ≤ |τ n| + 1 := by linarith [abs_nonneg (τ n)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hκ) (le_of_lt hC)

/-- Condition **L2** is monotone in the growth exponent `κ`. -/
theorem SatisfiesLanguidL2.mono_exponent {f : ℂ → ℂ} {S : LanguidScreen} {κ₁ κ₂ : ℝ}
    (h : SatisfiesLanguidL2 f S κ₁) (hκ : κ₁ ≤ κ₂) :
    SatisfiesLanguidL2 f S κ₂ := by
  rcases h with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun τ hτ ↦ (hbound τ hτ).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hτ hκ) (le_of_lt hC)

/-- Languidity on a screen is monotone in the growth exponent `κ`. -/
theorem IsLanguidOn.mono_exponent {f : ℂ → ℂ} {S : LanguidScreen} {κ₁ κ₂ D : ℝ}
    (h : IsLanguidOn f S κ₁ D) (hκ : κ₁ ≤ κ₂) :
    IsLanguidOn f S κ₂ D := by
  rcases h with ⟨hdiff, hmero, ⟨τ, hL1⟩, hL2⟩
  exact ⟨hdiff, hmero, ⟨τ, hL1.mono_exponent hκ⟩, hL2.mono_exponent hκ⟩

/-- The first component of a jointly languid pair is languid on the shared screen. -/
theorem IsJointlyLanguid.isLanguidOn_left {f g : ℂ → ℂ} {S : LanguidScreen} {κ σ₀ D : ℝ}
    (h : IsJointlyLanguid f g S κ σ₀ D) :
    IsLanguidOn f S κ D := by
  rcases h with ⟨_, hdiff, _, hmero, ⟨τ, hL1, _⟩, hL2, _⟩
  exact ⟨hdiff, hmero, ⟨τ, hL1⟩, hL2⟩

private lemma rpow_le_max_one_rpow {B x K : ℝ} (hB : 0 < B) (hx₀ : 0 ≤ x) (hxK : x ≤ K) :
    B ^ x ≤ max 1 (B ^ K) := by
  rcases le_or_gt 1 B with h1 | h1
  · exact (Real.rpow_le_rpow_of_exponent_le h1 hxK).trans (le_max_right _ _)
  · have hle : B ^ x ≤ B ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hB (le_of_lt h1) hx₀
    rw [Real.rpow_zero] at hle
    exact hle.trans (le_max_left _ _)

private lemma add_one_rpow_le_const_mul_rpow {t κ : ℝ} (ht : 1 ≤ t) :
    (t + 1) ^ κ ≤ max 1 ((2 : ℝ) ^ κ) * t ^ κ := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rcases le_or_gt 0 κ with hκ | hκ
  · have hstep : (t + 1) ^ κ ≤ (2 * t) ^ κ :=
      Real.rpow_le_rpow (by linarith) (by linarith) hκ
    rw [Real.mul_rpow (by norm_num) (le_of_lt ht0)] at hstep
    exact hstep.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (le_of_lt ht0) _))
  · have hstep : (t + 1) ^ κ ≤ t ^ κ :=
      Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (le_of_lt hκ)
    calc (t + 1) ^ κ ≤ 1 * t ^ κ := by simpa using hstep
      _ ≤ max 1 ((2 : ℝ) ^ κ) * t ^ κ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt ht0) _)

/-- A strongly languid function is languid on screens whose supremum abscissa lies below any
prescribed threshold `M`. -/
theorem IsStronglyLanguid.exists_isLanguidOn {f : ℂ → ℂ} {κ D : ℝ}
    (h : IsStronglyLanguid f κ D) (M : ℝ) :
    ∃ S : LanguidScreen, S.supVal ≤ M ∧ IsLanguidOn f S κ D := by
  rcases h with ⟨hdiff, hmero, S, _, hsup, hL1, C, hC, B, hB, hL2⟩
  have hev : ∀ᶠ m in atTop, (S m).supVal ≤ M :=
    (tendsto_atBot.mp hsup) M
  rcases hev.exists with ⟨m, hm⟩
  refine ⟨S m, hm, hdiff, ⟨Set.univ, isOpen_univ, subset_univ _, hmero⟩, hL1 m, ?_⟩
  rcases (S m).bounded with ⟨K, hK⟩
  refine ⟨C * max 1 (B ^ K) * max 1 ((2 : ℝ) ^ κ), ?_, fun τ hτ ↦ ?_⟩
  · positivity
  · have hBbound : B ^ |(S m).toFun τ| ≤ max 1 (B ^ K) :=
      rpow_le_max_one_rpow hB (abs_nonneg _) (hK τ)
    have hτbound : (|τ| + 1) ^ κ ≤ max 1 ((2 : ℝ) ^ κ) * |τ| ^ κ :=
      add_one_rpow_le_const_mul_rpow hτ
    have hpow_nonneg : 0 ≤ (|τ| + 1) ^ κ :=
      Real.rpow_nonneg (by linarith [abs_nonneg τ]) _
    calc ‖f (((S m).toFun τ : ℂ) + (τ : ℂ) * Complex.I)‖
        ≤ C * B ^ |(S m).toFun τ| * (|τ| + 1) ^ κ := hL2 m τ
      _ ≤ C * max 1 (B ^ K) * (|τ| + 1) ^ κ := by
        gcongr
      _ ≤ C * max 1 (B ^ K) * (max 1 ((2 : ℝ) ^ κ) * |τ| ^ κ) := by
        gcongr
      _ = C * max 1 (B ^ K) * max 1 ((2 : ℝ) ^ κ) * |τ| ^ κ := by ring

/-! ### 5. Scaling laws, iterated primitives, Pochhammer, interval Schwartz, and symmetric sums -/

/-- A function family `f : X → ℝ → ℝ` satisfies an `α`-scaling law under `scaleAct` if
`f (scaleAct lam A) t = f A (t / lam ^ α)` for all `lam > 0` and `t > 0`. -/
def HasAlphaScalingLaw {X : Type*} (scaleAct : ℝ → X → X) (f : X → ℝ → ℝ) (α : ℝ) : Prop :=
  ∀ (A : X) (lam t : ℝ), 0 < lam → 0 < t → f (scaleAct lam A) t = f A (t / lam ^ α)

theorem hasAlphaScalingLaw_iff {X : Type*} (scaleAct : ℝ → X → X) (f : X → ℝ → ℝ) (α : ℝ) :
    HasAlphaScalingLaw scaleAct f α ↔
      ∀ (A : X) (lam t : ℝ), 0 < lam → 0 < t → f (scaleAct lam A) t = f A (t / lam ^ α) := Iff.rfl

/-- An induced finite decomposition `f A t = (∑ i, f (act i A) t) + R t` valid on `I ⊆ ℝ`. -/
def HasInducedDecomposition {ι X G : Type*} [Fintype ι] [AddCommMonoid G]
    (act : ι → X → X) (f : X → ℝ → G) (A : X) (R : ℝ → G) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, f A t = (∑ i : ι, f (act i A) t) + R t

theorem hasInducedDecomposition_iff {ι X G : Type*} [Fintype ι] [AddCommMonoid G]
    (act : ι → X → X) (f : X → ℝ → G) (A : X) (R : ℝ → G) (I : Set ℝ) :
    HasInducedDecomposition act f A R I ↔
      ∀ t ∈ I, f A t = (∑ i : ι, f (act i A) t) + R t := Iff.rfl

/-- The `k`-th iterated primitive of `f : ℝ → ℝ` anchored at `0`, defined recursively by
`iteratedPrim f 0 = f` and `iteratedPrim f (k + 1) t = ∫ τ in 0..t, iteratedPrim f k τ`. -/
noncomputable def iteratedPrim (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => f t
  | k + 1, t => ∫ τ in (0 : ℝ)..t, iteratedPrim f k τ

@[simp]
theorem iteratedPrim_zero (f : ℝ → ℝ) (t : ℝ) : iteratedPrim f 0 t = f t := by rfl

@[simp]
theorem iteratedPrim_succ (f : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    iteratedPrim f (k + 1) t = ∫ τ in (0 : ℝ)..t, iteratedPrim f k τ := by rfl

/-- Every positive-order iterated primitive anchored at `0` vanishes at `0`. -/
theorem iteratedPrim_succ_zero (f : ℝ → ℝ) (k : ℕ) : iteratedPrim f (k + 1) 0 = 0 := by
  simp [iteratedPrim_succ]

/-- Every iterated primitive of the zero function vanishes identically. -/
@[simp]
theorem iteratedPrim_zero_fun (k : ℕ) (t : ℝ) :
    iteratedPrim (fun _ : ℝ ↦ (0 : ℝ)) k t = 0 := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp [iteratedPrim_succ, ih]

/-- If `iteratedPrim f k` is continuous, then `iteratedPrim f (k + 1)` has derivative
`iteratedPrim f k t` at every `t ∈ ℝ`. -/
theorem hasDerivAt_iteratedPrim_succ {f : ℝ → ℝ} {k : ℕ}
    (hc : Continuous (iteratedPrim f k)) (t : ℝ) :
    HasDerivAt (iteratedPrim f (k + 1)) (iteratedPrim f k t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

/-- The complex rising factorial (Pochhammer symbol) `Γ(z + w) / Γ(z)`. -/
noncomputable def pochhammerComplex (z w : ℂ) : ℂ :=
  Complex.Gamma (z + w) / Complex.Gamma z

theorem pochhammerComplex_def :
    pochhammerComplex = fun z w : ℂ ↦ Complex.Gamma (z + w) / Complex.Gamma z := by rfl

theorem pochhammerComplex_apply (z w : ℂ) :
    pochhammerComplex z w = Complex.Gamma (z + w) / Complex.Gamma z := by rfl

/-- At `w = 0`, the complex Pochhammer symbol equals `1` whenever `Γ(z) ≠ 0`. -/
theorem pochhammerComplex_zero {z : ℂ} (hz : Complex.Gamma z ≠ 0) :
    pochhammerComplex z 0 = 1 := by
  rw [pochhammerComplex_apply, add_zero, div_self hz]

/-- Natural-number step recurrence for the complex Pochhammer symbol:
`(z)_{n+1} = (z + n) (z)_n` whenever `z + n ≠ 0`. -/
theorem pochhammerComplex_nat_succ {z : ℂ} (n : ℕ) (h : z + (n : ℂ) ≠ 0) :
    pochhammerComplex z ((n + 1 : ℕ) : ℂ) = (z + (n : ℂ)) * pochhammerComplex z (n : ℂ) := by
  rw [pochhammerComplex_apply, pochhammerComplex_apply]
  have harg : z + ((n + 1 : ℕ) : ℂ) = (z + (n : ℂ)) + 1 := by push_cast; ring
  rw [harg, Complex.Gamma_add_one _ h, mul_div_assoc]

/-- At `w = 1`, the complex Pochhammer symbol equals `z` whenever `z ≠ 0` and `Γ(z) ≠ 0`. -/
theorem pochhammerComplex_one {z : ℂ} (hz : z ≠ 0) (hΓ : Complex.Gamma z ≠ 0) :
    pochhammerComplex z 1 = z := by
  have h := pochhammerComplex_nat_succ (z := z) 0 (by simpa using hz)
  simpa [pochhammerComplex_zero hΓ] using h

/-- A test function `ψ : ℝ → ℝ` belongs to the interval Schwartz space on `(0, δ)` if it is
smooth (`C^∞`) on `Set.Ioo 0 δ` and every derivative `iteratedDeriv q ψ` decays faster than any
power of `t` as `t → 0⁺` and faster than any power of `t - δ` as `t → δ⁻`. -/
def IsIntervalSchwartz (δ : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ (Set.Ioo 0 δ) ∧
  (∀ (m : ℤ) (q : ℕ),
    Tendsto (fun t : ℝ ↦ t ^ m * iteratedDeriv q ψ t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
  (∀ (m : ℤ) (q : ℕ),
    Tendsto (fun t : ℝ ↦ (t - δ) ^ m * iteratedDeriv q ψ t)
      (nhdsWithin δ (Set.Iio δ)) (nhds 0))

theorem isIntervalSchwartz_iff (δ : ℝ) (ψ : ℝ → ℝ) :
    IsIntervalSchwartz δ ψ ↔
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ (Set.Ioo 0 δ) ∧
      (∀ (m : ℤ) (q : ℕ),
        Tendsto (fun t : ℝ ↦ t ^ m * iteratedDeriv q ψ t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
      (∀ (m : ℤ) (q : ℕ),
        Tendsto (fun t : ℝ ↦ (t - δ) ^ m * iteratedDeriv q ψ t)
          (nhdsWithin δ (Set.Iio δ)) (nhds 0)) := Iff.rfl

/-- Every `C^∞` function compactly supported inside `(0, δ)` belongs to `IsIntervalSchwartz δ`. -/
theorem isIntervalSchwartz_of_contDiff_of_tsupport_subset {δ : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hsupp : tsupport ψ ⊆ Set.Ioo 0 δ) :
    IsIntervalSchwartz δ ψ := by
  refine ⟨hψ.contDiffOn, ?_, ?_⟩
  · intro m q
    have h0_notMem : (0 : ℝ) ∉ tsupport ψ := fun h ↦ by
      have := hsupp h
      simp at this
    have hev0 : ψ =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [(isOpen_compl_iff.mpr isClosed_closure).mem_nhds h0_notMem] with t ht
      exact Function.notMem_support.mp fun hs ↦ ht (subset_tsupport ψ hs)
    have hderiv0 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), iteratedDeriv q ψ t = 0 := by
      filter_upwards [nhdsWithin_le_nhds (hev0.iteratedDeriv q)] with t ht
      simpa [iteratedDeriv_const_zero] using ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hderiv0] with t ht
    simp [ht]
  · intro m q
    have hδ_notMem : δ ∉ tsupport ψ := fun h ↦ by
      have := hsupp h
      simp at this
    have hevδ : ψ =ᶠ[𝓝 δ] 0 := by
      filter_upwards [(isOpen_compl_iff.mpr isClosed_closure).mem_nhds hδ_notMem] with t ht
      exact Function.notMem_support.mp fun hs ↦ ht (subset_tsupport ψ hs)
    have hderivδ : ∀ᶠ t : ℝ in nhdsWithin δ (Set.Iio δ), iteratedDeriv q ψ t = 0 := by
      filter_upwards [nhdsWithin_le_nhds (hevδ.iteratedDeriv q)] with t ht
      simpa [iteratedDeriv_const_zero] using ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hderivδ] with t ht
    simp [ht]

/-- `L¹`-normalized dilation `t ↦ a⁻¹ * ψ (t / a)` of a test function `ψ : ℝ → ℝ`. -/
noncomputable def rescaleTestFn (a : ℝ) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  a⁻¹ * ψ (t / a)

theorem rescaleTestFn_def (a : ℝ) (ψ : ℝ → ℝ) :
    rescaleTestFn a ψ = fun t ↦ a⁻¹ * ψ (t / a) := by rfl

@[simp]
theorem rescaleTestFn_apply (a : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    rescaleTestFn a ψ t = a⁻¹ * ψ (t / a) := by rfl

/-- A functional `R : (ℝ → ℝ) → ℂ` satisfies the distributional error bound `O(a^α)` as `a → 0⁺`
relative to `IsIntervalSchwartz δ` if `a ↦ R (rescaleTestFn a ψ)` is `O(a^α)` along
`nhdsWithin 0 (Set.Ioi 0)` for every `ψ` in `IsIntervalSchwartz δ`. -/
def IsDistBigO (δ : ℝ) (R : (ℝ → ℝ) → ℂ) (α : ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, IsIntervalSchwartz δ ψ →
    (fun a : ℝ ↦ R (rescaleTestFn a ψ)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun a : ℝ ↦ a ^ α)

theorem isDistBigO_iff (δ : ℝ) (R : (ℝ → ℝ) → ℂ) (α : ℝ) :
    IsDistBigO δ R α ↔
      ∀ ψ : ℝ → ℝ, IsIntervalSchwartz δ ψ →
        (fun a : ℝ ↦ R (rescaleTestFn a ψ)) =O[nhdsWithin 0 (Set.Ioi 0)]
          (fun a : ℝ ↦ a ^ α) := Iff.rfl

/-- A function `a : ℂ → ℂ` has symmetric sum `L` over `D ⊆ ℂ` if every horizontal strip
`{ω ∈ D | |ω.im| ≤ m}` is finite and the partial sums over these strips converge to `L` as
`m → ∞`. -/
def HasSymmetricSum (D : Set ℂ) (a : ℂ → ℂ) (L : ℂ) : Prop :=
  ∃ hfin : ∀ m : ℕ, ({ω ∈ D | |ω.im| ≤ (m : ℝ)}).Finite,
    Tendsto (fun m : ℕ ↦ ∑ ω ∈ (hfin m).toFinset, a ω) atTop (nhds L)

theorem hasSymmetricSum_iff (D : Set ℂ) (a : ℂ → ℂ) (L : ℂ) :
    HasSymmetricSum D a L ↔
      ∃ hfin : ∀ m : ℕ, ({ω ∈ D | |ω.im| ≤ (m : ℝ)}).Finite,
        Tendsto (fun m : ℕ ↦ ∑ ω ∈ (hfin m).toFinset, a ω) atTop (nhds L) := Iff.rfl

/-- The symmetric sum over `D` is unique whenever it exists. -/
theorem HasSymmetricSum.unique {D : Set ℂ} {a : ℂ → ℂ} {L₁ L₂ : ℂ}
    (h₁ : HasSymmetricSum D a L₁) (h₂ : HasSymmetricSum D a L₂) : L₁ = L₂ := by
  rcases h₁ with ⟨hfin₁, ht₁⟩
  rcases h₂ with ⟨hfin₂, ht₂⟩
  have heq :
      (fun m : ℕ ↦ ∑ ω ∈ (hfin₁ m).toFinset, a ω) =
        (fun m : ℕ ↦ ∑ ω ∈ (hfin₂ m).toFinset, a ω) := by
    ext m
    congr 1
  rw [heq] at ht₁
  exact tendsto_nhds_unique ht₁ ht₂

/-- Additivity of symmetric sums over the same pole set `D`. -/
theorem HasSymmetricSum.add {D : Set ℂ} {a b : ℂ → ℂ} {L₁ L₂ : ℂ}
    (h₁ : HasSymmetricSum D a L₁) (h₂ : HasSymmetricSum D b L₂) :
    HasSymmetricSum D (fun ω ↦ a ω + b ω) (L₁ + L₂) := by
  rcases h₁ with ⟨hfin₁, ht₁⟩
  rcases h₂ with ⟨hfin₂, ht₂⟩
  refine ⟨hfin₁, ?_⟩
  have hsum :
      (fun m : ℕ ↦ ∑ ω ∈ (hfin₁ m).toFinset, (a ω + b ω)) =
        fun m : ℕ ↦ (∑ ω ∈ (hfin₁ m).toFinset, a ω) + (∑ ω ∈ (hfin₂ m).toFinset, b ω) := by
    ext m
    rw [Finset.sum_add_distrib]
  rw [hsum]
  exact ht₁.add ht₂

/-- Complex scalar homogeneity of symmetric sums. -/
theorem HasSymmetricSum.const_mul {D : Set ℂ} {a : ℂ → ℂ} {L : ℂ} (c : ℂ)
    (h : HasSymmetricSum D a L) :
    HasSymmetricSum D (fun ω ↦ c * a ω) (c * L) := by
  rcases h with ⟨hfin, ht⟩
  refine ⟨hfin, ?_⟩
  have hsum :
      (fun m : ℕ ↦ ∑ ω ∈ (hfin m).toFinset, c * a ω) =
        fun m : ℕ ↦ c * ∑ ω ∈ (hfin m).toFinset, a ω := by
    ext m
    rw [Finset.mul_sum]
  rw [hsum]
  exact ht.const_mul c

/-- A finite set `D ⊆ ℂ` has symmetric sum equal to its ordinary finite sum. -/
theorem hasSymmetricSum_of_finite {D : Set ℂ} (hD : D.Finite) (a : ℂ → ℂ) :
    HasSymmetricSum D a (∑ ω ∈ hD.toFinset, a ω) := by
  have hfin : ∀ m : ℕ, ({ω ∈ D | |ω.im| ≤ (m : ℝ)}).Finite :=
    fun m ↦ hD.subset (fun _ hω ↦ hω.1)
  refine ⟨hfin, ?_⟩
  have hbound : ∃ M : ℕ, ∀ ω ∈ hD.toFinset, |ω.im| ≤ (M : ℝ) := by
    by_cases hne : hD.toFinset.Nonempty
    · obtain ⟨M, hM⟩ := exists_nat_ge (hD.toFinset.sup' hne fun ω ↦ |ω.im|)
      exact ⟨M, fun ω hω ↦ (Finset.le_sup' (fun z : ℂ ↦ |z.im|) hω).trans hM⟩
    · refine ⟨0, fun ω hω ↦ ?_⟩
      exact absurd ⟨ω, hω⟩ hne
  rcases hbound with ⟨M, hM⟩
  refine tendsto_atTop_of_eventually_const (i₀ := M) fun m hm ↦ ?_
  congr 1
  ext ω
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro hω
  exact (hM ω (hD.mem_toFinset.mpr hω)).trans (Nat.cast_le.mpr hm)

/-- A meromorphic function `f : ℂ → ℂ` has symmetric residue sum `L` over `D` if
`TauCeti.Contour.residue f` has symmetric sum `L` over `D`. -/
def HasSymmetricResidueSum (D : Set ℂ) (f : ℂ → ℂ) (L : ℂ) : Prop :=
  HasSymmetricSum D (TauCeti.Contour.residue f) L

theorem hasSymmetricResidueSum_iff (D : Set ℂ) (f : ℂ → ℂ) (L : ℂ) :
    HasSymmetricResidueSum D f L ↔ HasSymmetricSum D (TauCeti.Contour.residue f) L := Iff.rfl

/-- A function analytic at every point of a vertically finite set `D` has symmetric residue sum
`0` over `D`. -/
theorem hasSymmetricResidueSum_zero_of_analyticOnNhd {D : Set ℂ} {f : ℂ → ℂ}
    (hfin : ∀ m : ℕ, ({ω ∈ D | |ω.im| ≤ (m : ℝ)}).Finite)
    (hf : AnalyticOnNhd ℂ f D) :
    HasSymmetricResidueSum D f 0 := by
  refine ⟨hfin, ?_⟩
  have hzero : (fun m : ℕ ↦ ∑ ω ∈ (hfin m).toFinset, TauCeti.Contour.residue f ω) = 0 := by
    ext m
    simp only [Pi.zero_apply]
    refine Finset.sum_eq_zero fun ω hω ↦ ?_
    have hωD : ω ∈ D := ((hfin m).mem_toFinset.mp hω).1
    exact TauCeti.Contour.residue_eq_zero_of_analyticAt (hf ω hωD)
  rw [hzero]
  exact tendsto_const_nhds

/-! ### 6. Concrete non-vacuity witnesses -/

/-- The canonical admissible height sequence `n ↦ n + 1` for `n ≥ 0` and `n ↦ n - 1` for `n < 0`. -/
def standardHeightSeq (n : ℤ) : ℝ :=
  if 0 ≤ n then (n : ℝ) + 1 else (n : ℝ) - 1

theorem standardHeightSeq_def :
    standardHeightSeq = fun n : ℤ ↦ if 0 ≤ n then (n : ℝ) + 1 else (n : ℝ) - 1 := by rfl

theorem standardHeightSeq_apply (n : ℤ) :
    standardHeightSeq n = if 0 ≤ n then (n : ℝ) + 1 else (n : ℝ) - 1 := by rfl

/-- The sequence `standardHeightSeq` is an admissible height sequence. -/
theorem isAdmissibleHeightSeq_standardHeightSeq : IsAdmissibleHeightSeq standardHeightSeq := by
  refine ⟨?_, ?_, ?_⟩
  · have hpos : (fun n : ℕ ↦ standardHeightSeq (n : ℤ)) = fun n : ℕ ↦ (n : ℝ) + 1 := by
      ext n
      simp [standardHeightSeq_apply]
    rw [hpos]
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  · have hneg :
        ∀ᶠ n : ℕ in atTop, standardHeightSeq (-(n : ℤ)) = -(n : ℝ) - 1 := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      simp [standardHeightSeq_apply, Nat.ne_of_gt hn]
    refine Filter.Tendsto.congr' (EventuallyEq.symm hneg) ?_
    have hsub : (fun n : ℕ ↦ -(n : ℝ) - 1) = fun n : ℕ ↦ -((n : ℝ) + 1) := by
      ext n; ring
    rw [hsub]
    exact tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  · intro n hn
    constructor
    · simp only [standardHeightSeq_apply, Int.cast_neg, Int.cast_natCast]
      split_ifs with h
      · omega
      · linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · simp only [standardHeightSeq_apply, Nat.cast_nonneg, ↓reduceIte, Int.cast_natCast]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The constant function `1` is languid of exponent `0` on the vertical screen `constScreen 0`
relative to abscissa `0`. -/
theorem isLanguidOn_const_one :
    IsLanguidOn (fun _ : ℂ ↦ (1 : ℂ)) (LanguidScreen.constScreen 0) 0 0 := by
  refine ⟨differentiableOn_const 1,
    ⟨Set.univ, isOpen_univ, subset_univ _, (analyticOnNhd_const (v := (1 : ℂ))).meromorphicOn⟩,
    ⟨standardHeightSeq, isAdmissibleHeightSeq_standardHeightSeq, 1, zero_lt_one, 1, zero_lt_one,
      fun _ _ _ _ ↦ by simp⟩,
    ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩⟩

/-- The constant function `1` is strongly languid of exponent `0` relative to abscissa `0`. -/
theorem isStronglyLanguid_const_one :
    IsStronglyLanguid (fun _ : ℂ ↦ (1 : ℂ)) 0 0 := by
  refine ⟨differentiableOn_const 1, (analyticOnNhd_const (v := (1 : ℂ))).meromorphicOn,
    fun m : ℕ ↦ LanguidScreen.constScreen (-(m : ℝ)),
    ⟨0, fun m ↦ LipschitzWith.const _⟩, ?_, ?_, ?_⟩
  · rw [show (fun m : ℕ ↦ (LanguidScreen.constScreen (-(m : ℝ))).supVal) =
        fun m : ℕ ↦ -(m : ℝ) by ext m; exact LanguidScreen.constScreen_supVal _]
    exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  · intro m
    exact ⟨standardHeightSeq, isAdmissibleHeightSeq_standardHeightSeq,
      1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ ↦ by simp⟩
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ ↦ by simp⟩

/-- The pair `(1, 1)` is jointly languid of exponent `0` on `constScreen 0` relative to
abscissae `-1` and `0`. -/
theorem isJointlyLanguid_const_one :
    IsJointlyLanguid (fun _ : ℂ ↦ (1 : ℂ)) (fun _ : ℂ ↦ (1 : ℂ))
      (LanguidScreen.constScreen 0) 0 (-1) 0 := by
  refine ⟨fun _ ↦ by norm_num, differentiableOn_const 1, differentiableOn_const 1,
    ⟨Set.univ, isOpen_univ, subset_univ _, (analyticOnNhd_const (v := (1 : ℂ))).meromorphicOn⟩,
    ⟨standardHeightSeq,
      ⟨isAdmissibleHeightSeq_standardHeightSeq, 1, zero_lt_one, 1, zero_lt_one,
        fun _ _ _ _ ↦ by simp⟩,
      ⟨isAdmissibleHeightSeq_standardHeightSeq, 1, zero_lt_one, 1, zero_lt_one,
        fun _ _ _ _ ↦ by simp⟩⟩,
    ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩,
    ⟨1, zero_lt_one, fun _ _ ↦ by simp⟩⟩

/-- The zero function belongs to `IsIntervalSchwartz δ` for every `δ : ℝ`. -/
theorem isIntervalSchwartz_zero (δ : ℝ) : IsIntervalSchwartz δ (fun _ : ℝ ↦ (0 : ℝ)) := by
  refine ⟨contDiffOn_const, ?_, ?_⟩
  · intro m q
    have hzero : (fun t : ℝ ↦ t ^ m * iteratedDeriv q (fun _ : ℝ ↦ (0 : ℝ)) t) = 0 := by
      ext t
      simp
    rw [hzero]
    exact tendsto_const_nhds
  · intro m q
    have hzero : (fun t : ℝ ↦ (t - δ) ^ m * iteratedDeriv q (fun _ : ℝ ↦ (0 : ℝ)) t) = 0 := by
      ext t
      simp
    rw [hzero]
    exact tendsto_const_nhds

/-- For every `δ > 0`, there exists a nonzero `C^∞` bump function in `IsIntervalSchwartz δ`
taking value `1` at `δ / 2` and vanishing outside `(0, δ)`. -/
theorem exists_isIntervalSchwartz_nonzero {δ : ℝ} (hδ : 0 < δ) :
    ∃ ψ : ℝ → ℝ, IsIntervalSchwartz δ ψ ∧ ψ (δ / 2) = 1 ∧ ∀ t ∉ Set.Ioo 0 δ, ψ t = 0 := by
  let b : ContDiffBump (δ / 2) := ⟨δ / 8, δ / 4, by positivity, by linarith⟩
  have hsupp : tsupport (b : ℝ → ℝ) ⊆ Set.Ioo 0 δ := by
    rw [b.tsupport_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq] at ht
    rcases abs_le.mp ht with ⟨hlo, hhi⟩
    dsimp [b] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  refine ⟨(b : ℝ → ℝ),
    isIntervalSchwartz_of_contDiff_of_tsupport_subset (b.contDiff (n := (⊤ : ℕ∞))) hsupp,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)), ?_⟩
  intro t ht
  exact Function.notMem_support.mp fun hs ↦ ht (hsupp (subset_tsupport _ hs))

end MeasureTheory
