/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Block Augmented Lagrangian, $\varepsilon$-Stationarity, and Inner ADMM $(u, v)$ Descent

Universe-polymorphic Hilbert-space foundations for the slack three-block Augmented Lagrangian
formulation of linearly coupled nonconvex problems
$$\min \{ C(x) \mid x \in X,\; y \in Y,\; A x + B y = 0 \}$$
over real normed and Hilbert spaces $E_x$, $E_y$, and $H$, verified under standard Lean axioms:

1. **Three-block Augmented Lagrangian and $\varepsilon$-stationarity**:
   `AugmentedLagrangian.threeBlockAugLag`, original-problem $\varepsilon$-stationarity
   `AugmentedLagrangian.IsTwoBlockEpsStationary` via
   `VariationalAnalysis.innerLimitingNormalCone`, fixed-$(w, \theta)$ slack-subproblem
   $\varepsilon$-stationarity `AugmentedLagrangian.IsThreeBlockAugLagEpsStationary`, explicit
   `HasGradientAt` characterizations and tolerance monotonicity, and the bridge lemmas
   `AugmentedLagrangian.isTwoBlockEpsStationary_of_threeBlock` and
   `AugmentedLagrangian.isTwoBlockEpsStationary_of_threeBlock_half`.
2. **Closed-form inner ADMM $(u, v)$ updates and net descent**: closed-form slack update
   `AugmentedLagrangian.uUpdate` and dual multiplier update `AugmentedLagrangian.vUpdate`,
   first-order optimality `AugmentedLagrangian.uUpdate_stationarity`, exact quadratic expansion
   `AugmentedLagrangian.threeBlockAugLag_uUpdate_sub_eq` and global optimality
   `AugmentedLagrangian.isMinOn_threeBlockAugLag_uUpdate`, exact dual invariant
   `AugmentedLagrangian.add_smul_uUpdate_add_vUpdate`, dual difference identity
   `AugmentedLagrangian.vUpdate_sub_eq_neg_smul_uUpdate_sub`, and exact net $(u, v)$ descent
   `AugmentedLagrangian.threeBlockAugLag_uv_descent_eq` and
   `AugmentedLagrangian.threeBlockAugLag_uv_descent_eq_of_eq_two_mul`.

## Main declarations

- `AugmentedLagrangian.threeBlockAugLag`, `AugmentedLagrangian.threeBlockAugLag_def`,
  `AugmentedLagrangian.threeBlockAugLag_apply`,
  `AugmentedLagrangian.threeBlockAugLag_eq_add_of_eq`.
- `AugmentedLagrangian.IsTwoBlockEpsStationary`,
  `AugmentedLagrangian.isTwoBlockEpsStationary_def`,
  `AugmentedLagrangian.isTwoBlockEpsStationary_iff`,
  `AugmentedLagrangian.isTwoBlockEpsStationary_iff_hasGradientAt`,
  `AugmentedLagrangian.isTwoBlockEpsStationary_mono`.
- `AugmentedLagrangian.IsThreeBlockAugLagEpsStationary`,
  `AugmentedLagrangian.isThreeBlockAugLagEpsStationary_def`,
  `AugmentedLagrangian.isThreeBlockAugLagEpsStationary_iff`,
  `AugmentedLagrangian.isThreeBlockAugLagEpsStationary_iff_hasGradientAt`,
  `AugmentedLagrangian.isThreeBlockAugLagEpsStationary_mono`.
- `AugmentedLagrangian.isTwoBlockEpsStationary_of_threeBlock`,
  `AugmentedLagrangian.isTwoBlockEpsStationary_of_threeBlock_half`.
- `AugmentedLagrangian.uUpdate`, `AugmentedLagrangian.uUpdate_def`,
  `AugmentedLagrangian.uUpdate_apply`, `AugmentedLagrangian.vUpdate`,
  `AugmentedLagrangian.vUpdate_def`, `AugmentedLagrangian.vUpdate_apply`.
- `AugmentedLagrangian.uUpdate_stationarity`,
  `AugmentedLagrangian.threeBlockAugLag_uUpdate_sub_eq`,
  `AugmentedLagrangian.isMinOn_threeBlockAugLag_uUpdate`,
  `AugmentedLagrangian.add_smul_uUpdate_add_vUpdate`,
  `AugmentedLagrangian.vUpdate_sub_eq_neg_smul_uUpdate_sub`,
  `AugmentedLagrangian.threeBlockAugLag_uv_descent_eq`,
  `AugmentedLagrangian.threeBlockAugLag_uv_descent_eq_of_eq_two_mul`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace AugmentedLagrangian

/-! ### 1. Three-Block Augmented Lagrangian and $\varepsilon$-Stationarity -/

section DefinitionsAndStationarity

section Objective

variable {Ex Ey H : Type*}
  [SeminormedAddCommGroup Ex] [NormedSpace ℝ Ex]
  [SeminormedAddCommGroup Ey] [NormedSpace ℝ Ey]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Three-block Augmented Lagrangian for the slack relaxation
$\min_{x \in X,\, y \in Y,\, u \in H} C(x) + \langle w, u \rangle + \frac{\theta}{2}\|u\|^2$
subject to $A x + B y + u = 0$, with inner dual $v \in H$ and penalty $\rho \in \mathbb{R}$. -/
def threeBlockAugLag (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (w : H) (θ ρ : ℝ) (x : Ex) (y : Ey) (u v : H) : ℝ :=
  C x + ⟪w, u⟫ + (θ / 2) * ‖u‖ ^ 2 +
    ⟪v, A x + B y + u⟫ + (ρ / 2) * ‖A x + B y + u‖ ^ 2

/-- Definitional unfolding of `AugmentedLagrangian.threeBlockAugLag`. -/
theorem threeBlockAugLag_def (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H) :
    threeBlockAugLag C A B = fun w θ ρ x y u v ↦
      C x + ⟪w, u⟫ + (θ / 2) * ‖u‖ ^ 2 +
        ⟪v, A x + B y + u⟫ + (ρ / 2) * ‖A x + B y + u‖ ^ 2 := by
  rfl

/-- Evaluation formula for `AugmentedLagrangian.threeBlockAugLag`. -/
@[simp, grind =]
theorem threeBlockAugLag_apply (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (w : H) (θ ρ : ℝ) (x : Ex) (y : Ey) (u v : H) :
    threeBlockAugLag C A B w θ ρ x y u v =
      C x + ⟪w, u⟫ + (θ / 2) * ‖u‖ ^ 2 +
        ⟪v, A x + B y + u⟫ + (ρ / 2) * ‖A x + B y + u‖ ^ 2 := by
  rfl

/-- On the slack constraint manifold `A x + B y + u = 0`, `threeBlockAugLag` equals
`C x + ⟪w, u⟫ + (θ / 2) * ‖u‖ ^ 2`. -/
theorem threeBlockAugLag_eq_add_of_eq (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (w : H) (θ ρ : ℝ) {x : Ex} {y : Ey} {u v : H} (h : A x + B y + u = 0) :
    threeBlockAugLag C A B w θ ρ x y u v = C x + ⟪w, u⟫ + (θ / 2) * ‖u‖ ^ 2 := by
  simp [threeBlockAugLag_apply, h]

end Objective

section HilbertStationarity

variable {Ex Ey H : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Approximate $\varepsilon$-stationarity of `(x, y, v)` for the two-block problem
$\min \{ C(x) \mid x \in X,\; y \in Y,\; A x + B y = 0 \}$ using the Riesz limiting normal cone
`VariationalAnalysis.innerLimitingNormalCone`: `x ∈ X`, `y ∈ Y`, `DifferentiableAt ℝ C x`, and
there exist residuals `(d₁, d₂, d₃)` with norms `≤ ε` such that `d₁ = A x + B y`,
`d₂ - B† v ∈ innerLimitingNormalCone Y y`, and
`d₃ - (∇ C x + A† v) ∈ innerLimitingNormalCone X x`. -/
def IsTwoBlockEpsStationary (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (X : Set Ex) (Y : Set Ey) (ε : ℝ) (x : Ex) (y : Ey) (v : H) : Prop :=
  x ∈ X ∧ y ∈ Y ∧ DifferentiableAt ℝ C x ∧
    ∃ (d₁ : H) (d₂ : Ey) (d₃ : Ex),
      d₁ = A x + B y ∧
      d₂ - ContinuousLinearMap.adjoint B v ∈
        VariationalAnalysis.innerLimitingNormalCone Y y ∧
      d₃ - (gradient C x + ContinuousLinearMap.adjoint A v) ∈
        VariationalAnalysis.innerLimitingNormalCone X x ∧
      ‖d₁‖ ≤ ε ∧ ‖d₂‖ ≤ ε ∧ ‖d₃‖ ≤ ε

/-- Definitional unfolding of `AugmentedLagrangian.IsTwoBlockEpsStationary`. -/
theorem isTwoBlockEpsStationary_def (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (X : Set Ex) (Y : Set Ey) (ε : ℝ) (x : Ex) (y : Ey) (v : H) :
    IsTwoBlockEpsStationary C A B X Y ε x y v =
      (x ∈ X ∧ y ∈ Y ∧ DifferentiableAt ℝ C x ∧
        ∃ (d₁ : H) (d₂ : Ey) (d₃ : Ex),
          d₁ = A x + B y ∧
          d₂ - ContinuousLinearMap.adjoint B v ∈
            VariationalAnalysis.innerLimitingNormalCone Y y ∧
          d₃ - (gradient C x + ContinuousLinearMap.adjoint A v) ∈
            VariationalAnalysis.innerLimitingNormalCone X x ∧
          ‖d₁‖ ≤ ε ∧ ‖d₂‖ ≤ ε ∧ ‖d₃‖ ≤ ε) := by
  rfl

/-- Logical characterization of `AugmentedLagrangian.IsTwoBlockEpsStationary`. -/
@[simp, grind =]
theorem isTwoBlockEpsStationary_iff {C : Ex → ℝ} {A : Ex →L[ℝ] H} {B : Ey →L[ℝ] H}
    {X : Set Ex} {Y : Set Ey} {ε : ℝ} {x : Ex} {y : Ey} {v : H} :
    IsTwoBlockEpsStationary C A B X Y ε x y v ↔
      x ∈ X ∧ y ∈ Y ∧ DifferentiableAt ℝ C x ∧
        ∃ (d₁ : H) (d₂ : Ey) (d₃ : Ex),
          d₁ = A x + B y ∧
          d₂ - ContinuousLinearMap.adjoint B v ∈
            VariationalAnalysis.innerLimitingNormalCone Y y ∧
          d₃ - (gradient C x + ContinuousLinearMap.adjoint A v) ∈
            VariationalAnalysis.innerLimitingNormalCone X x ∧
          ‖d₁‖ ≤ ε ∧ ‖d₂‖ ≤ ε ∧ ‖d₃‖ ≤ ε := by
  rfl

/-- Explicit `HasGradientAt` characterization of `AugmentedLagrangian.IsTwoBlockEpsStationary`,
avoiding totalized `gradient` values. -/
theorem isTwoBlockEpsStationary_iff_hasGradientAt {C : Ex → ℝ} {gC : Ex} {x : Ex}
    (hgC : HasGradientAt C gC x) {A : Ex →L[ℝ] H} {B : Ey →L[ℝ] H}
    {X : Set Ex} {Y : Set Ey} {ε : ℝ} {y : Ey} {v : H} :
    IsTwoBlockEpsStationary C A B X Y ε x y v ↔
      x ∈ X ∧ y ∈ Y ∧
        ∃ (d₁ : H) (d₂ : Ey) (d₃ : Ex),
          d₁ = A x + B y ∧
          d₂ - ContinuousLinearMap.adjoint B v ∈
            VariationalAnalysis.innerLimitingNormalCone Y y ∧
          d₃ - (gC + ContinuousLinearMap.adjoint A v) ∈
            VariationalAnalysis.innerLimitingNormalCone X x ∧
          ‖d₁‖ ≤ ε ∧ ‖d₂‖ ≤ ε ∧ ‖d₃‖ ≤ ε := by
  rw [isTwoBlockEpsStationary_iff, hgC.gradient]
  exact ⟨fun ⟨hx, hy, _, h⟩ ↦ ⟨hx, hy, h⟩,
    fun ⟨hx, hy, h⟩ ↦ ⟨hx, hy, hgC.differentiableAt, h⟩⟩

/-- Monotonicity of `IsTwoBlockEpsStationary` in the tolerance `ε ≤ ε'`. -/
theorem isTwoBlockEpsStationary_mono {C : Ex → ℝ} {A : Ex →L[ℝ] H} {B : Ey →L[ℝ] H}
    {X : Set Ex} {Y : Set Ey} {ε ε' : ℝ} (hε : ε ≤ ε') {x : Ex} {y : Ey} {v : H}
    (h : IsTwoBlockEpsStationary C A B X Y ε x y v) :
    IsTwoBlockEpsStationary C A B X Y ε' x y v := by
  rw [isTwoBlockEpsStationary_iff] at h ⊢
  rcases h with ⟨hx, hy, hC, d₁, d₂, d₃, hd₁, hd₂, hd₃, h₁, h₂, h₃⟩
  exact ⟨hx, hy, hC, d₁, d₂, d₃, hd₁, hd₂, hd₃, h₁.trans hε, h₂.trans hε, h₃.trans hε⟩

/-- Approximate $\varepsilon$-stationarity of `(x, y, u, v)` for the fixed-`(w, θ)` slack
Augmented Lagrangian subproblem: `x ∈ X`, `y ∈ Y`, `DifferentiableAt ℝ C x`, exact $u$-block
stationarity `w + θ • u + v = 0`, and residuals `(d₁, d₂, d₃)` of norms `≤ ε` with
`d₁ = A x + B y + u`, `d₂ - B† v ∈ innerLimitingNormalCone Y y`, and
`d₃ - (∇ C x + A† v) ∈ innerLimitingNormalCone X x`. -/
def IsThreeBlockAugLagEpsStationary (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (X : Set Ex) (Y : Set Ey) (w : H) (θ ε : ℝ)
    (x : Ex) (y : Ey) (u v : H) : Prop :=
  x ∈ X ∧ y ∈ Y ∧ DifferentiableAt ℝ C x ∧
    w + θ • u + v = 0 ∧
    ∃ (d₁ : H) (d₂ : Ey) (d₃ : Ex),
      d₁ = A x + B y + u ∧
      d₂ - ContinuousLinearMap.adjoint B v ∈
        VariationalAnalysis.innerLimitingNormalCone Y y ∧
      d₃ - (gradient C x + ContinuousLinearMap.adjoint A v) ∈
        VariationalAnalysis.innerLimitingNormalCone X x ∧
      ‖d₁‖ ≤ ε ∧ ‖d₂‖ ≤ ε ∧ ‖d₃‖ ≤ ε

/-- Definitional unfolding of `AugmentedLagrangian.IsThreeBlockAugLagEpsStationary`. -/
theorem isThreeBlockAugLagEpsStationary_def (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (X : Set Ex) (Y : Set Ey) (w : H) (θ ε : ℝ) (x : Ex) (y : Ey) (u v : H) :
    IsThreeBlockAugLagEpsStationary C A B X Y w θ ε x y u v =
      (x ∈ X ∧ y ∈ Y ∧ DifferentiableAt ℝ C x ∧
        w + θ • u + v = 0 ∧
        ∃ (d₁ : H) (d₂ : Ey) (d₃ : Ex),
          d₁ = A x + B y + u ∧
          d₂ - ContinuousLinearMap.adjoint B v ∈
            VariationalAnalysis.innerLimitingNormalCone Y y ∧
          d₃ - (gradient C x + ContinuousLinearMap.adjoint A v) ∈
            VariationalAnalysis.innerLimitingNormalCone X x ∧
          ‖d₁‖ ≤ ε ∧ ‖d₂‖ ≤ ε ∧ ‖d₃‖ ≤ ε) := by
  rfl

/-- Logical characterization of `AugmentedLagrangian.IsThreeBlockAugLagEpsStationary`. -/
@[simp, grind =]
theorem isThreeBlockAugLagEpsStationary_iff {C : Ex → ℝ} {A : Ex →L[ℝ] H} {B : Ey →L[ℝ] H}
    {X : Set Ex} {Y : Set Ey} {w : H} {θ ε : ℝ} {x : Ex} {y : Ey} {u v : H} :
    IsThreeBlockAugLagEpsStationary C A B X Y w θ ε x y u v ↔
      x ∈ X ∧ y ∈ Y ∧ DifferentiableAt ℝ C x ∧
        w + θ • u + v = 0 ∧
        ∃ (d₁ : H) (d₂ : Ey) (d₃ : Ex),
          d₁ = A x + B y + u ∧
          d₂ - ContinuousLinearMap.adjoint B v ∈
            VariationalAnalysis.innerLimitingNormalCone Y y ∧
          d₃ - (gradient C x + ContinuousLinearMap.adjoint A v) ∈
            VariationalAnalysis.innerLimitingNormalCone X x ∧
          ‖d₁‖ ≤ ε ∧ ‖d₂‖ ≤ ε ∧ ‖d₃‖ ≤ ε := by
  rfl

/-- Explicit `HasGradientAt` characterization of
`AugmentedLagrangian.IsThreeBlockAugLagEpsStationary`, avoiding totalized `gradient` values. -/
theorem isThreeBlockAugLagEpsStationary_iff_hasGradientAt {C : Ex → ℝ} {gC : Ex} {x : Ex}
    (hgC : HasGradientAt C gC x) {A : Ex →L[ℝ] H} {B : Ey →L[ℝ] H}
    {X : Set Ex} {Y : Set Ey} {w : H} {θ ε : ℝ} {y : Ey} {u v : H} :
    IsThreeBlockAugLagEpsStationary C A B X Y w θ ε x y u v ↔
      x ∈ X ∧ y ∈ Y ∧
        w + θ • u + v = 0 ∧
        ∃ (d₁ : H) (d₂ : Ey) (d₃ : Ex),
          d₁ = A x + B y + u ∧
          d₂ - ContinuousLinearMap.adjoint B v ∈
            VariationalAnalysis.innerLimitingNormalCone Y y ∧
          d₃ - (gC + ContinuousLinearMap.adjoint A v) ∈
            VariationalAnalysis.innerLimitingNormalCone X x ∧
          ‖d₁‖ ≤ ε ∧ ‖d₂‖ ≤ ε ∧ ‖d₃‖ ≤ ε := by
  rw [isThreeBlockAugLagEpsStationary_iff, hgC.gradient]
  exact ⟨fun ⟨hx, hy, _, hinv, h⟩ ↦ ⟨hx, hy, hinv, h⟩,
    fun ⟨hx, hy, hinv, h⟩ ↦ ⟨hx, hy, hgC.differentiableAt, hinv, h⟩⟩

/-- Monotonicity of `IsThreeBlockAugLagEpsStationary` in the tolerance `ε ≤ ε'`. -/
theorem isThreeBlockAugLagEpsStationary_mono {C : Ex → ℝ} {A : Ex →L[ℝ] H} {B : Ey →L[ℝ] H}
    {X : Set Ex} {Y : Set Ey} {w : H} {θ ε ε' : ℝ} (hε : ε ≤ ε')
    {x : Ex} {y : Ey} {u v : H}
    (h : IsThreeBlockAugLagEpsStationary C A B X Y w θ ε x y u v) :
    IsThreeBlockAugLagEpsStationary C A B X Y w θ ε' x y u v := by
  rw [isThreeBlockAugLagEpsStationary_iff] at h ⊢
  rcases h with ⟨hx, hy, hC, hinv, d₁, d₂, d₃, hd₁, hd₂, hd₃, h₁, h₂, h₃⟩
  exact ⟨hx, hy, hC, hinv, d₁, d₂, d₃, hd₁, hd₂, hd₃,
    h₁.trans hε, h₂.trans hε, h₃.trans hε⟩

/-- Bridge from slack-subproblem `ε₁`-stationarity and slack feasibility `‖u‖ ≤ ε₂` to
original-problem `ε`-stationarity whenever `ε₁ ≤ ε` and `ε₁ + ε₂ ≤ ε`. -/
theorem isTwoBlockEpsStationary_of_threeBlock {C : Ex → ℝ} {A : Ex →L[ℝ] H} {B : Ey →L[ℝ] H}
    {X : Set Ex} {Y : Set Ey} {w : H} {θ ε₁ ε₂ ε : ℝ} {x : Ex} {y : Ey} {u v : H}
    (hstat : IsThreeBlockAugLagEpsStationary C A B X Y w θ ε₁ x y u v)
    (hu : ‖u‖ ≤ ε₂) (hε₁ : ε₁ ≤ ε) (hsum : ε₁ + ε₂ ≤ ε) :
    IsTwoBlockEpsStationary C A B X Y ε x y v := by
  rw [isThreeBlockAugLagEpsStationary_iff] at hstat
  rw [isTwoBlockEpsStationary_iff]
  rcases hstat with ⟨hx, hy, hC, _, d₁, d₂, d₃, hd₁, hd₂, hd₃, h₁, h₂, h₃⟩
  refine ⟨hx, hy, hC, d₁ - u, d₂, d₃, ?_, hd₂, hd₃, ?_, h₂.trans hε₁, h₃.trans hε₁⟩
  · rw [hd₁]; abel
  · exact (norm_sub_le d₁ u).trans ((add_le_add h₁ hu).trans hsum)

/-- Half-tolerance specialization of `isTwoBlockEpsStationary_of_threeBlock`: if
`IsThreeBlockAugLagEpsStationary ... (ε / 2)` holds and `‖u‖ ≤ ε / 2`, then
`IsTwoBlockEpsStationary ... ε` holds whenever `0 ≤ ε`. -/
theorem isTwoBlockEpsStationary_of_threeBlock_half {C : Ex → ℝ} {A : Ex →L[ℝ] H}
    {B : Ey →L[ℝ] H} {X : Set Ex} {Y : Set Ey} {w : H} {θ ε : ℝ} (hε : 0 ≤ ε)
    {x : Ex} {y : Ey} {u v : H}
    (hstat : IsThreeBlockAugLagEpsStationary C A B X Y w θ (ε / 2) x y u v)
    (hu : ‖u‖ ≤ ε / 2) :
    IsTwoBlockEpsStationary C A B X Y ε x y v :=
  isTwoBlockEpsStationary_of_threeBlock hstat hu (by linarith) (by linarith)

end HilbertStationarity

end DefinitionsAndStationarity

/-! ### 2. Inner Three-Block ADMM Updates and Exact $(u, v)$ Net Descent -/

section UpdatesAndDescent

variable {Ex Ey H : Type*}
  [SeminormedAddCommGroup Ex] [NormedSpace ℝ Ex]
  [SeminormedAddCommGroup Ey] [NormedSpace ℝ Ey]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Closed-form $u$-subproblem update in the inner three-block ADMM:
$u' = -(\rho + \theta)^{-1} (v + w + \rho (A x + B y))$. -/
def uUpdate (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (w : H) (θ ρ : ℝ) (x : Ex) (y : Ey) (v : H) : H :=
  -((ρ + θ)⁻¹) • (v + w + ρ • (A x + B y))

/-- Definitional unfolding of `AugmentedLagrangian.uUpdate`. -/
theorem uUpdate_def (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H) :
    uUpdate A B = fun w θ ρ x y v ↦ -((ρ + θ)⁻¹) • (v + w + ρ • (A x + B y)) := by
  rfl

/-- Evaluation formula for `AugmentedLagrangian.uUpdate`. -/
@[simp, grind =]
theorem uUpdate_apply (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (w : H) (θ ρ : ℝ) (x : Ex) (y : Ey) (v : H) :
    uUpdate A B w θ ρ x y v = -((ρ + θ)⁻¹) • (v + w + ρ • (A x + B y)) := by
  rfl

/-- Inner dual multiplier update in the inner three-block ADMM:
$v' = v + \rho (A x + B y + u)$. -/
def vUpdate (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (ρ : ℝ) (x : Ex) (y : Ey) (u v : H) : H :=
  v + ρ • (A x + B y + u)

/-- Definitional unfolding of `AugmentedLagrangian.vUpdate`. -/
theorem vUpdate_def (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H) :
    vUpdate A B = fun ρ x y u v ↦ v + ρ • (A x + B y + u) := by
  rfl

/-- Evaluation formula for `AugmentedLagrangian.vUpdate`. -/
@[simp, grind =]
theorem vUpdate_apply (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (ρ : ℝ) (x : Ex) (y : Ey) (u v : H) :
    vUpdate A B ρ x y u v = v + ρ • (A x + B y + u) := by
  rfl

/-- First-order optimality of `uUpdate`: when $\rho + \theta \neq 0$,
$w + \theta u' + v + \rho (A x + B y + u') = 0$. -/
theorem uUpdate_stationarity (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    {w : H} {θ ρ : ℝ} (hρθ : ρ + θ ≠ 0) (x : Ex) (y : Ey) (v : H) :
    w + θ • uUpdate A B w θ ρ x y v +
      v + ρ • (A x + B y + uUpdate A B w θ ρ x y v) = 0 := by
  rw [uUpdate_apply, neg_smul]
  set r : ℝ := (ρ + θ)⁻¹
  set z : H := v + w + ρ • (A x + B y)
  set u : H := -(r • z)
  have h1 : θ • u + ρ • u = -((ρ + θ) • (r • z)) := by
    simp only [u, smul_neg, ← neg_add, ← add_smul, add_comm θ ρ]
  have h2 : (ρ + θ) • (r • z) = z := by
    rw [← mul_smul, mul_inv_cancel₀ hρθ, one_smul]
  have h3 : w + θ • u + v + ρ • (A x + B y + u) = z + (θ • u + ρ • u) := by
    rw [smul_add]
    simp only [z]
    abel
  rw [h3, h1, h2, add_neg_cancel]

/-- Exact quadratic expansion of `threeBlockAugLag` around `uUpdate`. -/
theorem threeBlockAugLag_uUpdate_sub_eq (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    {w : H} {θ ρ : ℝ} (hρθ : ρ + θ ≠ 0) (x : Ex) (y : Ey) (v u' : H) :
    threeBlockAugLag C A B w θ ρ x y u' v -
        threeBlockAugLag C A B w θ ρ x y (uUpdate A B w θ ρ x y v) v =
      ((ρ + θ) / 2) * ‖u' - uUpdate A B w θ ρ x y v‖ ^ 2 := by
  set u := uUpdate A B w θ ρ x y v
  set d := u' - u
  have hu' : u' = u + d := by simp [d]
  have hstat : w + θ • u + v + ρ • (A x + B y + u) = 0 :=
    uUpdate_stationarity A B hρθ x y v
  have hn1 : ‖u + d‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, d⟫ + ‖d‖ ^ 2 := norm_add_sq_real u d
  have hvec : A x + B y + (u + d) = (A x + B y + u) + d := by abel
  have hn2 : ‖A x + B y + (u + d)‖ ^ 2 =
      ‖A x + B y + u‖ ^ 2 + 2 * ⟪A x + B y + u, d⟫ + ‖d‖ ^ 2 := by
    rw [hvec]; exact norm_add_sq_real _ d
  have hlin1 : ⟪w, u + d⟫ = ⟪w, u⟫ + ⟪w, d⟫ := inner_add_right w u d
  have hlin2 : ⟪v, A x + B y + (u + d)⟫ = ⟪v, A x + B y + u⟫ + ⟪v, d⟫ := by
    rw [hvec]; exact inner_add_right v _ d
  have hinner0 : ⟪w, d⟫ + θ * ⟪u, d⟫ + ⟪v, d⟫ + ρ * ⟪A x + B y + u, d⟫ = 0 := by
    have h0 : ⟪w + θ • u + v + ρ • (A x + B y + u), d⟫ = 0 := by
      rw [hstat, inner_zero_left]
    rw [inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left] at h0
    exact h0
  rw [hu']
  simp only [threeBlockAugLag_apply]
  rw [hn1, hn2, hlin1, hlin2]
  linarith

/-- `uUpdate` is a global minimizer of `threeBlockAugLag` in $u$ whenever $0 < \rho + \theta$. -/
theorem isMinOn_threeBlockAugLag_uUpdate (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    {w : H} {θ ρ : ℝ} (hρθ : 0 < ρ + θ) (x : Ex) (y : Ey) (v : H) :
    IsMinOn (fun q ↦ threeBlockAugLag C A B w θ ρ x y q v) Set.univ
      (uUpdate A B w θ ρ x y v) := by
  rw [isMinOn_iff]
  intro q _
  have hdiff := threeBlockAugLag_uUpdate_sub_eq C A B (w := w) hρθ.ne' x y v q
  have hnn : 0 ≤ ((ρ + θ) / 2) * ‖q - uUpdate A B w θ ρ x y v‖ ^ 2 := by positivity
  linarith

/-- Dual invariant $w + \theta u' + v' = 0$ after updating $u' = \mathrm{uUpdate}$ and
$v' = \mathrm{vUpdate}$ whenever $\rho + \theta \neq 0$. -/
theorem add_smul_uUpdate_add_vUpdate (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    {w : H} {θ ρ : ℝ} (hρθ : ρ + θ ≠ 0) (x : Ex) (y : Ey) (v : H) :
    w + θ • uUpdate A B w θ ρ x y v +
      vUpdate A B ρ x y (uUpdate A B w θ ρ x y v) v = 0 := by
  have hstat := uUpdate_stationarity A B (w := w) hρθ x y v
  simp only [vUpdate_apply]
  calc
    w + θ • uUpdate A B w θ ρ x y v +
        (v + ρ • (A x + B y + uUpdate A B w θ ρ x y v))
      = w + θ • uUpdate A B w θ ρ x y v + v +
          ρ • (A x + B y + uUpdate A B w θ ρ x y v) := by abel
    _ = 0 := hstat

/-- Consecutive dual difference identity $v' - v = -\theta (u' - u)$ when
$w + \theta u + v = 0$ and $\rho + \theta \neq 0$. -/
theorem vUpdate_sub_eq_neg_smul_uUpdate_sub (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    {w : H} {θ ρ : ℝ} (hρθ : ρ + θ ≠ 0) (x : Ex) (y : Ey) {u v : H}
    (hinv : w + θ • u + v = 0) :
    vUpdate A B ρ x y (uUpdate A B w θ ρ x y v) v - v =
      -θ • (uUpdate A B w θ ρ x y v - u) := by
  set u' := uUpdate A B w θ ρ x y v
  set v' := vUpdate A B ρ x y u' v
  have hinv' : w + θ • u' + v' = 0 := add_smul_uUpdate_add_vUpdate A B hρθ x y v
  have hdiff : (w + θ • u' + v') - (w + θ • u + v) = 0 := by rw [hinv', hinv, sub_self]
  have hlin : (v' - v) + θ • (u' - u) = 0 := by
    calc
      (v' - v) + θ • (u' - u) = (w + θ • u' + v') - (w + θ • u + v) := by
        rw [smul_sub]; abel
      _ = 0 := hdiff
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left hlin

/-- Exact net descent of `threeBlockAugLag` across the $(u, v)$ update pair when
$w + \theta u + v = 0$, $\rho \neq 0$, and $\rho + \theta \neq 0$. -/
theorem threeBlockAugLag_uv_descent_eq (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    {w : H} {θ ρ : ℝ} (hρ : ρ ≠ 0) (hρθ : ρ + θ ≠ 0)
    (x : Ex) (y : Ey) {u v : H} (hinv : w + θ • u + v = 0) :
    threeBlockAugLag C A B w θ ρ x y u v -
        threeBlockAugLag C A B w θ ρ x y
          (uUpdate A B w θ ρ x y v)
          (vUpdate A B ρ x y (uUpdate A B w θ ρ x y v) v) =
      ((ρ + θ) / 2 - θ ^ 2 / ρ) * ‖uUpdate A B w θ ρ x y v - u‖ ^ 2 := by
  set u' := uUpdate A B w θ ρ x y v
  set v' := vUpdate A B ρ x y u' v
  have hu_desc : threeBlockAugLag C A B w θ ρ x y u v -
      threeBlockAugLag C A B w θ ρ x y u' v =
      ((ρ + θ) / 2) * ‖u' - u‖ ^ 2 := by
    rw [threeBlockAugLag_uUpdate_sub_eq C A B (w := w) hρθ x y v u, norm_sub_rev]
  have hv_rel : v' - v = ρ • (A x + B y + u') := by
    simp [v', vUpdate_apply]
  have hv_diff : threeBlockAugLag C A B w θ ρ x y u' v -
      threeBlockAugLag C A B w θ ρ x y u' v' =
      ⟪v - v', A x + B y + u'⟫ := by
    simp only [threeBlockAugLag_apply]
    rw [inner_sub_left]
    ring
  have hv_norm : ‖v' - v‖ ^ 2 = θ ^ 2 * ‖u' - u‖ ^ 2 := by
    rw [vUpdate_sub_eq_neg_smul_uUpdate_sub A B hρθ x y hinv, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    dsimp only [u']
    ring
  have hv_sq : ⟪v - v', A x + B y + u'⟫ = -(θ ^ 2 / ρ) * ‖u' - u‖ ^ 2 := by
    have hres : A x + B y + u' = (1 / ρ) • (v' - v) := by
      rw [hv_rel, ← mul_smul, one_div_mul_cancel hρ, one_smul]
    have hneg : v - v' = -(v' - v) := (neg_sub v' v).symm
    rw [hres, hneg, inner_neg_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm]
    ring
  calc
    threeBlockAugLag C A B w θ ρ x y u v - threeBlockAugLag C A B w θ ρ x y u' v'
      = (threeBlockAugLag C A B w θ ρ x y u v -
          threeBlockAugLag C A B w θ ρ x y u' v) +
        (threeBlockAugLag C A B w θ ρ x y u' v -
          threeBlockAugLag C A B w θ ρ x y u' v') := by ring
    _ = ((ρ + θ) / 2) * ‖u' - u‖ ^ 2 + (-(θ ^ 2 / ρ) * ‖u' - u‖ ^ 2) := by
        rw [hu_desc, hv_diff, hv_sq]
    _ = ((ρ + θ) / 2 - θ ^ 2 / ρ) * ‖u' - u‖ ^ 2 := by ring

/-- With the standard choice $\rho = 2\theta > 0$, the $(u, v)$ update pair yields exact
descent $\theta \|u' - u\|^2 = \frac{\rho}{2} \|u' - u\|^2$. -/
theorem threeBlockAugLag_uv_descent_eq_of_eq_two_mul (C : Ex → ℝ) (A : Ex →L[ℝ] H)
    (B : Ey →L[ℝ] H) {w : H} {θ ρ : ℝ} (hθ : 0 < θ) (hρ : ρ = 2 * θ)
    (x : Ex) (y : Ey) {u v : H} (hinv : w + θ • u + v = 0) :
    threeBlockAugLag C A B w θ ρ x y u v -
        threeBlockAugLag C A B w θ ρ x y
          (uUpdate A B w θ ρ x y v)
          (vUpdate A B ρ x y (uUpdate A B w θ ρ x y v) v) =
      θ * ‖uUpdate A B w θ ρ x y v - u‖ ^ 2 := by
  have hρ_ne : ρ ≠ 0 := by linarith
  have hρθ : ρ + θ ≠ 0 := by linarith
  have hcoeff : (2 * θ + θ) / 2 - θ ^ 2 / (2 * θ) = θ := by
    field_simp
    ring
  rw [threeBlockAugLag_uv_descent_eq C A B hρ_ne hρθ x y hinv, hρ, hcoeff]

end UpdatesAndDescent

end AugmentedLagrangian

end
