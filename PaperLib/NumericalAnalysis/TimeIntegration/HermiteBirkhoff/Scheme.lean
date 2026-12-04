module

public import PaperLib.NumericalAnalysis.TimeIntegration.HermiteBirkhoff.Basic
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# HBPC Predictor–Corrector Stage Equations and Contraction Solvers

Relational and constructive Banach-space stage equations for two-derivative Hermite–Birkhoff
predictor–corrector (HBPC) methods:

1. **Generalized stage residuals and fixed-point maps**: `stageResidual`, `stageFixedPointMap`,
   and the exact equivalence `stageResidual_eq_zero_iff`.
2. **Relational scheme predicates**: `IsLimitingHBRK`, `limitingHBRKMap`, `IsHbpcPredictor`,
   `IsHbpcCorrectorStep`, their nonlinear stage residual characterizations, and the fixed-point
   consistency theorem `isHbpcCorrectorStep_self_iff_isLimitingHBRK`.
3. **Contraction solvability and constructive step maps**:
   `one_sub_mul_norm_sub_le_of_stageResidual`, `contractingWith_stageFixedPointMap`,
   `existsUnique_stageResidual_eq_zero`, `resolvedStage`, `contractingWith_limitingHBRKMap`,
   `existsUnique_isLimitingHBRK`, `resolvedLimitingHBRK`, `resolvedPredictor`,
   `resolvedCorrectorStep`, `resolvedCorrectorIter`, and `resolvedStep`.

## Main declarations

* `HermiteBirkhoff.stageResidual`, `HermiteBirkhoff.stageFixedPointMap`,
  `HermiteBirkhoff.stageResidual_eq_zero_iff`, `HermiteBirkhoff.IsLimitingHBRK`,
  `HermiteBirkhoff.limitingHBRKMap`, `HermiteBirkhoff.isLimitingHBRK_iff_fixedPoint`,
  `HermiteBirkhoff.IsHbpcPredictor`, `HermiteBirkhoff.IsHbpcCorrectorStep`,
  `HermiteBirkhoff.isHbpcPredictor_iff_forall_stageResidual`,
  `HermiteBirkhoff.isHbpcCorrectorStep_iff_forall_stageResidual`,
  `HermiteBirkhoff.isHbpcCorrectorStep_self_iff_isLimitingHBRK`.
* `HermiteBirkhoff.one_sub_mul_norm_sub_le_of_stageResidual`,
  `HermiteBirkhoff.contractingWith_stageFixedPointMap`,
  `HermiteBirkhoff.existsUnique_stageResidual_eq_zero`, `HermiteBirkhoff.resolvedStage`,
  `HermiteBirkhoff.contractingWith_limitingHBRKMap`, `HermiteBirkhoff.existsUnique_isLimitingHBRK`,
  `HermiteBirkhoff.resolvedLimitingHBRK`, `HermiteBirkhoff.isLimitingHBRK_resolvedLimitingHBRK`,
  `HermiteBirkhoff.eq_resolvedLimitingHBRK_of_isLimitingHBRK`,
  `HermiteBirkhoff.resolvedPredictor`, `HermiteBirkhoff.resolvedCorrectorStep`,
  `HermiteBirkhoff.resolvedCorrectorIter`, `HermiteBirkhoff.resolvedStep`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace HermiteBirkhoff

/-! ### HBPC Stage Equations, Contraction Solvability, and Limiting HBRK -/

section StageEquations

section Module

variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Generalized nonlinear residual for HBPC predictor and corrector stage equations:
`(w - (α₁ * dt) • R₁ w + (α₂ * dt ^ 2 / 2) • R₂ w) - b`. -/
def stageResidual (α₁ α₂ dt : ℝ) (R₁ R₂ : E → E) (b w : E) : E :=
  (w - (α₁ * dt) • R₁ w + (α₂ * dt ^ 2 / 2) • R₂ w) - b

lemma stageResidual_def (α₁ α₂ dt : ℝ) (R₁ R₂ : E → E) (b w : E) :
    stageResidual α₁ α₂ dt R₁ R₂ b w =
      (w - (α₁ * dt) • R₁ w + (α₂ * dt ^ 2 / 2) • R₂ w) - b := rfl

/-- Equivalent fixed-point form of the HBPC stage equation:
`b + (α₁ * dt) • R₁ w - (α₂ * dt ^ 2 / 2) • R₂ w`. -/
def stageFixedPointMap (α₁ α₂ dt : ℝ) (R₁ R₂ : E → E) (b w : E) : E :=
  b + (α₁ * dt) • R₁ w - (α₂ * dt ^ 2 / 2) • R₂ w

lemma stageFixedPointMap_def (α₁ α₂ dt : ℝ) (R₁ R₂ : E → E) (b w : E) :
    stageFixedPointMap α₁ α₂ dt R₁ R₂ b w =
      b + (α₁ * dt) • R₁ w - (α₂ * dt ^ 2 / 2) • R₂ w := rfl

/-- `w` solves `stageResidual ... b w = 0` iff `w` is a fixed point of `stageFixedPointMap`. -/
@[simp, grind =]
theorem stageResidual_eq_zero_iff {α₁ α₂ dt : ℝ} {R₁ R₂ : E → E} {b w : E} :
    stageResidual α₁ α₂ dt R₁ R₂ b w = 0 ↔ stageFixedPointMap α₁ α₂ dt R₁ R₂ b w = w := by
  rw [stageResidual_def, stageFixedPointMap_def, sub_eq_zero]
  constructor
  · intro h; rw [← h]; module
  · intro h; nth_rw 1 [← h]; module

/-- Limiting two-derivative Hermite–Birkhoff Runge–Kutta stage system:
`w l = w₀ + quadEval T dt R₁ R₂ w l` for every stage `l : Fin s`. -/
def IsLimitingHBRK (T : TwoDerivTableau s) (dt : ℝ) (R₁ R₂ : E → E) (w₀ : E)
    (w : Fin s → E) : Prop :=
  ∀ l : Fin s, w l = w₀ + quadEval T dt (fun j ↦ R₁ (w j)) (fun j ↦ R₂ (w j)) l

lemma isLimitingHBRK_def (T : TwoDerivTableau s) (dt : ℝ) (R₁ R₂ : E → E) (w₀ : E)
    (w : Fin s → E) :
    IsLimitingHBRK T dt R₁ R₂ w₀ w =
      ∀ l : Fin s, w l = w₀ + quadEval T dt (fun j ↦ R₁ (w j)) (fun j ↦ R₂ (w j)) l := rfl

@[simp, grind =]
lemma isLimitingHBRK_iff {T : TwoDerivTableau s} {dt : ℝ} {R₁ R₂ : E → E} {w₀ : E}
    {w : Fin s → E} :
    IsLimitingHBRK T dt R₁ R₂ w₀ w ↔
      ∀ l : Fin s, w l = w₀ + quadEval T dt (fun j ↦ R₁ (w j)) (fun j ↦ R₂ (w j)) l := Iff.rfl

/-- Fixed-point operator on stage arrays `Fin s → E` associated with the limiting HBRK system:
`limitingHBRKMap T dt R₁ R₂ w₀ w l = w₀ + quadEval T dt (fun j ↦ R₁ (w j)) (fun j ↦ R₂ (w j)) l`. -/
def limitingHBRKMap (T : TwoDerivTableau s) (dt : ℝ) (R₁ R₂ : E → E) (w₀ : E)
    (w : Fin s → E) (l : Fin s) : E :=
  w₀ + quadEval T dt (fun j ↦ R₁ (w j)) (fun j ↦ R₂ (w j)) l

lemma limitingHBRKMap_def (T : TwoDerivTableau s) (dt : ℝ) (R₁ R₂ : E → E) (w₀ : E) :
    limitingHBRKMap T dt R₁ R₂ w₀ =
      fun w l ↦ w₀ + quadEval T dt (fun j ↦ R₁ (w j)) (fun j ↦ R₂ (w j)) l := rfl

@[simp, grind =]
lemma limitingHBRKMap_apply (T : TwoDerivTableau s) (dt : ℝ) (R₁ R₂ : E → E) (w₀ : E)
    (w : Fin s → E) (l : Fin s) :
    limitingHBRKMap T dt R₁ R₂ w₀ w l =
      w₀ + quadEval T dt (fun j ↦ R₁ (w j)) (fun j ↦ R₂ (w j)) l := rfl

/-- Fixed-point characterization of `IsLimitingHBRK`: `w` solves `IsLimitingHBRK T dt R₁ R₂ w₀ w`
iff `w` is a fixed point of `limitingHBRKMap T dt R₁ R₂ w₀`. -/
theorem isLimitingHBRK_iff_fixedPoint {T : TwoDerivTableau s} {dt : ℝ} {R₁ R₂ : E → E} {w₀ : E}
    {w : Fin s → E} :
    IsLimitingHBRK T dt R₁ R₂ w₀ w ↔ limitingHBRKMap T dt R₁ R₂ w₀ w = w := by
  rw [isLimitingHBRK_iff]
  constructor
  · intro h
    ext l
    exact (h l).symm
  · intro h l
    exact (congrFun h l).symm

/-- Fourth-order implicit Hermite–Taylor predictor stage equations (`k = 0`) for HBPC:
`w 0 = w₀`, and for each `0 < l.val`, `w l` advances from `w ⟨l.val - 1, _⟩` over
`(T.nodes l - T.nodes ⟨l.val - 1, _⟩) * dt` using `hermiteTwoPointMap`. -/
def IsHbpcPredictor [NeZero s] (T : TwoDerivTableau s) (dt : ℝ) (R₁ R₂ : E → E) (w₀ : E)
    (w : Fin s → E) : Prop :=
  w 0 = w₀ ∧
    ∀ l : Fin s, 0 < l.val →
      let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
      w l = hermiteTwoPointMap ((T.nodes l - T.nodes lPrev) * dt) (w lPrev)
        (R₁ (w lPrev)) (R₂ (w lPrev)) (R₁ (w l)) (R₂ (w l))

lemma isHbpcPredictor_def [NeZero s] (T : TwoDerivTableau s) (dt : ℝ) (R₁ R₂ : E → E) (w₀ : E)
    (w : Fin s → E) :
    IsHbpcPredictor T dt R₁ R₂ w₀ w =
      (w 0 = w₀ ∧
        ∀ l : Fin s, 0 < l.val →
          let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
          w l = hermiteTwoPointMap ((T.nodes l - T.nodes lPrev) * dt) (w lPrev)
            (R₁ (w lPrev)) (R₂ (w lPrev)) (R₁ (w l)) (R₂ (w l))) := rfl

/-- Nonlinear residual characterization of the HBPC predictor stage equations (`α₁ = Δc / 2`,
`α₂ = Δc ^ 2 / 6`). -/
theorem isHbpcPredictor_iff_forall_stageResidual [NeZero s] {T : TwoDerivTableau s} {dt : ℝ}
    {R₁ R₂ : E → E} {w₀ : E} {w : Fin s → E} :
    IsHbpcPredictor T dt R₁ R₂ w₀ w ↔
      w 0 = w₀ ∧
        ∀ l : Fin s, 0 < l.val →
          let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
          let Δc := T.nodes l - T.nodes lPrev
          let α₁ := Δc / 2
          let α₂ := Δc ^ 2 / 6
          let b := w lPrev + (α₁ * dt) • R₁ (w lPrev) + (α₂ * dt ^ 2 / 2) • R₂ (w lPrev)
          stageResidual α₁ α₂ dt R₁ R₂ b (w l) = 0 := by
  rw [isHbpcPredictor_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun l _ ↦ ?_
  dsimp only
  rw [stageResidual_eq_zero_iff, stageFixedPointMap_def, hermiteTwoPointMap_def]
  have h1 :
      (T.nodes l - T.nodes ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩) / 2 * dt =
        (T.nodes l - T.nodes ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩) * dt / 2 :=
    by ring
  have h2 :
      (T.nodes l - T.nodes ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩) ^ 2 / 6 *
          dt ^ 2 / 2 =
        ((T.nodes l - T.nodes ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩) * dt) ^
            2 / 12 := by
    ring
  have h_rhs :
      w ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩ +
          ((T.nodes l - T.nodes ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩) * dt /
              2) •
            (R₁ (w ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩) + R₁ (w l)) +
          (((T.nodes l - T.nodes ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩) * dt) ^
              2 / 12) •
            (R₂ (w ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩) - R₂ (w l)) =
        (w ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩ +
            ((T.nodes l - T.nodes ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩) / 2 *
                dt) •
              R₁ (w ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩) +
            ((T.nodes l - T.nodes ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩) ^ 2 /
                6 * dt ^ 2 / 2) •
              R₂ (w ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩)) +
          ((T.nodes l - T.nodes ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩) / 2 *
              dt) •
            R₁ (w l) -
          ((T.nodes l - T.nodes ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩) ^ 2 / 6 *
              dt ^ 2 / 2) •
            R₂ (w l) := by
    rw [h1, h2]
    module
  rw [h_rhs, eq_comm]

/-- One HBPC correction sweep `wCurr ↦ wNext`: `wNext 0 = w₀`, and for each `0 < l.val`,
`wNext l = w₀ + dt • (R₁ (wNext l) - R₁ (wCurr l))`
`- (dt ^ 2 / 2) • (R₂ (wNext l) - R₂ (wCurr l)) + quadEval ... l`. -/
def IsHbpcCorrectorStep [NeZero s] (T : TwoDerivTableau s) (dt : ℝ) (R₁ R₂ : E → E) (w₀ : E)
    (wCurr wNext : Fin s → E) : Prop :=
  wNext 0 = w₀ ∧
    ∀ l : Fin s, 0 < l.val →
      wNext l = w₀ + dt • (R₁ (wNext l) - R₁ (wCurr l)) -
        (dt ^ 2 / 2) • (R₂ (wNext l) - R₂ (wCurr l)) +
        quadEval T dt (fun j ↦ R₁ (wCurr j)) (fun j ↦ R₂ (wCurr j)) l

lemma isHbpcCorrectorStep_def [NeZero s] (T : TwoDerivTableau s) (dt : ℝ) (R₁ R₂ : E → E)
    (w₀ : E) (wCurr wNext : Fin s → E) :
    IsHbpcCorrectorStep T dt R₁ R₂ w₀ wCurr wNext =
      (wNext 0 = w₀ ∧
        ∀ l : Fin s, 0 < l.val →
          wNext l = w₀ + dt • (R₁ (wNext l) - R₁ (wCurr l)) -
            (dt ^ 2 / 2) • (R₂ (wNext l) - R₂ (wCurr l)) +
            quadEval T dt (fun j ↦ R₁ (wCurr j)) (fun j ↦ R₂ (wCurr j)) l) := rfl

/-- Nonlinear residual characterization of the HBPC corrector stage equation (`α₁ = α₂ = 1`):
`b = w₀ - dt • R₁ (wCurr l) + (dt ^ 2 / 2) • R₂ (wCurr l) + I_l(wCurr)`. -/
theorem isHbpcCorrectorStep_iff_forall_stageResidual [NeZero s] {T : TwoDerivTableau s} {dt : ℝ}
    {R₁ R₂ : E → E} {w₀ : E} {wCurr wNext : Fin s → E} :
    IsHbpcCorrectorStep T dt R₁ R₂ w₀ wCurr wNext ↔
      wNext 0 = w₀ ∧
        ∀ l : Fin s, 0 < l.val →
          let b := w₀ - dt • R₁ (wCurr l) + (dt ^ 2 / 2) • R₂ (wCurr l) +
            quadEval T dt (fun j ↦ R₁ (wCurr j)) (fun j ↦ R₂ (wCurr j)) l
          stageResidual 1 1 dt R₁ R₂ b (wNext l) = 0 := by
  rw [isHbpcCorrectorStep_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun l _ ↦ ?_
  rw [stageResidual_eq_zero_iff, stageFixedPointMap_def]
  simp only [one_mul]
  have h_rhs :
      w₀ + dt • (R₁ (wNext l) - R₁ (wCurr l)) - (dt ^ 2 / 2) • (R₂ (wNext l) - R₂ (wCurr l)) +
          quadEval T dt (fun j ↦ R₁ (wCurr j)) (fun j ↦ R₂ (wCurr j)) l =
        w₀ - dt • R₁ (wCurr l) + (dt ^ 2 / 2) • R₂ (wCurr l) +
            quadEval T dt (fun j ↦ R₁ (wCurr j)) (fun j ↦ R₂ (wCurr j)) l +
          dt • R₁ (wNext l) - (dt ^ 2 / 2) • R₂ (wNext l) := by
    module
  rw [h_rhs, eq_comm]

/-- Fixed-point consistency of the HBPC corrector: when `T.IsExplicitFirstStage`, `w` is a
fixed point `IsHbpcCorrectorStep T dt R₁ R₂ w₀ w w` iff `w` solves the limiting HBRK system
`IsLimitingHBRK T dt R₁ R₂ w₀ w`. -/
theorem isHbpcCorrectorStep_self_iff_isLimitingHBRK [NeZero s] {T : TwoDerivTableau s}
    (hT : T.IsExplicitFirstStage) {dt : ℝ} {R₁ R₂ : E → E} {w₀ : E} {w : Fin s → E} :
    IsHbpcCorrectorStep T dt R₁ R₂ w₀ w w ↔ IsLimitingHBRK T dt R₁ R₂ w₀ w := by
  rw [isHbpcCorrectorStep_def, isLimitingHBRK_def]
  constructor
  · rintro ⟨h0, hpos⟩ l
    rcases Nat.eq_zero_or_pos l.val with hl0 | hlpos
    · have hl : l = 0 := Fin.ext hl0
      subst hl
      simp [h0, quadEval_zero_row hT]
    · have hl := hpos l hlpos
      simpa using hl
  · intro hlim
    refine ⟨?_, fun l _ ↦ ?_⟩
    · simpa [quadEval_zero_row hT] using hlim 0
    · simpa using hlim l

end Module

section Solvability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fundamental stage perturbation inequality: if `R₁` is `L₁`-Lipschitz, `R₂` is `L₂`-Lipschitz,
and `κ := |α₁ * dt| * L₁ + |α₂ * dt ^ 2 / 2| * L₂`, then any two vectors `w₁, w₂` satisfy
`(1 - κ) * ‖w₁ - w₂‖ ≤ ‖(b₁ + stageResidual ... b₁ w₁) - (b₂ + stageResidual ... b₂ w₂)‖`. -/
theorem one_sub_mul_norm_sub_le_of_stageResidual {α₁ α₂ dt L₁ L₂ : ℝ} {R₁ R₂ : E → E}
    (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (b₁ b₂ w₁ w₂ : E) :
    (1 - (|α₁ * dt| * L₁ + |α₂ * dt ^ 2 / 2| * L₂)) * ‖w₁ - w₂‖ ≤
      ‖(b₁ + stageResidual α₁ α₂ dt R₁ R₂ b₁ w₁) -
        (b₂ + stageResidual α₁ α₂ dt R₁ R₂ b₂ w₂)‖ := by
  have hid : ∀ b w : E,
      w = (b + stageResidual α₁ α₂ dt R₁ R₂ b w) +
        ((α₁ * dt) • R₁ w - (α₂ * dt ^ 2 / 2) • R₂ w) := fun b w ↦ by
    rw [stageResidual_def]; module
  have hdiff : w₁ - w₂ =
      ((b₁ + stageResidual α₁ α₂ dt R₁ R₂ b₁ w₁) - (b₂ + stageResidual α₁ α₂ dt R₁ R₂ b₂ w₂)) +
        ((α₁ * dt) • (R₁ w₁ - R₁ w₂) - (α₂ * dt ^ 2 / 2) • (R₂ w₁ - R₂ w₂)) := by
    nth_rw 1 [hid b₁ w₁, hid b₂ w₂]
    module
  have h1 : ‖(α₁ * dt) • (R₁ w₁ - R₁ w₂)‖ ≤ |α₁ * dt| * L₁ * ‖w₁ - w₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLip₁ w₁ w₂) (abs_nonneg _)
  have h2 : ‖(α₂ * dt ^ 2 / 2) • (R₂ w₁ - R₂ w₂)‖ ≤ |α₂ * dt ^ 2 / 2| * L₂ * ‖w₁ - w₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLip₂ w₁ w₂) (abs_nonneg _)
  have htri := hdiff ▸ norm_add_le
    ((b₁ + stageResidual α₁ α₂ dt R₁ R₂ b₁ w₁) - (b₂ + stageResidual α₁ α₂ dt R₁ R₂ b₂ w₂))
    ((α₁ * dt) • (R₁ w₁ - R₁ w₂) - (α₂ * dt ^ 2 / 2) • (R₂ w₁ - R₂ w₂))
  have htri2 := (norm_sub_le _ _).trans (add_le_add h1 h2)
  linarith

/-- Banach contraction property for `stageFixedPointMap α₁ α₂ dt R₁ R₂ b` when
`κ := |α₁ * dt| * L₁ + |α₂ * dt ^ 2 / 2| * L₂ < 1`. -/
theorem contractingWith_stageFixedPointMap {α₁ α₂ dt L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    {R₁ R₂ : E → E} (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hκ : |α₁ * dt| * L₁ + |α₂ * dt ^ 2 / 2| * L₂ < 1) (b : E) :
    ContractingWith
        ⟨|α₁ * dt| * L₁ + |α₂ * dt ^ 2 / 2| * L₂,
          add_nonneg (mul_nonneg (abs_nonneg _) hL₁) (mul_nonneg (abs_nonneg _) hL₂)⟩
        (stageFixedPointMap α₁ α₂ dt R₁ R₂ b) := by
  refine ⟨by exact_mod_cast hκ, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖stageFixedPointMap α₁ α₂ dt R₁ R₂ b u - stageFixedPointMap α₁ α₂ dt R₁ R₂ b v‖ ≤
    (|α₁ * dt| * L₁ + |α₂ * dt ^ 2 / 2| * L₂) * ‖u - v‖
  rw [stageFixedPointMap_def, stageFixedPointMap_def]
  have hsub : (b + (α₁ * dt) • R₁ u - (α₂ * dt ^ 2 / 2) • R₂ u) -
      (b + (α₁ * dt) • R₁ v - (α₂ * dt ^ 2 / 2) • R₂ v) =
      (α₁ * dt) • (R₁ u - R₁ v) - (α₂ * dt ^ 2 / 2) • (R₂ u - R₂ v) := by module
  rw [hsub]
  have h1 : ‖(α₁ * dt) • (R₁ u - R₁ v)‖ ≤ |α₁ * dt| * L₁ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLip₁ u v) (abs_nonneg _)
  have h2 : ‖(α₂ * dt ^ 2 / 2) • (R₂ u - R₂ v)‖ ≤ |α₂ * dt ^ 2 / 2| * L₂ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLip₂ u v) (abs_nonneg _)
  exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

/-- **Existence and uniqueness (`∃!`)** of the solution to `stageResidual α₁ α₂ dt R₁ R₂ b w = 0` on
a real Banach space `E` under `|α₁ * dt| * L₁ + |α₂ * dt ^ 2 / 2| * L₂ < 1`. -/
theorem existsUnique_stageResidual_eq_zero [CompleteSpace E] {α₁ α₂ dt L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁)
    (hL₂ : 0 ≤ L₂) {R₁ R₂ : E → E} (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hκ : |α₁ * dt| * L₁ + |α₂ * dt ^ 2 / 2| * L₂ < 1) (b : E) :
    ∃! w : E, stageResidual α₁ α₂ dt R₁ R₂ b w = 0 := by
  let hc := contractingWith_stageFixedPointMap hL₁ hL₂ hLip₁ hLip₂ hκ b
  refine ⟨hc.fixedPoint _, stageResidual_eq_zero_iff.mpr hc.fixedPoint_isFixedPt, fun y hy ↦ ?_⟩
  have hnorm := one_sub_mul_norm_sub_le_of_stageResidual (α₁ := α₁) (α₂ := α₂) (dt := dt)
    hLip₁ hLip₂ b b y (hc.fixedPoint _)
  rw [hy, stageResidual_eq_zero_iff.mpr hc.fixedPoint_isFixedPt, add_zero, sub_self, norm_zero]
    at hnorm
  have hzero : ‖y - hc.fixedPoint _‖ = 0 := by nlinarith [norm_nonneg (y - hc.fixedPoint _)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Unique Banach fixed-point solver `resolvedStage α₁ α₂ dt R₁ R₂ b` for `stageResidual = 0` when
`stageFixedPointMap` is strictly contracting. -/
def resolvedStage (α₁ α₂ dt : ℝ) (R₁ R₂ : E → E) (b : E) : E :=
  @dite E (∃! w : E, stageResidual α₁ α₂ dt R₁ R₂ b w = 0) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Under the stage contraction condition, `resolvedStage` satisfies `stageResidual = 0`. -/
theorem resolvedStage_spec [CompleteSpace E] {α₁ α₂ dt L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    {R₁ R₂ : E → E} (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hκ : |α₁ * dt| * L₁ + |α₂ * dt ^ 2 / 2| * L₂ < 1) (b : E) :
    stageResidual α₁ α₂ dt R₁ R₂ b (resolvedStage α₁ α₂ dt R₁ R₂ b) = 0 := by
  have hex := existsUnique_stageResidual_eq_zero hL₁ hL₂ hLip₁ hLip₂ hκ b
  unfold resolvedStage
  have heq : @dite E (∃! w : E, stageResidual α₁ α₂ dt R₁ R₂ b w = 0) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ 0) = hex.choose := by
    rw [dite_eq_left]
  rw [heq]
  exact hex.choose_spec.1

variable {s : ℕ}

/-- Banach contraction property for `limitingHBRKMap T dt R₁ R₂ w₀` on `Fin s → E` when
`α_q := T.rowSumNorm1 * |dt| * L₁ + T.rowSumNorm2 * dt ^ 2 * L₂ < 1`. -/
theorem contractingWith_limitingHBRKMap {T : TwoDerivTableau s} {dt L₁ L₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) {R₁ R₂ : E → E}
    (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hα : T.rowSumNorm1 * |dt| * L₁ + T.rowSumNorm2 * dt ^ 2 * L₂ < 1) (w₀ : E) :
    ContractingWith
        ⟨T.rowSumNorm1 * |dt| * L₁ + T.rowSumNorm2 * dt ^ 2 * L₂,
          add_nonneg (mul_nonneg (mul_nonneg T.rowSumNorm1_nonneg (abs_nonneg _)) hL₁)
            (mul_nonneg (mul_nonneg T.rowSumNorm2_nonneg (sq_nonneg _)) hL₂)⟩
        (limitingHBRKMap T dt R₁ R₂ w₀) := by
  refine ⟨by exact_mod_cast hα, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hα0 : 0 ≤ T.rowSumNorm1 * |dt| * L₁ + T.rowSumNorm2 * dt ^ 2 * L₂ :=
    add_nonneg (mul_nonneg (mul_nonneg T.rowSumNorm1_nonneg (abs_nonneg _)) hL₁)
      (mul_nonneg (mul_nonneg T.rowSumNorm2_nonneg (sq_nonneg _)) hL₂)
  change ‖limitingHBRKMap T dt R₁ R₂ w₀ u - limitingHBRKMap T dt R₁ R₂ w₀ v‖ ≤
    (T.rowSumNorm1 * |dt| * L₁ + T.rowSumNorm2 * dt ^ 2 * L₂) * ‖u - v‖
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hα0 (norm_nonneg _))]
  intro l
  have hsub : limitingHBRKMap T dt R₁ R₂ w₀ u l - limitingHBRKMap T dt R₁ R₂ w₀ v l =
      dt • ∑ j : Fin s, T.weights1 l j • (R₁ (u j) - R₁ (v j)) +
        dt ^ 2 • ∑ j : Fin s, T.weights2 l j • (R₂ (u j) - R₂ (v j)) := by
    simp only [limitingHBRKMap_apply, quadEval_def, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [Pi.sub_apply, hsub]
  have h1 : ‖dt • ∑ j : Fin s, T.weights1 l j • (R₁ (u j) - R₁ (v j))‖ ≤
      T.rowSumNorm1 * |dt| * L₁ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hs1 : ‖∑ j : Fin s, T.weights1 l j • (R₁ (u j) - R₁ (v j))‖ ≤
        T.rowSumNorm1 * (L₁ * ‖u - v‖) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : Fin s, ‖T.weights1 l j • (R₁ (u j) - R₁ (v j))‖
          ≤ ∑ j : Fin s, |T.weights1 l j| * (L₁ * ‖u - v‖) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left
                ((hLip₁ _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - v) j) hL₁))
                (abs_nonneg _)
        _ = T.rowWeightNorm1 l * (L₁ * ‖u - v‖) := by rw [← Finset.sum_mul]; rfl
        _ ≤ T.rowSumNorm1 * (L₁ * ‖u - v‖) :=
              mul_le_mul_of_nonneg_right (T.rowWeightNorm1_le_rowSumNorm1 l)
                (mul_nonneg hL₁ (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)).trans_eq (by ring)
  have h2 : ‖dt ^ 2 • ∑ j : Fin s, T.weights2 l j • (R₂ (u j) - R₂ (v j))‖ ≤
      T.rowSumNorm2 * dt ^ 2 * L₂ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_pow, sq_abs]
    have hs2 : ‖∑ j : Fin s, T.weights2 l j • (R₂ (u j) - R₂ (v j))‖ ≤
        T.rowSumNorm2 * (L₂ * ‖u - v‖) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : Fin s, ‖T.weights2 l j • (R₂ (u j) - R₂ (v j))‖
          ≤ ∑ j : Fin s, |T.weights2 l j| * (L₂ * ‖u - v‖) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left
                ((hLip₂ _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - v) j) hL₂))
                (abs_nonneg _)
        _ = T.rowWeightNorm2 l * (L₂ * ‖u - v‖) := by rw [← Finset.sum_mul]; rfl
        _ ≤ T.rowSumNorm2 * (L₂ * ‖u - v‖) :=
              mul_le_mul_of_nonneg_right (T.rowWeightNorm2_le_rowSumNorm2 l)
                (mul_nonneg hL₂ (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)).trans_eq (by ring)
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

/-- **Existence and uniqueness (`∃!`)** of the limiting HBRK stage array solving
`IsLimitingHBRK T dt R₁ R₂ w₀` on a real Banach space `E` under
`T.rowSumNorm1 * |dt| * L₁ + T.rowSumNorm2 * dt ^ 2 * L₂ < 1`. -/
theorem existsUnique_isLimitingHBRK [CompleteSpace E] {T : TwoDerivTableau s} {dt L₁ L₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) {R₁ R₂ : E → E}
    (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hα : T.rowSumNorm1 * |dt| * L₁ + T.rowSumNorm2 * dt ^ 2 * L₂ < 1) (w₀ : E) :
    ∃! w : Fin s → E, IsLimitingHBRK T dt R₁ R₂ w₀ w := by
  let hc := contractingWith_limitingHBRKMap (T := T) (dt := dt) hL₁ hL₂ hLip₁ hLip₂ hα w₀
  refine ⟨hc.fixedPoint _, isLimitingHBRK_iff_fixedPoint.mpr hc.fixedPoint_isFixedPt, fun w hw ↦ ?_⟩
  exact hc.fixedPoint_unique (isLimitingHBRK_iff_fixedPoint.mp hw)

/-- Unique Banach fixed-point solver `resolvedLimitingHBRK T dt R₁ R₂ w₀` for the limiting HBRK
stage system `IsLimitingHBRK`. -/
def resolvedLimitingHBRK (T : TwoDerivTableau s) (dt : ℝ) (R₁ R₂ : E → E)
    (w₀ : E) : Fin s → E :=
  @dite (Fin s → E) (∃! w : Fin s → E, IsLimitingHBRK T dt R₁ R₂ w₀ w) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Under the limiting HBRK contraction condition, `resolvedLimitingHBRK` solves
`IsLimitingHBRK`. -/
theorem isLimitingHBRK_resolvedLimitingHBRK [CompleteSpace E] {T : TwoDerivTableau s}
    {dt L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) {R₁ R₂ : E → E}
    (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hα : T.rowSumNorm1 * |dt| * L₁ + T.rowSumNorm2 * dt ^ 2 * L₂ < 1) (w₀ : E) :
    IsLimitingHBRK T dt R₁ R₂ w₀ (resolvedLimitingHBRK T dt R₁ R₂ w₀) := by
  have hex := existsUnique_isLimitingHBRK hL₁ hL₂ hLip₁ hLip₂ hα w₀
  unfold resolvedLimitingHBRK
  have heq : @dite (Fin s → E) (∃! w : Fin s → E, IsLimitingHBRK T dt R₁ R₂ w₀ w)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) = hex.choose := by
    rw [dite_eq_left]
  rw [heq]
  exact hex.choose_spec.1

/-- Uniqueness identification: any limiting HBRK solution equals `resolvedLimitingHBRK`. -/
theorem eq_resolvedLimitingHBRK_of_isLimitingHBRK [CompleteSpace E] {T : TwoDerivTableau s}
    {dt L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) {R₁ R₂ : E → E}
    (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hα : T.rowSumNorm1 * |dt| * L₁ + T.rowSumNorm2 * dt ^ 2 * L₂ < 1) {w₀ : E}
    {w : Fin s → E} (hw : IsLimitingHBRK T dt R₁ R₂ w₀ w) :
    w = resolvedLimitingHBRK T dt R₁ R₂ w₀ := by
  have hex := existsUnique_isLimitingHBRK hL₁ hL₂ hLip₁ hLip₂ hα w₀
  have hspec := isLimitingHBRK_resolvedLimitingHBRK hL₁ hL₂ hLip₁ hLip₂ hα w₀
  exact (hex.unique hw hspec)

/-- Constructive sequential HBPC predictor stages `resolvedPredictor T dt R₁ R₂ w₀` computed by
forward recursion `i = 0, 1, ..., s - 1` using `resolvedStage`. -/
def resolvedPredictor (T : TwoDerivTableau s) (dt : ℝ)
    (R₁ R₂ : E → E) (w₀ : E) : Fin s → E
  | i =>
    if hi : i.val = 0 then w₀
    else
      let iPrev : Fin s := ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
      let wPrev := resolvedPredictor T dt R₁ R₂ w₀ iPrev
      let Δc := T.nodes i - T.nodes iPrev
      let α₁ := Δc / 2
      let α₂ := Δc ^ 2 / 6
      let b := wPrev + (α₁ * dt) • R₁ wPrev + (α₂ * dt ^ 2 / 2) • R₂ wPrev
      resolvedStage α₁ α₂ dt R₁ R₂ b
termination_by i => i.val
decreasing_by
  exact Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.zero_lt_one

lemma resolvedPredictor_zero [NeZero s] (T : TwoDerivTableau s) (dt : ℝ)
    (R₁ R₂ : E → E) (w₀ : E) :
    resolvedPredictor T dt R₁ R₂ w₀ 0 = w₀ := by
  rw [resolvedPredictor.eq_1]
  simp

lemma resolvedPredictor_succ (T : TwoDerivTableau s) (dt : ℝ)
    (R₁ R₂ : E → E) (w₀ : E) (l : Fin s) (hl : 0 < l.val) :
    resolvedPredictor T dt R₁ R₂ w₀ l =
      let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
      let wPrev := resolvedPredictor T dt R₁ R₂ w₀ lPrev
      let Δc := T.nodes l - T.nodes lPrev
      let α₁ := Δc / 2
      let α₂ := Δc ^ 2 / 6
      let b := wPrev + (α₁ * dt) • R₁ wPrev + (α₂ * dt ^ 2 / 2) • R₂ wPrev
      resolvedStage α₁ α₂ dt R₁ R₂ b := by
  rw [resolvedPredictor.eq_1]
  simp [hl.ne']

/-- Under substep contraction conditions, `resolvedPredictor` solves `IsHbpcPredictor`. -/
theorem isHbpcPredictor_resolvedPredictor [CompleteSpace E] [NeZero s] {T : TwoDerivTableau s}
    {dt L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) {R₁ R₂ : E → E}
    (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hκ : ∀ l : Fin s, 0 < l.val →
      let lPrev : Fin s := ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩
      let Δc := T.nodes l - T.nodes lPrev
      |(Δc / 2) * dt| * L₁ + |(Δc ^ 2 / 6) * dt ^ 2 / 2| * L₂ < 1)
    (w₀ : E) :
    IsHbpcPredictor T dt R₁ R₂ w₀ (resolvedPredictor T dt R₁ R₂ w₀) := by
  rw [isHbpcPredictor_iff_forall_stageResidual]
  refine ⟨resolvedPredictor_zero T dt R₁ R₂ w₀, fun l hl ↦ ?_⟩
  rw [resolvedPredictor_succ T dt R₁ R₂ w₀ l hl]
  exact resolvedStage_spec hL₁ hL₂ hLip₁ hLip₂ (hκ l hl) _

/-- Constructive one-sweep HBPC corrector operator `resolvedCorrectorStep T dt R₁ R₂ w₀ wCurr`. -/
def resolvedCorrectorStep (T : TwoDerivTableau s) (dt : ℝ)
    (R₁ R₂ : E → E) (w₀ : E) (wCurr : Fin s → E) (l : Fin s) : E :=
  if l.val = 0 then w₀
  else
    let b := w₀ - dt • R₁ (wCurr l) + (dt ^ 2 / 2) • R₂ (wCurr l) +
      quadEval T dt (fun j ↦ R₁ (wCurr j)) (fun j ↦ R₂ (wCurr j)) l
    resolvedStage 1 1 dt R₁ R₂ b

lemma resolvedCorrectorStep_def (T : TwoDerivTableau s) (dt : ℝ)
    (R₁ R₂ : E → E) (w₀ : E) (wCurr : Fin s → E) (l : Fin s) :
    resolvedCorrectorStep T dt R₁ R₂ w₀ wCurr l =
      if l.val = 0 then w₀
      else
        let b := w₀ - dt • R₁ (wCurr l) + (dt ^ 2 / 2) • R₂ (wCurr l) +
          quadEval T dt (fun j ↦ R₁ (wCurr j)) (fun j ↦ R₂ (wCurr j)) l
        resolvedStage 1 1 dt R₁ R₂ b := rfl

@[simp, grind =]
lemma resolvedCorrectorStep_zero [NeZero s] (T : TwoDerivTableau s) (dt : ℝ)
    (R₁ R₂ : E → E) (w₀ : E) (wCurr : Fin s → E) :
    resolvedCorrectorStep T dt R₁ R₂ w₀ wCurr 0 = w₀ := by
  simp [resolvedCorrectorStep_def]

lemma resolvedCorrectorStep_succ (T : TwoDerivTableau s) (dt : ℝ)
    (R₁ R₂ : E → E) (w₀ : E) (wCurr : Fin s → E) (l : Fin s) (hl : 0 < l.val) :
    resolvedCorrectorStep T dt R₁ R₂ w₀ wCurr l =
      let b := w₀ - dt • R₁ (wCurr l) + (dt ^ 2 / 2) • R₂ (wCurr l) +
        quadEval T dt (fun j ↦ R₁ (wCurr j)) (fun j ↦ R₂ (wCurr j)) l
      resolvedStage 1 1 dt R₁ R₂ b := by
  simp [resolvedCorrectorStep_def, hl.ne']

/-- Under corrector contraction `|dt| * L₁ + |dt ^ 2 / 2| * L₂ < 1`, `resolvedCorrectorStep`
solves `IsHbpcCorrectorStep`. -/
theorem isHbpcCorrectorStep_resolvedCorrectorStep [CompleteSpace E] [NeZero s]
    {T : TwoDerivTableau s} {dt L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) {R₁ R₂ : E → E}
    (hLip₁ : ∀ u v : E, ‖R₁ u - R₁ v‖ ≤ L₁ * ‖u - v‖)
    (hLip₂ : ∀ u v : E, ‖R₂ u - R₂ v‖ ≤ L₂ * ‖u - v‖)
    (hκ : |dt| * L₁ + |dt ^ 2 / 2| * L₂ < 1) (w₀ : E) (wCurr : Fin s → E) :
    IsHbpcCorrectorStep T dt R₁ R₂ w₀ wCurr
      (resolvedCorrectorStep T dt R₁ R₂ w₀ wCurr) := by
  rw [isHbpcCorrectorStep_iff_forall_stageResidual]
  refine ⟨resolvedCorrectorStep_zero T dt R₁ R₂ w₀ wCurr, fun l hl ↦ ?_⟩
  rw [resolvedCorrectorStep_succ T dt R₁ R₂ w₀ wCurr l hl]
  exact resolvedStage_spec hL₁ hL₂ hLip₁ hLip₂ (by simpa using hκ) _

/-- Iterated HBPC stage vector after `k` correction sweeps starting from `resolvedPredictor`. -/
def resolvedCorrectorIter (T : TwoDerivTableau s) (dt : ℝ)
    (R₁ R₂ : E → E) (k : ℕ) (w₀ : E) : Fin s → E :=
  (resolvedCorrectorStep T dt R₁ R₂ w₀)^[k] (resolvedPredictor T dt R₁ R₂ w₀)

lemma resolvedCorrectorIter_def (T : TwoDerivTableau s) (dt : ℝ)
    (R₁ R₂ : E → E) (k : ℕ) (w₀ : E) :
    resolvedCorrectorIter T dt R₁ R₂ k w₀ =
      (resolvedCorrectorStep T dt R₁ R₂ w₀)^[k] (resolvedPredictor T dt R₁ R₂ w₀) := rfl

@[simp, grind =]
lemma resolvedCorrectorIter_zero (T : TwoDerivTableau s) (dt : ℝ)
    (R₁ R₂ : E → E) (w₀ : E) :
    resolvedCorrectorIter T dt R₁ R₂ 0 w₀ = resolvedPredictor T dt R₁ R₂ w₀ := rfl

@[simp, grind =]
lemma resolvedCorrectorIter_succ (T : TwoDerivTableau s) (dt : ℝ)
    (R₁ R₂ : E → E) (k : ℕ) (w₀ : E) :
    resolvedCorrectorIter T dt R₁ R₂ (k + 1) w₀ =
      resolvedCorrectorStep T dt R₁ R₂ w₀ (resolvedCorrectorIter T dt R₁ R₂ k w₀) :=
  Function.iterate_succ_apply' _ k _

/-- Constructive HBPC one-step map reading out the final stage `s - 1` after `k` corrections. -/
def resolvedStep [NeZero s] (T : TwoDerivTableau s) (R₁ R₂ : E → E) (k : ℕ)
    (dt : ℝ) (w₀ : E) : E :=
  resolvedCorrectorIter T dt R₁ R₂ k w₀ ⟨s - 1, Nat.sub_lt (NeZero.pos s) Nat.zero_lt_one⟩

lemma resolvedStep_def [NeZero s] (T : TwoDerivTableau s) (R₁ R₂ : E → E) (k : ℕ)
    (dt : ℝ) (w₀ : E) :
    resolvedStep T R₁ R₂ k dt w₀ =
      resolvedCorrectorIter T dt R₁ R₂ k w₀ ⟨s - 1, Nat.sub_lt (NeZero.pos s) Nat.zero_lt_one⟩ :=
  rfl

end Solvability

end StageEquations

end HermiteBirkhoff
