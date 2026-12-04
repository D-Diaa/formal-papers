module

public import PaperLib.Optimization.Control.StochasticH2HInfty.Stability
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Coupled Stochastic Generalized Algebraic Riccati Equations and Recursions

Definitions and structural invariants for the coupled generalized algebraic Riccati equations
(GAREs) and finite-horizon coupled Riccati / Value Iteration recursion arising in
infinite-horizon stochastic $H_2/H_\infty$ control, formalized in Lean with standard Lean axioms:

1. **Coupled GARE operators and gain maps**: `Matrix.gareDelta1`, `Matrix.gareDelta2`,
   `Matrix.gareCoupledBlock`, `Matrix.gareCoupledRHS`, `Matrix.gareGainPair`,
   `Matrix.gareGain1`, `Matrix.gareGain2`.
2. **Finite-horizon coupled Riccati recursion and solution predicates**:
   `Matrix.stochH2HInftyStep`, `Matrix.stochH2HInftyIter`, `Matrix.IsWellDefinedCoupledGARE`,
   `Matrix.IsCoupledGARE`, `Matrix.IsStabilizingCoupledGARE`.
3. **Algebraic block equivalence and completion-of-squares identities**:
   `Matrix.coupledGainEq_iff_blockSystem`, `Matrix.gareGain_spec`, and
   `Matrix.stochClosedLoopOp_riccati_identities`.
4. **Unconditional symmetry and semidefiniteness invariants along the recursion**:
   `Matrix.isSymm_stochH2HInftyIter`, `Matrix.posSemidef_stochH2HInftyIter_snd` ($P_2^{(i)} \ge 0$),
   `Matrix.posSemidef_stochH2HInftyIter_add` ($P_1^{(i)} + P_2^{(i)} \ge 0$), and
   `Matrix.neg_posSemidef_stochH2HInftyIter_fst` ($P_1^{(i)} \le 0$).

## Main declarations

- `Matrix.gareDelta1`, `Matrix.gareDelta2`, `Matrix.gareCoupledBlock`, `Matrix.gareCoupledRHS`,
  `Matrix.gareGainPair`, `Matrix.gareGain1`, `Matrix.gareGain2`.
- `Matrix.stochH2HInftyStep`, `Matrix.stochH2HInftyIter`, `Matrix.IsWellDefinedCoupledGARE`,
  `Matrix.IsCoupledGARE`, `Matrix.IsStabilizingCoupledGARE`.
- `Matrix.coupledGainEq_iff_blockSystem`, `Matrix.gareGain_spec`,
  `Matrix.stochClosedLoopOp_riccati_identities`.
- `Matrix.isSymm_stochH2HInftyIter`, `Matrix.posSemidef_stochH2HInftyIter_snd`,
  `Matrix.posSemidef_stochH2HInftyIter_add`, `Matrix.neg_posSemidef_stochH2HInftyIter_fst`.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section PrivateHelpers

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) :
    (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma isSymm_rect_transpose_mul_self {n m : Type*} [Fintype n] (M : Matrix n m ℝ) :
    (Mᵀ * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose]

private lemma posSemidef_transpose_mul_self {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) : (Mᵀ * M).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M

end PrivateHelpers

/-! ### Coupled GARE operators, gain maps, and finite-horizon recursion -/

section CoupledGAREDefs

variable {n m₁ m₂ p : Type*}

/-- Disturbance Hessian block $\Delta_1(P_1) = \gamma^2 I + C_1^\top P_1 C_1 + C_2^\top P_1 C_2$. -/
def gareDelta1 [Fintype n] [DecidableEq m₂]
    (C₁ C₂ : Matrix n m₂ ℝ) (γ : ℝ) (P₁ : Matrix n n ℝ) : Matrix m₂ m₂ ℝ :=
  (γ ^ 2) • 1 + C₁ᵀ * P₁ * C₁ + C₂ᵀ * P₁ * C₂

/-- Definitional formula for `Matrix.gareDelta1`. -/
theorem gareDelta1_def [Fintype n] [DecidableEq m₂]
    (C₁ C₂ : Matrix n m₂ ℝ) (γ : ℝ) (P₁ : Matrix n n ℝ) :
    gareDelta1 C₁ C₂ γ P₁ = (γ ^ 2) • 1 + C₁ᵀ * P₁ * C₁ + C₂ᵀ * P₁ * C₂ := rfl

/-- Entrywise evaluation of `Matrix.gareDelta1`. -/
@[simp, grind =]
lemma gareDelta1_apply [Fintype n] [DecidableEq m₂]
    (C₁ C₂ : Matrix n m₂ ℝ) (γ : ℝ) (P₁ : Matrix n n ℝ) (i j : m₂) :
    gareDelta1 C₁ C₂ γ P₁ i j =
      ((γ ^ 2) • (1 : Matrix m₂ m₂ ℝ) + C₁ᵀ * P₁ * C₁ + C₂ᵀ * P₁ * C₂) i j := rfl

/-- Symmetry of `Matrix.gareDelta1` when `P₁` is symmetric. -/
theorem isSymm_gareDelta1 [Fintype n] [DecidableEq m₂]
    (C₁ C₂ : Matrix n m₂ ℝ) (γ : ℝ) {P₁ : Matrix n n ℝ} (hP₁ : P₁.IsSymm) :
    (gareDelta1 C₁ C₂ γ P₁).IsSymm :=
  ((isSymm_one.smul _).add (isSymm_transpose_mul_mul C₁ hP₁)).add
    (isSymm_transpose_mul_mul C₂ hP₁)

/-- Control Hessian block $\Delta_2(P_2) = I + B_1^\top P_2 B_1$. -/
def gareDelta2 [Fintype n] [DecidableEq m₁]
    (B₁ : Matrix n m₁ ℝ) (P₂ : Matrix n n ℝ) : Matrix m₁ m₁ ℝ :=
  1 + B₁ᵀ * P₂ * B₁

/-- Definitional formula for `Matrix.gareDelta2`. -/
theorem gareDelta2_def [Fintype n] [DecidableEq m₁]
    (B₁ : Matrix n m₁ ℝ) (P₂ : Matrix n n ℝ) :
    gareDelta2 B₁ P₂ = 1 + B₁ᵀ * P₂ * B₁ := rfl

/-- Entrywise evaluation of `Matrix.gareDelta2`. -/
@[simp, grind =]
lemma gareDelta2_apply [Fintype n] [DecidableEq m₁]
    (B₁ : Matrix n m₁ ℝ) (P₂ : Matrix n n ℝ) (i j : m₁) :
    gareDelta2 B₁ P₂ i j = ((1 : Matrix m₁ m₁ ℝ) + B₁ᵀ * P₂ * B₁) i j := rfl

/-- Symmetry of `Matrix.gareDelta2` when `P₂` is symmetric. -/
theorem isSymm_gareDelta2 [Fintype n] [DecidableEq m₁]
    (B₁ : Matrix n m₁ ℝ) {P₂ : Matrix n n ℝ} (hP₂ : P₂.IsSymm) :
    (gareDelta2 B₁ P₂).IsSymm :=
  isSymm_one.add (isSymm_transpose_mul_mul B₁ hP₂)

/-- Positive definiteness of `Matrix.gareDelta2` whenever `P₂` is positive semidefinite. -/
theorem posDef_gareDelta2 [Fintype n] [Finite m₁] [DecidableEq m₁]
    (B₁ : Matrix n m₁ ℝ) {P₂ : Matrix n n ℝ} (hP₂ : P₂.PosSemidef) :
    (gareDelta2 B₁ P₂).PosDef := by
  cases nonempty_fintype m₁
  exact PosDef.one.add_posSemidef (posSemidef_transpose_mul_mul B₁ hP₂)

/-- Coupled $(m_2 + m_1) \times (m_2 + m_1)$ block matrix in the coupled GARE system:
\[
  \begin{bmatrix}
    \Delta_1(P_1) & C_1^\top P_1 B_1 \\
    B_1^\top P_2 C_1 & \Delta_2(P_2)
  \end{bmatrix}.
\] -/
def gareCoupledBlock [Fintype n] [DecidableEq m₁] [DecidableEq m₂]
    (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ) (γ : ℝ)
    (P₁ P₂ : Matrix n n ℝ) : Matrix (m₂ ⊕ m₁) (m₂ ⊕ m₁) ℝ :=
  fromBlocks (gareDelta1 C₁ C₂ γ P₁) (C₁ᵀ * P₁ * B₁) (B₁ᵀ * P₂ * C₁) (gareDelta2 B₁ P₂)

/-- Definitional formula for `Matrix.gareCoupledBlock`. -/
theorem gareCoupledBlock_def [Fintype n] [DecidableEq m₁] [DecidableEq m₂]
    (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ) (γ : ℝ)
    (P₁ P₂ : Matrix n n ℝ) :
    gareCoupledBlock B₁ C₁ C₂ γ P₁ P₂ =
      fromBlocks (gareDelta1 C₁ C₂ γ P₁) (C₁ᵀ * P₁ * B₁) (B₁ᵀ * P₂ * C₁)
        (gareDelta2 B₁ P₂) := rfl

/-- Coupled right-hand side matrix:
\[
  \begin{bmatrix}
    C_1^\top P_1 A_1 + C_2^\top P_1 A_2 \\
    B_1^\top P_2 A_1
  \end{bmatrix}.
\] -/
def gareCoupledRHS [Fintype n]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (P₁ P₂ : Matrix n n ℝ) : Matrix (m₂ ⊕ m₁) n ℝ :=
  fromRows (C₁ᵀ * P₁ * A₁ + C₂ᵀ * P₁ * A₂) (B₁ᵀ * P₂ * A₁)

/-- Definitional formula for `Matrix.gareCoupledRHS`. -/
theorem gareCoupledRHS_def [Fintype n]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ)
    (P₁ P₂ : Matrix n n ℝ) :
    gareCoupledRHS A₁ A₂ B₁ C₁ C₂ P₁ P₂ =
      fromRows (C₁ᵀ * P₁ * A₁ + C₂ᵀ * P₁ * A₂) (B₁ᵀ * P₂ * A₁) := rfl

/-- Stacked feedback gain pair $\begin{bmatrix} K_1 \\ K_2 \end{bmatrix}$ computed from
`(P₁, P₂)`. -/
noncomputable def gareGainPair [Fintype n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (γ : ℝ) (P₁ P₂ : Matrix n n ℝ) : Matrix (m₂ ⊕ m₁) n ℝ :=
  -((gareCoupledBlock B₁ C₁ C₂ γ P₁ P₂)⁻¹ * gareCoupledRHS A₁ A₂ B₁ C₁ C₂ P₁ P₂)

/-- Definitional formula for `Matrix.gareGainPair`. -/
theorem gareGainPair_def [Fintype n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (γ : ℝ) (P₁ P₂ : Matrix n n ℝ) :
    gareGainPair A₁ A₂ B₁ C₁ C₂ γ P₁ P₂ =
      -((gareCoupledBlock B₁ C₁ C₂ γ P₁ P₂)⁻¹ * gareCoupledRHS A₁ A₂ B₁ C₁ C₂ P₁ P₂) := rfl

/-- Worst-case disturbance gain $K_1 \in M_{m_2 \times n}(\mathbb{R})$ extracted from `(P₁, P₂)`. -/
noncomputable def gareGain1 [Fintype n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (γ : ℝ) (P₁ P₂ : Matrix n n ℝ) : Matrix m₂ n ℝ :=
  toRows₁ (gareGainPair A₁ A₂ B₁ C₁ C₂ γ P₁ P₂)

/-- Definitional formula for `Matrix.gareGain1`. -/
theorem gareGain1_def [Fintype n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (γ : ℝ) (P₁ P₂ : Matrix n n ℝ) :
    gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁ P₂ = toRows₁ (gareGainPair A₁ A₂ B₁ C₁ C₂ γ P₁ P₂) := rfl

/-- Optimal control gain $K_2 \in M_{m_1 \times n}(\mathbb{R})$ extracted from `(P₁, P₂)`. -/
noncomputable def gareGain2 [Fintype n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (γ : ℝ) (P₁ P₂ : Matrix n n ℝ) : Matrix m₁ n ℝ :=
  toRows₂ (gareGainPair A₁ A₂ B₁ C₁ C₂ γ P₁ P₂)

/-- Definitional formula for `Matrix.gareGain2`. -/
theorem gareGain2_def [Fintype n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (γ : ℝ) (P₁ P₂ : Matrix n n ℝ) :
    gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁ P₂ = toRows₂ (gareGainPair A₁ A₂ B₁ C₁ C₂ γ P₁ P₂) := rfl

/-- Single step of the zero-initialized coupled stochastic $H_2/H_\infty$ Riccati / Value
Iteration recursion mapping `(P₁, P₂)` to `(P₁⁺, P₂⁺)`. -/
noncomputable def stochH2HInftyStep [Fintype n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (Q : Matrix n n ℝ) (γ : ℝ)
    (P₁ P₂ : Matrix n n ℝ) : Matrix n n ℝ × Matrix n n ℝ :=
  let K₁ := gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁ P₂
  let K₂ := gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁ P₂
  (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ K₁ K₂ - Q - K₂ᵀ * K₂ + (γ ^ 2) • (K₁ᵀ * K₁),
   stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ K₂ + Q + K₂ᵀ * K₂)

/-- Definitional formula for `Matrix.stochH2HInftyStep`. -/
theorem stochH2HInftyStep_def [Fintype n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (Q : Matrix n n ℝ) (γ : ℝ) (P₁ P₂ : Matrix n n ℝ) :
    stochH2HInftyStep A₁ A₂ B₁ C₁ C₂ Q γ P₁ P₂ =
      let K₁ := gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁ P₂
      let K₂ := gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁ P₂
      (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ K₁ K₂ - Q - K₂ᵀ * K₂ + (γ ^ 2) • (K₁ᵀ * K₁),
       stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ K₂ + Q + K₂ᵀ * K₂) := rfl

/-- Zero-initialized coupled stochastic $H_2/H_\infty$ Value Iteration sequence `(P₁^(i), P₂^(i))`.
-/
noncomputable def stochH2HInftyIter [Fintype n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (Q : Matrix n n ℝ) (γ : ℝ) : ℕ → Matrix n n ℝ × Matrix n n ℝ
  | 0 => (0, 0)
  | i + 1 =>
      let prev := stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i
      stochH2HInftyStep A₁ A₂ B₁ C₁ C₂ Q γ prev.1 prev.2

/-- Value at `i = 0` of `Matrix.stochH2HInftyIter`. -/
@[simp]
lemma stochH2HInftyIter_zero [Fintype n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (Q : Matrix n n ℝ) (γ : ℝ) :
    stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ 0 = (0, 0) := rfl

/-- Step relation at `i + 1` of `Matrix.stochH2HInftyIter`. -/
@[simp]
lemma stochH2HInftyIter_succ [Fintype n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (Q : Matrix n n ℝ) (γ : ℝ) (i : ℕ) :
    stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ (i + 1) =
      let prev := stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i
      stochH2HInftyStep A₁ A₂ B₁ C₁ C₂ Q γ prev.1 prev.2 := rfl

/-- Regularity / well-definedness condition at `(P₁, P₂)`: $\Delta_1(P_1) > 0$,
$\Delta_2(P_2) > 0$, and the coupled gain matrix `gareCoupledBlock` has unit determinant. -/
def IsWellDefinedCoupledGARE [Fintype n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂]
    (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ) (γ : ℝ)
    (P₁ P₂ : Matrix n n ℝ) : Prop :=
  (gareDelta1 C₁ C₂ γ P₁).PosDef ∧
    (gareDelta2 B₁ P₂).PosDef ∧
    IsUnit (gareCoupledBlock B₁ C₁ C₂ γ P₁ P₂).det

/-- Definitional formula for `Matrix.IsWellDefinedCoupledGARE`. -/
theorem isWellDefinedCoupledGARE_def [Fintype n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂]
    (B₁ : Matrix n m₁ ℝ) (C₁ C₂ : Matrix n m₂ ℝ) (γ : ℝ)
    (P₁ P₂ : Matrix n n ℝ) :
    IsWellDefinedCoupledGARE B₁ C₁ C₂ γ P₁ P₂ =
      ((gareDelta1 C₁ C₂ γ P₁).PosDef ∧ (gareDelta2 B₁ P₂).PosDef ∧
        IsUnit (gareCoupledBlock B₁ C₁ C₂ γ P₁ P₂).det) := rfl

/-- Solution predicate for the coupled generalized algebraic Riccati equations (GAREs)
of infinite-horizon stochastic $H_2/H_\infty$ control. -/
def IsCoupledGARE [Fintype n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (C : Matrix p n ℝ) (γ : ℝ)
    (P₁ : Matrix n n ℝ) (K₁ : Matrix m₂ n ℝ)
    (P₂ : Matrix n n ℝ) (K₂ : Matrix m₁ n ℝ) : Prop :=
  let Q := Cᵀ * C
  let M₁ := (A₁ + B₁ * K₂)ᵀ * P₁ * C₁ + A₂ᵀ * P₁ * C₂
  let Δ₁ := gareDelta1 C₁ C₂ γ P₁
  let M₂ := (A₁ + C₁ * K₁)ᵀ * P₂ * B₁
  let Δ₂ := gareDelta2 B₁ P₂
  P₁.IsSymm ∧ P₂.IsSymm ∧
    IsWellDefinedCoupledGARE B₁ C₁ C₂ γ P₁ P₂ ∧
    -P₁ + (A₁ + B₁ * K₂)ᵀ * P₁ * (A₁ + B₁ * K₂) - Q + A₂ᵀ * P₁ * A₂ -
      K₂ᵀ * K₂ - M₁ * Δ₁⁻¹ * M₁ᵀ = 0 ∧
    -P₂ + (A₁ + C₁ * K₁)ᵀ * P₂ * (A₁ + C₁ * K₁) + Q +
      (A₂ + C₂ * K₁)ᵀ * P₂ * (A₂ + C₂ * K₁) - M₂ * Δ₂⁻¹ * M₂ᵀ = 0 ∧
    K₁ = -Δ₁⁻¹ * M₁ᵀ ∧
    K₂ = -Δ₂⁻¹ * M₂ᵀ

/-- Definitional formula for `Matrix.IsCoupledGARE`. -/
theorem isCoupledGARE_def [Fintype n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (C : Matrix p n ℝ) (γ : ℝ)
    (P₁ : Matrix n n ℝ) (K₁ : Matrix m₂ n ℝ)
    (P₂ : Matrix n n ℝ) (K₂ : Matrix m₁ n ℝ) :
    IsCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁ K₁ P₂ K₂ =
      (let Q := Cᵀ * C
       let M₁ := (A₁ + B₁ * K₂)ᵀ * P₁ * C₁ + A₂ᵀ * P₁ * C₂
       let Δ₁ := gareDelta1 C₁ C₂ γ P₁
       let M₂ := (A₁ + C₁ * K₁)ᵀ * P₂ * B₁
       let Δ₂ := gareDelta2 B₁ P₂
       P₁.IsSymm ∧ P₂.IsSymm ∧
         IsWellDefinedCoupledGARE B₁ C₁ C₂ γ P₁ P₂ ∧
         -P₁ + (A₁ + B₁ * K₂)ᵀ * P₁ * (A₁ + B₁ * K₂) - Q + A₂ᵀ * P₁ * A₂ -
           K₂ᵀ * K₂ - M₁ * Δ₁⁻¹ * M₁ᵀ = 0 ∧
         -P₂ + (A₁ + C₁ * K₁)ᵀ * P₂ * (A₁ + C₁ * K₁) + Q +
           (A₂ + C₂ * K₁)ᵀ * P₂ * (A₂ + C₂ * K₁) - M₂ * Δ₂⁻¹ * M₂ᵀ = 0 ∧
         K₁ = -Δ₁⁻¹ * M₁ᵀ ∧
         K₂ = -Δ₂⁻¹ * M₂ᵀ) := rfl

/-- Stabilizing solution predicate for the coupled GAREs: a coupled GARE solution `(P₁, K₁, P₂, K₂)`
with `-P₁ > 0`, `P₂ > 0`, admissible control `(A₁ + B₁ * K₂, A₂)` ASMS, and closed-loop
`(A₁ + B₁ * K₂ + C₁ * K₁, A₂ + C₂ * K₁)` ASMS. -/
def IsStabilizingCoupledGARE [Fintype n] [DecidableEq n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (C : Matrix p n ℝ) (γ : ℝ)
    (P₁ : Matrix n n ℝ) (K₁ : Matrix m₂ n ℝ)
    (P₂ : Matrix n n ℝ) (K₂ : Matrix m₁ n ℝ) : Prop :=
  IsCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁ K₁ P₂ K₂ ∧
    (-P₁).PosDef ∧
    P₂.PosDef ∧
    IsASMS (A₁ + B₁ * K₂) A₂ ∧
    IsASMS (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁)

/-- Definitional formula for `Matrix.IsStabilizingCoupledGARE`. -/
theorem isStabilizingCoupledGARE_def [Fintype n] [DecidableEq n] [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype p]
    (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (C : Matrix p n ℝ) (γ : ℝ)
    (P₁ : Matrix n n ℝ) (K₁ : Matrix m₂ n ℝ)
    (P₂ : Matrix n n ℝ) (K₂ : Matrix m₁ n ℝ) :
    IsStabilizingCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁ K₁ P₂ K₂ =
      (IsCoupledGARE A₁ A₂ B₁ C₁ C₂ C γ P₁ K₁ P₂ K₂ ∧
        (-P₁).PosDef ∧
        P₂.PosDef ∧
        IsASMS (A₁ + B₁ * K₂) A₂ ∧
        IsASMS (A₁ + B₁ * K₂ + C₁ * K₁) (A₂ + C₂ * K₁)) := rfl

end CoupledGAREDefs

/-! ### Algebraic equivalences, completion of squares, and recursion invariants -/

section CoupledGARETheorems

variable {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]

/-- Algebraic equivalence between the decoupled gain equations
$K_1 = -\Delta_1^{-1} M_1^\top, K_2 = -\Delta_2^{-1} M_2^\top$ and the coupled block linear system
whenever $\Delta_1$ and $\Delta_2$ are invertible and `P₁, P₂` are symmetric. -/
theorem coupledGainEq_iff_blockSystem (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (γ : ℝ) {P₁ P₂ : Matrix n n ℝ}
    (hP₁ : P₁.IsSymm) (hP₂ : P₂.IsSymm)
    (hΔ₁ : IsUnit (gareDelta1 C₁ C₂ γ P₁).det)
    (hΔ₂ : IsUnit (gareDelta2 B₁ P₂).det)
    (K₁ : Matrix m₂ n ℝ) (K₂ : Matrix m₁ n ℝ) :
    let M₁ := (A₁ + B₁ * K₂)ᵀ * P₁ * C₁ + A₂ᵀ * P₁ * C₂
    let Δ₁ := gareDelta1 C₁ C₂ γ P₁
    let M₂ := (A₁ + C₁ * K₁)ᵀ * P₂ * B₁
    let Δ₂ := gareDelta2 B₁ P₂
    (K₁ = -Δ₁⁻¹ * M₁ᵀ ∧ K₂ = -Δ₂⁻¹ * M₂ᵀ) ↔
      gareCoupledBlock B₁ C₁ C₂ γ P₁ P₂ * fromRows K₁ K₂ +
        gareCoupledRHS A₁ A₂ B₁ C₁ C₂ P₁ P₂ = 0 := by
  intro M₁ Δ₁ M₂ Δ₂
  have hM₁T : M₁ᵀ = C₁ᵀ * P₁ * A₁ + C₁ᵀ * P₁ * B₁ * K₂ + C₂ᵀ * P₁ * A₂ := by
    simp only [M₁, transpose_add, transpose_mul, transpose_transpose, hP₁.eq, Matrix.add_mul,
      Matrix.mul_assoc]
  have hM₂T : M₂ᵀ = B₁ᵀ * P₂ * A₁ + B₁ᵀ * P₂ * C₁ * K₁ := by
    simp only [M₂, transpose_add, transpose_mul, transpose_transpose, hP₂.eq, Matrix.add_mul,
      Matrix.mul_assoc]
  have hblk : gareCoupledBlock B₁ C₁ C₂ γ P₁ P₂ * fromRows K₁ K₂ +
      gareCoupledRHS A₁ A₂ B₁ C₁ C₂ P₁ P₂ =
      fromRows (Δ₁ * K₁ + M₁ᵀ) (Δ₂ * K₂ + M₂ᵀ) := by
    rw [gareCoupledBlock_def, gareCoupledRHS_def, fromBlocks_mul_fromRows]
    ext x j
    rcases x with i | i
    · simp only [Matrix.add_apply, fromRows_apply_inl]
      rw [hM₁T]; simp only [Matrix.add_apply]; ring
    · simp only [Matrix.add_apply, fromRows_apply_inr]
      rw [hM₂T]; simp only [Matrix.add_apply]; ring
  rw [hblk, ← fromRows_zero, fromRows_ext_iff]
  refine and_congr ?_ ?_
  · constructor
    · rintro rfl
      rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hΔ₁,
        Matrix.one_mul, neg_add_cancel]
    · intro h
      have h' : Δ₁ * K₁ = -M₁ᵀ := eq_neg_of_add_eq_zero_left h
      calc K₁ = 1 * K₁ := (Matrix.one_mul K₁).symm
        _ = (Δ₁⁻¹ * Δ₁) * K₁ := by rw [Matrix.nonsing_inv_mul _ hΔ₁]
        _ = Δ₁⁻¹ * (Δ₁ * K₁) := Matrix.mul_assoc _ _ _
        _ = Δ₁⁻¹ * (-M₁ᵀ) := by rw [h']
        _ = -Δ₁⁻¹ * M₁ᵀ := by rw [Matrix.mul_neg, Matrix.neg_mul]
  · constructor
    · rintro rfl
      rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hΔ₂,
        Matrix.one_mul, neg_add_cancel]
    · intro h
      have h' : Δ₂ * K₂ = -M₂ᵀ := eq_neg_of_add_eq_zero_left h
      calc K₂ = 1 * K₂ := (Matrix.one_mul K₂).symm
        _ = (Δ₂⁻¹ * Δ₂) * K₂ := by rw [Matrix.nonsing_inv_mul _ hΔ₂]
        _ = Δ₂⁻¹ * (Δ₂ * K₂) := Matrix.mul_assoc _ _ _
        _ = Δ₂⁻¹ * (-M₂ᵀ) := by rw [h']
        _ = -Δ₂⁻¹ * M₂ᵀ := by rw [Matrix.mul_neg, Matrix.neg_mul]

/-- When `IsWellDefinedCoupledGARE` holds at symmetric `(P₁, P₂)`, the extracted gains
`K₁ = gareGain1 ...` and `K₂ = gareGain2 ...` satisfy the coupled block linear system and the
decoupled gain formulas `K₁ = -Δ₁⁻¹ * M₁ᵀ` and `K₂ = -Δ₂⁻¹ * M₂ᵀ`. -/
theorem gareGain_spec (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (γ : ℝ) {P₁ P₂ : Matrix n n ℝ}
    (hP₁ : P₁.IsSymm) (hP₂ : P₂.IsSymm)
    (hwd : IsWellDefinedCoupledGARE B₁ C₁ C₂ γ P₁ P₂) :
    let K₁ := gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁ P₂
    let K₂ := gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁ P₂
    let M₁ := (A₁ + B₁ * K₂)ᵀ * P₁ * C₁ + A₂ᵀ * P₁ * C₂
    let Δ₁ := gareDelta1 C₁ C₂ γ P₁
    let M₂ := (A₁ + C₁ * K₁)ᵀ * P₂ * B₁
    let Δ₂ := gareDelta2 B₁ P₂
    (K₁ = -Δ₁⁻¹ * M₁ᵀ ∧ K₂ = -Δ₂⁻¹ * M₂ᵀ) ∧
      gareCoupledBlock B₁ C₁ C₂ γ P₁ P₂ * fromRows K₁ K₂ +
        gareCoupledRHS A₁ A₂ B₁ C₁ C₂ P₁ P₂ = 0 := by
  intro K₁ K₂ M₁ Δ₁ M₂ Δ₂
  have hblk_eq : gareCoupledBlock B₁ C₁ C₂ γ P₁ P₂ * fromRows K₁ K₂ +
      gareCoupledRHS A₁ A₂ B₁ C₁ C₂ P₁ P₂ = 0 := by
    have hrows : fromRows K₁ K₂ = gareGainPair A₁ A₂ B₁ C₁ C₂ γ P₁ P₂ :=
      fromRows_toRows _
    rw [hrows, gareGainPair_def, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hwd.2.2, Matrix.one_mul, neg_add_cancel]
  exact ⟨(coupledGainEq_iff_blockSystem A₁ A₂ B₁ C₁ C₂ γ hP₁ hP₂
    (Ne.isUnit hwd.1.det_pos.ne') (Ne.isUnit hwd.2.1.det_pos.ne') K₁ K₂).mpr hblk_eq,
    hblk_eq⟩

/-- Algebraic identity equating the $\mathcal{A}$-operator step in `stochH2HInftyStep` with both
the coupled Riccati formulas and the opponent-fixed sign-definite Riccati formulas
whenever `K₁ = -Δ₁⁻¹ * M₁ᵀ` and `K₂ = -Δ₂⁻¹ * M₂ᵀ` with symmetric `Δ₁, Δ₂`. -/
theorem stochClosedLoopOp_riccati_identities (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (Q : Matrix n n ℝ) (γ : ℝ)
    {P₁ P₂ : Matrix n n ℝ} (hP₁ : P₁.IsSymm) (hP₂ : P₂.IsSymm)
    {K₁ : Matrix m₂ n ℝ} {K₂ : Matrix m₁ n ℝ}
    (hK₁ : K₁ = -(gareDelta1 C₁ C₂ γ P₁)⁻¹ * ((A₁ + B₁ * K₂)ᵀ * P₁ * C₁ + A₂ᵀ * P₁ * C₂)ᵀ)
    (hK₂ : K₂ = -(gareDelta2 B₁ P₂)⁻¹ * ((A₁ + C₁ * K₁)ᵀ * P₂ * B₁)ᵀ)
    (hΔ₁ : IsUnit (gareDelta1 C₁ C₂ γ P₁).det)
    (hΔ₂ : IsUnit (gareDelta2 B₁ P₂).det) :
    let Δ₁ := gareDelta1 C₁ C₂ γ P₁
    let Δ₂ := gareDelta2 B₁ P₂
    let M₁ := (A₁ + B₁ * K₂)ᵀ * P₁ * C₁ + A₂ᵀ * P₁ * C₂
    let M₂ := (A₁ + C₁ * K₁)ᵀ * P₂ * B₁
    (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ K₁ K₂ - Q - K₂ᵀ * K₂ + (γ ^ 2) • (K₁ᵀ * K₁) =
      (A₁ + B₁ * K₂)ᵀ * P₁ * (A₁ + B₁ * K₂) + A₂ᵀ * P₁ * A₂ - Q - K₂ᵀ * K₂ - K₁ᵀ * Δ₁ * K₁) ∧
    (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ K₁ K₂ - Q - K₂ᵀ * K₂ + (γ ^ 2) • (K₁ᵀ * K₁) =
      (A₁ + B₁ * K₂)ᵀ * P₁ * (A₁ + B₁ * K₂) + A₂ᵀ * P₁ * A₂ - Q - K₂ᵀ * K₂ - M₁ * Δ₁⁻¹ * M₁ᵀ) ∧
    (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ K₂ + Q + K₂ᵀ * K₂ =
      (A₁ + C₁ * K₁)ᵀ * P₂ * (A₁ + C₁ * K₁) + (A₂ + C₂ * K₁)ᵀ * P₂ * (A₂ + C₂ * K₁) + Q -
        K₂ᵀ * Δ₂ * K₂) ∧
    (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ K₂ + Q + K₂ᵀ * K₂ =
      (A₁ + C₁ * K₁)ᵀ * P₂ * (A₁ + C₁ * K₁) + (A₂ + C₂ * K₁)ᵀ * P₂ * (A₂ + C₂ * K₁) + Q -
        M₂ * Δ₂⁻¹ * M₂ᵀ) := by
  intro Δ₁ Δ₂ M₁ M₂
  have hΔ₁_symm : Δ₁.IsSymm := isSymm_gareDelta1 C₁ C₂ γ hP₁
  have hΔ₂_symm : Δ₂.IsSymm := isSymm_gareDelta2 B₁ hP₂
  have hΔ₁K₁ : Δ₁ * K₁ = -M₁ᵀ := by
    rw [hK₁, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hΔ₁,
      Matrix.one_mul]
  have hK₁TΔ₁ : K₁ᵀ * Δ₁ = -M₁ := by
    calc K₁ᵀ * Δ₁ = K₁ᵀ * Δ₁ᵀ := by rw [hΔ₁_symm.eq]
      _ = (Δ₁ * K₁)ᵀ := (Matrix.transpose_mul Δ₁ K₁).symm
      _ = (-M₁ᵀ)ᵀ := by rw [hΔ₁K₁]
      _ = -M₁ := by rw [Matrix.transpose_neg, Matrix.transpose_transpose]
  have hΔ₂K₂ : Δ₂ * K₂ = -M₂ᵀ := by
    rw [hK₂, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hΔ₂,
      Matrix.one_mul]
  have hK₂TΔ₂ : K₂ᵀ * Δ₂ = -M₂ := by
    calc K₂ᵀ * Δ₂ = K₂ᵀ * Δ₂ᵀ := by rw [hΔ₂_symm.eq]
      _ = (Δ₂ * K₂)ᵀ := (Matrix.transpose_mul Δ₂ K₂).symm
      _ = (-M₂ᵀ)ᵀ := by rw [hΔ₂K₂]
      _ = -M₂ := by rw [Matrix.transpose_neg, Matrix.transpose_transpose]
  have hA1_exp : stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ K₁ K₂ + (γ ^ 2) • (K₁ᵀ * K₁) =
      (A₁ + B₁ * K₂)ᵀ * P₁ * (A₁ + B₁ * K₂) + A₂ᵀ * P₁ * A₂ +
        M₁ * K₁ + K₁ᵀ * M₁ᵀ + K₁ᵀ * Δ₁ * K₁ := by
    simp only [stochClosedLoopOp_def, Δ₁, gareDelta1_def, M₁,
      transpose_add, transpose_mul, transpose_transpose, hP₁.eq, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hP1_quad : stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ K₁ K₂ - Q - K₂ᵀ * K₂ +
      (γ ^ 2) • (K₁ᵀ * K₁) =
      (A₁ + B₁ * K₂)ᵀ * P₁ * (A₁ + B₁ * K₂) + A₂ᵀ * P₁ * A₂ - Q - K₂ᵀ * K₂ - K₁ᵀ * Δ₁ * K₁ := by
    have hcross : M₁ * K₁ + K₁ᵀ * M₁ᵀ + K₁ᵀ * Δ₁ * K₁ = -(K₁ᵀ * Δ₁ * K₁) := by
      have h1 : M₁ * K₁ = -(K₁ᵀ * Δ₁ * K₁) := by
        calc M₁ * K₁ = -(-M₁) * K₁ := by rw [neg_neg]
          _ = -(K₁ᵀ * Δ₁) * K₁ := by rw [hK₁TΔ₁]
          _ = -(K₁ᵀ * Δ₁ * K₁) := by rw [Matrix.neg_mul]
      have h2 : K₁ᵀ * M₁ᵀ = -(K₁ᵀ * Δ₁ * K₁) := by
        calc K₁ᵀ * M₁ᵀ = K₁ᵀ * (-(-M₁ᵀ)) := by rw [neg_neg]
          _ = K₁ᵀ * (-(Δ₁ * K₁)) := by rw [hΔ₁K₁]
          _ = -(K₁ᵀ * Δ₁ * K₁) := by rw [Matrix.mul_neg, Matrix.mul_assoc]
      rw [h1, h2]; abel
    calc stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ K₁ K₂ - Q - K₂ᵀ * K₂ + (γ ^ 2) • (K₁ᵀ * K₁)
        = (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ K₁ K₂ + (γ ^ 2) • (K₁ᵀ * K₁)) - Q - K₂ᵀ * K₂ := by
          abel
      _ = (A₁ + B₁ * K₂)ᵀ * P₁ * (A₁ + B₁ * K₂) + A₂ᵀ * P₁ * A₂ +
            (M₁ * K₁ + K₁ᵀ * M₁ᵀ + K₁ᵀ * Δ₁ * K₁) - Q - K₂ᵀ * K₂ := by rw [hA1_exp]; abel
      _ = (A₁ + B₁ * K₂)ᵀ * P₁ * (A₁ + B₁ * K₂) + A₂ᵀ * P₁ * A₂ - Q - K₂ᵀ * K₂ -
            K₁ᵀ * Δ₁ * K₁ := by rw [hcross]; abel
  have hK1Δ1K1 : K₁ᵀ * Δ₁ * K₁ = M₁ * Δ₁⁻¹ * M₁ᵀ := by
    rw [hK₁TΔ₁, hK₁, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    simp only [Matrix.mul_assoc, Δ₁, M₁]
  have hA2_exp : stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ K₂ + K₂ᵀ * K₂ =
      (A₁ + C₁ * K₁)ᵀ * P₂ * (A₁ + C₁ * K₁) + (A₂ + C₂ * K₁)ᵀ * P₂ * (A₂ + C₂ * K₁) +
        M₂ * K₂ + K₂ᵀ * M₂ᵀ + K₂ᵀ * Δ₂ * K₂ := by
    have hsplit : A₁ + B₁ * K₂ + C₁ * K₁ = (A₁ + C₁ * K₁) + B₁ * K₂ := by abel
    simp only [stochClosedLoopOp_def, hsplit, Δ₂, gareDelta2_def, M₂,
      transpose_add, transpose_mul, transpose_transpose, hP₂.eq, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hP2_quad : stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ K₂ + Q + K₂ᵀ * K₂ =
      (A₁ + C₁ * K₁)ᵀ * P₂ * (A₁ + C₁ * K₁) + (A₂ + C₂ * K₁)ᵀ * P₂ * (A₂ + C₂ * K₁) + Q -
        K₂ᵀ * Δ₂ * K₂ := by
    have hcross : M₂ * K₂ + K₂ᵀ * M₂ᵀ + K₂ᵀ * Δ₂ * K₂ = -(K₂ᵀ * Δ₂ * K₂) := by
      have h1 : M₂ * K₂ = -(K₂ᵀ * Δ₂ * K₂) := by
        calc M₂ * K₂ = -(-M₂) * K₂ := by rw [neg_neg]
          _ = -(K₂ᵀ * Δ₂) * K₂ := by rw [hK₂TΔ₂]
          _ = -(K₂ᵀ * Δ₂ * K₂) := by rw [Matrix.neg_mul]
      have h2 : K₂ᵀ * M₂ᵀ = -(K₂ᵀ * Δ₂ * K₂) := by
        calc K₂ᵀ * M₂ᵀ = K₂ᵀ * (-(-M₂ᵀ)) := by rw [neg_neg]
          _ = K₂ᵀ * (-(Δ₂ * K₂)) := by rw [hΔ₂K₂]
          _ = -(K₂ᵀ * Δ₂ * K₂) := by rw [Matrix.mul_neg, Matrix.mul_assoc]
      rw [h1, h2]; abel
    calc stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ K₂ + Q + K₂ᵀ * K₂
        = (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₂ K₁ K₂ + K₂ᵀ * K₂) + Q := by abel
      _ = (A₁ + C₁ * K₁)ᵀ * P₂ * (A₁ + C₁ * K₁) + (A₂ + C₂ * K₁)ᵀ * P₂ * (A₂ + C₂ * K₁) +
            (M₂ * K₂ + K₂ᵀ * M₂ᵀ + K₂ᵀ * Δ₂ * K₂) + Q := by rw [hA2_exp]; abel
      _ = (A₁ + C₁ * K₁)ᵀ * P₂ * (A₁ + C₁ * K₁) + (A₂ + C₂ * K₁)ᵀ * P₂ * (A₂ + C₂ * K₁) + Q -
            K₂ᵀ * Δ₂ * K₂ := by rw [hcross]; abel
  have hK2Δ2K2 : K₂ᵀ * Δ₂ * K₂ = M₂ * Δ₂⁻¹ * M₂ᵀ := by
    rw [hK₂TΔ₂, hK₂, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    simp only [Matrix.mul_assoc, Δ₂, M₂]
  exact ⟨hP1_quad, hK1Δ1K1 ▸ hP1_quad, hP2_quad, hK2Δ2K2 ▸ hP2_quad⟩

/-- Symmetry preservation along `stochH2HInftyStep` for symmetric `(P₁, P₂)` and symmetric `Q`. -/
theorem isSymm_stochH2HInftyStep (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (γ : ℝ)
    {P₁ P₂ : Matrix n n ℝ} (hP₁ : P₁.IsSymm) (hP₂ : P₂.IsSymm) :
    let next := stochH2HInftyStep A₁ A₂ B₁ C₁ C₂ Q γ P₁ P₂
    next.1.IsSymm ∧ next.2.IsSymm := by
  intro next
  dsimp [next, stochH2HInftyStep_def]
  set K₁ := gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁ P₂
  set K₂ := gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁ P₂
  refine ⟨?_, ?_⟩
  · exact (((isSymm_stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ hP₁ K₁ K₂).sub hQ).sub
      (isSymm_rect_transpose_mul_self K₂)).add ((isSymm_rect_transpose_mul_self K₁).smul (γ ^ 2))
  · exact ((isSymm_stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ hP₂ K₁ K₂).add hQ).add
      (isSymm_rect_transpose_mul_self K₂)

/-- Symmetry preservation along `stochH2HInftyIter` for all `i : ℕ` when `Q` is symmetric. -/
theorem isSymm_stochH2HInftyIter (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (γ : ℝ) (i : ℕ) :
    let pair := stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i
    pair.1.IsSymm ∧ pair.2.IsSymm := by
  induction i with
  | zero => simp [isSymm_zero]
  | succ i ih =>
    simpa only [stochH2HInftyIter_succ] using
      isSymm_stochH2HInftyStep A₁ A₂ B₁ C₁ C₂ hQ γ ih.1 ih.2

/-- **Unconditional non-negativity of $P_2^{(i)}$**: when $Q \ge 0$, $P_2^{(i)}$ is positive
semidefinite for every $i \in \mathbb{N}$ (without requiring invertibility of
`gareCoupledBlock`). -/
theorem posSemidef_stochH2HInftyIter_snd (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (γ : ℝ)
    (i : ℕ) :
    (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).2.PosSemidef := by
  induction i with
  | zero => simp [PosSemidef.zero]
  | succ i ih =>
    rw [stochH2HInftyIter_succ, stochH2HInftyStep_def]
    exact ((posSemidef_stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ ih _ _).add hQ).add
      (posSemidef_transpose_mul_self _)

/-- **Unconditional sum invariant $P_1^{(i)} + P_2^{(i)} \ge 0$**:
for any $Q \in M_n(\mathbb{R})$, $P_1^{(i)} + P_2^{(i)}$ is positive semidefinite for every
$i \in \mathbb{N}$. -/
theorem posSemidef_stochH2HInftyIter_add (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) (Q : Matrix n n ℝ) (γ : ℝ) (i : ℕ) :
    let pair := stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i
    (pair.1 + pair.2).PosSemidef := by
  induction i with
  | zero => simp [PosSemidef.zero]
  | succ i ih =>
    dsimp only
    rw [stochH2HInftyIter_succ, stochH2HInftyStep_def]
    set K₁ := gareGain1 A₁ A₂ B₁ C₁ C₂ γ
      (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).1
      (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).2
    set K₂ := gareGain2 A₁ A₂ B₁ C₁ C₂ γ
      (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).1
      (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).2
    have hsum :
        (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂
          (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).1 K₁ K₂ - Q - K₂ᵀ * K₂ +
          (γ ^ 2) • (K₁ᵀ * K₁)) +
        (stochClosedLoopOp A₁ A₂ B₁ C₁ C₂
          (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).2 K₁ K₂ + Q + K₂ᵀ * K₂) =
        stochClosedLoopOp A₁ A₂ B₁ C₁ C₂
          ((stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).1 +
           (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).2) K₁ K₂ + (γ ^ 2) • (K₁ᵀ * K₁) := by
      rw [stochClosedLoopOp_add]; abel
    rw [hsum]
    exact (posSemidef_stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ ih K₁ K₂).add
      ((posSemidef_transpose_mul_self K₁).smul (sq_nonneg γ))

/-- **Unconditional non-positivity of $P_1^{(i)}$**: along any prefix where the coupled GARE step
is well-defined (`IsWellDefinedCoupledGARE`), $-P_1^{(i)}$ is positive semidefinite
($P_1^{(i)} \le 0$). -/
theorem neg_posSemidef_stochH2HInftyIter_fst (A₁ A₂ : Matrix n n ℝ) (B₁ : Matrix n m₁ ℝ)
    (C₁ C₂ : Matrix n m₂ ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (γ : ℝ)
    (i : ℕ)
    (hwd : ∀ j < i,
      let pair := stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ j
      IsWellDefinedCoupledGARE B₁ C₁ C₂ γ pair.1 pair.2) :
    (-(stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).1).PosSemidef := by
  induction i with
  | zero => simp [PosSemidef.zero]
  | succ i ih =>
    have hwi := hwd i (Nat.lt_succ_self i)
    have ih' := ih fun j hj ↦ hwd j (Nat.lt_succ_of_lt hj)
    have hsymm := isSymm_stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ hQ.isHermitian.isSymm γ i
    have hgain := gareGain_spec A₁ A₂ B₁ C₁ C₂ γ hsymm.1 hsymm.2 hwi
    set P₁ := (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).1
    set P₂ := (stochH2HInftyIter A₁ A₂ B₁ C₁ C₂ Q γ i).2
    set K₁ := gareGain1 A₁ A₂ B₁ C₁ C₂ γ P₁ P₂
    set K₂ := gareGain2 A₁ A₂ B₁ C₁ C₂ γ P₁ P₂
    set Δ₁ := gareDelta1 C₁ C₂ γ P₁
    have hric := stochClosedLoopOp_riccati_identities A₁ A₂ B₁ C₁ C₂ Q γ hsymm.1 hsymm.2
      hgain.1.1 hgain.1.2 (Ne.isUnit hwi.1.det_pos.ne') (Ne.isUnit hwi.2.1.det_pos.ne')
    rw [stochH2HInftyIter_succ, stochH2HInftyStep_def]
    change (-(stochClosedLoopOp A₁ A₂ B₁ C₁ C₂ P₁ K₁ K₂ - Q - K₂ᵀ * K₂ +
      (γ ^ 2) • (K₁ᵀ * K₁))).PosSemidef
    rw [hric.1]
    have hneg : -((A₁ + B₁ * K₂)ᵀ * P₁ * (A₁ + B₁ * K₂) + A₂ᵀ * P₁ * A₂ - Q -
        K₂ᵀ * K₂ - K₁ᵀ * Δ₁ * K₁) =
        (A₁ + B₁ * K₂)ᵀ * (-P₁) * (A₁ + B₁ * K₂) + A₂ᵀ * (-P₁) * A₂ +
          Q + K₂ᵀ * K₂ + K₁ᵀ * Δ₁ * K₁ := by
      simp only [Matrix.mul_neg, Matrix.neg_mul]; abel
    rw [hneg]
    have h1 : ((A₁ + B₁ * K₂)ᵀ * (-P₁) * (A₁ + B₁ * K₂)).PosSemidef :=
      posSemidef_transpose_mul_mul (A₁ + B₁ * K₂) ih'
    have h2 : (A₂ᵀ * (-P₁) * A₂).PosSemidef :=
      posSemidef_transpose_mul_mul A₂ ih'
    have h3 : (K₂ᵀ * K₂).PosSemidef := posSemidef_transpose_mul_self K₂
    have h4 : (K₁ᵀ * Δ₁ * K₁).PosSemidef :=
      posSemidef_transpose_mul_mul K₁ hwi.1.posSemidef
    exact (((h1.add h2).add hQ).add h3).add h4

end CoupledGARETheorems

end Matrix
