module

public import PaperLib.NumericalAnalysis.FiniteElement.GaussLobatto1D.Reference
public import Mathlib.Data.Nat.Dist

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Assembled 1D Mass-Lumped GLL Matrices, Periodic Truncation PSD, and Nodal Basis

Local-to-global degree-of-freedom maps, positive-definite diagonal lumped mass matrices, symmetric
positive-semidefinite assembled stiffness matrices, `(2 k + 1)`-bandedness for Dirichlet and
Neumann boundary conditions, unconditional positive semidefiniteness of the `(2 k + 1)`-banded
periodic truncation across all `M ≥ 1`, global `P_k` nodal basis functions with Kronecker-delta
evaluation and mass/stiffness inner-product identities, and a concrete two-element `P_1` witness on
`[0, 1]`.

## Main declarations

* `glLocalToGlobalNeumann`, `glLocalToGlobalPeriodic`, `glLocalToGlobalDirichlet`,
  `glLocalToGlobal`, `glDofNode`: local-to-global DOF maps and active DOF coordinates.
* `glMassDiag`, `glMassMatrix`, `glMassDiag_pos`, `posDef_glMassMatrix`: positive-definite diagonal
  lumped GLL mass matrices.
* `glStiffMatrix`, `isSymm_glStiffMatrix`, `posSemidef_glStiffMatrix`,
  `glStiffMatrix_dirichlet_eq_zero_of_dist_gt`, `glStiffMatrix_neumann_eq_zero_of_dist_gt`,
  `glStiffMatrix_periodic_offband`, `glStiffMatrixPeriodicBandedPart`,
  `posSemidef_glStiffMatrix_periodic_bandedPart`: assembled 1D stiffness matrices, `(2 k + 1)`
  bandedness, periodic wrap-around support, and unconditional PSD of the periodic banded part.
* `glElemBasisFun`, `glElemBasisFunDeriv`, `glBasisFun`, `glBasisFun_at_node`,
  `glMassMatrix_eq_lumpedInner`, `glStiffMatrix_eq_stiffInner`,
  `exists_gl1D_p1_twoElem_witness`: nodal `P_k` basis functions, inner-product representations,
  and two-element `P_1` witness across all three boundary conditions.
-/

@[expose] public section

open Matrix Polynomial
open scoped BigOperators Polynomial

namespace FiniteElement

private theorem fin_div_lt_of_ne {M k : ℕ} (p : Fin (M * k + 1)) (h : p.val ≠ M * k) :
    p.val / k < M :=
  Nat.div_lt_of_lt_mul (calc p.val < M * k := by have := p.isLt; omega
    _ = k * M := Nat.mul_comm M k)

private theorem sub_one_mul_add_eq {m k : ℕ} (hm : 1 ≤ m) : (m - 1) * k + k = m * k := by
  cases m with | zero => omega | succ n => simp [Nat.add_mul]

private theorem continuous_poly_eval_real (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private theorem intervalIntegrable_finset_sum_zero_one {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume 0 1 := by
  rw [show (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i by ext t; simp]
  exact IntervalIntegrable.sum s fun i hi ↦ (hf i hi).intervalIntegrable 0 1

/-! ### Local-to-global DOF maps, assembled lumped mass and stiffness matrices -/

/-- Local-to-global DOF map for homogeneous Neumann boundary conditions: `(e, l) ↦ e * k + l`. -/
def glLocalToGlobalNeumann {M k : ℕ} (e : Fin M) (l : Fin (k + 1)) : Fin (M * k + 1) :=
  ⟨e.val * k + l.val, by nlinarith [e.isLt, l.isLt]⟩

/-- Definitional expansion of `FiniteElement.glLocalToGlobalNeumann`. -/
theorem glLocalToGlobalNeumann_def {M k : ℕ} (e : Fin M) (l : Fin (k + 1)) :
    glLocalToGlobalNeumann e l = ⟨e.val * k + l.val, by nlinarith [e.isLt, l.isLt]⟩ := rfl

/-- Local-to-global DOF map for periodic boundary conditions (`1 ≤ M`, `1 ≤ k`):
`(e, l) ↦ (e * k + l) mod (M * k)`. -/
def glLocalToGlobalPeriodic {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (e : Fin M)
    (l : Fin (k + 1)) : Fin (M * k) :=
  ⟨(e.val * k + l.val) % (M * k), Nat.mod_lt _ (Nat.mul_pos hM hk)⟩

/-- Definitional expansion of `FiniteElement.glLocalToGlobalPeriodic`. -/
theorem glLocalToGlobalPeriodic_def {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) (e : Fin M)
    (l : Fin (k + 1)) :
    glLocalToGlobalPeriodic hM hk e l =
      ⟨(e.val * k + l.val) % (M * k), Nat.mod_lt _ (Nat.mul_pos hM hk)⟩ := rfl

/-- Local-to-global DOF map for homogeneous Dirichlet boundary conditions: returns `none` at the
domain endpoints `0` and `M * k`, and `some ⟨idx - 1, ...⟩` at interior nodes. -/
def glLocalToGlobalDirichlet {M k : ℕ} (e : Fin M) (l : Fin (k + 1)) : Option (Fin (M * k - 1)) :=
  let idx := e.val * k + l.val
  if h : 1 ≤ idx ∧ idx < M * k then some ⟨idx - 1, by omega⟩ else none

/-- Definitional expansion of `FiniteElement.glLocalToGlobalDirichlet`. -/
theorem glLocalToGlobalDirichlet_def {M k : ℕ} (e : Fin M) (l : Fin (k + 1)) :
    glLocalToGlobalDirichlet e l = if h : 1 ≤ e.val * k + l.val ∧ e.val * k + l.val < M * k then
      some ⟨e.val * k + l.val - 1, by omega⟩ else none := rfl

/-- Unified optional local-to-global DOF map for all three boundary conditions. -/
def glLocalToGlobal (bc : BoundaryCondition) {M k : ℕ} (e : Fin M) (l : Fin (k + 1)) :
    Option (Fin (glDofCount M k bc)) :=
  match bc with
  | .dirichlet => glLocalToGlobalDirichlet e l
  | .neumann => some (glLocalToGlobalNeumann e l)
  | .periodic =>
    if h : 0 < M * k then some ⟨(e.val * k + l.val) % (M * k), Nat.mod_lt _ h⟩ else none

@[simp, grind =] theorem glLocalToGlobal_dirichlet {M k : ℕ} (e : Fin M) (l : Fin (k + 1)) :
    glLocalToGlobal .dirichlet e l = glLocalToGlobalDirichlet e l := rfl

@[simp, grind =] theorem glLocalToGlobal_neumann {M k : ℕ} (e : Fin M) (l : Fin (k + 1)) :
    glLocalToGlobal .neumann e l = some (glLocalToGlobalNeumann e l) := rfl

@[simp, grind =] theorem glLocalToGlobal_periodic {M k : ℕ} (e : Fin M) (l : Fin (k + 1)) :
    glLocalToGlobal .periodic e l =
      if h : 0 < M * k then some ⟨(e.val * k + l.val) % (M * k), Nat.mod_lt _ h⟩ else none := rfl

/-- Coordinate of the active DOF `i : Fin (glDofCount M k bc)` on `[a, b]`. -/
noncomputable def glDofNode (bc : BoundaryCondition) (a b : ℝ) (M k : ℕ)
    (i : Fin (glDofCount M k bc)) : ℝ :=
  match bc with
  | .dirichlet => glGlobalNode a b M k ⟨i.val + 1, by have := i.isLt; simp at this; omega⟩
  | .neumann => glGlobalNode a b M k i
  | .periodic => glGlobalNode a b M k ⟨i.val, by have := i.isLt; simp at this; omega⟩

@[simp, grind =] theorem glDofNode_dirichlet (a b : ℝ) (M k : ℕ)
    (i : Fin (glDofCount M k .dirichlet)) :
    glDofNode .dirichlet a b M k i =
      glGlobalNode a b M k ⟨i.val + 1, by have := i.isLt; simp at this; omega⟩ := rfl

@[simp, grind =] theorem glDofNode_neumann (a b : ℝ) (M k : ℕ)
    (i : Fin (glDofCount M k .neumann)) :
    glDofNode .neumann a b M k i = glGlobalNode a b M k ⟨i.val, i.isLt⟩ := rfl

@[simp, grind =] theorem glDofNode_periodic (a b : ℝ) (M k : ℕ)
    (i : Fin (glDofCount M k .periodic)) :
    glDofNode .periodic a b M k i =
      glGlobalNode a b M k ⟨i.val, by have := i.isLt; simp at this; omega⟩ := rfl

/-- Diagonal entries of the assembled 1D lumped GLL mass matrix for boundary condition `bc`. -/
noncomputable def glMassDiag (bc : BoundaryCondition) (a b : ℝ) (M k : ℕ) :
    Fin (glDofCount M k bc) → ℝ :=
  match bc with
  | .dirichlet => fun i ↦ glGlobalWeight a b M k ⟨i.val + 1, by have := i.isLt; simp at this; omega⟩
  | .neumann => glGlobalWeight a b M k
  | .periodic => glPeriodicWeight a b M k

@[simp, grind =] theorem glMassDiag_dirichlet (a b : ℝ) (M k : ℕ)
    (i : Fin (glDofCount M k .dirichlet)) :
    glMassDiag .dirichlet a b M k i =
      glGlobalWeight a b M k ⟨i.val + 1, by have := i.isLt; simp at this; omega⟩ := rfl

@[simp, grind =] theorem glMassDiag_neumann (a b : ℝ) (M k : ℕ)
    (i : Fin (glDofCount M k .neumann)) :
    glMassDiag .neumann a b M k i = glGlobalWeight a b M k ⟨i.val, i.isLt⟩ := rfl

@[simp, grind =] theorem glMassDiag_periodic (a b : ℝ) (M k : ℕ)
    (i : Fin (glDofCount M k .periodic)) :
    glMassDiag .periodic a b M k i = glPeriodicWeight a b M k ⟨i.val, i.isLt⟩ := rfl

/-- Assembled diagonal 1D lumped GLL mass matrix for boundary condition `bc`. -/
noncomputable def glMassMatrix (bc : BoundaryCondition) (a b : ℝ) (M k : ℕ) :
    Matrix (Fin (glDofCount M k bc)) (Fin (glDofCount M k bc)) ℝ :=
  Matrix.diagonal (glMassDiag bc a b M k)

/-- Definitional expansion of `FiniteElement.glMassMatrix`. -/
theorem glMassMatrix_def (bc : BoundaryCondition) (a b : ℝ) (M k : ℕ) :
    glMassMatrix bc a b M k = Matrix.diagonal (glMassDiag bc a b M k) := rfl

@[simp, grind =] theorem glMassMatrix_apply (bc : BoundaryCondition) (a b : ℝ) (M k : ℕ)
    (i j : Fin (glDofCount M k bc)) :
    glMassMatrix bc a b M k i j = if i = j then glMassDiag bc a b M k i else 0 := by
  simp [glMassMatrix, Matrix.diagonal]

/-- Every diagonal entry of `glMassMatrix` is strictly positive for all three boundary conditions
when `a < b`, `1 ≤ M`, `1 ≤ k`. -/
theorem glMassDiag_pos (bc : BoundaryCondition) {a b : ℝ} (hab : a < b) {M k : ℕ} (hM : 1 ≤ M)
    (hk : 1 ≤ k) (i : Fin (glDofCount M k bc)) : 0 < glMassDiag bc a b M k i := by
  cases bc with
  | dirichlet => exact glGlobalWeight_pos hab hM hk _
  | neumann => exact glGlobalWeight_pos hab hM hk i
  | periodic => exact glPeriodicWeight_pos hab hM hk i

/-- The assembled 1D lumped GLL mass matrix is positive definite for all three boundary conditions
when `a < b`, `1 ≤ M`, `1 ≤ k`. -/
theorem posDef_glMassMatrix (bc : BoundaryCondition) {a b : ℝ} (hab : a < b) {M k : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) : (glMassMatrix bc a b M k).PosDef :=
  Matrix.posDef_diagonal_iff.mpr (glMassDiag_pos bc hab hM hk)

/-- Assembled 1D GLL `P_k` stiffness matrix on `[a, b]` under boundary condition `bc`, obtained by
summing the element stiffness matrices `((b - a) / M)⁻¹ • glRefStiffMatrix k` via
`glLocalToGlobal`. -/
noncomputable def glStiffMatrix (bc : BoundaryCondition) (a b : ℝ) (M k : ℕ) :
    Matrix (Fin (glDofCount M k bc)) (Fin (glDofCount M k bc)) ℝ :=
  Matrix.of fun i j ↦ ∑ e : Fin M, ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
    if glLocalToGlobal bc e p = some i ∧ glLocalToGlobal bc e q = some j then
      ((b - a) / (M : ℝ))⁻¹ * glRefStiffMatrix k p q else 0

/-- Definitional expansion of `FiniteElement.glStiffMatrix`. -/
theorem glStiffMatrix_def (bc : BoundaryCondition) (a b : ℝ) (M k : ℕ) :
    glStiffMatrix bc a b M k = Matrix.of fun i j ↦
      ∑ e : Fin M, ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
        if glLocalToGlobal bc e p = some i ∧ glLocalToGlobal bc e q = some j then
          ((b - a) / (M : ℝ))⁻¹ * glRefStiffMatrix k p q else 0 := rfl

@[simp, grind =] theorem glStiffMatrix_apply (bc : BoundaryCondition) (a b : ℝ) (M k : ℕ)
    (i j : Fin (glDofCount M k bc)) :
    glStiffMatrix bc a b M k i j = ∑ e : Fin M, ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
      if glLocalToGlobal bc e p = some i ∧ glLocalToGlobal bc e q = some j then
        ((b - a) / (M : ℝ))⁻¹ * glRefStiffMatrix k p q else 0 := rfl

/-- The assembled 1D GLL stiffness matrix is symmetric for all boundary conditions. -/
theorem isSymm_glStiffMatrix (bc : BoundaryCondition) (a b : ℝ) (M k : ℕ) :
    (glStiffMatrix bc a b M k).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, glStiffMatrix_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [(isSymm_glRefStiffMatrix k).apply p q]
  by_cases h : glLocalToGlobal bc e q = some j ∧ glLocalToGlobal bc e p = some i
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h ⟨h'.2, h'.1⟩]

private def glRestrictVec (bc : BoundaryCondition) {M k : ℕ} (e : Fin M)
    (v : Fin (glDofCount M k bc) → ℝ) : Fin (k + 1) → ℝ :=
  fun p ↦ match glLocalToGlobal bc e p with | some i => v i | none => 0

private theorem dotProduct_mulVec_assembled_eq_sum (bc : BoundaryCondition) {M k : ℕ}
    (K : Fin M → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (v : Fin (glDofCount M k bc) → ℝ) :
    v ⬝ᵥ ((Matrix.of fun i j ↦ ∑ e : Fin M, ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
        if glLocalToGlobal bc e p = some i ∧ glLocalToGlobal bc e q = some j then K e p q
        else 0) *ᵥ v) =
      ∑ e : Fin M, glRestrictVec bc e v ⬝ᵥ (K e *ᵥ glRestrictVec bc e v) := by
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext p; rw [Finset.sum_comm]; arg 2; ext i; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  cases hp : glLocalToGlobal bc e p with
  | none => simp [glRestrictVec, hp]
  | some i₀ =>
    cases hq : glLocalToGlobal bc e q with
    | none => simp [glRestrictVec, hp, hq]
    | some j₀ =>
      rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _),
        Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ _)]
      · simp [glRestrictVec, hp, hq]
      · intro j _ hj; simp [Ne.symm hj]
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi]

/-- The assembled 1D GLL stiffness matrix is positive semidefinite for all three boundary
conditions when `a < b`, `1 ≤ M`, `1 ≤ k`. -/
theorem posSemidef_glStiffMatrix (bc : BoundaryCondition) {a b : ℝ} (hab : a < b) {M k : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) : (glStiffMatrix bc a b M k).PosSemidef := by
  have hh : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM)
  have hK := posSemidef_scaled_glRefStiffMatrix hh hk
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_glStiffMatrix bc a b M k) fun v ↦ ?_
  let K : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := ((b - a) / (M : ℝ))⁻¹ • glRefStiffMatrix k
  simp only [star_trivial]; rw [show glStiffMatrix bc a b M k = Matrix.of fun i j ↦
    ∑ e : Fin M, ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
      if glLocalToGlobal bc e p = some i ∧ glLocalToGlobal bc e q = some j then K p q
      else 0 by ext i j; simp [glStiffMatrix_apply, K],
    dotProduct_mulVec_assembled_eq_sum bc (fun _ ↦ K) v]
  exact Finset.sum_nonneg fun e _ ↦ by
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg _

/-! ### Bandedness and periodic bandwidth truncation -/

/-- Under homogeneous Dirichlet boundary conditions, `glStiffMatrix` is `(2 * k + 1)`-banded:
entries vanish whenever `k < Nat.dist i.val j.val`. -/
theorem glStiffMatrix_dirichlet_eq_zero_of_dist_gt (a b : ℝ) (M k : ℕ)
    {i j : Fin (glDofCount M k .dirichlet)} (hdist : k < Nat.dist i.val j.val) :
    glStiffMatrix .dirichlet a b M k i j = 0 := by
  rw [glStiffMatrix_apply]
  refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun p _ ↦
    Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun ⟨hp, hq⟩ ↦ ?_
  simp only [glLocalToGlobal_dirichlet, glLocalToGlobalDirichlet_def] at hp hq
  split_ifs at hp with h1; split_ifs at hq with h2
  have hi : i.val = e.val * k + p.val - 1 := congrArg Fin.val (Option.some.inj hp).symm
  have hj : j.val = e.val * k + q.val - 1 := congrArg Fin.val (Option.some.inj hq).symm
  have := p.isLt; have := q.isLt; rw [Nat.dist_eq_max_sub_min] at hdist; omega

/-- Under homogeneous Neumann boundary conditions, `glStiffMatrix` is `(2 * k + 1)`-banded:
entries vanish whenever `k < Nat.dist i.val j.val`. -/
theorem glStiffMatrix_neumann_eq_zero_of_dist_gt (a b : ℝ) (M k : ℕ)
    {i j : Fin (glDofCount M k .neumann)} (hdist : k < Nat.dist i.val j.val) :
    glStiffMatrix .neumann a b M k i j = 0 := by
  rw [glStiffMatrix_apply]
  refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun p _ ↦
    Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun ⟨hp, hq⟩ ↦ ?_
  simp only [glLocalToGlobal_neumann, glLocalToGlobalNeumann_def] at hp hq
  have hi : i.val = e.val * k + p.val := congrArg Fin.val (Option.some.inj hp).symm
  have hj : j.val = e.val * k + q.val := congrArg Fin.val (Option.some.inj hq).symm
  have := p.isLt; have := q.isLt; rw [Nat.dist_eq_max_sub_min] at hdist; omega

/-- Periodic wrap-around sparsity: any nonzero off-band entry (`k < Nat.dist i.val j.val`) of the
periodic stiffness matrix lies strictly in the last `k` positions of row `0` or column `0`. -/
theorem glStiffMatrix_periodic_offband (a b : ℝ) {M k : ℕ}
    {i j : Fin (glDofCount M k .periodic)} (hdist : k < Nat.dist i.val j.val)
    (hne : glStiffMatrix .periodic a b M k i j ≠ 0) :
    (i.val = 0 ∧ M * k - k ≤ j.val) ∨ (j.val = 0 ∧ M * k - k ≤ i.val) := by
  by_contra hcontra; apply hne; rw [glStiffMatrix_apply]
  refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun p _ ↦
    Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun ⟨hp, hq⟩ ↦ ?_
  simp only [glLocalToGlobal_periodic] at hp hq; split_ifs at hp hq with hMk
  have hi : (e.val * k + p.val) % (M * k) = i.val := congrArg Fin.val (Option.some.inj hp)
  have hj : (e.val * k + q.val) % (M * k) = j.val := congrArg Fin.val (Option.some.inj hq)
  have hp_le := Nat.le_of_lt_succ p.isLt; have hq_le := Nat.le_of_lt_succ q.isLt
  have hle_p : e.val * k + p.val ≤ M * k := by have := Nat.mul_le_mul_right k e.isLt; nlinarith
  have hle_q : e.val * k + q.val ≤ M * k := by have := Nat.mul_le_mul_right k e.isLt; nlinarith
  by_cases hpeq : e.val * k + p.val = M * k
  · have hi0 : i.val = 0 := by rw [← hi, hpeq, Nat.mod_self]
    by_cases hqeq : e.val * k + q.val = M * k
    · rw [hi0, show j.val = 0 by rw [← hj, hqeq, Nat.mod_self], Nat.dist_self] at hdist; omega
    · have : j.val = e.val * k + q.val := by rw [← hj, Nat.mod_eq_of_lt (by omega)]
      exact hcontra (Or.inl ⟨hi0, by omega⟩)
  · by_cases hqeq : e.val * k + q.val = M * k
    · have hj0 : j.val = 0 := by rw [← hj, hqeq, Nat.mod_self]
      have : i.val = e.val * k + p.val := by rw [← hi, Nat.mod_eq_of_lt (by omega)]
      exact hcontra (Or.inr ⟨hj0, by omega⟩)
    · have : i.val = e.val * k + p.val := by rw [← hi, Nat.mod_eq_of_lt (by omega)]
      have : j.val = e.val * k + q.val := by rw [← hj, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.dist_eq_max_sub_min] at hdist; omega

/-- The `(2 * k + 1)`-banded part of the periodic stiffness matrix `glStiffMatrix .periodic`,
obtained by zeroing entries with `Nat.dist i.val j.val > k`. -/
noncomputable def glStiffMatrixPeriodicBandedPart (a b : ℝ) (M k : ℕ) :
    Matrix (Fin (glDofCount M k .periodic)) (Fin (glDofCount M k .periodic)) ℝ :=
  Matrix.of fun i j ↦
    if Nat.dist i.val j.val ≤ k then glStiffMatrix .periodic a b M k i j else 0

/-- Definitional expansion of `FiniteElement.glStiffMatrixPeriodicBandedPart`. -/
theorem glStiffMatrixPeriodicBandedPart_def (a b : ℝ) (M k : ℕ) :
    glStiffMatrixPeriodicBandedPart a b M k = Matrix.of fun i j ↦
      if Nat.dist i.val j.val ≤ k then glStiffMatrix .periodic a b M k i j else 0 := rfl

@[simp, grind =] theorem glStiffMatrixPeriodicBandedPart_apply (a b : ℝ) (M k : ℕ)
    (i j : Fin (glDofCount M k .periodic)) :
    glStiffMatrixPeriodicBandedPart a b M k i j =
      if Nat.dist i.val j.val ≤ k then glStiffMatrix .periodic a b M k i j else 0 := rfl

private theorem periodic_dist_le_iff_not_dropped {M k : ℕ} (hM : 2 ≤ M) (hk : 1 ≤ k)
    (e : Fin M) (p q : Fin (k + 1)) :
    Nat.dist ((e.val * k + p.val) % (M * k)) ((e.val * k + q.val) % (M * k)) ≤ k ↔
      ¬ (e.val + 1 = M ∧
        if M = 2 then
          (p.val = k ∧ 1 ≤ q.val ∧ q.val < k) ∨ (q.val = k ∧ 1 ≤ p.val ∧ p.val < k)
        else (p.val = k ∧ q.val < k) ∨ (q.val = k ∧ p.val < k)) := by
  have hMpred := sub_one_mul_add_eq (k := k) (by omega : 1 ≤ M)
  have hp_le := Nat.le_of_lt_succ p.isLt; have hq_le := Nat.le_of_lt_succ q.isLt
  by_cases he : e.val + 1 = M
  · have heL : e.val = M - 1 := by omega
    have hmod : ∀ r : Fin (k + 1), (e.val * k + r.val) % (M * k) =
        if r.val = k then 0 else (M - 1) * k + r.val := fun r ↦ by
      by_cases hr : r.val = k
      · rw [ite_eq_left hr, heL, hr, hMpred, Nat.mod_self]
      · have := r.isLt; rw [ite_eq_right hr, heL, Nat.mod_eq_of_lt (by omega)]
    rw [hmod p, hmod q]
    by_cases hM2 : M = 2
    · subst hM2
      by_cases hpk : p.val = k <;> by_cases hqk : q.val = k <;>
        simp only [he, hpk, hqk, ↓reduceIte, Nat.dist_self, Nat.dist_eq_max_sub_min, true_and,
          false_and, or_false, false_or, or_self, not_false_eq_true, iff_true] <;> omega
    · have h2k : 2 * k ≤ (M - 1) * k := Nat.mul_le_mul_right k (by omega)
      by_cases hpk : p.val = k <;> by_cases hqk : q.val = k <;>
        simp only [he, hM2, hpk, hqk, ↓reduceIte, Nat.dist_self, Nat.dist_eq_max_sub_min, true_and,
          false_and, or_false, false_or, or_self, not_false_eq_true, iff_true] <;> omega
  · simp only [he, false_and, not_false_eq_true, iff_true]
    have hmul : (e.val + 1) * k < M * k := Nat.mul_lt_mul_of_pos_right (by omega) hk
    rw [Nat.mod_eq_of_lt (by nlinarith), Nat.mod_eq_of_lt (by nlinarith),
      Nat.dist_eq_max_sub_min]; omega

/-- Positive semidefiniteness of the `(2 * k + 1)`-banded part of the periodic stiffness matrix
for ALL `1 ≤ M`, `1 ≤ k`, and `a < b` (covering `M = 1`, `M = 2`, and `M ≥ 3`). -/
theorem posSemidef_glStiffMatrix_periodic_bandedPart {a b : ℝ} (hab : a < b) {M k : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) : (glStiffMatrixPeriodicBandedPart a b M k).PosSemidef := by
  have hh : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM)
  have hMk : 0 < M * k := Nat.mul_pos hM hk
  by_cases hM1 : M = 1
  · subst hM1
    rw [show glStiffMatrixPeriodicBandedPart a b 1 k = glStiffMatrix .periodic a b 1 k by
      ext i j; have hi : i.val < k := by simpa using i.isLt
      have hj : j.val < k := by simpa using j.isLt
      simp [show Nat.dist i.val j.val ≤ k by rw [Nat.dist_eq_max_sub_min]; omega]]
    exact posSemidef_glStiffMatrix .periodic hab hM hk
  · have hM2 : 2 ≤ M := by omega
    let K_e : Fin M → Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun e ↦
      ((b - a) / (M : ℝ))⁻¹ • if e.val + 1 = M then
        if M = 2 then Matrix.of fun p q : Fin (k + 1) ↦
          if (p.val = k ∧ 1 ≤ q.val ∧ q.val < k) ∨
              (q.val = k ∧ 1 ≤ p.val ∧ p.val < k) then 0 else glRefStiffMatrix k p q
        else Matrix.of fun p q : Fin (k + 1) ↦
          if (p.val = k ∧ q.val < k) ∨ (q.val = k ∧ p.val < k) then 0 else glRefStiffMatrix k p q
      else glRefStiffMatrix k
    have hK_psd : ∀ e : Fin M, (K_e e).PosSemidef := fun e ↦ by
      refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr hh.le); split_ifs
      exacts [posSemidef_glRefStiffMatrix_truncLastInterior hk,
        posSemidef_glRefStiffMatrix_blockLast hk, posSemidef_glRefStiffMatrix hk]
    have hmat : glStiffMatrixPeriodicBandedPart a b M k =
        Matrix.of fun i j ↦ ∑ e : Fin M, ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
          if glLocalToGlobal .periodic e p = some i ∧ glLocalToGlobal .periodic e q = some j then
            K_e e p q else 0 := by
      ext i j; rw [glStiffMatrixPeriodicBandedPart_apply, glStiffMatrix_apply, Matrix.of_apply]
      have hterm : ∀ e p q, (if Nat.dist i.val j.val ≤ k then
            if glLocalToGlobal .periodic e p = some i ∧ glLocalToGlobal .periodic e q = some j then
              ((b - a) / (M : ℝ))⁻¹ * glRefStiffMatrix k p q else 0 else 0) =
          if glLocalToGlobal .periodic e p = some i ∧ glLocalToGlobal .periodic e q = some j then
            K_e e p q else 0 := fun e p q ↦ by
        by_cases hpq : glLocalToGlobal .periodic e p = some i ∧
            glLocalToGlobal .periodic e q = some j
        · rw [ite_eq_left hpq, ite_eq_left hpq]
          rcases hpq with ⟨hp, hq⟩; simp only [glLocalToGlobal_periodic, hMk, ↓reduceDIte] at hp hq
          have hi : (e.val * k + p.val) % (M * k) = i.val := congrArg Fin.val (Option.some.inj hp)
          have hj : (e.val * k + q.val) % (M * k) = j.val := congrArg Fin.val (Option.some.inj hq)
          have hiff := periodic_dist_le_iff_not_dropped hM2 hk e p q; rw [hi, hj] at hiff
          by_cases hd : Nat.dist i.val j.val ≤ k
          · have := hiff.mp hd; rw [ite_eq_left hd]; dsimp only [K_e]; split_ifs <;> simp_all
          · rcases not_not.mp fun hn ↦ hd (hiff.mpr hn) with ⟨he, _⟩
            rw [ite_eq_right hd]; dsimp only [K_e]; split_ifs <;> simp_all
        · rw [ite_eq_right hpq, ite_eq_right hpq, ite_self]
      rw [← Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun p _ ↦
        Finset.sum_congr rfl fun q _ ↦ hterm e p q]
      by_cases hd : Nat.dist i.val j.val ≤ k <;> simp [hd]
    have hsymm : (glStiffMatrixPeriodicBandedPart a b M k).IsSymm := by
      ext i j; simp only [Matrix.transpose_apply, glStiffMatrixPeriodicBandedPart_apply,
        Nat.dist_comm]
      split_ifs; · exact (isSymm_glStiffMatrix .periodic a b M k).apply i j
      · rfl
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
    simp only [star_trivial]; rw [hmat, dotProduct_mulVec_assembled_eq_sum .periodic K_e v]
    exact Finset.sum_nonneg fun e _ ↦ by
      simpa only [star_trivial] using (hK_psd e).dotProduct_mulVec_nonneg _

/-! ### Global 1D nodal `P_k` basis functions and inner-product identities -/

/-- Element-local Lagrange basis contribution on element `e : Fin M` for global DOF `i` at
point `x : ℝ`. -/
noncomputable def glElemBasisFun (bc : BoundaryCondition) (a b : ℝ) (M k : ℕ) (e : Fin M)
    (i : Fin (glDofCount M k bc)) (x : ℝ) : ℝ :=
  ∑ l : Fin (k + 1), if glLocalToGlobal bc e l = some i then
    (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) l).eval
      ((x - uniformMeshNode a b M e.val) / ((b - a) / (M : ℝ))) else 0

/-- Definitional expansion of `FiniteElement.glElemBasisFun`. -/
theorem glElemBasisFun_def (bc : BoundaryCondition) (a b : ℝ) (M k : ℕ) (e : Fin M)
    (i : Fin (glDofCount M k bc)) (x : ℝ) :
    glElemBasisFun bc a b M k e i x = ∑ l : Fin (k + 1), if glLocalToGlobal bc e l = some i then
      (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) l).eval
        ((x - uniformMeshNode a b M e.val) / ((b - a) / (M : ℝ))) else 0 := rfl

/-- Element-local spatial derivative of `glElemBasisFun` on element `e : Fin M`. -/
noncomputable def glElemBasisFunDeriv (bc : BoundaryCondition) (a b : ℝ) (M k : ℕ) (e : Fin M)
    (i : Fin (glDofCount M k bc)) (x : ℝ) : ℝ :=
  ((b - a) / (M : ℝ))⁻¹ * ∑ l : Fin (k + 1), if glLocalToGlobal bc e l = some i then
    (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) l).derivative.eval
      ((x - uniformMeshNode a b M e.val) / ((b - a) / (M : ℝ))) else 0

/-- Definitional expansion of `FiniteElement.glElemBasisFunDeriv`. -/
theorem glElemBasisFunDeriv_def (bc : BoundaryCondition) (a b : ℝ) (M k : ℕ) (e : Fin M)
    (i : Fin (glDofCount M k bc)) (x : ℝ) :
    glElemBasisFunDeriv bc a b M k e i x =
      ((b - a) / (M : ℝ))⁻¹ * ∑ l : Fin (k + 1), if glLocalToGlobal bc e l = some i then
        (Lagrange.basis Finset.univ (Quadrature.gaussLobattoUnitNodes k) l).derivative.eval
          ((x - uniformMeshNode a b M e.val) / ((b - a) / (M : ℝ))) else 0 := rfl

/-- Global 1D GLL `P_k` nodal basis function `φ_i(x)` on `[a, b]`: evaluated on the unique element
containing `x` (right-most cell at `x = b`, left-most cell at interior interfaces), and `0`
outside `[a, b]`. -/
noncomputable def glBasisFun (bc : BoundaryCondition) (a b : ℝ) (M k : ℕ)
    (i : Fin (glDofCount M k bc)) (x : ℝ) : ℝ :=
  if a ≤ x ∧ x ≤ b then
    if hM : M = 0 then 0
    else glElemBasisFun bc a b M k
      ⟨min (M - 1) (Nat.floor ((x - a) / ((b - a) / (M : ℝ)))), by omega⟩ i x
  else 0

/-- Definitional expansion of `FiniteElement.glBasisFun`. -/
theorem glBasisFun_def (bc : BoundaryCondition) (a b : ℝ) (M k : ℕ)
    (i : Fin (glDofCount M k bc)) (x : ℝ) :
    glBasisFun bc a b M k i x = if a ≤ x ∧ x ≤ b then if hM : M = 0 then 0
      else glElemBasisFun bc a b M k
        ⟨min (M - 1) (Nat.floor ((x - a) / ((b - a) / (M : ℝ)))), by omega⟩ i x else 0 := rfl

/-- Evaluation of the element-local basis function at any local GLL node `x_{e, l}` is the
Kronecker delta `δ_{glLocalToGlobal bc e l, some i}`. -/
theorem glElemBasisFun_at_elem_node (bc : BoundaryCondition) {a b : ℝ} (hab : a < b) {M k : ℕ}
    (e : Fin M) (l : Fin (k + 1)) (i : Fin (glDofCount M k bc)) :
    glElemBasisFun bc a b M k e i
      (uniformMeshNode a b M e.val +
        ((b - a) / (M : ℝ)) * Quadrature.gaussLobattoUnitNodes k l) =
      if glLocalToGlobal bc e l = some i then 1 else 0 := by
  have hM : 1 ≤ M := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨e⟩).ne')
  have hh : (b - a) / (M : ℝ) ≠ 0 := (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM)).ne'
  rw [glElemBasisFun_def, show (uniformMeshNode a b M e.val +
      ((b - a) / (M : ℝ)) * Quadrature.gaussLobattoUnitNodes k l - uniformMeshNode a b M e.val) /
        ((b - a) / (M : ℝ)) = Quadrature.gaussLobattoUnitNodes k l by
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hh],
    Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
  · split_ifs
    exacts [Lagrange.eval_basis_self (Quadrature.injective_gaussLobattoUnitNodes k).injOn
      (Finset.mem_univ _), rfl]
  · intro l' _ hl'; split_ifs
    exacts [Lagrange.eval_basis_of_ne hl' (Finset.mem_univ _), rfl]

/-- **Kronecker delta property**: `glBasisFun bc a b M k i (glDofNode bc a b M k j) = δ_{i, j}`
for all three boundary conditions when `a < b`, `1 ≤ M`, `1 ≤ k`. -/
theorem glBasisFun_at_node (bc : BoundaryCondition) {a b : ℝ} (hab : a < b) {M k : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) (i j : Fin (glDofCount M k bc)) :
    glBasisFun bc a b M k i (glDofNode bc a b M k j) = if i = j then 1 else 0 := by
  have hh_pos : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM)
  have hM0 : M ≠ 0 := by omega
  have hMk : 0 < M * k := Nat.mul_pos hM hk
  have hnode_eval : ∀ (p : Fin (M * k + 1)), ∃ (e : Fin M) (l : Fin (k + 1)),
      e.val * k + l.val = p.val ∧ glBasisFun bc a b M k i (glGlobalNode a b M k p) =
        if glLocalToGlobal bc e l = some i then 1 else 0 := fun p ↦ by
    have hmono := (strictMono_glGlobalNode hab hM hk).monotone
    have hIcc : a ≤ glGlobalNode a b M k p ∧ glGlobalNode a b M k p ≤ b :=
      ⟨by simpa [glGlobalNode_zero a b hM hk] using hmono (Fin.zero_le p),
       by simpa [glGlobalNode_last a b M k] using hmono (Fin.le_last p)⟩
    by_cases hplast : p.val = M * k
    · refine ⟨⟨M - 1, by omega⟩, Fin.last k, by simp [hplast, sub_one_mul_add_eq hM], ?_⟩
      rw [show p = Fin.last (M * k) from Fin.ext hplast, glGlobalNode_last, glBasisFun_def,
        ite_eq_left ⟨hab.le, le_rfl⟩, dite_eq_right hM0]
      have hfl : Nat.floor ((b - a) / ((b - a) / (M : ℝ))) = M := by
        rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (sub_pos.mpr hab).ne', Nat.floor_natCast]
      have hpt : b = uniformMeshNode a b M (M - 1) +
          ((b - a) / (M : ℝ)) * Quadrature.gaussLobattoUnitNodes k (Fin.last k) := by
        rw [Quadrature.gaussLobattoUnitNodes_last hk, mul_one, ← uniformMeshNode_succ,
          Nat.sub_add_cancel hM, uniformMeshNode_last a b hM]
      simp only [hfl, Nat.min_eq_left (Nat.sub_le M 1)]
      simpa only [← hpt] using glElemBasisFun_at_elem_node bc hab ⟨M - 1, by omega⟩ (Fin.last k) i
    · let e : Fin M := ⟨p.val / k, fin_div_lt_of_ne p hplast⟩
      let l : Fin (k + 1) := ⟨p.val % k, (Nat.mod_lt _ hk).trans (Nat.lt_succ_self k)⟩
      have hsum : e.val * k + l.val = p.val := by
        dsimp [e, l]; rw [mul_comm]; exact Nat.div_add_mod p.val k
      refine ⟨e, l, hsum, ?_⟩
      have hx : glGlobalNode a b M k p = uniformMeshNode a b M e.val +
          ((b - a) / (M : ℝ)) * Quadrature.gaussLobattoUnitNodes k l := by
        rw [show p = ⟨e.val * k + l.val, hsum.symm ▸ p.isLt⟩ from Fin.ext hsum.symm,
          glGlobalNode_elem_loc a b hk e l]
      have hξ_mem := Quadrature.gaussLobattoUnitNodes_mem_Icc k l
      have hξ_lt1 : Quadrature.gaussLobattoUnitNodes k l < 1 :=
        Quadrature.gaussLobattoUnitNodes_last hk ▸ Quadrature.strictMono_gaussLobattoUnitNodes hk
          (by simp only [Fin.lt_def, Fin.val_last, l]; exact Nat.mod_lt _ hk)
      have hfl : Nat.floor ((glGlobalNode a b M k p - a) / ((b - a) / (M : ℝ))) = e.val := by
        rw [show (glGlobalNode a b M k p - a) / ((b - a) / (M : ℝ)) =
            (e.val : ℝ) + Quadrature.gaussLobattoUnitNodes k l by
          rw [hx, uniformMeshNode_def, show a + (e.val : ℝ) * ((b - a) / (M : ℝ)) +
              (b - a) / (M : ℝ) * Quadrature.gaussLobattoUnitNodes k l - a =
              ((e.val : ℝ) + Quadrature.gaussLobattoUnitNodes k l) * ((b - a) / (M : ℝ)) by ring,
            mul_div_cancel_right₀ _ hh_pos.ne'], Nat.floor_eq_iff (by linarith [hξ_mem.1])]
        exact ⟨by linarith [hξ_mem.1], by linarith⟩
      rw [glBasisFun_def, ite_eq_left hIcc, dite_eq_right hM0]
      simp only [hfl, Nat.min_eq_right (show e.val ≤ M - 1 by omega)]
      rw [show (⟨e.val, by omega⟩ : Fin M) = e from rfl, hx]
      exact glElemBasisFun_at_elem_node bc hab e l i
  have hfinish : ∀ {e : Fin M} {l : Fin (k + 1)}, glLocalToGlobal bc e l = some j →
      (if glLocalToGlobal bc e l = some i then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
    intro e l hloc; rw [hloc]; by_cases hij : i = j <;> simp [hij, eq_comm]
  cases bc with
  | dirichlet =>
    have hj_lt : j.val < M * k - 1 := j.isLt
    obtain ⟨e, l, hsum, heval⟩ := hnode_eval ⟨j.val + 1, by omega⟩
    rw [glDofNode_dirichlet, heval]; have hsum' : e.val * k + l.val = j.val + 1 := hsum
    exact hfinish (by
      simp only [glLocalToGlobal_dirichlet, glLocalToGlobalDirichlet_def]
      rw [dite_eq_left (by omega)]; exact congrArg some (Fin.ext (by simp [hsum'])))
  | neumann =>
    obtain ⟨e, l, hsum, heval⟩ := hnode_eval ⟨j.val, j.isLt⟩; rw [glDofNode_neumann, heval]
    exact hfinish (by simp only [glLocalToGlobal_neumann]; exact congrArg some (Fin.ext hsum))
  | periodic =>
    have hj_lt : j.val < M * k := j.isLt
    obtain ⟨e, l, hsum, heval⟩ := hnode_eval ⟨j.val, by omega⟩
    rw [glDofNode_periodic, heval]
    exact hfinish (by
      simp only [glLocalToGlobal_periodic, hMk, ↓reduceDIte]
      exact congrArg some (Fin.ext (by
        change (e.val * k + l.val) % (M * k) = j.val; rw [hsum, Nat.mod_eq_of_lt hj_lt])))

/-- The lumped GLL mass inner product `∑ p, glMassDiag p * φ_i(x_p) * φ_j(x_p)` equals
`glMassMatrix bc a b M k i j`. -/
theorem glMassMatrix_eq_lumpedInner (bc : BoundaryCondition) {a b : ℝ} (hab : a < b) {M k : ℕ}
    (hM : 1 ≤ M) (hk : 1 ≤ k) (i j : Fin (glDofCount M k bc)) :
    glMassMatrix bc a b M k i j =
      ∑ p : Fin (glDofCount M k bc), glMassDiag bc a b M k p *
        glBasisFun bc a b M k i (glDofNode bc a b M k p) *
        glBasisFun bc a b M k j (glDofNode bc a b M k p) := by
  simp_rw [glBasisFun_at_node bc hab hM hk]
  rw [glMassMatrix_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · by_cases hij : i = j <;> simp [hij, eq_comm]
  · intro p _ hp; simp [hp.symm]

/-- The element-summed derivative inner product equals the assembled stiffness matrix
`glStiffMatrix bc a b M k i j`. -/
theorem glStiffMatrix_eq_stiffInner (bc : BoundaryCondition) {a b : ℝ} (hab : a < b) {M k : ℕ}
    (hM : 1 ≤ M) (i j : Fin (glDofCount M k bc)) :
    glStiffMatrix bc a b M k i j =
      ∑ e : Fin M, ∫ x in uniformMeshNode a b M e.val..uniformMeshNode a b M (e.val + 1),
        glElemBasisFunDeriv bc a b M k e i x * glElemBasisFunDeriv bc a b M k e j x := by
  have hh_ne : (b - a) / (M : ℝ) ≠ 0 := (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hM)).ne'
  rw [glStiffMatrix_apply]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  set h : ℝ := (b - a) / (M : ℝ); set x₀ : ℝ := uniformMeshNode a b M e.val
  rw [uniformMeshNode_succ a b M e.val]
  have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (f := fun x ↦ glElemBasisFunDeriv bc a b M k e i x * glElemBasisFunDeriv bc a b M k e j x)
    (c := h) (d := x₀) hh_ne
  simp only [mul_zero, zero_add, mul_one, smul_eq_mul, add_comm h x₀] at hcomp
  rw [← mul_inv_cancel_left₀ hh_ne (∫ x in x₀..x₀ + h, _), ← hcomp]
  let ξ := Quadrature.gaussLobattoUnitNodes k
  let term : Fin (k + 1) → Fin (k + 1) → ℝ → ℝ := fun p q t ↦
    if glLocalToGlobal bc e p = some i ∧ glLocalToGlobal bc e q = some j then
      h⁻¹ * h⁻¹ * ((Lagrange.basis Finset.univ ξ p).derivative.eval t *
        (Lagrange.basis Finset.univ ξ q).derivative.eval t) else 0
  have hcont : ∀ p q, Continuous (term p q) := fun p q ↦ by
    dsimp only [term]; split_ifs
    exacts [continuous_const.mul
      ((continuous_poly_eval_real _).mul (continuous_poly_eval_real _)), continuous_const]
  simp_rw [show ∀ t : ℝ, glElemBasisFunDeriv bc a b M k e i (h * t + x₀) *
        glElemBasisFunDeriv bc a b M k e j (h * t + x₀) =
      ∑ p : Fin (k + 1), ∑ q : Fin (k + 1), term p q t from fun t ↦ by
    have harg : (h * t + x₀ - uniformMeshNode a b M e.val) / ((b - a) / (M : ℝ)) = t := by
      change (h * t + x₀ - x₀) / h = t; rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hh_ne]
    simp only [glElemBasisFunDeriv_def, harg]
    rw [show ∀ a b c d : ℝ, (a * b) * (c * d) = (a * c) * (b * d) from fun _ _ _ _ ↦ by ring,
      Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [term, ξ]; split_ifs <;> simp_all [h]]
  rw [intervalIntegral.integral_finsetSum fun p _ ↦
    intervalIntegrable_finset_sum_zero_one Finset.univ fun q _ ↦ hcont p q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun q _ ↦ (hcont p q).intervalIntegrable _ _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp only [term, ξ]; split_ifs with hpq
  · rw [intervalIntegral.integral_const_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hh_ne,
      one_mul, glRefStiffMatrix_apply]
  · simp

/-! ### Concrete `P_1` (`k = 1`, `M = 2`, `[0, 1]`) non-vacuity witness -/

private theorem glStiffMatrix_two_one_eval (bc : BoundaryCondition)
    (i j : Fin (glDofCount 2 1 bc)) :
    glStiffMatrix bc 0 1 2 1 i j = ∑ e : Fin 2,
      ((if glLocalToGlobal bc e 0 = some i ∧ glLocalToGlobal bc e 0 = some j then (2 : ℝ) else 0) +
      (if glLocalToGlobal bc e 0 = some i ∧ glLocalToGlobal bc e 1 = some j then -2 else 0) +
      (if glLocalToGlobal bc e 1 = some i ∧ glLocalToGlobal bc e 0 = some j then -2 else 0) +
      (if glLocalToGlobal bc e 1 = some i ∧ glLocalToGlobal bc e 1 = some j then 2 else 0)) := by
  obtain ⟨hK00, hK01, hK10, hK11⟩ := glRefStiffMatrix_one
  rw [glStiffMatrix_apply]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hK00, hK01, hK10, hK11]; norm_num; ring

/-- Concrete `P_1` (`k = 1`, `M = 2`, `[0, 1]`) non-vacuity witness for Dirichlet, Neumann, and
periodic mass-lumped GLL finite elements: exact diagonal mass entries, exact stiffness entries,
positive-definite lumped mass, and positive-semidefinite stiffness. -/
theorem exists_gl1D_p1_twoElem_witness :
    glMassDiag .dirichlet 0 1 2 1 ⟨0, by decide⟩ = 1 / 2 ∧
    glStiffMatrix .dirichlet 0 1 2 1 ⟨0, by decide⟩ ⟨0, by decide⟩ = 4 ∧
    glMassDiag .neumann 0 1 2 1 ⟨0, by decide⟩ = 1 / 4 ∧
    glMassDiag .neumann 0 1 2 1 ⟨1, by decide⟩ = 1 / 2 ∧
    glMassDiag .neumann 0 1 2 1 ⟨2, by decide⟩ = 1 / 4 ∧
    glStiffMatrix .neumann 0 1 2 1 ⟨0, by decide⟩ ⟨0, by decide⟩ = 2 ∧
    glStiffMatrix .neumann 0 1 2 1 ⟨0, by decide⟩ ⟨1, by decide⟩ = -2 ∧
    glStiffMatrix .neumann 0 1 2 1 ⟨1, by decide⟩ ⟨1, by decide⟩ = 4 ∧
    glMassDiag .periodic 0 1 2 1 ⟨0, by decide⟩ = 1 / 2 ∧
    glMassDiag .periodic 0 1 2 1 ⟨1, by decide⟩ = 1 / 2 ∧
    glStiffMatrix .periodic 0 1 2 1 ⟨0, by decide⟩ ⟨0, by decide⟩ = 4 ∧
    glStiffMatrix .periodic 0 1 2 1 ⟨0, by decide⟩ ⟨1, by decide⟩ = -4 ∧
    (glMassMatrix .dirichlet 0 1 2 1).PosDef ∧ (glMassMatrix .neumann 0 1 2 1).PosDef ∧
    (glMassMatrix .periodic 0 1 2 1).PosDef ∧ (glStiffMatrix .dirichlet 0 1 2 1).PosSemidef ∧
    (glStiffMatrix .neumann 0 1 2 1).PosSemidef ∧ (glStiffMatrix .periodic 0 1 2 1).PosSemidef := by
  obtain ⟨hw0, hw1⟩ := gaussLobattoUnitRule_one_weights
  have hmid : glGlobalWeight 0 1 2 1 ⟨1, by decide⟩ = 1 / 2 := by
    change glGlobalWeight 0 1 2 1 ⟨1 * 1, by decide⟩ = 1 / 2
    rw [glGlobalWeight_interface 0 1 le_rfl le_rfl (by decide),
      show Fin.last 1 = (1 : Fin 2) from rfl, hw0, hw1]; norm_num
  have h0 : glGlobalWeight 0 1 2 1 0 = 1 / 4 := by
    rw [glGlobalWeight_zero 0 1 (by decide) le_rfl, hw0]; norm_num
  have h2 : glGlobalWeight 0 1 2 1 (Fin.last (2 * 1)) = 1 / 4 := by
    rw [glGlobalWeight_last 0 1 (by decide) le_rfl, show Fin.last 1 = (1 : Fin 2) from rfl, hw1]
    norm_num
  refine ⟨hmid, ?_, h0, hmid, h2, ?_, ?_, ?_,
    by rw [glMassDiag_periodic]; exact (glPeriodicWeight_zero 0 1 (by decide) le_rfl).trans
        (by rw [h0, h2]; norm_num),
    by rw [glMassDiag_periodic]; exact (glPeriodicWeight_of_ne_zero 0 1 ⟨1, by decide⟩
        (by decide)).trans hmid,
    ?_, ?_,
    posDef_glMassMatrix .dirichlet zero_lt_one (by decide) le_rfl,
    posDef_glMassMatrix .neumann zero_lt_one (by decide) le_rfl,
    posDef_glMassMatrix .periodic zero_lt_one (by decide) le_rfl,
    posSemidef_glStiffMatrix .dirichlet zero_lt_one (by decide) le_rfl,
    posSemidef_glStiffMatrix .neumann zero_lt_one (by decide) le_rfl,
    posSemidef_glStiffMatrix .periodic zero_lt_one (by decide) le_rfl⟩ <;>
    rw [glStiffMatrix_two_one_eval, Fin.sum_univ_two]
  · simp [glLocalToGlobalDirichlet_def]; norm_num
  · simp [glLocalToGlobalNeumann_def]
  · simp [glLocalToGlobalNeumann_def]
  · simp [glLocalToGlobalNeumann_def]; norm_num
  · simp; norm_num
  · simp; norm_num

end FiniteElement
