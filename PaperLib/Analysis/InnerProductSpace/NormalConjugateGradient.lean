module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Conjugate Gradient Method for Normal Equations on Real Hilbert Spaces

Unbundled formalization of the Conjugate Gradient method for Normal Equations (CGLS / CGNE)
for `A : H₁ →L[ℝ] H₂` between real Hilbert spaces: state & iteration (`NormalCGState`,
`normalCGInit`, `normalCGStep`, `normalCGIter`, fixed once `q_k = 0`), Hestenes–Stiefel
orthogonality / `A`-conjugacy / non-breakdown / strict residual & error monotonicity / finite
termination within `finrank ℝ H₁`, ambient & isometric intertwining, and concrete 2D non-vacuity and
stale-residual sharpness witnesses.

## Main declarations

* `NormalCGState`, `NormalCGState.stepAlpha`, `NormalCGState.stepBeta`,
  `ContinuousLinearMap.normalCGInit`--`normalCGIter`, `normalCGStep_eq_self_of_q_eq_zero`,
  `normalCGIter_eq_of_q_eq_zero`.
* `ContinuousLinearMap.normalCGIter_r_eq`, `normalCGIter_q_eq`, `normalCGIter_orthog`,
  `normalCGIter_inner_q_eq_zero`--`normalCGIter_apply_d_ne_zero`, `normalCGIter_stepAlpha_pos`,
  `normalCGIter_inner_succ_r_apply_d`, `normalCGIter_norm_succ_r_sq_eq`,
  `normalCGIter_norm_succ_r_sq_lt`, `normalCGIter_inner_r_eq_norm_sq`,
  `normalCGIter_norm_succ_x_sub_lt`, `exists_normalCGIter_q_eq_zero_of_finiteDimensional`,
  `exists_normalCGIter_normal_eq_of_finiteDimensional`.
* `ContinuousLinearMap.ambientCGInit`--`ambientCGIter`, `ambientCGStep_intertwine`,
  `ambientCGIter_intertwine_state`, `ambientCGIter_intertwine`,
  `normalCGIter_linearIsometryEquiv_conj`.
* `ContinuousLinearMap.normalCGDiagFinTwo`, `normalCGIter_diagFinTwo_witness`,
  `normalCGIter_inner_q_adjoint_stale_r_pos`, `exists_staleResidual_breaks_orthogonality_finTwo`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

/-! ### State and Step-Size Definitions -/

/-- State tuple `(x, r, q, d)` of one CGLS / CGNE iteration on `A : H₁ →L[ℝ] H₂`. -/
@[ext]
structure NormalCGState (H₁ H₂ : Type*) where
  /-- Current iterate in the domain space. -/
  x : H₁
  /-- Current residual `b - A x` in the codomain space. -/
  r : H₂
  /-- Current normal-equation residual `A.adjoint r` in the domain space. -/
  q : H₁
  /-- Current conjugate search direction in the domain space. -/
  d : H₁

namespace NormalCGState

section Alpha
variable {H₁ H₂ : Type*} [SeminormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [SeminormedAddCommGroup H₂] [NormedSpace ℝ H₂]

/-- Exact line-search step size `‖st.q‖ ^ 2 / ‖A st.d‖ ^ 2` (totalized to `0` if `A st.d = 0`). -/
def stepAlpha (A : H₁ →L[ℝ] H₂) (st : NormalCGState H₁ H₂) : ℝ :=
  ‖st.q‖ ^ 2 / ‖A st.d‖ ^ 2

theorem stepAlpha_def (A : H₁ →L[ℝ] H₂) (st : NormalCGState H₁ H₂) :
    st.stepAlpha A = ‖st.q‖ ^ 2 / ‖A st.d‖ ^ 2 := rfl

theorem stepAlpha_nonneg (A : H₁ →L[ℝ] H₂) (st : NormalCGState H₁ H₂) : 0 ≤ st.stepAlpha A :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp, grind =] theorem stepAlpha_eq_zero_of_q_eq_zero (A : H₁ →L[ℝ] H₂)
    {st : NormalCGState H₁ H₂} (hq : st.q = 0) : st.stepAlpha A = 0 := by simp [stepAlpha, hq]
end Alpha

theorem stepAlpha_pos {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (A : H₁ →L[ℝ] H₂) {st : NormalCGState H₁ H₂} (hq : st.q ≠ 0) (hd : A st.d ≠ 0) :
    0 < st.stepAlpha A :=
  div_pos (sq_pos_of_pos (norm_pos_iff.mpr hq)) (sq_pos_of_pos (norm_pos_iff.mpr hd))

/-- Direction conjugation scalar `‖q_next‖ ^ 2 / ‖q‖ ^ 2` (totalized to `0` when `q = 0`). -/
def stepBeta {H₁ : Type*} [Norm H₁] (q q_next : H₁) : ℝ := ‖q_next‖ ^ 2 / ‖q‖ ^ 2

theorem stepBeta_def {H₁ : Type*} [Norm H₁] (q q_next : H₁) :
    stepBeta q q_next = ‖q_next‖ ^ 2 / ‖q‖ ^ 2 := rfl

theorem stepBeta_nonneg {H₁ : Type*} [Norm H₁] (q q_next : H₁) : 0 ≤ stepBeta q q_next :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp, grind =] theorem stepBeta_zero_left {H₁ : Type*} [SeminormedAddCommGroup H₁] (q_next : H₁) :
    stepBeta (0 : H₁) q_next = 0 := by simp [stepBeta]

@[simp, grind =] theorem stepBeta_zero_right {H₁ : Type*} [SeminormedAddCommGroup H₁] (q : H₁) :
    stepBeta q (0 : H₁) = 0 := by simp [stepBeta]

end NormalCGState

namespace ContinuousLinearMap

/-! ### CGLS / CGNE Initialization, Step, and Iteration -/

section NormalCGDefs
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Initial CGLS / CGNE state for `A x = b` at `x₀`: `r₀ = b - A x₀`, `d₀ = q₀ = A.adjoint r₀`. -/
def normalCGInit (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) : NormalCGState H₁ H₂ :=
  let r₀ := b - A x₀; let q₀ := A.adjoint r₀; ⟨x₀, r₀, q₀, q₀⟩

theorem normalCGInit_def (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) :
    A.normalCGInit b x₀ = ⟨x₀, b - A x₀, A.adjoint (b - A x₀), A.adjoint (b - A x₀)⟩ := rfl

@[simp, grind =] theorem normalCGInit_x (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) :
    (A.normalCGInit b x₀).x = x₀ := rfl

@[simp, grind =] theorem normalCGInit_r (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) :
    (A.normalCGInit b x₀).r = b - A x₀ := rfl

@[simp, grind =] theorem normalCGInit_q (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) :
    (A.normalCGInit b x₀).q = A.adjoint (b - A x₀) := rfl

@[simp, grind =] theorem normalCGInit_d (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) :
    (A.normalCGInit b x₀).d = A.adjoint (b - A x₀) := rfl

/-- One CGLS / CGNE update step for `A`, leaving any converged state `st.q = 0` fixed. -/
def normalCGStep (A : H₁ →L[ℝ] H₂) (st : NormalCGState H₁ H₂) : NormalCGState H₁ H₂ := by
  classical exact if st.q = 0 then st else
    let α := st.stepAlpha A; let r' := st.r - α • A st.d; let q' := A.adjoint r'
    ⟨st.x + α • st.d, r', q', q' + NormalCGState.stepBeta st.q q' • st.d⟩

/-- When `st.q = 0`, `normalCGStep` leaves the state unchanged. -/
@[simp, grind =] theorem normalCGStep_eq_self_of_q_eq_zero (A : H₁ →L[ℝ] H₂)
    {st : NormalCGState H₁ H₂} (hq : st.q = 0) : A.normalCGStep st = st := by
  classical simp [normalCGStep, hq]

theorem normalCGStep_of_q_ne_zero (A : H₁ →L[ℝ] H₂) {st : NormalCGState H₁ H₂} (hq : st.q ≠ 0) :
    A.normalCGStep st =
      let α := st.stepAlpha A; let r' := st.r - α • A st.d; let q' := A.adjoint r'
      ⟨st.x + α • st.d, r', q', q' + NormalCGState.stepBeta st.q q' • st.d⟩ := by
  classical simp [normalCGStep, hq]

theorem normalCGStep_def (A : H₁ →L[ℝ] H₂) (st : NormalCGState H₁ H₂) :
    (st.q = 0 → A.normalCGStep st = st) ∧ (st.q ≠ 0 → A.normalCGStep st =
      let α := st.stepAlpha A; let r' := st.r - α • A st.d; let q' := A.adjoint r'
      ⟨st.x + α • st.d, r', q', q' + NormalCGState.stepBeta st.q q' • st.d⟩) :=
  ⟨normalCGStep_eq_self_of_q_eq_zero A, normalCGStep_of_q_ne_zero A⟩

@[simp, grind =] theorem normalCGStep_x (A : H₁ →L[ℝ] H₂) (st : NormalCGState H₁ H₂) :
    (A.normalCGStep st).x = st.x + st.stepAlpha A • st.d := by
  by_cases hq : st.q = 0 <;> [simp [hq]; rw [normalCGStep_of_q_ne_zero A hq]]

@[simp, grind =] theorem normalCGStep_r (A : H₁ →L[ℝ] H₂) (st : NormalCGState H₁ H₂) :
    (A.normalCGStep st).r = st.r - st.stepAlpha A • A st.d := by
  by_cases hq : st.q = 0 <;> [simp [hq]; rw [normalCGStep_of_q_ne_zero A hq]]

theorem normalCGStep_q_of_q_ne_zero (A : H₁ →L[ℝ] H₂) {st : NormalCGState H₁ H₂} (hq : st.q ≠ 0) :
    (A.normalCGStep st).q = A.adjoint (A.normalCGStep st).r := by
  rw [normalCGStep_r, normalCGStep_of_q_ne_zero A hq]

theorem normalCGStep_d_of_q_ne_zero (A : H₁ →L[ℝ] H₂) {st : NormalCGState H₁ H₂} (hq : st.q ≠ 0) :
    (A.normalCGStep st).d =
      (A.normalCGStep st).q + NormalCGState.stepBeta st.q (A.normalCGStep st).q • st.d := by
  rw [normalCGStep_of_q_ne_zero A hq]

/-- The `k`-th CGLS / CGNE iterate for `A x = b` starting from `x₀`. -/
def normalCGIter (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) : ℕ → NormalCGState H₁ H₂
  | 0 => A.normalCGInit b x₀
  | k + 1 => A.normalCGStep (A.normalCGIter b x₀ k)

@[simp, grind =] theorem normalCGIter_zero (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) :
    A.normalCGIter b x₀ 0 = A.normalCGInit b x₀ := rfl

@[simp, grind =] theorem normalCGIter_succ (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) (k : ℕ) :
    A.normalCGIter b x₀ (k + 1) = A.normalCGStep (A.normalCGIter b x₀ k) := rfl

/-- Once `(A.normalCGIter b x₀ k).q = 0`, all subsequent iterates `m ≥ k` stay fixed. -/
theorem normalCGIter_eq_of_q_eq_zero (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) {k m : ℕ}
    (hk : (A.normalCGIter b x₀ k).q = 0) (hkm : k ≤ m) :
    A.normalCGIter b x₀ m = A.normalCGIter b x₀ k := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ _ _ ih => rw [normalCGIter_succ, ih, normalCGStep_eq_self_of_q_eq_zero A hk]

theorem normalCGIter_q_eq_zero_of_le (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) {k m : ℕ}
    (hk : (A.normalCGIter b x₀ k).q = 0) (hkm : k ≤ m) : (A.normalCGIter b x₀ m).q = 0 := by
  rw [normalCGIter_eq_of_q_eq_zero A b x₀ hk hkm, hk]

theorem normalCGIter_q_ne_zero_of_le (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) {k m : ℕ}
    (hm : (A.normalCGIter b x₀ m).q ≠ 0) (hkm : k ≤ m) : (A.normalCGIter b x₀ k).q ≠ 0 :=
  fun hk ↦ hm (normalCGIter_q_eq_zero_of_le A b x₀ hk hkm)
end NormalCGDefs

/-! ### Residual Invariants, Orthogonality, Conjugacy, Monotonicity, and Finite Termination -/

section NormalCGTheory
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Residual invariant along CGLS / CGNE iterates: `r_k = b - A x_k` for all `k`. -/
theorem normalCGIter_r_eq (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) (k : ℕ) :
    (A.normalCGIter b x₀ k).r = b - A (A.normalCGIter b x₀ k).x := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [normalCGIter_succ, normalCGStep_r, normalCGStep_x, ih, map_add, map_smul]; abel

/-- Normal residual invariant along CGLS / CGNE iterates: `q_k = A.adjoint r_k` for all `k`. -/
theorem normalCGIter_q_eq (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) (k : ℕ) :
    (A.normalCGIter b x₀ k).q = A.adjoint (A.normalCGIter b x₀ k).r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hq : (A.normalCGIter b x₀ k).q = 0
    · rw [normalCGIter_succ, normalCGStep_eq_self_of_q_eq_zero A hq, ih]
    · exact normalCGStep_q_of_q_ne_zero A hq

/-- Whenever `q_k = 0`, the search direction `d_k` is also `0`. -/
theorem normalCGIter_d_eq_zero_of_q_eq_zero (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) (k : ℕ)
    (hq : (A.normalCGIter b x₀ k).q = 0) : (A.normalCGIter b x₀ k).d = 0 := by
  induction k with
  | zero => simpa using hq
  | succ k ih =>
    rw [normalCGIter_succ] at hq ⊢
    by_cases hqk : (A.normalCGIter b x₀ k).q = 0
    · rw [normalCGStep_eq_self_of_q_eq_zero A hqk]; exact ih hqk
    · simp [normalCGStep_d_of_q_ne_zero A hqk, hq]

/-- Unconditional direction recurrence `d_{k+1} = q_{k+1} + β_k • d_k` along `normalCGIter`. -/
theorem normalCGIter_succ_d (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) (k : ℕ) :
    (A.normalCGIter b x₀ (k + 1)).d =
      (A.normalCGIter b x₀ (k + 1)).q +
        NormalCGState.stepBeta (A.normalCGIter b x₀ k).q (A.normalCGIter b x₀ (k + 1)).q •
          (A.normalCGIter b x₀ k).d := by
  by_cases hq : (A.normalCGIter b x₀ k).q = 0
  · rw [normalCGIter_eq_of_q_eq_zero A b x₀ hq k.le_succ, hq, NormalCGState.stepBeta_zero_left,
      zero_smul, zero_add, normalCGIter_d_eq_zero_of_q_eq_zero A b x₀ k hq]
  · rw [normalCGIter_succ, normalCGStep_d_of_q_ne_zero A hq]

/-- Unconditional normal-residual recurrence `q_{k+1} = q_k - α_k • A.adjoint (A d_k)`. -/
theorem normalCGIter_succ_q (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) (k : ℕ) :
    (A.normalCGIter b x₀ (k + 1)).q =
      (A.normalCGIter b x₀ k).q -
        (A.normalCGIter b x₀ k).stepAlpha A • A.adjoint (A (A.normalCGIter b x₀ k).d) := by
  rw [normalCGIter_q_eq A b x₀ (k + 1), normalCGIter_succ, normalCGStep_r, map_sub, map_smul,
    ← normalCGIter_q_eq A b x₀ k]

private theorem normalCGIter_q_eq_zero_of_align (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) {m : ℕ}
    (halign : ⟪(A.normalCGIter b x₀ m).q, (A.normalCGIter b x₀ m).d⟫_ℝ =
      ‖(A.normalCGIter b x₀ m).q‖ ^ 2)
    (hAd : A (A.normalCGIter b x₀ m).d = 0) : (A.normalCGIter b x₀ m).q = 0 :=
  norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    rw [← halign, normalCGIter_q_eq, A.adjoint_inner_left, hAd, inner_zero_right]

/-- Combined Hestenes–Stiefel orthogonality, `A`-conjugacy, alignment, and non-breakdown theorem
for CGLS / CGNE iterates at step `k`. -/
theorem normalCGIter_orthog (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) (k : ℕ) :
    (∀ j < k, ⟪(A.normalCGIter b x₀ j).q, (A.normalCGIter b x₀ k).q⟫_ℝ = 0) ∧
    (∀ j < k, ⟪A (A.normalCGIter b x₀ j).d, A (A.normalCGIter b x₀ k).d⟫_ℝ = 0) ∧
    (∀ j < k, ⟪(A.normalCGIter b x₀ k).q, (A.normalCGIter b x₀ j).d⟫_ℝ = 0) ∧
    ⟪(A.normalCGIter b x₀ k).q, (A.normalCGIter b x₀ k).d⟫_ℝ = ‖(A.normalCGIter b x₀ k).q‖ ^ 2 ∧
    ((A.normalCGIter b x₀ k).q ≠ 0 → A (A.normalCGIter b x₀ k).d ≠ 0) := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim,
        fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, by simp, fun hq hAd ↦
        hq (normalCGIter_q_eq_zero_of_align A b x₀ (by simp) hAd)⟩
    | succ k =>
      have ih_k := ih k k.lt_succ_self
      by_cases hqk : (A.normalCGIter b x₀ k).q = 0
      · have hdk := normalCGIter_d_eq_zero_of_q_eq_zero A b x₀ k hqk
        refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, ?_, fun h ↦ (h ?_).elim⟩ <;>
          simp [hqk, hdk]
      · have hqk_ne := norm_ne_zero_iff.mpr hqk
        have hAdk_norm_ne := norm_ne_zero_iff.mpr (ih_k.2.2.2.2 hqk)
        have hinner_succ_q (u : H₁) : ⟪(A.normalCGIter b x₀ (k + 1)).q, u⟫_ℝ =
            ⟪(A.normalCGIter b x₀ k).q, u⟫_ℝ -
              (A.normalCGIter b x₀ k).stepAlpha A * ⟪A (A.normalCGIter b x₀ k).d, A u⟫_ℝ := by
          rw [normalCGIter_succ_q, inner_sub_left, real_inner_smul_left, A.adjoint_inner_left]
        have hc1 : ∀ j < k + 1,
            ⟪(A.normalCGIter b x₀ (k + 1)).q, (A.normalCGIter b x₀ j).d⟫_ℝ = 0 := fun j hj ↦ by
          rw [hinner_succ_q]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjk | rfl
          · rw [ih_k.2.2.1 j hjk, real_inner_comm, ih_k.2.1 j hjk, mul_zero, sub_zero]
          · rw [ih_k.2.2.2.1, real_inner_self_eq_norm_sq, NormalCGState.stepAlpha_def,
              div_mul_cancel₀ _ (pow_ne_zero 2 hAdk_norm_ne), sub_self]
        have ha : ∀ j < k + 1,
            ⟪(A.normalCGIter b x₀ j).q, (A.normalCGIter b x₀ (k + 1)).q⟫_ℝ = 0 := fun j hj ↦ by
          rw [real_inner_comm]
          cases j with
          | zero => simpa using hc1 0 hj
          | succ m =>
            rw [show (A.normalCGIter b x₀ (m + 1)).q = (A.normalCGIter b x₀ (m + 1)).d -
                NormalCGState.stepBeta (A.normalCGIter b x₀ m).q
                  (A.normalCGIter b x₀ (m + 1)).q • (A.normalCGIter b x₀ m).d by
                rw [normalCGIter_succ_d, add_sub_cancel_right],
              inner_sub_right, real_inner_smul_right, hc1 (m + 1) hj,
              hc1 m (Nat.lt_trans m.lt_succ_self hj), mul_zero, sub_zero]
        have hc2 : ⟪(A.normalCGIter b x₀ (k + 1)).q, (A.normalCGIter b x₀ (k + 1)).d⟫_ℝ =
            ‖(A.normalCGIter b x₀ (k + 1)).q‖ ^ 2 := by
          rw [normalCGIter_succ_d, inner_add_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq, hc1 k k.lt_succ_self, mul_zero, add_zero]
        have hb : ∀ j < k + 1,
            ⟪A (A.normalCGIter b x₀ j).d, A (A.normalCGIter b x₀ (k + 1)).d⟫_ℝ = 0 := fun j hj ↦ by
          have hj_le := Nat.lt_succ_iff.mp hj
          have hqj_ne := normalCGIter_q_ne_zero_of_le A b x₀ hqk hj_le
          refine mul_left_cancel₀
            (NormalCGState.stepAlpha_pos A hqj_ne ((ih j hj).2.2.2.2 hqj_ne)).ne' ?_
          have hinner_q : (A.normalCGIter b x₀ j).stepAlpha A *
              ⟪A (A.normalCGIter b x₀ j).d, A (A.normalCGIter b x₀ (k + 1)).q⟫_ℝ =
              ⟪(A.normalCGIter b x₀ j).q, (A.normalCGIter b x₀ (k + 1)).q⟫_ℝ -
                ⟪(A.normalCGIter b x₀ (j + 1)).q, (A.normalCGIter b x₀ (k + 1)).q⟫_ℝ := by
            rw [← A.adjoint_inner_left, ← real_inner_smul_left,
              show (A.normalCGIter b x₀ j).stepAlpha A • A.adjoint (A (A.normalCGIter b x₀ j).d) =
                (A.normalCGIter b x₀ j).q - (A.normalCGIter b x₀ (j + 1)).q by
                rw [normalCGIter_succ_q, sub_sub_cancel], inner_sub_left]
          rw [mul_zero, normalCGIter_succ_d, map_add, map_smul, inner_add_right,
            real_inner_smul_right, mul_add, hinner_q]
          rcases Nat.lt_or_eq_of_le hj_le with hjk | hjk
          · rw [ha j hj, ha (j + 1) (Nat.succ_lt_succ hjk), sub_self, zero_add,
              ih_k.2.1 j hjk, mul_zero, mul_zero]
          · subst hjk
            rw [ha j j.lt_succ_self, real_inner_self_eq_norm_sq, zero_sub,
              real_inner_self_eq_norm_sq, mul_left_comm, NormalCGState.stepAlpha_def,
              div_mul_cancel₀ _ (pow_ne_zero 2 hAdk_norm_ne), NormalCGState.stepBeta_def,
              div_mul_cancel₀ _ (pow_ne_zero 2 hqk_ne), neg_add_cancel]
        exact ⟨ha, hb, hc1, hc2, fun hq hAd ↦ hq (normalCGIter_q_eq_zero_of_align A b x₀ hc2 hAd)⟩

/-- Mutual orthogonality of normal residuals: `⟪q_j, q_k⟫_ℝ = 0` for all `j < k`. -/
theorem normalCGIter_inner_q_eq_zero (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) {j k : ℕ} (hjk : j < k) :
    ⟪(A.normalCGIter b x₀ j).q, (A.normalCGIter b x₀ k).q⟫_ℝ = 0 :=
  (A.normalCGIter_orthog b x₀ k).1 j hjk

/-- Mutual `A`-conjugacy of search directions: `⟪A d_j, A d_k⟫_ℝ = 0` for all `j < k`. -/
theorem normalCGIter_inner_apply_d_eq_zero (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) {j k : ℕ}
    (hjk : j < k) : ⟪A (A.normalCGIter b x₀ j).d, A (A.normalCGIter b x₀ k).d⟫_ℝ = 0 :=
  (A.normalCGIter_orthog b x₀ k).2.1 j hjk

/-- Orthogonality of `q_k` against earlier directions: `⟪q_k, d_j⟫_ℝ = 0` for all `j < k`. -/
theorem normalCGIter_inner_q_d_eq_zero (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) {j k : ℕ}
    (hjk : j < k) : ⟪(A.normalCGIter b x₀ k).q, (A.normalCGIter b x₀ j).d⟫_ℝ = 0 :=
  (A.normalCGIter_orthog b x₀ k).2.2.1 j hjk

/-- Alignment identity `⟪q_k, d_k⟫_ℝ = ‖q_k‖ ^ 2` for all `k`. -/
theorem normalCGIter_inner_q_d_self (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) (k : ℕ) :
    ⟪(A.normalCGIter b x₀ k).q, (A.normalCGIter b x₀ k).d⟫_ℝ = ‖(A.normalCGIter b x₀ k).q‖ ^ 2 :=
  (A.normalCGIter_orthog b x₀ k).2.2.2.1

/-- Non-breakdown of CGLS / CGNE directions: if `q_k ≠ 0`, then `A d_k ≠ 0`. -/
theorem normalCGIter_apply_d_ne_zero (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) {k : ℕ}
    (hq : (A.normalCGIter b x₀ k).q ≠ 0) : A (A.normalCGIter b x₀ k).d ≠ 0 :=
  (A.normalCGIter_orthog b x₀ k).2.2.2.2 hq

/-- Whenever `q_k ≠ 0`, the CGLS / CGNE step size `α_k` is strictly positive. -/
theorem normalCGIter_stepAlpha_pos (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) {k : ℕ}
    (hq : (A.normalCGIter b x₀ k).q ≠ 0) : 0 < (A.normalCGIter b x₀ k).stepAlpha A :=
  NormalCGState.stepAlpha_pos A hq (normalCGIter_apply_d_ne_zero A b x₀ hq)

private theorem normalCGIter_inner_succ_r_apply_d_self (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁)
    (k : ℕ) : ⟪(A.normalCGIter b x₀ (k + 1)).r, A (A.normalCGIter b x₀ k).d⟫_ℝ = 0 := by
  by_cases hq : (A.normalCGIter b x₀ k).q = 0
  · simp [normalCGIter_d_eq_zero_of_q_eq_zero A b x₀ k hq]
  · rw [normalCGIter_succ, normalCGStep_r, inner_sub_left, real_inner_smul_left,
      ← A.adjoint_inner_left, ← normalCGIter_q_eq, normalCGIter_inner_q_d_self,
      real_inner_self_eq_norm_sq, NormalCGState.stepAlpha_def, div_mul_cancel₀ _
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (normalCGIter_apply_d_ne_zero A b x₀ hq))), sub_self]

/-- Residual orthogonality against earlier `A d_j`: `⟪r_{k+1}, A d_j⟫_ℝ = 0` for `j ≤ k`
(in particular `⟪r_{k+1}, A d_k⟫_ℝ = 0`). -/
theorem normalCGIter_inner_succ_r_apply_d (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) {j k : ℕ}
    (hjk : j ≤ k) : ⟪(A.normalCGIter b x₀ (k + 1)).r, A (A.normalCGIter b x₀ j).d⟫_ℝ = 0 := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hjk
    exact normalCGIter_inner_succ_r_apply_d_self ..
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
    · rw [normalCGIter_succ, normalCGStep_r, inner_sub_left, real_inner_smul_left,
        ih (Nat.lt_succ_iff.mp hlt), real_inner_comm,
        normalCGIter_inner_apply_d_eq_zero A b x₀ hlt, mul_zero, sub_zero]
    · exact normalCGIter_inner_succ_r_apply_d_self A b x₀ (k + 1)

/-- Exact Pythagorean residual-norm identity `‖r_{k+1}‖ ^ 2 = ‖r_k‖ ^ 2 - α_k * ‖q_k‖ ^ 2`. -/
theorem normalCGIter_norm_succ_r_sq_eq (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) (k : ℕ) :
    ‖(A.normalCGIter b x₀ (k + 1)).r‖ ^ 2 = ‖(A.normalCGIter b x₀ k).r‖ ^ 2 -
      (A.normalCGIter b x₀ k).stepAlpha A * ‖(A.normalCGIter b x₀ k).q‖ ^ 2 := by
  by_cases hq : (A.normalCGIter b x₀ k).q = 0
  · rw [normalCGIter_eq_of_q_eq_zero A b x₀ hq k.le_succ]; simp [hq]
  · have hAd_ne := normalCGIter_apply_d_ne_zero A b x₀ hq
    have hpyth := congrArg (‖·‖ ^ 2) <| show (A.normalCGIter b x₀ k).r =
        (A.normalCGIter b x₀ (k + 1)).r +
          (A.normalCGIter b x₀ k).stepAlpha A • A (A.normalCGIter b x₀ k).d by
      rw [normalCGIter_succ, normalCGStep_r, sub_add_cancel]
    rw [norm_add_sq_real, real_inner_smul_right, normalCGIter_inner_succ_r_apply_d_self, mul_zero,
      mul_zero, add_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hpyth
    have hα_sq : (A.normalCGIter b x₀ k).stepAlpha A ^ 2 * ‖A (A.normalCGIter b x₀ k).d‖ ^ 2 =
        (A.normalCGIter b x₀ k).stepAlpha A * ‖(A.normalCGIter b x₀ k).q‖ ^ 2 := by
      rw [sq, mul_assoc, NormalCGState.stepAlpha_def,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hAd_ne))]
    linarith

/-- Strictly decreasing squared residual norm while `q_k ≠ 0`: `‖r_{k+1}‖ ^ 2 < ‖r_k‖ ^ 2`. -/
theorem normalCGIter_norm_succ_r_sq_lt (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) {k : ℕ}
    (hq : (A.normalCGIter b x₀ k).q ≠ 0) :
    ‖(A.normalCGIter b x₀ (k + 1)).r‖ ^ 2 < ‖(A.normalCGIter b x₀ k).r‖ ^ 2 := by
  rw [normalCGIter_norm_succ_r_sq_eq]
  linarith [mul_pos (normalCGIter_stepAlpha_pos A b x₀ hq) (sq_pos_of_pos (norm_pos_iff.mpr hq))]

/-- Strictly decreasing residual norm while `q_k ≠ 0`: `‖r_{k+1}‖ < ‖r_k‖`. -/
theorem normalCGIter_norm_succ_r_lt (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) {k : ℕ}
    (hq : (A.normalCGIter b x₀ k).q ≠ 0) :
    ‖(A.normalCGIter b x₀ (k + 1)).r‖ < ‖(A.normalCGIter b x₀ k).r‖ :=
  (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (normalCGIter_norm_succ_r_sq_lt A b x₀ hq)

/-- Monotonic nonincrease of the residual norm `‖r_k‖` along all CGLS / CGNE iterates. -/
theorem normalCGIter_norm_r_antitone (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) :
    Antitone fun k ↦ ‖(A.normalCGIter b x₀ k).r‖ :=
  antitone_nat_of_succ_le fun k ↦ by
    by_cases hq : (A.normalCGIter b x₀ k).q = 0
    · rw [normalCGIter_eq_of_q_eq_zero A b x₀ hq k.le_succ]
    · exact (normalCGIter_norm_succ_r_lt A b x₀ hq).le

/-- Residual inner-product identity: `⟪r_k, r_j⟫_ℝ = ‖r_k‖ ^ 2` whenever `j ≤ k`. -/
theorem normalCGIter_inner_r_eq_norm_sq (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) {j k : ℕ}
    (hjk : j ≤ k) :
    ⟪(A.normalCGIter b x₀ k).r, (A.normalCGIter b x₀ j).r⟫_ℝ = ‖(A.normalCGIter b x₀ k).r‖ ^ 2 := by
  have hdiff : ∀ m, j ≤ m → m ≤ k →
      ⟪(A.normalCGIter b x₀ k).r, (A.normalCGIter b x₀ j).r - (A.normalCGIter b x₀ m).r⟫_ℝ = 0 := by
    intro m hjm hmk
    induction m, hjm using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      cases k with
      | zero => omega
      | succ p =>
        rw [show (A.normalCGIter b x₀ j).r - (A.normalCGIter b x₀ (n + 1)).r =
            ((A.normalCGIter b x₀ j).r - (A.normalCGIter b x₀ n).r) +
              (A.normalCGIter b x₀ n).stepAlpha A • A (A.normalCGIter b x₀ n).d by
            rw [normalCGIter_succ, normalCGStep_r]; abel,
          inner_add_right, real_inner_smul_right, ih (Nat.le_of_succ_le hmk), zero_add,
          normalCGIter_inner_succ_r_apply_d A b x₀ (Nat.le_of_lt_succ hmk), mul_zero]
  have h0 := hdiff k hjk le_rfl
  rw [inner_sub_right, sub_eq_zero, real_inner_self_eq_norm_sq] at h0; exact h0

/-- Error–residual inner product identity when `b = A x_star`: `⟪x_star - x_k, q_j⟫_ℝ = ‖r_k‖ ^ 2`
for all `j ≤ k`. -/
theorem normalCGIter_inner_sub_x_q_eq (A : H₁ →L[ℝ] H₂) {b : H₂} {x_star : H₁}
    (hb : b = A x_star) (x₀ : H₁) {j k : ℕ} (hjk : j ≤ k) :
    ⟪x_star - (A.normalCGIter b x₀ k).x, (A.normalCGIter b x₀ j).q⟫_ℝ =
      ‖(A.normalCGIter b x₀ k).r‖ ^ 2 := by
  rw [normalCGIter_q_eq, A.adjoint_inner_right,
    show A (x_star - (A.normalCGIter b x₀ k).x) = (A.normalCGIter b x₀ k).r by
      rw [map_sub, ← hb, normalCGIter_r_eq],
    normalCGIter_inner_r_eq_norm_sq A b x₀ hjk]

/-- Error–direction nonnegativity when `b = A x_star`: `0 ≤ ⟪x_star - x_k, d_j⟫_ℝ` for `j ≤ k`. -/
theorem normalCGIter_inner_sub_x_d_nonneg (A : H₁ →L[ℝ] H₂) {b : H₂} {x_star : H₁}
    (hb : b = A x_star) (x₀ : H₁) {j k : ℕ} (hjk : j ≤ k) :
    0 ≤ ⟪x_star - (A.normalCGIter b x₀ k).x, (A.normalCGIter b x₀ j).d⟫_ℝ := by
  induction j with
  | zero =>
    change 0 ≤ ⟪x_star - (A.normalCGIter b x₀ k).x, (A.normalCGIter b x₀ 0).q⟫_ℝ
    rw [normalCGIter_inner_sub_x_q_eq A hb x₀ hjk]; exact sq_nonneg _
  | succ j ih =>
    rw [normalCGIter_succ_d, inner_add_right, real_inner_smul_right,
      normalCGIter_inner_sub_x_q_eq A hb x₀ hjk]
    exact add_nonneg (sq_nonneg _)
      (mul_nonneg (NormalCGState.stepBeta_nonneg _ _) (ih (Nat.le_of_succ_le hjk)))

/-- Exact squared-error drop identity for any reference vector `x_star`. -/
theorem normalCGIter_norm_sub_x_sq_sub_succ (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ x_star : H₁) (k : ℕ) :
    ‖(A.normalCGIter b x₀ k).x - x_star‖ ^ 2 - ‖(A.normalCGIter b x₀ (k + 1)).x - x_star‖ ^ 2 =
      (A.normalCGIter b x₀ k).stepAlpha A ^ 2 * ‖(A.normalCGIter b x₀ k).d‖ ^ 2 +
        2 * (A.normalCGIter b x₀ k).stepAlpha A *
          ⟪x_star - (A.normalCGIter b x₀ (k + 1)).x, (A.normalCGIter b x₀ k).d⟫_ℝ := by
  have hsq := congrArg (‖·‖ ^ 2) <| show x_star - (A.normalCGIter b x₀ k).x =
      (x_star - (A.normalCGIter b x₀ (k + 1)).x) +
        (A.normalCGIter b x₀ k).stepAlpha A • (A.normalCGIter b x₀ k).d by
    rw [normalCGIter_succ, normalCGStep_x]; abel
  rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
    norm_sub_rev x_star, norm_sub_rev x_star] at hsq
  linarith

/-- Strict monotonic error decrease when `b = A x_star`: for every `k` with `q_k ≠ 0`,
`‖x_{k+1} - x_star‖ < ‖x_k - x_star‖`. -/
theorem normalCGIter_norm_succ_x_sub_lt (A : H₁ →L[ℝ] H₂) {b : H₂} {x_star : H₁}
    (hb : b = A x_star) (x₀ : H₁) {k : ℕ} (hq : (A.normalCGIter b x₀ k).q ≠ 0) :
    ‖(A.normalCGIter b x₀ (k + 1)).x - x_star‖ < ‖(A.normalCGIter b x₀ k).x - x_star‖ := by
  have hα := normalCGIter_stepAlpha_pos A b x₀ hq
  have hd : (A.normalCGIter b x₀ k).d ≠ 0 :=
    fun h ↦ normalCGIter_apply_d_ne_zero A b x₀ hq (by rw [h, map_zero])
  have hdrop := mul_pos (sq_pos_of_pos hα) (sq_pos_of_pos (norm_pos_iff.mpr hd))
  have hcross : 0 ≤ 2 * (A.normalCGIter b x₀ k).stepAlpha A *
      ⟪x_star - (A.normalCGIter b x₀ (k + 1)).x, (A.normalCGIter b x₀ k).d⟫_ℝ :=
    mul_nonneg (mul_nonneg zero_le_two hα.le)
      (normalCGIter_inner_sub_x_d_nonneg A hb x₀ (Nat.le_succ k))
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [normalCGIter_norm_sub_x_sq_sub_succ A b x₀ x_star k])

/-- Monotonic nonincrease of `‖x_k - x_star‖` when `b = A x_star`. -/
theorem normalCGIter_norm_x_sub_antitone (A : H₁ →L[ℝ] H₂) {b : H₂} {x_star : H₁}
    (hb : b = A x_star) (x₀ : H₁) : Antitone fun k ↦ ‖(A.normalCGIter b x₀ k).x - x_star‖ :=
  antitone_nat_of_succ_le fun k ↦ by
    by_cases hq : (A.normalCGIter b x₀ k).q = 0
    · rw [normalCGIter_eq_of_q_eq_zero A b x₀ hq k.le_succ]
    · exact (normalCGIter_norm_succ_x_sub_lt A hb x₀ hq).le

/-- Finite-dimensional termination: if `H₁` is finite-dimensional over `ℝ`, CGLS / CGNE reaches
`q_k = 0` in at most `Module.finrank ℝ H₁` iterations. -/
theorem exists_normalCGIter_q_eq_zero_of_finiteDimensional [Module.Finite ℝ H₁]
    (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) :
    ∃ k ≤ Module.finrank ℝ H₁, (A.normalCGIter b x₀ k).q = 0 := by
  by_contra hnone; push Not at hnone
  let q : Fin (Module.finrank ℝ H₁ + 1) → H₁ := fun i ↦ (A.normalCGIter b x₀ i).q
  have hcard := (Fintype.linearIndependent_iff.2 fun c hc i ↦ by
    have hinner : ⟪q i, ∑ j, c j • q j⟫_ℝ = 0 := by rw [hc, inner_zero_right]
    rw [inner_sum, Finset.sum_eq_single i] at hinner
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_eq_zero] at hinner
      exact hinner.resolve_right
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hnone i (Nat.lt_succ_iff.mp i.isLt))))
    · intro j _ hji; rw [real_inner_smul_right]; dsimp only [q]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hlt
      · rw [real_inner_comm, normalCGIter_inner_q_eq_zero A b x₀ hlt, mul_zero]
      · rw [normalCGIter_inner_q_eq_zero A b x₀ hlt, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim : LinearIndependent ℝ q).fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard; omega

/-- Finite-dimensional normal-equation and least-squares optimality at termination. -/
theorem exists_normalCGIter_normal_eq_of_finiteDimensional [Module.Finite ℝ H₁]
    (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) :
    ∃ k ≤ Module.finrank ℝ H₁,
      A.adjoint (A (A.normalCGIter b x₀ k).x) = A.adjoint b ∧
        ∀ z : H₁, ‖b - A (A.normalCGIter b x₀ k).x‖ ≤ ‖b - A z‖ := by
  obtain ⟨k, hk_le, hqk⟩ := exists_normalCGIter_q_eq_zero_of_finiteDimensional A b x₀
  have hadj : A.adjoint (b - A (A.normalCGIter b x₀ k).x) = 0 := by
    rw [← normalCGIter_r_eq, ← normalCGIter_q_eq, hqk]
  refine ⟨k, hk_le, ?_, (A.forall_norm_sub_apply_le_iff_adjoint_apply_sub_eq_zero b _).mpr hadj⟩
  rwa [map_sub, sub_eq_zero, eq_comm] at hadj

/-- If `b = A x_star` is consistent and `q_k = 0`, then `A x_k = b`. -/
theorem normalCGIter_apply_x_eq_of_q_eq_zero (A : H₁ →L[ℝ] H₂) {b : H₂} {x_star : H₁}
    (hb : b = A x_star) (x₀ : H₁) {k : ℕ} (hq : (A.normalCGIter b x₀ k).q = 0) :
    A (A.normalCGIter b x₀ k).x = b := by
  have hr : (A.normalCGIter b x₀ k).r = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    rw [← normalCGIter_inner_sub_x_q_eq A hb x₀ le_rfl, hq, inner_zero_right]
  rw [normalCGIter_r_eq, sub_eq_zero] at hr; exact hr.symm

/-- Stale-residual sharpness lemma: if `q_k ≠ 0`, reusing the stale residual `r_k` to compute
`q_{k+1}` as `A.adjoint r_k` yields `0 < ⟪q_k, A.adjoint r_k⟫_ℝ`, violating orthogonality. -/
theorem normalCGIter_inner_q_adjoint_stale_r_pos (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) {k : ℕ}
    (hq : (A.normalCGIter b x₀ k).q ≠ 0) :
    0 < ⟪(A.normalCGIter b x₀ k).q, A.adjoint (A.normalCGIter b x₀ k).r⟫_ℝ := by
  rw [← normalCGIter_q_eq, real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hq)
end NormalCGTheory

/-! ### Isometric and Ambient-Space Intertwining -/

section AmbientCGDefs
variable {W₁ W₂ : Type*} [SeminormedAddCommGroup W₁] [NormedSpace ℝ W₁]
  [SeminormedAddCommGroup W₂] [NormedSpace ℝ W₂]

/-- Initial CGLS / CGNE state in an ambient space using `(F, G)`. -/
def ambientCGInit (F : W₁ →L[ℝ] W₂) (G : W₂ →L[ℝ] W₁) (b : W₂) (x₀ : W₁) : NormalCGState W₁ W₂ :=
  let r₀ := b - F x₀; let q₀ := G r₀; ⟨x₀, r₀, q₀, q₀⟩

theorem ambientCGInit_def (F : W₁ →L[ℝ] W₂) (G : W₂ →L[ℝ] W₁) (b : W₂) (x₀ : W₁) :
    F.ambientCGInit G b x₀ = ⟨x₀, b - F x₀, G (b - F x₀), G (b - F x₀)⟩ := rfl

@[simp, grind =] theorem ambientCGInit_x (F : W₁ →L[ℝ] W₂) (G : W₂ →L[ℝ] W₁) (b : W₂) (x₀ : W₁) :
    (F.ambientCGInit G b x₀).x = x₀ := rfl

@[simp, grind =] theorem ambientCGInit_r (F : W₁ →L[ℝ] W₂) (G : W₂ →L[ℝ] W₁) (b : W₂) (x₀ : W₁) :
    (F.ambientCGInit G b x₀).r = b - F x₀ := rfl

@[simp, grind =] theorem ambientCGInit_q (F : W₁ →L[ℝ] W₂) (G : W₂ →L[ℝ] W₁) (b : W₂) (x₀ : W₁) :
    (F.ambientCGInit G b x₀).q = G (b - F x₀) := rfl

@[simp, grind =] theorem ambientCGInit_d (F : W₁ →L[ℝ] W₂) (G : W₂ →L[ℝ] W₁) (b : W₂) (x₀ : W₁) :
    (F.ambientCGInit G b x₀).d = G (b - F x₀) := rfl

/-- One CGLS / CGNE update step in an ambient space using `(F, G)`, leaving `st.q = 0` fixed. -/
def ambientCGStep (F : W₁ →L[ℝ] W₂) (G : W₂ →L[ℝ] W₁) (st : NormalCGState W₁ W₂) :
    NormalCGState W₁ W₂ := by
  classical exact if st.q = 0 then st else let α := st.stepAlpha F; let r' := st.r - α • F st.d
    let q' := G r'; ⟨st.x + α • st.d, r', q', q' + NormalCGState.stepBeta st.q q' • st.d⟩

@[simp, grind =] theorem ambientCGStep_eq_self_of_q_eq_zero (F : W₁ →L[ℝ] W₂) (G : W₂ →L[ℝ] W₁)
    {st : NormalCGState W₁ W₂} (hq : st.q = 0) : F.ambientCGStep G st = st := by
  classical simp [ambientCGStep, hq]

theorem ambientCGStep_of_q_ne_zero (F : W₁ →L[ℝ] W₂) (G : W₂ →L[ℝ] W₁)
    {st : NormalCGState W₁ W₂} (hq : st.q ≠ 0) :
    F.ambientCGStep G st = let α := st.stepAlpha F; let r' := st.r - α • F st.d
      let q' := G r'; ⟨st.x + α • st.d, r', q', q' + NormalCGState.stepBeta st.q q' • st.d⟩ := by
  classical simp [ambientCGStep, hq]

theorem ambientCGStep_def (F : W₁ →L[ℝ] W₂) (G : W₂ →L[ℝ] W₁) (st : NormalCGState W₁ W₂) :
    (st.q = 0 → F.ambientCGStep G st = st) ∧ (st.q ≠ 0 → F.ambientCGStep G st =
      let α := st.stepAlpha F; let r' := st.r - α • F st.d; let q' := G r'
      ⟨st.x + α • st.d, r', q', q' + NormalCGState.stepBeta st.q q' • st.d⟩) :=
  ⟨ambientCGStep_eq_self_of_q_eq_zero F G, ambientCGStep_of_q_ne_zero F G⟩

@[simp, grind =] theorem ambientCGStep_x (F : W₁ →L[ℝ] W₂) (G : W₂ →L[ℝ] W₁)
    (st : NormalCGState W₁ W₂) : (F.ambientCGStep G st).x = st.x + st.stepAlpha F • st.d := by
  by_cases hq : st.q = 0 <;> [simp [hq]; rw [ambientCGStep_of_q_ne_zero F G hq]]

@[simp, grind =] theorem ambientCGStep_r (F : W₁ →L[ℝ] W₂) (G : W₂ →L[ℝ] W₁)
    (st : NormalCGState W₁ W₂) : (F.ambientCGStep G st).r = st.r - st.stepAlpha F • F st.d := by
  by_cases hq : st.q = 0 <;> [simp [hq]; rw [ambientCGStep_of_q_ne_zero F G hq]]

/-- The `k`-th ambient CGLS / CGNE iterate using `(F, G)`. -/
def ambientCGIter (F : W₁ →L[ℝ] W₂) (G : W₂ →L[ℝ] W₁) (b : W₂) (x₀ : W₁) :
    ℕ → NormalCGState W₁ W₂
  | 0 => F.ambientCGInit G b x₀
  | k + 1 => F.ambientCGStep G (F.ambientCGIter G b x₀ k)

@[simp, grind =] theorem ambientCGIter_zero (F : W₁ →L[ℝ] W₂) (G : W₂ →L[ℝ] W₁) (b : W₂)
    (x₀ : W₁) : F.ambientCGIter G b x₀ 0 = F.ambientCGInit G b x₀ := rfl

@[simp, grind =] theorem ambientCGIter_succ (F : W₁ →L[ℝ] W₂) (G : W₂ →L[ℝ] W₁) (b : W₂)
    (x₀ : W₁) (k : ℕ) :
    F.ambientCGIter G b x₀ (k + 1) = F.ambientCGStep G (F.ambientCGIter G b x₀ k) := rfl
end AmbientCGDefs

section AmbientCGIntertwining
variable {H₁ H₂ W₁ W₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

theorem normalCGInit_eq_ambientCGInit (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) :
    A.normalCGInit b x₀ = A.ambientCGInit A.adjoint b x₀ := rfl

theorem normalCGStep_eq_ambientCGStep (A : H₁ →L[ℝ] H₂) (st : NormalCGState H₁ H₂) :
    A.normalCGStep st = A.ambientCGStep A.adjoint st := by
  by_cases hq : st.q = 0
  · rw [normalCGStep_eq_self_of_q_eq_zero A hq, ambientCGStep_eq_self_of_q_eq_zero A A.adjoint hq]
  · rw [normalCGStep_of_q_ne_zero A hq, ambientCGStep_of_q_ne_zero A A.adjoint hq]

/-- `normalCGIter A` agrees with `ambientCGIter A A.adjoint` at every step `k`. -/
theorem normalCGIter_eq_ambientCGIter (A : H₁ →L[ℝ] H₂) (b : H₂) (x₀ : H₁) (k : ℕ) :
    A.normalCGIter b x₀ k = A.ambientCGIter A.adjoint b x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [normalCGIter_succ, ambientCGIter_succ, ih, normalCGStep_eq_ambientCGStep]

variable [SeminormedAddCommGroup W₁] [NormedSpace ℝ W₁]
  [SeminormedAddCommGroup W₂] [NormedSpace ℝ W₂]

/-- Single-step intertwining between `normalCGStep A` and `ambientCGStep F G` along isometric maps
`e₁`, `e₂` satisfying `F (e₁ u) = e₂ (A u)` and `G (e₂ v) = e₁ (A.adjoint v)`. -/
theorem ambientCGStep_intertwine (A : H₁ →L[ℝ] H₂) (e₁ : H₁ →L[ℝ] W₁) (e₂ : H₂ →L[ℝ] W₂)
    (F : W₁ →L[ℝ] W₂) (G : W₂ →L[ℝ] W₁) (he₁ : ∀ u, ‖e₁ u‖ = ‖u‖) (he₂ : ∀ v, ‖e₂ v‖ = ‖v‖)
    (hF : ∀ u, F (e₁ u) = e₂ (A u)) (hG : ∀ v, G (e₂ v) = e₁ (A.adjoint v))
    (st : NormalCGState H₁ H₂) :
    F.ambientCGStep G ⟨e₁ st.x, e₂ st.r, e₁ st.q, e₁ st.d⟩ =
      ⟨e₁ (A.normalCGStep st).x, e₂ (A.normalCGStep st).r,
        e₁ (A.normalCGStep st).q, e₁ (A.normalCGStep st).d⟩ := by
  have heq_zero : e₁ st.q = 0 ↔ st.q = 0 :=
    ⟨fun h ↦ norm_eq_zero.mp (by rw [← he₁ st.q, h, norm_zero]), fun h ↦ by simp [h]⟩
  have hα : NormalCGState.stepAlpha F ⟨e₁ st.x, e₂ st.r, e₁ st.q, e₁ st.d⟩ = st.stepAlpha A := by
    rw [NormalCGState.stepAlpha_def, NormalCGState.stepAlpha_def, he₁, hF, he₂]
  by_cases hq : st.q = 0
  · rw [ambientCGStep_eq_self_of_q_eq_zero F G (heq_zero.mpr hq),
      normalCGStep_eq_self_of_q_eq_zero A hq]
  · rw [ambientCGStep_of_q_ne_zero F G fun h ↦ hq (heq_zero.mp h), normalCGStep_of_q_ne_zero A hq]
    ext <;> dsimp only
    · rw [hα, map_add, map_smul]
    · rw [hα, hF, map_sub, map_smul]
    · rw [hα, hF, ← map_smul, ← map_sub, hG]
    · rw [hα, hF, ← map_smul, ← map_sub, hG, NormalCGState.stepBeta_def,
        NormalCGState.stepBeta_def, he₁, he₁, map_add, map_smul]

/-- State-level intertwining at every step `k` between `ambientCGIter F G (e₂ b) (e₁ x₀) k` and
`normalCGIter A b x₀ k`. -/
theorem ambientCGIter_intertwine_state (A : H₁ →L[ℝ] H₂) (e₁ : H₁ →L[ℝ] W₁) (e₂ : H₂ →L[ℝ] W₂)
    (F : W₁ →L[ℝ] W₂) (G : W₂ →L[ℝ] W₁) (he₁ : ∀ u, ‖e₁ u‖ = ‖u‖) (he₂ : ∀ v, ‖e₂ v‖ = ‖v‖)
    (hF : ∀ u, F (e₁ u) = e₂ (A u)) (hG : ∀ v, G (e₂ v) = e₁ (A.adjoint v))
    (b : H₂) (x₀ : H₁) (k : ℕ) :
    F.ambientCGIter G (e₂ b) (e₁ x₀) k =
      ⟨e₁ (A.normalCGIter b x₀ k).x, e₂ (A.normalCGIter b x₀ k).r,
        e₁ (A.normalCGIter b x₀ k).q, e₁ (A.normalCGIter b x₀ k).d⟩ := by
  induction k with
  | zero =>
    rw [ambientCGIter_zero, normalCGIter_zero, ambientCGInit_def, normalCGInit_def]
    dsimp only; rw [hF, ← map_sub, hG]
  | succ _ ih =>
    rw [ambientCGIter_succ, normalCGIter_succ, ih]
    exact ambientCGStep_intertwine A e₁ e₂ F G he₁ he₂ hF hG _

/-- Full state-by-state and scalar-by-scalar intertwining theorem between `ambientCGIter` and
`normalCGIter` for every iteration `k`. -/
theorem ambientCGIter_intertwine (A : H₁ →L[ℝ] H₂) (e₁ : H₁ →L[ℝ] W₁) (e₂ : H₂ →L[ℝ] W₂)
    (F : W₁ →L[ℝ] W₂) (G : W₂ →L[ℝ] W₁) (he₁ : ∀ u, ‖e₁ u‖ = ‖u‖) (he₂ : ∀ v, ‖e₂ v‖ = ‖v‖)
    (hF : ∀ u, F (e₁ u) = e₂ (A u)) (hG : ∀ v, G (e₂ v) = e₁ (A.adjoint v))
    (b : H₂) (x₀ : H₁) (k : ℕ) :
    (F.ambientCGIter G (e₂ b) (e₁ x₀) k).x = e₁ (A.normalCGIter b x₀ k).x ∧
    (F.ambientCGIter G (e₂ b) (e₁ x₀) k).r = e₂ (A.normalCGIter b x₀ k).r ∧
    (F.ambientCGIter G (e₂ b) (e₁ x₀) k).q = e₁ (A.normalCGIter b x₀ k).q ∧
    (F.ambientCGIter G (e₂ b) (e₁ x₀) k).d = e₁ (A.normalCGIter b x₀ k).d ∧
    (F.ambientCGIter G (e₂ b) (e₁ x₀) k).stepAlpha F = (A.normalCGIter b x₀ k).stepAlpha A ∧
    NormalCGState.stepBeta (F.ambientCGIter G (e₂ b) (e₁ x₀) k).q
        (F.ambientCGIter G (e₂ b) (e₁ x₀) (k + 1)).q =
      NormalCGState.stepBeta (A.normalCGIter b x₀ k).q (A.normalCGIter b x₀ (k + 1)).q := by
  have hst := ambientCGIter_intertwine_state A e₁ e₂ F G he₁ he₂ hF hG b x₀
  refine ⟨by rw [hst k], by rw [hst k], by rw [hst k], by rw [hst k], ?_, ?_⟩
  · rw [NormalCGState.stepAlpha_def, NormalCGState.stepAlpha_def, hst k, he₁, hF, he₂]
  · rw [NormalCGState.stepBeta_def, NormalCGState.stepBeta_def, hst k, hst (k + 1), he₁, he₁]
end AmbientCGIntertwining

section IsometricConj
variable {H₁ H₂ H₁' H₂' : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₁'] [InnerProductSpace ℝ H₁'] [CompleteSpace H₁']
  [NormedAddCommGroup H₂'] [InnerProductSpace ℝ H₂'] [CompleteSpace H₂']

/-- Isometric-equivalence conjugation theorem: conjugating `A : H₁ →L[ℝ] H₂` by
`e₁ : H₁ ≃ₗᵢ[ℝ] H₁'` and `e₂ : H₂ ≃ₗᵢ[ℝ] H₂'` intertwines all CGLS / CGNE states and step sizes
at every iteration `k`. -/
theorem normalCGIter_linearIsometryEquiv_conj (A : H₁ →L[ℝ] H₂)
    (e₁ : H₁ ≃ₗᵢ[ℝ] H₁') (e₂ : H₂ ≃ₗᵢ[ℝ] H₂') (b : H₂) (x₀ : H₁) (k : ℕ) :
    let A' : H₁' →L[ℝ] H₂' := (e₂ : H₂ →L[ℝ] H₂') ∘L A ∘L (e₁.symm : H₁' →L[ℝ] H₁)
    (A'.normalCGIter (e₂ b) (e₁ x₀) k).x = e₁ (A.normalCGIter b x₀ k).x ∧
    (A'.normalCGIter (e₂ b) (e₁ x₀) k).r = e₂ (A.normalCGIter b x₀ k).r ∧
    (A'.normalCGIter (e₂ b) (e₁ x₀) k).q = e₁ (A.normalCGIter b x₀ k).q ∧
    (A'.normalCGIter (e₂ b) (e₁ x₀) k).d = e₁ (A.normalCGIter b x₀ k).d ∧
    (A'.normalCGIter (e₂ b) (e₁ x₀) k).stepAlpha A' = (A.normalCGIter b x₀ k).stepAlpha A ∧
    NormalCGState.stepBeta (A'.normalCGIter (e₂ b) (e₁ x₀) k).q
        (A'.normalCGIter (e₂ b) (e₁ x₀) (k + 1)).q =
      NormalCGState.stepBeta (A.normalCGIter b x₀ k).q (A.normalCGIter b x₀ (k + 1)).q := by
  intro A'
  have hG : ∀ v : H₂, A'.adjoint ((e₂ : H₂ →L[ℝ] H₂') v) =
      (e₁ : H₁ →L[ℝ] H₁') (A.adjoint v) := fun v ↦ by
    rw [show A'.adjoint = (e₁ : H₁ →L[ℝ] H₁') ∘L A.adjoint ∘L (e₂.symm : H₂' →L[ℝ] H₂) by
      change ((e₂ : H₂ →L[ℝ] H₂') ∘L A ∘L (e₁.symm : H₁' →L[ℝ] H₁)).adjoint = _
      rw [adjoint_comp, adjoint_comp, e₁.symm.adjoint_eq_symm, e₂.adjoint_eq_symm,
        LinearIsometryEquiv.symm_symm, comp_assoc]]; simp
  have h := ambientCGIter_intertwine A (e₁ : H₁ →L[ℝ] H₁') (e₂ : H₂ →L[ℝ] H₂') A' A'.adjoint
    e₁.norm_map e₂.norm_map (fun u ↦ by simp [A']) hG b x₀ k
  simp_rw [← normalCGIter_eq_ambientCGIter] at h; exact h
end IsometricConj

/-! ### Non-Vacuity and Stale-Residual Sharpness Witnesses -/

section Witnesses

/-- Diagonal operator `(u₀, u₁) ↦ (u₀, 2 * u₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
def normalCGDiagFinTwo : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
    (2 : ℝ) • InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)

theorem normalCGDiagFinTwo_def : normalCGDiagFinTwo =
    InnerProductSpace.rankOne ℝ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
      (2 : ℝ) • InnerProductSpace.rankOne ℝ (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 1 1) := rfl

@[simp] theorem normalCGDiagFinTwo_adjoint : normalCGDiagFinTwo.adjoint = normalCGDiagFinTwo := by
  simp [normalCGDiagFinTwo_def, map_add, map_smul]

private def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a else b

private theorem add_single_eq_vec2 (a b : ℝ) :
    EuclideanSpace.single (0 : Fin 2) a + EuclideanSpace.single 1 b = vec2 a b := by
  ext i; fin_cases i <;> simp [vec2, EuclideanSpace.single]

private theorem vec2_add (a b c d : ℝ) : vec2 a b + vec2 c d = vec2 (a + c) (b + d) := by
  ext i; fin_cases i <;> simp [vec2]

private theorem vec2_sub (a b c d : ℝ) : vec2 a b - vec2 c d = vec2 (a - c) (b - d) := by
  ext i; fin_cases i <;> simp [vec2]

private theorem vec2_smul (c a b : ℝ) : c • vec2 a b = vec2 (c * a) (c * b) := by
  ext i; fin_cases i <;> simp [vec2]

private theorem vec2_inner (a b c d : ℝ) : ⟪vec2 a b, vec2 c d⟫_ℝ = a * c + b * d := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, vec2]; ring

private theorem vec2_norm_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, vec2_inner]; ring

private theorem vec2_ne_zero_of_fst {a b : ℝ} (ha : a ≠ 0) : vec2 a b ≠ 0 := fun h ↦ ha <| by
  simpa [vec2] using congrArg (· (0 : Fin 2)) h

/-- Action of `normalCGDiagFinTwo` on `EuclideanSpace.single 0 a + EuclideanSpace.single 1 b`. -/
theorem normalCGDiagFinTwo_apply_add_single (a b : ℝ) :
    normalCGDiagFinTwo (EuclideanSpace.single 0 a + EuclideanSpace.single 1 b) =
      EuclideanSpace.single 0 a + EuclideanSpace.single 1 (2 * b) := by
  rw [add_single_eq_vec2, add_single_eq_vec2, normalCGDiagFinTwo_def, add_apply, smul_apply,
    InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
    show EuclideanSpace.single (0 : Fin 2) 1 = vec2 1 0 by
      ext i; fin_cases i <;> simp [vec2, EuclideanSpace.single],
    show EuclideanSpace.single (1 : Fin 2) 1 = vec2 0 1 by
      ext i; fin_cases i <;> simp [vec2, EuclideanSpace.single],
    vec2_inner, vec2_inner, vec2_smul, smul_smul, vec2_smul, vec2_add]
  congr 1 <;> ring

private theorem normalCGDiagFinTwo_vec2 (a b : ℝ) :
    normalCGDiagFinTwo (vec2 a b) = vec2 a (2 * b) := by
  rw [← add_single_eq_vec2, normalCGDiagFinTwo_apply_add_single, add_single_eq_vec2]

/-- Concrete 2D non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for `normalCGDiagFinTwo`
(eigenvalues `1` and `2`) with `b = (1, 2)`, `x_star = (1, 1)`, and `x₀ = (0, 0)`: `q₀ ≠ 0`,
`q₁ ≠ 0`, `⟪q₀, q₁⟫_ℝ = 0`, `⟪A d₀, A d₁⟫_ℝ = 0`, and exact two-step convergence (`q₂ = 0`,
`x₂ = x_star`). -/
theorem normalCGIter_diagFinTwo_witness :
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 2
    let x_star : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    let st := normalCGDiagFinTwo.normalCGIter b 0
    (st 0).q ≠ 0 ∧ (st 1).q ≠ 0 ∧ ⟪(st 0).q, (st 1).q⟫_ℝ = 0 ∧
      ⟪normalCGDiagFinTwo (st 0).d, normalCGDiagFinTwo (st 1).d⟫_ℝ = 0 ∧
      (st 2).q = 0 ∧ (st 2).x = x_star := by
  intro b x_star st
  have hb_eq : b = vec2 1 2 := add_single_eq_vec2 1 2
  have hx_eq : x_star = vec2 1 1 := add_single_eq_vec2 1 1
  have hq0 : (st 0).q = vec2 1 4 := by
    change normalCGDiagFinTwo.adjoint (b - normalCGDiagFinTwo 0) = vec2 1 4
    rw [map_zero, sub_zero, normalCGDiagFinTwo_adjoint, hb_eq, normalCGDiagFinTwo_vec2]; norm_num
  have hα0 : (st 0).stepAlpha normalCGDiagFinTwo = 17 / 65 := by
    change ‖(st 0).q‖ ^ 2 / ‖normalCGDiagFinTwo (st 0).q‖ ^ 2 = 17 / 65
    rw [hq0, normalCGDiagFinTwo_vec2, vec2_norm_sq, vec2_norm_sq]; norm_num
  have hx1 : (st 1).x = vec2 (17 / 65) (68 / 65) := by
    rw [show st 1 = normalCGDiagFinTwo.normalCGStep (st 0) from rfl, normalCGStep_x, hα0]
    change (0 : EuclideanSpace ℝ (Fin 2)) + _ • (st 0).q = _
    rw [zero_add, hq0, vec2_smul]; norm_num
  have hq1 : (st 1).q = vec2 (48 / 65) (-12 / 65) := by
    rw [normalCGIter_q_eq, normalCGDiagFinTwo_adjoint, normalCGIter_r_eq, hx1, hb_eq,
      normalCGDiagFinTwo_vec2, vec2_sub, normalCGDiagFinTwo_vec2]; norm_num
  have hd1 : (st 1).d = vec2 (3264 / 4225) (-204 / 4225) := by
    rw [normalCGIter_succ_d]
    change (st 1).q + NormalCGState.stepBeta (st 0).q (st 1).q • (st 0).q = _
    rw [NormalCGState.stepBeta_def, hq1, hq0, vec2_norm_sq, vec2_norm_sq, vec2_smul, vec2_add]
    norm_num
  have hα1 : (st 1).stepAlpha normalCGDiagFinTwo = 65 / 68 := by
    rw [NormalCGState.stepAlpha_def, hq1, hd1, normalCGDiagFinTwo_vec2, vec2_norm_sq, vec2_norm_sq]
    norm_num
  have hx2 : (st 2).x = x_star := by
    rw [show st 2 = normalCGDiagFinTwo.normalCGStep (st 1) from rfl, normalCGStep_x, hα1, hx1,
      hd1, hx_eq, vec2_smul, vec2_add]; norm_num
  have hq2 : (st 2).q = 0 := by
    rw [normalCGIter_q_eq, normalCGIter_r_eq, hx2, hb_eq, hx_eq, normalCGDiagFinTwo_vec2, vec2_sub,
      show vec2 (1 - 1) (2 - 2 * 1) = 0 by ext i; fin_cases i <;> simp [vec2], map_zero]
  exact ⟨hq0 ▸ vec2_ne_zero_of_fst one_ne_zero, hq1 ▸ vec2_ne_zero_of_fst (by norm_num),
    normalCGIter_inner_q_eq_zero normalCGDiagFinTwo b 0 Nat.zero_lt_one,
    normalCGIter_inner_apply_d_eq_zero normalCGDiagFinTwo b 0 Nat.zero_lt_one, hq2, hx2⟩

/-- Concrete stale-residual counterexample on `EuclideanSpace ℝ (Fin 2)`: using the updated
residual `r₁` gives `⟪q₀, q₁⟫_ℝ = 0`, whereas reusing `r₀` gives
`q_stale = normalCGDiagFinTwo.adjoint r₀` with `⟪q₀, q_stale⟫_ℝ = 17 ≠ 0` and
`⟪normalCGDiagFinTwo d₀, normalCGDiagFinTwo d_stale⟫_ℝ = 130 ≠ 0`. -/
theorem exists_staleResidual_breaks_orthogonality_finTwo :
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 2
    let st₀ := normalCGDiagFinTwo.normalCGInit b 0
    let q_true := (normalCGDiagFinTwo.normalCGIter b 0 1).q
    let q_stale := normalCGDiagFinTwo.adjoint st₀.r
    let d_stale := q_stale + NormalCGState.stepBeta st₀.q q_stale • st₀.d
    ⟪st₀.q, q_true⟫_ℝ = 0 ∧ ⟪st₀.q, q_stale⟫_ℝ = 17 ∧ ⟪st₀.q, q_stale⟫_ℝ ≠ 0 ∧
      ⟪normalCGDiagFinTwo st₀.d, normalCGDiagFinTwo d_stale⟫_ℝ = 130 ∧
      ⟪normalCGDiagFinTwo st₀.d, normalCGDiagFinTwo d_stale⟫_ℝ ≠ 0 := by
  intro b st₀ q_true q_stale d_stale
  have hq0 : st₀.q = vec2 1 4 := by
    change normalCGDiagFinTwo.adjoint (b - normalCGDiagFinTwo 0) = vec2 1 4
    rw [map_zero, sub_zero, normalCGDiagFinTwo_adjoint,
      show b = vec2 1 2 from add_single_eq_vec2 1 2, normalCGDiagFinTwo_vec2]; norm_num
  have hq_inner : ⟪st₀.q, q_stale⟫_ℝ = 17 := by
    change ⟪st₀.q, st₀.q⟫_ℝ = 17; rw [hq0, vec2_inner]; norm_num
  have hd_stale : d_stale = (2 : ℝ) • st₀.q := by
    change st₀.q + NormalCGState.stepBeta st₀.q st₀.q • st₀.q = _
    rw [NormalCGState.stepBeta_def, hq0, vec2_norm_sq, div_self (by norm_num), one_smul, two_smul]
  have hAd_inner : ⟪normalCGDiagFinTwo st₀.d, normalCGDiagFinTwo d_stale⟫_ℝ = 130 := by
    change ⟪normalCGDiagFinTwo st₀.q, normalCGDiagFinTwo d_stale⟫_ℝ = 130
    rw [hd_stale, map_smul, real_inner_smul_right, hq0, normalCGDiagFinTwo_vec2, vec2_inner]
    norm_num
  exact ⟨normalCGIter_inner_q_eq_zero normalCGDiagFinTwo b 0 Nat.zero_lt_one,
    hq_inner, by norm_num [hq_inner], hAd_inner, by norm_num [hAd_inner]⟩
end Witnesses

end ContinuousLinearMap
