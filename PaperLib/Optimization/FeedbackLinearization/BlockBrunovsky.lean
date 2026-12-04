/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FeedbackLinearization.Brunovsky
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Multi-Input Multi-Output Block-Brunovsky Canonical Form and IOSS Lyapunov Function

This module extends the single-channel integrator chain in
`PaperLib.Optimization.FeedbackLinearization.Brunovsky` to general multi-input multi-output
(MIMO) block-Brunovsky systems over `ℝ` indexed by `(ι : Type*) [Fintype ι] [DecidableEq ι]` with
block dimensions `d : ι → ℕ`:

1. **Block-Brunovsky triple (`blockBrunovskyA`, `blockBrunovskyB`, `blockBrunovskyC`)**:
   block-diagonal integrator chains on `(i : ι) × Fin (d i)` with input matrix `blockBrunovskyB d`
   and output matrix `blockBrunovskyC d`, shift actions `blockBrunovskyA_mulVec`,
   `blockBrunovskyA_pow_mulVec_apply`, nilpotency `blockBrunovskyA_pow_maxDeg_eq_zero`,
   Kalman controllability `isControllable_blockBrunovsky`, and Kalman observability
   `isObservable_blockBrunovsky`.
2. **Trajectory coordinate identities and deadbeat steering**: coordinate identification
   `blockBrunovsky_state_coord_eq_output`, output delay formula
   `blockBrunovsky_output_add_relDeg_eq_input`, state-to-output-window norm bound
   `blockBrunovsky_state_sqNorm_le_outputWindow`, and finite-step deadbeat zeroing
   `blockBrunovsky_deadbeat_zero` for any horizon `L ≥ blockBrunovskyMaxDeg d`.
3. **Discrete-time IOSS quadratic Lyapunov function**: constructive existence of a symmetric
   positive-definite matrix `P` and constants `c₁, c₂ > 0` satisfying the `d_max`-step
   input-output-to-state stability (IOSS) dissipation inequality
   `exists_ioss_posDef_blockBrunovsky`.

## Main declarations

* `Matrix.blockBrunovskyA`, `Matrix.blockBrunovskyA_def`, `Matrix.blockBrunovskyA_apply`,
  `Matrix.blockBrunovskyB`, `Matrix.blockBrunovskyB_def`, `Matrix.blockBrunovskyB_apply`,
  `Matrix.blockBrunovskyC`, `Matrix.blockBrunovskyC_def`, `Matrix.blockBrunovskyC_apply`,
  `Matrix.blockBrunovskyMaxDeg`, `Matrix.blockBrunovskyMaxDeg_def`.
* `Matrix.blockBrunovskyA_mulVec`, `Matrix.blockBrunovskyA_pow_mulVec_apply`,
  `Matrix.blockBrunovskyB_mulVec`, `Matrix.blockBrunovskyC_mulVec`,
  `Matrix.blockBrunovskyA_pow_maxDeg_eq_zero`, `Matrix.isControllable_blockBrunovsky`,
  `Matrix.isObservable_blockBrunovsky`.
* `Matrix.blockBrunovsky_state_coord_eq_output`, `Matrix.blockBrunovsky_output_add_relDeg_eq_input`,
  `Matrix.blockBrunovsky_state_sqNorm_le_outputWindow`, `Matrix.blockBrunovsky_deadbeat_zero`,
  `Matrix.blockBrunovsky_deadbeat_norm_sq_le`.
* `Matrix.exists_ioss_posDef_blockBrunovsky`.
-/

public section

namespace Matrix

section BlockBrunovskyDefs

variable {ι : Type*}

/-- Block-Brunovsky state transition matrix with integrator chains of lengths `d i` on
`(i : ι) × Fin (d i)`. -/
def blockBrunovskyA [DecidableEq ι] (d : ι → ℕ) :
    Matrix ((i : ι) × Fin (d i)) ((i : ι) × Fin (d i)) ℝ :=
  Matrix.blockDiagonal' fun i ↦ brunovskyA (d i)

/-- Definitional unfolding of `Matrix.blockBrunovskyA`. -/
theorem blockBrunovskyA_def [DecidableEq ι] (d : ι → ℕ) :
    blockBrunovskyA d = Matrix.blockDiagonal' fun i ↦ brunovskyA (d i) := by rfl

/-- Entrywise evaluation of `Matrix.blockBrunovskyA`. -/
@[simp, grind =]
theorem blockBrunovskyA_apply [DecidableEq ι] (d : ι → ℕ) (p q : (i : ι) × Fin (d i)) :
    blockBrunovskyA d p q = if p.1 = q.1 ∧ p.2.1 + 1 = q.2.1 then 1 else 0 := by
  rw [blockBrunovskyA_def, Matrix.blockDiagonal'_apply]
  rcases p with ⟨pi', pj⟩
  rcases q with ⟨qi, qj⟩
  dsimp only
  by_cases h : pi' = qi
  · subst h
    simp [brunovskyA_apply]
  · simp [h]

/-- Block-Brunovsky input matrix mapping channel `j : ι` to the bottom coordinate of block `j`. -/
def blockBrunovskyB [DecidableEq ι] (d : ι → ℕ) : Matrix ((i : ι) × Fin (d i)) ι ℝ :=
  Matrix.of fun p j ↦ if p.1 = j then brunovskyB (d p.1) p.2 else 0

/-- Definitional unfolding of `Matrix.blockBrunovskyB`. -/
theorem blockBrunovskyB_def [DecidableEq ι] (d : ι → ℕ) :
    blockBrunovskyB d =
      Matrix.of fun p j ↦ if p.1 = j then brunovskyB (d p.1) p.2 else 0 := by rfl

/-- Entrywise evaluation of `Matrix.blockBrunovskyB`. -/
@[simp, grind =]
theorem blockBrunovskyB_apply [DecidableEq ι] (d : ι → ℕ) (p : (i : ι) × Fin (d i)) (j : ι) :
    blockBrunovskyB d p j = if p.1 = j ∧ p.2.1 + 1 = d p.1 then 1 else 0 := by
  rw [blockBrunovskyB_def, Matrix.of_apply, brunovskyB_apply]
  split_ifs <;> simp_all

/-- Block-Brunovsky output matrix extracting coordinate `0` of each block `i : ι`. -/
def blockBrunovskyC [DecidableEq ι] (d : ι → ℕ) : Matrix ι ((i : ι) × Fin (d i)) ℝ :=
  Matrix.of fun i q ↦ if q.1 = i then brunovskyC (d q.1) q.2 else 0

/-- Definitional unfolding of `Matrix.blockBrunovskyC`. -/
theorem blockBrunovskyC_def [DecidableEq ι] (d : ι → ℕ) :
    blockBrunovskyC d =
      Matrix.of fun i q ↦ if q.1 = i then brunovskyC (d q.1) q.2 else 0 := by rfl

/-- Entrywise evaluation of `Matrix.blockBrunovskyC`. -/
@[simp, grind =]
theorem blockBrunovskyC_apply [DecidableEq ι] (d : ι → ℕ) (i : ι) (q : (i : ι) × Fin (d i)) :
    blockBrunovskyC d i q = if q.1 = i ∧ q.2.1 = 0 then 1 else 0 := by
  rw [blockBrunovskyC_def, Matrix.of_apply, brunovskyC_apply]
  split_ifs <;> simp_all

/-- Maximum block dimension (controllability index) `d_max = sup_i d i`. -/
def blockBrunovskyMaxDeg [Fintype ι] (d : ι → ℕ) : ℕ :=
  Finset.univ.sup d

/-- Definitional unfolding of `Matrix.blockBrunovskyMaxDeg`. -/
theorem blockBrunovskyMaxDeg_def [Fintype ι] (d : ι → ℕ) :
    blockBrunovskyMaxDeg d = Finset.univ.sup d := by rfl

/-- Every block dimension is bounded above by `blockBrunovskyMaxDeg d`. -/
theorem le_blockBrunovskyMaxDeg [Fintype ι] (d : ι → ℕ) (i : ι) :
    d i ≤ blockBrunovskyMaxDeg d := by
  rw [blockBrunovskyMaxDeg_def]
  exact Finset.le_sup (Finset.mem_univ i)

end BlockBrunovskyDefs

section BlockBrunovskyLinearAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Shift action of `blockBrunovskyA d` on a state vector. -/
theorem blockBrunovskyA_mulVec (d : ι → ℕ) (x : ((i : ι) × Fin (d i)) → ℝ)
    (p : (i : ι) × Fin (d i)) :
    (blockBrunovskyA d *ᵥ x) p =
      if h : p.2.1 + 1 < d p.1 then x ⟨p.1, ⟨p.2.1 + 1, h⟩⟩ else 0 := by
  rw [mulVec, dotProduct]
  by_cases hp : p.2.1 + 1 < d p.1
  · rw [dite_eq_left hp, Finset.sum_eq_single ⟨p.1, ⟨p.2.1 + 1, hp⟩⟩]
    · simp
    · intro q _ hqp
      have hne : ¬ (p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) := by
        rintro ⟨h1, h2⟩
        apply hqp
        rcases q with ⟨qi, qj⟩
        dsimp at h1 h2
        subst h1
        congr 1
        exact Fin.ext h2.symm
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hp]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hne : ¬ (p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) := by
      rintro ⟨h1, h2⟩
      rcases q with ⟨qi, qj⟩
      dsimp at h1 h2
      subst h1
      have hq : qj.1 < d p.1 := qj.2
      omega
    simp [hne]

/-- Coordinatewise action of `(blockBrunovskyA d) ^ k` on any vector `x`. -/
theorem blockBrunovskyA_pow_mulVec_apply (d : ι → ℕ) (k : ℕ)
    (x : ((i : ι) × Fin (d i)) → ℝ) (p : (i : ι) × Fin (d i)) :
    ((blockBrunovskyA d ^ k) *ᵥ x) p =
      if h : p.2.1 + k < d p.1 then x ⟨p.1, ⟨p.2.1 + k, h⟩⟩ else 0 := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero, one_mulVec, dite_eq_left (by simp)]
    rfl
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, blockBrunovskyA_mulVec]
    by_cases h1 : p.2.1 + 1 < d p.1
    · rw [dite_eq_left h1, ih ⟨p.1, ⟨p.2.1 + 1, h1⟩⟩]
      dsimp only
      by_cases h2 : p.2.1 + 1 + k < d p.1
      · rw [dite_eq_left h2, dite_eq_left (by omega)]
        congr 2
        exact Fin.ext (by dsimp; omega)
      · rw [dite_eq_right h2, dite_eq_right (by omega)]
    · rw [dite_eq_right h1, dite_eq_right (by omega)]

/-- Input-injection action of `blockBrunovskyB d` on an input vector `v : ι → ℝ`. -/
theorem blockBrunovskyB_mulVec (d : ι → ℕ) (v : ι → ℝ) (p : (i : ι) × Fin (d i)) :
    (blockBrunovskyB d *ᵥ v) p = if p.2.1 + 1 = d p.1 then v p.1 else 0 := by
  rw [mulVec, dotProduct, Finset.sum_eq_single p.1]
  · by_cases hp : p.2.1 + 1 = d p.1
    · simp [hp]
    · simp [hp]
  · intro j _ hj
    have hne : p.1 ≠ j := hj.symm
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Output-extraction action of `blockBrunovskyC d` on a state vector `x`. -/
theorem blockBrunovskyC_mulVec (d : ι → ℕ) (x : ((i : ι) × Fin (d i)) → ℝ) (i : ι) :
    (blockBrunovskyC d *ᵥ x) i = if h : 0 < d i then x ⟨i, ⟨0, h⟩⟩ else 0 := by
  rw [mulVec, dotProduct]
  by_cases hi : 0 < d i
  · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i, ⟨0, hi⟩⟩]
    · simp
    · intro q _ hqi
      have hne : ¬ (q.1 = i ∧ q.2.1 = 0) := by
        rintro ⟨h1, h2⟩
        apply hqi
        rcases q with ⟨qi, qj⟩
        dsimp at h1 h2
        subst h1
        congr 1
        exact Fin.ext h2
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hi]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hne : ¬ (q.1 = i ∧ q.2.1 = 0) := by
      rintro ⟨h1, _⟩
      rcases q with ⟨qi, qj⟩
      dsimp at h1
      subst h1
      exact hi qj.pos
    simp [hne]

/-- `blockBrunovskyA d` is nilpotent of index at most `blockBrunovskyMaxDeg d`. -/
theorem blockBrunovskyA_pow_maxDeg_eq_zero (d : ι → ℕ) :
    blockBrunovskyA d ^ blockBrunovskyMaxDeg d = 0 := by
  ext p q
  have h1 : (blockBrunovskyA d ^ blockBrunovskyMaxDeg d) p q =
      ((blockBrunovskyA d ^ blockBrunovskyMaxDeg d) *ᵥ Pi.single q (1 : ℝ)) p := by
    rw [mulVec, dotProduct, Finset.sum_eq_single q]
    · simp
    · intro r _ hr
      simp [hr]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [h1, blockBrunovskyA_pow_mulVec_apply]
  have hmax : d p.1 ≤ blockBrunovskyMaxDeg d := le_blockBrunovskyMaxDeg d p.1
  have hnot : ¬ (p.2.1 + blockBrunovskyMaxDeg d < d p.1) := by omega
  rw [dite_eq_right hnot]
  rfl

/-- Every block-Brunovsky pair `(blockBrunovskyA d, blockBrunovskyB d)` is Kalman controllable. -/
theorem isControllable_blockBrunovsky (d : ι → ℕ) :
    IsControllable (blockBrunovskyA d) (blockBrunovskyB d) := by
  rw [isControllable_iff, Submodule.eq_top_iff']
  intro x
  rw [show x = ∑ p : (i : ι) × Fin (d i), x p • Pi.single p (1 : ℝ) by
    ext q; simp [Pi.single_apply]]
  refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ (x p) ?_
  have hpow :
      (blockBrunovskyA d ^ (d p.1 - 1 - p.2.1) * blockBrunovskyB d) *ᵥ
          Pi.single p.1 (1 : ℝ) =
        Pi.single p (1 : ℝ) := by
    rw [← mulVec_mulVec]
    ext q
    rw [blockBrunovskyA_pow_mulVec_apply, Pi.single_apply]
    by_cases hlt : q.2.1 + (d p.1 - 1 - p.2.1) < d q.1
    · rw [dite_eq_left hlt, blockBrunovskyB_mulVec]
      dsimp only
      rw [Pi.single_apply]
      by_cases h1 : q.1 = p.1
      · rcases p with ⟨pi', pj⟩
        rcases q with ⟨qi, qj⟩
        dsimp only at hlt h1 ⊢
        subst h1
        have hpj : pj.1 < d qi := pj.2
        by_cases h2 : qj.1 + (d qi - 1 - pj.1) + 1 = d qi
        · have heq : qj = pj := Fin.ext (by omega)
          subst heq
          simp [h2]
        · have hne : (⟨qi, qj⟩ : (i : ι) × Fin (d i)) ≠ ⟨qi, pj⟩ := by
            intro h
            have hval : qj.1 = pj.1 := congrArg (fun r ↦ r.2.1) h
            omega
          simp [h2, hne]
      · have hne : q ≠ p := fun h ↦ h1 (congrArg Sigma.fst h)
        rw [ite_eq_right hne, ite_eq_right h1, ite_self]
    · rw [dite_eq_right hlt]
      have hne : q ≠ p := by
        intro h
        have hp2 : p.2.1 < d p.1 := p.2.2
        rw [h] at hlt
        omega
      rw [ite_eq_right hne]
  rw [← hpow]
  exact pow_mul_mulVec_mem_reachableSubmodule (blockBrunovskyA d) (blockBrunovskyB d)
    (d p.1 - 1 - p.2.1) (Pi.single p.1 (1 : ℝ))

/-- Every block-Brunovsky pair `(blockBrunovskyA d, blockBrunovskyC d)` is Kalman observable. -/
theorem isObservable_blockBrunovsky (d : ι → ℕ) :
    IsObservable (blockBrunovskyA d) (blockBrunovskyC d) := by
  rw [isObservable_iff_forall_eq_zero]
  intro x hx
  ext p
  rcases p with ⟨i, j⟩
  have hk := congrFun (hx j.1) i
  rw [← mulVec_mulVec, blockBrunovskyC_mulVec, Pi.zero_apply] at hk
  have hpos : 0 < d i := j.pos
  rw [dite_eq_left hpos, blockBrunovskyA_pow_mulVec_apply] at hk
  dsimp only at hk
  have hlt : 0 + j.1 < d i := by simp
  rw [dite_eq_left hlt] at hk
  rw [Pi.zero_apply, ← hk]
  congr 2
  exact Fin.ext (Nat.zero_add _).symm

end BlockBrunovskyLinearAlgebra

section BlockBrunovskyTrajectories

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In a block-Brunovsky trajectory `ξ (k + 1) = A ξ k + B v k`, `y k = C ξ k`, every state
coordinate `ξ k ⟨i, j⟩` equals the future output `y (k + j.1) i`. -/
theorem blockBrunovsky_state_coord_eq_output {d : ι → ℕ}
    {ξ : ℕ → ((i : ι) × Fin (d i)) → ℝ} {v y : ℕ → ι → ℝ}
    (hξ : ∀ k, ξ (k + 1) = blockBrunovskyA d *ᵥ ξ k + blockBrunovskyB d *ᵥ v k)
    (hy : ∀ k, y k = blockBrunovskyC d *ᵥ ξ k) (k : ℕ) (p : (i : ι) × Fin (d i)) :
    ξ k p = y (k + p.2.1) p.1 := by
  rcases p with ⟨i, ⟨j, hj⟩⟩
  induction j generalizing k with
  | zero =>
    rw [Nat.add_zero, hy k, blockBrunovskyC_mulVec, dite_eq_left hj]
  | succ j ih =>
    have hj_lt : j < d i := by omega
    have hstep := congrFun (hξ k) ⟨i, ⟨j, hj_lt⟩⟩
    rw [Pi.add_apply, blockBrunovskyA_mulVec, dite_eq_left hj, blockBrunovskyB_mulVec] at hstep
    have hne : j + 1 ≠ d i := by omega
    rw [ite_eq_right hne, add_zero] at hstep
    have ihk := ih (k + 1) hj_lt
    rw [show k + 1 + j = k + (j + 1) by omega] at ihk
    dsimp only at hstep ihk ⊢
    rw [← hstep, ihk]

/-- When every block has positive dimension `0 < d i`, the `i`-th output at time `k + d i` equals
the synthetic input `v k i`. -/
theorem blockBrunovsky_output_add_relDeg_eq_input {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    {ξ : ℕ → ((i : ι) × Fin (d i)) → ℝ} {v y : ℕ → ι → ℝ}
    (hξ : ∀ k, ξ (k + 1) = blockBrunovskyA d *ᵥ ξ k + blockBrunovskyB d *ᵥ v k)
    (hy : ∀ k, y k = blockBrunovskyC d *ᵥ ξ k) (k : ℕ) (i : ι) :
    y (k + d i) i = v k i := by
  have hdi : 0 < d i := hd i
  obtain ⟨r, hr⟩ : ∃ r, d i = r + 1 := ⟨d i - 1, by omega⟩
  have hlast : r < d i := by omega
  have h1 := blockBrunovsky_state_coord_eq_output hξ hy (k + 1) ⟨i, ⟨r, hlast⟩⟩
  dsimp only at h1
  rw [show k + 1 + r = k + d i by omega] at h1
  have h2 := congrFun (hξ k) ⟨i, ⟨r, hlast⟩⟩
  rw [Pi.add_apply, blockBrunovskyA_mulVec] at h2
  dsimp only at h2
  rw [dite_eq_right (by omega), zero_add, blockBrunovskyB_mulVec] at h2
  dsimp only at h2
  rw [ite_eq_left (by omega)] at h2
  rw [← h1, h2]

/-- Every state entry squared norm `∑ p, (ξ t p) ^ 2` is bounded by the `d_max`-step output window
energy `∑ s < d_max, ∑ i, (y (t + s) i) ^ 2`. -/
theorem blockBrunovsky_state_sqNorm_le_outputWindow {d : ι → ℕ}
    {ξ : ℕ → ((i : ι) × Fin (d i)) → ℝ} {v y : ℕ → ι → ℝ}
    (hξ : ∀ k, ξ (k + 1) = blockBrunovskyA d *ᵥ ξ k + blockBrunovskyB d *ᵥ v k)
    (hy : ∀ k, y k = blockBrunovskyC d *ᵥ ξ k) (t : ℕ) :
    ∑ p : (i : ι) × Fin (d i), (ξ t p) ^ 2 ≤
      ∑ s ∈ Finset.range (blockBrunovskyMaxDeg d), ∑ i : ι, (y (t + s) i) ^ 2 := by
  calc
    ∑ p : (i : ι) × Fin (d i), (ξ t p) ^ 2
        = ∑ i : ι, ∑ j : Fin (d i), (y (t + j.1) i) ^ 2 := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [blockBrunovsky_state_coord_eq_output hξ hy t ⟨i, j⟩]
    _ ≤ ∑ i : ι, ∑ s ∈ Finset.range (blockBrunovskyMaxDeg d), (y (t + s) i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Fin.sum_univ_eq_sum_range (fun s ↦ (y (t + s) i) ^ 2) (d i)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (le_blockBrunovskyMaxDeg d i)) (fun _ _ _ ↦ sq_nonneg _)
    _ = ∑ s ∈ Finset.range (blockBrunovskyMaxDeg d), ∑ i : ι, (y (t + s) i) ^ 2 :=
      Finset.sum_comm

/-- Applying zero synthetic input (`v (t + s) = 0`) for `0 ≤ s < L` gives nonincreasing state
squared norm `∑ p, (ξ (t + s) p)^2 ≤ ∑ p, (ξ t p)^2`. -/
theorem blockBrunovsky_deadbeat_norm_sq_le {d : ι → ℕ}
    {ξ : ℕ → ((i : ι) × Fin (d i)) → ℝ} {v : ℕ → ι → ℝ}
    (hξ : ∀ k, ξ (k + 1) = blockBrunovskyA d *ᵥ ξ k + blockBrunovskyB d *ᵥ v k)
    (t s : ℕ) (hv : ∀ k < s, v (t + k) = 0) :
    ∑ p : (i : ι) × Fin (d i), (ξ (t + s) p) ^ 2 ≤
      ∑ p : (i : ι) × Fin (d i), (ξ t p) ^ 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs_le : ∑ p, (ξ (t + s) p) ^ 2 ≤ ∑ p, (ξ t p) ^ 2 :=
      ih fun k hk ↦ hv k (Nat.lt_succ_of_lt hk)
    have hstep : ∑ p, (ξ (t + (s + 1)) p) ^ 2 ≤ ∑ p, (ξ (t + s) p) ^ 2 := by
      rw [show t + (s + 1) = (t + s) + 1 by omega, hξ (t + s), hv s (Nat.lt_succ_self s),
        mulVec_zero, add_zero, Fintype.sum_sigma, Fintype.sum_sigma]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsub : ∀ j : Fin (d i), ((blockBrunovskyA d *ᵥ ξ (t + s)) ⟨i, j⟩) ^ 2 =
          if h : j.1 + 1 < d i then (ξ (t + s) ⟨i, ⟨j.1 + 1, h⟩⟩) ^ 2 else 0 := by
        intro j
        rw [blockBrunovskyA_mulVec]
        dsimp only
        split_ifs <;> simp
      simp_rw [hsub]
      let U := Finset.univ.filter (fun j : Fin (d i) ↦ j.1 + 1 < d i)
      have hinj : ∑ j ∈ U,
          (if h : j.1 + 1 < d i then (ξ (t + s) ⟨i, ⟨j.1 + 1, h⟩⟩) ^ 2 else 0) ≤
          ∑ k : Fin (d i), (ξ (t + s) ⟨i, k⟩) ^ 2 := by
        refine Finset.sum_le_sum_of_injOn (fun j : Fin (d i) ↦ ⟨(j.1 + 1) % d i,
          Nat.mod_lt _ (Fin.pos j)⟩) ?_ ?_ ?_ ?_
        · intro j₁ hj₁ j₂ hj₂ hij
          have h1 : j₁.1 + 1 < d i := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2
          have h2 : j₂.1 + 1 < d i := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2
          have hv : (j₁.1 + 1) % d i = (j₂.1 + 1) % d i := congrArg Fin.val hij
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
          exact Fin.ext (by omega)
        · intro k _
          exact Finset.mem_univ _
        · intro j hj
          have h1 : j.1 + 1 < d i := (Finset.mem_filter.mp hj).2
          rw [dite_eq_left h1]
          have heq : (⟨(j.1 + 1) % d i, Nat.mod_lt _ (Fin.pos j)⟩ : Fin (d i)) =
              ⟨j.1 + 1, h1⟩ := Fin.ext (Nat.mod_eq_of_lt h1)
          rw [heq]
        · intro k _ _
          exact sq_nonneg _
      have hite : (∑ j : Fin (d i),
          if h : j.1 + 1 < d i then (ξ (t + s) ⟨i, ⟨j.1 + 1, h⟩⟩) ^ 2 else 0) =
          ∑ j ∈ U,
            if h : j.1 + 1 < d i then (ξ (t + s) ⟨i, ⟨j.1 + 1, h⟩⟩) ^ 2 else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.1 + 1 < d i <;> simp [hj]
      rw [hite]
      exact hinj
    exact hstep.trans hs_le

/-- Finite-step deadbeat steering for block-Brunovsky trajectories: setting `v (t + s) = 0` for
all `s < L` with `L ≥ blockBrunovskyMaxDeg d` drives `ξ (t + L) = 0`. -/
theorem blockBrunovsky_deadbeat_zero {d : ι → ℕ}
    {ξ : ℕ → ((i : ι) × Fin (d i)) → ℝ} {v : ℕ → ι → ℝ}
    (hξ : ∀ k, ξ (k + 1) = blockBrunovskyA d *ᵥ ξ k + blockBrunovskyB d *ᵥ v k)
    (t L : ℕ) (hL : blockBrunovskyMaxDeg d ≤ L) (hv : ∀ k < L, v (t + k) = 0) :
    ξ (t + L) = 0 := by
  have hpow : ∀ s ≤ L, ξ (t + s) = (blockBrunovskyA d ^ s) *ᵥ ξ t := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
      rw [show t + (s + 1) = (t + s) + 1 by omega, hξ (t + s), hv s (by omega), mulVec_zero,
        add_zero, ih (Nat.le_of_lt hs), pow_succ', mulVec_mulVec]
  rw [hpow L le_rfl]
  have hsplit : L = (L - blockBrunovskyMaxDeg d) + blockBrunovskyMaxDeg d := by omega
  rw [hsplit, pow_add, blockBrunovskyA_pow_maxDeg_eq_zero, mul_zero, zero_mulVec]

end BlockBrunovskyTrajectories

section BlockBrunovskyIOSS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma blockBrunovsky_future_state_sqNorm_le {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    {ξ : ℕ → ((i : ι) × Fin (d i)) → ℝ} {v y : ℕ → ι → ℝ}
    (hξ : ∀ k, ξ (k + 1) = blockBrunovskyA d *ᵥ ξ k + blockBrunovskyB d *ᵥ v k)
    (hy : ∀ k, y k = blockBrunovskyC d *ᵥ ξ k) (t : ℕ) :
    ∑ p : (i : ι) × Fin (d i), (ξ (t + blockBrunovskyMaxDeg d) p) ^ 2 ≤
      ∑ s ∈ Finset.range (blockBrunovskyMaxDeg d), ∑ i : ι, (v (t + s) i) ^ 2 := by
  let dMax := blockBrunovskyMaxDeg d
  rw [Fintype.sum_sigma]
  calc
    ∑ i : ι, ∑ j : Fin (d i), (ξ (t + dMax) ⟨i, j⟩) ^ 2
        = ∑ i : ι, ∑ j : Fin (d i), (v (t + (dMax + j.1 - d i)) i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hcoord := blockBrunovsky_state_coord_eq_output hξ hy (t + dMax) ⟨i, j⟩
      have hle : d i ≤ dMax := le_blockBrunovskyMaxDeg d i
      have hout := blockBrunovsky_output_add_relDeg_eq_input hd hξ hy (t + (dMax + j.1 - d i)) i
      have heq : t + (dMax + j.1 - d i) + d i = t + dMax + j.1 := by omega
      rw [hcoord, ← heq, hout]
    _ ≤ ∑ i : ι, ∑ s ∈ Finset.range dMax, (v (t + s) i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle : d i ≤ dMax := le_blockBrunovskyMaxDeg d i
      let f : Fin (d i) ↪ ℕ :=
        ⟨fun j ↦ dMax + j.1 - d i, fun j₁ j₂ hj ↦ by
          have h1 : d i ≤ dMax + j₁.1 := by omega
          have h2 : d i ≤ dMax + j₂.1 := by omega
          exact Fin.ext (by dsimp at hj; omega)⟩
      have hsub : Finset.univ.map f ⊆ Finset.range dMax := by
        intro s hs
        rw [Finset.mem_map] at hs
        rcases hs with ⟨j, _, rfl⟩
        rw [Finset.mem_range]
        dsimp [f]
        have hj := j.2
        change dMax + j.1 - d i < dMax
        omega
      calc
        ∑ j : Fin (d i), (v (t + (dMax + j.1 - d i)) i) ^ 2
            = ∑ s ∈ Finset.univ.map f, (v (t + s) i) ^ 2 := by
          rw [Finset.sum_map]
          rfl
        _ ≤ ∑ s ∈ Finset.range dMax, (v (t + s) i) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
    _ = ∑ s ∈ Finset.range dMax, ∑ i : ι, (v (t + s) i) ^ 2 := Finset.sum_comm

private lemma blockBrunovsky_window_state_sqNorm_le {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    {ξ : ℕ → ((i : ι) × Fin (d i)) → ℝ} {v y : ℕ → ι → ℝ}
    (hξ : ∀ k, ξ (k + 1) = blockBrunovskyA d *ᵥ ξ k + blockBrunovskyB d *ᵥ v k)
    (hy : ∀ k, y k = blockBrunovskyC d *ᵥ ξ k) (t : ℕ) :
    ∑ s ∈ Finset.range (blockBrunovskyMaxDeg d), ∑ p : (i : ι) × Fin (d i), (ξ (t + s) p) ^ 2 ≤
      (blockBrunovskyMaxDeg d : ℝ) *
        ((∑ s ∈ Finset.range (blockBrunovskyMaxDeg d), ∑ i : ι, (v (t + s) i) ^ 2) +
          ∑ s ∈ Finset.range (blockBrunovskyMaxDeg d), ∑ i : ι, (y (t + s) i) ^ 2) := by
  let dMax := blockBrunovskyMaxDeg d
  have hstep : ∀ s ∈ Finset.range dMax,
      ∑ p : (i : ι) × Fin (d i), (ξ (t + s) p) ^ 2 ≤
        (∑ r ∈ Finset.range dMax, ∑ i : ι, (v (t + r) i) ^ 2) +
          ∑ r ∈ Finset.range dMax, ∑ i : ι, (y (t + r) i) ^ 2 := by
    intro s hs
    have hs_lt : s < dMax := Finset.mem_range.mp hs
    rw [Fintype.sum_sigma]
    have hsplit : ∀ i : ι,
        ∑ j : Fin (d i), (ξ (t + s) ⟨i, j⟩) ^ 2 ≤
          (∑ r ∈ Finset.range dMax, (y (t + r) i) ^ 2) +
            ∑ r ∈ Finset.range dMax, (v (t + r) i) ^ 2 := by
      intro i
      have hcoord : ∀ j : Fin (d i), (ξ (t + s) ⟨i, j⟩) ^ 2 =
          if s + j.1 < d i then (y (t + (s + j.1)) i) ^ 2
          else (v (t + (s + j.1 - d i)) i) ^ 2 := by
        intro j
        rw [blockBrunovsky_state_coord_eq_output hξ hy (t + s) ⟨i, j⟩]
        split_ifs with hlt
        · rw [add_assoc]
        · have hout := blockBrunovsky_output_add_relDeg_eq_input hd hξ hy (t + (s + j.1 - d i)) i
          have heq : t + (s + j.1 - d i) + d i = t + s + j.1 := by omega
          rw [← heq, hout]
      simp_rw [hcoord]
      rw [Finset.sum_ite]
      refine add_le_add ?_ ?_
      · let U₁ := Finset.univ.filter (fun j : Fin (d i) ↦ s + j.1 < d i)
        let f₁ : Fin (d i) ↪ ℕ :=
          ⟨fun j ↦ s + j.1, fun j₁ j₂ hj ↦ Fin.ext (by dsimp at hj; omega)⟩
        have hsub₁ : U₁.map f₁ ⊆ Finset.range dMax := by
          intro r hr
          rw [Finset.mem_map] at hr
          rcases hr with ⟨j, hj, rfl⟩
          have hjf : s + j.1 < d i := (Finset.mem_filter.mp hj).2
          have hle : d i ≤ dMax := le_blockBrunovskyMaxDeg d i
          rw [Finset.mem_range]
          dsimp [f₁]
          change s + j.1 < dMax
          omega
        calc
          ∑ j ∈ U₁, (y (t + (s + j.1)) i) ^ 2
              = ∑ r ∈ U₁.map f₁, (y (t + r) i) ^ 2 := by
            rw [Finset.sum_map]
            rfl
          _ ≤ ∑ r ∈ Finset.range dMax, (y (t + r) i) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub₁ (fun _ _ _ ↦ sq_nonneg _)
      · let U₂ := Finset.univ.filter (fun j : Fin (d i) ↦ ¬ (s + j.1 < d i))
        refine Finset.sum_le_sum_of_injOn (fun j : Fin (d i) ↦ s + j.1 - d i) ?_ ?_ ?_ ?_
        · intro j₁ hj₁ j₂ hj₂ hij
          have h1 : ¬ (s + j₁.1 < d i) := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2
          have h2 : ¬ (s + j₂.1 < d i) := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2
          exact Fin.ext (by dsimp at hij; omega)
        · intro r hr
          rw [Finset.mem_image] at hr
          rcases hr with ⟨j, hj, rfl⟩
          have hjf : ¬ (s + j.1 < d i) := (Finset.mem_filter.mp hj).2
          have hj_lt := j.2
          rw [Finset.mem_range]
          omega
        · intro j _
          exact le_rfl
        · intro r _ _
          exact sq_nonneg _
    calc
      ∑ i : ι, ∑ j : Fin (d i), (ξ (t + s) ⟨i, j⟩) ^ 2
          ≤ ∑ i : ι, ((∑ r ∈ Finset.range dMax, (y (t + r) i) ^ 2) +
              ∑ r ∈ Finset.range dMax, (v (t + r) i) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hsplit i
      _ = (∑ r ∈ Finset.range dMax, ∑ i : ι, (v (t + r) i) ^ 2) +
            ∑ r ∈ Finset.range dMax, ∑ i : ι, (y (t + r) i) ^ 2 := by
        rw [Finset.sum_add_distrib, add_comm]
        congr 1 <;> exact Finset.sum_comm
  calc
    ∑ s ∈ Finset.range dMax, ∑ p : (i : ι) × Fin (d i), (ξ (t + s) p) ^ 2
        ≤ ∑ _s ∈ Finset.range dMax,
            ((∑ r ∈ Finset.range dMax, ∑ i : ι, (v (t + r) i) ^ 2) +
              ∑ r ∈ Finset.range dMax, ∑ i : ι, (y (t + r) i) ^ 2) :=
      Finset.sum_le_sum hstep
    _ = (dMax : ℝ) *
          ((∑ r ∈ Finset.range dMax, ∑ i : ι, (v (t + r) i) ^ 2) +
            ∑ r ∈ Finset.range dMax, ∑ i : ι, (y (t + r) i) ^ 2) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Constructive Discrete-Time IOSS Quadratic Lyapunov Function** for MIMO block-Brunovsky
systems (`∀ i, 0 < d i`): there exists a symmetric positive-definite matrix `P` and constants
`c₁, c₂ > 0` such that `W_t = ξ_tᵀ P ξ_t` satisfies the `d_max`-step IOSS dissipation inequality
`W_{t+d_max} - W_t ≤ -(1/2) ∑_{s < d_max} ‖ξ_{t+s}‖₂² + c₁ ∑ ‖v_{t+s}‖₂² + c₂ ∑ ‖y_{t+s}‖₂²`. -/
theorem exists_ioss_posDef_blockBrunovsky {d : ι → ℕ} (hd : ∀ i, 0 < d i) :
    ∃ P : Matrix ((i : ι) × Fin (d i)) ((i : ι) × Fin (d i)) ℝ,
      P.PosDef ∧ P.IsSymm ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (ξ : ℕ → ((i : ι) × Fin (d i)) → ℝ) (v y : ℕ → ι → ℝ) (t : ℕ),
        (∀ k, ξ (k + 1) = blockBrunovskyA d *ᵥ ξ k + blockBrunovskyB d *ᵥ v k) →
        (∀ k, y k = blockBrunovskyC d *ᵥ ξ k) →
        let dMax := blockBrunovskyMaxDeg d
        (ξ (t + dMax) ⬝ᵥ (P *ᵥ ξ (t + dMax))) - (ξ t ⬝ᵥ (P *ᵥ ξ t)) ≤
          -(1 / 2 : ℝ) * ∑ s ∈ Finset.range dMax, ∑ p, (ξ (t + s) p) ^ 2 +
            c₁ * ∑ s ∈ Finset.range dMax, ∑ i, (v (t + s) i) ^ 2 +
            c₂ * ∑ s ∈ Finset.range dMax, ∑ i, (y (t + s) i) ^ 2 := by
  let dMax := blockBrunovskyMaxDeg d
  refine ⟨1, Matrix.PosDef.one, Matrix.isSymm_one,
    1 + (dMax : ℝ) / 2, (dMax : ℝ) / 2 + 1, by positivity, by positivity, ?_⟩
  intro ξ v y t hξ hy
  dsimp only
  simp only [one_mulVec, dotProduct]
  have hfut := blockBrunovsky_future_state_sqNorm_le hd hξ hy t
  have hwin := blockBrunovsky_window_state_sqNorm_le hd hξ hy t
  have heq : ∀ z : ((i : ι) × Fin (d i)) → ℝ, ∑ p, z p * z p = ∑ p, (z p) ^ 2 := fun z ↦
    Finset.sum_congr rfl fun p _ ↦ (sq (z p)).symm
  rw [heq, heq]
  have h0 : 0 ≤ ∑ p, (ξ t p) ^ 2 := Finset.sum_nonneg fun p _ ↦ sq_nonneg _
  have hy_nn : 0 ≤ ∑ s ∈ Finset.range dMax, ∑ i, (y (t + s) i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

end BlockBrunovskyIOSS

end Matrix
