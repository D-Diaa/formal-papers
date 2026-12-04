module

import PaperLib.Optimization.MonotoneOperator.JointResolvent
public import PaperLib.Optimization.MonotoneOperator.Yosida
public import PaperLib.Optimization.MonotoneOperator.RelocatedSplitting.RelocatedConvergence
import PaperLib.Optimization.MonotoneOperator.RelocatedSplitting.ResolventRegularity

/-!
# Relocated Malitsky–Tam Resolvent Splitting

Reusable Hilbert-space infrastructure for the Malitsky–Tam resolvent splitting algorithm on
`PiLp 2 (fun _ : Fin (N - 1) ↦ H)` (`N ≥ 2`), its variable-stepsize fixed-point relocator,
cyclic quadratic dissipation identity, averagedness, and uniform contraction theorems.

## Main definitions

- `PaperLib.MonotoneOperator.malitskyTamZ`, `PaperLib.MonotoneOperator.malitskyTamResInput`,
  `PaperLib.MonotoneOperator.malitskyTamOp`, `PaperLib.MonotoneOperator.malitskyTamRelocator`,
  `PaperLib.MonotoneOperator.malitskyTamLipTight`, `PaperLib.MonotoneOperator.malitskyTamLip`.

## Main results

- `PaperLib.MonotoneOperator.IsMaximalMonotone.continuousOn_malitskyTamZ_prod`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.continuousOn_malitskyTamOp_prod`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.mem_fixedPoints_malitskyTamOp_iff`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.nonempty_fixedPoints_malitskyTamOp_iff`.
- `PaperLib.MonotoneOperator.norm_malitskyTamRelocator_sub_le_tight`,
  `PaperLib.MonotoneOperator.norm_malitskyTamRelocator_sub_le`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.malitskyTamRelocator_comp_eq`,
  `PaperLib.MonotoneOperator.IsMaximalMonotone.isFixedPointRelocator_malitskyTam`.
- `PaperLib.MonotoneOperator.norm_malitskyTamOp_sub_sq`,
  `PaperLib.MonotoneOperator.isAveraged_malitskyTamOp`,
  `PaperLib.MonotoneOperator.contractingWith_malitskyTamOp_of_last_stronglyMonotone`,
  `PaperLib.MonotoneOperator.contractingWith_malitskyTamOp_of_init_stronglyMonotone`.

## References

- Y. Malitsky and M. K. Tam, *Resolvent splitting for sums of monotone operators with minimal
  lifting*, Math. Program. 201 (2023), 231–262. DOI: `10.1007/s10107-022-01906-4`.
- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017. DOI: `10.1007/978-3-319-48311-5`.
- E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms and Analyses via Monotone
  Operators*, Cambridge University Press, 2022. DOI: `10.1017/9781009160865`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace PaperLib.MonotoneOperator

open _root_.MonotoneOperator

/-! ### Malitsky–Tam Operators, Resolvents, and Relocators -/

section Definitions

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The resolvent-evaluated primal sequence `z : Fin N → H` in the Malitsky–Tam splitting method.
Returns `0` when `N < 2`. -/
noncomputable def malitskyTamZ {N : ℕ} (A : Fin N → H → Set H) (γ : ℝ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) (j : Fin N) : H :=
  if hN : 2 ≤ N then
    if _hj0 : j.1 = 0 then resolvent (A ⟨0, by omega⟩) γ (x ⟨0, by omega⟩)
    else if hj1 : j.1 < N - 1 then
      resolvent (A j) γ (malitskyTamZ A γ x ⟨j.1 - 1, by omega⟩ + x ⟨j.1, hj1⟩ -
        x ⟨j.1 - 1, by omega⟩)
    else
      resolvent (A j) γ (malitskyTamZ A γ x ⟨0, by omega⟩ +
        malitskyTamZ A γ x ⟨N - 2, by omega⟩ - x ⟨N - 2, by omega⟩)
  else 0
termination_by j.1

/-- Definitional unfolding of `PaperLib.MonotoneOperator.malitskyTamZ`. -/
theorem malitskyTamZ_def {N : ℕ} (A : Fin N → H → Set H) (γ : ℝ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) (j : Fin N) :
    malitskyTamZ A γ x j =
      if hN : 2 ≤ N then
        if _hj0 : j.1 = 0 then resolvent (A ⟨0, by omega⟩) γ (x ⟨0, by omega⟩)
        else if hj1 : j.1 < N - 1 then
          resolvent (A j) γ (malitskyTamZ A γ x ⟨j.1 - 1, by omega⟩ + x ⟨j.1, hj1⟩ -
            x ⟨j.1 - 1, by omega⟩)
        else
          resolvent (A j) γ (malitskyTamZ A γ x ⟨0, by omega⟩ +
            malitskyTamZ A γ x ⟨N - 2, by omega⟩ - x ⟨N - 2, by omega⟩)
      else 0 := by rw [malitskyTamZ]

/-- Input vector `p j` fed into `resolvent (A j) γ` in the Malitsky–Tam splitting step. -/
@[expose] noncomputable def malitskyTamResInput {N : ℕ} (A : Fin N → H → Set H) (γ : ℝ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) (j : Fin N) : H :=
  if hN : 2 ≤ N then
    if _hj0 : j.1 = 0 then x ⟨0, by omega⟩
    else if hj1 : j.1 < N - 1 then
      malitskyTamZ A γ x ⟨j.1 - 1, by omega⟩ + x ⟨j.1, hj1⟩ - x ⟨j.1 - 1, by omega⟩
    else
      malitskyTamZ A γ x ⟨0, by omega⟩ + malitskyTamZ A γ x ⟨N - 2, by omega⟩ -
        x ⟨N - 2, by omega⟩
  else 0

/-- Definitional unfolding of `PaperLib.MonotoneOperator.malitskyTamResInput`. -/
theorem malitskyTamResInput_def {N : ℕ} (A : Fin N → H → Set H) (γ : ℝ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) (j : Fin N) :
    malitskyTamResInput A γ x j =
      if hN : 2 ≤ N then
        if _hj0 : j.1 = 0 then x ⟨0, by omega⟩
        else if hj1 : j.1 < N - 1 then
          malitskyTamZ A γ x ⟨j.1 - 1, by omega⟩ + x ⟨j.1, hj1⟩ - x ⟨j.1 - 1, by omega⟩
        else
          malitskyTamZ A γ x ⟨0, by omega⟩ + malitskyTamZ A γ x ⟨N - 2, by omega⟩ -
            x ⟨N - 2, by omega⟩
      else 0 := rfl

/-- Characterization of `malitskyTamResInput` when `2 ≤ N`. -/
theorem malitskyTamInput {N : ℕ} (hN : 2 ≤ N) (A : Fin N → H → Set H) (γ : ℝ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) (j : Fin N) :
    malitskyTamResInput A γ x j =
      if _hj0 : j.1 = 0 then x ⟨0, by omega⟩
      else if hj1 : j.1 < N - 1 then
        malitskyTamZ A γ x ⟨j.1 - 1, by omega⟩ + x ⟨j.1, hj1⟩ - x ⟨j.1 - 1, by omega⟩
      else
        malitskyTamZ A γ x ⟨0, by omega⟩ + malitskyTamZ A γ x ⟨N - 2, by omega⟩ -
          x ⟨N - 2, by omega⟩ := by simp [malitskyTamResInput_def, hN]

/-- Evaluation of `malitskyTamResInput` at index `0` for `2 ≤ N`. -/
@[simp, grind =] theorem malitskyTamResInput_zero {N : ℕ} (hN : 2 ≤ N) (A : Fin N → H → Set H)
    (γ : ℝ) (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) :
    malitskyTamResInput A γ x ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by simp [malitskyTamInput hN]

/-- Evaluation of `malitskyTamResInput` at an intermediate index `0 < j.1 < N - 1`. -/
theorem malitskyTamResInput_succ {N : ℕ} (hN : 2 ≤ N) (A : Fin N → H → Set H) (γ : ℝ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) {j : Fin N} (hj0 : 0 < j.1) (hj1 : j.1 < N - 1) :
    malitskyTamResInput A γ x j =
      malitskyTamZ A γ x ⟨j.1 - 1, by omega⟩ + x ⟨j.1, hj1⟩ - x ⟨j.1 - 1, by omega⟩ := by
  rw [malitskyTamInput hN]; simp [hj0.ne', hj1]

/-- Evaluation of `malitskyTamResInput` at the last index `j.1 = N - 1` for `2 ≤ N`. -/
theorem malitskyTamResInput_last {N : ℕ} (hN : 2 ≤ N) (A : Fin N → H → Set H) (γ : ℝ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) {j : Fin N} (hj : j.1 = N - 1) :
    malitskyTamResInput A γ x j =
      malitskyTamZ A γ x ⟨0, by omega⟩ + malitskyTamZ A γ x ⟨N - 2, by omega⟩ -
        x ⟨N - 2, by omega⟩ := by
  rw [malitskyTamInput hN]; simp [show j.1 ≠ 0 by omega, show ¬ j.1 < N - 1 by omega]

/-- Evaluation of `malitskyTamZ` at index `0` for `2 ≤ N`. -/
@[simp, grind =] theorem malitskyTamZ_zero {N : ℕ} (hN : 2 ≤ N) (A : Fin N → H → Set H) (γ : ℝ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) :
    malitskyTamZ A γ x ⟨0, by omega⟩ = resolvent (A ⟨0, by omega⟩) γ (x ⟨0, by omega⟩) := by
  rw [malitskyTamZ_def]; simp [hN]

/-- Evaluation of `malitskyTamZ` at an intermediate index `0 < j.1 < N - 1`. -/
theorem malitskyTamZ_succ {N : ℕ} (hN : 2 ≤ N) (A : Fin N → H → Set H) (γ : ℝ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) {j : Fin N} (hj0 : 0 < j.1) (hj1 : j.1 < N - 1) :
    malitskyTamZ A γ x j = resolvent (A j) γ
      (malitskyTamZ A γ x ⟨j.1 - 1, by omega⟩ + x ⟨j.1, hj1⟩ - x ⟨j.1 - 1, by omega⟩) := by
  rw [malitskyTamZ_def]; simp [hN, hj0.ne', hj1]

/-- Evaluation of `malitskyTamZ` at the last index `j.1 = N - 1` for `2 ≤ N`. -/
theorem malitskyTamZ_last {N : ℕ} (hN : 2 ≤ N) (A : Fin N → H → Set H) (γ : ℝ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) {j : Fin N} (hj : j.1 = N - 1) :
    malitskyTamZ A γ x j = resolvent (A j) γ
      (malitskyTamZ A γ x ⟨0, by omega⟩ + malitskyTamZ A γ x ⟨N - 2, by omega⟩ -
        x ⟨N - 2, by omega⟩) := by
  rw [malitskyTamZ_def]; simp [hN, show j.1 ≠ 0 by omega, show ¬ j.1 < N - 1 by omega]

/-- Every coordinate `malitskyTamZ A γ x j` (`2 ≤ N`) is the `γ`-resolvent of `A j` applied to
`malitskyTamResInput A γ x j`. -/
theorem malitskyTamZ_eq_resolvent {N : ℕ} (hN : 2 ≤ N) (A : Fin N → H → Set H) (γ : ℝ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) (j : Fin N) :
    malitskyTamZ A γ x j = resolvent (A j) γ (malitskyTamResInput A γ x j) := by
  by_cases hj0 : j.1 = 0
  · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hjeq, malitskyTamZ_zero hN, malitskyTamResInput_zero hN]
  · by_cases hj1 : j.1 < N - 1
    · rw [malitskyTamZ_succ hN A γ x (Nat.pos_of_ne_zero hj0) hj1,
        malitskyTamResInput_succ hN A γ x (Nat.pos_of_ne_zero hj0) hj1]
    · rw [malitskyTamZ_last hN A γ x (by omega), malitskyTamResInput_last hN A γ x (by omega)]

/-- The Malitsky–Tam algorithmic operator on `PiLp 2 (fun _ : Fin (N - 1) ↦ H)`. -/
@[expose] noncomputable def malitskyTamOp {N : ℕ} (A : Fin N → H → Set H) (θ γ : ℝ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) : PiLp 2 (fun _ : Fin (N - 1) ↦ H) :=
  WithLp.toLp 2 fun i : Fin (N - 1) ↦
    x i + θ • (malitskyTamZ A γ x ⟨i.1 + 1, by omega⟩ - malitskyTamZ A γ x ⟨i.1, by omega⟩)

/-- Definitional unfolding of `PaperLib.MonotoneOperator.malitskyTamOp`. -/
theorem malitskyTamOp_def {N : ℕ} (A : Fin N → H → Set H) (θ γ : ℝ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) :
    malitskyTamOp A θ γ x = WithLp.toLp 2 fun i : Fin (N - 1) ↦
      x i + θ • (malitskyTamZ A γ x ⟨i.1 + 1, by omega⟩ -
        malitskyTamZ A γ x ⟨i.1, by omega⟩) :=
  rfl

/-- Coordinatewise evaluation of `PaperLib.MonotoneOperator.malitskyTamOp`. -/
@[simp, grind =] theorem malitskyTamOp_apply {N : ℕ} (A : Fin N → H → Set H) (θ γ : ℝ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) (i : Fin (N - 1)) :
    malitskyTamOp A θ γ x i =
      x i + θ • (malitskyTamZ A γ x ⟨i.1 + 1, by omega⟩ -
        malitskyTamZ A γ x ⟨i.1, by omega⟩) :=
  rfl

/-- The Malitsky–Tam fixed-point relocator `Q̃_{δ ← γ}` on `PiLp 2 (fun _ : Fin (N - 1) ↦ H)`. -/
@[expose] noncomputable def malitskyTamRelocator {N : ℕ} (A : Fin N → H → Set H) (δ γ : ℝ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) : PiLp 2 (fun _ : Fin (N - 1) ↦ H) :=
  WithLp.toLp 2 fun i : Fin (N - 1) ↦
    (δ / γ) • x i + (1 - δ / γ) •
      resolvent (A ⟨0, by have := i.isLt; omega⟩) γ (x ⟨0, by have := i.isLt; omega⟩)

/-- Definitional unfolding of `PaperLib.MonotoneOperator.malitskyTamRelocator`. -/
theorem malitskyTamRelocator_def {N : ℕ} (A : Fin N → H → Set H) (δ γ : ℝ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) :
    malitskyTamRelocator A δ γ x = WithLp.toLp 2 fun i : Fin (N - 1) ↦
      (δ / γ) • x i + (1 - δ / γ) •
        resolvent (A ⟨0, by have := i.isLt; omega⟩) γ (x ⟨0, by have := i.isLt; omega⟩) := rfl

/-- Coordinatewise evaluation of `PaperLib.MonotoneOperator.malitskyTamRelocator`. -/
@[simp, grind =] theorem malitskyTamRelocator_apply {N : ℕ} (A : Fin N → H → Set H) (δ γ : ℝ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) (i : Fin (N - 1)) :
    malitskyTamRelocator A δ γ x i =
      (δ / γ) • x i + (1 - δ / γ) •
        resolvent (A ⟨0, by have := i.isLt; omega⟩) γ (x ⟨0, by have := i.isLt; omega⟩) := rfl

/-- Offset formulation: `Q̃_{δ ← γ}(x)_i = (δ / γ) • (x_i - x_0) + Q̃_{δ ← γ}(x)_0`. -/
theorem malitskyTamRelocator_apply_sub {N : ℕ} (A : Fin N → H → Set H) (δ γ : ℝ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) (i : Fin (N - 1)) :
    malitskyTamRelocator A δ γ x i =
      (δ / γ) • (x i - x ⟨0, by have := i.isLt; omega⟩) +
        malitskyTamRelocator A δ γ x ⟨0, by have := i.isLt; omega⟩ := by
  simp only [malitskyTamRelocator_apply, smul_sub]; abel

end Definitions

section LipschitzConstants

/-- Tight Lipschitz constant `\hat{L}_{δ ← γ}` for the Malitsky–Tam fixed-point relocator. -/
@[expose] noncomputable def malitskyTamLipTight (N : ℕ) (δ γ : ℝ) : ℝ :=
  max (Real.sqrt (δ / γ + ((N - 1 : ℕ) : ℝ) * |γ - δ| / γ))
    (Real.sqrt (δ / γ + 2 * (N : ℝ) * (δ / γ) * |γ - δ| / γ))

/-- Definitional unfolding of `PaperLib.MonotoneOperator.malitskyTamLipTight`. -/
theorem malitskyTamLipTight_def (N : ℕ) (δ γ : ℝ) :
    malitskyTamLipTight N δ γ =
      max (Real.sqrt (δ / γ + ((N - 1 : ℕ) : ℝ) * |γ - δ| / γ))
        (Real.sqrt (δ / γ + 2 * (N : ℝ) * (δ / γ) * |γ - δ| / γ)) := rfl

/-- Convenient upper-bound Lipschitz constant `\check{L}_{δ ← γ}` for the Malitsky–Tam
fixed-point relocator. -/
@[expose] noncomputable def malitskyTamLip (N : ℕ) (δ γ : ℝ) : ℝ :=
  Real.sqrt δ / Real.sqrt γ +
    Real.sqrt |γ - δ| / Real.sqrt γ *
      max (Real.sqrt ((N - 1 : ℕ) : ℝ)) (Real.sqrt (2 * (N : ℝ)) * (Real.sqrt δ / Real.sqrt γ))

/-- Definitional unfolding of `PaperLib.MonotoneOperator.malitskyTamLip`. -/
theorem malitskyTamLip_def (N : ℕ) (δ γ : ℝ) :
    malitskyTamLip N δ γ =
      Real.sqrt δ / Real.sqrt γ +
        Real.sqrt |γ - δ| / Real.sqrt γ *
          max (Real.sqrt ((N - 1 : ℕ) : ℝ))
            (Real.sqrt (2 * (N : ℝ)) * (Real.sqrt δ / Real.sqrt γ)) := rfl

end LipschitzConstants

/-! ### Joint Continuity and Fixed-Point Characterization -/

section ContinuityAndFixedPoints

section AlgebraicHelpers

private lemma sum_fin_eq_sum_init_add_last {M : Type*} [AddCommMonoid M] {N : ℕ} (hN : 2 ≤ N)
    (f : Fin N → M) :
    ∑ j : Fin N, f j = (∑ i : Fin (N - 1), f ⟨i.1, by omega⟩) + f ⟨N - 1, by omega⟩ := by
  have hsplit : (Finset.univ : Finset (Fin N)) =
      insert ⟨N - 1, by omega⟩ (Finset.univ.filter fun j : Fin N ↦ j.1 < N - 1) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
      Fin.ext_iff, true_iff]; omega
  have hnotmem : (⟨N - 1, by omega⟩ : Fin N) ∉
      Finset.univ.filter (fun j : Fin N ↦ j.1 < N - 1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega
  have hbij : ∑ i : Fin (N - 1), f ⟨i.1, by omega⟩ = ∑ j : Fin N with j.1 < N - 1, f j :=
    Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsplit, Finset.sum_insert hnotmem, ← hbij, add_comm]

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

private lemma malitskyTamZ_eq_const_of_succ_eq {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → H → Set H} {γ : ℝ} {x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)}
    (hstep : ∀ i : Fin (N - 1),
      malitskyTamZ A γ x ⟨i.1 + 1, by omega⟩ = malitskyTamZ A γ x ⟨i.1, by omega⟩) :
    ∀ j : Fin N, malitskyTamZ A γ x j = malitskyTamZ A γ x ⟨0, by omega⟩ := by
  intro ⟨m, hm⟩
  induction m with
  | zero => rfl
  | succ k ih => exact (hstep ⟨k, by omega⟩).trans (ih (by omega))

private lemma sum_sub_resInput_eq_zero_of_const {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → H → Set H} {γ : ℝ} {x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)} {z : H}
    (hz : ∀ j : Fin N, malitskyTamZ A γ x j = z) :
    ∑ j : Fin N, (malitskyTamResInput A γ x j - z) = 0 := by
  let g : ℕ → H := fun m ↦
    if _ : m = 0 then 0 else if hm : m - 1 < N - 1 then x ⟨m - 1, hm⟩ - z else 0
  have hg : ∀ j : Fin N, malitskyTamResInput A γ x j - z = g (j.1 + 1) - g j.1 := fun j ↦ by
    by_cases hm0 : j.1 = 0
    · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hm0
      rw [hjeq, malitskyTamResInput_zero hN]; simp [g, show 0 < N - 1 by omega]
    · by_cases hm1 : j.1 < N - 1
      · rw [malitskyTamResInput_succ hN A γ x (Nat.pos_of_ne_zero hm0) hm1, hz ⟨j.1 - 1, by omega⟩]
        simp [g, hm0, hm1, show j.1 - 1 < N - 1 by omega]; abel
      · have hj_last : j.1 = N - 1 := by have := j.isLt; omega
        rw [malitskyTamResInput_last hN A γ x hj_last, hz ⟨0, by omega⟩, hz ⟨N - 2, by omega⟩]
        have hm1_prev : j.1 - 1 < N - 1 := by omega
        have hmx : (⟨j.1 - 1, hm1_prev⟩ : Fin (N - 1)) = ⟨N - 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp [g, hm0, hm1, hm1_prev, hmx]; abel
  calc ∑ j : Fin N, (malitskyTamResInput A γ x j - z)
      = ∑ m ∈ Finset.range N, (g (m + 1) - g m) := by
          rw [← Fin.sum_univ_eq_sum_range (fun m ↦ g (m + 1) - g m) N]
          exact Finset.sum_congr rfl fun j _ ↦ hg j
    _ = g N - g 0 := Finset.sum_range_sub g N
    _ = 0 := by simp [g, show N ≠ 0 by omega]

private lemma malitskyTamZ_eq_const_of_resolvent {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → H → Set H} {γ : ℝ} {x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)} {z : H}
    (h0 : resolvent (A ⟨0, by omega⟩) γ (x ⟨0, by omega⟩) = z)
    (hi : ∀ i : Fin (N - 1), 0 < i.1 →
      resolvent (A ⟨i.1, by omega⟩) γ (z + x i - x ⟨i.1 - 1, by omega⟩) = z)
    (hlast : resolvent (A ⟨N - 1, by omega⟩) γ ((2 : ℝ) • z - x ⟨N - 2, by omega⟩) = z) :
    ∀ j : Fin N, malitskyTamZ A γ x j = z := by
  have hz : ∀ m : ℕ, ∀ hm : m < N, malitskyTamZ A γ x ⟨m, hm⟩ = z := fun m ↦ by
    induction m with
    | zero =>
        intro hm
        rw [show (⟨0, hm⟩ : Fin N) = ⟨0, by omega⟩ from rfl, malitskyTamZ_zero hN]; exact h0
    | succ k ih =>
        intro hm
        by_cases hk : k + 1 < N - 1
        · rw [malitskyTamZ_succ hN A γ x (Nat.succ_pos k) hk]
          exact (congrArg (resolvent (A ⟨k + 1, hm⟩) γ) (by
            rw [show (⟨(k + 1) - 1, by omega⟩ : Fin N) = ⟨k, by omega⟩ from rfl,
              show (⟨(k + 1) - 1, by omega⟩ : Fin (N - 1)) = ⟨k, by omega⟩ from rfl,
              ih (by omega)])).trans (hi ⟨k + 1, hk⟩ (Nat.succ_pos k))
        · have hklast : k + 1 = N - 1 := by omega
          have hprev0 : malitskyTamZ A γ x ⟨0, by omega⟩ = z := by
            rw [malitskyTamZ_zero hN]; exact h0
          have hprev2 : malitskyTamZ A γ x ⟨N - 2, by omega⟩ = z := by
            simpa [show k = N - 2 by omega] using ih (by omega)
          rw [malitskyTamZ_last hN A γ x hklast, hprev0, hprev2, ← two_smul ℝ z,
            show (⟨k + 1, hm⟩ : Fin N) = ⟨N - 1, by omega⟩ from Fin.ext hklast]
          exact hlast
  exact fun j ↦ hz j.1 j.isLt

end AlgebraicHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma continuousOn_malitskyTamZ_coord_prod {N : ℕ} {A : Fin N → H → Set H}
    (hA : ∀ j, IsMaximalMonotone (A j)) :
    ∀ m : ℕ, ∀ j : Fin N, j.1 = m →
      ContinuousOn (fun p : PiLp 2 (fun _ : Fin (N - 1) ↦ H) × ℝ ↦ malitskyTamZ A p.2 p.1 j)
        (Set.univ ×ˢ Set.Ioi 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro j hj
      by_cases hN : 2 ≤ N
      · by_cases hm0 : m = 0
        · have harg : Continuous (fun p : PiLp 2 (fun _ : Fin (N - 1) ↦ H) × ℝ ↦
              (p.1 ⟨0, by omega⟩, p.2)) :=
            ((PiLp.continuous_apply 2 (fun _ : Fin (N - 1) ↦ H) ⟨0, by omega⟩).comp
              continuous_fst).prodMk continuous_snd
          have hcomp := (IsMaximalMonotone.continuousOn_resolvent_prod (hA ⟨0, by omega⟩)).comp
            (harg.continuousOn (s := Set.univ ×ˢ Set.Ioi 0))
            fun p hp ↦ ⟨Set.mem_univ _, (Set.mem_prod.mp hp).2⟩
          exact hcomp.congr fun p _ ↦ by
            have hj0 : j = ⟨0, by omega⟩ := Fin.ext (hj.trans hm0)
            dsimp only [Function.comp_def]; rw [hj0, malitskyTamZ_zero hN]
        · by_cases hj1 : j.1 < N - 1
          · have hfst : ContinuousOn (fun p : PiLp 2 (fun _ : Fin (N - 1) ↦ H) × ℝ ↦
                malitskyTamZ A p.2 p.1 ⟨j.1 - 1, by omega⟩ + p.1 ⟨j.1, hj1⟩ -
                  p.1 ⟨j.1 - 1, by omega⟩) (Set.univ ×ˢ Set.Ioi 0) :=
              ((ih (j.1 - 1) (by omega) ⟨j.1 - 1, by omega⟩ rfl).add
                ((PiLp.continuous_apply 2 (fun _ : Fin (N - 1) ↦ H) ⟨j.1, hj1⟩).comp
                  continuous_fst).continuousOn).sub
                ((PiLp.continuous_apply 2 (fun _ : Fin (N - 1) ↦ H) ⟨j.1 - 1, by omega⟩).comp
                  continuous_fst).continuousOn
            have hcomp := (IsMaximalMonotone.continuousOn_resolvent_prod (hA j)).comp
              (hfst.prodMk continuous_snd.continuousOn)
              fun p hp ↦ ⟨Set.mem_univ _, (Set.mem_prod.mp hp).2⟩
            exact hcomp.congr fun p _ ↦ by
              dsimp only [Function.comp_def]; rw [malitskyTamZ_succ hN _ _ _ (by omega) hj1]
          · have hfst : ContinuousOn (fun p : PiLp 2 (fun _ : Fin (N - 1) ↦ H) × ℝ ↦
                malitskyTamZ A p.2 p.1 ⟨0, by omega⟩ +
                  malitskyTamZ A p.2 p.1 ⟨N - 2, by omega⟩ - p.1 ⟨N - 2, by omega⟩)
                (Set.univ ×ˢ Set.Ioi 0) :=
              ((ih 0 (by omega) ⟨0, by omega⟩ rfl).add
                (ih (N - 2) (by omega) ⟨N - 2, by omega⟩ rfl)).sub
                ((PiLp.continuous_apply 2 (fun _ : Fin (N - 1) ↦ H) ⟨N - 2, by omega⟩).comp
                  continuous_fst).continuousOn
            have hcomp := (IsMaximalMonotone.continuousOn_resolvent_prod (hA j)).comp
              (hfst.prodMk continuous_snd.continuousOn)
              fun p hp ↦ ⟨Set.mem_univ _, (Set.mem_prod.mp hp).2⟩
            exact hcomp.congr fun p _ ↦ by
              dsimp only [Function.comp_def]; rw [malitskyTamZ_last hN _ _ _ (by omega)]
      · exact (continuousOn_const (c := (0 : H))).congr fun p _ ↦ by
          rw [malitskyTamZ_def]; simp [hN]

/-- Joint continuity of `(x, γ) ↦ malitskyTamZ A γ x` on `Set.univ ×ˢ Set.Ioi 0` when every
`A j` is maximally monotone. -/
theorem IsMaximalMonotone.continuousOn_malitskyTamZ_prod {N : ℕ} {A : Fin N → H → Set H}
    (hA : ∀ j, IsMaximalMonotone (A j)) :
    ContinuousOn (fun p : PiLp 2 (fun _ : Fin (N - 1) ↦ H) × ℝ ↦ malitskyTamZ A p.2 p.1)
      (Set.univ ×ˢ Set.Ioi 0) :=
  continuousOn_pi.mpr fun j ↦ continuousOn_malitskyTamZ_coord_prod hA j.1 j rfl

/-- Joint continuity of `(x, γ) ↦ malitskyTamOp A θ γ x` on `Set.univ ×ˢ Set.Ioi 0` when every
`A j` is maximally monotone. -/
theorem IsMaximalMonotone.continuousOn_malitskyTamOp_prod {N : ℕ} {A : Fin N → H → Set H}
    (hA : ∀ j, IsMaximalMonotone (A j)) (θ : ℝ) :
    ContinuousOn (fun p : PiLp 2 (fun _ : Fin (N - 1) ↦ H) × ℝ ↦ malitskyTamOp A θ p.2 p.1)
      (Set.univ ×ˢ Set.Ioi 0) := by
  have hraw : ContinuousOn (fun p : PiLp 2 (fun _ : Fin (N - 1) ↦ H) × ℝ ↦
      fun i : Fin (N - 1) ↦ p.1 i + θ • (malitskyTamZ A p.2 p.1 ⟨i.1 + 1, by omega⟩ -
        malitskyTamZ A p.2 p.1 ⟨i.1, by omega⟩)) (Set.univ ×ˢ Set.Ioi 0) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    have hx : ContinuousOn (fun p : PiLp 2 (fun _ : Fin (N - 1) ↦ H) × ℝ ↦ p.1 i)
        (Set.univ ×ˢ Set.Ioi 0) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin (N - 1) ↦ H) i).comp continuous_fst).continuousOn
    exact hx.add (continuousOn_const.smul
      ((continuousOn_malitskyTamZ_coord_prod hA (i.1 + 1) ⟨i.1 + 1, by omega⟩ rfl).sub
        (continuousOn_malitskyTamZ_coord_prod hA i.1 ⟨i.1, by omega⟩ rfl)))
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (N - 1) ↦ H)).symm.continuous.comp_continuousOn
    hraw

/-- Characterization of fixed points of `malitskyTamOp A θ γ` (`2 ≤ N`, `θ ≠ 0`, `0 < γ`) in terms
of `zeroSet (opSum Finset.univ A)` and the coordinatewise resolvent equations. -/
theorem IsMaximalMonotone.mem_fixedPoints_malitskyTamOp_iff {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → H → Set H} (hA : ∀ j, IsMaximalMonotone (A j)) {θ γ : ℝ} (hθ : θ ≠ 0)
    (hγ : 0 < γ) {x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)} :
    x ∈ Function.fixedPoints (malitskyTamOp A θ γ) ↔
      ∃ z ∈ zeroSet (opSum Finset.univ A),
        (∀ j : Fin N, malitskyTamZ A γ x j = z) ∧
        resolvent (A ⟨0, by omega⟩) γ (x ⟨0, by omega⟩) = z ∧
        (∀ i : Fin (N - 1), 0 < i.1 →
          resolvent (A ⟨i.1, by omega⟩) γ (z + x i - x ⟨i.1 - 1, by omega⟩) = z) ∧
        resolvent (A ⟨N - 1, by omega⟩) γ ((2 : ℝ) • z - x ⟨N - 2, by omega⟩) = z := by
  constructor
  · intro hx
    rw [Function.mem_fixedPoints_iff, WithLp.ext_iff] at hx
    have hz := malitskyTamZ_eq_const_of_succ_eq hN fun i ↦ by
      have hi := congrFun hx i; simp only [malitskyTamOp_apply] at hi
      have h0 := congrArg (· - x i) hi
      simp only [add_sub_cancel_left, sub_self, smul_eq_zero] at h0
      exact sub_eq_zero.mp (h0.resolve_left hθ)
    set z : H := malitskyTamZ A γ x ⟨0, by omega⟩
    let u : Fin N → H := fun j ↦ γ⁻¹ • (malitskyTamResInput A γ x j - z)
    have hu_mem : ∀ j : Fin N, u j ∈ A j z := fun j ↦ by
      have hj := (hA j).sub_resolvent_mem hγ (malitskyTamResInput A γ x j)
      rwa [← malitskyTamZ_eq_resolvent hN A γ x j, hz j] at hj
    have hu_sum : ∑ j : Fin N, u j = 0 := by
      simp only [u, ← Finset.smul_sum, sum_sub_resInput_eq_zero_of_const hN hz, smul_zero]
    refine ⟨z, ⟨u, fun j _ ↦ hu_mem j, hu_sum⟩, hz, (malitskyTamZ_zero hN A γ x).symm,
      fun i hi0 ↦ ?_, ?_⟩
    · have hres := hz ⟨i.1, by omega⟩
      rwa [malitskyTamZ_succ hN A γ x hi0 i.isLt, hz ⟨i.1 - 1, by omega⟩] at hres
    · have hres := hz ⟨N - 1, by omega⟩
      rwa [malitskyTamZ_last hN A γ x rfl, hz ⟨0, by omega⟩, hz ⟨N - 2, by omega⟩,
        ← two_smul ℝ z] at hres
  · rintro ⟨z, -, hz, -, -, -⟩
    rw [Function.mem_fixedPoints_iff]; ext i
    simp [malitskyTamOp_apply, hz ⟨i.1 + 1, by omega⟩, hz ⟨i.1, by omega⟩]

/-- Existence of a fixed point of `malitskyTamOp A θ γ` (`2 ≤ N`, `θ ≠ 0`, `0 < γ`) is
equivalent to nonemptiness of `zeroSet (opSum Finset.univ A)`. -/
theorem IsMaximalMonotone.nonempty_fixedPoints_malitskyTamOp_iff {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → H → Set H} (hA : ∀ j, IsMaximalMonotone (A j)) {θ γ : ℝ} (hθ : θ ≠ 0)
    (hγ : 0 < γ) :
    (Function.fixedPoints (malitskyTamOp A θ γ)).Nonempty ↔
      (zeroSet (opSum Finset.univ A)).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, (IsMaximalMonotone.mem_fixedPoints_malitskyTamOp_iff hN hA hθ hγ).mp hx
      |>.choose_spec.1⟩
  · rintro ⟨z, u, hu, hsum⟩
    let x : PiLp 2 (fun _ : Fin (N - 1) ↦ H) := WithLp.toLp 2 fun i : Fin (N - 1) ↦
      z + γ • ∑ k : Fin N with k.1 ≤ i.1, u k
    have h0 : resolvent (A ⟨0, by omega⟩) γ (x ⟨0, by omega⟩) = z := by
      have hfilt : (Finset.univ.filter fun k : Fin N ↦ k.1 ≤ 0) = {⟨0, by omega⟩} := by
        ext k; simp [Fin.ext_iff]
      have hx0 : x ⟨0, by omega⟩ = z + γ • u ⟨0, by omega⟩ := by
        change z + γ • ∑ k : Fin N with k.1 ≤ 0, u k = z + γ • u ⟨0, by omega⟩
        rw [hfilt, Finset.sum_singleton]
      rw [hx0]
      exact ((hA ⟨0, by omega⟩).eq_resolvent_iff hγ).mpr
        ⟨u ⟨0, by omega⟩, hu _ (Finset.mem_univ _), rfl⟩ |>.symm
    have hi : ∀ i : Fin (N - 1), 0 < i.1 →
        resolvent (A ⟨i.1, by omega⟩) γ (z + x i - x ⟨i.1 - 1, by omega⟩) = z := fun i hi0 ↦ by
      have hfilt : (Finset.univ.filter fun m : Fin N ↦ m.1 ≤ i.1) =
          insert ⟨i.1, by omega⟩ (Finset.univ.filter fun m : Fin N ↦ m.1 ≤ i.1 - 1) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnotmem : (⟨i.1, by omega⟩ : Fin N) ∉
          Finset.univ.filter (fun m : Fin N ↦ m.1 ≤ i.1 - 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; omega
      have hdiff : x i - x ⟨i.1 - 1, by omega⟩ = γ • u ⟨i.1, by omega⟩ := by
        simp only [x, hfilt, Finset.sum_insert hnotmem, smul_add]; abel
      rw [add_sub_assoc, hdiff]
      exact ((hA ⟨i.1, by omega⟩).eq_resolvent_iff hγ).mpr
        ⟨u ⟨i.1, by omega⟩, hu _ (Finset.mem_univ _), rfl⟩ |>.symm
    have hlast : resolvent (A ⟨N - 1, by omega⟩) γ ((2 : ℝ) • z - x ⟨N - 2, by omega⟩) = z := by
      have hsplit : (Finset.univ : Finset (Fin N)) =
          insert ⟨N - 1, by omega⟩ (Finset.univ.filter fun m : Fin N ↦ m.1 ≤ N - 2) := by
        ext m; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          Fin.ext_iff, true_iff]; omega
      have hnotmem : (⟨N - 1, by omega⟩ : Fin N) ∉
          Finset.univ.filter (fun m : Fin N ↦ m.1 ≤ N - 2) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; omega
      have hsum_init : ∑ m : Fin N with m.1 ≤ N - 2, u m = -u ⟨N - 1, by omega⟩ :=
        eq_neg_of_add_eq_zero_right (by rw [← Finset.sum_insert hnotmem, ← hsplit]; exact hsum)
      have hx_last : x ⟨N - 2, by omega⟩ = z - γ • u ⟨N - 1, by omega⟩ := by
        simp only [x, hsum_init, smul_neg, sub_eq_add_neg]
      rw [hx_last, show (2 : ℝ) • z - (z - γ • u ⟨N - 1, by omega⟩) =
        z + γ • u ⟨N - 1, by omega⟩ by rw [two_smul]; abel]
      exact ((hA ⟨N - 1, by omega⟩).eq_resolvent_iff hγ).mpr
        ⟨u ⟨N - 1, by omega⟩, hu _ (Finset.mem_univ _), rfl⟩ |>.symm
    have hz := malitskyTamZ_eq_const_of_resolvent hN h0 hi hlast
    refine ⟨x, ?_⟩
    rw [Function.mem_fixedPoints_iff]; ext i
    simp [malitskyTamOp_apply, hz ⟨i.1 + 1, by omega⟩, hz ⟨i.1, by omega⟩]

end ContinuityAndFixedPoints

/-! ### Relocator Lipschitz Bounds and Cocycle Properties -/

section RelocatorProperties

/-- The tight Lipschitz constant `malitskyTamLipTight N δ γ` is at least `1` for `N ≥ 2` and
`0 < δ, γ`. -/
theorem one_le_malitskyTamLipTight {N : ℕ} (hN : 2 ≤ N) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    1 ≤ malitskyTamLipTight N δ γ := by
  rw [malitskyTamLipTight_def]
  rcases le_or_gt δ γ with hle | hlt
  · refine le_trans (Real.one_le_sqrt.mpr ?_) (le_max_left _ _)
    have hN1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N - 1 by omega)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hmul : (γ - δ) / γ ≤ ((N - 1 : ℕ) : ℝ) * (γ - δ) / γ :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_left (sub_nonneg.mpr hle) hN1) hγ.le
    have hsum : δ / γ + (γ - δ) / γ = 1 := by field_simp [hγ.ne']; ring
    linarith
  · refine le_trans (Real.one_le_sqrt.mpr ?_) (le_max_right _ _)
    have h1 : 1 ≤ δ / γ := (one_le_div hγ).mpr hlt.le
    have hnn : 0 ≤ 2 * (N : ℝ) * (δ / γ) * |γ - δ| / γ := by positivity
    linarith

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Comparison between the tight and convenient Malitsky–Tam relocator Lipschitz constants:
`malitskyTamLipTight N δ γ ≤ malitskyTamLip N δ γ` for `0 ≤ δ` and `0 < γ`. -/
theorem malitskyTamLipTight_le_malitskyTamLip (N : ℕ) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 < γ) :
    malitskyTamLipTight N δ γ ≤ malitskyTamLip N δ γ := by
  rw [malitskyTamLipTight_def, malitskyTamLip_def]
  have h1 : Real.sqrt (δ / γ + ((N - 1 : ℕ) : ℝ) * |γ - δ| / γ) ≤
      Real.sqrt δ / Real.sqrt γ +
        Real.sqrt |γ - δ| / Real.sqrt γ * Real.sqrt ((N - 1 : ℕ) : ℝ) := by
    calc Real.sqrt (δ / γ + ((N - 1 : ℕ) : ℝ) * |γ - δ| / γ)
        ≤ Real.sqrt (δ / γ) + Real.sqrt (((N - 1 : ℕ) : ℝ) * |γ - δ| / γ) :=
          sqrt_add_le_sqrt_add_sqrt (div_nonneg hδ hγ.le) (by positivity)
      _ = Real.sqrt δ / Real.sqrt γ +
            Real.sqrt |γ - δ| / Real.sqrt γ * Real.sqrt ((N - 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_div hδ, mul_div_assoc, Real.sqrt_mul (Nat.cast_nonneg _),
            Real.sqrt_div (abs_nonneg _), mul_comm (Real.sqrt ((N - 1 : ℕ) : ℝ))]
  have h2 : Real.sqrt (δ / γ + 2 * (N : ℝ) * (δ / γ) * |γ - δ| / γ) ≤
      Real.sqrt δ / Real.sqrt γ +
        Real.sqrt |γ - δ| / Real.sqrt γ *
          (Real.sqrt (2 * (N : ℝ)) * (Real.sqrt δ / Real.sqrt γ)) := by
    have hrew : 2 * (N : ℝ) * (δ / γ) * |γ - δ| / γ =
        (2 * (N : ℝ) * (δ / γ)) * (|γ - δ| / γ) := by ring
    calc Real.sqrt (δ / γ + 2 * (N : ℝ) * (δ / γ) * |γ - δ| / γ)
        ≤ Real.sqrt (δ / γ) + Real.sqrt (2 * (N : ℝ) * (δ / γ) * |γ - δ| / γ) :=
          sqrt_add_le_sqrt_add_sqrt (div_nonneg hδ hγ.le) (by positivity)
      _ = Real.sqrt δ / Real.sqrt γ +
            Real.sqrt |γ - δ| / Real.sqrt γ *
              (Real.sqrt (2 * (N : ℝ)) * (Real.sqrt δ / Real.sqrt γ)) := by
          rw [Real.sqrt_div hδ, hrew, Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by positivity), Real.sqrt_div hδ, Real.sqrt_div (abs_nonneg _),
            mul_comm (Real.sqrt (2 * (N : ℝ)) * (Real.sqrt δ / Real.sqrt γ))]
  exact max_le
    (h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))))
    (h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))))

/-- The convenient Lipschitz constant `malitskyTamLip N δ γ` is at least `1` for `N ≥ 2` and
`0 < δ, γ`. -/
theorem one_le_malitskyTamLip {N : ℕ} (hN : 2 ≤ N) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    1 ≤ malitskyTamLip N δ γ :=
  (one_le_malitskyTamLipTight hN hδ hγ).trans (malitskyTamLipTight_le_malitskyTamLip N hδ.le hγ)

/-- Self-relocation identity: `malitskyTamRelocator A γ γ x = x` for `γ ≠ 0`. -/
theorem IsMaximalMonotone.malitskyTamRelocator_self_eq {H : Type*} [AddCommGroup H] [Module ℝ H]
    {N : ℕ} (A : Fin N → H → Set H) {γ : ℝ} (hγ : γ ≠ 0)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) :
    malitskyTamRelocator A γ γ x = x := by
  ext i; simp [malitskyTamRelocator_apply, div_self hγ]

section HilbertRelocator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Tight global Lipschitz bound for the Malitsky–Tam fixed-point relocator `malitskyTamRelocator`:
`‖Q̃_{δ ← γ} x - Q̃_{δ ← γ} w‖ ≤ malitskyTamLipTight N δ γ * ‖x - w‖`. -/
theorem norm_malitskyTamRelocator_sub_le_tight {N : ℕ} (hN : 2 ≤ N) {A : Fin N → H → Set H}
    (hA0 : IsMaximalMonotone (A ⟨0, by omega⟩)) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (x w : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) :
    ‖malitskyTamRelocator A δ γ x - malitskyTamRelocator A δ γ w‖ ≤
      malitskyTamLipTight N δ γ * ‖x - w‖ := by
  let α : ℝ := δ / γ
  let Jx : H := resolvent (A ⟨0, by omega⟩) γ (x ⟨0, by omega⟩)
  let Jw : H := resolvent (A ⟨0, by omega⟩) γ (w ⟨0, by omega⟩)
  have hJ_lip : ‖Jx - Jw‖ ^ 2 ≤ ‖x ⟨0, by omega⟩ - w ⟨0, by omega⟩‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by
      simpa only [Jx, Jw, dist_eq_norm, NNReal.coe_one, one_mul] using
        (hA0.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one.dist_le_mul
          (x ⟨0, by omega⟩) (w ⟨0, by omega⟩)) 2
  have hcoord0_le : ‖x ⟨0, by omega⟩ - w ⟨0, by omega⟩‖ ^ 2 ≤ ‖x - w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (fun (i : Fin (N - 1)) _ ↦ sq_nonneg ‖(x - w) i‖)
      (Finset.mem_univ (⟨0, by omega⟩ : Fin (N - 1)))
  have hcoord_sq : ∀ i : Fin (N - 1),
      ‖malitskyTamRelocator A δ γ x i - malitskyTamRelocator A δ γ w i‖ ^ 2 =
        α * ‖x i - w i‖ ^ 2 + (1 - α) * ‖Jx - Jw‖ ^ 2 -
          α * (1 - α) * ‖(x i - w i) - (Jx - Jw)‖ ^ 2 := fun i ↦ by
    have hsplit : malitskyTamRelocator A δ γ x i - malitskyTamRelocator A δ γ w i =
        (1 - (1 - α)) • (x i - w i) + (1 - α) • (Jx - Jw) := by
      simp only [malitskyTamRelocator_apply, α, Jx, Jw, smul_sub, sub_sub_cancel]; abel
    rw [hsplit, norm_one_sub_smul_add_smul_sq, sub_sub_cancel, mul_comm (1 - α) α]
  have hsum_sq : ‖malitskyTamRelocator A δ γ x - malitskyTamRelocator A δ γ w‖ ^ 2 =
      α * ‖x - w‖ ^ 2 + (1 - α) * ((N - 1 : ℕ) : ℝ) * ‖Jx - Jw‖ ^ 2 -
        α * (1 - α) * ∑ i : Fin (N - 1), ‖(x i - w i) - (Jx - Jw)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, hcoord_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsq_le : ‖malitskyTamRelocator A δ γ x - malitskyTamRelocator A δ γ w‖ ^ 2 ≤
      (malitskyTamLipTight N δ γ * ‖x - w‖) ^ 2 := by
    rw [mul_pow]
    rcases le_or_gt δ γ with hle | hlt
    · have h1α : 0 ≤ 1 - α := sub_nonneg.mpr ((div_le_one hγ).mpr hle)
      have hdrop : 0 ≤ α * (1 - α) * ∑ i : Fin (N - 1), ‖(x i - w i) - (Jx - Jw)‖ ^ 2 :=
        mul_nonneg (mul_nonneg (div_nonneg hδ.le hγ.le) h1α)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hJ_le : (1 - α) * ((N - 1 : ℕ) : ℝ) * ‖Jx - Jw‖ ^ 2 ≤
          (1 - α) * ((N - 1 : ℕ) : ℝ) * ‖x - w‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hJ_lip.trans hcoord0_le) (mul_nonneg h1α (Nat.cast_nonneg _))
      have habs : (1 - α) * ((N - 1 : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) * |γ - δ| / γ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]; dsimp only [α]; field_simp [hγ.ne']
      have hmax : δ / γ + ((N - 1 : ℕ) : ℝ) * |γ - δ| / γ ≤ malitskyTamLipTight N δ γ ^ 2 := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ δ / γ + ((N - 1 : ℕ) : ℝ) * |γ - δ| / γ)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (by rw [malitskyTamLipTight_def]; exact le_max_left _ _) 2
      have hbd : ‖malitskyTamRelocator A δ γ x - malitskyTamRelocator A δ γ w‖ ^ 2 ≤
          (δ / γ + ((N - 1 : ℕ) : ℝ) * |γ - δ| / γ) * ‖x - w‖ ^ 2 := by
        calc ‖malitskyTamRelocator A δ γ x - malitskyTamRelocator A δ γ w‖ ^ 2
            ≤ α * ‖x - w‖ ^ 2 + (1 - α) * ((N - 1 : ℕ) : ℝ) * ‖x - w‖ ^ 2 := by linarith
          _ = (δ / γ + ((N - 1 : ℕ) : ℝ) * |γ - δ| / γ) * ‖x - w‖ ^ 2 := by
              rw [← habs]; dsimp only [α]; ring
      exact hbd.trans (mul_le_mul_of_nonneg_right hmax (sq_nonneg _))
    · have hα1 : 0 < α - 1 := sub_pos.mpr ((one_lt_div hγ).mpr hlt)
      have hdrop : (1 - α) * ((N - 1 : ℕ) : ℝ) * ‖Jx - Jw‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)) (sq_nonneg _)
      have hterm : ∀ i : Fin (N - 1),
          ‖(x i - w i) - (Jx - Jw)‖ ^ 2 ≤ 2 * ‖x i - w i‖ ^ 2 + 2 * ‖x - w‖ ^ 2 := fun i ↦ by
        have hsq2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (x i - w i) (Jx - Jw)) 2
        nlinarith [sq_nonneg (‖x i - w i‖ - ‖Jx - Jw‖), hJ_lip, hcoord0_le]
      have hsum_bd : ∑ i : Fin (N - 1), ‖(x i - w i) - (Jx - Jw)‖ ^ 2 ≤
          2 * (N : ℝ) * ‖x - w‖ ^ 2 := by
        have hN_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
          exact_mod_cast (show (N - 1) + 1 = N by omega)
        have hsum_xw : ∑ i : Fin (N - 1), ‖x i - w i‖ ^ 2 = ‖x - w‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]; rfl
        calc ∑ i : Fin (N - 1), ‖(x i - w i) - (Jx - Jw)‖ ^ 2
            ≤ ∑ i : Fin (N - 1), (2 * ‖x i - w i‖ ^ 2 + 2 * ‖x - w‖ ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
          _ = 2 * (((N - 1 : ℕ) : ℝ) + 1) * ‖x - w‖ ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_xw]
              simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ = 2 * (N : ℝ) * ‖x - w‖ ^ 2 := by rw [hN_cast]
      have habs : -(α * (1 - α)) * (2 * (N : ℝ)) = 2 * (N : ℝ) * (δ / γ) * |γ - δ| / γ := by
        rw [abs_of_neg (sub_neg.mpr hlt)]; dsimp only [α]; field_simp [hγ.ne']
      have hmax : δ / γ + 2 * (N : ℝ) * (δ / γ) * |γ - δ| / γ ≤ malitskyTamLipTight N δ γ ^ 2 := by
        rw [← Real.sq_sqrt (by positivity :
          0 ≤ δ / γ + 2 * (N : ℝ) * (δ / γ) * |γ - δ| / γ)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (by rw [malitskyTamLipTight_def]; exact le_max_right _ _) 2
      have hbd : ‖malitskyTamRelocator A δ γ x - malitskyTamRelocator A δ γ w‖ ^ 2 ≤
          (δ / γ + 2 * (N : ℝ) * (δ / γ) * |γ - δ| / γ) * ‖x - w‖ ^ 2 := by
        have hmul_bd : -(α * (1 - α)) * ∑ i : Fin (N - 1), ‖(x i - w i) - (Jx - Jw)‖ ^ 2 ≤
            -(α * (1 - α)) * (2 * (N : ℝ) * ‖x - w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_bd (by linarith [mul_pos (div_pos hδ hγ) hα1])
        calc ‖malitskyTamRelocator A δ γ x - malitskyTamRelocator A δ γ w‖ ^ 2
            ≤ α * ‖x - w‖ ^ 2 + -(α * (1 - α)) * (2 * (N : ℝ) * ‖x - w‖ ^ 2) := by linarith
          _ = (δ / γ + 2 * (N : ℝ) * (δ / γ) * |γ - δ| / γ) * ‖x - w‖ ^ 2 := by
              rw [← mul_assoc, habs]; dsimp only [α]; ring
      exact hbd.trans (mul_le_mul_of_nonneg_right hmax (sq_nonneg _))
  exact le_of_sq_le_sq hsq_le
    (mul_nonneg ((zero_le_one).trans (one_le_malitskyTamLipTight hN hδ hγ)) (norm_nonneg _))

/-- Global Lipschitz bound for the Malitsky–Tam fixed-point relocator using `malitskyTamLip`. -/
theorem norm_malitskyTamRelocator_sub_le {N : ℕ} (hN : 2 ≤ N) {A : Fin N → H → Set H}
    (hA0 : IsMaximalMonotone (A ⟨0, by omega⟩)) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (x w : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) :
    ‖malitskyTamRelocator A δ γ x - malitskyTamRelocator A δ γ w‖ ≤
      malitskyTamLip N δ γ * ‖x - w‖ :=
  (norm_malitskyTamRelocator_sub_le_tight hN hA0 hδ hγ x w).trans
    (mul_le_mul_of_nonneg_right (malitskyTamLipTight_le_malitskyTamLip N hδ.le hγ) (norm_nonneg _))

/-- Resolvent invariance: `resolvent (A 0) δ (Q̃_{δ ← γ}(x) 0) = resolvent (A 0) γ (x 0)`. -/
theorem IsMaximalMonotone.resolvent_malitskyTamRelocator_eq {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → H → Set H} (hA0 : IsMaximalMonotone (A ⟨0, by omega⟩))
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) :
    resolvent (A ⟨0, by omega⟩) δ (malitskyTamRelocator A δ γ x ⟨0, by omega⟩) =
      resolvent (A ⟨0, by omega⟩) γ (x ⟨0, by omega⟩) := by
  rw [malitskyTamRelocator_apply]
  exact (IsMaximalMonotone.resolvent_relocate_eq hA0 hγ hδ (x ⟨0, by omega⟩)).symm

/-- Cocycle composition law: `Q̃_{ε ← δ}(Q̃_{δ ← γ} x) = Q̃_{ε ← γ} x` for all `ε, δ, γ > 0`. -/
theorem IsMaximalMonotone.malitskyTamRelocator_comp_eq {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → H → Set H} (hA0 : IsMaximalMonotone (A ⟨0, by omega⟩))
    {ε δ γ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hγ : 0 < γ)
    (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) :
    malitskyTamRelocator A ε δ (malitskyTamRelocator A δ γ x) =
      malitskyTamRelocator A ε γ x := by
  ext i
  rw [malitskyTamRelocator_apply,
    IsMaximalMonotone.resolvent_malitskyTamRelocator_eq hN hA0 hδ hγ x,
    malitskyTamRelocator_apply, malitskyTamRelocator_apply]
  have h1 : (ε / δ) • ((δ / γ) • x i +
        (1 - δ / γ) • resolvent (A ⟨0, by omega⟩) γ (x ⟨0, by omega⟩)) +
      (1 - ε / δ) • resolvent (A ⟨0, by omega⟩) γ (x ⟨0, by omega⟩) =
      ((ε / δ) * (δ / γ)) • x i + ((ε / δ) * (1 - δ / γ) + (1 - ε / δ)) •
        resolvent (A ⟨0, by omega⟩) γ (x ⟨0, by omega⟩) := by
    rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
  rw [h1, show (ε / δ) * (δ / γ) = ε / γ by field_simp [hδ.ne', hγ.ne'],
    show (ε / δ) * (1 - δ / γ) + (1 - ε / δ) = 1 - ε / γ by field_simp [hδ.ne', hγ.ne']; ring]

/-- `malitskyTamRelocator A` is a fixed-point relocator for `(malitskyTamOp A θ γ)_{γ ∈ Γ}`
on any `Γ ⊆ Set.Ioi 0` with Lipschitz constants `malitskyTamLip N` (`2 ≤ N`, `θ ≠ 0`,
`∀ j, IsMaximalMonotone (A j)`). -/
theorem IsMaximalMonotone.isFixedPointRelocator_malitskyTam {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → H → Set H} (hA : ∀ j, IsMaximalMonotone (A j))
    {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ioi 0) {θ : ℝ} (hθ : θ ≠ 0) :
    IsFixedPointRelocator Γ (fun γ ↦ malitskyTamOp A θ γ) (malitskyTamRelocator A)
      (malitskyTamLip N) := by
  have hcomp {ε δ γ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hγ : 0 < γ)
      (x : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) :=
    IsMaximalMonotone.malitskyTamRelocator_comp_eq hN (hA ⟨0, by omega⟩) hε hδ hγ x
  have hmaps : ∀ {γ δ : ℝ}, 0 < γ → 0 < δ →
      Set.MapsTo (malitskyTamRelocator A δ γ)
        (Function.fixedPoints (malitskyTamOp A θ γ))
        (Function.fixedPoints (malitskyTamOp A θ δ)) := by
    intro γ δ hγ hδ x hx
    obtain ⟨z, hz_zer, -, hres0, hresi, hres_last⟩ :=
      (IsMaximalMonotone.mem_fixedPoints_malitskyTamOp_iff hN hA hθ hγ).mp hx
    let y : PiLp 2 (fun _ : Fin (N - 1) ↦ H) := malitskyTamRelocator A δ γ x
    have hy0 : resolvent (A ⟨0, by omega⟩) δ (y ⟨0, by omega⟩) = z := by
      dsimp only [y]
      rw [IsMaximalMonotone.resolvent_malitskyTamRelocator_eq hN (hA ⟨0, by omega⟩) hδ hγ x, hres0]
    have hyi : ∀ i : Fin (N - 1), 0 < i.1 →
        resolvent (A ⟨i.1, by omega⟩) δ (z + y i - y ⟨i.1 - 1, by omega⟩) = z := by
      intro i hi0
      have hdiff : z + y i - y ⟨i.1 - 1, by omega⟩ =
          z + (δ / γ) • (x i - x ⟨i.1 - 1, by omega⟩) := by
        simp only [y, malitskyTamRelocator_apply, smul_sub]; abel
      rw [hdiff]; symm; rw [(hA ⟨i.1, by omega⟩).eq_resolvent_iff_mem hδ]
      have hmem := ((hA ⟨i.1, by omega⟩).eq_resolvent_iff_mem hγ).mp (hresi i hi0).symm
      rw [add_sub_cancel_left, smul_smul, show δ⁻¹ * (δ / γ) = γ⁻¹ by field_simp [hδ.ne', hγ.ne']]
      simpa only [show z + x i - x ⟨i.1 - 1, by omega⟩ - z =
        x i - x ⟨i.1 - 1, by omega⟩ by abel] using hmem
    have hylast : resolvent (A ⟨N - 1, by omega⟩) δ ((2 : ℝ) • z - y ⟨N - 2, by omega⟩) = z := by
      symm; rw [(hA ⟨N - 1, by omega⟩).eq_resolvent_iff_mem hδ]
      have hmem := ((hA ⟨N - 1, by omega⟩).eq_resolvent_iff_mem hγ).mp hres_last.symm
      have heq : (2 : ℝ) • z - y ⟨N - 2, by omega⟩ - z =
          (δ / γ) • ((2 : ℝ) • z - x ⟨N - 2, by omega⟩ - z) := by
        simp only [y, malitskyTamRelocator_apply, hres0, two_smul]; module
      rw [heq, smul_smul, show δ⁻¹ * (δ / γ) = γ⁻¹ by field_simp [hδ.ne', hγ.ne']]
      exact hmem
    exact (IsMaximalMonotone.mem_fixedPoints_malitskyTamOp_iff hN hA hθ hδ).mpr
      ⟨z, hz_zer, malitskyTamZ_eq_const_of_resolvent hN hy0 hyi hylast, hy0, hyi, hylast⟩
  refine ⟨fun γ hγ δ hδ ↦ ?_, fun γ _ x _ ↦ ?_, fun γ hγ δ hδ ε hε x _ ↦ ?_,
    fun γ hγ δ hδ ↦ ⟨one_le_malitskyTamLip hN (hΓ hδ) (hΓ hγ),
      norm_malitskyTamRelocator_sub_le hN (hA ⟨0, by omega⟩) (hΓ hδ) (hΓ hγ)⟩⟩
  · refine ⟨hmaps (hΓ hγ) (hΓ hδ), fun x₁ _ x₂ _ h12 ↦ ?_, fun y hy ↦ ?_⟩
    · have := congrArg (malitskyTamRelocator A γ δ) h12
      rwa [hcomp (hΓ hγ) (hΓ hδ) (hΓ hγ) x₁, hcomp (hΓ hγ) (hΓ hδ) (hΓ hγ) x₂,
        IsMaximalMonotone.malitskyTamRelocator_self_eq A (hΓ hγ).ne' x₁,
        IsMaximalMonotone.malitskyTamRelocator_self_eq A (hΓ hγ).ne' x₂] at this
    · refine ⟨malitskyTamRelocator A γ δ y, hmaps (hΓ hδ) (hΓ hγ) hy, ?_⟩
      rw [hcomp (hΓ hδ) (hΓ hγ) (hΓ hδ) y,
        IsMaximalMonotone.malitskyTamRelocator_self_eq A (hΓ hδ).ne' y]
  · have hcont : Continuous (fun δ : ℝ ↦ malitskyTamRelocator A δ γ x) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (N - 1) ↦ H)).symm.continuous.comp
        (continuous_pi fun i ↦ ?_)
      exact ((continuous_id.div_const γ).smul continuous_const).add
        ((continuous_const.sub (continuous_id.div_const γ)).smul continuous_const)
    exact hcont.continuousOn
  · exact hcomp (hΓ hε) (hΓ hδ) (hΓ hγ) x

end HilbertRelocator

end RelocatorProperties

/-! ### Cyclic Quadratic Identity, Averagedness, and Uniform Contraction -/

section QuadraticAndAveraged

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma cyclic_dissipation_identity {N : ℕ} (hN : 2 ≤ N)
    (dx : Fin (N - 1) → H) (dz dp : Fin N → H)
    (hp0 : dp ⟨0, by omega⟩ = dx ⟨0, by omega⟩)
    (hpm : ∀ m : ℕ, 0 < m → (hm : m < N - 1) →
      dp ⟨m, by omega⟩ = dz ⟨m - 1, by omega⟩ + dx ⟨m, hm⟩ - dx ⟨m - 1, by omega⟩)
    (hplast : dp ⟨N - 1, by omega⟩ =
      dz ⟨0, by omega⟩ + dz ⟨N - 2, by omega⟩ - dx ⟨N - 2, by omega⟩) :
    2 * ∑ i : Fin (N - 1), ⟪dx i, dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩⟫_ℝ =
      -(2 * ∑ j : Fin N, ⟪dp j - dz j, dz j⟫_ℝ) -
        ∑ i : Fin (N - 1), ‖dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩‖ ^ 2 -
        ‖dz ⟨0, by omega⟩ - dz ⟨N - 1, by omega⟩‖ ^ 2 := by
  let g : ℕ → ℝ := fun m ↦
    if _ : m = 0 then ‖dz ⟨0, by omega⟩‖ ^ 2
    else if hm : m < N then
      2 * ⟪dx ⟨m - 1, by omega⟩, dz ⟨m, hm⟩⟫_ℝ -
        2 * ⟪dz ⟨m - 1, by omega⟩, dz ⟨m, hm⟩⟫_ℝ + ‖dz ⟨m, hm⟩‖ ^ 2
    else 0
  have hstep_g : ∀ m : ℕ, (hm : m < N - 1) →
      2 * ⟪dp ⟨m, by omega⟩ - dz ⟨m, by omega⟩, dz ⟨m, by omega⟩⟫_ℝ +
          2 * ⟪dx ⟨m, hm⟩, dz ⟨m + 1, by omega⟩ - dz ⟨m, by omega⟩⟫_ℝ +
          ‖dz ⟨m + 1, by omega⟩ - dz ⟨m, by omega⟩‖ ^ 2 =
        g (m + 1) - g m := fun m hm ↦ by
    have hnd : ‖dz ⟨m + 1, by omega⟩ - dz ⟨m, by omega⟩‖ ^ 2 =
        ‖dz ⟨m + 1, by omega⟩‖ ^ 2 - 2 * ⟪dz ⟨m, by omega⟩, dz ⟨m + 1, by omega⟩⟫_ℝ +
          ‖dz ⟨m, by omega⟩‖ ^ 2 := by rw [norm_sub_sq_real, real_inner_comm]
    by_cases hm0 : m = 0
    · subst hm0
      have hg0 : g 0 = ‖dz ⟨0, by omega⟩‖ ^ 2 := by simp [g]
      have hg1 : g 1 = 2 * ⟪dx ⟨0, by omega⟩, dz ⟨1, by omega⟩⟫_ℝ -
          2 * ⟪dz ⟨0, by omega⟩, dz ⟨1, by omega⟩⟫_ℝ + ‖dz ⟨1, by omega⟩‖ ^ 2 := by
        simp [g, show (1 : ℕ) < N by omega]
      rw [hg0, hg1, hp0, hnd, inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    · have hgm : g m = 2 * ⟪dx ⟨m - 1, by omega⟩, dz ⟨m, by omega⟩⟫_ℝ -
          2 * ⟪dz ⟨m - 1, by omega⟩, dz ⟨m, by omega⟩⟫_ℝ + ‖dz ⟨m, by omega⟩‖ ^ 2 := by
        simp [g, hm0, show m < N by omega]
      have hgm1 : g (m + 1) = 2 * ⟪dx ⟨m, hm⟩, dz ⟨m + 1, by omega⟩⟫_ℝ -
          2 * ⟪dz ⟨m, by omega⟩, dz ⟨m + 1, by omega⟩⟫_ℝ + ‖dz ⟨m + 1, by omega⟩‖ ^ 2 := by
        simp [g, show m + 1 < N by omega]
      rw [hgm, hgm1, hpm m (Nat.pos_of_ne_zero hm0) hm, hnd]
      have h1 : ⟪dz ⟨m - 1, by omega⟩ + dx ⟨m, hm⟩ - dx ⟨m - 1, by omega⟩ - dz ⟨m, by omega⟩,
            dz ⟨m, by omega⟩⟫_ℝ =
          ⟪dz ⟨m - 1, by omega⟩, dz ⟨m, by omega⟩⟫_ℝ + ⟪dx ⟨m, hm⟩, dz ⟨m, by omega⟩⟫_ℝ -
            ⟪dx ⟨m - 1, by omega⟩, dz ⟨m, by omega⟩⟫_ℝ - ‖dz ⟨m, by omega⟩‖ ^ 2 := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, inner_add_left, inner_add_left,
          inner_add_left, inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq]; ring
      rw [h1, inner_sub_right]; ring
  have hsum_init :
      ∑ i : Fin (N - 1), 2 * ⟪dp ⟨i.1, by omega⟩ - dz ⟨i.1, by omega⟩, dz ⟨i.1, by omega⟩⟫_ℝ +
          2 * ∑ i : Fin (N - 1), ⟪dx i, dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩⟫_ℝ +
          ∑ i : Fin (N - 1), ‖dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩‖ ^ 2 =
        g (N - 1) - g 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc ∑ i : Fin (N - 1),
          (2 * ⟪dp ⟨i.1, by omega⟩ - dz ⟨i.1, by omega⟩, dz ⟨i.1, by omega⟩⟫_ℝ +
            2 * ⟪dx i, dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩⟫_ℝ +
            ‖dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩‖ ^ 2)
        = ∑ i : Fin (N - 1), (g (i.1 + 1) - g i.1) :=
          Finset.sum_congr rfl fun i _ ↦ hstep_g i.1 i.isLt
      _ = ∑ m ∈ Finset.range (N - 1), (g (m + 1) - g m) :=
          Fin.sum_univ_eq_sum_range (fun m ↦ g (m + 1) - g m) (N - 1)
      _ = g (N - 1) - g 0 := Finset.sum_range_sub g (N - 1)
  have hsum_all_j : 2 * ∑ j : Fin N, ⟪dp j - dz j, dz j⟫_ℝ =
      ∑ i : Fin (N - 1), 2 * ⟪dp ⟨i.1, by omega⟩ - dz ⟨i.1, by omega⟩, dz ⟨i.1, by omega⟩⟫_ℝ +
        2 * ⟪dp ⟨N - 1, by omega⟩ - dz ⟨N - 1, by omega⟩, dz ⟨N - 1, by omega⟩⟫_ℝ := by
    rw [Finset.mul_sum, sum_fin_eq_sum_init_add_last hN]
  have hlast_cancel :
      2 * ⟪dp ⟨N - 1, by omega⟩ - dz ⟨N - 1, by omega⟩, dz ⟨N - 1, by omega⟩⟫_ℝ +
          ‖dz ⟨0, by omega⟩ - dz ⟨N - 1, by omega⟩‖ ^ 2 + (g (N - 1) - g 0) = 0 := by
    have hg0 : g 0 = ‖dz ⟨0, by omega⟩‖ ^ 2 := by simp [g]
    have hg_last : g (N - 1) = 2 * ⟪dx ⟨N - 2, by omega⟩, dz ⟨N - 1, by omega⟩⟫_ℝ -
        2 * ⟪dz ⟨N - 2, by omega⟩, dz ⟨N - 1, by omega⟩⟫_ℝ + ‖dz ⟨N - 1, by omega⟩‖ ^ 2 := by
      simp [g, show N - 1 ≠ 0 by omega, show N - 1 < N by omega, show N - 1 - 1 = N - 2 by omega]
    have h1 : ⟪dp ⟨N - 1, by omega⟩ - dz ⟨N - 1, by omega⟩, dz ⟨N - 1, by omega⟩⟫_ℝ =
        ⟪dz ⟨0, by omega⟩, dz ⟨N - 1, by omega⟩⟫_ℝ +
          ⟪dz ⟨N - 2, by omega⟩, dz ⟨N - 1, by omega⟩⟫_ℝ -
          ⟪dx ⟨N - 2, by omega⟩, dz ⟨N - 1, by omega⟩⟫_ℝ - ‖dz ⟨N - 1, by omega⟩‖ ^ 2 := by
      rw [hplast, sub_eq_add_neg, sub_eq_add_neg, inner_add_left, inner_add_left, inner_add_left,
        inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq]; ring
    rw [hg0, hg_last, h1, norm_sub_sq_real]; ring
  linarith [hsum_init, hsum_all_j, hlast_cancel]

/-- **Malitsky–Tam cyclic quadratic identity** (`2 ≤ N`): exact dissipation expansion of
`‖malitskyTamOp A θ γ x - malitskyTamOp A θ γ y‖ ^ 2`. -/
theorem norm_malitskyTamOp_sub_sq {N : ℕ} (hN : 2 ≤ N) (A : Fin N → H → Set H) (θ γ : ℝ)
    (x y : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) :
    ‖malitskyTamOp A θ γ x - malitskyTamOp A θ γ y‖ ^ 2 =
      ‖x - y‖ ^ 2 -
        2 * θ * ∑ j : Fin N,
          ⟪(malitskyTamResInput A γ x j - malitskyTamResInput A γ y j) -
              (malitskyTamZ A γ x j - malitskyTamZ A γ y j),
            malitskyTamZ A γ x j - malitskyTamZ A γ y j⟫_ℝ -
        θ * (1 - θ) * ∑ i : Fin (N - 1),
          ‖(malitskyTamZ A γ x ⟨i.1 + 1, by omega⟩ - malitskyTamZ A γ y ⟨i.1 + 1, by omega⟩) -
            (malitskyTamZ A γ x ⟨i.1, by omega⟩ - malitskyTamZ A γ y ⟨i.1, by omega⟩)‖ ^ 2 -
        θ * ‖(malitskyTamZ A γ x ⟨0, by omega⟩ - malitskyTamZ A γ y ⟨0, by omega⟩) -
            (malitskyTamZ A γ x ⟨N - 1, by omega⟩ -
              malitskyTamZ A γ y ⟨N - 1, by omega⟩)‖ ^ 2 := by
  let dx : Fin (N - 1) → H := fun i ↦ x i - y i
  let dz : Fin N → H := fun j ↦ malitskyTamZ A γ x j - malitskyTamZ A γ y j
  let dp : Fin N → H := fun j ↦ malitskyTamResInput A γ x j - malitskyTamResInput A γ y j
  have hnormT : ‖malitskyTamOp A θ γ x - malitskyTamOp A θ γ y‖ ^ 2 =
      ‖x - y‖ ^ 2 +
        2 * θ * ∑ i : Fin (N - 1), ⟪dx i, dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩⟫_ℝ +
        θ ^ 2 * ∑ i : Fin (N - 1), ‖dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ i : Fin (N - 1),
        ‖(malitskyTamOp A θ γ x - malitskyTamOp A θ γ y) i‖ ^ 2 =
          ‖(x - y) i‖ ^ 2 + 2 * θ * ⟪dx i, dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩⟫_ℝ +
            θ ^ 2 * ‖dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩‖ ^ 2 := fun i ↦ by
      have hsplit : (malitskyTamOp A θ γ x - malitskyTamOp A θ γ y) i =
          dx i + θ • (dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩) := by
        simp only [PiLp.sub_apply, malitskyTamOp_apply, dx, dz, smul_sub]; abel
      rw [hsplit, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]
      simp only [PiLp.sub_apply, dx]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp0 : dp ⟨0, by omega⟩ = dx ⟨0, by omega⟩ := by
    simp only [dp, dx, malitskyTamResInput_zero hN]
  have hpm : ∀ m : ℕ, 0 < m → (hm : m < N - 1) →
      dp ⟨m, by omega⟩ = dz ⟨m - 1, by omega⟩ + dx ⟨m, hm⟩ - dx ⟨m - 1, by omega⟩ :=
    fun m hm0 hm ↦ by
      dsimp only [dp, dx, dz]
      rw [malitskyTamResInput_succ hN A γ x hm0 hm, malitskyTamResInput_succ hN A γ y hm0 hm]
      abel
  have hplast : dp ⟨N - 1, by omega⟩ =
      dz ⟨0, by omega⟩ + dz ⟨N - 2, by omega⟩ - dx ⟨N - 2, by omega⟩ := by
    dsimp only [dp, dx, dz]
    rw [malitskyTamResInput_last hN A γ x (j := ⟨N - 1, by omega⟩) rfl,
      malitskyTamResInput_last hN A γ y (j := ⟨N - 1, by omega⟩) rfl]
    abel
  have hcyc := cyclic_dissipation_identity hN dx dz dp hp0 hpm hplast
  have hmul_eq : 2 * θ * ∑ i : Fin (N - 1), ⟪dx i, dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩⟫_ℝ =
      θ * (2 * ∑ i : Fin (N - 1), ⟪dx i, dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩⟫_ℝ) := by
    ring
  rw [hnormT, hmul_eq, hcyc]
  change _ = ‖x - y‖ ^ 2 - 2 * θ * ∑ j : Fin N, ⟪dp j - dz j, dz j⟫_ℝ -
    θ * (1 - θ) * ∑ i : Fin (N - 1), ‖dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩‖ ^ 2 -
    θ * ‖dz ⟨0, by omega⟩ - dz ⟨N - 1, by omega⟩‖ ^ 2
  ring

private lemma inner_malitskyTamResInput_sub_nonneg {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → H → Set H} (hA : ∀ j, IsMaximalMonotone (A j))
    [CompleteSpace H] {γ : ℝ} (hγ : 0 < γ) (x y : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) (j : Fin N) :
    0 ≤ ⟪(malitskyTamResInput A γ x j - malitskyTamResInput A γ y j) -
        (malitskyTamZ A γ x j - malitskyTamZ A γ y j),
      malitskyTamZ A γ x j - malitskyTamZ A γ y j⟫_ℝ := by
  have hx := (hA j).sub_resolvent_mem hγ (malitskyTamResInput A γ x j)
  have hy := (hA j).sub_resolvent_mem hγ (malitskyTamResInput A γ y j)
  rw [← malitskyTamZ_eq_resolvent hN A γ x j] at hx
  rw [← malitskyTamZ_eq_resolvent hN A γ y j] at hy
  have hmono := (hA j).isSetMonotone hx hy
  rw [← smul_sub, show (malitskyTamResInput A γ x j - malitskyTamZ A γ x j) -
      (malitskyTamResInput A γ y j - malitskyTamZ A γ y j) =
      (malitskyTamResInput A γ x j - malitskyTamResInput A γ y j) -
        (malitskyTamZ A γ x j - malitskyTamZ A γ y j) by abel,
    real_inner_smul_right, real_inner_comm] at hmono
  exact nonneg_of_mul_nonneg_right hmono (inv_pos.mpr hγ)

/-- When every `A j` is maximally monotone on a real Hilbert space, `2 ≤ N`, `θ ∈ (0, 1)`, and
`0 < γ`, the Malitsky–Tam operator `malitskyTamOp A θ γ` is `θ`-averaged. -/
theorem isAveraged_malitskyTamOp {N : ℕ} (hN : 2 ≤ N) {A : Fin N → H → Set H}
    (hA : ∀ j, IsMaximalMonotone (A j)) [CompleteSpace H] {θ γ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ : 0 < γ) :
    IsAveraged θ (malitskyTamOp A θ γ) := by
  refine isAveraged_iff.mpr ⟨hθ, malitskyTamOp A 1 γ, LipschitzWith.of_dist_le_mul fun x y ↦ ?_,
    fun x ↦ ?_⟩
  · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsq := norm_malitskyTamOp_sub_sq hN A 1 γ x y
    have hmono : 0 ≤ ∑ j : Fin N,
        ⟪(malitskyTamResInput A γ x j - malitskyTamResInput A γ y j) -
            (malitskyTamZ A γ x j - malitskyTamZ A γ y j),
          malitskyTamZ A γ x j - malitskyTamZ A γ y j⟫_ℝ :=
      Finset.sum_nonneg fun j _ ↦ inner_malitskyTamResInput_sub_nonneg hN hA hγ x y j
    have hle : ‖malitskyTamOp A 1 γ x - malitskyTamOp A 1 γ y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hwrap : 0 ≤ ‖(malitskyTamZ A γ x ⟨0, by omega⟩ - malitskyTamZ A γ y ⟨0, by omega⟩) -
          (malitskyTamZ A γ x ⟨N - 1, by omega⟩ -
            malitskyTamZ A γ y ⟨N - 1, by omega⟩)‖ ^ 2 := sq_nonneg _
      linarith
    exact le_of_sq_le_sq hle (norm_nonneg _)
  · ext i; simp only [PiLp.add_apply, PiLp.smul_apply, malitskyTamOp_apply, one_smul]; module

end QuadraticAndAveraged

/-! ### Uniform Contraction Theorems and Sharpness Witnesses -/

section UniformContraction

private lemma isMaximalMonotone_malitskyTamArgs {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (hN : 2 ≤ N) {A : Fin N → H → Set H}
    {B : Fin (N - 1) → H → H} (hAB : ∀ i : Fin (N - 1), A ⟨i.1, by omega⟩ = ofFun (B i))
    (hB_mono : ∀ i : Fin (N - 1), IsMonotoneOperator (B i))
    {L : ℝ≥0} (hB_lip : ∀ i : Fin (N - 1), LipschitzWith L (B i))
    (hA_last : IsMaximalMonotone (A ⟨N - 1, by omega⟩)) :
    ∀ j : Fin N, IsMaximalMonotone (A j) := fun j ↦ by
  have hj_lt := j.isLt
  by_cases hj : j.1 < N - 1
  · rw [show j = ⟨j.1, by omega⟩ from Fin.ext rfl, hAB ⟨j.1, hj⟩]
    exact isMaximalMonotone_ofFun_of_continuous (hB_mono ⟨j.1, hj⟩) (hB_lip ⟨j.1, hj⟩).continuous
  · rw [show j = ⟨N - 1, by omega⟩ from Fin.ext (by dsimp; omega)]; exact hA_last

private lemma finset_sum_sq_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f

private lemma sum_dz_sq_le_chain {H : Type*} [NormedAddCommGroup H] {N : ℕ} (hN : 2 ≤ N)
    (dz : Fin N → H) :
    ∑ i : Fin (N - 1), ‖dz ⟨i.1, by omega⟩‖ ^ 2 ≤
      ((N - 1 : ℕ) : ℝ) * (N : ℝ) * (‖dz ⟨N - 1, by omega⟩‖ ^ 2 +
        ∑ k : Fin (N - 1), ‖dz ⟨k.1 + 1, by omega⟩ - dz ⟨k.1, by omega⟩‖ ^ 2) := by
  let S : ℝ := ∑ k : Fin (N - 1), ‖dz ⟨k.1 + 1, by omega⟩ - dz ⟨k.1, by omega⟩‖
  let Q : ℝ := ∑ k : Fin (N - 1), ‖dz ⟨k.1 + 1, by omega⟩ - dz ⟨k.1, by omega⟩‖ ^ 2
  let n1 : ℝ := ((N - 1 : ℕ) : ℝ)
  have hn1_pos : 0 < n1 := Nat.cast_pos.mpr (by omega)
  have hN_cast : n1 + 1 = (N : ℝ) := by
    dsimp only [n1]; exact_mod_cast (show (N - 1) + 1 = N by omega)
  have hS_cs : S ^ 2 ≤ n1 * Q := by
    simpa [S, Q, n1, Finset.card_univ, Fintype.card_fin] using
      finset_sum_sq_le_card_mul (Finset.univ : Finset (Fin (N - 1)))
        (fun k ↦ ‖dz ⟨k.1 + 1, by omega⟩ - dz ⟨k.1, by omega⟩‖)
  have hcoord : ∀ i : Fin (N - 1),
      ‖dz ⟨i.1, by omega⟩‖ ^ 2 ≤ (N : ℝ) * (‖dz ⟨N - 1, by omega⟩‖ ^ 2 + Q) := fun i ↦ by
    let g : ℕ → H := fun m ↦ if hm : m < N then dz ⟨m, hm⟩ else 0
    have htele : dz ⟨i.1, by omega⟩ =
        dz ⟨N - 1, by omega⟩ - ∑ k ∈ Finset.Ico i.1 (N - 1), (g (k + 1) - g k) := by
      have h1 := Finset.sum_range_add_sum_Ico (fun k ↦ g (k + 1) - g k) (show i.1 ≤ N - 1 by omega)
      rw [Finset.sum_range_sub g i.1, Finset.sum_range_sub g (N - 1)] at h1
      have hg1 : g i.1 = dz ⟨i.1, by omega⟩ := by simp [g, show i.1 < N by omega]
      have hg2 : g (N - 1) = dz ⟨N - 1, by omega⟩ := by simp [g, show N - 1 < N by omega]
      calc dz ⟨i.1, by omega⟩ = g i.1 := hg1.symm
        _ = g (N - 1) - ((g (N - 1) - g 0) - (g i.1 - g 0)) := by abel
        _ = dz ⟨N - 1, by omega⟩ - ∑ k ∈ Finset.Ico i.1 (N - 1), (g (k + 1) - g k) := by
            rw [← h1, hg2]; abel
    have hsum_le : ‖∑ k ∈ Finset.Ico i.1 (N - 1), (g (k + 1) - g k)‖ ≤ S := by
      refine (norm_sum_le _ _).trans ?_
      have hsub : Finset.Ico i.1 (N - 1) ⊆ Finset.range (N - 1) :=
        fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      calc ∑ k ∈ Finset.Ico i.1 (N - 1), ‖g (k + 1) - g k‖
          ≤ ∑ k ∈ Finset.range (N - 1), ‖g (k + 1) - g k‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
        _ = ∑ k : Fin (N - 1), ‖g (k.1 + 1) - g k.1‖ :=
            (Fin.sum_univ_eq_sum_range (fun k ↦ ‖g (k + 1) - g k‖) (N - 1)).symm
        _ = S := Finset.sum_congr rfl fun k _ ↦ by
            simp [g, show k.1 + 1 < N by omega, show k.1 < N by omega]
    have htri : ‖dz ⟨i.1, by omega⟩‖ ≤ ‖dz ⟨N - 1, by omega⟩‖ + S := by
      rw [htele]; exact (norm_sub_le _ _).trans (add_le_add le_rfl hsum_le)
    have hmul : n1 * (‖dz ⟨N - 1, by omega⟩‖ + S) ^ 2 ≤
        n1 * ((N : ℝ) * (‖dz ⟨N - 1, by omega⟩‖ ^ 2 + Q)) := by
      have hadd := mul_le_mul_of_nonneg_left hS_cs (by positivity : (0 : ℝ) ≤ n1 + 1)
      rw [← hN_cast]
      nlinarith [sq_nonneg (n1 * ‖dz ⟨N - 1, by omega⟩‖ - S)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (le_of_mul_le_mul_left hmul hn1_pos)
  calc ∑ i : Fin (N - 1), ‖dz ⟨i.1, by omega⟩‖ ^ 2
      ≤ ∑ _i : Fin (N - 1), (N : ℝ) * (‖dz ⟨N - 1, by omega⟩‖ ^ 2 + Q) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = ((N - 1 : ℕ) : ℝ) * (N : ℝ) * (‖dz ⟨N - 1, by omega⟩‖ ^ 2 + Q) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma malitskyTam_sub_norm_sq_le {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → H → Set H} {B : Fin (N - 1) → H → H}
    (hAB : ∀ i : Fin (N - 1), A ⟨i.1, by omega⟩ = ofFun (B i))
    (hB_mono : ∀ i : Fin (N - 1), IsMonotoneOperator (B i))
    {L : ℝ≥0} (hB_lip : ∀ i : Fin (N - 1), LipschitzWith L (B i))
    {γ γ_high : ℝ} (hγ : 0 < γ) (hγ_hi : γ ≤ γ_high)
    (x y : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) :
    ‖x - y‖ ^ 2 ≤
      (2 + 2 * γ_high ^ 2 * ((N - 1 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 2) *
        ∑ i : Fin (N - 1),
          ‖malitskyTamZ A γ x ⟨i.1, by omega⟩ - malitskyTamZ A γ y ⟨i.1, by omega⟩‖ ^ 2 := by
  have hmax : ∀ i : Fin (N - 1), IsMaximalMonotone (A ⟨i.1, by omega⟩) := fun i ↦ by
    rw [hAB i]; exact isMaximalMonotone_ofFun_of_continuous (hB_mono i) (hB_lip i).continuous
  have hres_eq : ∀ (w : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) (i : Fin (N - 1)),
      malitskyTamResInput A γ w ⟨i.1, by omega⟩ =
        malitskyTamZ A γ w ⟨i.1, by omega⟩ + γ • B i (malitskyTamZ A γ w ⟨i.1, by omega⟩) := by
    intro w i
    obtain ⟨u, hu, heq⟩ := (hmax i).resolvent_spec hγ (malitskyTamResInput A γ w ⟨i.1, by omega⟩)
    rw [← malitskyTamZ_eq_resolvent hN A γ w ⟨i.1, by omega⟩, hAB i, mem_ofFun_iff] at hu
    rw [← malitskyTamZ_eq_resolvent hN A γ w ⟨i.1, by omega⟩, hu] at heq; exact heq.symm
  have hx_eq : ∀ (w : PiLp 2 (fun _ : Fin (N - 1) ↦ H)) (m : ℕ) (hm : m < N - 1),
      w ⟨m, hm⟩ = malitskyTamZ A γ w ⟨m, by omega⟩ +
        γ • ∑ k : Fin (N - 1) with k.1 ≤ m, B k (malitskyTamZ A γ w ⟨k.1, by omega⟩) := by
    intro w m hm
    induction m with
    | zero =>
        have hfilt : (Finset.univ.filter fun k : Fin (N - 1) ↦ k.1 ≤ 0) = {⟨0, hm⟩} := by
          ext k; simp [Fin.ext_iff]
        have hr := hres_eq w ⟨0, hm⟩
        rw [malitskyTamResInput_zero hN] at hr; rw [hr, hfilt, Finset.sum_singleton]
    | succ k ih =>
        have hk : k < N - 1 := by omega
        have hr := hres_eq w ⟨k + 1, hm⟩
        rw [malitskyTamResInput_succ hN A γ w (Nat.succ_pos k) hm] at hr
        have hfilt : (Finset.univ.filter fun p : Fin (N - 1) ↦ p.1 ≤ k + 1) =
            insert ⟨k + 1, hm⟩ (Finset.univ.filter fun p : Fin (N - 1) ↦ p.1 ≤ k) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnotmem : (⟨k + 1, hm⟩ : Fin (N - 1)) ∉
            Finset.univ.filter (fun p : Fin (N - 1) ↦ p.1 ≤ k) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; omega
        rw [hfilt, Finset.sum_insert hnotmem, smul_add]
        have heq1 : malitskyTamZ A γ w ⟨k + 1 - 1, by omega⟩ + w ⟨k + 1, hm⟩ -
              w ⟨k + 1 - 1, by omega⟩ =
            malitskyTamZ A γ w ⟨k, by omega⟩ + w ⟨k + 1, hm⟩ - w ⟨k, hk⟩ := rfl
        rw [heq1] at hr
        calc w ⟨k + 1, hm⟩
            = (malitskyTamZ A γ w ⟨k, by omega⟩ + w ⟨k + 1, hm⟩ - w ⟨k, hk⟩) +
                w ⟨k, hk⟩ - malitskyTamZ A γ w ⟨k, by omega⟩ := by abel
          _ = malitskyTamZ A γ w ⟨k + 1, by omega⟩ +
                (γ • B ⟨k + 1, hm⟩ (malitskyTamZ A γ w ⟨k + 1, by omega⟩) +
                  γ • ∑ p : Fin (N - 1) with p.1 ≤ k,
                    B p (malitskyTamZ A γ w ⟨p.1, by omega⟩)) := by rw [hr, ih hk]; abel
  let dz : Fin (N - 1) → H := fun i ↦
    malitskyTamZ A γ x ⟨i.1, by omega⟩ - malitskyTamZ A γ y ⟨i.1, by omega⟩
  let Qz : ℝ := ∑ i : Fin (N - 1), ‖dz i‖ ^ 2
  have hsum_all_B : (∑ k : Fin (N - 1), ‖B k (malitskyTamZ A γ x ⟨k.1, by omega⟩) -
        B k (malitskyTamZ A γ y ⟨k.1, by omega⟩)‖) ^ 2 ≤
      ((N - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * Qz := by
    have h1 : ∑ k : Fin (N - 1), ‖B k (malitskyTamZ A γ x ⟨k.1, by omega⟩) -
          B k (malitskyTamZ A γ y ⟨k.1, by omega⟩)‖ ≤
        ∑ k : Fin (N - 1), (L : ℝ) * ‖dz k‖ :=
      Finset.sum_le_sum fun k _ ↦ by
        simpa only [dz, dist_eq_norm] using (hB_lip k).dist_le_mul
          (malitskyTamZ A γ x ⟨k.1, by omega⟩) (malitskyTamZ A γ y ⟨k.1, by omega⟩)
    have hcs := finset_sum_sq_le_card_mul (Finset.univ : Finset (Fin (N - 1)))
      (fun k ↦ (L : ℝ) * ‖dz k‖)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    calc (∑ k : Fin (N - 1), ‖B k (malitskyTamZ A γ x ⟨k.1, by omega⟩) -
            B k (malitskyTamZ A γ y ⟨k.1, by omega⟩)‖) ^ 2
        ≤ (∑ k : Fin (N - 1), (L : ℝ) * ‖dz k‖) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) h1 2
      _ ≤ ((N - 1 : ℕ) : ℝ) * ∑ k : Fin (N - 1), ((L : ℝ) * ‖dz k‖) ^ 2 := hcs
      _ = ((N - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * Qz := by simp_rw [mul_pow, ← Finset.mul_sum, Qz]; ring
  have hcoord : ∀ i : Fin (N - 1), ‖x i - y i‖ ^ 2 ≤
      2 * ‖dz i‖ ^ 2 + 2 * γ_high ^ 2 * ((N - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * Qz := fun i ↦ by
    let S_B : H := ∑ k : Fin (N - 1) with k.1 ≤ i.1,
      (B k (malitskyTamZ A γ x ⟨k.1, by omega⟩) - B k (malitskyTamZ A γ y ⟨k.1, by omega⟩))
    have hdiff : x i - y i = dz i + γ • S_B := by
      rw [hx_eq x i.1 i.isLt, hx_eq y i.1 i.isLt]
      simp only [dz, S_B, Finset.sum_sub_distrib, smul_sub]; abel
    have htri : ‖x i - y i‖ ≤ ‖dz i‖ + γ * ‖S_B‖ := by
      rw [hdiff]; exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hγ.le])
    have hpart_le : ‖S_B‖ ^ 2 ≤ ((N - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * Qz :=
      (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ ↦ norm_nonneg _)) 2).trans hsum_all_B
    have h2ab : ‖x i - y i‖ ^ 2 ≤ 2 * ‖dz i‖ ^ 2 + 2 * (γ ^ 2 * ‖S_B‖ ^ 2) := by
      have hsq2 : (‖dz i‖ + γ * ‖S_B‖) ^ 2 ≤ 2 * ‖dz i‖ ^ 2 + 2 * (γ * ‖S_B‖) ^ 2 := by
        nlinarith [sq_nonneg (‖dz i‖ - γ * ‖S_B‖)]
      rw [mul_pow] at hsq2; exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq2
    have hmul := mul_le_mul (pow_le_pow_left₀ hγ.le hγ_hi 2) hpart_le (sq_nonneg _) (sq_nonneg _)
    linarith
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ i : Fin (N - 1), ‖(x - y) i‖ ^ 2
      ≤ ∑ i : Fin (N - 1), (2 * ‖dz i‖ ^ 2 +
          2 * γ_high ^ 2 * ((N - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * Qz) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (2 + 2 * γ_high ^ 2 * ((N - 1 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 2) * Qz := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [Finset.sum_const, nsmul_eq_mul, Qz]; ring

private lemma contractingWith_malitskyTamOp_of_dissip_lb {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → H → Set H} {B : Fin (N - 1) → H → H}
    (hAB : ∀ i : Fin (N - 1), A ⟨i.1, by omega⟩ = ofFun (B i))
    (hB_mono : ∀ i : Fin (N - 1), IsMonotoneOperator (B i))
    {L : ℝ≥0} (hB_lip : ∀ i : Fin (N - 1), LipschitzWith L (B i))
    {θ c γ_low γ_high : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < c) (hγ_low : 0 < γ_low)
    (hdissip : ∀ γ ∈ Set.Icc γ_low γ_high, ∀ x y : PiLp 2 (fun _ : Fin (N - 1) ↦ H),
      c * ∑ i : Fin (N - 1),
          ‖malitskyTamZ A γ x ⟨i.1, by omega⟩ - malitskyTamZ A γ y ⟨i.1, by omega⟩‖ ^ 2 ≤
        2 * θ * ∑ j : Fin N,
          ⟪(malitskyTamResInput A γ x j - malitskyTamResInput A γ y j) -
              (malitskyTamZ A γ x j - malitskyTamZ A γ y j),
            malitskyTamZ A γ x j - malitskyTamZ A γ y j⟫_ℝ +
        θ * (1 - θ) * ∑ i : Fin (N - 1),
          ‖(malitskyTamZ A γ x ⟨i.1 + 1, by omega⟩ - malitskyTamZ A γ y ⟨i.1 + 1, by omega⟩) -
            (malitskyTamZ A γ x ⟨i.1, by omega⟩ - malitskyTamZ A γ y ⟨i.1, by omega⟩)‖ ^ 2) :
    ∃ β : ℝ≥0, β < 1 ∧
      ∀ γ ∈ Set.Icc γ_low γ_high, ContractingWith β (malitskyTamOp A θ γ) := by
  let C : ℝ := 2 + 2 * γ_high ^ 2 * ((N - 1 : ℕ) : ℝ) ^ 2 * (L : ℝ) ^ 2
  let κ : ℝ := min (1 / 2) (c / C)
  have hC_pos : 0 < C := by positivity
  have hκ0 : 0 < κ := lt_min (by norm_num) (div_pos hc hC_pos)
  have hκ1 : κ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1κ : 0 ≤ 1 - κ := sub_nonneg.mpr hκ1.le
  have hsqrt_lt : Real.sqrt (1 - κ) < 1 := by
    calc Real.sqrt (1 - κ) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1κ (by linarith)
      _ = 1 := Real.sqrt_one
  refine ⟨⟨Real.sqrt (1 - κ), Real.sqrt_nonneg _⟩, hsqrt_lt, fun γ hγ ↦
    ⟨hsqrt_lt, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖malitskyTamOp A θ γ x - malitskyTamOp A θ γ y‖ ≤ Real.sqrt (1 - κ) * ‖x - y‖
  have hxy_le := malitskyTam_sub_norm_sq_le hN hAB hB_mono hB_lip (hγ_low.trans_le hγ.1) hγ.2 x y
  have hκ_le : κ * ‖x - y‖ ^ 2 ≤ c * ∑ i : Fin (N - 1),
      ‖malitskyTamZ A γ x ⟨i.1, by omega⟩ - malitskyTamZ A γ y ⟨i.1, by omega⟩‖ ^ 2 := by
    calc κ * ‖x - y‖ ^ 2
        ≤ (c / C) * (C * ∑ i : Fin (N - 1),
            ‖malitskyTamZ A γ x ⟨i.1, by omega⟩ - malitskyTamZ A γ y ⟨i.1, by omega⟩‖ ^ 2) :=
          mul_le_mul (min_le_right _ _) hxy_le (sq_nonneg _) (by positivity)
      _ = c * ∑ i : Fin (N - 1),
            ‖malitskyTamZ A γ x ⟨i.1, by omega⟩ - malitskyTamZ A γ y ⟨i.1, by omega⟩‖ ^ 2 := by
          field_simp [hC_pos.ne']
  have hsq := norm_malitskyTamOp_sub_sq hN A θ γ x y
  have hd := hdissip γ hγ x y
  have hwrap : 0 ≤ θ * ‖(malitskyTamZ A γ x ⟨0, by omega⟩ - malitskyTamZ A γ y ⟨0, by omega⟩) -
      (malitskyTamZ A γ x ⟨N - 1, by omega⟩ - malitskyTamZ A γ y ⟨N - 1, by omega⟩)‖ ^ 2 :=
    mul_nonneg hθ.1.le (sq_nonneg _)
  have hle : ‖malitskyTamOp A θ γ x - malitskyTamOp A θ γ y‖ ^ 2 ≤
      (Real.sqrt (1 - κ) * ‖x - y‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1κ]; linarith
  exact le_of_sq_le_sq hle (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- **Uniform contraction of Malitsky–Tam (case (a))**: if `2 ≤ N`, `A 0..N-2` are single-valued
monotone `L`-Lipschitz (`ofFun (B i)`), `A ⟨N - 1, _⟩` is maximally monotone and `μ`-strongly
monotone (`0 < μ`), `θ ∈ (0, 1)`, and `0 < γ_low`, then there exists `β < 1` such that
`malitskyTamOp A θ γ` is a `β`-contraction uniformly for all `γ ∈ Set.Icc γ_low γ_high`. -/
theorem contractingWith_malitskyTamOp_of_last_stronglyMonotone {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → H → Set H} {B : Fin (N - 1) → H → H}
    (hAB : ∀ i : Fin (N - 1), A ⟨i.1, by omega⟩ = ofFun (B i))
    (hB_mono : ∀ i : Fin (N - 1), IsMonotoneOperator (B i))
    {L : ℝ≥0} (hB_lip : ∀ i : Fin (N - 1), LipschitzWith L (B i))
    (hA_last : IsMaximalMonotone (A ⟨N - 1, by omega⟩))
    {μ : ℝ} (hμ : 0 < μ) (hA_strong : IsSetStronglyMonotone μ (A ⟨N - 1, by omega⟩))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {γ_low γ_high : ℝ} (hγ_low : 0 < γ_low) :
    ∃ β : ℝ≥0, β < 1 ∧
      ∀ γ ∈ Set.Icc γ_low γ_high, ContractingWith β (malitskyTamOp A θ γ) := by
  have hA := isMaximalMonotone_malitskyTamArgs hN hAB hB_mono hB_lip hA_last
  let m : ℝ := min (2 * θ * γ_low * μ) (θ * (1 - θ))
  let c : ℝ := m / (((N - 1 : ℕ) : ℝ) * (N : ℝ))
  have hm_pos : 0 < m := lt_min (mul_pos (mul_pos (mul_pos (by norm_num) hθ.1) hγ_low) hμ)
    (mul_pos hθ.1 (sub_pos.mpr hθ.2))
  have hN_pos : 0 < ((N - 1 : ℕ) : ℝ) * (N : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  refine contractingWith_malitskyTamOp_of_dissip_lb hN hAB hB_mono hB_lip hθ
    (div_pos hm_pos hN_pos) hγ_low fun γ hγ x y ↦ ?_
  have hγ_pos : 0 < γ := hγ_low.trans_le hγ.1
  let dz : Fin N → H := fun j ↦ malitskyTamZ A γ x j - malitskyTamZ A γ y j
  let dp : Fin N → H := fun j ↦ malitskyTamResInput A γ x j - malitskyTamResInput A γ y j
  have hlast_strong : γ_low * μ * ‖dz ⟨N - 1, by omega⟩‖ ^ 2 ≤
      ⟪dp ⟨N - 1, by omega⟩ - dz ⟨N - 1, by omega⟩, dz ⟨N - 1, by omega⟩⟫_ℝ := by
    have hx := hA_last.sub_resolvent_mem hγ_pos (malitskyTamResInput A γ x ⟨N - 1, by omega⟩)
    have hy := hA_last.sub_resolvent_mem hγ_pos (malitskyTamResInput A γ y ⟨N - 1, by omega⟩)
    rw [← malitskyTamZ_eq_resolvent hN A γ x ⟨N - 1, by omega⟩] at hx
    rw [← malitskyTamZ_eq_resolvent hN A γ y ⟨N - 1, by omega⟩] at hy
    have hs := hA_strong hx hy
    have hdiff : (malitskyTamResInput A γ x ⟨N - 1, by omega⟩ -
          malitskyTamZ A γ x ⟨N - 1, by omega⟩) -
        (malitskyTamResInput A γ y ⟨N - 1, by omega⟩ -
          malitskyTamZ A γ y ⟨N - 1, by omega⟩) = dp ⟨N - 1, by omega⟩ - dz ⟨N - 1, by omega⟩ := by
      dsimp only [dp, dz]; abel
    rw [← smul_sub, hdiff, real_inner_smul_right, real_inner_comm] at hs
    have hmul := mul_le_mul_of_nonneg_left hs hγ_pos.le
    rw [mul_inv_cancel_left₀ hγ_pos.ne', ← mul_assoc] at hmul
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ.1 hμ.le)
      (sq_nonneg _)).trans hmul
  have hsum_j : γ_low * μ * ‖dz ⟨N - 1, by omega⟩‖ ^ 2 ≤ ∑ j : Fin N, ⟪dp j - dz j, dz j⟫_ℝ := by
    rw [sum_fin_eq_sum_init_add_last hN (fun j ↦ ⟪dp j - dz j, dz j⟫_ℝ)]
    have hnn : 0 ≤ ∑ i : Fin (N - 1), ⟪dp ⟨i.1, by omega⟩ - dz ⟨i.1, by omega⟩,
        dz ⟨i.1, by omega⟩⟫_ℝ :=
      Finset.sum_nonneg fun i _ ↦
        inner_malitskyTamResInput_sub_nonneg hN hA hγ_pos x y ⟨i.1, by omega⟩
    linarith
  have h1 : m * (‖dz ⟨N - 1, by omega⟩‖ ^ 2 +
        ∑ i : Fin (N - 1), ‖dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩‖ ^ 2) ≤
      2 * θ * (γ_low * μ * ‖dz ⟨N - 1, by omega⟩‖ ^ 2) +
        θ * (1 - θ) * ∑ i : Fin (N - 1),
          ‖dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩‖ ^ 2 := by
    have hm1 : m ≤ 2 * θ * γ_low * μ := min_le_left _ _
    have hm2 : m ≤ θ * (1 - θ) := min_le_right _ _
    nlinarith [sq_nonneg ‖dz ⟨N - 1, by omega⟩‖,
      Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (N - 1)))) fun i _ ↦
        sq_nonneg ‖dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩‖]
  have h2 := mul_le_mul_of_nonneg_left hsum_j (by linarith [hθ.1] : 0 ≤ 2 * θ)
  have h3 : c * ∑ i : Fin (N - 1), ‖dz ⟨i.1, by omega⟩‖ ^ 2 ≤
      m * (‖dz ⟨N - 1, by omega⟩‖ ^ 2 +
        ∑ i : Fin (N - 1), ‖dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩‖ ^ 2) := by
    rw [show c = m / (((N - 1 : ℕ) : ℝ) * (N : ℝ)) from rfl, div_mul_eq_mul_div,
      div_le_iff₀ hN_pos, mul_comm (m * _)]
    calc m * ∑ i : Fin (N - 1), ‖dz ⟨i.1, by omega⟩‖ ^ 2
        ≤ m * (((N - 1 : ℕ) : ℝ) * (N : ℝ) * (‖dz ⟨N - 1, by omega⟩‖ ^ 2 +
            ∑ k : Fin (N - 1), ‖dz ⟨k.1 + 1, by omega⟩ - dz ⟨k.1, by omega⟩‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_dz_sq_le_chain hN dz) hm_pos.le
      _ = ((N - 1 : ℕ) : ℝ) * (N : ℝ) * (m * (‖dz ⟨N - 1, by omega⟩‖ ^ 2 +
            ∑ k : Fin (N - 1), ‖dz ⟨k.1 + 1, by omega⟩ - dz ⟨k.1, by omega⟩‖ ^ 2)) := by ring
  change c * ∑ i : Fin (N - 1), ‖dz ⟨i.1, by omega⟩‖ ^ 2 ≤
    2 * θ * ∑ j : Fin N, ⟪dp j - dz j, dz j⟫_ℝ +
      θ * (1 - θ) * ∑ i : Fin (N - 1), ‖dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩‖ ^ 2
  linarith

/-- **Uniform contraction of Malitsky–Tam (case (b))**: if `2 ≤ N`, `A 0..N-2` are single-valued
`μ`-strongly monotone and `L`-Lipschitz (`ofFun (B i)`), `A ⟨N - 1, _⟩` is maximally monotone,
`0 < μ`, `θ ∈ (0, 1)`, and `0 < γ_low`, then there exists `β < 1` such that `malitskyTamOp A θ γ`
is a `β`-contraction uniformly for all `γ ∈ Set.Icc γ_low γ_high`. -/
theorem contractingWith_malitskyTamOp_of_init_stronglyMonotone {N : ℕ} (hN : 2 ≤ N)
    {A : Fin N → H → Set H} {B : Fin (N - 1) → H → H}
    (hAB : ∀ i : Fin (N - 1), A ⟨i.1, by omega⟩ = ofFun (B i))
    {μ : ℝ} (hμ : 0 < μ)
    (hB_strong : ∀ i : Fin (N - 1), IsStronglyMonotoneOperator μ (B i))
    {L : ℝ≥0} (hB_lip : ∀ i : Fin (N - 1), LipschitzWith L (B i))
    (hA_last : IsMaximalMonotone (A ⟨N - 1, by omega⟩))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {γ_low γ_high : ℝ} (hγ_low : 0 < γ_low) :
    ∃ β : ℝ≥0, β < 1 ∧
      ∀ γ ∈ Set.Icc γ_low γ_high, ContractingWith β (malitskyTamOp A θ γ) := by
  have hB_mono : ∀ i : Fin (N - 1), IsMonotoneOperator (B i) := fun i ↦
    (hB_strong i).isMonotoneOperator hμ.le
  have hA := isMaximalMonotone_malitskyTamArgs hN hAB hB_mono hB_lip hA_last
  have hc_pos : 0 < 2 * θ * γ_low * μ :=
    mul_pos (mul_pos (mul_pos (by norm_num) hθ.1) hγ_low) hμ
  refine contractingWith_malitskyTamOp_of_dissip_lb hN hAB hB_mono hB_lip hθ hc_pos hγ_low
    fun γ hγ x y ↦ ?_
  have hγ_pos : 0 < γ := hγ_low.trans_le hγ.1
  let dz : Fin N → H := fun j ↦ malitskyTamZ A γ x j - malitskyTamZ A γ y j
  let dp : Fin N → H := fun j ↦ malitskyTamResInput A γ x j - malitskyTamResInput A γ y j
  have hinit_strong : ∀ i : Fin (N - 1),
      γ_low * μ * ‖dz ⟨i.1, by omega⟩‖ ^ 2 ≤
        ⟪dp ⟨i.1, by omega⟩ - dz ⟨i.1, by omega⟩, dz ⟨i.1, by omega⟩⟫_ℝ := fun i ↦ by
    have hx := (hA ⟨i.1, by omega⟩).sub_resolvent_mem hγ_pos
      (malitskyTamResInput A γ x ⟨i.1, by omega⟩)
    have hy := (hA ⟨i.1, by omega⟩).sub_resolvent_mem hγ_pos
      (malitskyTamResInput A γ y ⟨i.1, by omega⟩)
    rw [← malitskyTamZ_eq_resolvent hN A γ x ⟨i.1, by omega⟩, hAB i, mem_ofFun_iff] at hx
    rw [← malitskyTamZ_eq_resolvent hN A γ y ⟨i.1, by omega⟩, hAB i, mem_ofFun_iff] at hy
    have hsub : dp ⟨i.1, by omega⟩ - dz ⟨i.1, by omega⟩ =
        γ • (B i (malitskyTamZ A γ x ⟨i.1, by omega⟩) -
          B i (malitskyTamZ A γ y ⟨i.1, by omega⟩)) := by
      have h1 : malitskyTamResInput A γ x ⟨i.1, by omega⟩ - malitskyTamZ A γ x ⟨i.1, by omega⟩ =
          γ • B i (malitskyTamZ A γ x ⟨i.1, by omega⟩) := by
        rw [← hx, smul_inv_smul₀ hγ_pos.ne']
      have h2 : malitskyTamResInput A γ y ⟨i.1, by omega⟩ - malitskyTamZ A γ y ⟨i.1, by omega⟩ =
          γ • B i (malitskyTamZ A γ y ⟨i.1, by omega⟩) := by
        rw [← hy, smul_inv_smul₀ hγ_pos.ne']
      calc dp ⟨i.1, by omega⟩ - dz ⟨i.1, by omega⟩
          = (malitskyTamResInput A γ x ⟨i.1, by omega⟩ - malitskyTamZ A γ x ⟨i.1, by omega⟩) -
              (malitskyTamResInput A γ y ⟨i.1, by omega⟩ - malitskyTamZ A γ y ⟨i.1, by omega⟩) := by
            dsimp only [dp, dz]; abel
        _ = γ • (B i (malitskyTamZ A γ x ⟨i.1, by omega⟩) -
              B i (malitskyTamZ A γ y ⟨i.1, by omega⟩)) := by rw [h1, h2, smul_sub]
    rw [hsub, real_inner_smul_left]
    have hmul := mul_le_mul_of_nonneg_left
      ((hB_strong i) (malitskyTamZ A γ x ⟨i.1, by omega⟩) (malitskyTamZ A γ y ⟨i.1, by omega⟩))
      hγ_pos.le
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ.1 hμ.le)
      (sq_nonneg _)).trans (by linarith [hmul])
  have hsum_j : γ_low * μ * ∑ i : Fin (N - 1), ‖dz ⟨i.1, by omega⟩‖ ^ 2 ≤
      ∑ j : Fin N, ⟪dp j - dz j, dz j⟫_ℝ := by
    rw [sum_fin_eq_sum_init_add_last hN (fun j ↦ ⟪dp j - dz j, dz j⟫_ℝ), Finset.mul_sum]
    have hlast_nn := inner_malitskyTamResInput_sub_nonneg hN hA hγ_pos x y ⟨N - 1, by omega⟩
    have hsum_le : ∑ i : Fin (N - 1), γ_low * μ * ‖dz ⟨i.1, by omega⟩‖ ^ 2 ≤
        ∑ i : Fin (N - 1), ⟪dp ⟨i.1, by omega⟩ - dz ⟨i.1, by omega⟩, dz ⟨i.1, by omega⟩⟫_ℝ :=
      Finset.sum_le_sum fun i _ ↦ hinit_strong i
    linarith
  have hmid : 0 ≤ θ * (1 - θ) * ∑ i : Fin (N - 1),
      ‖dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩‖ ^ 2 :=
    mul_nonneg (mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2.le))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  calc (2 * θ * γ_low * μ) * ∑ i : Fin (N - 1), ‖dz ⟨i.1, by omega⟩‖ ^ 2
      = 2 * θ * (γ_low * μ * ∑ i : Fin (N - 1), ‖dz ⟨i.1, by omega⟩‖ ^ 2) := by ring
    _ ≤ 2 * θ * ∑ j : Fin N, ⟪dp j - dz j, dz j⟫_ℝ :=
        mul_le_mul_of_nonneg_left hsum_j (by linarith [hθ.1])
    _ ≤ 2 * θ * ∑ j : Fin N, ⟪dp j - dz j, dz j⟫_ℝ +
          θ * (1 - θ) * ∑ i : Fin (N - 1), ‖dz ⟨i.1 + 1, by omega⟩ - dz ⟨i.1, by omega⟩‖ ^ 2 :=
        le_add_of_nonneg_right hmid

end UniformContraction

section Witnesses

private lemma not_contractingWith_id_piLp {E : Type*} [NormedAddCommGroup E] [Nontrivial E] :
    ∀ β : ℝ≥0, ¬ ContractingWith β (id : PiLp 2 (fun _ : Fin 1 ↦ E) → _) := by
  intro β hβ
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x : PiLp 2 (fun _ : Fin 1 ↦ E) := WithLp.toLp 2 fun _ ↦ v
  have hx_ne : x ≠ 0 := fun h0 ↦
    hv (by simpa [x] using congrArg (fun w : PiLp 2 (fun _ : Fin 1 ↦ E) ↦ w ⟨0, by omega⟩) h0)
  have hd := hβ.2.dist_le_mul x 0
  rw [id_eq, id_eq, dist_zero_right] at hd
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  nlinarith [show (β : ℝ) < 1 from hβ.1]

/-- Positive non-vacuity witness: on any nontrivial real Hilbert space `H` with `N = 2`,
`A _ = ofFun id`, `θ = 1 / 2`, and `0 < γ_low`, `malitskyTamOp A (1 / 2) 1` is
`(1 / 2)`-averaged, distinct from `0` and `id`, and `(malitskyTamOp A (1 / 2) γ)` is uniformly
contractive on `Set.Icc γ_low γ_high`. -/
private theorem exists_nontrivial_malitskyTamOp_witness (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {γ_low γ_high : ℝ} (hγ_low : 0 < γ_low) :
    let A : Fin 2 → H → Set H := fun _ ↦ ofFun id
    (∀ j, IsMaximalMonotone (A j)) ∧
      IsAveraged (1 / 2 : ℝ) (malitskyTamOp A (1 / 2) 1) ∧
      malitskyTamOp A (1 / 2) 1 ≠ 0 ∧ malitskyTamOp A (1 / 2) 1 ≠ id ∧
      ∃ β : ℝ≥0, β < 1 ∧ ∀ γ ∈ Set.Icc γ_low γ_high,
        ContractingWith β (malitskyTamOp A (1 / 2) γ) := by
  intro A
  have hA : ∀ j : Fin 2, IsMaximalMonotone (A j) := fun _ ↦ isMaximalMonotone_ofFun_id
  have havg : IsAveraged (1 / 2 : ℝ) (malitskyTamOp A (1 / 2) 1) :=
    isAveraged_malitskyTamOp (le_refl 2) hA ⟨by norm_num, by norm_num⟩ zero_lt_one
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let x : PiLp 2 (fun _ : Fin 1 ↦ H) := WithLp.toLp 2 fun _ ↦ v
  have hx0 : malitskyTamOp A (1 / 2) 1 x ⟨0, by omega⟩ = (3 / 4 : ℝ) • v := by
    have hz0 : malitskyTamZ A 1 x ⟨0, by omega⟩ = (1 / 2 : ℝ) • v := by
      rw [malitskyTamZ_zero (le_refl 2), show A ⟨0, by omega⟩ = ofFun id from rfl,
        resolvent_ofFun_id (by norm_num)]
      norm_num [x]
    have hz1 : malitskyTamZ A 1 x ⟨1, by omega⟩ = 0 := by
      rw [malitskyTamZ_last (le_refl 2) A 1 x rfl, hz0,
        show A ⟨1, by omega⟩ = ofFun id from rfl, resolvent_ofFun_id (by norm_num)]
      simp [x]; module
    rw [malitskyTamOp_apply, hz0, hz1]
    change v + (1 / 2 : ℝ) • (0 - (1 / 2 : ℝ) • v) = (3 / 4 : ℝ) • v; module
  have hne0 : malitskyTamOp A (1 / 2) 1 ≠ 0 := fun h0 ↦ by
    have h := congrArg
      (fun f : PiLp 2 (fun _ : Fin 1 ↦ H) → PiLp 2 (fun _ : Fin 1 ↦ H) ↦ f x ⟨0, by omega⟩) h0
    rw [hx0, Pi.zero_apply, PiLp.zero_apply] at h
    exact hv ((smul_eq_zero.mp h).resolve_left (by norm_num))
  have hne_id : malitskyTamOp A (1 / 2) 1 ≠ id := fun hid ↦ by
    have h := congrArg
      (fun f : PiLp 2 (fun _ : Fin 1 ↦ H) → PiLp 2 (fun _ : Fin 1 ↦ H) ↦ f x ⟨0, by omega⟩) hid
    rw [hx0, id_eq] at h
    have hsub : ((3 / 4 : ℝ) - 1) • v = 0 := by rw [sub_smul, one_smul, h, sub_self]
    exact hv ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
  have hcontr := contractingWith_malitskyTamOp_of_last_stronglyMonotone (le_refl 2)
    (A := A) (B := fun _ ↦ id) (fun _ ↦ rfl) (fun _ _ _ ↦ by simp)
    (L := 1) (fun _ ↦ LipschitzWith.id) (hA (⟨1, by omega⟩ : Fin 2)) zero_lt_one
    isSetStronglyMonotone_ofFun_id (θ := 1 / 2) ⟨by norm_num, by norm_num⟩
    hγ_low (γ_high := γ_high)
  exact ⟨hA, havg, hne0, hne_id, hcontr⟩

/-- Sharpness witness for `0 < θ`: when `θ = 0`, even for `A _ = ofFun id` (`N = 2`),
`malitskyTamOp A 0 γ = id`, which fails `ContractingWith β` for every `β : ℝ≥0`. -/
theorem exists_nontrivial_malitskyTamOp_not_contracting_theta_zero (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] (γ : ℝ) :
    let A : Fin 2 → H → Set H := fun _ ↦ ofFun id
    malitskyTamOp A 0 γ = id ∧
      ∀ β : ℝ≥0, ¬ ContractingWith β (malitskyTamOp A 0 γ) := by
  intro A
  have hid : malitskyTamOp A 0 γ = id := by ext x i; simp [malitskyTamOp_apply]
  exact ⟨hid, fun β hβ ↦ not_contractingWith_id_piLp β (hid ▸ hβ)⟩

/-- Sharpness witness for `0 < μ`: when `A _ = ofFun 0` (`μ = 0`, `N = 2`),
`malitskyTamOp A θ γ = id` for all `θ, γ > 0`, so `Function.fixedPoints = Set.univ` and it fails
`ContractingWith β` for every `β : ℝ≥0`. -/
theorem exists_nontrivial_malitskyTamOp_not_contracting_zero (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    (θ : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    let A : Fin 2 → H → Set H := fun _ ↦ ofFun 0
    (∀ j, IsMaximalMonotone (A j)) ∧
      malitskyTamOp A θ γ = id ∧ Function.fixedPoints (malitskyTamOp A θ γ) = Set.univ ∧
      ∀ β : ℝ≥0, ¬ ContractingWith β (malitskyTamOp A θ γ) := by
  intro A
  have hA : ∀ j : Fin 2, IsMaximalMonotone (A j) := fun _ ↦ isMaximalMonotone_zero
  have hid : malitskyTamOp A θ γ = id := by
    ext x i
    have hz0 : malitskyTamZ A γ x ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by
      rw [malitskyTamZ_zero (le_refl 2)]
      exact ((hA ⟨0, by omega⟩).eq_resolvent_iff hγ).mpr ⟨0, rfl, by simp⟩ |>.symm
    have hz1 : malitskyTamZ A γ x ⟨1, by omega⟩ = x ⟨0, by omega⟩ := by
      rw [malitskyTamZ_last (le_refl 2) A γ x rfl, hz0]
      exact ((hA ⟨1, by omega⟩).eq_resolvent_iff hγ).mpr ⟨0, rfl, by simp⟩ |>.symm
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hi0, malitskyTamOp_apply, hz0, hz1, sub_self, smul_zero, add_zero, id_eq]
  exact ⟨hA, hid, by rw [hid]; ext x; simp, fun β hβ ↦ not_contractingWith_id_piLp β (hid ▸ hβ)⟩

end Witnesses

end PaperLib.MonotoneOperator
