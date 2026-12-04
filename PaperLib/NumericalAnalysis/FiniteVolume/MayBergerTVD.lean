module

public import PaperLib.NumericalAnalysis.FiniteVolume.MayBergerStep
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotonicity and Total-Variation Stability of Flux-Bounded Advection

Small-cell-independent monotonicity, antitonicity, and total-variation-diminishing (TVD) stability
for the May–Berger mixed explicit-implicit first-order upwind advection solver on
`singleSmallCellWidth`, together with tiny-cell realizations and sharp Courant–Friedrichs–Lewy
counterexamples under standard Lean axioms (S. May and M. J. Berger, *J. Sci. Comput.* 71 (2017),
919–943):

1. **Monotonicity and antitonicity preservation** (`\label{thm:fv-mbtvd-monotonicity}`):
   nonnegative forward-difference operator representation of `mayBergerAdvectionStep` at `0 ≤ c`,
   index-reflection duality at `c < 0`, and single-step and `n`-step preservation of `Monotone`
   and `Antitone` profiles for all `α > 0` up to the background Courant bound `dt * |c| ≤ h`.
2. **Total-variation-diminishing stability independent of `α > 0`** (`\label{thm:fv-mbtvd-tvd}`):
   exact zero-sum perturbation identity across `[k - 2, k + 1]` relative to explicit background
   upwind differences, reflection invariance of `HasBoundedDiscreteTV` and
   `discreteTotalVariation`, and single-step and `n`-step TVD bounds
   `discreteTotalVariation (mayBergerAdvectionStep c dt h α k u) ≤ discreteTotalVariation u`.
3. **Tiny-cell realization and sharpness of the background Courant bound**
   (`\label{thm:fv-mbtvd-sharpness}`): concrete `α = 10⁻⁷` monotone TVD realization at
   `dt * |c| = h / 2` (`mayBergerAdvectionStep_smallCell_tvd_monotone_witness`), and explicit
   monotone bounded-variation initial data violating both monotonicity and the TVD inequality
   whenever `h < dt * |c|` (`exists_cfl_exceeded_nonmonotone_tv_increase`,
   `not_monotone_mayBergerAdvectionStep_of_cfl_exceeded`,
   `not_tvd_mayBergerAdvectionStep_of_cfl_exceeded`).

## Main declarations

- `NumericalAnalysis.FiniteVolume`: `monotone_mayBergerAdvectionStep`,
  `antitone_mayBergerAdvectionStep`, `monotone_iterate_mayBergerAdvectionStep`,
  `antitone_iterate_mayBergerAdvectionStep`, `hasBoundedDiscreteTV_mayBergerAdvectionStep`,
  `discreteTotalVariation_mayBergerAdvectionStep_le`,
  `hasBoundedDiscreteTV_iterate_mayBergerAdvectionStep`,
  `discreteTotalVariation_iterate_mayBergerAdvectionStep_le`,
  `mayBergerAdvectionStep_smallCell_tvd_monotone_witness`,
  `exists_cfl_exceeded_nonmonotone_tv_increase`,
  `not_monotone_mayBergerAdvectionStep_of_cfl_exceeded`,
  `not_tvd_mayBergerAdvectionStep_of_cfl_exceeded`.
-/

public section

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. Monotonicity and Antitonicity Preservation -/

section Monotonicity

private lemma cfl_courant_bounds {c dt h : ℝ} (hc : 0 ≤ c) (hh : 0 < h) (hdt : 0 ≤ dt)
    (hcfl : dt * |c| ≤ h) : 0 ≤ c * dt / h ∧ c * dt / h ≤ 1 :=
  ⟨div_nonneg (mul_nonneg hc hdt) hh.le,
    (div_le_one hh).mpr (by rwa [mul_comm c dt, ← abs_of_nonneg hc])⟩

private noncomputable def mbDiffExpr (ν α : ℝ) (k : ℤ) (d : ℤ → ℝ) (j : ℤ) : ℝ :=
  if j = k - 2 then
    (1 / (1 + ν)) * d (k - 2) + ν * d (k - 3)
  else if j = k - 1 then
    (α / (α + ν)) * d (k - 1) + (α * ν / ((α + ν) * (1 + ν))) * d (k - 2)
  else if j = k then
    (1 - ν) * d k + ((1 - ν) * ν / (α + ν)) * d (k - 1) +
      ((1 - ν) * ν ^ 2 / ((α + ν) * (1 + ν))) * d (k - 2)
  else if j = k + 1 then
    (1 - ν) * d (k + 1) + ν * d k + (ν ^ 2 / (α + ν)) * d (k - 1) +
      (ν ^ 3 / ((α + ν) * (1 + ν))) * d (k - 2)
  else (1 - ν) * d j + ν * d (j - 1)

private lemma mbDiffExpr_def (ν α : ℝ) (k : ℤ) (d : ℤ → ℝ) (j : ℤ) :
    mbDiffExpr ν α k d j =
      if j = k - 2 then
        (1 / (1 + ν)) * d (k - 2) + ν * d (k - 3)
      else if j = k - 1 then
        (α / (α + ν)) * d (k - 1) + (α * ν / ((α + ν) * (1 + ν))) * d (k - 2)
      else if j = k then
        (1 - ν) * d k + ((1 - ν) * ν / (α + ν)) * d (k - 1) +
          ((1 - ν) * ν ^ 2 / ((α + ν) * (1 + ν))) * d (k - 2)
      else if j = k + 1 then
        (1 - ν) * d (k + 1) + ν * d k + (ν ^ 2 / (α + ν)) * d (k - 1) +
          (ν ^ 3 / ((α + ν) * (1 + ν))) * d (k - 2)
      else (1 - ν) * d j + ν * d (j - 1) := rfl

private lemma mbDiffExpr_at_sub_two (ν α : ℝ) (k : ℤ) (d : ℤ → ℝ) :
    mbDiffExpr ν α k d (k - 2) = (1 / (1 + ν)) * d (k - 2) + ν * d (k - 3) := by
  rw [mbDiffExpr_def]; simp only [↓reduceIte]

private lemma mbDiffExpr_at_sub_one (ν α : ℝ) (k : ℤ) (d : ℤ → ℝ) :
    mbDiffExpr ν α k d (k - 1) =
      (α / (α + ν)) * d (k - 1) + (α * ν / ((α + ν) * (1 + ν))) * d (k - 2) := by
  rw [mbDiffExpr_def]; simp only [show k - 1 ≠ k - 2 by omega, ↓reduceIte]

private lemma mbDiffExpr_at_center (ν α : ℝ) (k : ℤ) (d : ℤ → ℝ) :
    mbDiffExpr ν α k d k =
      (1 - ν) * d k + ((1 - ν) * ν / (α + ν)) * d (k - 1) +
        ((1 - ν) * ν ^ 2 / ((α + ν) * (1 + ν))) * d (k - 2) := by
  rw [mbDiffExpr_def]; simp only [show k ≠ k - 2 by omega, show k ≠ k - 1 by omega, ↓reduceIte]

private lemma mbDiffExpr_at_succ (ν α : ℝ) (k : ℤ) (d : ℤ → ℝ) :
    mbDiffExpr ν α k d (k + 1) =
      (1 - ν) * d (k + 1) + ν * d k + (ν ^ 2 / (α + ν)) * d (k - 1) +
        (ν ^ 3 / ((α + ν) * (1 + ν))) * d (k - 2) := by
  rw [mbDiffExpr_def]
  simp only [show k + 1 ≠ k - 2 by omega, show k + 1 ≠ k - 1 by omega,
    show k + 1 ≠ k by omega, ↓reduceIte]

private lemma mbDiffExpr_at_outer (ν α : ℝ) {k j : ℤ} (hj : j ≤ k - 3 ∨ k + 2 ≤ j) (d : ℤ → ℝ) :
    mbDiffExpr ν α k d j = (1 - ν) * d j + ν * d (j - 1) := by
  rw [mbDiffExpr_def]
  simp only [show j ≠ k - 2 by omega, show j ≠ k - 1 by omega,
    show j ≠ k by omega, show j ≠ k + 1 by omega, ↓reduceIte]

private lemma mbDiffExpr_neg (ν α : ℝ) (k : ℤ) (d : ℤ → ℝ) (j : ℤ) :
    mbDiffExpr ν α k (fun m ↦ -d m) j = -mbDiffExpr ν α k d j := by
  rw [mbDiffExpr_def, mbDiffExpr_def]; split_ifs <;> ring

private lemma mbDiffExpr_nonneg {ν α : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hα : 0 < α) (k : ℤ)
    {d : ℤ → ℝ} (hd : ∀ m : ℤ, 0 ≤ d m) (j : ℤ) : 0 ≤ mbDiffExpr ν α k d j := by
  have h1ν : 0 ≤ 1 - ν := sub_nonneg.mpr hν1
  have hk3 := hd (k - 3); have hk2 := hd (k - 2); have hk1 := hd (k - 1); have hk0 := hd k
  have hk4 := hd (k + 1); have hj0 := hd j; have hj1 := hd (j - 1)
  rw [mbDiffExpr_def]; split_ifs <;> positivity

private lemma abs_mbDiffExpr_le {ν α : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hα : 0 < α) (k : ℤ)
    (d : ℤ → ℝ) (j : ℤ) : |mbDiffExpr ν α k d j| ≤ mbDiffExpr ν α k (fun m ↦ |d m|) j := by
  have h1ν : 0 ≤ 1 - ν := sub_nonneg.mpr hν1
  have hc1 : 0 ≤ 1 / (1 + ν) := by positivity
  have hc2 : 0 ≤ α / (α + ν) := by positivity
  have hc3 : 0 ≤ α * ν / ((α + ν) * (1 + ν)) := by positivity
  have hc4 : 0 ≤ (1 - ν) * ν / (α + ν) := by positivity
  have hc5 : 0 ≤ (1 - ν) * ν ^ 2 / ((α + ν) * (1 + ν)) := by positivity
  have hc6 : 0 ≤ ν ^ 2 / (α + ν) := by positivity
  have hc7 : 0 ≤ ν ^ 3 / ((α + ν) * (1 + ν)) := by positivity
  rw [mbDiffExpr_def, mbDiffExpr_def]; split_ifs
  · exact (abs_add_le _ _).trans_eq (by simp only [abs_mul, abs_of_nonneg hc1, abs_of_nonneg hν0])
  · exact (abs_add_le _ _).trans_eq (by simp only [abs_mul, abs_of_nonneg hc2, abs_of_nonneg hc3])
  · refine (abs_add_le _ _).trans ?_
    calc |(1 - ν) * d k + (1 - ν) * ν / (α + ν) * d (k - 1)| +
          |(1 - ν) * ν ^ 2 / ((α + ν) * (1 + ν)) * d (k - 2)|
        ≤ (|(1 - ν) * d k| + |(1 - ν) * ν / (α + ν) * d (k - 1)|) +
            |(1 - ν) * ν ^ 2 / ((α + ν) * (1 + ν)) * d (k - 2)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = (1 - ν) * |d k| + (1 - ν) * ν / (α + ν) * |d (k - 1)| +
            (1 - ν) * ν ^ 2 / ((α + ν) * (1 + ν)) * |d (k - 2)| := by
          simp only [abs_mul, abs_of_nonneg h1ν, abs_of_nonneg hc4, abs_of_nonneg hc5]
  · refine (abs_add_le _ _).trans ?_
    calc |(1 - ν) * d (k + 1) + ν * d k + ν ^ 2 / (α + ν) * d (k - 1)| +
          |ν ^ 3 / ((α + ν) * (1 + ν)) * d (k - 2)|
        ≤ (|(1 - ν) * d (k + 1) + ν * d k| + |ν ^ 2 / (α + ν) * d (k - 1)|) +
            |ν ^ 3 / ((α + ν) * (1 + ν)) * d (k - 2)| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (|(1 - ν) * d (k + 1)| + |ν * d k| + |ν ^ 2 / (α + ν) * d (k - 1)|) +
            |ν ^ 3 / ((α + ν) * (1 + ν)) * d (k - 2)| :=
          add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ = (1 - ν) * |d (k + 1)| + ν * |d k| + ν ^ 2 / (α + ν) * |d (k - 1)| +
            ν ^ 3 / ((α + ν) * (1 + ν)) * |d (k - 2)| := by
          simp only [abs_mul, abs_of_nonneg h1ν, abs_of_nonneg hν0, abs_of_nonneg hc6,
            abs_of_nonneg hc7]
  · exact (abs_add_le _ _).trans_eq (by simp only [abs_mul, abs_of_nonneg h1ν, abs_of_nonneg hν0])

private lemma mayBergerAdvectionStep_diff_eq_of_nonneg {c dt h α : ℝ} (hc : 0 ≤ c) (hh : 0 < h)
    (hα : 0 < α) (hdt : 0 ≤ dt) (k : ℤ) (u : ℤ → ℝ) (j : ℤ) :
    mayBergerAdvectionStep c dt h α k u (j + 1) - mayBergerAdvectionStep c dt h α k u j =
      mbDiffExpr (c * dt / h) α k (fun m ↦ u (m + 1) - u m) j := by
  have hν : 0 ≤ c * dt / h := div_nonneg (mul_nonneg hc hdt) hh.le
  have hden1 : 1 + c * dt / h ≠ 0 := by positivity
  have hden2 : α + c * dt / h ≠ 0 := by positivity
  rcases (by omega : j = k - 2 ∨ j = k - 1 ∨ j = k ∨ j = k + 1 ∨ (j ≤ k - 3 ∨ k + 2 ≤ j)) with
    hj | hj | hj | hj | hj
  · rw [hj, mbDiffExpr_at_sub_two, show k - 2 + 1 = k - 1 by omega,
      mayBergerAdvectionStep_pred_of_nonneg hc,
      mayBergerAdvectionStep_outer_of_nonneg hc dt h α (by omega),
      show k - 3 + 1 = k - 2 by omega, show k - 2 - 1 = k - 3 by omega]
    field_simp [hh.ne']; ring
  · rw [hj, mbDiffExpr_at_sub_one, show k - 1 + 1 = k by omega,
      mayBergerAdvectionStep_center_of_nonneg hc, mayBergerAdvectionStep_pred_of_nonneg hc,
      show k - 2 + 1 = k - 1 by omega]
    field_simp [hh.ne', hα.ne']; ring
  · rw [hj, mbDiffExpr_at_center, mayBergerAdvectionStep_succ_of_nonneg hc,
      mayBergerAdvectionStep_center_of_nonneg hc, mayBergerAdvectionStep_pred_of_nonneg hc,
      show k - 1 + 1 = k by omega, show k - 2 + 1 = k - 1 by omega]
    field_simp [hh.ne', hα.ne']; ring
  · rw [hj, mbDiffExpr_at_succ, show k + 1 + 1 = k + 2 by omega,
      mayBergerAdvectionStep_outer_of_nonneg hc dt h α (by omega),
      mayBergerAdvectionStep_succ_of_nonneg hc, mayBergerAdvectionStep_center_of_nonneg hc,
      mayBergerAdvectionStep_pred_of_nonneg hc, show k - 1 + 1 = k by omega,
      show k - 2 + 1 = k - 1 by omega, show k + 2 - 1 = k + 1 by omega]
    field_simp [hh.ne', hα.ne']; ring
  · rw [mbDiffExpr_at_outer _ _ hj,
      mayBergerAdvectionStep_outer_of_nonneg hc dt h α (by omega),
      mayBergerAdvectionStep_outer_of_nonneg hc dt h α (by omega),
      show j + 1 - 1 = j by omega, show j - 1 + 1 = j by omega]; ring

private lemma monotone_of_forall_succ_le {f : ℤ → ℝ} (hf : ∀ j : ℤ, f j ≤ f (j + 1)) :
    Monotone f := by
  intro a b hab
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  clear hab; induction n with
  | zero => simp
  | succ n ih => exact ih.trans (by rw [Nat.cast_succ, ← add_assoc]; exact hf (a + n))

private lemma antitone_of_forall_succ_le {f : ℤ → ℝ} (hf : ∀ j : ℤ, f (j + 1) ≤ f j) :
    Antitone f := by
  intro a b hab
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  clear hab; induction n with
  | zero => simp
  | succ n ih => exact le_trans (by rw [Nat.cast_succ, ← add_assoc]; exact hf (a + n)) ih

private lemma monotone_mayBergerAdvectionStep_of_nonneg {c dt h α : ℝ} (hc : 0 ≤ c) (hh : 0 < h)
    (hα : 0 < α) (hdt : 0 ≤ dt) (hcfl : dt * |c| ≤ h) (k : ℤ) {u : ℤ → ℝ} (hu : Monotone u) :
    Monotone (mayBergerAdvectionStep c dt h α k u) := by
  obtain ⟨hν0, hν1⟩ := cfl_courant_bounds hc hh hdt hcfl
  refine monotone_of_forall_succ_le fun j ↦ ?_
  rw [← sub_nonneg, mayBergerAdvectionStep_diff_eq_of_nonneg hc hh hα hdt]
  exact mbDiffExpr_nonneg hν0 hν1 hα k (fun m ↦ sub_nonneg.mpr (hu (by omega))) j

private lemma antitone_mayBergerAdvectionStep_of_nonneg {c dt h α : ℝ} (hc : 0 ≤ c) (hh : 0 < h)
    (hα : 0 < α) (hdt : 0 ≤ dt) (hcfl : dt * |c| ≤ h) (k : ℤ) {u : ℤ → ℝ} (hu : Antitone u) :
    Antitone (mayBergerAdvectionStep c dt h α k u) := by
  obtain ⟨hν0, hν1⟩ := cfl_courant_bounds hc hh hdt hcfl
  refine antitone_of_forall_succ_le fun j ↦ ?_
  rw [← sub_nonneg, ← neg_sub, mayBergerAdvectionStep_diff_eq_of_nonneg hc hh hα hdt,
    ← mbDiffExpr_neg]
  exact mbDiffExpr_nonneg hν0 hν1 hα k
    (fun m ↦ by rw [neg_sub, sub_nonneg]; exact hu (by omega)) j

/-- Monotonicity preservation: under `h > 0`, `α > 0`, `dt ≥ 0`, and `dt * |c| ≤ h`,
`mayBergerAdvectionStep` preserves monotone nondecreasing profiles independently of `α > 0`. -/
theorem monotone_mayBergerAdvectionStep {c dt h α : ℝ} (hh : 0 < h) (hα : 0 < α)
    (hdt : 0 ≤ dt) (hcfl : dt * |c| ≤ h) (k : ℤ) {u : ℤ → ℝ} (hu : Monotone u) :
    Monotone (mayBergerAdvectionStep c dt h α k u) := by
  by_cases hc : 0 ≤ c
  · exact monotone_mayBergerAdvectionStep_of_nonneg hc hh hα hdt hcfl k hu
  · have hlt : c < 0 := not_le.mp hc
    have huRef : Antitone (fun m ↦ u (2 * k - m)) := fun a b hab ↦ hu (by omega)
    have hanti := antitone_mayBergerAdvectionStep_of_nonneg (neg_pos.mpr hlt).le hh hα hdt
      (by rwa [abs_neg]) k huRef
    intro a b hab
    rw [mayBergerAdvectionStep_of_neg hlt, mayBergerAdvectionStep_of_neg hlt]
    exact hanti (by omega)

/-- Antitonicity preservation: under `h > 0`, `α > 0`, `dt ≥ 0`, and `dt * |c| ≤ h`,
`mayBergerAdvectionStep` preserves monotone nonincreasing profiles independently of `α > 0`. -/
theorem antitone_mayBergerAdvectionStep {c dt h α : ℝ} (hh : 0 < h) (hα : 0 < α)
    (hdt : 0 ≤ dt) (hcfl : dt * |c| ≤ h) (k : ℤ) {u : ℤ → ℝ} (hu : Antitone u) :
    Antitone (mayBergerAdvectionStep c dt h α k u) := by
  by_cases hc : 0 ≤ c
  · exact antitone_mayBergerAdvectionStep_of_nonneg hc hh hα hdt hcfl k hu
  · have hlt : c < 0 := not_le.mp hc
    have huRef : Monotone (fun m ↦ u (2 * k - m)) := fun a b hab ↦ hu (by omega)
    have hmono := monotone_mayBergerAdvectionStep_of_nonneg (neg_pos.mpr hlt).le hh hα hdt
      (by rwa [abs_neg]) k huRef
    intro a b hab
    rw [mayBergerAdvectionStep_of_neg hlt, mayBergerAdvectionStep_of_neg hlt]
    exact hmono (by omega)

/-- Multi-step monotonicity preservation: for any `n : ℕ`, `n` iterates of
`mayBergerAdvectionStep` preserve monotone nondecreasing profiles under `dt * |c| ≤ h`
uniformly for all `α > 0`. -/
theorem monotone_iterate_mayBergerAdvectionStep {c dt h α : ℝ} (hh : 0 < h) (hα : 0 < α)
    (hdt : 0 ≤ dt) (hcfl : dt * |c| ≤ h) (k : ℤ) (n : ℕ) {u : ℤ → ℝ} (hu : Monotone u) :
    Monotone ((mayBergerAdvectionStep c dt h α k)^[n] u) := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [Function.iterate_succ_apply']; exact monotone_mayBergerAdvectionStep hh hα hdt hcfl k ih

/-- Multi-step antitonicity preservation: for any `n : ℕ`, `n` iterates of
`mayBergerAdvectionStep` preserve monotone nonincreasing profiles under `dt * |c| ≤ h`
uniformly for all `α > 0`. -/
theorem antitone_iterate_mayBergerAdvectionStep {c dt h α : ℝ} (hh : 0 < h) (hα : 0 < α)
    (hdt : 0 ≤ dt) (hcfl : dt * |c| ≤ h) (k : ℤ) (n : ℕ) {u : ℤ → ℝ} (hu : Antitone u) :
    Antitone ((mayBergerAdvectionStep c dt h α k)^[n] u) := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [Function.iterate_succ_apply']; exact antitone_mayBergerAdvectionStep hh hα hdt hcfl k ih

end Monotonicity

/-! ### 2. Total Variation Diminishing Independent of `α > 0` -/

section TVD

private lemma mbDiffExpr_sub_outer_outside {ν α : ℝ} {k j : ℤ}
    (hj : j ∉ Finset.Icc (k - 2) (k + 1)) (d : ℤ → ℝ) :
    mbDiffExpr ν α k d j - ((1 - ν) * d j + ν * d (j - 1)) = 0 := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
  rw [mbDiffExpr_at_outer _ _ (by omega), sub_self]

private lemma sum_Icc_mbDiffExpr_sub_outer {ν α : ℝ} (hν : 0 ≤ ν) (hα : 0 < α) (k : ℤ)
    (d : ℤ → ℝ) : ∑ j ∈ Finset.Icc (k - 2) (k + 1),
      (mbDiffExpr ν α k d j - ((1 - ν) * d j + ν * d (j - 1))) = 0 := by
  have hden1 : 1 + ν ≠ 0 := by positivity
  have hden2 : α + ν ≠ 0 := by positivity
  have hIcc : Finset.Icc (k - 2) (k + 1) = {k - 2, k - 1, k, k + 1} := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hIcc,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; omega), Finset.sum_singleton,
    mbDiffExpr_at_sub_two, mbDiffExpr_at_sub_one, mbDiffExpr_at_center, mbDiffExpr_at_succ,
    show k - 2 - 1 = k - 3 by omega, show k - 1 - 1 = k - 2 by omega,
    show k + 1 - 1 = k by omega]
  field_simp; ring

private lemma tvd_mayBergerAdvectionStep_of_nonneg {c dt h α : ℝ} (hc : 0 ≤ c) (hh : 0 < h)
    (hα : 0 < α) (hdt : 0 ≤ dt) (hcfl : dt * |c| ≤ h) (k : ℤ) {u : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u) :
    HasBoundedDiscreteTV (mayBergerAdvectionStep c dt h α k u) ∧
      discreteTotalVariation (mayBergerAdvectionStep c dt h α k u) ≤
        discreteTotalVariation u := by
  obtain ⟨hν0, hν1⟩ := cfl_courant_bounds hc hh hdt hcfl
  set ν : ℝ := c * dt / h
  set uMB : ℤ → ℝ := mayBergerAdvectionStep c dt h α k u
  set d : ℤ → ℝ := fun m ↦ |u (m + 1) - u m|
  set A : ℤ → ℝ := fun j ↦ (1 - ν) * d j + ν * d (j - 1)
  set B : ℤ → ℝ := fun j ↦ mbDiffExpr ν α k d j
  set C : ℤ → ℝ := fun j ↦ B j - A j
  have hd_sum : Summable d := hasBoundedDiscreteTV_iff.mp hu
  have h1_sum : Summable (fun j : ℤ ↦ (1 - ν) * d j) := hd_sum.mul_left (1 - ν)
  have h2_sum : Summable (fun j : ℤ ↦ ν * d (j - 1)) :=
    ((Equiv.subRight (1 : ℤ)).summable_iff.mpr hd_sum).mul_left ν
  have hA_sum : Summable A := h1_sum.add h2_sum
  have hC_zero : ∀ j ∉ Finset.Icc (k - 2) (k + 1), C j = 0 := fun j hj ↦
    mbDiffExpr_sub_outer_outside hj d
  have hC_sum : Summable C := summable_of_ne_finset_zero hC_zero
  have hC_tsum : (∑' j : ℤ, C j) = 0 := by
    rw [tsum_eq_sum hC_zero]; exact sum_Icc_mbDiffExpr_sub_outer hν0 hα k d
  have hB_eq : B = fun j ↦ A j + C j := funext fun j ↦ by dsimp only [C]; ring
  have hB_sum : Summable B := hB_eq ▸ hA_sum.add hC_sum
  have hpt : ∀ j : ℤ, |uMB (j + 1) - uMB j| ≤ B j := fun j ↦ by
    dsimp only [uMB, B, d]; rw [mayBergerAdvectionStep_diff_eq_of_nonneg hc hh hα hdt]
    exact abs_mbDiffExpr_le hν0 hν1 hα k (fun m ↦ u (m + 1) - u m) j
  have hMB_sum : Summable (fun j : ℤ ↦ |uMB (j + 1) - uMB j|) :=
    hB_sum.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt
  have hshift : (∑' j : ℤ, d (j - 1)) = ∑' j : ℤ, d j := (Equiv.subRight (1 : ℤ)).tsum_eq d
  refine ⟨hasBoundedDiscreteTV_iff.mpr hMB_sum, ?_⟩
  calc discreteTotalVariation uMB
      = ∑' j : ℤ, |uMB (j + 1) - uMB j| := discreteTotalVariation_def uMB
    _ ≤ ∑' j : ℤ, B j := Summable.tsum_le_tsum hpt hMB_sum hB_sum
    _ = ∑' j : ℤ, (A j + C j) := tsum_congr fun j ↦ by dsimp only [C]; ring
    _ = (∑' j : ℤ, A j) + ∑' j : ℤ, C j := Summable.tsum_add hA_sum hC_sum
    _ = ∑' j : ℤ, A j := by rw [hC_tsum, add_zero]
    _ = (∑' j : ℤ, (1 - ν) * d j) + ∑' j : ℤ, ν * d (j - 1) := Summable.tsum_add h1_sum h2_sum
    _ = (1 - ν) * (∑' j : ℤ, d j) + ν * ∑' j : ℤ, d (j - 1) := by
        rw [tsum_mul_left, tsum_mul_left]
    _ = (1 - ν) * (∑' j : ℤ, d j) + ν * ∑' j : ℤ, d j := by rw [hshift]
    _ = ∑' j : ℤ, d j := by ring
    _ = discreteTotalVariation u := (discreteTotalVariation_def u).symm

private def reflectTVEquiv (k : ℤ) : ℤ ≃ ℤ where
  toFun j := 2 * k - j - 1
  invFun j := 2 * k - j - 1
  left_inv j := by dsimp only; omega
  right_inv j := by dsimp only; omega

private lemma reflectTVEquiv_apply (k j : ℤ) : reflectTVEquiv k j = 2 * k - j - 1 := rfl

private lemma abs_diff_reflect_eq (k : ℤ) (w : ℤ → ℝ) (j : ℤ) :
    |w (2 * k - (reflectTVEquiv k j + 1)) - w (2 * k - reflectTVEquiv k j)| =
      |w (j + 1) - w j| := by
  rw [reflectTVEquiv_apply, show 2 * k - (2 * k - j - 1 + 1) = j by omega,
    show 2 * k - (2 * k - j - 1) = j + 1 by omega, abs_sub_comm]

private lemma hasBoundedDiscreteTV_reflect_iff (k : ℤ) (w : ℤ → ℝ) :
    HasBoundedDiscreteTV (fun m ↦ w (2 * k - m)) ↔ HasBoundedDiscreteTV w := by
  rw [hasBoundedDiscreteTV_iff, hasBoundedDiscreteTV_iff, ← (reflectTVEquiv k).summable_iff]
  exact summable_congr fun j ↦ abs_diff_reflect_eq k w j

private lemma discreteTotalVariation_reflect (k : ℤ) (w : ℤ → ℝ) :
    discreteTotalVariation (fun m ↦ w (2 * k - m)) = discreteTotalVariation w := by
  rw [discreteTotalVariation_def, discreteTotalVariation_def, ← (reflectTVEquiv k).tsum_eq]
  exact tsum_congr fun j ↦ abs_diff_reflect_eq k w j

/-- Bounded discrete total variation preservation: under `h > 0`, `α > 0`, `dt ≥ 0`, and
`dt * |c| ≤ h`, `mayBergerAdvectionStep` preserves `HasBoundedDiscreteTV` independently of
`α > 0`. -/
theorem hasBoundedDiscreteTV_mayBergerAdvectionStep {c dt h α : ℝ} (hh : 0 < h) (hα : 0 < α)
    (hdt : 0 ≤ dt) (hcfl : dt * |c| ≤ h) (k : ℤ) {u : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u) :
    HasBoundedDiscreteTV (mayBergerAdvectionStep c dt h α k u) := by
  by_cases hc : 0 ≤ c
  · exact (tvd_mayBergerAdvectionStep_of_nonneg hc hh hα hdt hcfl k hu).1
  · have hlt : c < 0 := not_le.mp hc
    have hfun : mayBergerAdvectionStep c dt h α k u =
        fun j ↦ mayBergerAdvectionStep (-c) dt h α k (fun m ↦ u (2 * k - m)) (2 * k - j) :=
      funext fun j ↦ mayBergerAdvectionStep_of_neg hlt dt h α k u j
    rw [hfun, hasBoundedDiscreteTV_reflect_iff]
    exact (tvd_mayBergerAdvectionStep_of_nonneg (neg_pos.mpr hlt).le hh hα hdt
      (by rwa [abs_neg]) k ((hasBoundedDiscreteTV_reflect_iff k u).mpr hu)).1

/-- Total variation diminishing stability independent of `α > 0`: under `h > 0`, `α > 0`,
`dt ≥ 0`, and the background Courant bound `dt * |c| ≤ h`, `mayBergerAdvectionStep` does not
increase `discreteTotalVariation`. -/
theorem discreteTotalVariation_mayBergerAdvectionStep_le {c dt h α : ℝ} (hh : 0 < h)
    (hα : 0 < α) (hdt : 0 ≤ dt) (hcfl : dt * |c| ≤ h) (k : ℤ) {u : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u) :
    discreteTotalVariation (mayBergerAdvectionStep c dt h α k u) ≤ discreteTotalVariation u := by
  by_cases hc : 0 ≤ c
  · exact (tvd_mayBergerAdvectionStep_of_nonneg hc hh hα hdt hcfl k hu).2
  · have hlt : c < 0 := not_le.mp hc
    have hfun : mayBergerAdvectionStep c dt h α k u =
        fun j ↦ mayBergerAdvectionStep (-c) dt h α k (fun m ↦ u (2 * k - m)) (2 * k - j) :=
      funext fun j ↦ mayBergerAdvectionStep_of_neg hlt dt h α k u j
    rw [hfun, discreteTotalVariation_reflect]
    exact ((tvd_mayBergerAdvectionStep_of_nonneg (neg_pos.mpr hlt).le hh hα hdt
      (by rwa [abs_neg]) k ((hasBoundedDiscreteTV_reflect_iff k u).mpr hu)).2).trans_eq
      (discreteTotalVariation_reflect k u)

/-- Multi-step bounded discrete total variation preservation: for any `n : ℕ`, `n` iterates of
`mayBergerAdvectionStep` preserve `HasBoundedDiscreteTV` under `dt * |c| ≤ h` independently of
`α > 0`. -/
theorem hasBoundedDiscreteTV_iterate_mayBergerAdvectionStep {c dt h α : ℝ} (hh : 0 < h)
    (hα : 0 < α) (hdt : 0 ≤ dt) (hcfl : dt * |c| ≤ h) (k : ℤ) (n : ℕ) {u : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u) :
    HasBoundedDiscreteTV ((mayBergerAdvectionStep c dt h α k)^[n] u) := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hasBoundedDiscreteTV_mayBergerAdvectionStep hh hα hdt hcfl k ih

/-- Multi-step total-variation-diminishing bound: for any `n : ℕ`, `n` iterates of
`mayBergerAdvectionStep` satisfy `discreteTotalVariation (S^[n] u) ≤ discreteTotalVariation u`
under `dt * |c| ≤ h` uniformly for all `α > 0`. -/
theorem discreteTotalVariation_iterate_mayBergerAdvectionStep_le {c dt h α : ℝ} (hh : 0 < h)
    (hα : 0 < α) (hdt : 0 ≤ dt) (hcfl : dt * |c| ≤ h) (k : ℤ) (n : ℕ) {u : ℤ → ℝ}
    (hu : HasBoundedDiscreteTV u) :
    discreteTotalVariation ((mayBergerAdvectionStep c dt h α k)^[n] u) ≤
      discreteTotalVariation u := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (discreteTotalVariation_mayBergerAdvectionStep_le hh hα hdt hcfl k
      (hasBoundedDiscreteTV_iterate_mayBergerAdvectionStep hh hα hdt hcfl k n hu)).trans ih

end TVD

/-! ### 3. Small-Cell Realization and CFL-Sharpness Counterexamples -/

section Witnesses

/-- Extreme small-cell realization (`α = 10⁻⁷`, background Courant number `ν = 1/2`, five million
times larger than the explicit small-cell Courant limit): `mayBergerAdvectionStep` on the discrete
Heaviside step remains monotone, bounded-TV, and TVD (`TV ≤ 1`), while advancing strictly into
`0 < uMB 0 < 1`. -/
theorem mayBergerAdvectionStep_smallCell_tvd_monotone_witness :
    let u : ℤ → ℝ := fun j ↦ if 0 ≤ j then 1 else 0
    let uMB := mayBergerAdvectionStep 1 (1 / 2) 1 ((10 : ℝ) ^ (-7 : ℤ)) 0 u
    Monotone uMB ∧ HasBoundedDiscreteTV uMB ∧ discreteTotalVariation uMB ≤ 1 ∧
      0 < uMB 0 ∧ uMB 0 < 1 := by
  intro u uMB
  have hh : (0 : ℝ) < 1 := one_pos
  have hα : (0 : ℝ) < (10 : ℝ) ^ (-7 : ℤ) := by positivity
  have hdt : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hcfl : (1 / 2 : ℝ) * |(1 : ℝ)| ≤ 1 := by norm_num
  have hu_mono : Monotone u := fun a b hab ↦ by
    dsimp only [u]; split_ifs <;> first | exact le_rfl | exact zero_le_one | exfalso; omega
  have hval : uMB 0 = (10 : ℝ) ^ (-7 : ℤ) / ((10 : ℝ) ^ (-7 : ℤ) + 1 / 2) := by
    dsimp only [uMB]
    rw [mayBergerAdvectionStep_center_of_nonneg (by norm_num),
      mayBergerAdvectionStep_pred_of_nonneg (by norm_num)]; norm_num [u]
  refine ⟨monotone_mayBergerAdvectionStep hh hα hdt hcfl 0 hu_mono,
    hasBoundedDiscreteTV_mayBergerAdvectionStep hh hα hdt hcfl 0 hasBoundedDiscreteTV_unitStep,
    (discreteTotalVariation_mayBergerAdvectionStep_le hh hα hdt hcfl 0
      hasBoundedDiscreteTV_unitStep).trans_eq discreteTotalVariation_unitStep,
    ?_, ?_⟩ <;> rw [hval] <;> norm_num

private lemma mayBergerAdvectionStep_one_sub_of_nonneg {c dt h α : ℝ} (hc : 0 ≤ c) (hh : 0 < h)
    (hα : 0 < α) (hdt : 0 ≤ dt) (k : ℤ) (u : ℤ → ℝ) (j : ℤ) :
    mayBergerAdvectionStep c dt h α k (fun m ↦ 1 - u m) j =
      1 - mayBergerAdvectionStep c dt h α k u j := by
  have hν : 0 ≤ c * dt / h := div_nonneg (mul_nonneg hc hdt) hh.le
  have hden1 : 1 + c * dt / h ≠ 0 := by positivity
  have hden2 : α + c * dt / h ≠ 0 := by positivity
  have hpred : mayBergerAdvectionStep c dt h α k (fun m ↦ 1 - u m) (k - 1) =
      1 - mayBergerAdvectionStep c dt h α k u (k - 1) := by
    rw [mayBergerAdvectionStep_pred_of_nonneg hc, mayBergerAdvectionStep_pred_of_nonneg hc]
    field_simp; ring
  have hcenter : mayBergerAdvectionStep c dt h α k (fun m ↦ 1 - u m) k =
      1 - mayBergerAdvectionStep c dt h α k u k := by
    rw [mayBergerAdvectionStep_center_of_nonneg hc, mayBergerAdvectionStep_center_of_nonneg hc,
      hpred]; field_simp; ring
  rcases (by omega : j = k - 1 ∨ j = k ∨ j = k + 1 ∨ (j ≤ k - 2 ∨ k + 2 ≤ j)) with
    rfl | rfl | rfl | hj
  · exact hpred
  · exact hcenter
  · rw [mayBergerAdvectionStep_succ_of_nonneg hc, mayBergerAdvectionStep_succ_of_nonneg hc,
      hcenter]; ring
  · rw [mayBergerAdvectionStep_outer_of_nonneg hc dt h α hj,
      mayBergerAdvectionStep_outer_of_nonneg hc dt h α hj]; ring

private lemma hasBoundedDiscreteTV_one_sub_reflect (k : ℤ) (w : ℤ → ℝ)
    (hw : HasBoundedDiscreteTV w) : HasBoundedDiscreteTV (fun j ↦ 1 - w (2 * k - j)) := by
  have hw' : HasBoundedDiscreteTV (fun m ↦ w (2 * k - m)) :=
    (hasBoundedDiscreteTV_reflect_iff k w).mpr hw
  rw [hasBoundedDiscreteTV_iff] at hw' ⊢
  refine (summable_congr fun j ↦ ?_).mp hw'
  rw [show 1 - w (2 * k - (j + 1)) - (1 - w (2 * k - j)) =
    -(w (2 * k - (j + 1)) - w (2 * k - j)) by ring, abs_neg]

private lemma discreteTotalVariation_one_sub_reflect (k : ℤ) (w : ℤ → ℝ) :
    discreteTotalVariation (fun j ↦ 1 - w (2 * k - j)) = discreteTotalVariation w := by
  rw [discreteTotalVariation_def, ← discreteTotalVariation_reflect k w,
    discreteTotalVariation_def]
  refine tsum_congr fun j ↦ ?_
  rw [show 1 - w (2 * k - (j + 1)) - (1 - w (2 * k - j)) =
    -(w (2 * k - (j + 1)) - w (2 * k - j)) by ring, abs_neg]

private lemma exists_cfl_exceeded_of_pos {c dt h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (α : ℝ) (hcfl : h < dt * c) (k : ℤ) :
    ∃ u : ℤ → ℝ, Monotone u ∧ HasBoundedDiscreteTV u ∧
      ¬ Monotone (mayBergerAdvectionStep c dt h α k u) ∧
      discreteTotalVariation u <
        discreteTotalVariation (mayBergerAdvectionStep c dt h α k u) := by
  let u : ℤ → ℝ := fun j ↦ if k + 2 ≤ j then 1 else 0
  let uMB := mayBergerAdvectionStep c dt h α k u
  have hν1 : 1 < c * dt / h := (one_lt_div hh).mpr (by linarith)
  have hdt : 0 ≤ dt := by nlinarith
  have hu_mono : Monotone u := fun a b hab ↦ by
    dsimp only [u]; split_ifs <;> first | exact le_rfl | exact zero_le_one | exfalso; omega
  have hu_tv_supp : ∀ j : ℤ, j ≠ k + 1 → |u (j + 1) - u j| = 0 := fun j hj ↦ by
    by_cases h1 : k + 2 ≤ j + 1 <;> by_cases h2 : k + 2 ≤ j
    · simp [u, h1, h2]
    · exfalso; omega
    · exfalso; omega
    · simp [u, h1, h2]
  have hu_hasTV : HasBoundedDiscreteTV u := hasBoundedDiscreteTV_iff.mpr <|
    summable_of_ne_finset_zero (s := {(k + 1 : ℤ)}) fun j hj ↦
      hu_tv_supp j (Finset.notMem_singleton.mp hj)
  have hu_tv : discreteTotalVariation u = 1 := by
    rw [discreteTotalVariation_def, tsum_eq_single (k + 1)]
    · dsimp only [u]
      simp only [show k + 2 ≤ k + 1 + 1 by omega, show ¬ (k + 2 ≤ k + 1) by omega, ↓reduceIte]
      norm_num
    · exact hu_tv_supp
  have hpred : uMB (k - 1) = 0 := by
    dsimp only [uMB]; rw [mayBergerAdvectionStep_pred_of_nonneg hc.le]
    simp [u, show ¬ (k + 2 ≤ k - 1) by omega, show ¬ (k + 2 ≤ k - 2) by omega]
  have hcenter : uMB k = 0 := by
    dsimp only [uMB]; rw [mayBergerAdvectionStep_center_of_nonneg hc.le,
      show mayBergerAdvectionStep c dt h α k u (k - 1) = uMB (k - 1) from rfl, hpred]
    simp [u, show ¬ (k + 2 ≤ k) by omega]
  have hsucc : uMB (k + 1) = 0 := by
    dsimp only [uMB]; rw [mayBergerAdvectionStep_succ_of_nonneg hc.le,
      show mayBergerAdvectionStep c dt h α k u k = uMB k from rfl, hcenter]
    simp [u, show ¬ (k + 2 ≤ k + 1) by omega]
  have hk2 : uMB (k + 2) = 1 - c * dt / h := by
    dsimp only [uMB, u]; rw [mayBergerAdvectionStep_outer_of_nonneg hc.le dt h α (by omega)]
    simp only [show k + 2 ≤ k + 2 by omega, show ¬ (k + 2 ≤ k + 2 - 1) by omega, ↓reduceIte]; ring
  have hnot_mono : ¬ Monotone uMB := fun hm ↦ by have := hm (by omega : k + 1 ≤ k + 2); linarith
  have hMB_diff : ∀ j : ℤ, |uMB (j + 1) - uMB j| =
      if j = k + 1 then c * dt / h - 1 else if j = k + 2 then c * dt / h else 0 := fun j ↦ by
    rcases (by omega : j ≤ k - 3 ∨ j = k - 2 ∨ j = k - 1 ∨ j = k ∨
        j = k + 1 ∨ j = k + 2 ∨ k + 3 ≤ j) with hj | hj | hj | hj | hj | hj | hj
    · simp only [show j ≠ k + 1 by omega, show j ≠ k + 2 by omega, ↓reduceIte]; dsimp only [uMB]
      rw [mayBergerAdvectionStep_outer_of_nonneg hc.le dt h α (by omega),
        mayBergerAdvectionStep_outer_of_nonneg hc.le dt h α (by omega),
        show j + 1 - 1 = j by omega]
      simp [u, show ¬ (k + 2 ≤ j + 1) by omega, show ¬ (k + 2 ≤ j) by omega,
        show ¬ (k + 2 ≤ j - 1) by omega]
    · rw [hj]; simp only [show k - 2 ≠ k + 1 by omega, show k - 2 ≠ k + 2 by omega, ↓reduceIte,
        show k - 2 + 1 = k - 1 by omega, hpred]; dsimp only [uMB]
      rw [mayBergerAdvectionStep_outer_of_nonneg hc.le dt h α (by omega)]
      simp [u, show ¬ (k + 2 ≤ k - 2) by omega, show ¬ (k + 2 ≤ k - 2 - 1) by omega]
    · rw [hj]; simp [show k - 1 ≠ k + 1 by omega, show k - 1 ≠ k + 2 by omega,
        show k - 1 + 1 = k by omega, hcenter, hpred]
    · rw [hj]; simp [show k ≠ k + 1 by omega, show k ≠ k + 2 by omega, hsucc, hcenter]
    · rw [hj]; simp only [↓reduceIte, show k + 1 + 1 = k + 2 by omega, hk2, hsucc, sub_zero]
      rw [abs_of_neg (by linarith)]; ring
    · rw [hj]
      simp only [show k + 2 ≠ k + 1 by omega, ↓reduceIte, show k + 2 + 1 = k + 3 by omega]
      have hk3 : uMB (k + 3) = 1 := by
        dsimp only [uMB, u]; rw [mayBergerAdvectionStep_outer_of_nonneg hc.le dt h α (by omega)]
        simp only [show k + 2 ≤ k + 3 by omega, show k + 2 ≤ k + 3 - 1 by omega, ↓reduceIte]; ring
      rw [hk3, hk2, show 1 - (1 - c * dt / h) = c * dt / h by ring, abs_of_pos (by linarith)]
    · simp only [show j ≠ k + 1 by omega, show j ≠ k + 2 by omega, ↓reduceIte]
      dsimp only [uMB, u]
      rw [mayBergerAdvectionStep_outer_of_nonneg hc.le dt h α (by omega),
        mayBergerAdvectionStep_outer_of_nonneg hc.le dt h α (by omega),
        show j + 1 - 1 = j by omega]
      simp only [show k + 2 ≤ j + 1 by omega, show k + 2 ≤ j by omega,
        show k + 2 ≤ j - 1 by omega, ↓reduceIte, mul_one, sub_self, abs_zero]
  have hMB_tv : discreteTotalVariation uMB = 2 * (c * dt / h) - 1 := by
    rw [discreteTotalVariation_def]; simp_rw [hMB_diff]
    rw [tsum_eq_sum (s := ({k + 1, k + 2} : Finset ℤ))]
    · rw [Finset.sum_pair (by omega)]; simp only [show k + 2 ≠ k + 1 by omega, ↓reduceIte]; ring
    · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp only [hj.1, hj.2, ↓reduceIte]
  exact ⟨u, hu_mono, hu_hasTV, hnot_mono, by linarith⟩

/-- Sharpness witness when the background Courant bound is violated (`h < dt * |c|`): for every
`h > 0`, `α > 0`, `k : ℤ`, and `h < dt * |c|`, there exists a monotone bounded-variation profile
whose `mayBergerAdvectionStep` update fails monotonicity and strictly increases
`discreteTotalVariation`. -/
theorem exists_cfl_exceeded_nonmonotone_tv_increase {c dt h α : ℝ} (hh : 0 < h)
    (hα : 0 < α) (hcfl : h < dt * |c|) (k : ℤ) :
    ∃ u : ℤ → ℝ, Monotone u ∧ HasBoundedDiscreteTV u ∧
      ¬ Monotone (mayBergerAdvectionStep c dt h α k u) ∧
      discreteTotalVariation u <
        discreteTotalVariation (mayBergerAdvectionStep c dt h α k u) := by
  have hdt : 0 < dt := by
    by_contra hle
    have : dt * |c| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (abs_nonneg c)
    linarith
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hcfl' : h < dt * (-c) := by rwa [abs_of_neg hc] at hcfl
    obtain ⟨u₁, hu₁_mono, hu₁_hasTV, hu₁_not_mono, hu₁_tv⟩ :=
      exists_cfl_exceeded_of_pos (neg_pos.mpr hc) hh α hcfl' k
    let u : ℤ → ℝ := fun j ↦ 1 - u₁ (2 * k - j)
    have hMB_eq : mayBergerAdvectionStep c dt h α k u =
        fun j ↦ 1 - mayBergerAdvectionStep (-c) dt h α k u₁ (2 * k - j) := funext fun j ↦ by
      rw [mayBergerAdvectionStep_of_neg hc]
      have hsub : (fun m ↦ u (2 * k - m)) = fun m ↦ 1 - u₁ m :=
        funext fun m ↦ by dsimp only [u]; rw [show 2 * k - (2 * k - m) = m by omega]
      rw [hsub, mayBergerAdvectionStep_one_sub_of_nonneg (neg_pos.mpr hc).le hh hα hdt.le]
    have hu_mono : Monotone u := fun a b hab ↦ sub_le_sub_left (hu₁_mono (by omega)) 1
    have hu_hasTV : HasBoundedDiscreteTV u := hasBoundedDiscreteTV_one_sub_reflect k u₁ hu₁_hasTV
    have hu_tv : discreteTotalVariation u = discreteTotalVariation u₁ :=
      discreteTotalVariation_one_sub_reflect k u₁
    have hMB_not_mono : ¬ Monotone (mayBergerAdvectionStep c dt h α k u) := fun hm ↦
      hu₁_not_mono fun a b hab ↦ by
        have hle := hm (by omega : 2 * k - b ≤ 2 * k - a)
        rw [hMB_eq] at hle; dsimp only at hle
        rw [show 2 * k - (2 * k - a) = a by omega, show 2 * k - (2 * k - b) = b by omega] at hle
        linarith
    have hMB_tv : discreteTotalVariation (mayBergerAdvectionStep c dt h α k u) =
        discreteTotalVariation (mayBergerAdvectionStep (-c) dt h α k u₁) := by
      rw [hMB_eq]
      exact discreteTotalVariation_one_sub_reflect k (mayBergerAdvectionStep (-c) dt h α k u₁)
    exact ⟨u, hu_mono, hu_hasTV, hMB_not_mono, by rwa [hu_tv, hMB_tv]⟩
  · simp only [abs_zero, mul_zero] at hcfl; linarith
  · rw [abs_of_pos hc] at hcfl; exact exists_cfl_exceeded_of_pos hc hh α hcfl k

/-- Necessity of the background Courant bound for monotonicity preservation: whenever `h > 0`,
`α > 0`, and `h < dt * |c|`, `mayBergerAdvectionStep` fails to preserve monotonicity across all
monotone profiles. -/
theorem not_monotone_mayBergerAdvectionStep_of_cfl_exceeded {c dt h α : ℝ} (hh : 0 < h)
    (hα : 0 < α) (hcfl : h < dt * |c|) (k : ℤ) :
    ¬ ∀ u : ℤ → ℝ, Monotone u → Monotone (mayBergerAdvectionStep c dt h α k u) := fun hall ↦ by
  obtain ⟨u, hu_mono, _, hnot, _⟩ := exists_cfl_exceeded_nonmonotone_tv_increase hh hα hcfl k
  exact hnot (hall u hu_mono)

/-- Necessity of the background Courant bound for TVD stability: whenever `h > 0`, `α > 0`, and
`h < dt * |c|`, `mayBergerAdvectionStep` fails to diminish `discreteTotalVariation` across all
bounded-variation profiles. -/
theorem not_tvd_mayBergerAdvectionStep_of_cfl_exceeded {c dt h α : ℝ} (hh : 0 < h)
    (hα : 0 < α) (hcfl : h < dt * |c|) (k : ℤ) :
    ¬ ∀ u : ℤ → ℝ, HasBoundedDiscreteTV u →
      discreteTotalVariation (mayBergerAdvectionStep c dt h α k u) ≤ discreteTotalVariation u :=
  fun hall ↦ by
    obtain ⟨u, _, hu_tv, _, hlt⟩ := exists_cfl_exceeded_nonmonotone_tv_increase hh hα hcfl k
    exact (hall u hu_tv).not_gt hlt

end Witnesses

end NumericalAnalysis.FiniteVolume
