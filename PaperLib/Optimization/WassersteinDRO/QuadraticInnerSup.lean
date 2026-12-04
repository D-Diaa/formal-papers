/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.WassersteinDRO.QuadraticForm
public import Mathlib.Analysis.Convex.Function

/-!
# Closed-Form Penalized Inner Suprema for Quadratic-Bilinear Forms

Exact evaluation and joint convexity of the penalized inner supremum
`ξ ↦ quadBilinForm Q b ξ - lam * ‖ξ - ξ₀‖ ^ 2` under orthogonal PSD diagonalization
`Optimization.IsOrthDiagPSD Q L D`:

1. **Penalized and closed-form inner suprema**: `Optimization.quadBilinPenalizedSup`,
   `Optimization.quadBilinPenalizedESup`, `Optimization.quadBilinClosedSup`, and
   `Optimization.quadBilinClosedSup_eq_sub_norm_sq`.
2. **Supercritical, critical-boundary, and subcritical evaluations**:
   `Optimization.bddAbove_quadBilinForm_sub_mul_norm_sq`,
   `Optimization.quadBilinPenalizedSup_eq_quadBilinClosedSup`,
   `Optimization.quadBilinPenalizedESup_eq_quadBilinClosedSup`,
   `Optimization.quadBilinPenalizedESup_eq_of_eq_topDiagEntry`, and
   `Optimization.quadBilinPenalizedESup_eq_top_of_lt_topDiagEntry`.
3. **Joint convexity**: `Optimization.convexOn_quadBilinClosedSup` on
   `{p : ℝ × EuclideanSpace ℝ (Fin m) | topDiagEntry D < p.1}`.

## Main declarations

- `Optimization.quadBilinPenalizedSup`, `Optimization.quadBilinPenalizedSup_def`,
  `Optimization.quadBilinPenalizedSup_apply`.
- `Optimization.quadBilinPenalizedESup`, `Optimization.quadBilinPenalizedESup_def`,
  `Optimization.quadBilinPenalizedESup_apply`.
- `Optimization.quadBilinClosedSup`, `Optimization.quadBilinClosedSup_def`,
  `Optimization.quadBilinClosedSup_apply`, `Optimization.quadBilinClosedSup_eq_sub_norm_sq`,
  `Optimization.quadBilinForm_shift_eq_closedSup`.
- `Optimization.bddAbove_quadBilinForm_sub_mul_norm_sq`,
  `Optimization.quadBilinPenalizedSup_eq_quadBilinClosedSup`,
  `Optimization.quadBilinPenalizedESup_eq_coe_of_bddAbove`,
  `Optimization.quadBilinPenalizedESup_eq_quadBilinClosedSup`,
  `Optimization.quadBilinPenalizedESup_eq_of_eq_topDiagEntry`,
  `Optimization.quadBilinPenalizedESup_eq_top_of_lt_topDiagEntry`,
  `Optimization.quadBilinPenalizedESup_eq_top_of_not_bddAbove`,
  `Optimization.convexOn_quadBilinClosedSup`.
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal Matrix

namespace Optimization

section InnerSupremum

/-- Real-valued supremum of `ξ ↦ quadBilinForm Q b ξ - lam * ‖ξ - ξ₀‖ ^ 2`. -/
def quadBilinPenalizedSup {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (b ξ₀ : EuclideanSpace ℝ ι) (lam : ℝ) : ℝ :=
  sSup (Set.range fun ξ : EuclideanSpace ℝ ι ↦ quadBilinForm Q b ξ - lam * ‖ξ - ξ₀‖ ^ 2)

/-- Definitional unfolding of `Optimization.quadBilinPenalizedSup`. -/
theorem quadBilinPenalizedSup_def {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (b ξ₀ : EuclideanSpace ℝ ι) (lam : ℝ) : quadBilinPenalizedSup Q b ξ₀ lam =
      sSup (Set.range fun ξ : EuclideanSpace ℝ ι ↦ quadBilinForm Q b ξ - lam * ‖ξ - ξ₀‖ ^ 2) := by
  rfl

/-- Evaluation of `Optimization.quadBilinPenalizedSup`. -/
@[simp, grind =] theorem quadBilinPenalizedSup_apply {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (b ξ₀ : EuclideanSpace ℝ ι) (lam : ℝ) : quadBilinPenalizedSup Q b ξ₀ lam =
      sSup (Set.range fun ξ : EuclideanSpace ℝ ι ↦ quadBilinForm Q b ξ - lam * ‖ξ - ξ₀‖ ^ 2) := by
  rfl

/-- Extended-real supremum `⨆ ξ, ((quadBilinForm Q b ξ - lam * ‖ξ - ξ₀‖ ^ 2 : ℝ) : EReal)`. -/
def quadBilinPenalizedESup {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (b ξ₀ : EuclideanSpace ℝ ι) (lam : ℝ) : EReal :=
  ⨆ ξ : EuclideanSpace ℝ ι, ((quadBilinForm Q b ξ - lam * ‖ξ - ξ₀‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `Optimization.quadBilinPenalizedESup`. -/
theorem quadBilinPenalizedESup_def {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (b ξ₀ : EuclideanSpace ℝ ι) (lam : ℝ) : quadBilinPenalizedESup Q b ξ₀ lam =
      ⨆ ξ : EuclideanSpace ℝ ι, ((quadBilinForm Q b ξ - lam * ‖ξ - ξ₀‖ ^ 2 : ℝ) : EReal) := by
  rfl

/-- Evaluation of `Optimization.quadBilinPenalizedESup`. -/
@[simp, grind =] theorem quadBilinPenalizedESup_apply {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (b ξ₀ : EuclideanSpace ℝ ι) (lam : ℝ) : quadBilinPenalizedESup Q b ξ₀ lam =
      ⨆ ξ : EuclideanSpace ℝ ι, ((quadBilinForm Q b ξ - lam * ‖ξ - ξ₀‖ ^ 2 : ℝ) : EReal) := by
  rfl

/-- Closed-form inner quadratic supremum formula for `Q = Lᵀ * D * L`. -/
def quadBilinClosedSup {m : ℕ} (L D : Matrix (Fin m) (Fin m) ℝ)
    (b ξ₀ : EuclideanSpace ℝ (Fin m)) (lam : ℝ) : ℝ :=
  ∑ r, (D r r * (matrixToEuclideanLin L ξ₀ r) ^ 2 +
    matrixToEuclideanLin L b r * matrixToEuclideanLin L ξ₀ r +
    (2 * D r r * matrixToEuclideanLin L ξ₀ r + matrixToEuclideanLin L b r) ^ 2 /
      (4 * (lam - D r r)))

/-- Definitional unfolding of `Optimization.quadBilinClosedSup`. -/
theorem quadBilinClosedSup_def {m : ℕ} (L D : Matrix (Fin m) (Fin m) ℝ)
    (b ξ₀ : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    quadBilinClosedSup L D b ξ₀ lam = ∑ r, (D r r * (matrixToEuclideanLin L ξ₀ r) ^ 2 +
      matrixToEuclideanLin L b r * matrixToEuclideanLin L ξ₀ r +
      (2 * D r r * matrixToEuclideanLin L ξ₀ r + matrixToEuclideanLin L b r) ^ 2 /
        (4 * (lam - D r r))) := by
  rfl

/-- Evaluation of `Optimization.quadBilinClosedSup`. -/
@[simp, grind =] theorem quadBilinClosedSup_apply {m : ℕ} (L D : Matrix (Fin m) (Fin m) ℝ)
    (b ξ₀ : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    quadBilinClosedSup L D b ξ₀ lam = ∑ r, (D r r * (matrixToEuclideanLin L ξ₀ r) ^ 2 +
      matrixToEuclideanLin L b r * matrixToEuclideanLin L ξ₀ r +
      (2 * D r r * matrixToEuclideanLin L ξ₀ r + matrixToEuclideanLin L b r) ^ 2 /
        (4 * (lam - D r r))) := by
  rfl

/-- Equivalent completed-square representation of `Optimization.quadBilinClosedSup` when
`Lᵀ * L = 1` and `∀ r, lam ≠ D r r`. -/
theorem quadBilinClosedSup_eq_sub_norm_sq {m : ℕ} {Q L D : Matrix (Fin m) (Fin m) ℝ}
    (hOrth : IsOrthDiagPSD Q L D) (b ξ₀ : EuclideanSpace ℝ (Fin m)) {lam : ℝ}
    (hlam : ∀ r, lam ≠ D r r) :
    quadBilinClosedSup L D b ξ₀ lam =
      -lam * ‖ξ₀‖ ^ 2 +
        ∑ r, (matrixToEuclideanLin L b r + 2 * lam * matrixToEuclideanLin L ξ₀ r) ^ 2 /
          (4 * (lam - D r r)) := by
  rw [← hOrth.norm_sq_orth_eq ξ₀, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
    ← Finset.sum_add_distrib, quadBilinClosedSup_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hne : lam - D r r ≠ 0 := sub_ne_zero.mpr (hlam r); field_simp; ring

private lemma quadBilinForm_shift_identity {m : ℕ} {Q L D : Matrix (Fin m) (Fin m) ℝ}
    (hOrth : IsOrthDiagPSD Q L D) (b ξ₀ u : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    quadBilinForm Q b (ξ₀ + matrixToEuclideanLin Lᵀ u) -
        lam * ‖(ξ₀ + matrixToEuclideanLin Lᵀ u) - ξ₀‖ ^ 2 =
      quadBilinForm Q b ξ₀ +
        ∑ r, ((2 * D r r * matrixToEuclideanLin L ξ₀ r + matrixToEuclideanLin L b r) * u r -
          (lam - D r r) * (u r) ^ 2) := by
  rw [hOrth.quadBilinForm_orth_eq b _, hOrth.quadBilinForm_orth_eq b ξ₀,
    hOrth.norm_sq_orth_shift ξ₀ u, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show matrixToEuclideanLin L (ξ₀ + matrixToEuclideanLin Lᵀ u) r =
    matrixToEuclideanLin L ξ₀ r + u r by
    rw [map_add, ← matrixToEuclideanLin_mul, hOrth.mul_transpose_self,
      matrixToEuclideanLin_one, PiLp.add_apply]]; ring

private lemma quadBilinClosedSup_eq_add {m : ℕ} {Q L D : Matrix (Fin m) (Fin m) ℝ}
    (hOrth : IsOrthDiagPSD Q L D) (b ξ₀ : EuclideanSpace ℝ (Fin m)) (lam : ℝ) :
    quadBilinClosedSup L D b ξ₀ lam = quadBilinForm Q b ξ₀ +
      ∑ r, (2 * D r r * matrixToEuclideanLin L ξ₀ r + matrixToEuclideanLin L b r) ^ 2 /
        (4 * (lam - D r r)) := by
  rw [quadBilinClosedSup_apply, hOrth.quadBilinForm_orth_eq b ξ₀]; exact Finset.sum_add_distrib

private lemma quadBilinForm_single_shift {m : ℕ} {Q L D : Matrix (Fin m) (Fin m) ℝ}
    (hOrth : IsOrthDiagPSD Q L D) (b ξ₀ : EuclideanSpace ℝ (Fin m)) (r₀ : Fin m) (t lam : ℝ) :
    let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single r₀ t)
    quadBilinForm Q b (ξ₀ + matrixToEuclideanLin Lᵀ u) -
        lam * ‖(ξ₀ + matrixToEuclideanLin Lᵀ u) - ξ₀‖ ^ 2 =
      quadBilinForm Q b ξ₀ +
        ((2 * D r₀ r₀ * matrixToEuclideanLin L ξ₀ r₀ + matrixToEuclideanLin L b r₀) * t -
          (lam - D r₀ r₀) * t ^ 2) := by
  classical
  intro u; rw [quadBilinForm_shift_identity hOrth b ξ₀ u lam]
  refine congr_arg _ (Finset.sum_eq_single r₀ (fun r _ hr ↦ by simp [u, Pi.single_eq_of_ne hr])
    (fun h ↦ False.elim (h (Finset.mem_univ r₀))) |>.trans (by simp [u]))

/-- Attaining evaluation of `quadBilinForm Q b (ξ₀ + Lᵀ u) - lam * ‖Lᵀ u‖²` at the closed-form
supremum `quadBilinClosedSup L D b ξ₀ lam` under optimal coordinatewise shifts `u`. -/
theorem quadBilinForm_shift_eq_closedSup {m : ℕ} {Q L D : Matrix (Fin m) (Fin m) ℝ}
    (hOrth : IsOrthDiagPSD Q L D) (b ξ₀ : EuclideanSpace ℝ (Fin m)) (lam : ℝ)
    (u : Fin m → ℝ)
    (hu : ∀ r, (D r r < lam →
      u r = (2 * D r r * matrixToEuclideanLin L ξ₀ r + matrixToEuclideanLin L b r) /
        (2 * (lam - D r r))) ∧
      (lam ≤ D r r → D r r = lam ∧
        2 * D r r * matrixToEuclideanLin L ξ₀ r + matrixToEuclideanLin L b r = 0)) :
    quadBilinForm Q b (ξ₀ + matrixToEuclideanLin Lᵀ (WithLp.toLp 2 u)) -
        lam * ‖(ξ₀ + matrixToEuclideanLin Lᵀ (WithLp.toLp 2 u)) - ξ₀‖ ^ 2 =
      quadBilinClosedSup L D b ξ₀ lam := by
  rw [quadBilinForm_shift_identity hOrth b ξ₀ (WithLp.toLp 2 u) lam,
    quadBilinClosedSup_eq_add hOrth b ξ₀ lam]
  refine congr_arg _ (Finset.sum_congr rfl fun r _ ↦ ?_)
  rcases lt_or_ge (D r r) lam with hr | hr
  · rw [show (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin m)) r = u r from rfl, (hu r).1 hr]
    have hne : lam - D r r ≠ 0 := (sub_pos.mpr hr).ne'; field_simp; ring
  · obtain ⟨hDr, hcr⟩ := (hu r).2 hr; rw [hDr] at hcr
    change (2 * D r r * (matrixToEuclideanLin L ξ₀) r + (matrixToEuclideanLin L b) r) * u r -
        (lam - D r r) * u r ^ 2 =
      (2 * D r r * (matrixToEuclideanLin L ξ₀) r + (matrixToEuclideanLin L b) r) ^ 2 /
        (4 * (lam - D r r))
    rw [hDr, hcr]; simp

private lemma quadBilinForm_sub_mul_norm_sq_le_closedSup {m : ℕ}
    {Q L D : Matrix (Fin m) (Fin m) ℝ} (hOrth : IsOrthDiagPSD Q L D)
    (b ξ₀ ξ : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : ∀ r, D r r ≤ lam)
    (hcrit : ∀ r, D r r = lam →
      2 * D r r * matrixToEuclideanLin L ξ₀ r + matrixToEuclideanLin L b r = 0) :
    quadBilinForm Q b ξ - lam * ‖ξ - ξ₀‖ ^ 2 ≤ quadBilinClosedSup L D b ξ₀ lam := by
  have hid := quadBilinForm_shift_identity hOrth b ξ₀ (matrixToEuclideanLin L (ξ - ξ₀)) lam
  rw [show ξ₀ + matrixToEuclideanLin Lᵀ (matrixToEuclideanLin L (ξ - ξ₀)) = ξ by
    rw [← matrixToEuclideanLin_mul, hOrth.1, matrixToEuclideanLin_one, add_sub_cancel]] at hid
  rw [hid, quadBilinClosedSup_eq_add hOrth b ξ₀ lam]
  gcongr with r _
  set c : ℝ := 2 * D r r * matrixToEuclideanLin L ξ₀ r + matrixToEuclideanLin L b r
  set v : ℝ := matrixToEuclideanLin L (ξ - ξ₀) r
  rcases eq_or_lt_of_le (hlam r) with hDr_eq | hDr_lt
  · rw [show c = 0 by dsimp [c]; rw [hDr_eq]; simpa [hDr_eq] using hcrit r hDr_eq, hDr_eq]; simp
  · have hne : lam - D r r ≠ 0 := (sub_pos.mpr hDr_lt).ne'
    have hdiff : c ^ 2 / (4 * (lam - D r r)) - (c * v - (lam - D r r) * v ^ 2) =
        (lam - D r r) * (v - c / (2 * (lam - D r r))) ^ 2 := by field_simp; ring
    linarith [mul_nonneg (sub_nonneg.mpr (hlam r)) (sq_nonneg (v - c / (2 * (lam - D r r))))]

private lemma exists_attaining_quadBilinForm_sub_mul_norm_sq {m : ℕ}
    {Q L D : Matrix (Fin m) (Fin m) ℝ} (hOrth : IsOrthDiagPSD Q L D)
    (b ξ₀ : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : ∀ r, D r r ≤ lam)
    (hcrit : ∀ r, D r r = lam →
      2 * D r r * matrixToEuclideanLin L ξ₀ r + matrixToEuclideanLin L b r = 0) :
    ∃ ξ : EuclideanSpace ℝ (Fin m),
      quadBilinForm Q b ξ - lam * ‖ξ - ξ₀‖ ^ 2 = quadBilinClosedSup L D b ξ₀ lam :=
  ⟨ξ₀ + matrixToEuclideanLin Lᵀ (WithLp.toLp 2 fun r ↦
    (2 * D r r * matrixToEuclideanLin L ξ₀ r + matrixToEuclideanLin L b r) / (2 * (lam - D r r))),
    quadBilinForm_shift_eq_closedSup hOrth b ξ₀ lam _ fun r ↦ ⟨fun _ ↦ rfl, fun hr ↦
      ⟨le_antisymm (hlam r) hr, hcrit r (le_antisymm (hlam r) hr)⟩⟩⟩

/-- Upper boundedness of `ξ ↦ quadBilinForm Q b ξ - lam * ‖ξ - ξ₀‖ ^ 2` when
`topDiagEntry D < lam`. -/
theorem bddAbove_quadBilinForm_sub_mul_norm_sq {m : ℕ} {Q L D : Matrix (Fin m) (Fin m) ℝ}
    (hOrth : IsOrthDiagPSD Q L D) (b ξ₀ : EuclideanSpace ℝ (Fin m)) {lam : ℝ}
    (hlam : topDiagEntry D < lam) :
    BddAbove (Set.range fun ξ : EuclideanSpace ℝ (Fin m) ↦
      quadBilinForm Q b ξ - lam * ‖ξ - ξ₀‖ ^ 2) := by
  refine ⟨quadBilinClosedSup L D b ξ₀ lam, ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact quadBilinForm_sub_mul_norm_sq_le_closedSup hOrth b ξ₀ ξ
    (fun r ↦ (hOrth.diag_le_topDiagEntry r).trans hlam.le)
    (fun r hr ↦ False.elim (not_lt_of_ge (hr ▸ hOrth.diag_le_topDiagEntry r) hlam))

/-- Closed-form identity `quadBilinPenalizedSup Q b ξ₀ lam = quadBilinClosedSup L D b ξ₀ lam` for
`topDiagEntry D < lam`. -/
theorem quadBilinPenalizedSup_eq_quadBilinClosedSup {m : ℕ} {Q L D : Matrix (Fin m) (Fin m) ℝ}
    (hOrth : IsOrthDiagPSD Q L D) (b ξ₀ : EuclideanSpace ℝ (Fin m)) {lam : ℝ}
    (hlam : topDiagEntry D < lam) :
    quadBilinPenalizedSup Q b ξ₀ lam = quadBilinClosedSup L D b ξ₀ lam := by
  have hle : ∀ r, D r r ≤ lam := fun r ↦ (hOrth.diag_le_topDiagEntry r).trans hlam.le
  have hcr : ∀ r, D r r = lam →
      2 * D r r * matrixToEuclideanLin L ξ₀ r + matrixToEuclideanLin L b r = 0 :=
    fun r hr ↦ False.elim (not_lt_of_ge (hr ▸ hOrth.diag_le_topDiagEntry r) hlam)
  obtain ⟨ξStar, hξStar⟩ := exists_attaining_quadBilinForm_sub_mul_norm_sq hOrth b ξ₀ hle hcr
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
    (hξStar ▸ le_csSup (bddAbove_quadBilinForm_sub_mul_norm_sq hOrth b ξ₀ hlam) ⟨ξStar, rfl⟩)
  rintro _ ⟨ξ, rfl⟩
  exact quadBilinForm_sub_mul_norm_sq_le_closedSup hOrth b ξ₀ ξ hle hcr

/-- When the penalized quadratic objective is bounded above, its `EReal` supremum equals the coerced
real supremum `Optimization.quadBilinPenalizedSup`. -/
theorem quadBilinPenalizedESup_eq_coe_of_bddAbove {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (b ξ₀ : EuclideanSpace ℝ ι) (lam : ℝ)
    (hbdd : BddAbove (Set.range fun ξ : EuclideanSpace ℝ ι ↦
      quadBilinForm Q b ξ - lam * ‖ξ - ξ₀‖ ^ 2)) :
    quadBilinPenalizedESup Q b ξ₀ lam = (quadBilinPenalizedSup Q b ξ₀ lam : EReal) := by
  refine le_antisymm (iSup_le fun ξ ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨ξ, rfl⟩)) ?_
  rw [quadBilinPenalizedSup_apply]; by_contra hnot
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real (lt_of_not_ge hnot)
  obtain ⟨_, ⟨ξ, rfl⟩, hξ⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
    (EReal.coe_lt_coe_iff.mp hr_lt)
  exact not_lt_of_ge ((EReal.coe_le_coe_iff.mpr hξ.le).trans
    (le_iSup (fun ξ ↦ ((quadBilinForm Q b ξ - lam * ‖ξ - ξ₀‖ ^ 2 : ℝ) : EReal)) ξ)) hr_gt

/-- Extended-real closed-form evaluation of `quadBilinPenalizedESup` for
`topDiagEntry D < lam`. -/
theorem quadBilinPenalizedESup_eq_quadBilinClosedSup {m : ℕ} {Q L D : Matrix (Fin m) (Fin m) ℝ}
    (hOrth : IsOrthDiagPSD Q L D) (b ξ₀ : EuclideanSpace ℝ (Fin m)) {lam : ℝ}
    (hlam : topDiagEntry D < lam) :
    quadBilinPenalizedESup Q b ξ₀ lam = (quadBilinClosedSup L D b ξ₀ lam : EReal) := by
  rw [quadBilinPenalizedESup_eq_coe_of_bddAbove Q b ξ₀ lam
      (bddAbove_quadBilinForm_sub_mul_norm_sq hOrth b ξ₀ hlam),
    quadBilinPenalizedSup_eq_quadBilinClosedSup hOrth b ξ₀ hlam]

private lemma ereal_eq_top_of_forall_coe_lt {x : EReal} (h : ∀ M : ℝ, (M : EReal) < x) : x = ⊤ := by
  cases x with
  | bot => exact False.elim (not_lt_of_gt (h 0) (EReal.bot_lt_coe 0))
  | top => rfl
  | coe r => exact False.elim (lt_irrefl _ (h r))

/-- Whenever the penalized quadratic objective is not bounded above, its `EReal` supremum equals
`⊤`. -/
theorem quadBilinPenalizedESup_eq_top_of_not_bddAbove {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (b ξ₀ : EuclideanSpace ℝ ι) (lam : ℝ)
    (hnot : ¬ BddAbove (Set.range fun ξ : EuclideanSpace ℝ ι ↦
      quadBilinForm Q b ξ - lam * ‖ξ - ξ₀‖ ^ 2)) :
    quadBilinPenalizedESup Q b ξ₀ lam = ⊤ := by
  refine ereal_eq_top_of_forall_coe_lt fun M ↦ ?_
  obtain ⟨_, ⟨ξ, rfl⟩, hξ⟩ := not_bddAbove_iff.mp hnot M
  exact (EReal.coe_lt_coe_iff.mpr hξ).trans_le
    (le_iSup (fun ξ ↦ ((quadBilinForm Q b ξ - lam * ‖ξ - ξ₀‖ ^ 2 : ℝ) : EReal)) ξ)

/-- Critical boundary `EReal` evaluation of `quadBilinPenalizedESup` at
`lam = topDiagEntry D`. -/
theorem quadBilinPenalizedESup_eq_of_eq_topDiagEntry {m : ℕ}
    {Q L D : Matrix (Fin m) (Fin m) ℝ} (hOrth : IsOrthDiagPSD Q L D)
    (b ξ₀ : EuclideanSpace ℝ (Fin m)) :
    quadBilinPenalizedESup Q b ξ₀ (topDiagEntry D) =
      if ∀ r, D r r = topDiagEntry D →
          2 * D r r * matrixToEuclideanLin L ξ₀ r + matrixToEuclideanLin L b r = 0
      then (quadBilinClosedSup L D b ξ₀ (topDiagEntry D) : EReal)
      else ⊤ := by
  classical
  split_ifs with hcrit
  · obtain ⟨ξStar, hξStar⟩ := exists_attaining_quadBilinForm_sub_mul_norm_sq hOrth b ξ₀
      hOrth.diag_le_topDiagEntry hcrit
    exact le_antisymm (iSup_le fun ξ ↦ EReal.coe_le_coe_iff.mpr
        (quadBilinForm_sub_mul_norm_sq_le_closedSup hOrth b ξ₀ ξ
          hOrth.diag_le_topDiagEntry hcrit))
      (hξStar ▸ le_iSup (fun ξ ↦ ((quadBilinForm Q b ξ - topDiagEntry D * ‖ξ - ξ₀‖ ^ 2 : ℝ) :
        EReal)) ξStar)
  · push Not at hcrit; obtain ⟨r₀, hr₀_eq, hr₀_ne⟩ := hcrit
    refine ereal_eq_top_of_forall_coe_lt fun M ↦ ?_
    let c₀ : ℝ := 2 * D r₀ r₀ * matrixToEuclideanLin L ξ₀ r₀ + matrixToEuclideanLin L b r₀
    let t : ℝ := (M + 1 - quadBilinForm Q b ξ₀) / c₀
    have hval := quadBilinForm_single_shift hOrth b ξ₀ r₀ t (topDiagEntry D)
    dsimp only at hval
    rw [hr₀_eq, sub_self, zero_mul, sub_zero] at hval
    have hval' : quadBilinForm Q b (ξ₀ + matrixToEuclideanLin Lᵀ (WithLp.toLp 2 (Pi.single r₀ t))) -
        topDiagEntry D *
          ‖(ξ₀ + matrixToEuclideanLin Lᵀ (WithLp.toLp 2 (Pi.single r₀ t))) - ξ₀‖ ^ 2 =
        quadBilinForm Q b ξ₀ + c₀ * t := by
      simpa only [c₀, hr₀_eq] using hval
    rw [mul_div_cancel₀ _ hr₀_ne, add_sub_cancel] at hval'
    exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le (le_iSup
      (fun ξ ↦ ((quadBilinForm Q b ξ - topDiagEntry D * ‖ξ - ξ₀‖ ^ 2 : ℝ) : EReal))
      (ξ₀ + matrixToEuclideanLin Lᵀ (WithLp.toLp 2 (Pi.single r₀ t))))

/-- Subcritical `EReal` blow-up `quadBilinPenalizedESup Q b ξ₀ lam = ⊤` for
`lam < topDiagEntry D` when `0 < m`. -/
theorem quadBilinPenalizedESup_eq_top_of_lt_topDiagEntry {m : ℕ} (hm : 0 < m)
    {Q L D : Matrix (Fin m) (Fin m) ℝ} (hOrth : IsOrthDiagPSD Q L D)
    (b ξ₀ : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : lam < topDiagEntry D) :
    quadBilinPenalizedESup Q b ξ₀ lam = ⊤ := by
  classical
  let r₀ : Fin m := ⟨0, hm⟩
  have ha : 0 < D r₀ r₀ - lam := sub_pos.mpr ((topDiagEntry_of_pos D hm) ▸ hlam)
  refine ereal_eq_top_of_forall_coe_lt fun M ↦ ?_
  let f₀ : ℝ := quadBilinForm Q b ξ₀
  let c₀ : ℝ := 2 * D r₀ r₀ * matrixToEuclideanLin L ξ₀ r₀ + matrixToEuclideanLin L b r₀
  let a : ℝ := D r₀ r₀ - lam
  let K : ℝ := max 0 ((M + 1 - f₀ + c₀ ^ 2 / (4 * a)) / a)
  let t : ℝ := -c₀ / (2 * a) + Real.sqrt K
  have hval := quadBilinForm_single_shift hOrth b ξ₀ r₀ t lam; dsimp only at hval
  have ha_ne : a ≠ 0 := ha.ne'
  rw [show f₀ + (c₀ * t - (lam - D r₀ r₀) * t ^ 2) =
      f₀ + a * (t + c₀ / (2 * a)) ^ 2 - c₀ ^ 2 / (4 * a) by dsimp [a]; field_simp; ring,
    show t + c₀ / (2 * a) = Real.sqrt K by dsimp [t]; ring, Real.sq_sqrt (le_max_left _ _)] at hval
  have haK : M + 1 - f₀ + c₀ ^ 2 / (4 * a) ≤ a * K := (div_le_iff₀' ha).mp (le_max_right _ _)
  exact (EReal.coe_lt_coe_iff.mpr (by dsimp only [f₀, c₀] at hval ⊢; linarith)).trans_le
    (le_iSup (fun ξ ↦ ((quadBilinForm Q b ξ - lam * ‖ξ - ξ₀‖ ^ 2 : ℝ) : EReal))
      (ξ₀ + matrixToEuclideanLin Lᵀ (WithLp.toLp 2 (Pi.single r₀ t))))

private lemma quad_div_convex_ineq (t₁ t₂ y₁ y₂ a b : ℝ) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * y₁ + b * y₂) ^ 2 / (a * t₁ + b * t₂) ≤ a * (y₁ ^ 2 / t₁) + b * (y₂ ^ 2 / t₂) := by
  have hden : 0 < a * t₁ + b * t₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using ht₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos ht₁) (mul_nonneg hb ht₂.le)
  have h1 : t₁ ≠ 0 := ht₁.ne'
  have h2 : t₂ ≠ 0 := ht₂.ne'
  have h3 : a * t₁ + b * t₂ ≠ 0 := hden.ne'
  obtain rfl : b = 1 - a := by linarith
  have hid : (a * (y₁ ^ 2 / t₁) + (1 - a) * (y₂ ^ 2 / t₂)) -
      (a * y₁ + (1 - a) * y₂) ^ 2 / (a * t₁ + (1 - a) * t₂) =
      a * (1 - a) * (t₂ * y₁ - t₁ * y₂) ^ 2 / (t₁ * t₂ * (a * t₁ + (1 - a) * t₂)) := by
    field_simp; ring
  linarith [div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (t₂ * y₁ - t₁ * y₂)))
    (mul_nonneg (mul_nonneg ht₁.le ht₂.le) hden.le)]

/-- Joint convexity of `(lam, b) ↦ quadBilinClosedSup L D b ξ₀ lam` on
`{p : ℝ × EuclideanSpace ℝ (Fin m) | topDiagEntry D < p.1}`. -/
theorem convexOn_quadBilinClosedSup {m : ℕ} {Q L D : Matrix (Fin m) (Fin m) ℝ}
    (hOrth : IsOrthDiagPSD Q L D) (ξ₀ : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ { p : ℝ × EuclideanSpace ℝ (Fin m) | topDiagEntry D < p.1 }
      (fun p ↦ quadBilinClosedSup L D p.2 ξ₀ p.1) := by
  refine ⟨fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  · change topDiagEntry D < a * p₁.1 + b * p₂.1
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hp₂
    · nlinarith [mul_lt_mul_of_pos_left hp₁ ha_pos, mul_le_mul_of_nonneg_left hp₂.le hb,
        show (a + b) * topDiagEntry D = topDiagEntry D by rw [hab, one_mul]]
  · simp only [smul_eq_mul, quadBilinClosedSup_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hDr := hOrth.diag_le_topDiagEntry r
    set x₀ : ℝ := matrixToEuclideanLin L ξ₀ r
    have hsnd : matrixToEuclideanLin L (a • p₁ + b • p₂).2 r =
        a * matrixToEuclideanLin L p₁.2 r + b * matrixToEuclideanLin L p₂.2 r := by
      change matrixToEuclideanLin L (a • p₁.2 + b • p₂.2) r = _
      simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hineq := quad_div_convex_ineq (4 * (p₁.1 - D r r)) (4 * (p₂.1 - D r r))
      (2 * D r r * x₀ + matrixToEuclideanLin L p₁.2 r)
      (2 * D r r * x₀ + matrixToEuclideanLin L p₂.2 r)
      a b (by linarith [hp₁.out]) (by linarith [hp₂.out]) ha hb hab
    have h1 : 4 * ((a • p₁ + b • p₂).1 - D r r) =
        a * (4 * (p₁.1 - D r r)) + b * (4 * (p₂.1 - D r r)) := by
      change 4 * (a * p₁.1 + b * p₂.1 - D r r) = _
      linear_combination 4 * D r r * hab
    have h2 : 2 * D r r * x₀ + matrixToEuclideanLin L (a • p₁ + b • p₂).2 r =
        a * (2 * D r r * x₀ + matrixToEuclideanLin L p₁.2 r) +
          b * (2 * D r r * x₀ + matrixToEuclideanLin L p₂.2 r) := by
      rw [hsnd]
      linear_combination -2 * D r r * x₀ * hab
    rw [h1, h2, hsnd]
    linear_combination hineq - D r r * x₀ ^ 2 * hab

end InnerSupremum

end Optimization
