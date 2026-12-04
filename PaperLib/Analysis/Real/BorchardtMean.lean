module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Real.Sqrt

/-!
# Borchardt's Asymmetric Mean, the Schwab–Borchardt Closed Form, and Carlson's Transcendentals

Given `0 ≤ a` and `0 ≤ b`, **Borchardt's asymmetric iteration** replaces `(a, b)` by
`((a + b) / 2, √(((a + b) / 2) * b))`, updating the geometric coordinate with the *new* arithmetic
mean. This single-register change breaks symmetry (`borchardtMean 0 1 = 2 / π ≠ 0 =
borchardtMean 1 0`), contracts at linear rate `1 / 2` instead of the quadratic rate of `NNReal.agm`,
and collapses the limit to elementary circular and hyperbolic functions.

## Main declarations

* `Real.borchardtStep`, `Real.borchardtSeq`, `Real.borchardtMean`: one-step Borchardt map,
  iterated pair sequence, and limiting Borchardt mean.
* `Real.borchardtSeq_nonneg`, `Real.borchardtMean_nonneg`, `Real.monotone_borchardtSeq_fst_of_le`,
  `Real.antitone_borchardtSeq_snd_of_le`, `Real.borchardtSeq_fst_lt_snd_of_lt`,
  `Real.borchardtSeq_strict_step_of_lt`, `Real.strictMono_borchardtSeq_fst_of_lt`,
  `Real.strictAnti_borchardtSeq_snd_of_lt`, `Real.antitone_borchardtSeq_fst_of_ge`,
  `Real.monotone_borchardtSeq_snd_of_ge`, `Real.borchardtSeq_strict_step_of_gt`,
  `Real.strictAnti_borchardtSeq_fst_of_gt`, `Real.strictMono_borchardtSeq_snd_of_gt`,
  `Real.abs_borchardtSeq_fst_sub_snd_le`, `Real.tendsto_borchardtSeq_fst`,
  `Real.tendsto_borchardtSeq_snd`: two-regime monotone and strict iterate sandwiches, geometric
  `2⁻ⁿ` contraction, and joint coordinate convergence.
* `Real.borchardtMean_step`, `Real.borchardtMean_self`, `Real.borchardtMean_zero_right`,
  `Real.borchardtMean_mul_left`, `Real.borchardtMean_mono`: step invariance, boundary values,
  positive `1`-homogeneity, and joint monotonicity.
* `Real.borchardtMean_eq_sqrt_div_arccos`, `Real.borchardtMean_zero_left`,
  `Real.borchardtMean_eq_sqrt_div_arcosh`: the **Schwab–Borchardt Closed-Form Theorem**.
* `Real.log_eq_sub_div_borchardtMean`, `Real.arctan_eq_div_borchardtMean`,
  `Real.arcsin_eq_div_borchardtMean`, `Real.arccos_eq_sqrt_div_borchardtMean`: Carlson's unified
  representations of elementary transcendental functions.
* `Real.sqrt_le_agm_le_borchardtMean`, `Real.sqrt_lt_agm_lt_borchardtMean`,
  `Real.rpow_lt_borchardtMean_lt_add_div_three`, `Real.rpow_le_borchardtMean_le_add_div_three`:
  comparison with `NNReal.agm` and Carlson–Cusa–Huygens–Lazarević inequalities.
* `Real.borchardtMean_zero_one`, `Real.borchardtSeq_zero_one_snd_eq_prod`,
  `Real.tendsto_prod_cos_pi_div_two_pow`, `Real.borchardtMean_zero_one_ne_one_zero`,
  `Real.borchardtMean_half_one`, `Real.agm_zero_one_lt_borchardtMean_zero_one`,
  `Real.agm_half_one_lt_three_quarters_lt_borchardtMean_half_one`: concrete evaluations, Viète's
  cosine product formula and limit `2 / π`, asymmetry witnesses, and strict separation from AGM.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace Real

/-! ### Definition of the Borchardt step, sequence, and mean -/

section Defs

/-- One step of Borchardt's asymmetric iteration: replace `(a, b)` by its arithmetic mean
`a' = (a + b) / 2` together with the geometric mean `√(a' * b)` of `a'` and `b`. -/
noncomputable def borchardtStep (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + p.2) / 2, √(((p.1 + p.2) / 2) * p.2))

/-- Definitional expansion of `Real.borchardtStep`. -/
theorem borchardtStep_def (p : ℝ × ℝ) :
    borchardtStep p = ((p.1 + p.2) / 2, √(((p.1 + p.2) / 2) * p.2)) := rfl

/-- First coordinate of `Real.borchardtStep p` equals the arithmetic mean `(p.1 + p.2) / 2`. -/
@[simp, grind =] theorem borchardtStep_fst (p : ℝ × ℝ) : (borchardtStep p).1 = (p.1 + p.2) / 2 :=
  rfl

/-- Second coordinate of `Real.borchardtStep p` equals `√(((p.1 + p.2) / 2) * p.2)`. -/
@[simp, grind =] theorem borchardtStep_snd (p : ℝ × ℝ) :
    (borchardtStep p).2 = √(((p.1 + p.2) / 2) * p.2) := rfl

/-- The `n`-th iterate of `Real.borchardtStep` starting from `(a, b)`. -/
noncomputable def borchardtSeq (a b : ℝ) (n : ℕ) : ℝ × ℝ := borchardtStep^[n] (a, b)

/-- Definitional expansion of `Real.borchardtSeq` as an iterate of `Real.borchardtStep`. -/
theorem borchardtSeq_def (a b : ℝ) (n : ℕ) : borchardtSeq a b n = borchardtStep^[n] (a, b) := rfl

/-- The zeroth iterate of `Real.borchardtSeq a b` is the initial pair `(a, b)`. -/
@[simp, grind =] theorem borchardtSeq_zero (a b : ℝ) : borchardtSeq a b 0 = (a, b) := rfl

/-- Shifting the Borchardt sequence by one index advances the initial pair by one Borchardt step. -/
theorem borchardtSeq_succ (a b : ℝ) (n : ℕ) :
    borchardtSeq a b (n + 1) = borchardtSeq ((a + b) / 2) √(((a + b) / 2) * b) n := by
  rw [borchardtSeq_def, Function.iterate_succ_apply, borchardtStep_def, borchardtSeq_def]

/-- Pointwise recurrence for the `(n + 1)`-st Borchardt iterate in terms of the `n`-th iterate. -/
theorem borchardtSeq_succ' (a b : ℝ) (n : ℕ) :
    borchardtSeq a b (n + 1) = borchardtStep (borchardtSeq a b n) := by
  rw [borchardtSeq_def, Function.iterate_succ_apply', borchardtSeq_def]

/-- **Borchardt's mean** of `a` and `b`, defined as the limit of the arithmetic coordinate of
`Real.borchardtSeq a b`. -/
noncomputable def borchardtMean (a b : ℝ) : ℝ :=
  limUnder atTop (fun n ↦ (borchardtSeq a b n).1)

/-- Definitional expansion of `Real.borchardtMean` as a limit along `Filter.atTop`. -/
theorem borchardtMean_def (a b : ℝ) :
    borchardtMean a b = limUnder atTop (fun n ↦ (borchardtSeq a b n).1) := rfl

end Defs

/-! ### Monotone sandwich, geometric contraction, convergence, and invariance properties -/

section Convergence

private lemma borchardtStep_nonneg {p : ℝ × ℝ} (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) :
    0 ≤ (borchardtStep p).1 ∧ 0 ≤ (borchardtStep p).2 :=
  ⟨by simp only [borchardtStep_fst]; positivity,
    by simp only [borchardtStep_snd]; exact sqrt_nonneg _⟩

/-- Both coordinates of `Real.borchardtSeq a b n` are nonnegative whenever `0 ≤ a` and `0 ≤ b`. -/
theorem borchardtSeq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ (borchardtSeq a b n).1 ∧ 0 ≤ (borchardtSeq a b n).2 := by
  induction n with
  | zero => exact ⟨ha, hb⟩
  | succ n ih => rw [borchardtSeq_succ']; exact borchardtStep_nonneg ih.1 ih.2

/-- Nonnegativity of the first coordinate of `Real.borchardtSeq a b n`. -/
theorem borchardtSeq_fst_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ (borchardtSeq a b n).1 := (borchardtSeq_nonneg ha hb n).1

/-- Nonnegativity of the second coordinate of `Real.borchardtSeq a b n`. -/
theorem borchardtSeq_snd_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ (borchardtSeq a b n).2 := (borchardtSeq_nonneg ha hb n).2

private lemma borchardtStep_sandwich_of_le {p : ℝ × ℝ} (hp1 : 0 ≤ p.1) (hle : p.1 ≤ p.2) :
    p.1 ≤ (borchardtStep p).1 ∧ (borchardtStep p).1 ≤ (borchardtStep p).2 ∧
      (borchardtStep p).2 ≤ p.2 := by
  have hp2 : 0 ≤ p.2 := hp1.trans hle
  have ha' : 0 ≤ (p.1 + p.2) / 2 := by positivity
  refine ⟨by simp only [borchardtStep_fst]; linarith, ?_, ?_⟩
  · simp only [borchardtStep_fst, borchardtStep_snd]
    exact le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) ha')
  · simp only [borchardtStep_snd]
    exact sqrt_le_iff.mpr ⟨hp2, by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hp2⟩

private lemma borchardtStep_sandwich_of_ge {p : ℝ × ℝ} (hp2 : 0 ≤ p.2) (hge : p.2 ≤ p.1) :
    p.2 ≤ (borchardtStep p).2 ∧ (borchardtStep p).2 ≤ (borchardtStep p).1 ∧
      (borchardtStep p).1 ≤ p.1 := by
  have hp1 : 0 ≤ p.1 := hp2.trans hge
  have ha' : 0 ≤ (p.1 + p.2) / 2 := by positivity
  refine ⟨?_, ?_, by simp only [borchardtStep_fst]; linarith⟩
  · simp only [borchardtStep_snd]
    exact le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hp2)
  · simp only [borchardtStep_fst, borchardtStep_snd]
    exact sqrt_le_iff.mpr ⟨ha', by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) ha'⟩

/-- When `0 ≤ a` and `a ≤ b`, every Borchardt iterate satisfies `(borchardtSeq a b n).1 ≤
(borchardtSeq a b n).2`. -/
theorem borchardtSeq_fst_le_snd_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (borchardtSeq a b n).1 ≤ (borchardtSeq a b n).2 := by
  induction n with
  | zero => exact hab
  | succ n ih => exact borchardtSeq_succ' a b n ▸
      (borchardtStep_sandwich_of_le (borchardtSeq_fst_nonneg ha (ha.trans hab) n) ih).2.1

/-- When `0 ≤ a` and `a ≤ b`, the first coordinate of `Real.borchardtSeq a b` is monotone. -/
theorem monotone_borchardtSeq_fst_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Monotone (fun n ↦ (borchardtSeq a b n).1) :=
  monotone_nat_of_le_succ fun n ↦ borchardtSeq_succ' a b n ▸ (borchardtStep_sandwich_of_le
    (borchardtSeq_fst_nonneg ha (ha.trans hab) n) (borchardtSeq_fst_le_snd_of_le ha hab n)).1

/-- When `0 ≤ a` and `a ≤ b`, the second coordinate of `Real.borchardtSeq a b` is antitone. -/
theorem antitone_borchardtSeq_snd_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Antitone (fun n ↦ (borchardtSeq a b n).2) :=
  antitone_nat_of_succ_le fun n ↦ borchardtSeq_succ' a b n ▸ (borchardtStep_sandwich_of_le
    (borchardtSeq_fst_nonneg ha (ha.trans hab) n) (borchardtSeq_fst_le_snd_of_le ha hab n)).2.2

/-- Lower bound on the first Borchardt coordinate when `0 ≤ a` and `a ≤ b`. -/
theorem le_borchardtSeq_fst_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    a ≤ (borchardtSeq a b n).1 := by
  simpa using monotone_borchardtSeq_fst_of_le ha hab (Nat.zero_le n)

/-- Upper bound on the second Borchardt coordinate when `0 ≤ a` and `a ≤ b`. -/
theorem borchardtSeq_snd_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (borchardtSeq a b n).2 ≤ b := by
  simpa using antitone_borchardtSeq_snd_of_le ha hab (Nat.zero_le n)

/-- Complete monotone sandwich of `Real.borchardtSeq a b` for `0 ≤ a` and `a ≤ b`. -/
theorem borchardtSeq_sandwich_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n m : ℕ) :
    a ≤ (borchardtSeq a b n).1 ∧ (borchardtSeq a b n).1 ≤ (borchardtSeq a b m).2 ∧
      (borchardtSeq a b m).2 ≤ b := by
  refine ⟨le_borchardtSeq_fst_of_le ha hab n, ?_, borchardtSeq_snd_le_of_le ha hab m⟩
  rcases le_total n m with hnm | hmn
  · exact (monotone_borchardtSeq_fst_of_le ha hab hnm).trans
      (borchardtSeq_fst_le_snd_of_le ha hab m)
  · exact (borchardtSeq_fst_le_snd_of_le ha hab n).trans
      (antitone_borchardtSeq_snd_of_le ha hab hmn)

/-- When `0 ≤ b` and `b ≤ a`, every Borchardt iterate satisfies `(borchardtSeq a b n).2 ≤
(borchardtSeq a b n).1`. -/
theorem borchardtSeq_snd_le_fst_of_ge {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (n : ℕ) :
    (borchardtSeq a b n).2 ≤ (borchardtSeq a b n).1 := by
  induction n with
  | zero => exact hba
  | succ n ih => exact borchardtSeq_succ' a b n ▸
      (borchardtStep_sandwich_of_ge (borchardtSeq_snd_nonneg (hb.trans hba) hb n) ih).2.1

/-- When `0 ≤ b` and `b ≤ a`, the first coordinate of `Real.borchardtSeq a b` is antitone. -/
theorem antitone_borchardtSeq_fst_of_ge {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    Antitone (fun n ↦ (borchardtSeq a b n).1) :=
  antitone_nat_of_succ_le fun n ↦ borchardtSeq_succ' a b n ▸ (borchardtStep_sandwich_of_ge
    (borchardtSeq_snd_nonneg (hb.trans hba) hb n) (borchardtSeq_snd_le_fst_of_ge hb hba n)).2.2

/-- When `0 ≤ b` and `b ≤ a`, the second coordinate of `Real.borchardtSeq a b` is monotone. -/
theorem monotone_borchardtSeq_snd_of_ge {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    Monotone (fun n ↦ (borchardtSeq a b n).2) :=
  monotone_nat_of_le_succ fun n ↦ borchardtSeq_succ' a b n ▸ (borchardtStep_sandwich_of_ge
    (borchardtSeq_snd_nonneg (hb.trans hba) hb n) (borchardtSeq_snd_le_fst_of_ge hb hba n)).1

/-- Lower bound on the second Borchardt coordinate when `0 ≤ b` and `b ≤ a`. -/
theorem le_borchardtSeq_snd_of_ge {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (n : ℕ) :
    b ≤ (borchardtSeq a b n).2 := by
  simpa using monotone_borchardtSeq_snd_of_ge hb hba (Nat.zero_le n)

/-- Upper bound on the first Borchardt coordinate when `0 ≤ b` and `b ≤ a`. -/
theorem borchardtSeq_fst_le_of_ge {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (n : ℕ) :
    (borchardtSeq a b n).1 ≤ a := by
  simpa using antitone_borchardtSeq_fst_of_ge hb hba (Nat.zero_le n)

/-- Complete monotone sandwich of `Real.borchardtSeq a b` for `0 ≤ b` and `b ≤ a`. -/
theorem borchardtSeq_sandwich_of_ge {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (n m : ℕ) :
    b ≤ (borchardtSeq a b n).2 ∧ (borchardtSeq a b n).2 ≤ (borchardtSeq a b m).1 ∧
      (borchardtSeq a b m).1 ≤ a := by
  refine ⟨le_borchardtSeq_snd_of_ge hb hba n, ?_, borchardtSeq_fst_le_of_ge hb hba m⟩
  rcases le_total n m with hnm | hmn
  · exact (monotone_borchardtSeq_snd_of_ge hb hba hnm).trans
      (borchardtSeq_snd_le_fst_of_ge hb hba m)
  · exact (borchardtSeq_snd_le_fst_of_ge hb hba n).trans
      (antitone_borchardtSeq_fst_of_ge hb hba hmn)

private lemma borchardtStep_strict_of_lt {p : ℝ × ℝ} (hp1 : 0 ≤ p.1) (hlt : p.1 < p.2) :
    p.1 < (borchardtStep p).1 ∧ (borchardtStep p).1 < (borchardtStep p).2 ∧
      (borchardtStep p).2 < p.2 := by
  have hp2 : 0 < p.2 := hp1.trans_lt hlt
  have ha' : 0 < (p.1 + p.2) / 2 := by linarith
  exact ⟨by simp only [borchardtStep_fst]; linarith,
    by simp only [borchardtStep_fst, borchardtStep_snd]
       exact lt_sqrt_of_sq_lt (by rw [sq]; exact mul_lt_mul_of_pos_left (by linarith) ha'),
    by simp only [borchardtStep_snd]
       exact (sqrt_lt' hp2).mpr (by rw [sq]; exact mul_lt_mul_of_pos_right (by linarith) hp2)⟩

private lemma borchardtStep_strict_of_gt {p : ℝ × ℝ} (hp2 : 0 < p.2) (hgt : p.2 < p.1) :
    p.2 < (borchardtStep p).2 ∧ (borchardtStep p).2 < (borchardtStep p).1 ∧
      (borchardtStep p).1 < p.1 := by
  have ha' : 0 < (p.1 + p.2) / 2 := by linarith
  exact ⟨by simp only [borchardtStep_snd]
            exact lt_sqrt_of_sq_lt (by rw [sq]; exact mul_lt_mul_of_pos_right (by linarith) hp2),
    by simp only [borchardtStep_fst, borchardtStep_snd]
       exact (sqrt_lt' ha').mpr (by rw [sq]; exact mul_lt_mul_of_pos_left (by linarith) ha'),
    by simp only [borchardtStep_fst]; linarith⟩

/-- When `0 ≤ a` and `a < b`, every Borchardt iterate satisfies `(borchardtSeq a b n).1 <
(borchardtSeq a b n).2`. -/
theorem borchardtSeq_fst_lt_snd_of_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (n : ℕ) :
    (borchardtSeq a b n).1 < (borchardtSeq a b n).2 := by
  induction n with
  | zero => exact hab
  | succ n ih => exact borchardtSeq_succ' a b n ▸
      (borchardtStep_strict_of_lt (borchardtSeq_fst_nonneg ha (ha.trans hab.le) n) ih).2.1

/-- Strict one-step sandwich `a_n < a_{n+1} < b_{n+1} < b_n` when `0 ≤ a` and `a < b`. -/
theorem borchardtSeq_strict_step_of_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (n : ℕ) :
    (borchardtSeq a b n).1 < (borchardtSeq a b (n + 1)).1 ∧
      (borchardtSeq a b (n + 1)).1 < (borchardtSeq a b (n + 1)).2 ∧
      (borchardtSeq a b (n + 1)).2 < (borchardtSeq a b n).2 :=
  borchardtSeq_succ' a b n ▸ borchardtStep_strict_of_lt
    (borchardtSeq_fst_nonneg ha (ha.trans hab.le) n) (borchardtSeq_fst_lt_snd_of_lt ha hab n)

/-- Strict monotonicity of `(borchardtSeq a b ·).1` when `0 ≤ a` and `a < b`. -/
theorem strictMono_borchardtSeq_fst_of_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    StrictMono (fun n ↦ (borchardtSeq a b n).1) :=
  strictMono_nat_of_lt_succ fun n ↦ (borchardtSeq_strict_step_of_lt ha hab n).1

/-- Strict antitonicity of `(borchardtSeq a b ·).2` when `0 ≤ a` and `a < b`. -/
theorem strictAnti_borchardtSeq_snd_of_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    StrictAnti (fun n ↦ (borchardtSeq a b n).2) :=
  strictAnti_nat_of_succ_lt fun n ↦ (borchardtSeq_strict_step_of_lt ha hab n).2.2

private lemma borchardtSeq_snd_lt_fst_of_gt {a b : ℝ} (hb : 0 < b) (hba : b < a) (n : ℕ) :
    (borchardtSeq a b n).2 < (borchardtSeq a b n).1 := by
  induction n with
  | zero => exact hba
  | succ n ih => exact borchardtSeq_succ' a b n ▸ (borchardtStep_strict_of_gt
      (hb.trans_le (le_borchardtSeq_snd_of_ge hb.le hba.le n)) ih).2.1

/-- Strict one-step sandwich `b_n < b_{n+1} < a_{n+1} < a_n` when `0 < b` and `b < a`. -/
theorem borchardtSeq_strict_step_of_gt {a b : ℝ} (hb : 0 < b) (hba : b < a) (n : ℕ) :
    (borchardtSeq a b n).2 < (borchardtSeq a b (n + 1)).2 ∧
      (borchardtSeq a b (n + 1)).2 < (borchardtSeq a b (n + 1)).1 ∧
      (borchardtSeq a b (n + 1)).1 < (borchardtSeq a b n).1 :=
  borchardtSeq_succ' a b n ▸ borchardtStep_strict_of_gt
    (hb.trans_le (le_borchardtSeq_snd_of_ge hb.le hba.le n))
    (borchardtSeq_snd_lt_fst_of_gt hb hba n)

/-- Strict antitonicity of `(borchardtSeq a b ·).1` when `0 < b` and `b < a`. -/
theorem strictAnti_borchardtSeq_fst_of_gt {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    StrictAnti (fun n ↦ (borchardtSeq a b n).1) :=
  strictAnti_nat_of_succ_lt fun n ↦ (borchardtSeq_strict_step_of_gt hb hba n).2.2

/-- Strict monotonicity of `(borchardtSeq a b ·).2` when `0 < b` and `b < a`. -/
theorem strictMono_borchardtSeq_snd_of_gt {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    StrictMono (fun n ↦ (borchardtSeq a b n).2) :=
  strictMono_nat_of_lt_succ fun n ↦ (borchardtSeq_strict_step_of_gt hb hba n).1

/-- Single-step contraction of Borchardt's map on the nonnegative quadrant:
`|(borchardtStep p).1 - (borchardtStep p).2| ≤ |p.1 - p.2| / 2`. -/
theorem abs_borchardtStep_fst_sub_snd_le {p : ℝ × ℝ} (hp1 : 0 ≤ p.1) (hp2 : 0 ≤ p.2) :
    |(borchardtStep p).1 - (borchardtStep p).2| ≤ |p.1 - p.2| / 2 := by
  rcases le_total p.1 p.2 with hle | hge
  · obtain ⟨_, h2, h3⟩ := borchardtStep_sandwich_of_le hp1 hle
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hle), borchardtStep_fst]
    linarith
  · obtain ⟨h1, h2, _⟩ := borchardtStep_sandwich_of_ge hp2 hge
    rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr hge), borchardtStep_fst]
    linarith

/-- Geometric contraction of the coordinate gap along Borchardt's iteration:
`|(borchardtSeq a b n).1 - (borchardtSeq a b n).2| ≤ |a - b| / 2 ^ n`. -/
theorem abs_borchardtSeq_fst_sub_snd_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    |(borchardtSeq a b n).1 - (borchardtSeq a b n).2| ≤ |a - b| / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [borchardtSeq_succ', pow_succ, ← div_div]
    obtain ⟨h1, h2⟩ := borchardtSeq_nonneg ha hb n
    exact (abs_borchardtStep_fst_sub_snd_le h1 h2).trans (div_le_div_of_nonneg_right ih zero_le_two)

/-- The coordinate difference `(borchardtSeq a b n).1 - (borchardtSeq a b n).2` tends to `0`. -/
theorem tendsto_borchardtSeq_fst_sub_snd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun n ↦ (borchardtSeq a b n).1 - (borchardtSeq a b n).2) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ |a - b| / 2 ^ n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using (tendsto_const_nhds (x := |a - b|)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpow)
  simpa [Real.norm_eq_abs] using abs_borchardtSeq_fst_sub_snd_le ha hb n

/-- The first coordinate of `Real.borchardtSeq a b` converges to `Real.borchardtMean a b` for all
nonnegative inputs `0 ≤ a` and `0 ≤ b`. -/
theorem tendsto_borchardtSeq_fst {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun n ↦ (borchardtSeq a b n).1) atTop (𝓝 (borchardtMean a b)) := by
  rcases le_total a b with hab | hba
  · have ht := tendsto_atTop_ciSup (monotone_borchardtSeq_fst_of_le ha hab)
      ⟨b, forall_mem_range.mpr fun n ↦ (borchardtSeq_sandwich_of_le ha hab n 0).2.1.trans
        (borchardtSeq_snd_le_of_le ha hab 0)⟩
    rwa [borchardtMean_def, ht.limUnder_eq]
  · have ht := tendsto_atTop_ciInf (antitone_borchardtSeq_fst_of_ge hb hba)
      ⟨b, forall_mem_range.mpr fun n ↦ (le_borchardtSeq_snd_of_ge hb hba 0).trans
        (borchardtSeq_sandwich_of_ge hb hba 0 n).2.1⟩
    rwa [borchardtMean_def, ht.limUnder_eq]

/-- The second coordinate of `Real.borchardtSeq a b` also converges to `Real.borchardtMean a b` for
all nonnegative inputs `0 ≤ a` and `0 ≤ b`. -/
theorem tendsto_borchardtSeq_snd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun n ↦ (borchardtSeq a b n).2) atTop (𝓝 (borchardtMean a b)) := by
  simpa [sub_sub_cancel] using
    (tendsto_borchardtSeq_fst ha hb).sub (tendsto_borchardtSeq_fst_sub_snd ha hb)

/-- Nonnegativity of `Real.borchardtMean a b` for `0 ≤ a` and `0 ≤ b`. -/
theorem borchardtMean_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ borchardtMean a b :=
  ge_of_tendsto' (tendsto_borchardtSeq_fst ha hb) (borchardtSeq_fst_nonneg ha hb)

/-- Lower sandwich bound `(borchardtSeq a b n).1 ≤ borchardtMean a b` when `0 ≤ a` and `a ≤ b`. -/
theorem borchardtSeq_fst_le_borchardtMean_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (borchardtSeq a b n).1 ≤ borchardtMean a b :=
  (monotone_borchardtSeq_fst_of_le ha hab).ge_of_tendsto
    (tendsto_borchardtSeq_fst ha (ha.trans hab)) n

/-- Upper sandwich bound `borchardtMean a b ≤ (borchardtSeq a b n).2` when `0 ≤ a` and `a ≤ b`. -/
theorem borchardtMean_le_borchardtSeq_snd_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    borchardtMean a b ≤ (borchardtSeq a b n).2 :=
  (antitone_borchardtSeq_snd_of_le ha hab).le_of_tendsto
    (tendsto_borchardtSeq_snd ha (ha.trans hab)) n

/-- Lower sandwich bound `(borchardtSeq a b n).2 ≤ borchardtMean a b` when `0 ≤ b` and `b ≤ a`. -/
theorem borchardtSeq_snd_le_borchardtMean_of_ge {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (n : ℕ) :
    (borchardtSeq a b n).2 ≤ borchardtMean a b :=
  (monotone_borchardtSeq_snd_of_ge hb hba).ge_of_tendsto
    (tendsto_borchardtSeq_snd (hb.trans hba) hb) n

/-- Upper sandwich bound `borchardtMean a b ≤ (borchardtSeq a b n).1` when `0 ≤ b` and `b ≤ a`. -/
theorem borchardtMean_le_borchardtSeq_fst_of_ge {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (n : ℕ) :
    borchardtMean a b ≤ (borchardtSeq a b n).1 :=
  (antitone_borchardtSeq_fst_of_ge hb hba).le_of_tendsto
    (tendsto_borchardtSeq_fst (hb.trans hba) hb) n

/-- One-step invariance of Borchardt's mean: advancing `(a, b)` by one Borchardt step leaves
`Real.borchardtMean` unchanged. -/
theorem borchardtMean_step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    borchardtMean ((a + b) / 2) √(((a + b) / 2) * b) = borchardtMean a b := by
  have ht1 := tendsto_borchardtSeq_fst (by positivity : 0 ≤ (a + b) / 2)
    (sqrt_nonneg (((a + b) / 2) * b))
  have ht2 := (tendsto_borchardtSeq_fst ha hb).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique ht1 (ht2.congr fun n ↦ by rw [Function.comp_apply, borchardtSeq_succ])

/-- Multi-step invariance of Borchardt's mean along `Real.borchardtSeq`. -/
theorem borchardtMean_borchardtSeq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    borchardtMean (borchardtSeq a b n).1 (borchardtSeq a b n).2 = borchardtMean a b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [borchardtSeq_succ']
    obtain ⟨h1, h2⟩ := borchardtSeq_nonneg ha hb n
    exact (borchardtMean_step h1 h2).trans ih

/-- Diagonal evaluation: `borchardtMean a a = a` for `0 ≤ a`. -/
@[simp] theorem borchardtMean_self {a : ℝ} (ha : 0 ≤ a) : borchardtMean a a = a :=
  le_antisymm (by simpa using borchardtMean_le_borchardtSeq_snd_of_le ha le_rfl 0)
    (by simpa using borchardtSeq_fst_le_borchardtMean_of_le ha le_rfl 0)

/-- Right-zero evaluation: `borchardtMean a 0 = 0` for `0 ≤ a`. -/
@[simp] theorem borchardtMean_zero_right {a : ℝ} (ha : 0 ≤ a) : borchardtMean a 0 = 0 := by
  have hsnd : ∀ n : ℕ, (borchardtSeq a 0 (n + 1)).2 = 0 := fun n ↦ by
    induction n with
    | zero => simp [borchardtSeq_succ']
    | succ m ihm => rw [borchardtSeq_succ', borchardtStep_snd, ihm, mul_zero, sqrt_zero]
  have ht := (tendsto_borchardtSeq_snd ha le_rfl).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique (ht.congr fun n ↦ by simp [hsnd n]) tendsto_const_nhds

/-- Positive `1`-homogeneity of Borchardt's sequence: scaling `(a, b)` by `0 ≤ c` scales every
iterate by `c`. -/
theorem borchardtSeq_mul_left {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) (n : ℕ) :
    borchardtSeq (c * a) (c * b) n =
      (c * (borchardtSeq a b n).1, c * (borchardtSeq a b n).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [borchardtSeq_succ', ih, borchardtSeq_succ']
    ext
    · simp only [borchardtStep_fst]; ring
    · simp only [borchardtStep_snd]
      rw [show (c * (borchardtSeq a b n).1 + c * (borchardtSeq a b n).2) / 2 *
          (c * (borchardtSeq a b n).2) = c ^ 2 * (((borchardtSeq a b n).1 +
            (borchardtSeq a b n).2) / 2 * (borchardtSeq a b n).2) by ring,
        sqrt_sq_mul, abs_of_nonneg hc]

/-- Positive `1`-homogeneity of Borchardt's mean: `borchardtMean (c * a) (c * b) =
c * borchardtMean a b` for `0 ≤ c`, `0 ≤ a`, `0 ≤ b`. -/
theorem borchardtMean_mul_left {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    borchardtMean (c * a) (c * b) = c * borchardtMean a b :=
  tendsto_nhds_unique (tendsto_borchardtSeq_fst (mul_nonneg hc ha) (mul_nonneg hc hb))
    (((tendsto_borchardtSeq_fst ha hb).const_mul c).congr fun n ↦ by
      rw [borchardtSeq_mul_left hc a b n])

/-- Coordinatewise monotonicity of `Real.borchardtSeq` on the nonnegative quadrant. -/
theorem borchardtSeq_mono {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂)
    (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (n : ℕ) :
    (borchardtSeq a₁ b₁ n).1 ≤ (borchardtSeq a₂ b₂ n).1 ∧
      (borchardtSeq a₁ b₁ n).2 ≤ (borchardtSeq a₂ b₂ n).2 := by
  induction n with
  | zero => exact ⟨ha, hb⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := borchardtSeq_nonneg ha₁ hb₁ n
    rw [borchardtSeq_succ', borchardtSeq_succ']
    refine ⟨by simp only [borchardtStep_fst]; linarith [ih.1, ih.2], ?_⟩
    simp only [borchardtStep_snd]
    exact sqrt_le_sqrt (mul_le_mul (by linarith [ih.1, ih.2]) ih.2 h2
      (by linarith [h1, h2, ih.1, ih.2]))

/-- Joint monotonicity of Borchardt's mean on the nonnegative quadrant. -/
theorem borchardtMean_mono {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂)
    (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    borchardtMean a₁ b₁ ≤ borchardtMean a₂ b₂ :=
  le_of_tendsto_of_tendsto' (tendsto_borchardtSeq_fst ha₁ hb₁)
    (tendsto_borchardtSeq_fst (ha₁.trans ha) (hb₁.trans hb))
    fun n ↦ (borchardtSeq_mono ha₁ ha hb₁ hb n).1

/-- Strict positivity of `Real.borchardtMean a b` whenever `0 ≤ a` and `0 < b`. -/
theorem borchardtMean_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 < borchardtMean a b := by
  rcases le_total a b with hab | hba
  · refine lt_of_lt_of_le ?_ (borchardtSeq_fst_le_borchardtMean_of_le ha hab 1)
    simp only [borchardtSeq_succ', borchardtSeq_zero, borchardtStep_fst]; linarith
  · exact hb.trans_le (by simpa using borchardtSeq_snd_le_borchardtMean_of_ge hb.le hba 0)

end Convergence

/-! ### The Schwab–Borchardt Closed-Form Theorem -/

section ClosedForm

private lemma tendsto_two_pow_mul_div_deriv {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : HasDerivAt f 1 0) (u : ℝ) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * f (u / 2 ^ n)) atTop (𝓝 u) := by
  by_cases hu : u = 0
  · simp [hu, hf0]
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * f t) (𝓝[≠] 0) (𝓝 1) := by
    simpa [hf0] using (hasDerivAt_iff_tendsto_slope_zero.mp hderiv)
  have hpow0 : Tendsto (fun n : ℕ ↦ u / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, ← inv_pow] using (tendsto_const_nhds (x := u)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
  have hpow : Tendsto (fun n : ℕ ↦ u / (2 : ℝ) ^ n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow0
      (Eventually.of_forall fun n ↦ div_ne_zero hu (by positivity))
  have hcomp : Tendsto (fun n : ℕ ↦ u * ((u / (2 : ℝ) ^ n)⁻¹ * f (u / 2 ^ n))) atTop (𝓝 u) := by
    simpa [mul_one] using (hslope.comp hpow).const_mul u
  exact hcomp.congr fun n ↦ by field_simp [hu]

private lemma borchardtSeq_cos_invariant {r θ : ℝ} (hr : 0 ≤ r) (hθ0 : 0 ≤ θ) (hθpi : θ ≤ π)
    (n : ℕ) :
    r * sin θ = (borchardtSeq (r * cos θ) r n).2 * ((2 : ℝ) ^ n * sin (θ / 2 ^ n)) ∧
      (borchardtSeq (r * cos θ) r n).1 = (borchardtSeq (r * cos θ) r n).2 * cos (θ / 2 ^ n) ∧
      (borchardtSeq (r * cos θ) r n).2 = r * ∏ k ∈ Finset.range n, cos (θ / 2 ^ (k + 1)) := by
  induction n generalizing r θ with
  | zero => simp
  | succ n ih =>
    have hc : cos (θ / 2) = √((1 + cos θ) / 2) := cos_half (by linarith) hθpi
    have hstep2 : √(((r * cos θ + r) / 2) * r) = r * cos (θ / 2) := by
      rw [show ((r * cos θ + r) / 2) * r = r ^ 2 * ((1 + cos θ) / 2) by ring,
        sqrt_sq_mul, abs_of_nonneg hr, ← hc]
    have hstep1 : (r * cos θ + r) / 2 = (r * cos (θ / 2)) * cos (θ / 2) := by
      have hsq : cos (θ / 2) ^ 2 = (1 + cos θ) / 2 := by
        rw [hc, sq_sqrt (by linarith [neg_one_le_cos θ])]
      calc (r * cos θ + r) / 2 = r * ((1 + cos θ) / 2) := by ring
        _ = (r * cos (θ / 2)) * cos (θ / 2) := by rw [← hsq]; ring
    rw [borchardtSeq_succ, hstep2, hstep1]
    obtain ⟨ih1, ih2, ih3⟩ := ih (r := r * cos (θ / 2)) (θ := θ / 2)
      (mul_nonneg hr (hc ▸ sqrt_nonneg _)) (by positivity) (by linarith)
    rw [div_div, ← pow_succ'] at ih1 ih2
    refine ⟨?_, ih2, ?_⟩
    · have hsin2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
        conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
        exact sin_two_mul (θ / 2)
      calc r * sin θ = (r * cos (θ / 2)) * sin (θ / 2) * 2 := by rw [hsin2]; ring
        _ = _ := by rw [ih1, pow_succ]; ring
    · rw [ih3, Finset.prod_range_succ' (fun k ↦ cos (θ / 2 ^ (k + 1))) n, pow_one]
      simp_rw [div_div, ← pow_succ']; ring

private lemma cosh_half_eq_sqrt (u : ℝ) : cosh (u / 2) = √((1 + cosh u) / 2) := by
  have hsq : cosh (u / 2) ^ 2 = (1 + cosh u) / 2 := by
    have h2 : cosh u = cosh (2 * (u / 2)) := by congr 1; ring
    linarith [cosh_sq_sub_sinh_sq (u / 2), cosh_two_mul (u / 2), h2]
  rw [← hsq, sqrt_sq (cosh_pos _).le]

private lemma borchardtSeq_cosh_invariant {r u : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    r * sinh u = (borchardtSeq (r * cosh u) r n).2 * ((2 : ℝ) ^ n * sinh (u / 2 ^ n)) ∧
      (borchardtSeq (r * cosh u) r n).1 =
        (borchardtSeq (r * cosh u) r n).2 * cosh (u / 2 ^ n) := by
  induction n generalizing r u with
  | zero => simp
  | succ n ih =>
    have hcosh_half : cosh (u / 2) = √((1 + cosh u) / 2) := cosh_half_eq_sqrt u
    have hstep2 : √(((r * cosh u + r) / 2) * r) = r * cosh (u / 2) := by
      rw [show ((r * cosh u + r) / 2) * r = r ^ 2 * ((1 + cosh u) / 2) by ring,
        sqrt_sq_mul, abs_of_nonneg hr, ← hcosh_half]
    have hstep1 : (r * cosh u + r) / 2 = (r * cosh (u / 2)) * cosh (u / 2) := by
      have hsq : cosh (u / 2) ^ 2 = (1 + cosh u) / 2 := by rw [hcosh_half, sq_sqrt (by positivity)]
      calc (r * cosh u + r) / 2 = r * ((1 + cosh u) / 2) := by ring
        _ = (r * cosh (u / 2)) * cosh (u / 2) := by rw [← hsq]; ring
    rw [borchardtSeq_succ, hstep2, hstep1]
    obtain ⟨ih1, ih2⟩ := ih (r := r * cosh (u / 2)) (u := u / 2) (mul_nonneg hr (cosh_pos _).le)
    rw [div_div, ← pow_succ'] at ih1 ih2
    refine ⟨?_, ih2⟩
    have hsinh2 : sinh u = 2 * sinh (u / 2) * cosh (u / 2) := by
      conv_lhs => rw [show u = 2 * (u / 2) by ring]
      exact sinh_two_mul (u / 2)
    calc r * sinh u = (r * cosh (u / 2)) * sinh (u / 2) * 2 := by rw [hsinh2]; ring
      _ = (borchardtSeq (r * cosh (u / 2) * cosh (u / 2)) (r * cosh (u / 2)) n).2 *
            ((2 : ℝ) ^ (n + 1) * sinh (u / 2 ^ (n + 1))) := by rw [ih1, pow_succ]; ring

/-- Circular parametric form of Borchardt's mean: for `0 ≤ r` and `θ ∈ (0, π / 2]`,
`borchardtMean (r * cos θ) r = r * sin θ / θ`. -/
theorem borchardtMean_mul_cos {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Ioc 0 (π / 2)) :
    borchardtMean (r * cos θ) r = r * sin θ / θ := by
  have hcos_nn : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hd_sin : HasDerivAt sin 1 0 := by simpa [cos_zero] using hasDerivAt_sin 0
  have ht_prod := (tendsto_borchardtSeq_snd (mul_nonneg hr hcos_nn) hr).mul
    (tendsto_two_pow_mul_div_deriv sin_zero hd_sin θ)
  have hconst := ht_prod.congr fun n ↦
    (borchardtSeq_cos_invariant hr hθ.1.le (by linarith [hθ.2, pi_pos]) n).1.symm
  exact (eq_div_iff hθ.1.ne').mpr (tendsto_nhds_unique tendsto_const_nhds hconst).symm

/-- Hyperbolic parametric form of Borchardt's mean: for `0 ≤ r` and `0 < u`,
`borchardtMean (r * cosh u) r = r * sinh u / u`. -/
theorem borchardtMean_mul_cosh {r u : ℝ} (hr : 0 ≤ r) (hu : 0 < u) :
    borchardtMean (r * cosh u) r = r * sinh u / u := by
  have hd_sinh : HasDerivAt sinh 1 0 := by simpa [cosh_zero] using hasDerivAt_sinh 0
  have ht_prod := (tendsto_borchardtSeq_snd (mul_nonneg hr (cosh_pos u).le) hr).mul
    (tendsto_two_pow_mul_div_deriv sinh_zero hd_sinh u)
  have hconst := ht_prod.congr fun n ↦ (borchardtSeq_cosh_invariant hr n).1.symm
  exact (eq_div_iff hu.ne').mpr (tendsto_nhds_unique tendsto_const_nhds hconst).symm

/-- **Schwab–Borchardt Closed-Form Theorem (Circular Regime)**: for `0 ≤ a` and `a < b`,
`borchardtMean a b = √(b ^ 2 - a ^ 2) / arccos (a / b)`. -/
theorem borchardtMean_eq_sqrt_div_arccos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    borchardtMean a b = √(b ^ 2 - a ^ 2) / arccos (a / b) := by
  have hb : 0 < b := ha.trans_lt hab
  set θ : ℝ := arccos (a / b)
  have hdiv_nn : 0 ≤ a / b := div_nonneg ha hb.le
  have hdiv_lt : a / b < 1 := (div_lt_one hb).mpr hab
  have hθ : θ ∈ Ioc 0 (π / 2) := ⟨arccos_pos.mpr hdiv_lt, arccos_le_pi_div_two.mpr hdiv_nn⟩
  have hbcos : b * cos θ = a := by
    rw [cos_arccos (by linarith) hdiv_lt.le, mul_div_cancel₀ a hb.ne']
  have hbsin : b * sin θ = √(b ^ 2 - a ^ 2) := by
    rw [sin_arccos]
    calc b * √(1 - (a / b) ^ 2) = |b| * √(1 - (a / b) ^ 2) := by rw [abs_of_pos hb]
      _ = √(b ^ 2 * (1 - (a / b) ^ 2)) := (sqrt_sq_mul b _).symm
      _ = √(b ^ 2 - a ^ 2) := by congr 1; field_simp [hb.ne']
  calc borchardtMean a b = borchardtMean (b * cos θ) b := by rw [hbcos]
    _ = b * sin θ / θ := borchardtMean_mul_cos hb.le hθ
    _ = √(b ^ 2 - a ^ 2) / θ := by rw [hbsin]

/-- Left-zero specialization of Schwab–Borchardt: for `0 < b`, `borchardtMean 0 b = 2 * b / π`. -/
theorem borchardtMean_zero_left {b : ℝ} (hb : 0 < b) :
    borchardtMean 0 b = 2 * b / π := by
  rw [borchardtMean_eq_sqrt_div_arccos le_rfl hb, zero_div, arccos_zero]
  rw [show √(b ^ 2 - 0 ^ 2) = b by simp [sqrt_sq hb.le]]; ring

/-- **Schwab–Borchardt Closed-Form Theorem (Hyperbolic Regime)**: for `0 < b` and `b < a`,
`borchardtMean a b = √(a ^ 2 - b ^ 2) / arcosh (a / b)`. -/
theorem borchardtMean_eq_sqrt_div_arcosh {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    borchardtMean a b = √(a ^ 2 - b ^ 2) / arcosh (a / b) := by
  set u : ℝ := arcosh (a / b)
  have hdiv_gt : 1 < a / b := (one_lt_div hb).mpr hba
  have hbcosh : b * cosh u = a := by rw [cosh_arcosh hdiv_gt.le, mul_div_cancel₀ a hb.ne']
  have hbsinh : b * sinh u = √(a ^ 2 - b ^ 2) := by
    rw [sinh_arcosh hdiv_gt.le]
    calc b * √((a / b) ^ 2 - 1) = |b| * √((a / b) ^ 2 - 1) := by rw [abs_of_pos hb]
      _ = √(b ^ 2 * ((a / b) ^ 2 - 1)) := (sqrt_sq_mul b _).symm
      _ = √(a ^ 2 - b ^ 2) := by congr 1; field_simp [hb.ne']
  calc borchardtMean a b = borchardtMean (b * cosh u) b := by rw [hbcosh]
    _ = b * sinh u / u := borchardtMean_mul_cosh hb.le (arcosh_pos hdiv_gt)
    _ = √(a ^ 2 - b ^ 2) / u := by rw [hbsinh]

end ClosedForm

/-! ### Carlson's Unified Representations of Elementary Transcendentals -/

section CarlsonTranscendentals

/-- Carlson's Borchardt-mean representation of the natural logarithm: for every `0 < x`,
`log x = (x - 1) / borchardtMean ((1 + x) / 2) √x`. -/
theorem log_eq_sub_div_borchardtMean {x : ℝ} (hx : 0 < x) :
    log x = (x - 1) / borchardtMean ((1 + x) / 2) √x := by
  rcases eq_or_ne x 1 with rfl | hx1
  · simp
  have hs : 0 < √x := sqrt_pos.2 hx
  have hgt : √x < (1 + x) / 2 := by
    have hsq : 0 < (√x - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦
      hx1 (by rw [← sq_sqrt hx.le, h, one_pow]))
    linarith [show (√x - 1) ^ 2 = x - 2 * √x + 1 by
      rw [show (√x - 1) ^ 2 = √x ^ 2 - 2 * √x + 1 by ring, sq_sqrt hx.le]]
  have hexp : exp (log x / 2) = √x := by
    rw [← sq_eq_sq₀ (exp_pos _).le hs.le, sq_sqrt hx.le, sq, ← exp_add, add_halves, exp_log hx]
  have hcosh : cosh (|log x / 2|) = ((1 + x) / 2) / √x := by
    rw [cosh_abs, cosh_eq, exp_neg, hexp]; field_simp [hs.ne']; rw [sq_sqrt hx.le]; ring
  have harcosh : arcosh (((1 + x) / 2) / √x) = |log x| / 2 := by
    rw [← hcosh, arcosh_cosh (abs_nonneg _), abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have hrad : √(((1 + x) / 2) ^ 2 - √x ^ 2) = |x - 1| / 2 := by
    rw [show ((1 + x) / 2) ^ 2 - √x ^ 2 = ((x - 1) / 2) ^ 2 by rw [sq_sqrt hx.le]; ring,
      sqrt_sq_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  rw [borchardtMean_eq_sqrt_div_arcosh hs hgt, hrad, harcosh]
  rcases lt_or_gt_of_ne hx1 with hlt | hgt1
  · have hsub := sub_neg.mpr hlt; have hlog := log_neg hx hlt
    rw [abs_of_neg hsub, abs_of_neg hlog]; field_simp [hsub.ne, hlog.ne]
  · have hsub := sub_pos.mpr hgt1; have hlog := log_pos hgt1
    rw [abs_of_pos hsub, abs_of_pos hlog]; field_simp [hsub.ne', hlog.ne']

/-- Carlson's Borchardt-mean representation of the inverse tangent: for every `x : ℝ`,
`arctan x = x / borchardtMean 1 √(1 + x ^ 2)`. -/
theorem arctan_eq_div_borchardtMean (x : ℝ) :
    arctan x = x / borchardtMean 1 √(1 + x ^ 2) := by
  by_cases hx : x = 0
  · simp [hx]
  have hgt : 1 < √(1 + x ^ 2) := lt_sqrt_of_sq_lt (by linarith [sq_pos_of_ne_zero hx])
  have hrad : √(√(1 + x ^ 2) ^ 2 - 1 ^ 2) = |x| := by
    rw [sq_sqrt (by positivity), one_pow, add_sub_cancel_left, sqrt_sq_eq_abs]
  have harccos : arccos (1 / √(1 + x ^ 2)) = |arctan x| :=
    arccos_eq_of_eq_cos (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [neg_pi_div_two_lt_arctan x, pi_pos],
        by linarith [arctan_lt_pi_div_two x, pi_pos]⟩) (by rw [cos_abs, cos_arctan])
  rw [borchardtMean_eq_sqrt_div_arccos zero_le_one hgt, hrad, harccos]
  rcases lt_or_gt_of_ne hx with hlt | hgt0
  · have hat : arctan x < 0 := by simpa using arctan_strictMono hlt
    rw [abs_of_neg hlt, abs_of_neg hat]; field_simp [hlt.ne, hat.ne]
  · have hat : 0 < arctan x := by simpa using arctan_strictMono hgt0
    rw [abs_of_pos hgt0, abs_of_pos hat]; field_simp [hgt0.ne', hat.ne']

/-- Carlson's Borchardt-mean representation of the inverse sine: for every `x ∈ [-1, 1]`,
`arcsin x = x / borchardtMean √(1 - x ^ 2) 1`. -/
theorem arcsin_eq_div_borchardtMean {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    arcsin x = x / borchardtMean √(1 - x ^ 2) 1 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hsqrt_lt : √(1 - x ^ 2) < 1 := by
    nlinarith [sq_sqrt_one_sub_sq_lt_one hx0, sqrt_nonneg (1 - x ^ 2)]
  have hrad : √(1 ^ 2 - √(1 - x ^ 2) ^ 2) = |x| := by
    rw [sq_sqrt_one_sub_sq (abs_le.mpr hx), one_pow, sub_sub_cancel, sqrt_sq_eq_abs]
  have harccos : arccos (√(1 - x ^ 2) / 1) = |arcsin x| := by
    rw [div_one, ← cos_arcsin, ← cos_abs]
    exact arccos_cos (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [neg_pi_div_two_le_arcsin x, pi_pos],
        by linarith [arcsin_le_pi_div_two x, pi_pos]⟩)
  rw [borchardtMean_eq_sqrt_div_arccos (sqrt_nonneg _) hsqrt_lt, hrad, harccos]
  rcases lt_or_gt_of_ne hx0 with hlt | hgt0
  · have has := arcsin_lt_zero.mpr hlt
    rw [abs_of_neg hlt, abs_of_neg has]; field_simp [hlt.ne, has.ne]
  · have has := arcsin_pos.mpr hgt0
    rw [abs_of_pos hgt0, abs_of_pos has]; field_simp [hgt0.ne', has.ne']

/-- Carlson's Borchardt-mean representation of the inverse cosine: for every `x ∈ [0, 1]`,
`arccos x = √(1 - x ^ 2) / borchardtMean x 1`. -/
theorem arccos_eq_sqrt_div_borchardtMean {x : ℝ} (hx : x ∈ Icc 0 1) :
    arccos x = √(1 - x ^ 2) / borchardtMean x 1 := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · simp
  have harccos_pos : 0 < arccos x := arccos_pos.mpr hlt
  have hrad_pos : 0 < √(1 - x ^ 2) := sqrt_pos.mpr (by nlinarith [hx.1, hlt])
  rw [borchardtMean_eq_sqrt_div_arccos hx.1 hlt, one_pow, div_one]
  field_simp [harccos_pos.ne', hrad_pos.ne']

end CarlsonTranscendentals

/-! ### Comparison with Gauss's AGM and Carlson–Cusa–Huygens–Lazarević Bounds -/

section AgmAndCarlsonBounds

/-- Four-step comparison chain between geometric mean, Gauss's `NNReal.agm`, arithmetic mean, and
Borchardt's mean for `a b : ℝ≥0` with `a ≤ b`. -/
theorem sqrt_le_agm_le_borchardtMean {a b : ℝ≥0} (hab : a ≤ b) :
    √((a : ℝ) * b) ≤ (NNReal.agm a b : ℝ) ∧
      (NNReal.agm a b : ℝ) ≤ ((a : ℝ) + b) / 2 ∧
      ((a : ℝ) + b) / 2 ≤ borchardtMean a b ∧
      borchardtMean a b ≤ b := by
  have ha : (0 : ℝ) ≤ a := a.coe_nonneg
  have hle : (a : ℝ) ≤ b := hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [NNReal.agmSequences_zero, Real.coe_sqrt] using
      NNReal.coe_le_coe.mpr (NNReal.agmSequences_fst_le_agm (x := a) (y := b) 0)
  · simpa [NNReal.agmSequences_zero] using
      NNReal.coe_le_coe.mpr (NNReal.agm_le_agmSequences_snd (x := a) (y := b) 0)
  · simpa [borchardtSeq_succ', borchardtStep_fst] using
      borchardtSeq_fst_le_borchardtMean_of_le ha hle 1
  · simpa using borchardtMean_le_borchardtSeq_snd_of_le ha hle 0

/-- Strict four-step comparison chain between geometric mean, Gauss's `NNReal.agm`, arithmetic mean,
and Borchardt's mean for `0 < a` and `a < b`. -/
theorem sqrt_lt_agm_lt_borchardtMean {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    √(a * b) < (NNReal.agm ⟨a, ha.le⟩ ⟨b, (ha.trans hab).le⟩ : ℝ) ∧
      (NNReal.agm ⟨a, ha.le⟩ ⟨b, (ha.trans hab).le⟩ : ℝ) < (a + b) / 2 ∧
      (a + b) / 2 < borchardtMean a b ∧
      borchardtMean a b < b := by
  have hb : 0 < b := ha.trans hab
  let a₀ : ℝ≥0 := ⟨a, ha.le⟩
  let b₀ : ℝ≥0 := ⟨b, hb.le⟩
  have hne : a₀ ≠ b₀ := fun h ↦ hab.ne (congrArg NNReal.toReal h)
  have ha0 : 0 < a₀ := ha
  have hb0 : 0 < b₀ := hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := NNReal.coe_lt_coe.mpr (NNReal.agmSequences_fst_lt_agm_of_pos_of_ne ha0 hb0 hne 0)
    have hfst : ((NNReal.agmSequences a₀ b₀ 0).1 : ℝ) = √(a * b) := by
      rw [NNReal.agmSequences_zero, Real.coe_sqrt]; rfl
    rwa [hfst] at h
  · have h := NNReal.coe_lt_coe.mpr (NNReal.agm_lt_agmSequences_snd_of_ne (x := a₀) (y := b₀) hne 0)
    have hsnd : ((NNReal.agmSequences a₀ b₀ 0).2 : ℝ) = (a + b) / 2 := by
      rw [NNReal.agmSequences_zero]; push_cast; rfl
    rwa [hsnd] at h
  · simpa [borchardtSeq_succ', borchardtStep_fst] using
      (borchardtSeq_strict_step_of_lt ha.le hab 1).1.trans_le
        (borchardtSeq_fst_le_borchardtMean_of_le ha.le hab.le 2)
  · exact (borchardtMean_le_borchardtSeq_snd_of_le ha.le hab.le 1).trans_lt
      (borchardtSeq_strict_step_of_lt ha.le hab 0).2.2

private lemma pos_two_mul_sq_add_one_sub_three_rpow {c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1) :
    0 < 2 * c ^ 2 + 1 - 3 * c ^ ((4 : ℝ) / 3) := by
  set u := c ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := rpow_pos_of_pos hc _
  have hu3 : u ^ 3 = c := by rw [← rpow_natCast u 3, ← rpow_mul hc.le]; norm_num
  have hu4 : u ^ 4 = c ^ ((4 : ℝ) / 3) := by rw [← rpow_natCast u 4, ← rpow_mul hc.le]; norm_num
  have hu6 : u ^ 6 = c ^ 2 := by rw [show u ^ 6 = (u ^ 3) ^ 2 by ring, hu3]
  have hu1 : u ≠ 1 := fun h ↦ hc1 (by rw [← hu3, h, one_pow])
  rw [← hu6, ← hu4, show 2 * u ^ 6 + 1 - 3 * u ^ 4 =
    (u - 1) ^ 2 * (2 * u ^ 4 + 4 * u ^ 3 + 3 * u ^ 2 + 2 * u + 1) by ring]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hu1)) (by positivity)

private lemma pos_of_zero_eq_and_deriv_pos {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf0 : f 0 = 0) (hcont : ContinuousOn f (Icc 0 b))
    (hderiv : ∀ s ∈ Ioo 0 b, HasDerivAt f (f' s) s ∧ 0 < f' s) : 0 < f b := by
  have hm := strictMonoOn_of_deriv_pos (convex_Icc 0 b) hcont fun s hs ↦ by
    rw [interior_Icc] at hs
    obtain ⟨hd, hp⟩ := hderiv s hs
    rwa [hd.deriv]
  simpa [hf0] using hm ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb

private lemma cusa_huygens_lazarevic_bounds {g c : ℝ → ℝ} {b ε : ℝ} (hb : 0 < b)
    (hg0 : g 0 = 0) (hc0 : c 0 = 1) (hc_cont : Continuous c) (hg_cont : Continuous g)
    (hε2 : ε ^ 2 = 1) (hpyth : ∀ t, c t ^ 2 + ε * g t ^ 2 = 1)
    (hc_pos : ∀ t ∈ Icc 0 b, 0 < c t) (hc_ne : ∀ t ∈ Ioo 0 b, c t ≠ 1)
    (hg_pos : ∀ t ∈ Ioo 0 b, 0 < g t)
    (hdg : ∀ t, HasDerivAt g (c t) t) (hdc : ∀ t, HasDerivAt c (-ε * g t) t) :
    c b ^ ((1 : ℝ) / 3) < g b / b ∧ g b / b < (c b + 2) / 3 := by
  constructor
  · let f : ℝ → ℝ := fun t ↦ g t * c t ^ (-(1 : ℝ) / 3) - t
    have hcont : ContinuousOn f (Icc 0 b) :=
      (hg_cont.continuousOn.mul
        (hc_cont.continuousOn.rpow_const fun t ht ↦ Or.inl (hc_pos t ht).ne')).sub continuousOn_id
    have h0b : 0 < f b := pos_of_zero_eq_and_deriv_pos hb (by simp [f, hg0]) hcont fun t ht ↦ by
      have hct : 0 < c t := hc_pos t ⟨ht.1.le, ht.2.le⟩
      have hd_rpow : HasDerivAt (fun x ↦ c x ^ (-(1 : ℝ) / 3))
          ((-(1 : ℝ) / 3) * c t ^ (-(1 : ℝ) / 3 - 1) * (-ε * g t)) t :=
        (hasDerivAt_rpow_const (Or.inl hct.ne')).comp t (hdc t)
      refine ⟨((hdg t).mul hd_rpow).sub (hasDerivAt_id t), ?_⟩
      have hc43 : c t ^ (-(1 : ℝ) / 3 - 1) * c t ^ ((4 : ℝ) / 3) = 1 := by
        rw [← rpow_add hct]; norm_num
      have hc13 : c t ^ (-(1 : ℝ) / 3) * c t ^ ((4 : ℝ) / 3) = c t := by
        rw [← rpow_add hct]; norm_num
      have hg2 : ε * g t ^ 2 = 1 - c t ^ 2 := by linarith [hpyth t]
      have hpos_c43 : 0 < c t ^ ((4 : ℝ) / 3) := rpow_pos_of_pos hct _
      suffices hmul : 0 < (c t * c t ^ (-(1 : ℝ) / 3) +
          g t * (-(1 : ℝ) / 3 * c t ^ (-(1 : ℝ) / 3 - 1) * (-ε * g t)) - 1) *
            (3 * c t ^ ((4 : ℝ) / 3)) from pos_of_mul_pos_left hmul (by positivity)
      have hexp : (c t * c t ^ (-(1 : ℝ) / 3) +
          g t * (-(1 : ℝ) / 3 * c t ^ (-(1 : ℝ) / 3 - 1) * (-ε * g t)) - 1) *
            (3 * c t ^ ((4 : ℝ) / 3)) = 2 * c t ^ 2 + 1 - 3 * c t ^ ((4 : ℝ) / 3) := by
        linear_combination 3 * c t * hc13 + (ε * g t ^ 2) * hc43 + hg2
      rw [hexp]; exact pos_two_mul_sq_add_one_sub_three_rpow hct (hc_ne t ht)
    have hcb_pos : 0 < c b := hc_pos b ⟨hb.le, le_rfl⟩
    have hrpow_inv : c b ^ (-(1 : ℝ) / 3) * c b ^ ((1 : ℝ) / 3) = 1 := by
      rw [← rpow_add hcb_pos]; norm_num
    rw [lt_div_iff₀ hb]
    calc c b ^ ((1 : ℝ) / 3) * b < c b ^ ((1 : ℝ) / 3) * (g b * c b ^ (-(1 : ℝ) / 3)) :=
          mul_lt_mul_of_pos_left (sub_pos.mp h0b) (rpow_pos_of_pos hcb_pos _)
      _ = g b := by linear_combination g b * hrpow_inv
  · have hq2 : ∀ t ∈ Ioo 0 b, 0 < ε * (g t - t * c t) := fun t ht ↦
      pos_of_zero_eq_and_deriv_pos (f := fun s ↦ ε * (g s - s * c s))
        (f' := fun s ↦ ε * (c s - (1 * c s + s * (-ε * g s))))
        ht.1 (by simp [hg0]) (by fun_prop) fun s hs ↦
        ⟨((hdg s).sub ((hasDerivAt_id s).mul (hdc s))).const_mul ε, by
          have heq : ε * (c s - (1 * c s + s * (-ε * g s))) = s * g s := by
            linear_combination (s * g s) * hε2
          rw [heq]; exact mul_pos hs.1 (hg_pos s ⟨hs.1, hs.2.trans ht.2⟩)⟩
    have hq1 : ∀ t ∈ Ioo 0 b, 0 < 2 - 2 * c t - ε * (t * g t) := fun t ht ↦
      pos_of_zero_eq_and_deriv_pos (f := fun s ↦ 2 - 2 * c s - ε * (s * g s))
        (f' := fun s ↦ 0 - 2 * (-ε * g s) - ε * (1 * g s + s * c s))
        ht.1 (by simp [hc0]) (by fun_prop) fun s hs ↦
        ⟨((hasDerivAt_const s 2).sub ((hdc s).const_mul 2)).sub
          (((hasDerivAt_id s).mul (hdg s)).const_mul ε),
          by linarith [hq2 s ⟨hs.1, hs.2.trans ht.2⟩]⟩
    have hq0 : 0 < b * (c b + 2) - 3 * g b :=
      pos_of_zero_eq_and_deriv_pos (f := fun t ↦ t * (c t + 2) - 3 * g t)
        (f' := fun s ↦ (1 * (c s + 2) + s * (-ε * g s + 0)) - 3 * c s)
        hb (by simp [hg0]) (by fun_prop) fun s hs ↦
        ⟨((hasDerivAt_id s).mul ((hdc s).add (hasDerivAt_const s 2))).sub ((hdg s).const_mul 3),
          by linarith [hq1 s hs]⟩
    rw [div_lt_div_iff₀ hb (by norm_num)]; linarith

private lemma cusa_huygens_lazarevic_trig {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    cos θ ^ ((1 : ℝ) / 3) < sin θ / θ ∧ sin θ / θ < (cos θ + 2) / 3 :=
  cusa_huygens_lazarevic_bounds (ε := 1) hθ.1 sin_zero cos_zero continuous_cos continuous_sin
    (by norm_num) (fun t ↦ by linarith [sin_sq_add_cos_sq t])
    (fun t ht ↦ cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], lt_of_le_of_lt ht.2 hθ.2⟩)
    (fun t ht ↦ by
      have hlt := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [ht.2, hθ.2, pi_pos]) ht.1
      rw [cos_zero] at hlt; exact hlt.ne)
    (fun t ht ↦ sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, hθ.2, pi_pos]))
    hasDerivAt_sin (fun t ↦ by simpa using hasDerivAt_cos t)

private lemma cusa_huygens_lazarevic_hyp {u : ℝ} (hu : 0 < u) :
    cosh u ^ ((1 : ℝ) / 3) < sinh u / u ∧ sinh u / u < (cosh u + 2) / 3 :=
  cusa_huygens_lazarevic_bounds (ε := -1) hu sinh_zero cosh_zero continuous_cosh continuous_sinh
    (by norm_num) (fun t ↦ by linarith [cosh_sq_sub_sinh_sq t])
    (fun t _ ↦ cosh_pos t) (fun t ht ↦ (one_lt_cosh.mpr ht.1.ne').ne')
    (fun _ ht ↦ sinh_pos_iff.mpr ht.1)
    hasDerivAt_sinh (fun t ↦ by simpa using hasDerivAt_cosh t)

private lemma rpow_one_third_mul_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (a * b ^ 2) ^ ((1 : ℝ) / 3) = b * (a / b) ^ ((1 : ℝ) / 3) := by
  rw [show a * b ^ 2 = b ^ (3 : ℕ) * (a / b) by field_simp [hb.ne'],
    mul_rpow (by positivity) (div_nonneg ha hb.le), ← rpow_natCast b 3, ← rpow_mul hb.le]
  norm_num

/-- **Carlson–Cusa–Huygens–Lazarević Strict Inequalities**: for all `0 < a`, `0 < b`, and `a ≠ b`,
`(a * b ^ 2) ^ (1 / 3) < borchardtMean a b < (a + 2 * b) / 3`. -/
theorem rpow_lt_borchardtMean_lt_add_div_three {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) :
    (a * b ^ 2) ^ ((1 : ℝ) / 3) < borchardtMean a b ∧
      borchardtMean a b < (a + 2 * b) / 3 := by
  have hscale : ∀ {c q : ℝ}, c = a / b → borchardtMean a b = b * q →
      c ^ ((1 : ℝ) / 3) < q ∧ q < (c + 2) / 3 →
      (a * b ^ 2) ^ ((1 : ℝ) / 3) < borchardtMean a b ∧ borchardtMean a b < (a + 2 * b) / 3 := by
    rintro c q hc hmean ⟨hl, hu⟩
    have hbc : b * c = a := by rw [hc, mul_div_cancel₀ a hb.ne']
    rw [hmean, rpow_one_third_mul_sq ha.le hb, ← hc]
    exact ⟨mul_lt_mul_of_pos_left hl hb, by
      calc b * q < b * ((c + 2) / 3) := mul_lt_mul_of_pos_left hu hb
        _ = (a + 2 * b) / 3 := by rw [← hbc]; ring⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · set θ : ℝ := arccos (a / b)
    have hdiv_lt : a / b < 1 := (div_lt_one hb).mpr hlt
    have hθ_mem : θ ∈ Ioo 0 (π / 2) :=
      ⟨arccos_pos.mpr hdiv_lt, arccos_lt_pi_div_two.mpr (div_pos ha hb)⟩
    have hcos : cos θ = a / b := cos_arccos (by linarith [div_pos ha hb]) hdiv_lt.le
    refine hscale hcos ?_ (cusa_huygens_lazarevic_trig hθ_mem)
    rw [← show b * cos θ = a by rw [hcos, mul_div_cancel₀ a hb.ne'],
      borchardtMean_mul_cos hb.le ⟨hθ_mem.1, hθ_mem.2.le⟩, mul_div_assoc]
  · set u : ℝ := arcosh (a / b)
    have hdiv_gt : 1 < a / b := (one_lt_div hb).mpr hgt
    have hcosh : cosh u = a / b := cosh_arcosh hdiv_gt.le
    refine hscale hcosh ?_ (cusa_huygens_lazarevic_hyp (arcosh_pos hdiv_gt))
    rw [← show b * cosh u = a by rw [hcosh, mul_div_cancel₀ a hb.ne'],
      borchardtMean_mul_cosh hb.le (arcosh_pos hdiv_gt), mul_div_assoc]

/-- **Carlson–Cusa–Huygens–Lazarević Inequalities**: for all `0 ≤ a` and `0 ≤ b`,
`(a * b ^ 2) ^ (1 / 3) ≤ borchardtMean a b ≤ (a + 2 * b) / 3`. -/
theorem rpow_le_borchardtMean_le_add_div_three {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * b ^ 2) ^ ((1 : ℝ) / 3) ≤ borchardtMean a b ∧
      borchardtMean a b ≤ (a + 2 * b) / 3 := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [borchardtMean_zero_right ha, sq, mul_zero, mul_zero, zero_rpow (by norm_num)]
    exact ⟨le_rfl, by positivity⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [borchardtMean_zero_left hb_pos, zero_mul, zero_rpow (by norm_num), zero_add]
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ pi_pos (by norm_num)]
    nlinarith [pi_gt_three, hb_pos]
  rcases eq_or_ne a b with rfl | hab
  · rw [borchardtMean_self ha_pos.le, show a * a ^ 2 = a ^ (3 : ℕ) by ring,
      ← rpow_natCast a 3, ← rpow_mul ha_pos.le]
    exact ⟨by norm_num, by linarith⟩
  exact ⟨(rpow_lt_borchardtMean_lt_add_div_three ha_pos hb_pos hab).1.le,
    (rpow_lt_borchardtMean_lt_add_div_three ha_pos hb_pos hab).2.le⟩

end AgmAndCarlsonBounds

/-! ### Concrete Witnesses, Asymmetry, and Separation from Gauss's AGM -/

section Witnesses

/-- Evaluation of Borchardt's mean at `(0, 1)`: `borchardtMean 0 1 = 2 / π`. -/
theorem borchardtMean_zero_one : borchardtMean 0 1 = 2 / π := by
  simpa using borchardtMean_zero_left zero_lt_one

/-- Viète product representation of the geometric Borchardt iterates at `(0, 1)`:
`(borchardtSeq 0 1 n).2 = ∏ k ∈ Finset.range n, cos (π / 2 ^ (k + 2))`. -/
theorem borchardtSeq_zero_one_snd_eq_prod (n : ℕ) :
    (borchardtSeq 0 1 n).2 = ∏ k ∈ Finset.range n, cos (π / 2 ^ (k + 2)) := by
  simpa [cos_pi_div_two, div_div, ← pow_succ'] using
    (borchardtSeq_cos_invariant zero_le_one pi_div_two_pos.le (by linarith [pi_pos]) n).2.2

/-- **Viète's infinite cosine product for `2 / π`**: the partial products
`∏ k ∈ Finset.range n, cos (π / 2 ^ (k + 2))` converge to `2 / π` as `n → ∞`. -/
theorem tendsto_prod_cos_pi_div_two_pow :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, cos (π / 2 ^ (k + 2))) atTop (𝓝 (2 / π)) := by
  simpa [borchardtSeq_zero_one_snd_eq_prod, borchardtMean_zero_one] using
    tendsto_borchardtSeq_snd (a := 0) (b := 1) le_rfl zero_le_one

/-- Explicit asymmetry witness: `borchardtMean 0 1 = 2 / π ≠ 0 = borchardtMean 1 0`. -/
theorem borchardtMean_zero_one_ne_one_zero : borchardtMean 0 1 ≠ borchardtMean 1 0 := by
  rw [borchardtMean_zero_one, borchardtMean_zero_right zero_le_one]
  exact div_ne_zero two_ne_zero pi_ne_zero

/-- Closed-form evaluation `borchardtMean (1 / 2) 1 = 3 * √3 / (2 * π)`. -/
theorem borchardtMean_half_one : borchardtMean (1 / 2) 1 = 3 * √3 / (2 * π) := by
  have harccos : arccos ((1 / 2 : ℝ) / 1) = π / 3 :=
    arccos_eq_of_eq_cos (by positivity) (by linarith [pi_pos])
      (by rw [div_one]; exact cos_pi_div_three.symm)
  have hrad : √((1 : ℝ) ^ 2 - (1 / 2) ^ 2) = √3 / 2 := by
    rw [show (1 : ℝ) ^ 2 - (1 / 2) ^ 2 = 3 / 2 ^ 2 by ring, sqrt_div (by norm_num),
      sqrt_sq (by norm_num)]
  rw [borchardtMean_eq_sqrt_div_arccos (by norm_num) (by norm_num), hrad, harccos]
  field_simp [pi_ne_zero]

/-- Strict separation at `(0, 1)` between Gauss's `NNReal.agm` (`0`) and Borchardt's mean. -/
theorem agm_zero_one_lt_borchardtMean_zero_one : (NNReal.agm 0 1 : ℝ) < borchardtMean 0 1 := by
  rw [NNReal.agm_zero_left, NNReal.coe_zero, borchardtMean_zero_one]
  exact div_pos zero_lt_two pi_pos

/-- Strict separation of Gauss's `NNReal.agm` and Borchardt's mean across their arithmetic midpoint
`3 / 4` at `(1 / 2, 1)`. -/
theorem agm_half_one_lt_three_quarters_lt_borchardtMean_half_one :
    (NNReal.agm (1 / 2) 1 : ℝ) < 3 / 4 ∧ (3 : ℝ) / 4 < borchardtMean (1 / 2) 1 := by
  have h := sqrt_lt_agm_lt_borchardtMean (a := (1 : ℝ) / 2) (b := 1) (by norm_num) (by norm_num)
  have ha0 : (⟨(1 : ℝ) / 2, by norm_num⟩ : ℝ≥0) = (1 / 2 : ℝ≥0) := by ext; norm_num
  have hb0 : (⟨(1 : ℝ), by norm_num⟩ : ℝ≥0) = (1 : ℝ≥0) := by ext; norm_num
  have ham : ((1 : ℝ) / 2 + 1) / 2 = 3 / 4 := by norm_num
  exact ⟨by have h1 := h.2.1; rwa [ha0, hb0, ham] at h1,
    by have h2 := h.2.2.1; rwa [ham] at h2⟩

end Witnesses

end Real
