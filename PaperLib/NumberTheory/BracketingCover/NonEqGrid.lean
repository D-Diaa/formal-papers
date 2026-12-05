module

public import PaperLib.NumberTheory.BracketingCover.Basic
public import PaperLib.NumberTheory.BracketingCover.LogBounds

/-!
# Non-Equidistant Grid Bracketing Covers

Construction and analysis of the non-equidistant grid cover $\mathcal{G}_\delta$ of Doerr,
Gnewuch, and Srivastav (2005) on $[0, 1]^d$ ($d \ge 2$, $\delta \in (0, 1)$), achieving
$|\mathcal{G}_\delta| = (\kappa(\delta, d) + 1)^d$ with leading constant
$\bigl(\frac{d}{d - 1} \ln d\bigr)^d$ (for $d = 2$, $(2 \ln 2)^2 \approx 1.921812$).

## Main declarations

* `nonEqGridRatio`, `nonEqGridSeq`, `nonEqGridSeq_one`, `nonEqGridSeq_two_succ_eq`,
  `nonEqGridSeq_eq_div`, `nonEqGridSeq_eq_geom`, `nonEqGridSeq_sub_succ`,
  `strictAnti_nonEqGridSeq`, `nonEqGridSeq_le_iff_le_pow`: ratio $q = (1 - \delta)^{-(d - 1)/d}$
  and recursive sequence $x_0 = 1$, $x_{i + 1} = (x_i - \delta) q$.
* `nonEqGridKappaArg`, `nonEqGridKappa`, `kappa2D`, `nonEqGridKappa_eq_ceil`,
  `nonEqGridSeq_le_iff_le_kappa`, `isLeast_nonEqGridKappa`, `one_le_nonEqGridKappa`,
  `nonEqGridSeq_nonEqGridKappa_le`, `lt_nonEqGridSeq_nonEqGridKappa_sub_one`,
  `nonEqGridKappa_eq_of_bounds`: stopping index $\kappa(\delta, d) = \min\{i : x_i \le \delta\}$.
* `div_one_sub_rpow_inv_eq_geom_sum`, `mul_one_sub_lt_div_one_sub_rpow_inv`,
  `div_one_sub_rpow_inv_lt`, `log_sub_log_lt_log_one_sub_rpow_inv`,
  `log_one_sub_rpow_inv_lt_sub_log`: strict algebraic/logarithmic bounds on
  $\delta / (1 - (1 - \delta)^{1/d})$.
* `nonEqGridKappaArg_lt`, `lt_nonEqGridKappaArg`, `nonEqGridKappa_le_ceil`,
  `nonEqGridKappa_lt_add_one`, `lt_nonEqGridKappa`, `abs_nonEqGridKappa_sub_le`,
  `isBigO_nonEqGridKappa_sub`, `tendsto_mul_nonEqGridKappa`, `tendsto_nonEqGridKappa_div`,
  `tendsto_nonEqGridKappa_div_ceil`: sharp bounds, $O(1)$ remainder, and quotient limits.
* `nonEqGridCoord`, `nonEqGridCoord_succ_eq_max`, `nonEqGridCoord_two_succ_eq_max`,
  `nonEqGridPoints1D`, `card_nonEqGridPoints1D`, `nonEqGrid`, `card_nonEqGrid`: clamped 1D
  coordinates and $d$-dimensional grid $\Gamma_\delta$.
* `nonEqGridCellLower`, `nonEqGridCellUpper`, `nonEqGridCell`, `injective_nonEqGridCell`,
  `nonEqGridCells`, `card_nonEqGridCells`, `tendsto_pow_mul_card_nonEqGridCells`: cell cover
  $\mathcal{G}_\delta$ and exact cardinality $(\kappa(\delta, d) + 1)^d$.
* `prod_add_mul_one_sub_sub_one_sub_mul_prod_le`, `bracketWeight_nonEqGridCell_le`,
  `isDeltaBracket_of_mem_nonEqGridCells`, `exists_fin_nonEqGridCoord_succ_le_and_le`,
  `exists_mem_nonEqGridCells_le_and_le`, `closedUnitCube_subset_biUnion_nonEqGridCells`,
  `isBracketingCover_nonEqGridCells`, `bracketingNumber_le_card_nonEqGridCells`,
  `bracketingNumber_le_nonEqGridKappa_add_one_pow`,
  `setBracketingNumber_anchoredBoxes_le_nonEqGridKappa_add_one_pow`: weight bound, cover validity,
  and `ℕ∞`/`.toNat` bracketing number bounds.
-/

@[expose] public section

open Filter Real Set
open scoped BigOperators Topology

namespace NumberTheory.BracketingCover

private lemma cast_pos_of_two_le {d : ℕ} (hd : 2 ≤ d) : (0 : ℝ) < d := by
  exact_mod_cast (by omega : 0 < d)

private lemma cast_sub_one_pos {d : ℕ} (hd : 2 ≤ d) : (0 : ℝ) < (d : ℝ) - 1 := by
  have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd; linarith

private lemma log_natCast_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Real.log (d : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < d))

private lemma kappaCoef_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < ((d : ℝ) / ((d : ℝ) - 1)) * Real.log (d : ℝ) :=
  mul_pos (div_pos (cast_pos_of_two_le hd) (cast_sub_one_pos hd)) (log_natCast_pos hd)

private lemma rpow_one_div_pow {δ : ℝ} {d : ℕ} (hd : 1 ≤ d) (hδ1 : δ < 1) :
    ((1 - δ) ^ (1 / (d : ℝ))) ^ d = 1 - δ := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hδ1).le, one_div_mul_cancel hd_ne,
    Real.rpow_one]

private lemma tendsto_id_nhdsWithin_Ioi_zero :
    Tendsto (fun δ : ℝ ↦ δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

/-! ### 1. Ratio and Recursive Grid Sequence -/

section Sequence
/-- Recurrence multiplier $q := (1 - \delta)^{-(d - 1) / d}$. -/
noncomputable def nonEqGridRatio (δ : ℝ) (d : ℕ) : ℝ := (1 - δ) ^ (-(((d : ℝ) - 1) / (d : ℝ)))

theorem nonEqGridRatio_def (δ : ℝ) (d : ℕ) :
    nonEqGridRatio δ d = (1 - δ) ^ (-(((d : ℝ) - 1) / (d : ℝ))) := rfl

/-- The multiplier `nonEqGridRatio δ d` is strictly positive for $\delta < 1$. -/
theorem nonEqGridRatio_pos {δ : ℝ} (hδ1 : δ < 1) (d : ℕ) : 0 < nonEqGridRatio δ d :=
  Real.rpow_pos_of_pos (sub_pos.mpr hδ1) _

/-- For $d \ge 2$ and $\delta \in (0, 1)$, we have $1 < q$. -/
theorem one_lt_nonEqGridRatio {δ : ℝ} {d : ℕ} (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 < nonEqGridRatio δ d :=
  Real.one_lt_rpow_of_pos_of_lt_one_of_neg (sub_pos.mpr hδ1) (by linarith)
    (neg_lt_zero.mpr (div_pos (cast_sub_one_pos hd) (cast_pos_of_two_le hd)))

theorem nonEqGridRatio_sub_one_pos {δ : ℝ} {d : ℕ} (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < nonEqGridRatio δ d - 1 := sub_pos.mpr (one_lt_nonEqGridRatio hd hδ0 hδ1)

theorem nonEqGridRatio_ne_one {δ : ℝ} {d : ℕ} (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    nonEqGridRatio δ d ≠ 1 := (one_lt_nonEqGridRatio hd hδ0 hδ1).ne'

/-- Scaling identity $(1 - \delta) q = (1 - \delta)^{1 / d}$ for $d \ge 1$ and $\delta < 1$. -/
theorem one_sub_mul_nonEqGridRatio {δ : ℝ} {d : ℕ} (hd : 1 ≤ d) (hδ1 : δ < 1) :
    (1 - δ) * nonEqGridRatio δ d = (1 - δ) ^ (1 / (d : ℝ)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (1 - δ) * (1 - δ) ^ (-(((d : ℝ) - 1) / (d : ℝ))) =
      (1 - δ) ^ (1 : ℝ) * (1 - δ) ^ (-(((d : ℝ) - 1) / (d : ℝ))) := by rw [Real.rpow_one]
  rw [nonEqGridRatio_def, h1, ← Real.rpow_add (sub_pos.mpr hδ1)]
  congr 1; field_simp [hd_ne]; ring

/-- Logarithm of the grid ratio: $\ln q = -\frac{d - 1}{d} \ln(1 - \delta)$ for $\delta < 1$. -/
theorem log_nonEqGridRatio {δ : ℝ} (hδ1 : δ < 1) (d : ℕ) :
    Real.log (nonEqGridRatio δ d) = -(((d : ℝ) - 1) / (d : ℝ)) * Real.log (1 - δ) := by
  rw [nonEqGridRatio_def, Real.log_rpow (sub_pos.mpr hδ1)]

/-- In dimension $d = 2$, `nonEqGridRatio δ 2 = (1 - δ) ^ (-(1 / 2))`. -/
theorem nonEqGridRatio_two (δ : ℝ) : nonEqGridRatio δ 2 = (1 - δ) ^ (-(1 / 2 : ℝ)) := by
  rw [nonEqGridRatio_def]; norm_num

/-- In dimension $d = 2$ and $\delta \le 1$, `nonEqGridRatio δ 2 = (Real.sqrt (1 - δ))⁻¹`. -/
theorem nonEqGridRatio_two_eq_inv_sqrt {δ : ℝ} (hδ1 : δ ≤ 1) :
    nonEqGridRatio δ 2 = (Real.sqrt (1 - δ))⁻¹ := by
  rw [nonEqGridRatio_two, Real.rpow_neg (sub_nonneg.mpr hδ1), ← Real.sqrt_eq_rpow]

/-- Recursive sequence $(x_i)_{i \ge 0}$: $x_0 = 1$, $x_{i + 1} = (x_i - \delta) q$. -/
noncomputable def nonEqGridSeq (δ : ℝ) (d : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => (nonEqGridSeq δ d i - δ) * nonEqGridRatio δ d

@[simp, grind =] theorem nonEqGridSeq_zero (δ : ℝ) (d : ℕ) : nonEqGridSeq δ d 0 = 1 := rfl

@[simp, grind =] theorem nonEqGridSeq_succ (δ : ℝ) (d : ℕ) (i : ℕ) :
    nonEqGridSeq δ d (i + 1) = (nonEqGridSeq δ d i - δ) * nonEqGridRatio δ d := rfl

/-- First grid point $x_1 = (1 - \delta)^{1 / d}$ for $d \ge 1$ and $\delta < 1$. -/
theorem nonEqGridSeq_one {δ : ℝ} {d : ℕ} (hd : 1 ≤ d) (hδ1 : δ < 1) :
    nonEqGridSeq δ d 1 = (1 - δ) ^ (1 / (d : ℝ)) := by
  rw [nonEqGridSeq_succ, nonEqGridSeq_zero]; exact one_sub_mul_nonEqGridRatio hd hδ1

theorem nonEqGridSeq_one_pos {δ : ℝ} {d : ℕ} (hd : 1 ≤ d) (hδ1 : δ < 1) :
    0 < nonEqGridSeq δ d 1 := by
  rw [nonEqGridSeq_one hd hδ1]; exact Real.rpow_pos_of_pos (sub_pos.mpr hδ1) _

theorem nonEqGridSeq_one_lt_one {δ : ℝ} {d : ℕ} (hd : 1 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    nonEqGridSeq δ d 1 < 1 := by
  rw [nonEqGridSeq_one hd hδ1]
  exact Real.rpow_lt_one (sub_nonneg.mpr hδ1.le) (by linarith) (div_pos one_pos (by positivity))

/-- In dimension $d = 2$ and $\delta \le 1$, $x_1 = \sqrt{1 - \delta}$. -/
theorem nonEqGridSeq_two_one {δ : ℝ} (hδ1 : δ ≤ 1) : nonEqGridSeq δ 2 1 = Real.sqrt (1 - δ) := by
  by_cases h : δ = 1
  · subst h; simp
  · rw [nonEqGridSeq_one (by omega) (lt_of_le_of_ne hδ1 h), Real.sqrt_eq_rpow]; norm_num

/-- In dimension $d = 2$ and $\delta \le 1$, $x_{i + 1} = (x_i - \delta) / \sqrt{1 - \delta}$. -/
theorem nonEqGridSeq_two_succ_eq {δ : ℝ} (hδ1 : δ ≤ 1) (i : ℕ) :
    nonEqGridSeq δ 2 (i + 1) = (nonEqGridSeq δ 2 i - δ) / Real.sqrt (1 - δ) := by
  rw [nonEqGridSeq_succ, nonEqGridRatio_two_eq_inv_sqrt hδ1, div_eq_mul_inv]

section SeqAPI
variable {δ : ℝ} {d : ℕ}
/-- Closed-form ratio expression $x_i = \frac{q \delta - q^i (1 - x_1)}{q - 1}$. -/
theorem nonEqGridSeq_eq_div (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : ℕ) :
    nonEqGridSeq δ d i =
      (nonEqGridRatio δ d * δ - (nonEqGridRatio δ d) ^ i * (1 - nonEqGridSeq δ d 1)) /
        (nonEqGridRatio δ d - 1) := by
  have hq1 := (nonEqGridRatio_sub_one_pos hd hδ0 hδ1).ne'
  have hx1 : nonEqGridSeq δ d 1 = (1 - δ) * nonEqGridRatio δ d := rfl
  induction i with
  | zero => rw [nonEqGridSeq_zero, pow_zero, one_mul, hx1]; field_simp [hq1]; ring
  | succ k ih => rw [nonEqGridSeq_succ, ih, pow_succ]; field_simp [hq1]; ring

/-- Closed-form geometric series formula $x_i = q^i - q \delta \frac{q^i - 1}{q - 1}$. -/
theorem nonEqGridSeq_eq_geom (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : ℕ) :
    nonEqGridSeq δ d i = (nonEqGridRatio δ d) ^ i -
      nonEqGridRatio δ d * δ * (((nonEqGridRatio δ d) ^ i - 1) / (nonEqGridRatio δ d - 1)) := by
  have hq1 := (nonEqGridRatio_sub_one_pos hd hδ0 hδ1).ne'
  have hx1 : nonEqGridSeq δ d 1 = (1 - δ) * nonEqGridRatio δ d := rfl
  rw [nonEqGridSeq_eq_div hd hδ0 hδ1 i, hx1]; field_simp [hq1]; ring

/-- Exact step-size identity $x_i - x_{i + 1} = q^i (1 - x_1)$. -/
theorem nonEqGridSeq_sub_succ (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : ℕ) :
    nonEqGridSeq δ d i - nonEqGridSeq δ d (i + 1) =
      (nonEqGridRatio δ d) ^ i * (1 - nonEqGridSeq δ d 1) := by
  have hq1 := (nonEqGridRatio_sub_one_pos hd hδ0 hδ1).ne'
  rw [nonEqGridSeq_eq_div hd hδ0 hδ1 i, nonEqGridSeq_eq_div hd hδ0 hδ1 (i + 1), pow_succ]
  field_simp [hq1]; ring

/-- The sequence $(x_i)$ strictly decreases at every step for $d \ge 2$ and $\delta \in (0, 1)$. -/
theorem nonEqGridSeq_succ_lt (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : ℕ) :
    nonEqGridSeq δ d (i + 1) < nonEqGridSeq δ d i := by
  have hpos := mul_pos (pow_pos (nonEqGridRatio_pos hδ1 d) i)
    (sub_pos.mpr (nonEqGridSeq_one_lt_one (d := d) (by omega) hδ0 hδ1))
  linarith [nonEqGridSeq_sub_succ hd hδ0 hδ1 i]

/-- The sequence $(x_i)_{i \ge 0}$ is strictly antitone for $d \ge 2$ and $\delta \in (0, 1)$. -/
theorem strictAnti_nonEqGridSeq (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    StrictAnti (nonEqGridSeq δ d) :=
  strictAnti_nat_of_succ_lt fun i ↦ nonEqGridSeq_succ_lt hd hδ0 hδ1 i

theorem nonEqGridSeq_le_one (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : ℕ) :
    nonEqGridSeq δ d i ≤ 1 := by
  simpa only [nonEqGridSeq_zero] using (strictAnti_nonEqGridSeq hd hδ0 hδ1).antitone (Nat.zero_le i)

/-- Linear upper envelope $x_i \le 1 - i (1 - x_1)$ for $d \ge 2$ and $\delta \in (0, 1)$. -/
theorem nonEqGridSeq_le_sub_mul (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : ℕ) :
    nonEqGridSeq δ d i ≤ 1 - (i : ℝ) * (1 - nonEqGridSeq δ d 1) := by
  have hgap : 0 ≤ 1 - nonEqGridSeq δ d 1 :=
    sub_nonneg.mpr (nonEqGridSeq_one_lt_one (by omega) hδ0 hδ1).le
  induction i with
  | zero => simp
  | succ k ih =>
    have hstep := le_mul_of_one_le_left hgap
      (one_le_pow₀ (one_lt_nonEqGridRatio hd hδ0 hδ1).le (n := k))
    have hdiff := nonEqGridSeq_sub_succ hd hδ0 hδ1 k
    push_cast; linarith

/-- Threshold characterization $x_i \le \delta \iff \delta / (1 - (1 - \delta)^{1/d}) \le q^i$. -/
theorem nonEqGridSeq_le_iff_le_pow (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : ℕ) :
    nonEqGridSeq δ d i ≤ δ ↔ δ / (1 - (1 - δ) ^ (1 / (d : ℝ))) ≤ (nonEqGridRatio δ d) ^ i := by
  have hq1_pos := nonEqGridRatio_sub_one_pos hd hδ0 hδ1
  have hgap_pos : 0 < 1 - (1 - δ) ^ (1 / (d : ℝ)) := by
    rw [← nonEqGridSeq_one (by omega) hδ1]
    exact sub_pos.mpr (nonEqGridSeq_one_lt_one (by omega) hδ0 hδ1)
  rw [nonEqGridSeq_eq_div hd hδ0 hδ1 i, nonEqGridSeq_one (by omega) hδ1, div_le_iff₀ hq1_pos,
    div_le_iff₀ hgap_pos]
  constructor <;> intro h <;> linarith
end SeqAPI
end Sequence

/-! ### 2. Stopping Index $\kappa(\delta, d)$ and Asymptotic Estimates -/

section StoppingIndex
/-- The real argument inside the ceiling defining $\kappa(\delta, d)$. -/
noncomputable def nonEqGridKappaArg (δ : ℝ) (d : ℕ) : ℝ :=
  ((d : ℝ) / ((d : ℝ) - 1)) *
    ((Real.log (1 - (1 - δ) ^ (1 / (d : ℝ))) - Real.log δ) / Real.log (1 - δ))

theorem nonEqGridKappaArg_def (δ : ℝ) (d : ℕ) :
    nonEqGridKappaArg δ d = ((d : ℝ) / ((d : ℝ) - 1)) *
      ((Real.log (1 - (1 - δ) ^ (1 / (d : ℝ))) - Real.log δ) / Real.log (1 - δ)) := rfl

/-- Stopping index $\kappa(\delta, d) = \lceil \mathrm{nonEqGridKappaArg}(\delta, d) \rceil$. -/
noncomputable def nonEqGridKappa (δ : ℝ) (d : ℕ) : ℕ := ⌈nonEqGridKappaArg δ d⌉₊

theorem nonEqGridKappa_def (δ : ℝ) (d : ℕ) : nonEqGridKappa δ d = ⌈nonEqGridKappaArg δ d⌉₊ := rfl

/-- Shorthand $\kappa(\delta) := \kappa(\delta, 2)$ in dimension $d = 2$. -/
noncomputable abbrev kappa2D (δ : ℝ) : ℕ := nonEqGridKappa δ 2

/-- Closed-form logarithmic ceiling formula for $\kappa(\delta, d)$. -/
theorem nonEqGridKappa_eq_ceil (δ : ℝ) (d : ℕ) :
    nonEqGridKappa δ d = ⌈((d : ℝ) / ((d : ℝ) - 1)) *
      ((Real.log (1 - (1 - δ) ^ (1 / (d : ℝ))) - Real.log δ) / Real.log (1 - δ))⌉₊ := rfl

section KappaAPI
variable {δ : ℝ} {d : ℕ}
private lemma one_sub_rpow_inv_pos (hd : 1 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < 1 - (1 - δ) ^ (1 / (d : ℝ)) := by
  rw [← nonEqGridSeq_one hd hδ1]; exact sub_pos.mpr (nonEqGridSeq_one_lt_one hd hδ0 hδ1)

private lemma one_sub_rpow_inv_lt_delta (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - (1 - δ) ^ (1 / (d : ℝ)) < δ := by
  have hexp : 1 / (d : ℝ) < 1 :=
    (div_lt_one (cast_pos_of_two_le hd)).mpr (by exact_mod_cast (by omega : 1 < d))
  have hrpow : 1 - δ < (1 - δ) ^ (1 / (d : ℝ)) := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt (sub_pos.mpr hδ1) (by linarith) hexp
  linarith

private lemma log_diff_div_log_eq (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Real.log (1 - (1 - δ) ^ (1 / (d : ℝ))) - Real.log δ) / Real.log (1 - δ) =
      (Real.log δ - Real.log (1 - (1 - δ) ^ (1 / (d : ℝ)))) / (-Real.log (1 - δ)) := by
  have hne : Real.log (1 - δ) ≠ 0 := (Real.log_neg (sub_pos.mpr hδ1) (by linarith)).ne
  field_simp [hne]; ring

/-- For $d \ge 2$ and $\delta \in (0, 1)$, `nonEqGridKappaArg δ d` is strictly positive. -/
theorem nonEqGridKappaArg_pos (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < nonEqGridKappaArg δ d := by
  rw [nonEqGridKappaArg_def]
  have hnum := sub_neg.mpr (Real.log_lt_log (one_sub_rpow_inv_pos (by omega) hδ0 hδ1)
    (one_sub_rpow_inv_lt_delta hd hδ0 hδ1))
  exact mul_pos (div_pos (cast_pos_of_two_le hd) (cast_sub_one_pos hd))
    (div_pos_of_neg_of_neg hnum (Real.log_neg (sub_pos.mpr hδ1) (by linarith)))

/-- Real threshold: $x_i \le \delta \iff \mathrm{nonEqGridKappaArg}(\delta, d) \le i$. -/
theorem nonEqGridSeq_le_iff_nonEqGridKappaArg_le (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (i : ℕ) : nonEqGridSeq δ d i ≤ δ ↔ nonEqGridKappaArg δ d ≤ (i : ℝ) := by
  have hgap := one_sub_rpow_inv_pos (d := d) (by omega) hδ0 hδ1
  have hlog_q_pos : 0 < Real.log (nonEqGridRatio δ d) :=
    Real.log_pos (one_lt_nonEqGridRatio hd hδ0 hδ1)
  have hlog_ne : Real.log (1 - δ) ≠ 0 := (Real.log_neg (sub_pos.mpr hδ1) (by linarith)).ne
  rw [nonEqGridSeq_le_iff_le_pow hd hδ0 hδ1 i,
    ← Real.log_le_log_iff (div_pos hδ0 hgap) (pow_pos (nonEqGridRatio_pos hδ1 d) i),
    Real.log_pow, Real.log_div hδ0.ne' hgap.ne', ← div_le_iff₀ hlog_q_pos,
    log_nonEqGridRatio hδ1 d, nonEqGridKappaArg_def]
  rw [show (Real.log δ - Real.log (1 - (1 - δ) ^ (1 / (d : ℝ)))) /
      (-(((d : ℝ) - 1) / (d : ℝ)) * Real.log (1 - δ)) =
    ((d : ℝ) / ((d : ℝ) - 1)) *
      ((Real.log (1 - (1 - δ) ^ (1 / (d : ℝ))) - Real.log δ) / Real.log (1 - δ)) by
        field_simp [(cast_pos_of_two_le hd).ne', (cast_sub_one_pos hd).ne', hlog_ne]; ring]

/-- Threshold equivalence: $x_i \le \delta \iff \kappa(\delta, d) \le i$. -/
theorem nonEqGridSeq_le_iff_le_kappa (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : ℕ) :
    nonEqGridSeq δ d i ≤ δ ↔ nonEqGridKappa δ d ≤ i := by
  rw [nonEqGridSeq_le_iff_nonEqGridKappaArg_le hd hδ0 hδ1 i, nonEqGridKappa_def, Nat.ceil_le]

/-- $\kappa(\delta, d)$ is the least nonnegative integer $i$ satisfying $x_i \le \delta$. -/
theorem isLeast_nonEqGridKappa (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsLeast {i : ℕ | nonEqGridSeq δ d i ≤ δ} (nonEqGridKappa δ d) :=
  ⟨(nonEqGridSeq_le_iff_le_kappa hd hδ0 hδ1 _).mpr le_rfl,
    fun _ hi ↦ (nonEqGridSeq_le_iff_le_kappa hd hδ0 hδ1 _).mp hi⟩

/-- For $d \ge 2$ and $\delta \in (0, 1)$, we have $1 \le \kappa(\delta, d)$. -/
theorem one_le_nonEqGridKappa (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ nonEqGridKappa δ d := Nat.ceil_pos.mpr (nonEqGridKappaArg_pos hd hδ0 hδ1)

/-- At the stopping index, $x_{\kappa(\delta, d)} \le \delta$. -/
theorem nonEqGridSeq_nonEqGridKappa_le (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    nonEqGridSeq δ d (nonEqGridKappa δ d) ≤ δ :=
  (nonEqGridSeq_le_iff_le_kappa hd hδ0 hδ1 _).mpr le_rfl

/-- Just before the stopping index, $\delta < x_{\kappa(\delta, d) - 1}$. -/
theorem lt_nonEqGridSeq_nonEqGridKappa_sub_one (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ < nonEqGridSeq δ d (nonEqGridKappa δ d - 1) := by
  have hk := one_le_nonEqGridKappa hd hδ0 hδ1
  by_contra! hle
  have h := (nonEqGridSeq_le_iff_le_kappa hd hδ0 hδ1 _).mp hle
  omega

/-- At the stopping index, $x_{\kappa(\delta, d)} > 0$. -/
theorem nonEqGridSeq_nonEqGridKappa_pos (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 < nonEqGridSeq δ d (nonEqGridKappa δ d) := by
  have hk := one_le_nonEqGridKappa hd hδ0 hδ1
  rw [show nonEqGridKappa δ d = (nonEqGridKappa δ d - 1) + 1 by omega, nonEqGridSeq_succ]
  exact mul_pos (sub_pos.mpr (lt_nonEqGridSeq_nonEqGridKappa_sub_one hd hδ0 hδ1))
    (nonEqGridRatio_pos hδ1 d)

/-- Every active grid coordinate $x_i$ ($i \le \kappa(\delta, d)$) is strictly positive. -/
theorem nonEqGridSeq_pos_of_le_kappa (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) {i : ℕ}
    (hi : i ≤ nonEqGridKappa δ d) : 0 < nonEqGridSeq δ d i :=
  lt_of_lt_of_le (nonEqGridSeq_nonEqGridKappa_pos hd hδ0 hδ1)
    ((strictAnti_nonEqGridSeq hd hδ0 hδ1).antitone hi)

/-- Uniqueness criterion: if $m \ge 1$, $\delta < x_{m - 1}$, and $x_m \le \delta$, then
$\kappa(\delta, d) = m$. -/
theorem nonEqGridKappa_eq_of_bounds (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) {m : ℕ} (hm : 1 ≤ m)
    (hlo : δ < nonEqGridSeq δ d (m - 1)) (hhi : nonEqGridSeq δ d m ≤ δ) :
    nonEqGridKappa δ d = m := by
  have hle : nonEqGridKappa δ d ≤ m := (nonEqGridSeq_le_iff_le_kappa hd hδ0 hδ1 m).mp hhi
  have hnot : ¬ nonEqGridKappa δ d ≤ m - 1 := fun h ↦
    hlo.not_ge ((nonEqGridSeq_le_iff_le_kappa hd hδ0 hδ1 (m - 1)).mpr h)
  omega

/-- Geometric-sum factorization $\frac{\delta}{1 - (1 - \delta)^{1/d}} =
\sum_{j=0}^{d-1} ((1 - \delta)^{1/d})^j$. -/
theorem div_one_sub_rpow_inv_eq_geom_sum (hd : 1 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ / (1 - (1 - δ) ^ (1 / (d : ℝ))) =
      ∑ j ∈ Finset.range d, ((1 - δ) ^ (1 / (d : ℝ))) ^ j := by
  rw [div_eq_iff (one_sub_rpow_inv_pos hd hδ0 hδ1).ne']
  linarith [rpow_one_div_pow hd hδ1, geom_sum_mul_neg ((1 - δ) ^ (1 / (d : ℝ))) d]

/-- Strict algebraic lower bound $d (1 - \delta) < \frac{\delta}{1 - (1 - \delta)^{1/d}}$. -/
theorem mul_one_sub_lt_div_one_sub_rpow_inv (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (d : ℝ) * (1 - δ) < δ / (1 - (1 - δ) ^ (1 / (d : ℝ))) := by
  rw [div_one_sub_rpow_inv_eq_geom_sum (by omega) hδ0 hδ1]
  set y : ℝ := (1 - δ) ^ (1 / (d : ℝ))
  have hy_pos : 0 < y := Real.rpow_pos_of_pos (sub_pos.mpr hδ1) _
  have hy_le : y ≤ 1 :=
    (Real.rpow_lt_one (sub_pos.mpr hδ1).le (by linarith) (div_pos one_pos (by positivity))).le
  have hyd : y ^ d = 1 - δ := rpow_one_div_pow (by omega) hδ1
  have hconst : (d : ℝ) * (1 - δ) = ∑ _j ∈ Finset.range d, (1 - δ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hconst]
  refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega), by simp; linarith⟩
  rw [← hyd]; exact pow_le_pow_of_le_one hy_pos.le hy_le (Finset.mem_range.mp hj).le

/-- Strict algebraic upper bound $\frac{\delta}{1 - (1 - \delta)^{1/d}} < d$. -/
theorem div_one_sub_rpow_inv_lt (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ / (1 - (1 - δ) ^ (1 / (d : ℝ))) < (d : ℝ) := by
  rw [div_one_sub_rpow_inv_eq_geom_sum (by omega) hδ0 hδ1]
  set y : ℝ := (1 - δ) ^ (1 / (d : ℝ))
  have hy_pos : 0 < y := Real.rpow_pos_of_pos (sub_pos.mpr hδ1) _
  have hy_lt : y < 1 :=
    Real.rpow_lt_one (sub_pos.mpr hδ1).le (by linarith) (div_pos one_pos (by positivity))
  calc ∑ j ∈ Finset.range d, y ^ j
      < ∑ _j ∈ Finset.range d, (1 : ℝ) := Finset.sum_lt_sum
        (fun _ _ ↦ pow_le_one₀ hy_pos.le hy_lt.le)
        ⟨1, Finset.mem_range.mpr (by omega), by simpa using hy_lt⟩
    _ = (d : ℝ) := by simp

/-- Strict lower logarithmic bound $\ln \delta - \ln d < \ln(1 - (1 - \delta)^{1/d})$. -/
theorem log_sub_log_lt_log_one_sub_rpow_inv (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log δ - Real.log (d : ℝ) < Real.log (1 - (1 - δ) ^ (1 / (d : ℝ))) := by
  have hgap := one_sub_rpow_inv_pos (d := d) (by omega) hδ0 hδ1
  have hlog := Real.log_lt_log (div_pos hδ0 hgap) (div_one_sub_rpow_inv_lt hd hδ0 hδ1)
  rw [Real.log_div hδ0.ne' hgap.ne'] at hlog; linarith

/-- Strict upper logarithmic bound $\ln(1 - (1 - \delta)^{1/d}) < \ln \delta - \ln d -
\ln(1 - \delta)$. -/
theorem log_one_sub_rpow_inv_lt_sub_log (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log (1 - (1 - δ) ^ (1 / (d : ℝ))) <
      Real.log δ - Real.log (d : ℝ) - Real.log (1 - δ) := by
  have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hgap := one_sub_rpow_inv_pos (d := d) (by omega) hδ0 hδ1
  have hlog := Real.log_lt_log (mul_pos (cast_pos_of_two_le hd) hpos)
    (mul_one_sub_lt_div_one_sub_rpow_inv hd hδ0 hδ1)
  rw [Real.log_mul (cast_pos_of_two_le hd).ne' hpos.ne', Real.log_div hδ0.ne' hgap.ne'] at hlog
  linarith

/-- Strict upper bound `nonEqGridKappaArg δ d < (d / (d - 1)) * Real.log d / δ`. -/
theorem nonEqGridKappaArg_lt (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    nonEqGridKappaArg δ d < ((d : ℝ) / ((d : ℝ) - 1)) * Real.log (d : ℝ) / δ := by
  have hneg_pos : 0 < -Real.log (1 - δ) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hδ1) (by linarith))
  have hnum : Real.log δ - Real.log (1 - (1 - δ) ^ (1 / (d : ℝ))) < Real.log (d : ℝ) := by
    linarith [log_sub_log_lt_log_one_sub_rpow_inv hd hδ0 hδ1]
  have hinv_le : (-Real.log (1 - δ))⁻¹ ≤ δ⁻¹ := by
    have h := inv_log_one_sub_add_inv_nonneg hδ0 hδ1; rw [inv_neg]; linarith
  have hfrac : (Real.log (1 - (1 - δ) ^ (1 / (d : ℝ))) - Real.log δ) / Real.log (1 - δ) <
      Real.log (d : ℝ) / δ := by
    rw [log_diff_div_log_eq hδ0 hδ1]
    calc (Real.log δ - Real.log (1 - (1 - δ) ^ (1 / (d : ℝ)))) / (-Real.log (1 - δ))
        < Real.log (d : ℝ) / (-Real.log (1 - δ)) := div_lt_div_of_pos_right hnum hneg_pos
      _ ≤ Real.log (d : ℝ) / δ := by
          simpa only [div_eq_mul_inv] using
            mul_le_mul_of_nonneg_left hinv_le (log_natCast_pos hd).le
  rw [nonEqGridKappaArg_def, mul_div_assoc]
  exact mul_lt_mul_of_pos_left hfrac (div_pos (cast_pos_of_two_le hd) (cast_sub_one_pos hd))

/-- Strict lower bound on `nonEqGridKappaArg δ d` for $d \ge 2$ and $\delta \in (0, 1)$. -/
theorem lt_nonEqGridKappaArg (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((d : ℝ) / ((d : ℝ) - 1)) * Real.log (d : ℝ) / δ -
      ((d : ℝ) / ((d : ℝ) - 1)) * (Real.log (d : ℝ) + 1) < nonEqGridKappaArg δ d := by
  have hlog_neg : Real.log (1 - δ) < 0 := Real.log_neg (sub_pos.mpr hδ1) (by linarith)
  have hneg_pos : 0 < -Real.log (1 - δ) := neg_pos.mpr hlog_neg
  have hnum : Real.log (d : ℝ) + Real.log (1 - δ) <
      Real.log δ - Real.log (1 - (1 - δ) ^ (1 / (d : ℝ))) := by
    linarith [log_one_sub_rpow_inv_lt_sub_log hd hδ0 hδ1]
  have hinv_ge : δ⁻¹ - 1 ≤ (-Real.log (1 - δ))⁻¹ := by
    have h := inv_log_one_sub_add_inv_le_one hδ0 hδ1; rw [inv_neg]; linarith
  have hfrac : Real.log (d : ℝ) / δ - (Real.log (d : ℝ) + 1) <
      (Real.log (1 - (1 - δ) ^ (1 / (d : ℝ))) - Real.log δ) / Real.log (1 - δ) := by
    rw [log_diff_div_log_eq hδ0 hδ1]
    have hsplit : (Real.log (d : ℝ) + Real.log (1 - δ)) / (-Real.log (1 - δ)) =
        Real.log (d : ℝ) * (-Real.log (1 - δ))⁻¹ - 1 := by field_simp [hlog_neg.ne]; ring
    calc Real.log (d : ℝ) / δ - (Real.log (d : ℝ) + 1)
        = Real.log (d : ℝ) * (δ⁻¹ - 1) - 1 := by rw [div_eq_mul_inv]; ring
      _ ≤ (Real.log (d : ℝ) + Real.log (1 - δ)) / (-Real.log (1 - δ)) := by
          rw [hsplit]; linarith [mul_le_mul_of_nonneg_left hinv_ge (log_natCast_pos hd).le]
      _ < (Real.log δ - Real.log (1 - (1 - δ) ^ (1 / (d : ℝ)))) / (-Real.log (1 - δ)) :=
          div_lt_div_of_pos_right hnum hneg_pos
  rw [show ((d : ℝ) / ((d : ℝ) - 1)) * Real.log (d : ℝ) / δ -
        ((d : ℝ) / ((d : ℝ) - 1)) * (Real.log (d : ℝ) + 1) =
      ((d : ℝ) / ((d : ℝ) - 1)) * (Real.log (d : ℝ) / δ - (Real.log (d : ℝ) + 1)) by ring,
    nonEqGridKappaArg_def]
  exact mul_lt_mul_of_pos_left hfrac (div_pos (cast_pos_of_two_le hd) (cast_sub_one_pos hd))

/-- Ceiling bound $\kappa(\delta, d) \le \lceil \frac{d}{d - 1} \frac{\ln d}{\delta} \rceil$. -/
theorem nonEqGridKappa_le_ceil (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    nonEqGridKappa δ d ≤ ⌈((d : ℝ) / ((d : ℝ) - 1)) * Real.log (d : ℝ) / δ⌉₊ :=
  Nat.ceil_mono (nonEqGridKappaArg_lt hd hδ0 hδ1).le

/-- Strict real upper bound $\kappa(\delta, d) < \frac{d}{d - 1} \frac{\ln d}{\delta} + 1$. -/
theorem nonEqGridKappa_lt_add_one (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (nonEqGridKappa δ d : ℝ) < ((d : ℝ) / ((d : ℝ) - 1)) * Real.log (d : ℝ) / δ + 1 := by
  rw [nonEqGridKappa_def]
  linarith [Nat.ceil_lt_add_one (nonEqGridKappaArg_pos hd hδ0 hδ1).le,
    nonEqGridKappaArg_lt hd hδ0 hδ1]

/-- Strict real lower bound on $\kappa(\delta, d)$. -/
theorem lt_nonEqGridKappa (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ((d : ℝ) / ((d : ℝ) - 1)) * Real.log (d : ℝ) / δ -
      ((d : ℝ) / ((d : ℝ) - 1)) * (Real.log (d : ℝ) + 1) < (nonEqGridKappa δ d : ℝ) :=
  (lt_nonEqGridKappaArg hd hδ0 hδ1).trans_le (Nat.le_ceil _)

/-- Quantitative uniform $O(1)$ remainder bound for $\kappa(\delta, d)$ across $(0, 1)$. -/
theorem abs_nonEqGridKappa_sub_le (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    |(nonEqGridKappa δ d : ℝ) - ((d : ℝ) / ((d : ℝ) - 1)) * Real.log (d : ℝ) * δ⁻¹| ≤
      ((d : ℝ) / ((d : ℝ) - 1)) * (Real.log (d : ℝ) + 1) := by
  have hcoef : 1 ≤ (d : ℝ) / ((d : ℝ) - 1) := (one_le_div (cast_sub_one_pos hd)).mpr (by linarith)
  have hone_le : 1 ≤ ((d : ℝ) / ((d : ℝ) - 1)) * (Real.log (d : ℝ) + 1) := by
    nlinarith [log_natCast_pos hd]
  have hhi := nonEqGridKappa_lt_add_one hd hδ0 hδ1
  have hlo := lt_nonEqGridKappa hd hδ0 hδ1
  rw [div_eq_mul_inv] at hhi hlo; exact abs_le.mpr ⟨by linarith, by linarith⟩
end KappaAPI

section KappaAsymptotics
variable {d : ℕ}
/-- Asymptotic expansion $\kappa(\delta, d) = \frac{d}{d - 1} (\ln d) \delta^{-1} + O(1)$. -/
theorem isBigO_nonEqGridKappa_sub (hd : 2 ≤ d) :
    (fun δ : ℝ ↦ (nonEqGridKappa δ d : ℝ) -
        ((d : ℝ) / ((d : ℝ) - 1)) * Real.log (d : ℝ) * δ⁻¹)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨((d : ℝ) / ((d : ℝ) - 1)) * (Real.log (d : ℝ) + 1), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
  simpa [Real.norm_eq_abs] using abs_nonEqGridKappa_sub_le hd hδ.1 hδ.2

/-- Limit $\lim_{\delta \to 0^+} \delta \kappa(\delta, d) = \frac{d}{d - 1} \ln d$. -/
theorem tendsto_mul_nonEqGridKappa (hd : 2 ≤ d) :
    Filter.Tendsto (fun δ : ℝ ↦ δ * (nonEqGridKappa δ d : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((d : ℝ) / ((d : ℝ) - 1)) * Real.log (d : ℝ))) := by
  let c : ℝ := ((d : ℝ) / ((d : ℝ) - 1)) * Real.log (d : ℝ)
  let C : ℝ := ((d : ℝ) / ((d : ℝ) - 1)) * (Real.log (d : ℝ) + 1)
  have hlo : Tendsto (fun δ : ℝ ↦ c - δ * C) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
    simpa using (tendsto_const_nhds (x := c)).sub (tendsto_id_nhdsWithin_Ioi_zero.mul_const C)
  have hhi : Tendsto (fun δ : ℝ ↦ c + δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
    simpa using (tendsto_const_nhds (x := c)).add tendsto_id_nhdsWithin_Ioi_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
    have hmul := mul_lt_mul_of_pos_left (lt_nonEqGridKappa hd hδ.1 hδ.2) hδ.1
    linarith [show δ * (c / δ - C) = c - δ * C by field_simp [hδ.1.ne']]
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
    have hmul := mul_lt_mul_of_pos_left (nonEqGridKappa_lt_add_one hd hδ.1 hδ.2) hδ.1
    linarith [show δ * (c / δ + 1) = c + δ by field_simp [hδ.1.ne']]

/-- Quotient limit $\kappa(\delta, d) / \bigl(\frac{d}{d - 1} \frac{\ln d}{\delta}\bigr) \to 1$. -/
theorem tendsto_nonEqGridKappa_div (hd : 2 ≤ d) :
    Filter.Tendsto (fun δ : ℝ ↦ (nonEqGridKappa δ d : ℝ) /
      (((d : ℝ) / ((d : ℝ) - 1)) * Real.log (d : ℝ) / δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  let c : ℝ := ((d : ℝ) / ((d : ℝ) - 1)) * Real.log (d : ℝ)
  have hdiv : Tendsto (fun δ : ℝ ↦ (δ * (nonEqGridKappa δ d : ℝ)) / c)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa [c, div_self (kappaCoef_pos hd).ne'] using (tendsto_mul_nonEqGridKappa hd).div_const c
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  dsimp only [c]
  field_simp [(Set.mem_Ioi.mp hδ).ne', (cast_pos_of_two_le hd).ne',
    (cast_sub_one_pos hd).ne', (log_natCast_pos hd).ne']

/-- Limit $\kappa(\delta, d) / \lceil \frac{d}{d - 1} \frac{\ln d}{\delta} \rceil \to 1$. -/
theorem tendsto_nonEqGridKappa_div_ceil (hd : 2 ≤ d) :
    Filter.Tendsto (fun δ : ℝ ↦ (nonEqGridKappa δ d : ℝ) /
      (⌈((d : ℝ) / ((d : ℝ) - 1)) * Real.log (d : ℝ) / δ⌉₊ : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  let c : ℝ := ((d : ℝ) / ((d : ℝ) - 1)) * Real.log (d : ℝ)
  have hc_pos : 0 < c := kappaCoef_pos hd
  have hceil : Tendsto (fun δ : ℝ ↦ δ * (⌈c / δ⌉₊ : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
    have hhi : Tendsto (fun δ : ℝ ↦ c + δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
      simpa using (tendsto_const_nhds (x := c)).add tendsto_id_nhdsWithin_Ioi_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ0 : 0 < δ := Set.mem_Ioi.mp hδ
      simpa [mul_div_cancel₀ c hδ0.ne'] using mul_le_mul_of_nonneg_left (Nat.le_ceil (c / δ)) hδ0.le
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ0 : 0 < δ := Set.mem_Ioi.mp hδ
      have hmul := mul_le_mul_of_nonneg_left
        (Nat.ceil_lt_add_one (div_nonneg hc_pos.le hδ0.le)).le hδ0.le
      linarith [show δ * (c / δ + 1) = c + δ by field_simp [hδ0.ne']]
  have hquot : Tendsto (fun δ : ℝ ↦ (δ * (nonEqGridKappa δ d : ℝ)) / (δ * (⌈c / δ⌉₊ : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa [Pi.div_def, c, div_self hc_pos.ne'] using
      (tendsto_mul_nonEqGridKappa hd).div hceil hc_pos.ne'
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact mul_div_mul_left _ _ (Set.mem_Ioi.mp hδ).ne'
end KappaAsymptotics
end StoppingIndex

/-! ### 3. Grid Coordinates, Grid $\Gamma_\delta$, and Cell Cover $\mathcal{G}_\delta$ -/

section GridAndCells
/-- Clamped 1D grid coordinate: $x_i$ for $i \le \kappa(\delta, d)$ and $0$ otherwise. -/
noncomputable def nonEqGridCoord (δ : ℝ) (d i : ℕ) : ℝ :=
  if i ≤ nonEqGridKappa δ d then nonEqGridSeq δ d i else 0

theorem nonEqGridCoord_def (δ : ℝ) (d i : ℕ) :
    nonEqGridCoord δ d i = if i ≤ nonEqGridKappa δ d then nonEqGridSeq δ d i else 0 := rfl

@[simp, grind =] theorem nonEqGridCoord_zero (δ : ℝ) (d : ℕ) : nonEqGridCoord δ d 0 = 1 := by
  simp [nonEqGridCoord_def]

theorem nonEqGridCoord_of_le {δ : ℝ} {d i : ℕ} (hi : i ≤ nonEqGridKappa δ d) :
    nonEqGridCoord δ d i = nonEqGridSeq δ d i := by rw [nonEqGridCoord_def]; simp [hi]

theorem nonEqGridCoord_of_gt {δ : ℝ} {d i : ℕ} (hi : nonEqGridKappa δ d < i) :
    nonEqGridCoord δ d i = 0 := by rw [nonEqGridCoord_def]; simp [hi.not_ge]

@[simp, grind =] theorem nonEqGridCoord_succ_kappa (δ : ℝ) (d : ℕ) :
    nonEqGridCoord δ d (nonEqGridKappa δ d + 1) = 0 := nonEqGridCoord_of_gt (Nat.lt_succ_self _)
section CoordAPI
variable {δ : ℝ} {d : ℕ}
theorem nonEqGridCoord_pos_of_le_kappa (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {i : ℕ} (hi : i ≤ nonEqGridKappa δ d) : 0 < nonEqGridCoord δ d i := by
  rw [nonEqGridCoord_of_le hi]; exact nonEqGridSeq_pos_of_le_kappa hd hδ0 hδ1 hi

theorem nonEqGridCoord_nonneg (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : ℕ) :
    0 ≤ nonEqGridCoord δ d i := by
  by_cases hi : i ≤ nonEqGridKappa δ d
  · exact (nonEqGridCoord_pos_of_le_kappa hd hδ0 hδ1 hi).le
  · rw [nonEqGridCoord_of_gt (not_le.mp hi)]

theorem nonEqGridCoord_le_one (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : ℕ) :
    nonEqGridCoord δ d i ≤ 1 := by
  by_cases hi : i ≤ nonEqGridKappa δ d
  · rw [nonEqGridCoord_of_le hi]; exact nonEqGridSeq_le_one hd hδ0 hδ1 i
  · rw [nonEqGridCoord_of_gt (not_le.mp hi)]; exact zero_le_one

theorem nonEqGridCoord_succ_lt (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) {i : ℕ}
    (hi : i ≤ nonEqGridKappa δ d) : nonEqGridCoord δ d (i + 1) < nonEqGridCoord δ d i := by
  by_cases hlt : i < nonEqGridKappa δ d
  · rw [nonEqGridCoord_of_le hi, nonEqGridCoord_of_le hlt]
    exact nonEqGridSeq_succ_lt hd hδ0 hδ1 i
  · obtain rfl : i = nonEqGridKappa δ d := by omega
    rw [nonEqGridCoord_succ_kappa, nonEqGridCoord_of_le le_rfl]
    exact nonEqGridSeq_nonEqGridKappa_pos hd hδ0 hδ1

/-- The clamped coordinates strictly decrease on $\{0, 1, \dots, \kappa(\delta, d) + 1\}$. -/
theorem strictAntiOn_nonEqGridCoord (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    StrictAntiOn (nonEqGridCoord δ d) (Set.Iic (nonEqGridKappa δ d + 1)) := by
  intro i _ j hj hij
  have hstep : ∀ m n : ℕ, m < n → n ≤ nonEqGridKappa δ d + 1 →
      nonEqGridCoord δ d n < nonEqGridCoord δ d m := by
    intro m n hmn hn; induction n with
    | zero => omega
    | succ k ih =>
      have hk : k ≤ nonEqGridKappa δ d := by omega
      by_cases hmk : m = k
      · subst hmk; exact nonEqGridCoord_succ_lt hd hδ0 hδ1 hk
      · exact (nonEqGridCoord_succ_lt hd hδ0 hδ1 hk).trans (ih (by omega) (by omega))
  exact hstep i j hij (Set.mem_Iic.mp hj)

/-- Clamped recurrence $c_{i + 1} = \max((c_i - \delta) q, 0)$ for all $i \in \mathbb{N}$. -/
theorem nonEqGridCoord_succ_eq_max (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : ℕ) :
    nonEqGridCoord δ d (i + 1) = max ((nonEqGridCoord δ d i - δ) * nonEqGridRatio δ d) 0 := by
  have hq_pos := nonEqGridRatio_pos hδ1 d
  by_cases hlt : i < nonEqGridKappa δ d
  · rw [nonEqGridCoord_of_le hlt, nonEqGridCoord_of_le hlt.le, ← nonEqGridSeq_succ]
    exact (max_eq_left (nonEqGridSeq_pos_of_le_kappa hd hδ0 hδ1 hlt).le).symm
  · by_cases heq : i = nonEqGridKappa δ d
    · subst heq; rw [nonEqGridCoord_succ_kappa, nonEqGridCoord_of_le le_rfl]
      exact (max_eq_right (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (nonEqGridSeq_nonEqGridKappa_le hd hδ0 hδ1)) hq_pos.le)).symm
    · rw [nonEqGridCoord_of_gt (by omega : nonEqGridKappa δ d < i + 1),
        nonEqGridCoord_of_gt (by omega : nonEqGridKappa δ d < i), zero_sub]
      exact (max_eq_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ0.le) hq_pos.le)).symm
end CoordAPI
/-- Two-dimensional clamped recurrence $c_{i + 1} = \max((c_i - \delta) / \sqrt{1 - \delta}, 0)$. -/
theorem nonEqGridCoord_two_succ_eq_max {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (i : ℕ) :
    nonEqGridCoord δ 2 (i + 1) = max ((nonEqGridCoord δ 2 i - δ) / Real.sqrt (1 - δ)) 0 := by
  rw [nonEqGridCoord_succ_eq_max (by omega) hδ0 hδ1 i, nonEqGridRatio_two_eq_inv_sqrt hδ1.le,
    div_eq_mul_inv]

/-- One-dimensional grid coordinate set $\{x_0, x_1, \dots, x_{\kappa(\delta, d)}, 0\}$. -/
noncomputable def nonEqGridPoints1D (δ : ℝ) (d : ℕ) : Finset ℝ :=
  @Finset.image ℕ ℝ (Classical.decEq ℝ) (nonEqGridCoord δ d)
    (Finset.range (nonEqGridKappa δ d + 2))

theorem nonEqGridPoints1D_def (δ : ℝ) (d : ℕ) :
    nonEqGridPoints1D δ d = @Finset.image ℕ ℝ (Classical.decEq ℝ) (nonEqGridCoord δ d)
      (Finset.range (nonEqGridKappa δ d + 2)) := rfl

@[simp, grind =] theorem mem_nonEqGridPoints1D_iff {δ : ℝ} {d : ℕ} {x : ℝ} :
    x ∈ nonEqGridPoints1D δ d ↔ ∃ i ≤ nonEqGridKappa δ d + 1, nonEqGridCoord δ d i = x := by
  rw [nonEqGridPoints1D_def, @Finset.mem_image _ _ (Classical.decEq ℝ)]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), h⟩,
    fun ⟨i, hi, h⟩ ↦ ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), h⟩⟩

/-- Decomposition $\{x_0, \dots, x_{\kappa(\delta, d)}\} \cup \{0\}$ of `nonEqGridPoints1D`. -/
theorem mem_nonEqGridPoints1D_iff_zero_or_seq {δ : ℝ} {d : ℕ} {x : ℝ} :
    x ∈ nonEqGridPoints1D δ d ↔ x = 0 ∨ ∃ i ≤ nonEqGridKappa δ d, nonEqGridSeq δ d i = x := by
  rw [mem_nonEqGridPoints1D_iff]
  constructor
  · rintro ⟨i, _, rfl⟩
    by_cases h : i ≤ nonEqGridKappa δ d
    · exact Or.inr ⟨i, h, (nonEqGridCoord_of_le h).symm⟩
    · exact Or.inl (nonEqGridCoord_of_gt (not_le.mp h))
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨nonEqGridKappa δ d + 1, le_rfl, nonEqGridCoord_succ_kappa δ d⟩
    · exact ⟨i, hi.trans (Nat.le_succ _), nonEqGridCoord_of_le hi⟩

/-- Exact cardinality of `nonEqGridPoints1D`: `κ(δ, d) + 2`. -/
theorem card_nonEqGridPoints1D {δ : ℝ} {d : ℕ} (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (nonEqGridPoints1D δ d).card = nonEqGridKappa δ d + 2 := by
  rw [nonEqGridPoints1D_def]
  exact (@Finset.card_image_of_injOn _ _ _ _ (Classical.decEq ℝ) fun i hi j hj hij ↦
    (strictAntiOn_nonEqGridCoord hd hδ0 hδ1).injOn
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hij).trans (Finset.card_range _)

/-- The $d$-dimensional grid $\Gamma_\delta = (\{x_0, \dots, x_\kappa\} \cup \{0\})^d$. -/
noncomputable def nonEqGrid (δ : ℝ) (d : ℕ) : Finset (Fin d → ℝ) :=
  Fintype.piFinset (fun _ : Fin d ↦ nonEqGridPoints1D δ d)

theorem nonEqGrid_def (δ : ℝ) (d : ℕ) :
    nonEqGrid δ d = Fintype.piFinset (fun _ : Fin d ↦ nonEqGridPoints1D δ d) := rfl

@[simp, grind =] theorem mem_nonEqGrid_iff {δ : ℝ} {d : ℕ} {x : Fin d → ℝ} :
    x ∈ nonEqGrid δ d ↔ ∀ j : Fin d, x j ∈ nonEqGridPoints1D δ d := by
  rw [nonEqGrid_def, Fintype.mem_piFinset]

/-- Exact cardinality $|\Gamma_\delta| = (\kappa(\delta, d) + 2)^d$. -/
theorem card_nonEqGrid {δ : ℝ} {d : ℕ} (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (nonEqGrid δ d).card = (nonEqGridKappa δ d + 2) ^ d := by
  rw [nonEqGrid_def, Fintype.card_piFinset]; simp [card_nonEqGridPoints1D hd hδ0 hδ1]

theorem mem_closedUnitCube_of_mem_nonEqGrid {δ : ℝ} {d : ℕ} (hd : 2 ≤ d) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {x : Fin d → ℝ} (hx : x ∈ nonEqGrid δ d) : x ∈ closedUnitCube d := by
  rw [mem_closedUnitCube_iff]; intro j
  obtain ⟨i, _, hi⟩ := mem_nonEqGridPoints1D_iff.mp (mem_nonEqGrid_iff.mp hx j)
  rw [← hi]; exact ⟨nonEqGridCoord_nonneg hd hδ0 hδ1 i, nonEqGridCoord_le_one hd hδ0 hδ1 i⟩

section CellDefs
variable (δ : ℝ) (d : ℕ) (k : Fin d → Fin (nonEqGridKappa δ d + 1))
/-- Lower corner $(x_{k_1 + 1}, \dots, x_{k_d + 1})$ of the cell indexed by $k$. -/
noncomputable def nonEqGridCellLower : Fin d → ℝ := fun j ↦ nonEqGridCoord δ d ((k j : ℕ) + 1)

theorem nonEqGridCellLower_def :
    nonEqGridCellLower δ d k = fun j ↦ nonEqGridCoord δ d ((k j : ℕ) + 1) := rfl

@[simp, grind =] theorem nonEqGridCellLower_apply (j : Fin d) :
    nonEqGridCellLower δ d k j = nonEqGridCoord δ d ((k j : ℕ) + 1) := rfl

/-- Upper corner $(x_{k_1}, \dots, x_{k_d})$ of the cell indexed by $k$. -/
noncomputable def nonEqGridCellUpper : Fin d → ℝ := fun j ↦ nonEqGridCoord δ d (k j : ℕ)

theorem nonEqGridCellUpper_def :
    nonEqGridCellUpper δ d k = fun j ↦ nonEqGridCoord δ d (k j : ℕ) := rfl

@[simp, grind =] theorem nonEqGridCellUpper_apply (j : Fin d) :
    nonEqGridCellUpper δ d k j = nonEqGridCoord δ d (k j : ℕ) := rfl

/-- The grid cell pair `(nonEqGridCellLower δ d k, nonEqGridCellUpper δ d k)`. -/
noncomputable def nonEqGridCell : (Fin d → ℝ) × (Fin d → ℝ) :=
  (nonEqGridCellLower δ d k, nonEqGridCellUpper δ d k)

theorem nonEqGridCell_def :
    nonEqGridCell δ d k = (nonEqGridCellLower δ d k, nonEqGridCellUpper δ d k) := rfl

@[simp, grind =] theorem nonEqGridCell_fst :
    (nonEqGridCell δ d k).1 = nonEqGridCellLower δ d k := rfl

@[simp, grind =] theorem nonEqGridCell_snd :
    (nonEqGridCell δ d k).2 = nonEqGridCellUpper δ d k := rfl

theorem nonEqGridCellLower_mem_nonEqGrid : nonEqGridCellLower δ d k ∈ nonEqGrid δ d :=
  mem_nonEqGrid_iff.mpr fun j ↦ mem_nonEqGridPoints1D_iff.mpr ⟨(k j : ℕ) + 1, (k j).isLt, rfl⟩

theorem nonEqGridCellUpper_mem_nonEqGrid : nonEqGridCellUpper δ d k ∈ nonEqGrid δ d :=
  mem_nonEqGrid_iff.mpr fun j ↦ mem_nonEqGridPoints1D_iff.mpr ⟨(k j : ℕ), (k j).isLt.le, rfl⟩
end CellDefs

section CellAPI
variable {δ : ℝ} {d : ℕ}
theorem nonEqGridCellLower_mem_closedUnitCube (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (k : Fin d → Fin (nonEqGridKappa δ d + 1)) : nonEqGridCellLower δ d k ∈ closedUnitCube d :=
  mem_closedUnitCube_of_mem_nonEqGrid hd hδ0 hδ1 (nonEqGridCellLower_mem_nonEqGrid δ d k)

theorem nonEqGridCellUpper_mem_closedUnitCube (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (k : Fin d → Fin (nonEqGridKappa δ d + 1)) : nonEqGridCellUpper δ d k ∈ closedUnitCube d :=
  mem_closedUnitCube_of_mem_nonEqGrid hd hδ0 hδ1 (nonEqGridCellUpper_mem_nonEqGrid δ d k)

theorem nonEqGridCellLower_le_nonEqGridCellUpper (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (k : Fin d → Fin (nonEqGridKappa δ d + 1)) :
    nonEqGridCellLower δ d k ≤ nonEqGridCellUpper δ d k := fun j ↦
  (nonEqGridCoord_succ_lt hd hδ0 hδ1 (Nat.lt_succ_iff.mp (k j).isLt)).le

/-- Distinct multi-indices produce distinct grid cells for $d \ge 2$ and $\delta \in (0, 1)$. -/
theorem injective_nonEqGridCell (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Function.Injective (nonEqGridCell δ d) := by
  intro k₁ k₂ h; ext j
  have hj := congrFun (congrArg Prod.snd h) j
  simp only [nonEqGridCell_snd, nonEqGridCellUpper_apply] at hj
  exact (strictAntiOn_nonEqGridCoord hd hδ0 hδ1).injOn (k₁ j).isLt.le (k₂ j).isLt.le hj
end CellAPI

/-- The finite cell cover $\mathcal{G}_\delta$ associated with $\Gamma_\delta$. -/
noncomputable def nonEqGridCells (δ : ℝ) (d : ℕ) : Finset ((Fin d → ℝ) × (Fin d → ℝ)) :=
  @Finset.image (Fin d → Fin (nonEqGridKappa δ d + 1)) ((Fin d → ℝ) × (Fin d → ℝ))
    (Classical.decEq _) (nonEqGridCell δ d) Finset.univ

theorem nonEqGridCells_def (δ : ℝ) (d : ℕ) :
    nonEqGridCells δ d =
      @Finset.image (Fin d → Fin (nonEqGridKappa δ d + 1)) ((Fin d → ℝ) × (Fin d → ℝ))
        (Classical.decEq _) (nonEqGridCell δ d) Finset.univ := rfl

@[simp, grind =] theorem mem_nonEqGridCells_iff {δ : ℝ} {d : ℕ} {p : (Fin d → ℝ) × (Fin d → ℝ)} :
    p ∈ nonEqGridCells δ d ↔
      ∃ k : Fin d → Fin (nonEqGridKappa δ d + 1), nonEqGridCell δ d k = p := by
  rw [nonEqGridCells_def, @Finset.mem_image _ _ (Classical.decEq _)]; simp

/-- Exact cardinality $|\mathcal{G}_\delta| = (\kappa(\delta, d) + 1)^d$. -/
theorem card_nonEqGridCells {δ : ℝ} {d : ℕ} (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (nonEqGridCells δ d).card = (nonEqGridKappa δ d + 1) ^ d := by
  rw [nonEqGridCells_def,
    @Finset.card_image_of_injective _ _ _ (Classical.decEq _) _
      (injective_nonEqGridCell hd hδ0 hδ1)]
  simp

/-- Asymptotic coefficient $\lim_{\delta \to 0^+} \delta^d |\mathcal{G}_\delta| =
\bigl(\frac{d}{d - 1} \ln d\bigr)^d$. -/
theorem tendsto_pow_mul_card_nonEqGridCells {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto (fun δ : ℝ ↦ δ ^ d * ((nonEqGridCells δ d).card : ℝ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((((d : ℝ) / ((d : ℝ) - 1)) * Real.log (d : ℝ)) ^ d)) := by
  have hbase : Tendsto (fun δ : ℝ ↦ δ * (nonEqGridKappa δ d : ℝ) + δ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((d : ℝ) / ((d : ℝ) - 1)) * Real.log (d : ℝ))) := by
    simpa using (tendsto_mul_nonEqGridKappa hd).add tendsto_id_nhdsWithin_Ioi_zero
  refine (hbase.pow d).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ
  rw [card_nonEqGridCells hd hδ.1 hδ.2]; push_cast; rw [← mul_pow]; congr 1; ring
end GridAndCells

/-! ### 4. Multilinear Weight Bound and Bracketing Cover Validity -/

section CoverValidity
/-- Multilinear interpolation inequality: for any finite set $s$, $\delta \in [0, 1]$, and
$t_i \in [0, 1]$, $\prod_{i \in s} (\delta + t_i (1 - \delta)) - (1 - \delta) \prod_{i \in s} t_i
\le \delta$. -/
theorem prod_add_mul_one_sub_sub_one_sub_mul_prod_le {ι : Type*} (s : Finset ι) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {t : ι → ℝ} (ht0 : ∀ i ∈ s, 0 ≤ t i) (ht1 : ∀ i ∈ s, t i ≤ 1) :
    (∏ i ∈ s, (δ + t i * (1 - δ))) - (1 - δ) * (∏ i ∈ s, t i) ≤ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ht0_s : ∀ i ∈ s, 0 ≤ t i := fun i hi ↦ ht0 i (Finset.mem_insert_of_mem hi)
    have ht1_s : ∀ i ∈ s, t i ≤ 1 := fun i hi ↦ ht1 i (Finset.mem_insert_of_mem hi)
    have hta0 : 0 ≤ t a := ht0 a (Finset.mem_insert_self a s)
    have hta1 : t a ≤ 1 := ht1 a (Finset.mem_insert_self a s)
    have hP_le : ∏ i ∈ s, (δ + t i * (1 - δ)) ≤ 1 := Finset.prod_le_one₀
      (fun i hi ↦ add_nonneg hδ0 (mul_nonneg (ht0_s i hi) (sub_nonneg.mpr hδ1)))
      (fun i hi ↦ by nlinarith [ht1_s i hi])
    have hid : (δ + t a * (1 - δ)) * (∏ i ∈ s, (δ + t i * (1 - δ))) -
          (1 - δ) * (t a * ∏ i ∈ s, t i) =
        (1 - t a) * δ * (∏ i ∈ s, (δ + t i * (1 - δ))) +
          t a * ((∏ i ∈ s, (δ + t i * (1 - δ))) - (1 - δ) * ∏ i ∈ s, t i) := by ring
    have h1 := mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hta1) hδ0) hP_le
    have h2 := mul_le_mul_of_nonneg_left (ih ht0_s ht1_s) hta0
    linarith

/-- Every non-equidistant grid cell has corner-space bracket weight at most $\delta$. -/
theorem bracketWeight_nonEqGridCell_le {δ : ℝ} {d : ℕ} (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (k : Fin d → Fin (nonEqGridKappa δ d + 1)) :
    bracketWeight (nonEqGridCellLower δ d k) (nonEqGridCellUpper δ d k) ≤ δ := by
  rw [bracketWeight_def, cornerVolume_def, cornerVolume_def]
  by_cases hbd : ∃ j₀ : Fin d, (k j₀ : ℕ) = nonEqGridKappa δ d
  · obtain ⟨j₀, hj₀⟩ := hbd
    have hlow_zero : ∏ j : Fin d, nonEqGridCellLower δ d k j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by
        rw [nonEqGridCellLower_apply, hj₀, nonEqGridCoord_succ_kappa])
    have hup_le : ∏ j : Fin d, nonEqGridCellUpper δ d k j ≤ nonEqGridCellUpper δ d k j₀ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      exact mul_le_of_le_one_right (nonEqGridCoord_nonneg hd hδ0 hδ1 _)
        (Finset.prod_le_one₀ (fun j _ ↦ nonEqGridCoord_nonneg hd hδ0 hδ1 _)
          (fun j _ ↦ nonEqGridCoord_le_one hd hδ0 hδ1 _))
    rw [hlow_zero, sub_zero]
    exact hup_le.trans (by
      rw [nonEqGridCellUpper_apply, hj₀, nonEqGridCoord_of_le le_rfl]
      exact nonEqGridSeq_nonEqGridKappa_le hd hδ0 hδ1)
  · push Not at hbd
    have hlt : ∀ j : Fin d, (k j : ℕ) < nonEqGridKappa δ d := fun j ↦
      lt_of_le_of_ne (Nat.lt_succ_iff.mp (k j).isLt) (hbd j)
    let t : Fin d → ℝ := fun j ↦ (nonEqGridSeq δ d (k j : ℕ) - δ) / (1 - δ)
    have hpos : 0 < 1 - δ := sub_pos.mpr hδ1
    have ht0 : ∀ j ∈ (Finset.univ : Finset (Fin d)), 0 ≤ t j := fun j _ ↦
      div_nonneg (sub_nonneg.mpr (by
        by_contra! hle
        exact (hlt j).not_ge ((nonEqGridSeq_le_iff_le_kappa hd hδ0 hδ1 _).mp hle.le))) hpos.le
    have ht1 : ∀ j ∈ (Finset.univ : Finset (Fin d)), t j ≤ 1 := fun j _ ↦ by
      rw [div_le_one hpos]; linarith [nonEqGridSeq_le_one hd hδ0 hδ1 (k j : ℕ)]
    have hup : ∀ j : Fin d, nonEqGridCellUpper δ d k j = δ + t j * (1 - δ) := fun j ↦ by
      rw [nonEqGridCellUpper_apply, nonEqGridCoord_of_le (hlt j).le]
      dsimp only [t]; field_simp [hpos.ne']; ring
    have hlow : ∀ j : Fin d, nonEqGridCellLower δ d k j = (1 - δ) ^ (1 / (d : ℝ)) * t j :=
      fun j ↦ by
        rw [nonEqGridCellLower_apply, nonEqGridCoord_of_le (hlt j), nonEqGridSeq_succ]
        dsimp only [t]; rw [← one_sub_mul_nonEqGridRatio (d := d) (by omega) hδ1]
        field_simp [hpos.ne']
    have hprod_low : ∏ j : Fin d, nonEqGridCellLower δ d k j = (1 - δ) * ∏ j : Fin d, t j := by
      simp_rw [hlow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [rpow_one_div_pow (by omega) hδ1]
    simp_rw [hup]; rw [hprod_low]
    exact prod_add_mul_one_sub_sub_one_sub_mul_prod_le Finset.univ hδ0.le hδ1.le ht0 ht1

theorem isDeltaBracket_nonEqGridCell {δ : ℝ} {d : ℕ} (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (k : Fin d → Fin (nonEqGridKappa δ d + 1)) :
    IsDeltaBracket δ (nonEqGridCellLower δ d k) (nonEqGridCellUpper δ d k) :=
  ⟨nonEqGridCellLower_mem_closedUnitCube hd hδ0 hδ1 k,
    nonEqGridCellUpper_mem_closedUnitCube hd hδ0 hδ1 k,
    nonEqGridCellLower_le_nonEqGridCellUpper hd hδ0 hδ1 k,
    bracketWeight_nonEqGridCell_le hd hδ0 hδ1 k⟩

/-- Every cell in $\mathcal{G}_\delta$ is a corner-space $\delta$-bracket. -/
theorem isDeltaBracket_of_mem_nonEqGridCells {δ : ℝ} {d : ℕ} (hd : 2 ≤ d) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {p : (Fin d → ℝ) × (Fin d → ℝ)} (hp : p ∈ nonEqGridCells δ d) :
    IsDeltaBracket δ p.1 p.2 := by
  obtain ⟨k, rfl⟩ := mem_nonEqGridCells_iff.mp hp
  exact isDeltaBracket_nonEqGridCell hd hδ0 hδ1 k

/-- Every $t \in [0, 1]$ lies in some interval $[c_{k + 1}, c_k]$ with $0 \le k \le \kappa$. -/
theorem exists_fin_nonEqGridCoord_succ_le_and_le (δ : ℝ) (d : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ k : Fin (nonEqGridKappa δ d + 1),
      nonEqGridCoord δ d ((k : ℕ) + 1) ≤ t ∧ t ≤ nonEqGridCoord δ d (k : ℕ) := by
  classical
  let S : Finset ℕ := (Finset.range (nonEqGridKappa δ d + 1)).filter
    fun i ↦ nonEqGridCoord δ d (i + 1) ≤ t
  have hmem : nonEqGridKappa δ d ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by rw [nonEqGridCoord_succ_kappa]; exact ht0⟩
  let m : ℕ := S.min' ⟨nonEqGridKappa δ d, hmem⟩
  have hm_mem := Finset.mem_filter.mp (Finset.min'_mem S ⟨nonEqGridKappa δ d, hmem⟩)
  refine ⟨⟨m, Finset.mem_range.mp hm_mem.1⟩, hm_mem.2, ?_⟩
  by_cases hm0 : m = 0
  · simpa [hm0, nonEqGridCoord_zero] using ht1
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hj_lt : j < nonEqGridKappa δ d + 1 := by have := Finset.mem_range.mp hm_mem.1; omega
    have hj_not : j ∉ S := fun hjS ↦ (by omega : ¬ m ≤ j) (Finset.min'_le S j hjS)
    have hnot_le : ¬ nonEqGridCoord δ d (j + 1) ≤ t := fun h ↦
      hj_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, h⟩)
    change t ≤ nonEqGridCoord δ d m; rw [hj]; exact (not_le.mp hnot_le).le

/-- Every point $x \in [0, 1]^d$ lies inside some cell of $\mathcal{G}_\delta$. -/
theorem exists_mem_nonEqGridCells_le_and_le (δ : ℝ) (d : ℕ) {x : Fin d → ℝ}
    (hx : x ∈ closedUnitCube d) : ∃ p ∈ nonEqGridCells δ d, p.1 ≤ x ∧ x ≤ p.2 := by
  have hcoord : ∀ j : Fin d, ∃ k : Fin (nonEqGridKappa δ d + 1),
      nonEqGridCoord δ d ((k : ℕ) + 1) ≤ x j ∧ x j ≤ nonEqGridCoord δ d (k : ℕ) := fun j ↦
    exists_fin_nonEqGridCoord_succ_le_and_le δ d
      (mem_closedUnitCube_iff.mp hx j).1 (mem_closedUnitCube_iff.mp hx j).2
  choose k hk using hcoord
  exact ⟨nonEqGridCell δ d k, mem_nonEqGridCells_iff.mpr ⟨k, rfl⟩,
    fun j ↦ (hk j).1, fun j ↦ (hk j).2⟩

/-- Covering inclusion $[0, 1]^d \subseteq \bigcup_{p \in \mathcal{G}_\delta} [p_1, p_2]$. -/
theorem closedUnitCube_subset_biUnion_nonEqGridCells (δ : ℝ) (d : ℕ) :
    closedUnitCube d ⊆ ⋃ p ∈ nonEqGridCells δ d, closedBox p.1 p.2 := fun _ hx ↦ by
  obtain ⟨p, hp, hlo, hhi⟩ := exists_mem_nonEqGridCells_le_and_le δ d hx
  exact Set.mem_iUnion₂.mpr ⟨p, hp, mem_closedBox_iff.mpr ⟨hlo, hhi⟩⟩

section BracketingBounds
variable {δ : ℝ} {d : ℕ}
/-- For $d \ge 2$ and $\delta \in (0, 1)$, $\mathcal{G}_\delta$ is a corner-space
$\delta$-bracketing cover of $[0, 1]^d$. -/
theorem isBracketingCover_nonEqGridCells (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsBracketingCover d δ (nonEqGridCells δ d) :=
  ⟨fun _ hp ↦ isDeltaBracket_of_mem_nonEqGridCells hd hδ0 hδ1 hp,
    closedUnitCube_subset_biUnion_nonEqGridCells δ d⟩

/-- Bracketing number bound $N_{[\,]}([0, 1]^d, \delta) \le |\mathcal{G}_\delta|$. -/
theorem bracketingNumber_le_card_nonEqGridCells (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    bracketingNumber d δ ≤ (nonEqGridCells δ d).card :=
  bracketingNumber_le_card (isBracketingCover_nonEqGridCells hd hδ0 hδ1)

/-- Bracketing number bound $N_{[\,]}([0, 1]^d, \delta) \le (\kappa(\delta, d) + 1)^d$. -/
theorem bracketingNumber_le_nonEqGridKappa_add_one_pow (hd : 2 ≤ d) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    bracketingNumber d δ ≤ ((nonEqGridKappa δ d + 1) ^ d : ℕ) := by
  simpa only [card_nonEqGridCells hd hδ0 hδ1] using
    bracketingNumber_le_card_nonEqGridCells hd hδ0 hδ1

/-- Corner-space bracketing number `.toNat` bound. -/
theorem bracketingNumber_toNat_le_nonEqGridKappa_add_one_pow (hd : 2 ≤ d) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) : (bracketingNumber d δ).toNat ≤ (nonEqGridKappa δ d + 1) ^ d :=
  ENat.toNat_le_of_le_natCast (bracketingNumber_le_nonEqGridKappa_add_one_pow hd hδ0 hδ1)

/-- Set-system bracketing number bound $N_{[\,]}(\mathcal{C}_d, \delta) \le
(\kappa(\delta, d) + 1)^d$. -/
theorem setBracketingNumber_anchoredBoxes_le_nonEqGridKappa_add_one_pow (hd : 2 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    setBracketingNumber (anchoredBoxes d) δ ≤ ((nonEqGridKappa δ d + 1) ^ d : ℕ) := by
  rw [← bracketingNumber_eq_setBracketingNumber_anchoredBoxes]
  exact bracketingNumber_le_nonEqGridKappa_add_one_pow hd hδ0 hδ1

/-- Set-system bracketing number `.toNat` bound. -/
theorem setBracketingNumber_anchoredBoxes_toNat_le_nonEqGridKappa_add_one_pow (hd : 2 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (setBracketingNumber (anchoredBoxes d) δ).toNat ≤ (nonEqGridKappa δ d + 1) ^ d :=
  ENat.toNat_le_of_le_natCast
    (setBracketingNumber_anchoredBoxes_le_nonEqGridKappa_add_one_pow hd hδ0 hδ1)
end BracketingBounds
end CoverValidity

end NumberTheory.BracketingCover
