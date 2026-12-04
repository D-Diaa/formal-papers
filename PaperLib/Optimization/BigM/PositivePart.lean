module

public import PaperLib.Optimization.BigM.IntervalIndicator

import Mathlib.Tactic.Linarith

/-!
# Big-$M$ Linearization of the Positive Part

Reusable mixed-integer linear programming infrastructure for modeling the piecewise-linear positive
part `y = max x 0` in mixed-integer linear programs (MILPs) over `ℝ` via a binary sign indicator
`δ ∈ {0, 1}` and a five-inequality Big-$M$ system.

## Main declarations

- **Five-inequality Big-$M$ positive-part system**: `Optimization.SatisfiesPosPartBigM`,
  `Optimization.satisfiesPosPartBigM_def`, `Optimization.satisfiesPosPartBigM_iff`,
  `Optimization.SatisfiesPosPartBigM.isBinary`, `Optimization.SatisfiesPosPartBigM.nonneg`,
  `Optimization.SatisfiesPosPartBigM.le_add`, `Optimization.SatisfiesPosPartBigM.sub_le`,
  `Optimization.SatisfiesPosPartBigM.neg_mul_le`, `Optimization.SatisfiesPosPartBigM.le_mul`,
  `Optimization.SatisfiesPosPartBigM.y_le_mul`.
- **Unconditional soundness and structural bounds**:
  `Optimization.SatisfiesPosPartBigM.eq_max_zero`,
  `Optimization.SatisfiesPosPartBigM.eq_zero_of_delta_eq_zero`,
  `Optimization.SatisfiesPosPartBigM.eq_self_of_delta_eq_one`,
  `Optimization.SatisfiesPosPartBigM.nonpos_of_delta_eq_zero`,
  `Optimization.SatisfiesPosPartBigM.nonneg_of_delta_eq_one`,
  `Optimization.SatisfiesPosPartBigM.delta_eq_one_of_pos`,
  `Optimization.SatisfiesPosPartBigM.delta_eq_zero_of_neg`,
  `Optimization.SatisfiesPosPartBigM.abs_le_bigM`,
  `Optimization.SatisfiesPosPartBigM.bigM_nonneg`,
  `Optimization.SatisfiesPosPartBigM.mono_bigM`.
- **Canonical completeness and equivalence**: `Optimization.satisfiesPosPartBigM_canonical`,
  `Optimization.exists_satisfiesPosPartBigM_iff`,
  `Optimization.satisfiesPosPartBigM_zero_ambiguous`,
  `Optimization.existsUnique_delta_of_ne_zero`.
- **Realized-supply and lost-demand identities**:
  `Optimization.SatisfiesPosPartBigM.sub_eq_min`,
  `Optimization.SatisfiesPosPartBigM.lost_demand_eq_max_zero`,
  `Optimization.SatisfiesPosPartBigM.sub_nonneg_of_nonneg`.
- **LP relaxation gap, infeasibility, and sharpness witnesses**:
  `Optimization.exists_lpRelaxation_gap_posPart`,
  `Optimization.not_exists_satisfiesPosPartBigM_of_bigM_lt_abs`,
  `Optimization.exists_not_eq_max_zero_without_y_le_mul`,
  `Optimization.exists_not_eq_max_zero_without_le_mul`,
  `Optimization.satisfiesPosPartBigM_witnesses`.
-/

@[expose] public section

namespace Optimization

/-! ### Five-inequality Big-$M$ linearization of `y = max x 0` -/

section PosPartBigM

/-- Five-inequality Big-$M$ MILP linearization of `y = max x 0` via binary indicator `δ ∈ {0, 1}`
and bound constant `M`: `0 ≤ y`, `y ≤ x + (1 - δ) * M`, `x - (1 - δ) * M ≤ y`,
`-(1 - δ) * M ≤ x`, `x ≤ δ * M`, and `y ≤ δ * M`. -/
def SatisfiesPosPartBigM (x y δ M : ℝ) : Prop :=
  IsBinary δ ∧ 0 ≤ y ∧
  y ≤ x + (1 - δ) * M ∧
  x - (1 - δ) * M ≤ y ∧
  -(1 - δ) * M ≤ x ∧
  x ≤ δ * M ∧
  y ≤ δ * M

lemma satisfiesPosPartBigM_def (x y δ M : ℝ) :
    SatisfiesPosPartBigM x y δ M =
      (IsBinary δ ∧ 0 ≤ y ∧
        y ≤ x + (1 - δ) * M ∧
        x - (1 - δ) * M ≤ y ∧
        -(1 - δ) * M ≤ x ∧
        x ≤ δ * M ∧
        y ≤ δ * M) := rfl

@[simp, grind =]
lemma satisfiesPosPartBigM_iff (x y δ M : ℝ) :
    SatisfiesPosPartBigM x y δ M ↔
      IsBinary δ ∧ 0 ≤ y ∧
      y ≤ x + (1 - δ) * M ∧
      x - (1 - δ) * M ≤ y ∧
      -(1 - δ) * M ≤ x ∧
      x ≤ δ * M ∧
      y ≤ δ * M := Iff.rfl

/-- Projection: the indicator `δ` in `SatisfiesPosPartBigM x y δ M` is binary. -/
lemma SatisfiesPosPartBigM.isBinary {x y δ M : ℝ} (h : SatisfiesPosPartBigM x y δ M) :
    IsBinary δ :=
  h.1

/-- Projection: `0 ≤ y` under `SatisfiesPosPartBigM x y δ M`. -/
lemma SatisfiesPosPartBigM.nonneg {x y δ M : ℝ} (h : SatisfiesPosPartBigM x y δ M) :
    0 ≤ y :=
  h.2.1

/-- Projection: `y ≤ x + (1 - δ) * M` under `SatisfiesPosPartBigM x y δ M`. -/
lemma SatisfiesPosPartBigM.le_add {x y δ M : ℝ} (h : SatisfiesPosPartBigM x y δ M) :
    y ≤ x + (1 - δ) * M :=
  h.2.2.1

/-- Projection: `x - (1 - δ) * M ≤ y` under `SatisfiesPosPartBigM x y δ M`. -/
lemma SatisfiesPosPartBigM.sub_le {x y δ M : ℝ} (h : SatisfiesPosPartBigM x y δ M) :
    x - (1 - δ) * M ≤ y :=
  h.2.2.2.1

/-- Projection: `-(1 - δ) * M ≤ x` under `SatisfiesPosPartBigM x y δ M`. -/
lemma SatisfiesPosPartBigM.neg_mul_le {x y δ M : ℝ} (h : SatisfiesPosPartBigM x y δ M) :
    -(1 - δ) * M ≤ x :=
  h.2.2.2.2.1

/-- Projection: `x ≤ δ * M` under `SatisfiesPosPartBigM x y δ M`. -/
lemma SatisfiesPosPartBigM.le_mul {x y δ M : ℝ} (h : SatisfiesPosPartBigM x y δ M) :
    x ≤ δ * M :=
  h.2.2.2.2.2.1

/-- Projection: `y ≤ δ * M` under `SatisfiesPosPartBigM x y δ M`. -/
lemma SatisfiesPosPartBigM.y_le_mul {x y δ M : ℝ} (h : SatisfiesPosPartBigM x y δ M) :
    y ≤ δ * M :=
  h.2.2.2.2.2.2

lemma satisfiesPosPartBigM_zero_iff (x y M : ℝ) :
    SatisfiesPosPartBigM x y 0 M ↔ y = 0 ∧ -M ≤ x ∧ x ≤ 0 := by
  simp only [satisfiesPosPartBigM_iff, isBinary_zero, true_and, sub_zero, one_mul, neg_mul,
    zero_mul]
  constructor
  · rintro ⟨hy0, _, _, hMx, hx0, hy_le⟩
    exact ⟨le_antisymm hy_le hy0, hMx, hx0⟩
  · rintro ⟨rfl, hMx, hx0⟩
    exact ⟨le_rfl, by linarith, by linarith, hMx, hx0, le_rfl⟩

lemma satisfiesPosPartBigM_one_iff (x y M : ℝ) :
    SatisfiesPosPartBigM x y 1 M ↔ y = x ∧ 0 ≤ x ∧ x ≤ M := by
  simp only [satisfiesPosPartBigM_iff, isBinary_one, true_and, sub_self, zero_mul, add_zero,
    sub_zero, neg_zero, one_mul]
  constructor
  · rintro ⟨_, hyx, hxy, hx0, hxM, _⟩
    exact ⟨le_antisymm hyx hxy, hx0, hxM⟩
  · rintro ⟨rfl, hx0, hxM⟩
    exact ⟨hx0, le_rfl, le_rfl, hx0, hxM, hxM⟩

end PosPartBigM

/-! ### Unconditional soundness and structural bounds -/

section Soundness

/-- When `δ = 0`, any solution of `SatisfiesPosPartBigM x y δ M` satisfies `y = 0`. -/
theorem SatisfiesPosPartBigM.eq_zero_of_delta_eq_zero {x y δ M : ℝ}
    (h : SatisfiesPosPartBigM x y δ M) (hδ : δ = 0) : y = 0 := by
  subst hδ
  exact ((satisfiesPosPartBigM_zero_iff x y M).mp h).1

/-- When `δ = 1`, any solution of `SatisfiesPosPartBigM x y δ M` satisfies `y = x`. -/
theorem SatisfiesPosPartBigM.eq_self_of_delta_eq_one {x y δ M : ℝ}
    (h : SatisfiesPosPartBigM x y δ M) (hδ : δ = 1) : y = x := by
  subst hδ
  exact ((satisfiesPosPartBigM_one_iff x y M).mp h).1

/-- When `δ = 0`, any solution of `SatisfiesPosPartBigM x y δ M` satisfies `x ≤ 0`. -/
theorem SatisfiesPosPartBigM.nonpos_of_delta_eq_zero {x y δ M : ℝ}
    (h : SatisfiesPosPartBigM x y δ M) (hδ : δ = 0) : x ≤ 0 := by
  subst hδ
  exact ((satisfiesPosPartBigM_zero_iff x y M).mp h).2.2

/-- When `δ = 1`, any solution of `SatisfiesPosPartBigM x y δ M` satisfies `0 ≤ x`. -/
theorem SatisfiesPosPartBigM.nonneg_of_delta_eq_one {x y δ M : ℝ}
    (h : SatisfiesPosPartBigM x y δ M) (hδ : δ = 1) : 0 ≤ x := by
  subst hδ
  exact ((satisfiesPosPartBigM_one_iff x y M).mp h).2.1

/-- Unconditional soundness: every feasible solution of `SatisfiesPosPartBigM x y δ M` satisfies
`y = max x 0`, without requiring an a priori sign assumption on `M`. -/
theorem SatisfiesPosPartBigM.eq_max_zero {x y δ M : ℝ} (h : SatisfiesPosPartBigM x y δ M) :
    y = max x 0 := by
  rcases h.isBinary with rfl | rfl
  · rw [h.eq_zero_of_delta_eq_zero rfl, max_eq_right (h.nonpos_of_delta_eq_zero rfl)]
  · rw [h.eq_self_of_delta_eq_one rfl, max_eq_left (h.nonneg_of_delta_eq_one rfl)]

/-- If `x > 0`, any feasible solution of `SatisfiesPosPartBigM x y δ M` forces `δ = 1`. -/
theorem SatisfiesPosPartBigM.delta_eq_one_of_pos {x y δ M : ℝ}
    (h : SatisfiesPosPartBigM x y δ M) (hx : 0 < x) : δ = 1 :=
  h.isBinary.eq_one_of_ne_zero fun h0 ↦ not_le.mpr hx (h.nonpos_of_delta_eq_zero h0)

/-- If `x < 0`, any feasible solution of `SatisfiesPosPartBigM x y δ M` forces `δ = 0`. -/
theorem SatisfiesPosPartBigM.delta_eq_zero_of_neg {x y δ M : ℝ}
    (h : SatisfiesPosPartBigM x y δ M) (hx : x < 0) : δ = 0 :=
  h.isBinary.eq_zero_of_ne_one fun h1 ↦ not_le.mpr hx (h.nonneg_of_delta_eq_one h1)

/-- Feasibility of `SatisfiesPosPartBigM x y δ M` implies the magnitude bound `|x| ≤ M`. -/
theorem SatisfiesPosPartBigM.abs_le_bigM {x y δ M : ℝ} (h : SatisfiesPosPartBigM x y δ M) :
    |x| ≤ M := by
  rcases h.isBinary with rfl | rfl
  · obtain ⟨_, hMx, hx0⟩ := (satisfiesPosPartBigM_zero_iff x y M).mp h
    exact abs_le.mpr ⟨hMx, by linarith⟩
  · obtain ⟨_, hx0, hxM⟩ := (satisfiesPosPartBigM_one_iff x y M).mp h
    exact abs_le.mpr ⟨by linarith, hxM⟩

/-- Feasibility of `SatisfiesPosPartBigM x y δ M` automatically forces `0 ≤ M`. -/
theorem SatisfiesPosPartBigM.bigM_nonneg {x y δ M : ℝ} (h : SatisfiesPosPartBigM x y δ M) :
    0 ≤ M :=
  (abs_nonneg x).trans h.abs_le_bigM

/-- Monotonicity in the Big-$M$ constant: increasing `M` to `M'` preserves
`SatisfiesPosPartBigM`. -/
theorem SatisfiesPosPartBigM.mono_bigM {x y δ M M' : ℝ}
    (h : SatisfiesPosPartBigM x y δ M) (hM : M ≤ M') :
    SatisfiesPosPartBigM x y δ M' := by
  have h1 : (1 - δ) * M ≤ (1 - δ) * M' :=
    mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr h.isBinary.le_one)
  have h2 : δ * M ≤ δ * M' := mul_le_mul_of_nonneg_left hM h.isBinary.nonneg
  exact ⟨h.isBinary, h.nonneg, by linarith [h.le_add], by linarith [h.sub_le],
    by linarith [h.neg_mul_le], h.le_mul.trans h2, h.y_le_mul.trans h2⟩

end Soundness

/-! ### Canonical completeness and equivalence -/

section Completeness

/-- Canonical completeness: whenever `|x| ≤ M`, setting `y = max x 0` and
`δ = if 0 ≤ x then 1 else 0` satisfies `SatisfiesPosPartBigM x y δ M`. -/
theorem satisfiesPosPartBigM_canonical {x M : ℝ} (hM : |x| ≤ M) :
    SatisfiesPosPartBigM x (max x 0) (if 0 ≤ x then 1 else 0) M := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hM
  split_ifs with hx
  · rw [satisfiesPosPartBigM_one_iff, max_eq_left hx]
    exact ⟨rfl, hx, hhi⟩
  · have hxlt : x < 0 := not_le.mp hx
    rw [satisfiesPosPartBigM_zero_iff, max_eq_right hxlt.le]
    exact ⟨rfl, hlo, hxlt.le⟩

/-- Exact equivalence: there exists a binary indicator `δ` satisfying
`SatisfiesPosPartBigM x y δ M` if and only if `y = max x 0` and `|x| ≤ M`. -/
theorem exists_satisfiesPosPartBigM_iff {x y M : ℝ} :
    (∃ δ : ℝ, SatisfiesPosPartBigM x y δ M) ↔ y = max x 0 ∧ |x| ≤ M :=
  ⟨fun ⟨_, h⟩ ↦ ⟨h.eq_max_zero, h.abs_le_bigM⟩,
    fun ⟨hy, hM⟩ ↦ ⟨if 0 ≤ x then 1 else 0, hy ▸ satisfiesPosPartBigM_canonical hM⟩⟩

/-- Boundary ambiguity at `x = 0`: whenever `0 ≤ M`, both `δ = 0` and `δ = 1` satisfy
`SatisfiesPosPartBigM 0 0 δ M`. -/
theorem satisfiesPosPartBigM_zero_ambiguous {M : ℝ} (hM : 0 ≤ M) :
    SatisfiesPosPartBigM 0 0 0 M ∧ SatisfiesPosPartBigM 0 0 1 M := by
  rw [satisfiesPosPartBigM_zero_iff, satisfiesPosPartBigM_one_iff]
  exact ⟨⟨rfl, by linarith, le_rfl⟩, ⟨rfl, le_rfl, hM⟩⟩

/-- Indicator uniqueness away from zero: whenever `x ≠ 0` and `|x| ≤ M`, there exists a unique
`δ : ℝ` satisfying `SatisfiesPosPartBigM x (max x 0) δ M`. -/
theorem existsUnique_delta_of_ne_zero {x M : ℝ} (hx : x ≠ 0) (hM : |x| ≤ M) :
    ∃! δ : ℝ, SatisfiesPosPartBigM x (max x 0) δ M := by
  refine ⟨if 0 ≤ x then 1 else 0, satisfiesPosPartBigM_canonical hM, fun δ h ↦ ?_⟩
  split_ifs with h0
  · exact h.delta_eq_one_of_pos (lt_of_le_of_ne h0 hx.symm)
  · exact h.delta_eq_zero_of_neg (not_le.mp h0)

end Completeness

/-! ### Realized-supply and lost-demand identities -/

section SupplyDemand

/-- Realized-supply / truncated-min identity: if `SatisfiesPosPartBigM (a - b) y δ M`, then
`a - y = min a b`. -/
theorem SatisfiesPosPartBigM.sub_eq_min {a b y δ M : ℝ}
    (h : SatisfiesPosPartBigM (a - b) y δ M) :
    a - y = min a b := by
  rw [h.eq_max_zero]
  rcases le_or_gt a b with hab | hba
  · rw [max_eq_right (sub_nonpos.mpr hab), min_eq_left hab, sub_zero]
  · rw [max_eq_left (sub_nonneg.mpr hba.le), min_eq_right hba.le, sub_sub_cancel]

/-- Lost-demand identity: if `SatisfiesPosPartBigM (a - b) y δ M`, then the unmet demand
`b - (a - y)` equals `max (b - a) 0`. -/
theorem SatisfiesPosPartBigM.lost_demand_eq_max_zero {a b y δ M : ℝ}
    (h : SatisfiesPosPartBigM (a - b) y δ M) :
    b - (a - y) = max (b - a) 0 := by
  rw [h.sub_eq_min]
  rcases le_or_gt a b with hab | hba
  · rw [min_eq_left hab, max_eq_left (sub_nonneg.mpr hab)]
  · rw [min_eq_right hba.le, sub_self, max_eq_right (sub_nonpos.mpr hba.le)]

/-- Nonnegativity and capacity/demand bounds for realized supply: if `0 ≤ a`, `0 ≤ b`, and
`SatisfiesPosPartBigM (a - b) y δ M`, then `0 ≤ a - y`, `a - y ≤ a`, and `a - y ≤ b`. -/
theorem SatisfiesPosPartBigM.sub_nonneg_of_nonneg {a b y δ M : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : SatisfiesPosPartBigM (a - b) y δ M) :
    0 ≤ a - y ∧ a - y ≤ a ∧ a - y ≤ b := by
  rw [h.sub_eq_min]
  exact ⟨le_min ha hb, min_le_left a b, min_le_right a b⟩

end SupplyDemand

/-! ### LP relaxation gap, infeasibility, and constraint-sharpness witnesses -/

section Witnesses

/-- LP relaxation gap: relaxing `IsBinary δ` to `δ ∈ [0, 1]` admits a feasible point
`(x, y, δ, M) = (1, 0, 1 / 2, 2)` satisfying `0 ≤ y` and all five linear inequalities, yet
`y = 0 ≠ 1 = max x 0`. -/
theorem exists_lpRelaxation_gap_posPart :
    ∃ x y δ M : ℝ, δ ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ y ∧
      y ≤ x + (1 - δ) * M ∧ x - (1 - δ) * M ≤ y ∧
      -(1 - δ) * M ≤ x ∧ x ≤ δ * M ∧ y ≤ δ * M ∧ y ≠ max x 0 := by
  refine ⟨1, 0, 1 / 2, 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num

/-- Big-$M$ infeasibility: whenever `M < |x|`, no pair `(y, δ)` satisfies
`SatisfiesPosPartBigM x y δ M`. -/
theorem not_exists_satisfiesPosPartBigM_of_bigM_lt_abs {x M : ℝ} (hM : M < |x|) :
    ¬ ∃ y δ : ℝ, SatisfiesPosPartBigM x y δ M :=
  fun ⟨_, _, h⟩ ↦ not_le.mpr hM h.abs_le_bigM

/-- Constraint sharpness for `y ≤ δ * M`: dropping `y ≤ δ * M` allows `(x, y, δ, M) = (-1, 1, 0, 2)`
to satisfy `IsBinary δ`, `0 ≤ y`, and the remaining four linear inequalities, yet
`y = 1 ≠ 0 = max (-1) 0`. -/
theorem exists_not_eq_max_zero_without_y_le_mul :
    ∃ x y δ M : ℝ, IsBinary δ ∧ 0 ≤ y ∧
      y ≤ x + (1 - δ) * M ∧ x - (1 - δ) * M ≤ y ∧
      -(1 - δ) * M ≤ x ∧ x ≤ δ * M ∧ y ≠ max x 0 := by
  refine ⟨-1, 1, 0, 2, isBinary_zero, ?_⟩
  norm_num

/-- Constraint sharpness for `x ≤ δ * M`: dropping `x ≤ δ * M` allows `(x, y, δ, M) = (1, 0, 0, 2)`
with `x > 0`, `δ = 0`, `y = 0` to satisfy `IsBinary δ`, `0 ≤ y`, and the remaining four linear
inequalities, violating `y = max x 0`. -/
theorem exists_not_eq_max_zero_without_le_mul :
    ∃ x y δ M : ℝ, IsBinary δ ∧ 0 ≤ y ∧
      y ≤ x + (1 - δ) * M ∧ x - (1 - δ) * M ≤ y ∧
      -(1 - δ) * M ≤ x ∧ y ≤ δ * M ∧ 0 < x ∧ δ = 0 ∧ y = 0 ∧ y ≠ max x 0 := by
  refine ⟨1, 0, 0, 2, isBinary_zero, ?_⟩
  norm_num

/-- Concrete nontrivial positive witnesses for `SatisfiesPosPartBigM` across all three sign regimes
(`x > 0`, `x < 0`, and `x = 0` with both `δ = 0` and `δ = 1`). -/
theorem satisfiesPosPartBigM_witnesses :
    (SatisfiesPosPartBigM 3 3 1 5 ∧ max (3 : ℝ) 0 = 3) ∧
    (SatisfiesPosPartBigM (-2) 0 0 5 ∧ max (-2 : ℝ) 0 = 0) ∧
    (SatisfiesPosPartBigM 0 0 0 5 ∧ SatisfiesPosPartBigM 0 0 1 5 ∧ max (0 : ℝ) 0 = 0) := by
  simp only [satisfiesPosPartBigM_iff, isBinary_iff]
  norm_num

end Witnesses

end Optimization
