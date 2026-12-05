module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Wächter–Biegler Filter Line-Search Foundations and Global Feasibility

Foundational theory of two-dimensional `(θ, f)` filter sets, switching and Armijo acceptance
predicates, minimum trial step-size thresholds, and global feasibility convergence (`θ_k → 0`)
for constrained nonlinear optimization line-search methods in the framework of Wächter and
Biegler.

Pairs `(θ, f) ∈ ℝ × ℝ` represent constraint violation `θ ≥ 0` and objective (or barrier) value
`f ∈ ℝ`. Each filter-augmenting iteration adds an open upper-right taboo quadrant
`filterTabooCone P θ_k f_k` to the forbidden set `F_k`, enforcing pairwise filter sufficient
decrease on all subsequent iterates, while non-augmenting (`f`-type) iterations enforce
switching-coupled objective decrease.

## Main declarations

- **Hyperparameters & admissibility**: `Optimization.FilterParams`,
  `Optimization.FilterParams.IsAdmissible`, `Optimization.defaultFilterParams`,
  `Optimization.defaultFilterParams_isAdmissible`.
- **Taboo cones, filters & acceptance predicates**: `Optimization.filterTabooCone`,
  `Optimization.augmentFilter`, `Optimization.initialFilter`, `Optimization.initialFilter_top`,
  `Optimization.mem_initialFilter_coe`, `Optimization.IsFilterAcceptable`,
  `Optimization.IsFilterSufficientDecrease`, `Optimization.SatisfiesSwitching`,
  `Optimization.SatisfiesFilterArmijo`, `Optimization.filterMinStep`.
- **Duality, monotonicity, positivity floor & switching algebra**:
  `Optimization.not_mem_filterTabooCone_iff_isFilterSufficientDecrease`,
  `Optimization.isFilterAcceptable_augmentFilter_iff`, `Optimization.IsUpperFilter`,
  `Optimization.isUpperFilter_initialFilter`, `Optimization.IsUpperFilter.augmentFilter`,
  `Optimization.IsUpperFilter.isFilterAcceptable_of_le`, `Optimization.HasFilterPosFloor`,
  `Optimization.hasFilterPosFloor_initialFilter`,
  `Optimization.hasFilterPosFloor_initialFilter_coe`,
  `Optimization.HasFilterPosFloor.augmentFilter`, `Optimization.satisfiesSwitching_mul_iff`,
  `Optimization.filterMinStep_le_γθ`, `Optimization.filterMinStep_le_γf_mul_div`,
  `Optimization.filterMinStep_le_switching_threshold`, `Optimization.filterMinStep_zero_of_neg`,
  `Optimization.neg_model_gt_of_satisfiesSwitching_sf_eq_one`,
  `Optimization.neg_model_gt_of_satisfiesSwitching_bdd`.
- **Finiteness of filter augmentations & global feasibility (`θ_k → 0`)**:
  `Optimization.isFilterSufficientDecrease_of_lt_of_mem`,
  `Optimization.finite_filterAugment_ge_of_bddBelow`,
  `Optimization.tendsto_theta_zero_of_filter_or_decrease`,
  `Optimization.tendsto_theta_zero_of_filterArmijo_sf_eq_one`,
  `Optimization.tendsto_theta_zero_of_filterArmijo_bdd`.
- **Concrete trajectory & unbounded-below sharpness**:
  `Optimization.exists_alternating_filter_trajectory_tendsto_zero`,
  `Optimization.exists_not_tendsto_theta_zero_of_unbounded_below`.
-/

@[expose] public section

namespace Optimization

/-! ### Filter parameters and admissibility -/

/-- Hyperparameters of the Wächter–Biegler filter line-search method: filter-envelope margins
`γθ, γf ∈ (0, 1)`, switching-condition coefficient `δ > 0` and exponents `sθ > 1`, `sf ≥ 1`,
minimum-stepsize safety factor `γα ∈ (0, 1]`, Armijo sufficient-decrease slope `ηf ∈ (0, 1 / 2)`,
and backtracking contraction bounds `0 < τ₁ ≤ τ₂ < 1`. -/
@[ext]
structure FilterParams where
  /-- Relative constraint-violation filter envelope margin `γ_θ ∈ (0, 1)`. -/
  γθ : ℝ
  /-- Objective-to-infeasibility filter envelope slope `γ_f ∈ (0, 1)`. -/
  γf : ℝ
  /-- Switching-condition proportionality constant `δ > 0`. -/
  δ : ℝ
  /-- Minimum-stepsize safety factor `γ_α ∈ (0, 1]`. -/
  γα : ℝ
  /-- Infeasibility exponent `s_θ > 1` in the switching condition. -/
  sθ : ℝ
  /-- Model-decrease exponent `s_f ≥ 1` in the switching condition. -/
  sf : ℝ
  /-- Armijo sufficient-decrease parameter `η_f ∈ (0, 1 / 2)`. -/
  ηf : ℝ
  /-- Lower backtracking contraction factor `τ₁ > 0`. -/
  τ₁ : ℝ
  /-- Upper backtracking contraction factor `τ₂ ∈ [τ₁, 1)`. -/
  τ₂ : ℝ

/-- Admissibility of Wächter–Biegler filter line-search parameters:
`0 < γθ < 1`, `0 < γf < 1`, `0 < δ`, `0 < γα ≤ 1`, `1 < sθ`, `1 ≤ sf`, `0 < ηf < 1 / 2`, and
`0 < τ₁ ≤ τ₂ < 1`. -/
def FilterParams.IsAdmissible (P : FilterParams) : Prop :=
  0 < P.γθ ∧ P.γθ < 1 ∧ 0 < P.γf ∧ P.γf < 1 ∧ 0 < P.δ ∧ 0 < P.γα ∧ P.γα ≤ 1 ∧
    1 < P.sθ ∧ 1 ≤ P.sf ∧ 0 < P.ηf ∧ P.ηf < 1 / 2 ∧ 0 < P.τ₁ ∧ P.τ₁ ≤ P.τ₂ ∧ P.τ₂ < 1

theorem FilterParams.isAdmissible_def (P : FilterParams) :
    P.IsAdmissible =
      (0 < P.γθ ∧ P.γθ < 1 ∧ 0 < P.γf ∧ P.γf < 1 ∧ 0 < P.δ ∧ 0 < P.γα ∧ P.γα ≤ 1 ∧
        1 < P.sθ ∧ 1 ≤ P.sf ∧ 0 < P.ηf ∧ P.ηf < 1 / 2 ∧
        0 < P.τ₁ ∧ P.τ₁ ≤ P.τ₂ ∧ P.τ₂ < 1) := rfl

@[simp, grind =]
theorem FilterParams.isAdmissible_iff (P : FilterParams) :
    P.IsAdmissible ↔
      0 < P.γθ ∧ P.γθ < 1 ∧ 0 < P.γf ∧ P.γf < 1 ∧ 0 < P.δ ∧ 0 < P.γα ∧ P.γα ≤ 1 ∧
        1 < P.sθ ∧ 1 ≤ P.sf ∧ 0 < P.ηf ∧ P.ηf < 1 / 2 ∧
        0 < P.τ₁ ∧ P.τ₁ ≤ P.τ₂ ∧ P.τ₂ < 1 := Iff.rfl

/-- Strict positivity of `γθ` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.γθ_pos {P : FilterParams} (h : P.IsAdmissible) : 0 < P.γθ := h.1

/-- Strict upper bound `γθ < 1` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.γθ_lt_one {P : FilterParams} (h : P.IsAdmissible) : P.γθ < 1 :=
  h.2.1

/-- Strict positivity of `1 - γθ` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.one_sub_γθ_pos {P : FilterParams} (h : P.IsAdmissible) :
    0 < 1 - P.γθ := sub_pos.mpr h.γθ_lt_one

/-- Strict upper bound `1 - γθ < 1` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.one_sub_γθ_lt_one {P : FilterParams} (h : P.IsAdmissible) :
    1 - P.γθ < 1 := sub_lt_self 1 h.γθ_pos

/-- Strict positivity of `γf` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.γf_pos {P : FilterParams} (h : P.IsAdmissible) : 0 < P.γf :=
  h.2.2.1

/-- Strict upper bound `γf < 1` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.γf_lt_one {P : FilterParams} (h : P.IsAdmissible) : P.γf < 1 :=
  h.2.2.2.1

/-- Strict positivity of `1 - γf` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.one_sub_γf_pos {P : FilterParams} (h : P.IsAdmissible) :
    0 < 1 - P.γf := sub_pos.mpr h.γf_lt_one

/-- Strict positivity of `δ` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.δ_pos {P : FilterParams} (h : P.IsAdmissible) : 0 < P.δ :=
  h.2.2.2.2.1

/-- Strict positivity of `γα` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.γα_pos {P : FilterParams} (h : P.IsAdmissible) : 0 < P.γα :=
  h.2.2.2.2.2.1

/-- Upper bound `γα ≤ 1` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.γα_le_one {P : FilterParams} (h : P.IsAdmissible) : P.γα ≤ 1 :=
  h.2.2.2.2.2.2.1

/-- Superlinear infeasibility exponent `1 < sθ` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.one_lt_sθ {P : FilterParams} (h : P.IsAdmissible) : 1 < P.sθ :=
  h.2.2.2.2.2.2.2.1

/-- Strict positivity of `sθ` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.sθ_pos {P : FilterParams} (h : P.IsAdmissible) : 0 < P.sθ :=
  zero_lt_one.trans h.one_lt_sθ

/-- Non-vanishing of `sθ` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.sθ_ne_zero {P : FilterParams} (h : P.IsAdmissible) :
    P.sθ ≠ 0 := h.sθ_pos.ne'

/-- Lower bound `1 ≤ sf` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.one_le_sf {P : FilterParams} (h : P.IsAdmissible) : 1 ≤ P.sf :=
  h.2.2.2.2.2.2.2.2.1

/-- Strict positivity of `sf` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.sf_pos {P : FilterParams} (h : P.IsAdmissible) : 0 < P.sf :=
  zero_lt_one.trans_le h.one_le_sf

/-- Nonnegativity of `sf - 1` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.sf_sub_one_nonneg {P : FilterParams} (h : P.IsAdmissible) :
    0 ≤ P.sf - 1 := sub_nonneg.mpr h.one_le_sf

/-- Strict positivity of `ηf` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.ηf_pos {P : FilterParams} (h : P.IsAdmissible) : 0 < P.ηf :=
  h.2.2.2.2.2.2.2.2.2.1

/-- Strict upper bound `ηf < 1 / 2` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.ηf_lt_half {P : FilterParams} (h : P.IsAdmissible) :
    P.ηf < 1 / 2 := h.2.2.2.2.2.2.2.2.2.2.1

/-- Strict upper bound `ηf < 1` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.ηf_lt_one {P : FilterParams} (h : P.IsAdmissible) : P.ηf < 1 :=
  h.ηf_lt_half.trans (by norm_num)

/-- Strict positivity of `τ₁` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.τ₁_pos {P : FilterParams} (h : P.IsAdmissible) : 0 < P.τ₁ :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

/-- Ordering `τ₁ ≤ τ₂` of backtracking contraction factors for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.τ₁_le_τ₂ {P : FilterParams} (h : P.IsAdmissible) :
    P.τ₁ ≤ P.τ₂ := h.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Strict contraction bound `τ₂ < 1` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.τ₂_lt_one {P : FilterParams} (h : P.IsAdmissible) : P.τ₂ < 1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Strict positivity of `τ₂` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.τ₂_pos {P : FilterParams} (h : P.IsAdmissible) : 0 < P.τ₂ :=
  h.τ₁_pos.trans_le h.τ₁_le_τ₂

/-- Strict contraction bound `τ₁ < 1` for admissible filter parameters. -/
theorem FilterParams.IsAdmissible.τ₁_lt_one {P : FilterParams} (h : P.IsAdmissible) : P.τ₁ < 1 :=
  h.τ₁_le_τ₂.trans_lt h.τ₂_lt_one

/-- Canonical concrete hyperparameter tuple for Wächter–Biegler filter line search:
`γθ = 1 / 10`, `γf = 1 / 10`, `δ = 1 / 4`, `γα = 1 / 2`, `sθ = 2`, `sf = 2`, `ηf = 1 / 4`,
`τ₁ = 1 / 4`, `τ₂ = 3 / 4`. -/
noncomputable def defaultFilterParams : FilterParams :=
  { γθ := 1 / 10, γf := 1 / 10, δ := 1 / 4, γα := 1 / 2,
    sθ := 2, sf := 2, ηf := 1 / 4, τ₁ := 1 / 4, τ₂ := 3 / 4 }

theorem defaultFilterParams_def :
    defaultFilterParams =
      { γθ := 1 / 10, γf := 1 / 10, δ := 1 / 4, γα := 1 / 2,
        sθ := 2, sf := 2, ηf := 1 / 4, τ₁ := 1 / 4, τ₂ := 3 / 4 } := rfl

@[simp, grind =] theorem defaultFilterParams_γθ : defaultFilterParams.γθ = 1 / 10 := rfl

@[simp, grind =] theorem defaultFilterParams_γf : defaultFilterParams.γf = 1 / 10 := rfl

@[simp, grind =] theorem defaultFilterParams_δ : defaultFilterParams.δ = 1 / 4 := rfl

@[simp, grind =] theorem defaultFilterParams_γα : defaultFilterParams.γα = 1 / 2 := rfl

@[simp, grind =] theorem defaultFilterParams_sθ : defaultFilterParams.sθ = 2 := rfl

@[simp, grind =] theorem defaultFilterParams_sf : defaultFilterParams.sf = 2 := rfl

@[simp, grind =] theorem defaultFilterParams_ηf : defaultFilterParams.ηf = 1 / 4 := rfl

@[simp, grind =] theorem defaultFilterParams_τ₁ : defaultFilterParams.τ₁ = 1 / 4 := rfl

@[simp, grind =] theorem defaultFilterParams_τ₂ : defaultFilterParams.τ₂ = 3 / 4 := rfl

/-- The canonical concrete filter parameter tuple `defaultFilterParams` is admissible. -/
theorem defaultFilterParams_isAdmissible : defaultFilterParams.IsAdmissible := by
  rw [FilterParams.isAdmissible_iff]; norm_num

/-! ### Taboo cones, filter operations, and acceptance predicates -/

/-- Open upper-right filter taboo quadrant generated by `(θ, f) ∈ ℝ × ℝ`:
`{q | (1 - γθ) * θ < q.1 ∧ f - γf * θ < q.2}`. -/
def filterTabooCone (P : FilterParams) (θ f : ℝ) : Set (ℝ × ℝ) :=
  {q | (1 - P.γθ) * θ < q.1 ∧ f - P.γf * θ < q.2}

theorem filterTabooCone_def (P : FilterParams) (θ f : ℝ) :
    filterTabooCone P θ f = {q | (1 - P.γθ) * θ < q.1 ∧ f - P.γf * θ < q.2} := rfl

@[simp, grind =] theorem mem_filterTabooCone_iff (P : FilterParams) (θ f : ℝ) (q : ℝ × ℝ) :
    q ∈ filterTabooCone P θ f ↔ (1 - P.γθ) * θ < q.1 ∧ f - P.γf * θ < q.2 := Iff.rfl

/-- Filter augmentation adding the open taboo quadrant of `(θ, f)` to an existing filter `F`. -/
def augmentFilter (P : FilterParams) (F : Set (ℝ × ℝ)) (θ f : ℝ) : Set (ℝ × ℝ) :=
  F ∪ filterTabooCone P θ f

theorem augmentFilter_def (P : FilterParams) (F : Set (ℝ × ℝ)) (θ f : ℝ) :
    augmentFilter P F θ f = F ∪ filterTabooCone P θ f := rfl

@[simp, grind =]
theorem mem_augmentFilter_iff (P : FilterParams) (F : Set (ℝ × ℝ)) (θ f : ℝ) (q : ℝ × ℝ) :
    q ∈ augmentFilter P F θ f ↔
      q ∈ F ∨ ((1 - P.γθ) * θ < q.1 ∧ f - P.γf * θ < q.2) := Iff.rfl

/-- `F` is contained in `augmentFilter P F θ f`. -/
theorem subset_augmentFilter (P : FilterParams) (F : Set (ℝ × ℝ)) (θ f : ℝ) :
    F ⊆ augmentFilter P F θ f := Set.subset_union_left

/-- The taboo quadrant of `(θ, f)` is contained in `augmentFilter P F θ f`. -/
theorem filterTabooCone_subset_augmentFilter (P : FilterParams) (F : Set (ℝ × ℝ)) (θ f : ℝ) :
    filterTabooCone P θ f ⊆ augmentFilter P F θ f := Set.subset_union_right

/-- Initial filter `{q ∈ ℝ × ℝ | θMax ≤ (q.1 : WithTop ℝ)}` enforcing an optional upper
constraint-violation cap `θMax : WithTop ℝ` (`⊤` yields the empty filter). -/
def initialFilter (θMax : WithTop ℝ) : Set (ℝ × ℝ) :=
  {q | θMax ≤ (q.1 : WithTop ℝ)}

theorem initialFilter_def (θMax : WithTop ℝ) :
    initialFilter θMax = {q | θMax ≤ (q.1 : WithTop ℝ)} := rfl

theorem mem_initialFilter_iff (θMax : WithTop ℝ) (q : ℝ × ℝ) :
    q ∈ initialFilter θMax ↔ θMax ≤ (q.1 : WithTop ℝ) := Iff.rfl

@[simp, grind =] theorem initialFilter_top : initialFilter ⊤ = ∅ := by
  ext q; simp [initialFilter_def]

@[simp, grind =] theorem mem_initialFilter_coe (θMax : ℝ) (q : ℝ × ℝ) :
    q ∈ initialFilter (θMax : WithTop ℝ) ↔ θMax ≤ q.1 := by
  simp [initialFilter_def]

/-- Acceptability of a trial pair `(θ, f)` to a filter `F`: `(θ, f) ∉ F`. -/
def IsFilterAcceptable (F : Set (ℝ × ℝ)) (θ f : ℝ) : Prop := (θ, f) ∉ F

theorem isFilterAcceptable_def (F : Set (ℝ × ℝ)) (θ f : ℝ) :
    IsFilterAcceptable F θ f = ((θ, f) ∉ F) := rfl

@[simp, grind =] theorem isFilterAcceptable_iff (F : Set (ℝ × ℝ)) (θ f : ℝ) :
    IsFilterAcceptable F θ f ↔ (θ, f) ∉ F := Iff.rfl

/-- Pairwise filter sufficient-decrease condition of `(θ', f')` relative to `(θ, f)`:
either `θ' ≤ (1 - γθ) * θ` or `f' ≤ f - γf * θ`. -/
def IsFilterSufficientDecrease (P : FilterParams) (θ f θ' f' : ℝ) : Prop :=
  θ' ≤ (1 - P.γθ) * θ ∨ f' ≤ f - P.γf * θ

theorem isFilterSufficientDecrease_def (P : FilterParams) (θ f θ' f' : ℝ) :
    IsFilterSufficientDecrease P θ f θ' f' =
      (θ' ≤ (1 - P.γθ) * θ ∨ f' ≤ f - P.γf * θ) := rfl

@[simp, grind =] theorem isFilterSufficientDecrease_iff (P : FilterParams) (θ f θ' f' : ℝ) :
    IsFilterSufficientDecrease P θ f θ' f' ↔
      θ' ≤ (1 - P.γθ) * θ ∨ f' ≤ f - P.γf * θ := Iff.rfl

/-- Wächter–Biegler switching condition for constraint violation `θ`, step size `α`, and
directional model change `mα`: `mα < 0` and `δ * θ ^ sθ < (-mα) ^ sf * α ^ (1 - sf)`. -/
def SatisfiesSwitching (P : FilterParams) (θ α mα : ℝ) : Prop :=
  mα < 0 ∧ P.δ * θ ^ P.sθ < (-mα) ^ P.sf * α ^ (1 - P.sf)

theorem satisfiesSwitching_def (P : FilterParams) (θ α mα : ℝ) :
    SatisfiesSwitching P θ α mα =
      (mα < 0 ∧ P.δ * θ ^ P.sθ < (-mα) ^ P.sf * α ^ (1 - P.sf)) := rfl

@[simp, grind =] theorem satisfiesSwitching_iff (P : FilterParams) (θ α mα : ℝ) :
    SatisfiesSwitching P θ α mα ↔
      mα < 0 ∧ P.δ * θ ^ P.sθ < (-mα) ^ P.sf * α ^ (1 - P.sf) := Iff.rfl

/-- Strict negativity of the model change under `SatisfiesSwitching`. -/
theorem SatisfiesSwitching.model_neg {P : FilterParams} {θ α mα : ℝ}
    (h : SatisfiesSwitching P θ α mα) : mα < 0 := h.1

/-- Switching power inequality under `SatisfiesSwitching`. -/
theorem SatisfiesSwitching.bound {P : FilterParams} {θ α mα : ℝ}
    (h : SatisfiesSwitching P θ α mα) :
    P.δ * θ ^ P.sθ < (-mα) ^ P.sf * α ^ (1 - P.sf) := h.2

/-- Filter Armijo sufficient-decrease condition `f' ≤ f + ηf * mα` for `f`-type steps. -/
def SatisfiesFilterArmijo (P : FilterParams) (f f' mα : ℝ) : Prop :=
  f' ≤ f + P.ηf * mα

theorem satisfiesFilterArmijo_def (P : FilterParams) (f f' mα : ℝ) :
    SatisfiesFilterArmijo P f f' mα = (f' ≤ f + P.ηf * mα) := rfl

@[simp, grind =] theorem satisfiesFilterArmijo_iff (P : FilterParams) (f f' mα : ℝ) :
    SatisfiesFilterArmijo P f f' mα ↔ f' ≤ f + P.ηf * mα := Iff.rfl

/-- Wächter–Biegler minimum trial step-size threshold `α_min` for constraint violation `θ` and
directional derivative `d`:
`γα * min(γθ, min(γf * θ / (-d), δ * θ ^ sθ / (-d) ^ sf))` when `d < 0`, and `γα * γθ`
otherwise. -/
noncomputable def filterMinStep (P : FilterParams) (θ d : ℝ) : ℝ :=
  P.γα * if d < 0 then min P.γθ (min (P.γf * θ / (-d)) (P.δ * θ ^ P.sθ / (-d) ^ P.sf)) else P.γθ

theorem filterMinStep_def (P : FilterParams) (θ d : ℝ) :
    filterMinStep P θ d =
      P.γα *
        if d < 0 then min P.γθ (min (P.γf * θ / (-d)) (P.δ * θ ^ P.sθ / (-d) ^ P.sf))
        else P.γθ := rfl

/-- Evaluation of `filterMinStep` on a strict descent direction `d < 0`. -/
theorem filterMinStep_of_neg (P : FilterParams) (θ : ℝ) {d : ℝ} (hd : d < 0) :
    filterMinStep P θ d =
      P.γα * min P.γθ (min (P.γf * θ / (-d)) (P.δ * θ ^ P.sθ / (-d) ^ P.sf)) := by
  rw [filterMinStep_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hd))]

/-- Evaluation of `filterMinStep` when `0 ≤ d`. -/
theorem filterMinStep_of_nonneg (P : FilterParams) (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    filterMinStep P θ d = P.γα * P.γθ := by
  rw [filterMinStep_def, ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_lt.mpr hd) h))]

@[simp, grind =] theorem filterMinStep_zero_right (P : FilterParams) (θ : ℝ) :
    filterMinStep P θ 0 = P.γα * P.γθ :=
  filterMinStep_of_nonneg P θ le_rfl

/-! ### Duality, upward-closure monotonicity, positivity floor, and switching algebra -/

/-- De Morgan duality between taboo-cone exclusion and pairwise filter sufficient decrease:
`(θ', f') ∉ filterTabooCone P θ f` if and only if `IsFilterSufficientDecrease P θ f θ' f'`. -/
theorem not_mem_filterTabooCone_iff_isFilterSufficientDecrease
    (P : FilterParams) (θ f θ' f' : ℝ) :
    (θ', f') ∉ filterTabooCone P θ f ↔ IsFilterSufficientDecrease P θ f θ' f' := by
  rw [mem_filterTabooCone_iff, isFilterSufficientDecrease_iff, not_and_or, not_lt, not_lt]

/-- Acceptability to an augmented filter decomposes into acceptability to the prior filter and
pairwise filter sufficient decrease relative to the augmenting pair. -/
theorem isFilterAcceptable_augmentFilter_iff
    (P : FilterParams) (F : Set (ℝ × ℝ)) (θ f θ' f' : ℝ) :
    IsFilterAcceptable (augmentFilter P F θ f) θ' f' ↔
      IsFilterAcceptable F θ' f' ∧ IsFilterSufficientDecrease P θ f θ' f' := by
  rw [isFilterAcceptable_iff, augmentFilter_def, Set.mem_union, not_or,
    not_mem_filterTabooCone_iff_isFilterSufficientDecrease, ← isFilterAcceptable_iff]

/-- Coordinatewise upward closure of a filter `F ⊆ ℝ × ℝ`: dominating a forbidden pair remains
forbidden. -/
def IsUpperFilter (F : Set (ℝ × ℝ)) : Prop :=
  ∀ ⦃p q : ℝ × ℝ⦄, p ∈ F → p.1 ≤ q.1 → p.2 ≤ q.2 → q ∈ F

theorem isUpperFilter_def (F : Set (ℝ × ℝ)) :
    IsUpperFilter F = ∀ ⦃p q : ℝ × ℝ⦄, p ∈ F → p.1 ≤ q.1 → p.2 ≤ q.2 → q ∈ F := rfl

theorem isUpperFilter_iff (F : Set (ℝ × ℝ)) :
    IsUpperFilter F ↔ ∀ ⦃p q : ℝ × ℝ⦄, p ∈ F → p.1 ≤ q.1 → p.2 ≤ q.2 → q ∈ F := Iff.rfl

/-- The empty filter is coordinatewise upward closed. -/
theorem isUpperFilter_empty : IsUpperFilter ∅ := by
  intro _ _ hp
  exact False.elim hp

/-- Every open taboo quadrant `filterTabooCone P θ f` is coordinatewise upward closed. -/
theorem isUpperFilter_filterTabooCone (P : FilterParams) (θ f : ℝ) :
    IsUpperFilter (filterTabooCone P θ f) := by
  intro p q hp h1 h2
  exact ⟨hp.1.trans_le h1, hp.2.trans_le h2⟩

/-- Coordinatewise upward closure is preserved under binary union. -/
theorem IsUpperFilter.union {F₁ F₂ : Set (ℝ × ℝ)}
    (h₁ : IsUpperFilter F₁) (h₂ : IsUpperFilter F₂) : IsUpperFilter (F₁ ∪ F₂) := by
  rintro p q (hp | hp) h1 h2
  · exact Or.inl (h₁ hp h1 h2)
  · exact Or.inr (h₂ hp h1 h2)

/-- For every cap `θMax : WithTop ℝ`, `initialFilter θMax` is coordinatewise upward closed. -/
theorem isUpperFilter_initialFilter (θMax : WithTop ℝ) :
    IsUpperFilter (initialFilter θMax) := by
  intro p q hp h1 _
  exact hp.trans (WithTop.coe_le_coe.mpr h1)

/-- Augmenting an upward-closed filter preserves upward closure. -/
theorem IsUpperFilter.augmentFilter {P : FilterParams} {F : Set (ℝ × ℝ)}
    (hF : IsUpperFilter F) (θ f : ℝ) : IsUpperFilter (augmentFilter P F θ f) :=
  hF.union (isUpperFilter_filterTabooCone P θ f)

/-- Coordinatewise lower bounds preserve filter acceptability under `IsUpperFilter`:
if `(θ, f)` is acceptable to `F` and `θ' ≤ θ`, `f' ≤ f`, then `(θ', f')` is acceptable to `F`. -/
theorem IsUpperFilter.isFilterAcceptable_of_le {F : Set (ℝ × ℝ)} (hF : IsUpperFilter F)
    {θ f θ' f' : ℝ} (h : IsFilterAcceptable F θ f) (hθ : θ' ≤ θ) (hf : f' ≤ f) :
    IsFilterAcceptable F θ' f' := by
  intro hmem
  exact h (hF hmem hθ hf)

/-- Strict positive infeasibility floor on a filter `F ⊆ ℝ × ℝ`: there exists `τ > 0` such that
every forbidden pair `q ∈ F` satisfies `τ ≤ q.1`. -/
def HasFilterPosFloor (F : Set (ℝ × ℝ)) : Prop :=
  ∃ τ > 0, ∀ q ∈ F, τ ≤ q.1

theorem hasFilterPosFloor_def (F : Set (ℝ × ℝ)) :
    HasFilterPosFloor F = ∃ τ > 0, ∀ q ∈ F, τ ≤ q.1 := rfl

@[simp, grind =]
theorem hasFilterPosFloor_iff (F : Set (ℝ × ℝ)) :
    HasFilterPosFloor F ↔ ∃ τ > 0, ∀ q ∈ F, τ ≤ q.1 := Iff.rfl

/-- Every element of a filter with a positive floor has strictly positive first coordinate. -/
theorem HasFilterPosFloor.fst_pos_of_mem {F : Set (ℝ × ℝ)} (hF : HasFilterPosFloor F)
    {q : ℝ × ℝ} (hq : q ∈ F) : 0 < q.1 := by
  rcases hF with ⟨τ, hτ, hfloor⟩
  exact hτ.trans_le (hfloor q hq)

/-- If `F` has a positive infeasibility floor, every pair `(θ, f)` with `θ ≤ 0` (in particular,
every feasible point `θ = 0`) is acceptable to `F`. -/
theorem HasFilterPosFloor.isFilterAcceptable_of_nonpos {F : Set (ℝ × ℝ)}
    (hF : HasFilterPosFloor F) {θ : ℝ} (hθ : θ ≤ 0) (f : ℝ) : IsFilterAcceptable F θ f := by
  intro hmem
  exact (hF.fst_pos_of_mem hmem).not_ge hθ

/-- Every feasible point `(0, f)` is acceptable to a filter with a positive infeasibility floor. -/
theorem HasFilterPosFloor.isFilterAcceptable_zero {F : Set (ℝ × ℝ)}
    (hF : HasFilterPosFloor F) (f : ℝ) : IsFilterAcceptable F 0 f :=
  hF.isFilterAcceptable_of_nonpos le_rfl f

/-- The empty filter has a positive infeasibility floor. -/
theorem hasFilterPosFloor_empty : HasFilterPosFloor ∅ :=
  ⟨1, zero_lt_one, fun _ hq ↦ False.elim hq⟩

/-- For any positive cap `0 < θMax` in `WithTop ℝ`, `initialFilter θMax` has a positive
infeasibility floor. -/
theorem hasFilterPosFloor_initialFilter {θMax : WithTop ℝ} (hθMax : 0 < θMax) :
    HasFilterPosFloor (initialFilter θMax) := by
  cases θMax with
  | top => rw [initialFilter_top]; exact hasFilterPosFloor_empty
  | coe c => exact ⟨c, by exact_mod_cast hθMax, fun q hq ↦ (mem_initialFilter_coe c q).mp hq⟩

/-- For any positive real cap `0 < θMax`, `initialFilter (θMax : WithTop ℝ)` has a positive
infeasibility floor. -/
theorem hasFilterPosFloor_initialFilter_coe {θMax : ℝ} (hθMax : 0 < θMax) :
    HasFilterPosFloor (initialFilter (θMax : WithTop ℝ)) :=
  hasFilterPosFloor_initialFilter (by exact_mod_cast hθMax)

/-- Augmenting a filter with a positive infeasibility floor at a strictly infeasible point
`0 < θ` under admissible parameters preserves the positive infeasibility floor. -/
theorem HasFilterPosFloor.augmentFilter {P : FilterParams} {F : Set (ℝ × ℝ)}
    (hF : HasFilterPosFloor F) (hP : P.IsAdmissible) {θ : ℝ} (hθ : 0 < θ) (f : ℝ) :
    HasFilterPosFloor (augmentFilter P F θ f) := by
  rcases hF with ⟨τ, hτ, hfloor⟩
  refine ⟨min τ ((1 - P.γθ) * θ), lt_min hτ (mul_pos hP.one_sub_γθ_pos hθ), ?_⟩
  rintro q (hq | hq)
  · exact (min_le_left _ _).trans (hfloor q hq)
  · exact (min_le_right _ _).trans hq.1.le

/-- Power cancellation identity for linear directional models `mα = α * d` with `0 < α` and
`d < 0`: `(-(α * d)) ^ sf * α ^ (1 - sf) = α * (-d) ^ sf`. -/
theorem neg_mul_rpow_mul_rpow_one_sub {α d sf : ℝ} (hα : 0 < α) (hd : d < 0) :
    (-(α * d)) ^ sf * α ^ (1 - sf) = α * (-d) ^ sf := by
  have hneg : -(α * d) = α * (-d) := (mul_neg α d).symm
  rw [hneg, Real.mul_rpow hα.le (neg_pos.mpr hd).le, mul_right_comm, ← Real.rpow_add hα,
    add_sub_cancel, Real.rpow_one]

/-- For a linear directional model `mα = α * d` with `0 < α` and `d < 0`, the switching condition
`SatisfiesSwitching P θ α (α * d)` simplifies to `P.δ * θ ^ P.sθ < α * (-d) ^ P.sf`. -/
theorem satisfiesSwitching_mul_iff (P : FilterParams) (θ : ℝ) {α d : ℝ}
    (hα : 0 < α) (hd : d < 0) :
    SatisfiesSwitching P θ α (α * d) ↔ P.δ * θ ^ P.sθ < α * (-d) ^ P.sf := by
  rw [satisfiesSwitching_iff, neg_mul_rpow_mul_rpow_one_sub hα hd, and_iff_right_iff_imp]
  intro _
  exact mul_neg_of_pos_of_neg hα hd

/-- Nonnegativity of `filterMinStep P θ d` for admissible parameters and `0 ≤ θ`. -/
theorem filterMinStep_nonneg {P : FilterParams} (hP : P.IsAdmissible) {θ : ℝ} (hθ : 0 ≤ θ)
    (d : ℝ) : 0 ≤ filterMinStep P θ d := by
  by_cases hd : d < 0
  · rw [filterMinStep_of_neg P θ hd]
    have hnd : 0 < -d := neg_pos.mpr hd
    have h2 : 0 ≤ P.γf * θ / (-d) := div_nonneg (mul_nonneg hP.γf_pos.le hθ) hnd.le
    have h3 : 0 ≤ P.δ * θ ^ P.sθ / (-d) ^ P.sf :=
      div_nonneg (mul_nonneg hP.δ_pos.le (Real.rpow_nonneg hθ P.sθ))
        (Real.rpow_nonneg hnd.le P.sf)
    exact mul_nonneg hP.γα_pos.le (le_min hP.γθ_pos.le (le_min h2 h3))
  · rw [filterMinStep_of_nonneg P θ (not_lt.mp hd)]
    exact mul_nonneg hP.γα_pos.le hP.γθ_pos.le

/-- Strict positivity of `filterMinStep P θ d` for admissible parameters and `0 < θ`. -/
theorem filterMinStep_pos {P : FilterParams} (hP : P.IsAdmissible) {θ : ℝ} (hθ : 0 < θ)
    (d : ℝ) : 0 < filterMinStep P θ d := by
  by_cases hd : d < 0
  · rw [filterMinStep_of_neg P θ hd]
    have hnd : 0 < -d := neg_pos.mpr hd
    have h2 : 0 < P.γf * θ / (-d) := div_pos (mul_pos hP.γf_pos hθ) hnd
    have h3 : 0 < P.δ * θ ^ P.sθ / (-d) ^ P.sf :=
      div_pos (mul_pos hP.δ_pos (Real.rpow_pos_of_pos hθ P.sθ))
        (Real.rpow_pos_of_pos hnd P.sf)
    exact mul_pos hP.γα_pos (lt_min hP.γθ_pos (lt_min h2 h3))
  · rw [filterMinStep_of_nonneg P θ (not_lt.mp hd)]
    exact mul_pos hP.γα_pos hP.γθ_pos

/-- Under admissible parameters, `filterMinStep P θ d` is bounded above by `P.γθ`. -/
theorem filterMinStep_le_γθ {P : FilterParams} (hP : P.IsAdmissible) (θ d : ℝ) :
    filterMinStep P θ d ≤ P.γθ := by
  by_cases hd : d < 0
  · rw [filterMinStep_of_neg P θ hd]
    calc
      P.γα * min P.γθ (min (P.γf * θ / (-d)) (P.δ * θ ^ P.sθ / (-d) ^ P.sf))
          ≤ P.γα * P.γθ := mul_le_mul_of_nonneg_left (min_le_left _ _) hP.γα_pos.le
      _ ≤ 1 * P.γθ := mul_le_mul_of_nonneg_right hP.γα_le_one hP.γθ_pos.le
      _ = P.γθ := one_mul _
  · rw [filterMinStep_of_nonneg P θ (not_lt.mp hd)]
    calc
      P.γα * P.γθ ≤ 1 * P.γθ := mul_le_mul_of_nonneg_right hP.γα_le_one hP.γθ_pos.le
      _ = P.γθ := one_mul _

/-- Under admissible parameters, `0 ≤ θ`, and `d < 0`, `filterMinStep P θ d` is bounded above by
the filter objective-margin threshold `P.γf * θ / (-d)`. -/
theorem filterMinStep_le_γf_mul_div {P : FilterParams} (hP : P.IsAdmissible)
    {θ d : ℝ} (hθ : 0 ≤ θ) (hd : d < 0) :
    filterMinStep P θ d ≤ P.γf * θ / (-d) := by
  rw [filterMinStep_of_neg P θ hd]
  have hbound :
      min P.γθ (min (P.γf * θ / (-d)) (P.δ * θ ^ P.sθ / (-d) ^ P.sf)) ≤ P.γf * θ / (-d) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hrhs : 0 ≤ P.γf * θ / (-d) := div_nonneg (mul_nonneg hP.γf_pos.le hθ) (neg_pos.mpr hd).le
  calc
    P.γα * min P.γθ (min (P.γf * θ / (-d)) (P.δ * θ ^ P.sθ / (-d) ^ P.sf))
        ≤ P.γα * (P.γf * θ / (-d)) := mul_le_mul_of_nonneg_left hbound hP.γα_pos.le
    _ ≤ 1 * (P.γf * θ / (-d)) := mul_le_mul_of_nonneg_right hP.γα_le_one hrhs
    _ = P.γf * θ / (-d) := one_mul _

/-- Under admissible parameters, `0 ≤ θ`, and `d < 0`, the minimum step-size threshold
`filterMinStep P θ d` is bounded above by the switching threshold
`P.δ * θ ^ P.sθ / (-d) ^ P.sf`. -/
theorem filterMinStep_le_switching_threshold {P : FilterParams} (hP : P.IsAdmissible)
    {θ d : ℝ} (hθ : 0 ≤ θ) (hd : d < 0) :
    filterMinStep P θ d ≤ P.δ * θ ^ P.sθ / (-d) ^ P.sf := by
  rw [filterMinStep_of_neg P θ hd]
  have hbound :
      min P.γθ (min (P.γf * θ / (-d)) (P.δ * θ ^ P.sθ / (-d) ^ P.sf)) ≤
        P.δ * θ ^ P.sθ / (-d) ^ P.sf :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hrhs : 0 ≤ P.δ * θ ^ P.sθ / (-d) ^ P.sf :=
    div_nonneg (mul_nonneg hP.δ_pos.le (Real.rpow_nonneg hθ P.sθ))
      (Real.rpow_nonneg (neg_pos.mpr hd).le P.sf)
  calc
    P.γα * min P.γθ (min (P.γf * θ / (-d)) (P.δ * θ ^ P.sθ / (-d) ^ P.sf))
        ≤ P.γα * (P.δ * θ ^ P.sθ / (-d) ^ P.sf) :=
      mul_le_mul_of_nonneg_left hbound hP.γα_pos.le
    _ ≤ 1 * (P.δ * θ ^ P.sθ / (-d) ^ P.sf) :=
      mul_le_mul_of_nonneg_right hP.γα_le_one hrhs
    _ = P.δ * θ ^ P.sθ / (-d) ^ P.sf := one_mul _

/-- At a feasible point `θ = 0` along a descent direction `d < 0` with `0 ≤ γθ` and `1 < sθ`,
the minimum step-size threshold vanishes: `filterMinStep P 0 d = 0`. -/
theorem filterMinStep_zero_of_neg {P : FilterParams} (hγθ : 0 ≤ P.γθ) (hsθ : 1 < P.sθ)
    {d : ℝ} (hd : d < 0) : filterMinStep P 0 d = 0 := by
  have hsθ0 : P.sθ ≠ 0 := (zero_lt_one.trans hsθ).ne'
  rw [filterMinStep_of_neg P 0 hd, mul_zero, zero_div, Real.zero_rpow hsθ0, mul_zero, zero_div,
    min_self, min_eq_right hγθ, mul_zero]

/-- Unit-exponent (`sf = 1`) switching lower bound on `-mα`: when `P.sf = 1`,
`SatisfiesSwitching P θ α mα` directly implies `P.δ * θ ^ P.sθ < -mα` without any upper bound on
directional derivatives. -/
theorem neg_model_gt_of_satisfiesSwitching_sf_eq_one {P : FilterParams} (hsf : P.sf = 1)
    {θ α mα : ℝ} (hsw : SatisfiesSwitching P θ α mα) :
    P.δ * θ ^ P.sθ < -mα := by
  have hb := hsw.bound
  rw [hsf, sub_self, Real.rpow_zero, mul_one, Real.rpow_one] at hb
  exact hb

/-- General-exponent (`1 ≤ sf`) switching lower bound on `-(α * d)` under bounded directional
derivative `-d ≤ Mm` (`0 < α`, `d < 0`):
`P.δ / Mm ^ (P.sf - 1) * θ ^ P.sθ < -(α * d)`. -/
theorem neg_model_gt_of_satisfiesSwitching_bdd {P : FilterParams} (hsf : 1 ≤ P.sf)
    {θ α d Mm : ℝ} (hα : 0 < α) (hd : d < 0) (hMm : -d ≤ Mm)
    (hsw : SatisfiesSwitching P θ α (α * d)) :
    P.δ / Mm ^ (P.sf - 1) * θ ^ P.sθ < -(α * d) := by
  have hnd : 0 < -d := neg_pos.mpr hd
  have hMm_pos : 0 < Mm := hnd.trans_le hMm
  have hsw_mul : P.δ * θ ^ P.sθ < α * (-d) ^ P.sf :=
    (satisfiesSwitching_mul_iff P θ hα hd).mp hsw
  have hsplit : (-d) ^ P.sf = (-d) * (-d) ^ (P.sf - 1) := by
    conv_lhs => rw [show P.sf = 1 + (P.sf - 1) by ring]
    rw [Real.rpow_add hnd, Real.rpow_one]
  have hrpow_le : (-d) ^ (P.sf - 1) ≤ Mm ^ (P.sf - 1) :=
    Real.rpow_le_rpow hnd.le hMm (sub_nonneg.mpr hsf)
  have hprod_lt : P.δ * θ ^ P.sθ < -(α * d) * Mm ^ (P.sf - 1) := by
    calc
      P.δ * θ ^ P.sθ < α * ((-d) * (-d) ^ (P.sf - 1)) := by rwa [← hsplit]
      _ = -(α * d) * (-d) ^ (P.sf - 1) := by ring
      _ ≤ -(α * d) * Mm ^ (P.sf - 1) :=
        mul_le_mul_of_nonneg_left hrpow_le (neg_pos.mpr (mul_neg_of_pos_of_neg hα hd)).le
  have hMm_rpow_pos : 0 < Mm ^ (P.sf - 1) := Real.rpow_pos_of_pos hMm_pos (P.sf - 1)
  rw [div_mul_eq_mul_div, div_lt_iff₀ hMm_rpow_pos]
  exact hprod_lt

/-- Single-step objective decrease from switching and Armijo when `P.sf = 1`:
`f' ≤ f - P.ηf * P.δ * θ ^ P.sθ` with no derivative upper bound. -/
theorem armijo_decrease_of_satisfiesSwitching_sf_eq_one {P : FilterParams}
    (hη : 0 < P.ηf) (hsf : P.sf = 1) {θ f f' α mα : ℝ}
    (hsw : SatisfiesSwitching P θ α mα) (harm : SatisfiesFilterArmijo P f f' mα) :
    f' ≤ f - P.ηf * P.δ * θ ^ P.sθ := by
  rw [satisfiesFilterArmijo_iff] at harm
  have hm : mα < -(P.δ * θ ^ P.sθ) :=
    lt_neg_of_lt_neg (neg_model_gt_of_satisfiesSwitching_sf_eq_one hsf hsw)
  have hmul : P.ηf * mα < -(P.ηf * P.δ * θ ^ P.sθ) := by
    calc
      P.ηf * mα < P.ηf * -(P.δ * θ ^ P.sθ) := mul_lt_mul_of_pos_left hm hη
      _ = -(P.ηf * P.δ * θ ^ P.sθ) := by ring
  linarith

/-- Single-step objective decrease from switching and Armijo for `1 ≤ P.sf` under `-d ≤ Mm`:
`f' ≤ f - P.ηf * (P.δ / Mm ^ (P.sf - 1)) * θ ^ P.sθ`. -/
theorem armijo_decrease_of_satisfiesSwitching_bdd {P : FilterParams}
    (hη : 0 < P.ηf) (hsf : 1 ≤ P.sf) {θ f f' α d Mm : ℝ}
    (hα : 0 < α) (hd : d < 0) (hMm : -d ≤ Mm)
    (hsw : SatisfiesSwitching P θ α (α * d)) (harm : SatisfiesFilterArmijo P f f' (α * d)) :
    f' ≤ f - P.ηf * (P.δ / Mm ^ (P.sf - 1)) * θ ^ P.sθ := by
  rw [satisfiesFilterArmijo_iff] at harm
  have hm : α * d < -(P.δ / Mm ^ (P.sf - 1) * θ ^ P.sθ) :=
    lt_neg_of_lt_neg (neg_model_gt_of_satisfiesSwitching_bdd hsf hα hd hMm hsw)
  have hmul : P.ηf * (α * d) < -(P.ηf * (P.δ / Mm ^ (P.sf - 1)) * θ ^ P.sθ) := by
    calc
      P.ηf * (α * d) < P.ηf * -(P.δ / Mm ^ (P.sf - 1) * θ ^ P.sθ) :=
        mul_lt_mul_of_pos_left hm hη
      _ = -(P.ηf * (P.δ / Mm ^ (P.sf - 1)) * θ ^ P.sθ) := by ring
  linarith

/-! ### Finiteness of filter augmentations and global feasibility (`θ_k → 0`) -/

private lemma filter_subset_of_le {F : ℕ → Set (ℝ × ℝ)} (hmono : ∀ k, F k ⊆ F (k + 1))
    {i j : ℕ} (hij : i ≤ j) : F i ⊆ F j :=
  Nat.le_induction Set.Subset.rfl (fun m _ ih ↦ ih.trans (hmono m)) j hij

/-- Any iterate `j > i` following a filter-augmenting step `i ∈ 𝒜` satisfies pairwise filter
sufficient decrease relative to `(θ i, f i)`. -/
theorem isFilterSufficientDecrease_of_lt_of_mem
    {P : FilterParams} {θ f : ℕ → ℝ} {F : ℕ → Set (ℝ × ℝ)} {𝒜 : Set ℕ}
    (hmono : ∀ k, F k ⊆ F (k + 1)) (haug : ∀ k ∈ 𝒜, filterTabooCone P (θ k) (f k) ⊆ F (k + 1))
    (hacc : ∀ k, IsFilterAcceptable (F k) (θ k) (f k)) {i j : ℕ} (hi : i ∈ 𝒜) (hij : i < j) :
    IsFilterSufficientDecrease P (θ i) (f i) (θ j) (f j) := by
  rw [← not_mem_filterTabooCone_iff_isFilterSufficientDecrease]
  exact fun hmem ↦ hacc j ((filter_subset_of_le hmono hij) (haug i hi hmem))

private lemma exists_tail_drop_of_infinite_augment
    {P : FilterParams} (hP : P.IsAdmissible) {θ f : ℕ → ℝ} {F : ℕ → Set (ℝ × ℝ)} {𝒜 : Set ℕ}
    (hmono : ∀ k, F k ⊆ F (k + 1)) (haug : ∀ k ∈ 𝒜, filterTabooCone P (θ k) (f k) ⊆ F (k + 1))
    (hacc : ∀ k, IsFilterAcceptable (F k) (θ k) (f k))
    {ε : ℝ} (hε : 0 < ε) (hinf : {k ∈ 𝒜 | ε ≤ θ k}.Infinite) (M : ℕ) :
    ∃ n ∈ {k ∈ 𝒜 | ε ≤ θ k}, M < n ∧
      ∀ n' ∈ {k ∈ 𝒜 | ε ≤ θ k}, n < n' → f n' ≤ f n - P.γf * ε := by
  let S : Set ℕ := {k ∈ 𝒜 | ε ≤ θ k}
  let T : Set ℕ := {j ∈ S | M < j}
  obtain ⟨j₀, hj₀S, hMj₀⟩ := hinf.exists_gt M
  have hne : (θ '' T).Nonempty := ⟨θ j₀, j₀, ⟨hj₀S, hMj₀⟩, rfl⟩
  have hlb : ∀ x ∈ θ '' T, ε ≤ x := by rintro x ⟨j, ⟨hjS, _⟩, rfl⟩; exact hjS.2
  have hbddT : BddBelow (θ '' T) := ⟨ε, hlb⟩
  let μ : ℝ := sInf (θ '' T)
  have hμ_pos : 0 < μ := hε.trans_le (le_csInf hne hlb)
  have h1sub : 0 < 1 - P.γθ := hP.one_sub_γθ_pos
  have hμ_lt : μ < μ / (1 - P.γθ) := by rw [lt_div_iff₀ h1sub]; nlinarith [hP.γθ_pos]
  obtain ⟨y, ⟨n, ⟨hnS, hMn⟩, rfl⟩, hyn⟩ := (csInf_lt_iff hbddT hne).mp hμ_lt
  refine ⟨n, hnS, hMn, fun n' hn'S hnn' ↦ ?_⟩
  have hμ_le : μ ≤ θ n' := csInf_le hbddT ⟨n', ⟨hn'S, hMn.trans hnn'⟩, rfl⟩
  have hθ_gt : (1 - P.γθ) * θ n < θ n' := by
    have hlt_μ : (1 - P.γθ) * θ n < μ := by rwa [lt_div_iff₀ h1sub, mul_comm] at hyn
    exact hlt_μ.trans_le hμ_le
  rcases isFilterSufficientDecrease_of_lt_of_mem hmono haug hacc hnS.1 hnn' with hθ_le | hf_le
  · exact False.elim (hθ_gt.not_ge hθ_le)
  · linarith [mul_le_mul_of_nonneg_left hnS.2 hP.γf_pos.le]

/-- Finiteness of infeasible filter augmentations under objective boundedness below: for every
`ε > 0`, if `f` is bounded below and every iterate is acceptable to the monotonically growing
filter sequence `F`, then `{k ∈ 𝒜 | ε ≤ θ k}` is finite. -/
theorem finite_filterAugment_ge_of_bddBelow
    {P : FilterParams} (hP : P.IsAdmissible) {θ f : ℕ → ℝ} {F : ℕ → Set (ℝ × ℝ)} {𝒜 : Set ℕ}
    (hmono : ∀ k, F k ⊆ F (k + 1)) (haug : ∀ k ∈ 𝒜, filterTabooCone P (θ k) (f k) ⊆ F (k + 1))
    (hacc : ∀ k, IsFilterAcceptable (F k) (θ k) (f k)) (hbdd : ∃ fMin, ∀ k, fMin ≤ f k)
    {ε : ℝ} (hε : 0 < ε) : {k ∈ 𝒜 | ε ≤ θ k}.Finite := by
  by_contra hnot_fin
  have hinf : {k ∈ 𝒜 | ε ≤ θ k}.Infinite := Set.not_finite.mp hnot_fin
  rcases hbdd with ⟨fMin, hfMin⟩
  let S : Set ℕ := {k ∈ 𝒜 | ε ≤ θ k}
  have hstep := exists_tail_drop_of_infinite_augment hP hmono haug hacc hε hinf
  let seq : ℕ → {n : ℕ // n ∈ S ∧ ∀ n' ∈ S, n < n' → f n' ≤ f n - P.γf * ε} :=
    Nat.rec
      ⟨Classical.choose (hstep 0),
        (Classical.choose_spec (hstep 0)).1, (Classical.choose_spec (hstep 0)).2.2⟩
      (fun _ prev ↦ ⟨Classical.choose (hstep prev.1),
        (Classical.choose_spec (hstep prev.1)).1, (Classical.choose_spec (hstep prev.1)).2.2⟩)
  have hdrop : ∀ m : ℕ, f (seq (m + 1)).1 ≤ f (seq m).1 - P.γf * ε := fun m ↦
    (seq m).2.2 (seq (m + 1)).1 (seq (m + 1)).2.1 (Classical.choose_spec (hstep (seq m).1)).2.1
  have hiter : ∀ m : ℕ, f (seq m).1 ≤ f (seq 0).1 - (m : ℝ) * (P.γf * ε) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => have hd := hdrop m; push_cast; linarith
  have hδ : 0 < P.γf * ε := mul_pos hP.γf_pos hε
  obtain ⟨m, hm⟩ := exists_nat_gt ((f (seq 0).1 - fMin) / (P.γf * ε))
  have hm' : f (seq 0).1 - fMin < (m : ℝ) * (P.γf * ε) := (div_lt_iff₀ hδ).mp hm
  have hlt_min : f (seq m).1 < fMin := by linarith [hiter m]
  exact hlt_min.not_ge (hfMin (seq m).1)

private lemma obj_mono_on_non_augment {θ f : ℕ → ℝ} {𝒜 : Set ℕ} {cδ sθ : ℝ}
    (hθ0 : ∀ k, 0 ≤ θ k) (hcδ : 0 ≤ cδ)
    (hdec : ∀ k ∉ 𝒜, f (k + 1) ≤ f k - cδ * (θ k) ^ sθ)
    {a b : ℕ} (hab : a ≤ b) (hno : ∀ m, a ≤ m → m < b → m ∉ 𝒜) :
    f b ≤ f a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m ham ih =>
    have hm_not : m ∉ 𝒜 := hno m ham (Nat.lt_succ_self m)
    have hstep := hdec m hm_not
    have hnonneg : 0 ≤ cδ * (θ m) ^ sθ :=
      mul_nonneg hcδ (Real.rpow_nonneg (hθ0 m) sθ)
    have hprev : f m ≤ f a := ih (fun i hai him ↦ hno i hai (Nat.lt_succ_of_lt him))
    linarith

/-- Global feasibility convergence (`θ_k → 0`) for Wächter–Biegler filter line search: if `0 ≤ θ_k`,
`f` is bounded below, every iterate `(θ_k, f_k)` is acceptable to the monotonically growing filter
`F_k` augmented on `𝒜`, and every non-augmenting step `k ∉ 𝒜` decreases `f` by at least
`cδ * θ_k ^ sθ` (`cδ > 0`), then `θ_k → 0` as `k → ∞`. -/
theorem tendsto_theta_zero_of_filter_or_decrease
    {P : FilterParams} (hP : P.IsAdmissible) {θ f : ℕ → ℝ} {F : ℕ → Set (ℝ × ℝ)} {𝒜 : Set ℕ}
    (hθ0 : ∀ k, 0 ≤ θ k) (hmono : ∀ k, F k ⊆ F (k + 1))
    (haug : ∀ k ∈ 𝒜, filterTabooCone P (θ k) (f k) ⊆ F (k + 1))
    (hacc : ∀ k, IsFilterAcceptable (F k) (θ k) (f k)) (hbdd : ∃ fMin, ∀ k, fMin ≤ f k)
    (hdec : ∃ cδ > 0, ∀ k ∉ 𝒜, f (k + 1) ≤ f k - cδ * (θ k) ^ P.sθ) :
    Filter.Tendsto θ Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  suffices hfin : {k : ℕ | ε ≤ θ k}.Finite by
    have hev : ∀ᶠ k in Filter.atTop, k ∉ {k : ℕ | ε ≤ θ k} := by
      simpa [Nat.cofinite_eq_atTop] using hfin.compl_mem_cofinite
    rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hθ0 k)]
    exact not_le.mp (hN k hk)
  by_contra hnot_fin
  have hinf_all : {k : ℕ | ε ≤ θ k}.Infinite := Set.not_finite.mp hnot_fin
  have hfin_aug := finite_filterAugment_ge_of_bddBelow hP hmono haug hacc hbdd hε
  have hev_aug : ∀ᶠ j in Filter.atTop, j ∉ {k ∈ 𝒜 | ε ≤ θ k} := by
    simpa [Nat.cofinite_eq_atTop] using hfin_aug.compl_mem_cofinite
  rcases Filter.eventually_atTop.mp hev_aug with ⟨K₁, hK₁⟩
  have hK₁_lt : ∀ j, K₁ ≤ j → j ∈ 𝒜 → θ j < ε := fun j hj hjA ↦
    by_contra fun hge ↦ hK₁ j hj ⟨hjA, not_lt.mp hge⟩
  rcases hbdd with ⟨fMin, hfMin⟩
  rcases hdec with ⟨cδ, hcδ, hdec_step⟩
  let S' : Set ℕ := {k : ℕ | K₁ ≤ k ∧ ε ≤ θ k}
  have hinf_S' : S'.Infinite := by
    refine (hinf_all.sdiff (Set.finite_lt_nat K₁)).mono ?_; exact fun k hk ↦ ⟨not_lt.mp hk.2, hk.1⟩
  have hpair_drop : ∀ k ∈ S', ∀ k' ∈ S', k < k' → f k' ≤ f k - cδ * ε ^ P.sθ := by
    intro k hk k' hk' hkk'
    have hk_notA : k ∉ 𝒜 := fun hkA ↦ (hK₁_lt k hk.1 hkA).not_ge hk.2
    have hrpow_le : ε ^ P.sθ ≤ (θ k) ^ P.sθ := Real.rpow_le_rpow hε.le hk.2 hP.sθ_pos.le
    have hfk1 : f (k + 1) ≤ f k - cδ * ε ^ P.sθ := by
      linarith [hdec_step k hk_notA, mul_le_mul_of_nonneg_left hrpow_le hcδ.le]
    classical
    by_cases hex : ∃ j, k + 1 ≤ j ∧ j < k' ∧ j ∈ 𝒜
    · let j₀ : ℕ := Nat.find hex
      have hj₀_spec : k + 1 ≤ j₀ ∧ j₀ < k' ∧ j₀ ∈ 𝒜 := Nat.find_spec hex
      have hj₀_min : ∀ m, k + 1 ≤ m → m < j₀ → m ∉ 𝒜 := fun m hm1 hmj hmA ↦
        Nat.find_min hex hmj ⟨hm1, hmj.trans hj₀_spec.2.1, hmA⟩
      have hfj₀ : f j₀ ≤ f (k + 1) :=
        obj_mono_on_non_augment hθ0 hcδ.le hdec_step hj₀_spec.1 hj₀_min
      have hθj₀_lt : θ j₀ < ε :=
        hK₁_lt j₀ (hk.1.trans ((Nat.le_succ k).trans hj₀_spec.1)) hj₀_spec.2.2
      have hθ_nole : ¬ θ k' ≤ (1 - P.γθ) * θ j₀ := by
        have h1 : (1 - P.γθ) * θ j₀ ≤ θ j₀ := by nlinarith [hθ0 j₀, hP.γθ_pos]
        exact (h1.trans_lt (hθj₀_lt.trans_le hk'.2)).not_ge
      rcases isFilterSufficientDecrease_of_lt_of_mem hmono haug hacc hj₀_spec.2.2
          hj₀_spec.2.1 with hθ_le | hf_le
      · exact False.elim (hθ_nole hθ_le)
      · linarith [mul_nonneg hP.γf_pos.le (hθ0 j₀)]
    · push Not at hex
      linarith [obj_mono_on_non_augment hθ0 hcδ.le hdec_step hkk' hex]
  obtain ⟨k₀, hk₀⟩ := hinf_S'.nonempty
  let seq : ℕ → {n : ℕ // n ∈ S'} := Nat.rec ⟨k₀, hk₀⟩ fun _ prev ↦
    ⟨Classical.choose (hinf_S'.exists_gt prev.1),
      (Classical.choose_spec (hinf_S'.exists_gt prev.1)).1⟩
  have hδ : 0 < cδ * ε ^ P.sθ := mul_pos hcδ (Real.rpow_pos_of_pos hε P.sθ)
  have hiter : ∀ m : ℕ, f (seq m).1 ≤ f (seq 0).1 - (m : ℝ) * (cδ * ε ^ P.sθ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hd := hpair_drop (seq m).1 (seq m).2 (seq (m + 1)).1 (seq (m + 1)).2
        (Classical.choose_spec (hinf_S'.exists_gt (seq m).1)).2
      push_cast; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((f (seq 0).1 - fMin) / (cδ * ε ^ P.sθ))
  have hm' : f (seq 0).1 - fMin < (m : ℝ) * (cδ * ε ^ P.sθ) := (div_lt_iff₀ hδ).mp hm
  have hlt_min : f (seq m).1 < fMin := by linarith [hiter m]
  exact hlt_min.not_ge (hfMin (seq m).1)

/-- Global feasibility (`θ_k → 0`) for `f`-type Armijo steps when `P.sf = 1`: every non-augmenting
iteration satisfying `SatisfiesSwitching` and `SatisfiesFilterArmijo` yields `θ_k → 0` with no
boundedness assumption on directional derivatives. -/
theorem tendsto_theta_zero_of_filterArmijo_sf_eq_one
    {P : FilterParams} (hP : P.IsAdmissible) (hsf : P.sf = 1)
    {θ f α mα : ℕ → ℝ} {F : ℕ → Set (ℝ × ℝ)} {𝒜 : Set ℕ}
    (hθ0 : ∀ k, 0 ≤ θ k) (hmono : ∀ k, F k ⊆ F (k + 1))
    (haug : ∀ k ∈ 𝒜, filterTabooCone P (θ k) (f k) ⊆ F (k + 1))
    (hacc : ∀ k, IsFilterAcceptable (F k) (θ k) (f k)) (hbdd : ∃ fMin, ∀ k, fMin ≤ f k)
    (hsw : ∀ k ∉ 𝒜, SatisfiesSwitching P (θ k) (α k) (mα k))
    (harm : ∀ k ∉ 𝒜, SatisfiesFilterArmijo P (f k) (f (k + 1)) (mα k)) :
    Filter.Tendsto θ Filter.atTop (nhds 0) :=
  tendsto_theta_zero_of_filter_or_decrease hP hθ0 hmono haug hacc hbdd
    ⟨P.ηf * P.δ, mul_pos hP.ηf_pos hP.δ_pos, fun k hk ↦
      armijo_decrease_of_satisfiesSwitching_sf_eq_one hP.ηf_pos hsf (hsw k hk) (harm k hk)⟩

/-- Global feasibility (`θ_k → 0`) for `f`-type Armijo steps with general exponent `1 ≤ P.sf` and
linear directional model `mα_k = α_k * d_k` under uniform derivative bound `-d_k ≤ Mm`. -/
theorem tendsto_theta_zero_of_filterArmijo_bdd
    {P : FilterParams} (hP : P.IsAdmissible)
    {θ f α d : ℕ → ℝ} {F : ℕ → Set (ℝ × ℝ)} {𝒜 : Set ℕ} {Mm : ℝ}
    (hθ0 : ∀ k, 0 ≤ θ k) (hmono : ∀ k, F k ⊆ F (k + 1))
    (haug : ∀ k ∈ 𝒜, filterTabooCone P (θ k) (f k) ⊆ F (k + 1))
    (hacc : ∀ k, IsFilterAcceptable (F k) (θ k) (f k)) (hbdd : ∃ fMin, ∀ k, fMin ≤ f k)
    (hMm : 0 < Mm) (hα : ∀ k ∉ 𝒜, 0 < α k) (hd : ∀ k ∉ 𝒜, d k < 0 ∧ -d k ≤ Mm)
    (hsw : ∀ k ∉ 𝒜, SatisfiesSwitching P (θ k) (α k) (α k * d k))
    (harm : ∀ k ∉ 𝒜, SatisfiesFilterArmijo P (f k) (f (k + 1)) (α k * d k)) :
    Filter.Tendsto θ Filter.atTop (nhds 0) :=
  tendsto_theta_zero_of_filter_or_decrease hP hθ0 hmono haug hacc hbdd
    ⟨P.ηf * (P.δ / Mm ^ (P.sf - 1)),
      mul_pos hP.ηf_pos (div_pos hP.δ_pos (Real.rpow_pos_of_pos hMm (P.sf - 1))),
      fun k hk ↦ armijo_decrease_of_satisfiesSwitching_bdd hP.ηf_pos hP.one_le_sf (hα k hk)
        (hd k hk).1 (hd k hk).2 (hsw k hk) (harm k hk)⟩

/-! ### Concrete trajectory witness and unbounded-below sharpness -/

/-- Concrete nontrivial filter line-search trajectory with infinitely many filter-augmenting steps
(`𝒜 = {k | Even k}`) and infinitely many `f`-type steps (`𝒜ᶜ`), nonempty initial filter
`initialFilter 2`, preserved `IsUpperFilter` and `HasFilterPosFloor` invariants at every step, and
global feasibility convergence `θ_k → 0`. -/
theorem exists_alternating_filter_trajectory_tendsto_zero :
    ∃ (P : FilterParams) (θ f : ℕ → ℝ) (F : ℕ → Set (ℝ × ℝ)) (𝒜 : Set ℕ),
      P.IsAdmissible ∧ 𝒜.Infinite ∧ 𝒜ᶜ.Infinite ∧
      F 0 = initialFilter ((2 : ℝ) : WithTop ℝ) ∧ (∀ k, 0 < θ k) ∧ (∀ k, F k ⊆ F (k + 1)) ∧
      (∀ k ∈ 𝒜, filterTabooCone P (θ k) (f k) ⊆ F (k + 1)) ∧
      (∀ k, IsUpperFilter (F k) ∧ HasFilterPosFloor (F k)) ∧
      (∀ k, IsFilterAcceptable (F k) (θ k) (f k)) ∧ (∃ fMin, ∀ k, fMin ≤ f k) ∧
      (∃ cδ > 0, ∀ k ∉ 𝒜, f (k + 1) ≤ f k - cδ * (θ k) ^ P.sθ) ∧
      Filter.Tendsto θ Filter.atTop (nhds 0) := by
  classical
  let P : FilterParams := defaultFilterParams
  have hP : P.IsAdmissible := defaultFilterParams_isAdmissible
  let θ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let f : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let 𝒜 : Set ℕ := {k : ℕ | Even k}
  let F : ℕ → Set (ℝ × ℝ) :=
    Nat.rec (initialFilter ((2 : ℝ) : WithTop ℝ))
      (fun k Fk ↦ if k ∈ 𝒜 then augmentFilter P Fk (θ k) (f k) else Fk)
  have hθ_pos : ∀ k, 0 < θ k := fun k ↦ pow_pos (by norm_num) k
  have hA_inf : 𝒜.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2 * n)
      (fun a b hab ↦ by dsimp only at hab; omega) (fun n ↦ ⟨n, by ring⟩)
  have hAc_inf : 𝒜ᶜ.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ 2 * n + 1)
      (fun a b hab ↦ by dsimp only at hab; omega) (fun n ↦ by rintro ⟨k, hk⟩; omega)
  have hmono : ∀ k, F k ⊆ F (k + 1) := by
    intro k; change F k ⊆ if k ∈ 𝒜 then augmentFilter P (F k) (θ k) (f k) else F k
    split_ifs
    · exact subset_augmentFilter P (F k) (θ k) (f k)
    · exact Set.Subset.rfl
  have haug : ∀ k ∈ 𝒜, filterTabooCone P (θ k) (f k) ⊆ F (k + 1) := by
    intro k hk
    change filterTabooCone P (θ k) (f k) ⊆
      if k ∈ 𝒜 then augmentFilter P (F k) (θ k) (f k) else F k
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk))]
    exact filterTabooCone_subset_augmentFilter P (F k) (θ k) (f k)
  have hinv : ∀ k, IsUpperFilter (F k) ∧ HasFilterPosFloor (F k) := by
    intro k; induction k with
    | zero =>
      exact ⟨isUpperFilter_initialFilter _,
        hasFilterPosFloor_initialFilter (by exact_mod_cast (zero_lt_two : (0 : ℝ) < 2))⟩
    | succ k ih =>
      change IsUpperFilter (if k ∈ 𝒜 then augmentFilter P (F k) (θ k) (f k) else F k) ∧
        HasFilterPosFloor (if k ∈ 𝒜 then augmentFilter P (F k) (θ k) (f k) else F k)
      split_ifs
      · exact ⟨ih.1.augmentFilter (θ k) (f k), ih.2.augmentFilter hP (hθ_pos k) (f k)⟩
      · exact ih
  have hacc_aux : ∀ m k, m ≤ k → (θ k, f k) ∉ F m := by
    intro m
    induction m with
    | zero =>
      intro k _
      rw [show F 0 = initialFilter ((2 : ℝ) : WithTop ℝ) from rfl, mem_initialFilter_coe]
      have hle : θ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    | succ m ih =>
      intro k hmk
      change (θ k, f k) ∉ if m ∈ 𝒜 then augmentFilter P (F m) (θ m) (f m) else F m
      split_ifs with hmA
      · rw [augmentFilter_def, Set.mem_union, not_or,
          not_mem_filterTabooCone_iff_isFilterSufficientDecrease]
        refine ⟨ih k (Nat.le_of_succ_le hmk), Or.inl ?_⟩
        have hpow : θ k ≤ (1 / 2 : ℝ) * θ m := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
          have hd1 : (1 / 2 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          calc
            (1 / 2 : ℝ) ^ (m + 1 + d) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ d := by
              ring
            _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m * 1 :=
              mul_le_mul_of_nonneg_left hd1 (mul_nonneg (by norm_num) (hθ_pos m).le)
            _ = (1 / 2 : ℝ) * θ m := mul_one _
        have hγ : (1 / 2 : ℝ) * θ m ≤ (1 - P.γθ) * θ m := by
          have hPγ : P.γθ = 1 / 10 := rfl
          rw [hPγ]
          linarith [hθ_pos m]
        exact hpow.trans hγ
      · exact ih k (Nat.le_of_succ_le hmk)
  have hacc : ∀ k, IsFilterAcceptable (F k) (θ k) (f k) := fun k ↦ hacc_aux k k le_rfl
  have hbdd : ∃ fMin, ∀ k, fMin ≤ f k := ⟨0, fun k ↦ (hθ_pos k).le⟩
  have hdec : ∃ cδ > 0, ∀ k ∉ 𝒜, f (k + 1) ≤ f k - cδ * (θ k) ^ P.sθ := by
    refine ⟨1 / 2, by norm_num, fun k _ ↦ ?_⟩
    have hsθ : P.sθ = 2 := rfl
    have hθ1 : θ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsq : (θ k) ^ P.sθ ≤ θ k := by
      rw [hsθ, Real.rpow_two]
      nlinarith [hθ_pos k]
    have hfk : f (k + 1) = (1 / 2 : ℝ) * f k := by
      change (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k
      ring
    change f (k + 1) ≤ f k - (1 / 2 : ℝ) * (θ k) ^ P.sθ
    have hfeq : f k = θ k := rfl
    linarith
  have htend : Filter.Tendsto θ Filter.atTop (nhds 0) :=
    tendsto_theta_zero_of_filter_or_decrease hP (fun k ↦ (hθ_pos k).le) hmono haug hacc hbdd hdec
  exact ⟨P, θ, f, F, 𝒜, hP, hA_inf, hAc_inf, rfl, hθ_pos, hmono, haug, hinv, hacc, hbdd, hdec,
    htend⟩

/-- Sharpness of the lower-boundedness hypothesis `hbdd` in `finite_filterAugment_ge_of_bddBelow`
and `tendsto_theta_zero_of_filter_or_decrease`: when `f` is unbounded below, the trajectory
`θ k = 1`, `f k = -2 * k` is acceptable to the filter at every step and augments `F` at every `k`,
yet `θ k = 1` does not converge to `0`. -/
theorem exists_not_tendsto_theta_zero_of_unbounded_below :
    ∃ (P : FilterParams) (θ f : ℕ → ℝ) (F : ℕ → Set (ℝ × ℝ)),
      P.IsAdmissible ∧ (∀ k, θ k = 1) ∧ (∀ k, f k = -2 * (k : ℝ)) ∧
      F 0 = initialFilter ((2 : ℝ) : WithTop ℝ) ∧
      (∀ k, F (k + 1) = augmentFilter P (F k) (θ k) (f k)) ∧
      (∀ k, IsFilterAcceptable (F k) (θ k) (f k)) ∧
      ¬ {k : ℕ | 1 ≤ θ k}.Finite ∧ ¬ Filter.Tendsto θ Filter.atTop (nhds 0) := by
  let P : FilterParams := defaultFilterParams
  have hP : P.IsAdmissible := defaultFilterParams_isAdmissible
  let θ : ℕ → ℝ := fun _ ↦ 1
  let f : ℕ → ℝ := fun k ↦ -2 * (k : ℝ)
  let F : ℕ → Set (ℝ × ℝ) :=
    Nat.rec (initialFilter ((2 : ℝ) : WithTop ℝ))
      (fun k Fk ↦ augmentFilter P Fk (θ k) (f k))
  have hacc_aux : ∀ m k, m ≤ k → (θ k, f k) ∉ F m := by
    intro m
    induction m with
    | zero =>
      intro k _
      rw [show F 0 = initialFilter ((2 : ℝ) : WithTop ℝ) from rfl, mem_initialFilter_coe]
      norm_num [θ]
    | succ m ih =>
      intro k hmk
      change (θ k, f k) ∉ augmentFilter P (F m) (θ m) (f m)
      rw [augmentFilter_def, Set.mem_union, not_or,
        not_mem_filterTabooCone_iff_isFilterSufficientDecrease]
      refine ⟨ih k (Nat.le_of_succ_le hmk), Or.inr ?_⟩
      have hmk_real : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk
      have hγf : P.γf < 1 := hP.γf_lt_one
      change -2 * (k : ℝ) ≤ -2 * (m : ℝ) - P.γf * 1
      linarith
  have hacc : ∀ k, IsFilterAcceptable (F k) (θ k) (f k) := fun k ↦ hacc_aux k k le_rfl
  have hnot_fin : ¬ {k : ℕ | 1 ≤ θ k}.Finite := by
    have heq : {k : ℕ | 1 ≤ θ k} = Set.univ := by ext k; simp [θ]
    rw [heq]; exact Set.infinite_univ
  have hnot_tend : ¬ Filter.Tendsto θ Filter.atTop (nhds 0) := by
    intro ht
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique ht tendsto_const_nhds
    norm_num at h01
  exact ⟨P, θ, f, F, hP, fun _ ↦ rfl, fun _ ↦ rfl, rfl, fun _ ↦ rfl, hacc, hnot_fin, hnot_tend⟩

end Optimization
