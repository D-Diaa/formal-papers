module

public import PaperLib.Optimization.FirstOrder.FilterLineSearch.Basic

/-!
# Wächter–Biegler Backtracking Filter Line Search and Global First-Order Criticality

Execution-trace model, uniform Armijo and switching step-size thresholds, eventual filter freezing,
and global convergence (`θ_k → 0` and `liminf_{k → ∞} χ_k = 0`) for backtracking line-search filter
methods with feasibility restoration in the framework of Wächter and Biegler.

At each iteration `k : ℕ`, `T : FilterExecutionTrace` tracks constraint violation `T.θ k ≥ 0`,
objective value `T.f k : ℝ`, directional model slope `T.d k : ℝ` (`T.linearModel k α = α * T.d k`),
extended-real criticality `T.χ k : ENNReal`, filter `T.F k : Set (ℝ × ℝ)`, incompatibility and
general restoration index sets `T.ℛinc ⊆ T.ℛ ⊆ ℕ`, trial curves `T.θTrial k` and `T.fTrial k`, and
finite `[T.P.τ₁, T.P.τ₂]` backtracking steps `T.αTrial k 0, …, T.αTrial k (T.lMax k)` with regular
step cap `T.αMax ∈ (0, 1]`. Under `FilterExecutionTrace.IsAdmissible` and
`FilterExecutionTrace.SatisfiesGlobalRegularity`, every augmenting step has `T.θ j > 0`, every
filter `T.F K` is upward closed with a positive infeasibility floor, iterations away from
criticality eventually freeze the filter, and the trajectory satisfies `T.θ k → 0` and
`liminf T.χ = 0`.

## Main declarations

- **Execution trace, helper maps & regularity**: `Optimization.FilterExecutionTrace`,
  `Optimization.FilterExecutionTrace.linearModel`,
  `Optimization.FilterExecutionTrace.acceptedStep`, `Optimization.FilterExecutionTrace.augmentSet`,
  `Optimization.FilterExecutionTrace.IsAdmissible`,
  `Optimization.FilterExecutionTrace.SatisfiesGlobalRegularity`.
- **Filter invariants & step-size thresholds**:
  `Optimization.FilterExecutionTrace.theta_pos_of_mem_augmentSet`,
  `Optimization.FilterExecutionTrace.isUpperFilter_filter`,
  `Optimization.FilterExecutionTrace.hasFilterPosFloor_filter`,
  `Optimization.armijoStepThreshold`, `Optimization.armijoStepThreshold_pos`,
  `Optimization.FilterExecutionTrace.satisfiesFilterArmijo_of_le_armijoStepThreshold`,
  `Optimization.switchingInfeasibilityThreshold`,
  `Optimization.switchingInfeasibilityThreshold_pos`,
  `Optimization.FilterExecutionTrace.eventual_switching_acceptance`.
- **Filter freezing, global convergence & witness**:
  `Optimization.FilterExecutionTrace.eventually_not_restoration_and_filter_frozen`,
  `Optimization.FilterExecutionTrace.eventually_acceptedStep_ge_and_armijo_drop`,
  `Optimization.FilterExecutionTrace.tendsto_theta_zero`,
  `Optimization.FilterExecutionTrace.liminf_chi_eq_zero`,
  `Optimization.FilterExecutionTrace.tendsto_theta_zero_and_liminf_chi_zero`,
  `Optimization.FilterExecutionTrace.exists_subseq_tendsto_chi_zero`,
  `Optimization.FilterExecutionTrace.exists_subseq_not_mem_ℛinc_tendsto_chi_zero`,
  `Optimization.exists_admissible_filterExecutionTrace_converging`.
-/

@[expose] public section

namespace Optimization

/-! ### Execution trace, helper operations, admissibility, and regularity -/

/-- Execution trace of a Wächter–Biegler backtracking filter line-search algorithm with optional
initial infeasibility cap `θMax`, step-size cap `αMax`, extended-real criticality sequence `χ`,
incompatibility and general restoration index sets `ℛinc ⊆ ℛ`, trial value curves `θTrial` and
`fTrial`, multiplicative backtracking trial steps `αTrial` up to `lMax`, and filter sets `F`. -/
@[ext]
structure FilterExecutionTrace where
  /-- Wächter–Biegler filter line-search hyperparameters. -/
  P : FilterParams
  /-- Optional initial constraint-violation cap in `(0, ∞]`. -/
  θMax : WithTop ℝ
  /-- Upper cap in `(0, 1]` on accepted regular line-search step sizes. -/
  αMax : ℝ
  /-- Constraint-violation sequence `θ_k`. -/
  θ : ℕ → ℝ
  /-- Objective (or barrier) value sequence `f_k`. -/
  f : ℕ → ℝ
  /-- Directional linear model slope sequence `d_k`. -/
  d : ℕ → ℝ
  /-- Extended-real first-order criticality measure sequence `χ_k ∈ [0, ∞]`. -/
  χ : ℕ → ENNReal
  /-- Iterations entering restoration directly prior to line search due to incompatibility. -/
  ℛinc : Set ℕ
  /-- All iterations invoking the feasibility restoration phase. -/
  ℛ : Set ℕ
  /-- Trial constraint-violation curve `θ_k^+(α)` at iteration `k` and step `α`. -/
  θTrial : ℕ → ℝ → ℝ
  /-- Trial objective curve `f_k^+(α)` at iteration `k` and step `α`. -/
  fTrial : ℕ → ℝ → ℝ
  /-- Terminal backtracking trial index `l_k` at iteration `k`. -/
  lMax : ℕ → ℕ
  /-- Backtracking trial step-size sequence `α_{k, l}` at iteration `k` and trial index `l`. -/
  αTrial : ℕ → ℕ → ℝ
  /-- Forbidden filter region `F_k ⊆ ℝ × ℝ` at iteration `k`. -/
  F : ℕ → Set (ℝ × ℝ)

/-- Uniform Armijo trial step-size threshold `min αMax ((1 - P.ηf) * ε₂ / Cf)` for directional
slope margin `ε₂` and quadratic objective remainder constant `Cf`. -/
noncomputable def armijoStepThreshold (P : FilterParams) (αMax Cf ε₂ : ℝ) : ℝ :=
  min αMax ((1 - P.ηf) * ε₂ / Cf)

theorem armijoStepThreshold_def (P : FilterParams) (αMax Cf ε₂ : ℝ) :
    armijoStepThreshold P αMax Cf ε₂ = min αMax ((1 - P.ηf) * ε₂ / Cf) := rfl

/-- Strict positivity of `armijoStepThreshold` for admissible filter parameters and positive
`αMax`, `Cf`, and `ε₂`. -/
theorem armijoStepThreshold_pos {P : FilterParams} (hP : P.IsAdmissible)
    {αMax Cf ε₂ : ℝ} (hαMax : 0 < αMax) (hCf : 0 < Cf) (hε₂ : 0 < ε₂) :
    0 < armijoStepThreshold P αMax Cf ε₂ :=
  lt_min hαMax (div_pos (mul_pos (sub_pos.mpr hP.ηf_lt_one) hε₂) hCf)

/-- Infeasibility threshold below which every iteration away from criticality accepts a regular
switching (`f`-type) step in `[τ₁ * θ_k / Cθ, θ_k / Cθ]`: the minimum of `ε₁`, `αMax * Cθ`,
`(1 - ηf) * ε₂ * Cθ / Cf`, and `(1 / 2) * (τ₁ * ε₂ ^ sf / (δ * Cθ)) ^ (1 / (sθ - 1))`. -/
noncomputable def switchingInfeasibilityThreshold
    (P : FilterParams) (αMax Cθ Cf ε₁ ε₂ : ℝ) : ℝ :=
  min (min ε₁ (αMax * Cθ))
    (min ((1 - P.ηf) * ε₂ * Cθ / Cf)
      ((1 / 2) * (P.τ₁ * ε₂ ^ P.sf / (P.δ * Cθ)) ^ (1 / (P.sθ - 1))))

theorem switchingInfeasibilityThreshold_def (P : FilterParams) (αMax Cθ Cf ε₁ ε₂ : ℝ) :
    switchingInfeasibilityThreshold P αMax Cθ Cf ε₁ ε₂ =
      min (min ε₁ (αMax * Cθ))
        (min ((1 - P.ηf) * ε₂ * Cθ / Cf)
          ((1 / 2) * (P.τ₁ * ε₂ ^ P.sf / (P.δ * Cθ)) ^ (1 / (P.sθ - 1)))) := rfl

/-- Strict positivity of `switchingInfeasibilityThreshold` for admissible filter parameters and
positive `αMax`, `Cθ`, `Cf`, `ε₁`, and `ε₂`. -/
theorem switchingInfeasibilityThreshold_pos {P : FilterParams} (hP : P.IsAdmissible)
    {αMax Cθ Cf ε₁ ε₂ : ℝ} (hαMax : 0 < αMax) (hCθ : 0 < Cθ) (hCf : 0 < Cf)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    0 < switchingInfeasibilityThreshold P αMax Cθ Cf ε₁ ε₂ := by
  rw [switchingInfeasibilityThreshold_def]
  have h1 : 0 < min ε₁ (αMax * Cθ) := lt_min hε₁ (mul_pos hαMax hCθ)
  have h2 : 0 < (1 - P.ηf) * ε₂ * Cθ / Cf :=
    div_pos (mul_pos (mul_pos (sub_pos.mpr hP.ηf_lt_one) hε₂) hCθ) hCf
  have hbase : 0 < P.τ₁ * ε₂ ^ P.sf / (P.δ * Cθ) :=
    div_pos (mul_pos hP.τ₁_pos (Real.rpow_pos_of_pos hε₂ P.sf)) (mul_pos hP.δ_pos hCθ)
  exact lt_min h1 (lt_min h2 (mul_pos (by norm_num) (Real.rpow_pos_of_pos hbase _)))

namespace FilterExecutionTrace

/-- Linear directional model change `m_k(α) = α * d_k` at iteration `k` and step size `α`. -/
def linearModel (T : FilterExecutionTrace) (k : ℕ) (α : ℝ) : ℝ := α * T.d k

theorem linearModel_def (T : FilterExecutionTrace) : T.linearModel = fun k α ↦ α * T.d k := rfl

@[simp, grind =]
theorem linearModel_apply (T : FilterExecutionTrace) (k : ℕ) (α : ℝ) :
    T.linearModel k α = α * T.d k := rfl

/-- Terminal trial step size `α_k = α_{k, l_k}` at iteration `k`. -/
def acceptedStep (T : FilterExecutionTrace) (k : ℕ) : ℝ := T.αTrial k (T.lMax k)

theorem acceptedStep_def (T : FilterExecutionTrace) :
    T.acceptedStep = fun k ↦ T.αTrial k (T.lMax k) := rfl

@[simp, grind =]
theorem acceptedStep_apply (T : FilterExecutionTrace) (k : ℕ) :
    T.acceptedStep k = T.αTrial k (T.lMax k) := rfl

/-- Set of filter-augmenting iterations: restoration iterations `T.ℛ` together with regular
iterations `k ∉ T.ℛ` whose accepted step fails the switching condition at `T.θ k`. -/
def augmentSet (T : FilterExecutionTrace) : Set ℕ :=
  T.ℛ ∪ {k | k ∉ T.ℛ ∧
    ¬ SatisfiesSwitching T.P (T.θ k) (T.acceptedStep k) (T.linearModel k (T.acceptedStep k))}

theorem augmentSet_def (T : FilterExecutionTrace) :
    T.augmentSet = T.ℛ ∪ {k | k ∉ T.ℛ ∧
      ¬ SatisfiesSwitching T.P (T.θ k) (T.acceptedStep k)
        (T.linearModel k (T.acceptedStep k))} := rfl

@[simp, grind =]
theorem mem_augmentSet_iff (T : FilterExecutionTrace) (k : ℕ) :
    k ∈ T.augmentSet ↔ k ∈ T.ℛ ∨ (k ∉ T.ℛ ∧
      ¬ SatisfiesSwitching T.P (T.θ k) (T.acceptedStep k)
        (T.linearModel k (T.acceptedStep k))) := Iff.rfl

/-- Every restoration iteration belongs to `T.augmentSet`. -/
theorem restoration_subset_augmentSet (T : FilterExecutionTrace) : T.ℛ ⊆ T.augmentSet :=
  Set.subset_union_left

/-- An iteration `k` is non-augmenting (`f`-type) if and only if it is a non-restoration step
whose accepted step satisfies the switching condition. -/
theorem not_mem_augmentSet_iff (T : FilterExecutionTrace) (k : ℕ) :
    k ∉ T.augmentSet ↔ k ∉ T.ℛ ∧
      SatisfiesSwitching T.P (T.θ k) (T.acceptedStep k) (T.linearModel k (T.acceptedStep k)) := by
  rw [mem_augmentSet_iff]; tauto

/-- Classical decidability of membership in `FilterExecutionTrace.augmentSet`. -/
noncomputable instance instDecidableMemAugmentSet (T : FilterExecutionTrace) (k : ℕ) :
    Decidable (k ∈ T.augmentSet) :=
  Classical.propDecidable _

/-- Admissibility of a Wächter–Biegler backtracking filter line-search execution trace:
valid hyperparameters, `0 < θMax`, `αMax ∈ (0, 1]`, nonnegative violations, non-termination
`(θ_k, χ_k) ≠ (0, 0)`, `ℛinc ⊆ ℛ`, filter initialization and update along `augmentSet` with
acceptable iterates, multiplicative `[τ₁, τ₂]` backtracking on `k ∉ ℛinc`, failure of trial
acceptance on prior steps `l < lMax k` within `αMax`, regular `f`-type or `θ`-type acceptance on
`k ∉ ℛ`, and sufficient-decrease restoration transitions on `k ∈ ℛ`. -/
def IsAdmissible (T : FilterExecutionTrace) : Prop :=
  T.P.IsAdmissible ∧ 0 < T.θMax ∧ 0 < T.αMax ∧ T.αMax ≤ 1 ∧ (∀ k, 0 ≤ T.θ k) ∧
    (∀ k, ¬ (T.θ k = 0 ∧ T.χ k = 0)) ∧ T.ℛinc ⊆ T.ℛ ∧ T.F 0 = initialFilter T.θMax ∧
    (∀ k, IsFilterAcceptable (T.F k) (T.θ k) (T.f k)) ∧
    (∀ k, T.F (k + 1) =
      if k ∈ T.augmentSet then augmentFilter T.P (T.F k) (T.θ k) (T.f k) else T.F k) ∧
    (∀ k ∉ T.ℛinc, (T.αMax ≤ T.αTrial k 0 ∧ T.αTrial k 0 ≤ 1) ∧ ∀ l < T.lMax k,
      T.P.τ₁ * T.αTrial k l ≤ T.αTrial k (l + 1) ∧ T.αTrial k (l + 1) ≤ T.P.τ₂ * T.αTrial k l) ∧
    (∀ k ∉ T.ℛinc, ∀ l < T.lMax k, filterMinStep T.P (T.θ k) (T.d k) ≤ T.αTrial k l ∧
      (T.αTrial k l ≤ T.αMax →
        ¬ IsFilterAcceptable (T.F k) (T.θTrial k (T.αTrial k l)) (T.fTrial k (T.αTrial k l)) ∨
          (SatisfiesSwitching T.P (T.θ k) (T.αTrial k l) (T.linearModel k (T.αTrial k l)) ∧
            ¬ SatisfiesFilterArmijo T.P (T.f k) (T.fTrial k (T.αTrial k l))
              (T.linearModel k (T.αTrial k l))) ∨
          (¬ SatisfiesSwitching T.P (T.θ k) (T.αTrial k l) (T.linearModel k (T.αTrial k l)) ∧
            ¬ IsFilterSufficientDecrease T.P (T.θ k) (T.f k) (T.θTrial k (T.αTrial k l))
              (T.fTrial k (T.αTrial k l))))) ∧
    (∀ k ∉ T.ℛ, filterMinStep T.P (T.θ k) (T.d k) ≤ T.acceptedStep k ∧
      T.acceptedStep k ≤ 1 ∧ T.θ (k + 1) = T.θTrial k (T.acceptedStep k) ∧
      T.f (k + 1) = T.fTrial k (T.acceptedStep k) ∧
      IsFilterAcceptable (T.F k) (T.θ (k + 1)) (T.f (k + 1)) ∧
      ((SatisfiesSwitching T.P (T.θ k) (T.acceptedStep k) (T.linearModel k (T.acceptedStep k)) ∧
          SatisfiesFilterArmijo T.P (T.f k) (T.f (k + 1)) (T.linearModel k (T.acceptedStep k))) ∨
        (¬ SatisfiesSwitching T.P (T.θ k) (T.acceptedStep k) (T.linearModel k (T.acceptedStep k)) ∧
          IsFilterSufficientDecrease T.P (T.θ k) (T.f k) (T.θ (k + 1)) (T.f (k + 1))))) ∧
    (∀ k ∈ T.ℛ, (k ∉ T.ℛinc → T.acceptedStep k < filterMinStep T.P (T.θ k) (T.d k)) ∧
      IsFilterAcceptable (T.F k) (T.θ (k + 1)) (T.f (k + 1)) ∧
      IsFilterSufficientDecrease T.P (T.θ k) (T.f k) (T.θ (k + 1)) (T.f (k + 1)))

theorem isAdmissible_def (T : FilterExecutionTrace) :
    T.IsAdmissible =
      (T.P.IsAdmissible ∧ 0 < T.θMax ∧ 0 < T.αMax ∧ T.αMax ≤ 1 ∧ (∀ k, 0 ≤ T.θ k) ∧
        (∀ k, ¬ (T.θ k = 0 ∧ T.χ k = 0)) ∧ T.ℛinc ⊆ T.ℛ ∧ T.F 0 = initialFilter T.θMax ∧
        (∀ k, IsFilterAcceptable (T.F k) (T.θ k) (T.f k)) ∧
        (∀ k, T.F (k + 1) =
          if k ∈ T.augmentSet then augmentFilter T.P (T.F k) (T.θ k) (T.f k) else T.F k) ∧
        (∀ k ∉ T.ℛinc, (T.αMax ≤ T.αTrial k 0 ∧ T.αTrial k 0 ≤ 1) ∧ ∀ l < T.lMax k,
          T.P.τ₁ * T.αTrial k l ≤ T.αTrial k (l + 1) ∧
            T.αTrial k (l + 1) ≤ T.P.τ₂ * T.αTrial k l) ∧
        (∀ k ∉ T.ℛinc, ∀ l < T.lMax k, filterMinStep T.P (T.θ k) (T.d k) ≤ T.αTrial k l ∧
          (T.αTrial k l ≤ T.αMax →
            ¬ IsFilterAcceptable (T.F k) (T.θTrial k (T.αTrial k l))
                (T.fTrial k (T.αTrial k l)) ∨
              (SatisfiesSwitching T.P (T.θ k) (T.αTrial k l) (T.linearModel k (T.αTrial k l)) ∧
                ¬ SatisfiesFilterArmijo T.P (T.f k) (T.fTrial k (T.αTrial k l))
                  (T.linearModel k (T.αTrial k l))) ∨
              (¬ SatisfiesSwitching T.P (T.θ k) (T.αTrial k l) (T.linearModel k (T.αTrial k l)) ∧
                ¬ IsFilterSufficientDecrease T.P (T.θ k) (T.f k) (T.θTrial k (T.αTrial k l))
                  (T.fTrial k (T.αTrial k l))))) ∧
        (∀ k ∉ T.ℛ, filterMinStep T.P (T.θ k) (T.d k) ≤ T.acceptedStep k ∧
          T.acceptedStep k ≤ 1 ∧ T.θ (k + 1) = T.θTrial k (T.acceptedStep k) ∧
          T.f (k + 1) = T.fTrial k (T.acceptedStep k) ∧
          IsFilterAcceptable (T.F k) (T.θ (k + 1)) (T.f (k + 1)) ∧
          ((SatisfiesSwitching T.P (T.θ k) (T.acceptedStep k)
              (T.linearModel k (T.acceptedStep k)) ∧
              SatisfiesFilterArmijo T.P (T.f k) (T.f (k + 1))
                (T.linearModel k (T.acceptedStep k))) ∨
            (¬ SatisfiesSwitching T.P (T.θ k) (T.acceptedStep k)
                (T.linearModel k (T.acceptedStep k)) ∧
              IsFilterSufficientDecrease T.P (T.θ k) (T.f k) (T.θ (k + 1)) (T.f (k + 1))))) ∧
        (∀ k ∈ T.ℛ, (k ∉ T.ℛinc → T.acceptedStep k < filterMinStep T.P (T.θ k) (T.d k)) ∧
          IsFilterAcceptable (T.F k) (T.θ (k + 1)) (T.f (k + 1)) ∧
          IsFilterSufficientDecrease T.P (T.θ k) (T.f k) (T.θ (k + 1)) (T.f (k + 1)))) := rfl

@[simp, grind =]
theorem isAdmissible_iff (T : FilterExecutionTrace) :
    T.IsAdmissible ↔
      T.P.IsAdmissible ∧ 0 < T.θMax ∧ 0 < T.αMax ∧ T.αMax ≤ 1 ∧ (∀ k, 0 ≤ T.θ k) ∧
        (∀ k, ¬ (T.θ k = 0 ∧ T.χ k = 0)) ∧ T.ℛinc ⊆ T.ℛ ∧ T.F 0 = initialFilter T.θMax ∧
        (∀ k, IsFilterAcceptable (T.F k) (T.θ k) (T.f k)) ∧
        (∀ k, T.F (k + 1) =
          if k ∈ T.augmentSet then augmentFilter T.P (T.F k) (T.θ k) (T.f k) else T.F k) ∧
        (∀ k ∉ T.ℛinc, (T.αMax ≤ T.αTrial k 0 ∧ T.αTrial k 0 ≤ 1) ∧ ∀ l < T.lMax k,
          T.P.τ₁ * T.αTrial k l ≤ T.αTrial k (l + 1) ∧
            T.αTrial k (l + 1) ≤ T.P.τ₂ * T.αTrial k l) ∧
        (∀ k ∉ T.ℛinc, ∀ l < T.lMax k, filterMinStep T.P (T.θ k) (T.d k) ≤ T.αTrial k l ∧
          (T.αTrial k l ≤ T.αMax →
            ¬ IsFilterAcceptable (T.F k) (T.θTrial k (T.αTrial k l))
                (T.fTrial k (T.αTrial k l)) ∨
              (SatisfiesSwitching T.P (T.θ k) (T.αTrial k l) (T.linearModel k (T.αTrial k l)) ∧
                ¬ SatisfiesFilterArmijo T.P (T.f k) (T.fTrial k (T.αTrial k l))
                  (T.linearModel k (T.αTrial k l))) ∨
              (¬ SatisfiesSwitching T.P (T.θ k) (T.αTrial k l) (T.linearModel k (T.αTrial k l)) ∧
                ¬ IsFilterSufficientDecrease T.P (T.θ k) (T.f k) (T.θTrial k (T.αTrial k l))
                  (T.fTrial k (T.αTrial k l))))) ∧
        (∀ k ∉ T.ℛ, filterMinStep T.P (T.θ k) (T.d k) ≤ T.acceptedStep k ∧
          T.acceptedStep k ≤ 1 ∧ T.θ (k + 1) = T.θTrial k (T.acceptedStep k) ∧
          T.f (k + 1) = T.fTrial k (T.acceptedStep k) ∧
          IsFilterAcceptable (T.F k) (T.θ (k + 1)) (T.f (k + 1)) ∧
          ((SatisfiesSwitching T.P (T.θ k) (T.acceptedStep k)
              (T.linearModel k (T.acceptedStep k)) ∧
              SatisfiesFilterArmijo T.P (T.f k) (T.f (k + 1))
                (T.linearModel k (T.acceptedStep k))) ∨
            (¬ SatisfiesSwitching T.P (T.θ k) (T.acceptedStep k)
                (T.linearModel k (T.acceptedStep k)) ∧
              IsFilterSufficientDecrease T.P (T.θ k) (T.f k) (T.θ (k + 1)) (T.f (k + 1))))) ∧
        (∀ k ∈ T.ℛ, (k ∉ T.ℛinc → T.acceptedStep k < filterMinStep T.P (T.θ k) (T.d k)) ∧
          IsFilterAcceptable (T.F k) (T.θ (k + 1)) (T.f (k + 1)) ∧
          IsFilterSufficientDecrease T.P (T.θ k) (T.f k) (T.θ (k + 1)) (T.f (k + 1))) := Iff.rfl

/-- Parameter admissibility of an admissible execution trace. -/
theorem IsAdmissible.params_isAdmissible {T : FilterExecutionTrace} (h : T.IsAdmissible) :
    T.P.IsAdmissible := h.1

/-- Positivity of `θMax` for an admissible execution trace. -/
theorem IsAdmissible.θMax_pos {T : FilterExecutionTrace} (h : T.IsAdmissible) : 0 < T.θMax := h.2.1

/-- Positivity of `αMax` for an admissible execution trace. -/
theorem IsAdmissible.αMax_pos {T : FilterExecutionTrace} (h : T.IsAdmissible) : 0 < T.αMax :=
  h.2.2.1

/-- Upper cap `αMax ≤ 1` for an admissible execution trace. -/
theorem IsAdmissible.αMax_le_one {T : FilterExecutionTrace} (h : T.IsAdmissible) : T.αMax ≤ 1 :=
  h.2.2.2.1

/-- Nonnegativity of constraint violations along an admissible execution trace. -/
theorem IsAdmissible.θ_nonneg {T : FilterExecutionTrace} (h : T.IsAdmissible) : ∀ k, 0 ≤ T.θ k :=
  h.2.2.2.2.1

/-- Non-termination `(θ_k, χ_k) ≠ (0, 0)` along an admissible execution trace. -/
theorem IsAdmissible.non_terminating {T : FilterExecutionTrace} (h : T.IsAdmissible) :
    ∀ k, ¬ (T.θ k = 0 ∧ T.χ k = 0) := h.2.2.2.2.2.1

/-- Inclusion `ℛinc ⊆ ℛ` of restoration index sets for an admissible execution trace. -/
theorem IsAdmissible.ℛinc_subset {T : FilterExecutionTrace} (h : T.IsAdmissible) : T.ℛinc ⊆ T.ℛ :=
  h.2.2.2.2.2.2.1

/-- Initial filter identity `F 0 = initialFilter θMax` for an admissible execution trace. -/
theorem IsAdmissible.filter_zero {T : FilterExecutionTrace} (h : T.IsAdmissible) :
    T.F 0 = initialFilter T.θMax := h.2.2.2.2.2.2.2.1

/-- Filter acceptability of every iterate along an admissible execution trace. -/
theorem IsAdmissible.iterate_acceptable {T : FilterExecutionTrace} (h : T.IsAdmissible) :
    ∀ k, IsFilterAcceptable (T.F k) (T.θ k) (T.f k) := h.2.2.2.2.2.2.2.2.1

/-- Filter evolution equation along an admissible execution trace. -/
theorem IsAdmissible.filter_succ {T : FilterExecutionTrace} (h : T.IsAdmissible) :
    ∀ k, T.F (k + 1) =
      if k ∈ T.augmentSet then augmentFilter T.P (T.F k) (T.θ k) (T.f k) else T.F k :=
  h.2.2.2.2.2.2.2.2.2.1

/-- Backtracking step-size bounds outside `ℛinc` for an admissible execution trace. -/
theorem IsAdmissible.backtracking {T : FilterExecutionTrace} (h : T.IsAdmissible) :
    ∀ k ∉ T.ℛinc, (T.αMax ≤ T.αTrial k 0 ∧ T.αTrial k 0 ≤ 1) ∧
      ∀ l < T.lMax k, T.P.τ₁ * T.αTrial k l ≤ T.αTrial k (l + 1) ∧
        T.αTrial k (l + 1) ≤ T.P.τ₂ * T.αTrial k l := h.2.2.2.2.2.2.2.2.2.2.1

/-- Rejection conditions on prior trial steps `l < lMax k` outside `ℛinc`. -/
theorem IsAdmissible.rejected_step {T : FilterExecutionTrace} (h : T.IsAdmissible) :
    ∀ k ∉ T.ℛinc, ∀ l < T.lMax k, filterMinStep T.P (T.θ k) (T.d k) ≤ T.αTrial k l ∧
      (T.αTrial k l ≤ T.αMax →
        ¬ IsFilterAcceptable (T.F k) (T.θTrial k (T.αTrial k l)) (T.fTrial k (T.αTrial k l)) ∨
          (SatisfiesSwitching T.P (T.θ k) (T.αTrial k l) (T.linearModel k (T.αTrial k l)) ∧
            ¬ SatisfiesFilterArmijo T.P (T.f k) (T.fTrial k (T.αTrial k l))
              (T.linearModel k (T.αTrial k l))) ∨
          (¬ SatisfiesSwitching T.P (T.θ k) (T.αTrial k l) (T.linearModel k (T.αTrial k l)) ∧
            ¬ IsFilterSufficientDecrease T.P (T.θ k) (T.f k) (T.θTrial k (T.αTrial k l))
              (T.fTrial k (T.αTrial k l)))) := h.2.2.2.2.2.2.2.2.2.2.2.1

/-- Regular step acceptance conditions outside `ℛ` for an admissible execution trace. -/
theorem IsAdmissible.regular_step {T : FilterExecutionTrace} (h : T.IsAdmissible) :
    ∀ k ∉ T.ℛ, filterMinStep T.P (T.θ k) (T.d k) ≤ T.acceptedStep k ∧
      T.acceptedStep k ≤ 1 ∧ T.θ (k + 1) = T.θTrial k (T.acceptedStep k) ∧
      T.f (k + 1) = T.fTrial k (T.acceptedStep k) ∧
      IsFilterAcceptable (T.F k) (T.θ (k + 1)) (T.f (k + 1)) ∧
      ((SatisfiesSwitching T.P (T.θ k) (T.acceptedStep k) (T.linearModel k (T.acceptedStep k)) ∧
          SatisfiesFilterArmijo T.P (T.f k) (T.f (k + 1)) (T.linearModel k (T.acceptedStep k))) ∨
        (¬ SatisfiesSwitching T.P (T.θ k) (T.acceptedStep k) (T.linearModel k (T.acceptedStep k)) ∧
          IsFilterSufficientDecrease T.P (T.θ k) (T.f k) (T.θ (k + 1)) (T.f (k + 1)))) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Feasibility restoration transition conditions on `ℛ` for an admissible execution trace. -/
theorem IsAdmissible.restoration_step {T : FilterExecutionTrace} (h : T.IsAdmissible) :
    ∀ k ∈ T.ℛ, (k ∉ T.ℛinc → T.acceptedStep k < filterMinStep T.P (T.θ k) (T.d k)) ∧
      IsFilterAcceptable (T.F k) (T.θ (k + 1)) (T.f (k + 1)) ∧
      IsFilterSufficientDecrease T.P (T.θ k) (T.f k) (T.θ (k + 1)) (T.f (k + 1)) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Monotonicity `F k ⊆ F (k + 1)` of the filter sequence along an admissible trace. -/
theorem IsAdmissible.filter_subset_succ {T : FilterExecutionTrace} (hT : T.IsAdmissible) (k : ℕ) :
    T.F k ⊆ T.F (k + 1) := by
  rw [hT.filter_succ k]
  split_ifs
  · exact subset_augmentFilter T.P (T.F k) (T.θ k) (T.f k)
  · exact Set.Subset.rfl

/-- Inclusion of `filterTabooCone T.P (T.θ k) (T.f k)` in `T.F (k + 1)` for `k ∈ T.augmentSet`. -/
theorem IsAdmissible.taboo_subset_filter_succ {T : FilterExecutionTrace} (hT : T.IsAdmissible)
    {k : ℕ} (hk : k ∈ T.augmentSet) :
    filterTabooCone T.P (T.θ k) (T.f k) ⊆ T.F (k + 1) := by
  rw [hT.filter_succ k, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk))]
  exact filterTabooCone_subset_augmentFilter T.P (T.F k) (T.θ k) (T.f k)

/-- Strict positivity of every backtracking trial step `αTrial k l` (`l ≤ lMax k`) outside
`ℛinc`. -/
theorem IsAdmissible.αTrial_pos {T : FilterExecutionTrace} (hT : T.IsAdmissible)
    {k : ℕ} (hk : k ∉ T.ℛinc) {l : ℕ} (hl : l ≤ T.lMax k) : 0 < T.αTrial k l := by
  induction l with
  | zero => exact hT.αMax_pos.trans_le (hT.backtracking k hk).1.1
  | succ m ih =>
    have hm_lt : m < T.lMax k := Nat.lt_of_succ_le hl
    exact (mul_pos hT.params_isAdmissible.τ₁_pos (ih hm_lt.le)).trans_le
      ((hT.backtracking k hk).2 m hm_lt).1

/-- Strict positivity of `T.acceptedStep k` for every `k ∉ T.ℛinc`. -/
theorem IsAdmissible.acceptedStep_pos {T : FilterExecutionTrace} (hT : T.IsAdmissible)
    {k : ℕ} (hk : k ∉ T.ℛinc) : 0 < T.acceptedStep k :=
  hT.αTrial_pos hk le_rfl

/-- Every non-augmenting (`f`-type) iteration `k ∉ T.augmentSet` satisfies the filter Armijo
inequality at `T.acceptedStep k`. -/
theorem IsAdmissible.armijo_of_not_mem_augmentSet {T : FilterExecutionTrace} (hT : T.IsAdmissible)
    {k : ℕ} (hk : k ∉ T.augmentSet) :
    SatisfiesFilterArmijo T.P (T.f k) (T.f (k + 1)) (T.linearModel k (T.acceptedStep k)) := by
  obtain ⟨hk_notR, hsw⟩ := (T.not_mem_augmentSet_iff k).mp hk
  rcases (hT.regular_step k hk_notR).2.2.2.2.2 with ⟨_, harm⟩ | ⟨hnsw, _⟩
  · exact harm
  · exact False.elim (hnsw hsw)

/-- Global regularity hypotheses for a Wächter–Biegler backtracking filter line-search trace:
objective boundedness below, directional slope bound `-d_k ≤ Md` outside `ℛ` whenever `1 < sf`,
strict infeasibility floor `θinc > 0` on `ℛinc`, uniform quadratic trial model approximation on
`[0, αMax]` outside `ℛinc`, and uniform strict descent away from first-order criticality at small
infeasibility. -/
def SatisfiesGlobalRegularity (T : FilterExecutionTrace) : Prop :=
  (∃ fMin, ∀ k, fMin ≤ T.f k) ∧ (1 < T.P.sf → ∃ Md > 0, ∀ k ∉ T.ℛ, -T.d k ≤ Md) ∧
    (∃ θinc > 0, ∀ k ∈ T.ℛinc, θinc < T.θ k) ∧
    (∃ Cθ > 0, ∃ Cf > 0, ∀ k ∉ T.ℛinc, ∀ α ∈ Set.Icc 0 T.αMax,
      |T.θTrial k α - (1 - α) * T.θ k| ≤ Cθ * α ^ 2 ∧
        |T.fTrial k α - T.f k - T.linearModel k α| ≤ Cf * α ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ ε₁ > 0, ∃ ε₂ > 0, ∀ k,
      ENNReal.ofReal ε ≤ T.χ k → T.θ k ≤ ε₁ → k ∉ T.ℛinc ∧ T.d k ≤ -ε₂)

theorem satisfiesGlobalRegularity_def (T : FilterExecutionTrace) :
    T.SatisfiesGlobalRegularity =
      ((∃ fMin, ∀ k, fMin ≤ T.f k) ∧ (1 < T.P.sf → ∃ Md > 0, ∀ k ∉ T.ℛ, -T.d k ≤ Md) ∧
        (∃ θinc > 0, ∀ k ∈ T.ℛinc, θinc < T.θ k) ∧
        (∃ Cθ > 0, ∃ Cf > 0, ∀ k ∉ T.ℛinc, ∀ α ∈ Set.Icc 0 T.αMax,
          |T.θTrial k α - (1 - α) * T.θ k| ≤ Cθ * α ^ 2 ∧
            |T.fTrial k α - T.f k - T.linearModel k α| ≤ Cf * α ^ 2) ∧
        (∀ ε : ℝ, 0 < ε → ∃ ε₁ > 0, ∃ ε₂ > 0, ∀ k,
          ENNReal.ofReal ε ≤ T.χ k → T.θ k ≤ ε₁ → k ∉ T.ℛinc ∧ T.d k ≤ -ε₂)) := rfl

@[simp, grind =]
theorem satisfiesGlobalRegularity_iff (T : FilterExecutionTrace) :
    T.SatisfiesGlobalRegularity ↔
      (∃ fMin, ∀ k, fMin ≤ T.f k) ∧ (1 < T.P.sf → ∃ Md > 0, ∀ k ∉ T.ℛ, -T.d k ≤ Md) ∧
        (∃ θinc > 0, ∀ k ∈ T.ℛinc, θinc < T.θ k) ∧
        (∃ Cθ > 0, ∃ Cf > 0, ∀ k ∉ T.ℛinc, ∀ α ∈ Set.Icc 0 T.αMax,
          |T.θTrial k α - (1 - α) * T.θ k| ≤ Cθ * α ^ 2 ∧
            |T.fTrial k α - T.f k - T.linearModel k α| ≤ Cf * α ^ 2) ∧
        (∀ ε : ℝ, 0 < ε → ∃ ε₁ > 0, ∃ ε₂ > 0, ∀ k,
          ENNReal.ofReal ε ≤ T.χ k → T.θ k ≤ ε₁ → k ∉ T.ℛinc ∧ T.d k ≤ -ε₂) := Iff.rfl

/-- Objective lower bound along a globally regular trace. -/
theorem SatisfiesGlobalRegularity.bddBelow {T : FilterExecutionTrace}
    (h : T.SatisfiesGlobalRegularity) : ∃ fMin, ∀ k, fMin ≤ T.f k := h.1

/-- Conditional model-slope bound `-d_k ≤ Md` outside `ℛ` when `1 < sf`. -/
theorem SatisfiesGlobalRegularity.slope_bound {T : FilterExecutionTrace}
    (h : T.SatisfiesGlobalRegularity) : 1 < T.P.sf → ∃ Md > 0, ∀ k ∉ T.ℛ, -T.d k ≤ Md := h.2.1

/-- Incompatibility infeasibility margin on `ℛinc`. -/
theorem SatisfiesGlobalRegularity.incompatibility_margin {T : FilterExecutionTrace}
    (h : T.SatisfiesGlobalRegularity) : ∃ θinc > 0, ∀ k ∈ T.ℛinc, θinc < T.θ k := h.2.2.1

/-- Quadratic trial approximation bounds for `θTrial` and `fTrial` on `[0, αMax]`. -/
theorem SatisfiesGlobalRegularity.quadratic_approx {T : FilterExecutionTrace}
    (h : T.SatisfiesGlobalRegularity) :
    ∃ Cθ > 0, ∃ Cf > 0, ∀ k ∉ T.ℛinc, ∀ α ∈ Set.Icc 0 T.αMax,
      |T.θTrial k α - (1 - α) * T.θ k| ≤ Cθ * α ^ 2 ∧
        |T.fTrial k α - T.f k - T.linearModel k α| ≤ Cf * α ^ 2 := h.2.2.2.1

/-- Uniform directional descent away from criticality at small infeasibility. -/
theorem SatisfiesGlobalRegularity.uniform_descent {T : FilterExecutionTrace}
    (h : T.SatisfiesGlobalRegularity) :
    ∀ ε : ℝ, 0 < ε → ∃ ε₁ > 0, ∃ ε₂ > 0, ∀ k,
      ENNReal.ofReal ε ≤ T.χ k → T.θ k ≤ ε₁ → k ∉ T.ℛinc ∧ T.d k ≤ -ε₂ := h.2.2.2.2

/-! ### Augmenting-step positivity, filter floor, Armijo and switching thresholds -/

/-- Every filter-augmenting iteration `j ∈ T.augmentSet` of an admissible globally regular trace
has strictly positive constraint violation `0 < T.θ j`. -/
theorem theta_pos_of_mem_augmentSet {T : FilterExecutionTrace} (hT : T.IsAdmissible)
    (hG : T.SatisfiesGlobalRegularity) {j : ℕ} (hj : j ∈ T.augmentSet) : 0 < T.θ j := by
  have hP := hT.params_isAdmissible
  rcases (hT.θ_nonneg j).eq_or_lt with hθ0_eq | hθ_pos
  · exfalso
    have hθ0 : T.θ j = 0 := hθ0_eq.symm
    have hχ_ne : T.χ j ≠ 0 := fun hχ0 ↦ hT.non_terminating j ⟨hθ0, hχ0⟩
    let c : ENNReal := min (T.χ j) 1
    have hc_ne_zero : c ≠ 0 := by simp [c, hχ_ne]
    have hc_ne_top : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hχ_ge : ENNReal.ofReal c.toReal ≤ T.χ j := by
      rw [ENNReal.ofReal_toReal hc_ne_top]; exact min_le_left _ _
    obtain ⟨ε₁, hε₁_pos, ε₂, hε₂_pos, hdesc⟩ :=
      hG.uniform_descent c.toReal (ENNReal.toReal_pos hc_ne_zero hc_ne_top)
    obtain ⟨hj_not_inc, hdj_le⟩ := hdesc j hχ_ge (by linarith)
    have hdj_neg : T.d j < 0 := by linarith
    have hmin0 : filterMinStep T.P (T.θ j) (T.d j) = 0 := by
      rw [hθ0]; exact filterMinStep_zero_of_neg hP.γθ_pos.le hP.one_lt_sθ hdj_neg
    have hα_pos : 0 < T.acceptedStep j := hT.acceptedStep_pos hj_not_inc
    have hj_notR : j ∉ T.ℛ := fun hjR ↦ by linarith [(hT.restoration_step j hjR).1 hj_not_inc]
    have hsw : SatisfiesSwitching T.P (T.θ j) (T.acceptedStep j)
        (T.linearModel j (T.acceptedStep j)) := by
      rw [T.linearModel_apply, satisfiesSwitching_mul_iff T.P (T.θ j) hα_pos hdj_neg, hθ0,
        Real.zero_rpow hP.sθ_ne_zero, mul_zero]
      exact mul_pos hα_pos (Real.rpow_pos_of_pos (neg_pos.mpr hdj_neg) T.P.sf)
    exact ((T.not_mem_augmentSet_iff j).mpr ⟨hj_notR, hsw⟩) hj
  · exact hθ_pos

/-- Every filter `T.F K` along an admissible execution trace is coordinatewise upward closed. -/
theorem isUpperFilter_filter {T : FilterExecutionTrace} (hT : T.IsAdmissible) (K : ℕ) :
    IsUpperFilter (T.F K) := by
  induction K with
  | zero => rw [hT.filter_zero]; exact isUpperFilter_initialFilter T.θMax
  | succ k ih =>
    rw [hT.filter_succ k]; split_ifs
    · exact ih.augmentFilter (T.θ k) (T.f k)
    · exact ih

/-- Every filter `T.F K` along an admissible globally regular execution trace admits a strict
positive constraint-violation floor. -/
theorem hasFilterPosFloor_filter {T : FilterExecutionTrace} (hT : T.IsAdmissible)
    (hG : T.SatisfiesGlobalRegularity) (K : ℕ) : HasFilterPosFloor (T.F K) := by
  induction K with
  | zero => rw [hT.filter_zero]; exact hasFilterPosFloor_initialFilter hT.θMax_pos
  | succ k ih =>
    rw [hT.filter_succ k]; split_ifs with hk
    · exact ih.augmentFilter hT.params_isAdmissible
        (T.theta_pos_of_mem_augmentSet hT hG hk) (T.f k)
    · exact ih

/-- Under quadratic objective trial accuracy `|fTrial k α - f k - α * d k| ≤ Cf * α ^ 2` on
`[0, αMax]` and directional descent `d k ≤ -ε₂`, every trial step `α ∈ (0, armijoStepThreshold]`
satisfies the filter Armijo inequality. -/
theorem satisfiesFilterArmijo_of_le_armijoStepThreshold {T : FilterExecutionTrace}
    (hT : T.IsAdmissible) {Cf ε₂ : ℝ} (hCf : 0 < Cf) {k : ℕ}
    (hf_approx : ∀ α ∈ Set.Icc 0 T.αMax, |T.fTrial k α - T.f k - T.linearModel k α| ≤ Cf * α ^ 2)
    (hd : T.d k ≤ -ε₂) {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α ≤ armijoStepThreshold T.P T.αMax Cf ε₂) :
    SatisfiesFilterArmijo T.P (T.f k) (T.fTrial k α) (T.linearModel k α) := by
  have hP := hT.params_isAdmissible
  rw [armijoStepThreshold_def] at hα_le
  have hα_max : α ≤ T.αMax := hα_le.trans (min_le_left _ _)
  have hCf_mul : Cf * α ≤ (1 - T.P.ηf) * ε₂ := by
    have hα_div : α ≤ (1 - T.P.ηf) * ε₂ / Cf := hα_le.trans (min_le_right _ _)
    rwa [le_div_iff₀ hCf, mul_comm] at hα_div
  have hquad_le : T.fTrial k α - T.f k - α * T.d k ≤ Cf * α ^ 2 := by
    have habs := hf_approx α ⟨hα_pos.le, hα_max⟩
    rw [T.linearModel_apply] at habs
    exact (le_abs_self _).trans habs
  have h1sub_pos : 0 < 1 - T.P.ηf := sub_pos.mpr hP.ηf_lt_one
  have hslope_le : (1 - T.P.ηf) * (α * T.d k) ≤ -((1 - T.P.ηf) * ε₂ * α) := by
    have hmul1 : α * T.d k ≤ -(α * ε₂) := by nlinarith
    nlinarith
  have hsq_le : Cf * α ^ 2 ≤ (1 - T.P.ηf) * ε₂ * α := by nlinarith
  rw [satisfiesFilterArmijo_iff, T.linearModel_apply]; linarith

private lemma backtracking_accepts_above_lower_bound {T : FilterExecutionTrace}
    (hT : T.IsAdmissible) {k : ℕ} (hk_inc : k ∉ T.ℛinc) {αHigh : ℝ}
    (hαHigh_pos : 0 < αHigh) (hαHigh_max : αHigh ≤ T.αMax)
    (hJ : ∀ α ∈ Set.Icc (T.P.τ₁ * αHigh) αHigh,
      filterMinStep T.P (T.θ k) (T.d k) < α ∧
        SatisfiesSwitching T.P (T.θ k) α (T.linearModel k α) ∧
        SatisfiesFilterArmijo T.P (T.f k) (T.fTrial k α) (T.linearModel k α) ∧
        IsFilterAcceptable (T.F k) (T.θTrial k α) (T.fTrial k α)) :
    k ∉ T.ℛ ∧ T.P.τ₁ * αHigh ≤ T.acceptedStep k := by
  have hP := hT.params_isAdmissible
  have hτ₁_le : T.P.τ₁ * αHigh ≤ αHigh := by nlinarith [hP.τ₁_lt_one]
  have hmin_lt_low : filterMinStep T.P (T.θ k) (T.d k) < T.P.τ₁ * αHigh :=
    (hJ (T.P.τ₁ * αHigh) ⟨le_rfl, hτ₁_le⟩).1
  by_cases hgt : αHigh < T.acceptedStep k
  · have hlow_le : T.P.τ₁ * αHigh ≤ T.acceptedStep k := hτ₁_le.trans hgt.le
    exact ⟨fun hkR ↦ (hmin_lt_low.trans_le hlow_le).not_gt ((hT.restoration_step k hkR).1 hk_inc),
      hlow_le⟩
  · classical
    have hex : ∃ l, l ≤ T.lMax k ∧ T.αTrial k l ≤ αHigh := ⟨T.lMax k, le_rfl, not_lt.mp hgt⟩
    let lStar : ℕ := Nat.find hex
    obtain ⟨hlStar_le, hlStar_ub⟩ := Nat.find_spec hex
    have hlStar_lb : T.P.τ₁ * αHigh ≤ T.αTrial k lStar := by
      rcases Nat.eq_zero_or_pos lStar with h0 | hpos
      · rw [h0]; exact hτ₁_le.trans (hαHigh_max.trans (hT.backtracking k hk_inc).1.1)
      · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have hm_lt_star : m < lStar := hm_eq ▸ Nat.lt_succ_self m
        have hm_lt_max : m < T.lMax k := hm_lt_star.trans_le hlStar_le
        have hm_gt : αHigh < T.αTrial k m :=
          not_le.mp fun hle ↦ Nat.find_min hex hm_lt_star ⟨hm_lt_max.le, hle⟩
        rw [hm_eq]
        exact (mul_lt_mul_of_pos_left hm_gt hP.τ₁_pos).le.trans
          (((hT.backtracking k hk_inc).2 m hm_lt_max).1)
    obtain ⟨hmin_lt, hsw, harm, hacc⟩ := hJ (T.αTrial k lStar) ⟨hlStar_lb, hlStar_ub⟩
    have hlStar_eq : lStar = T.lMax k := by
      by_contra hne
      rcases (hT.rejected_step k hk_inc lStar (lt_of_le_of_ne hlStar_le hne)).2
        (hlStar_ub.trans hαHigh_max) with hnot_acc | ⟨_, hnot_arm⟩ | ⟨hnot_sw, _⟩
      · exact hnot_acc hacc
      · exact hnot_arm harm
      · exact hnot_sw hsw
    have hacc_step_eq : T.acceptedStep k = T.αTrial k lStar := by
      rw [T.acceptedStep_apply, hlStar_eq]
    refine ⟨fun hkR ↦ ?_, hacc_step_eq ▸ hlStar_lb⟩
    have hlt_min := (hT.restoration_step k hkR).1 hk_inc
    rw [hacc_step_eq] at hlt_min; exact hmin_lt.not_gt hlt_min

/-- Eventual switching acceptance in `[τ₁ * θ_k / Cθ, θ_k / Cθ]`: whenever `χ_k ≥ ε` and
`0 < θ_k ≤ switchingInfeasibilityThreshold`, iteration `k` avoids incompatibility restoration,
every step in `[τ₁ * θ_k / Cθ, θ_k / Cθ]` exceeds `filterMinStep` and satisfies switching, Armijo
decrease, and filter acceptability, and backtracking terminates at a regular non-augmenting
(`f`-type) step `acceptedStep k ≥ τ₁ * θ_k / Cθ`. -/
theorem eventual_switching_acceptance {T : FilterExecutionTrace} (hT : T.IsAdmissible)
    {Cθ Cf ε ε₁ ε₂ : ℝ} (hCθ : 0 < Cθ) (hCf : 0 < Cf) (hε₂ : 0 < ε₂)
    (hquad : ∀ k ∉ T.ℛinc, ∀ α ∈ Set.Icc 0 T.αMax,
      |T.θTrial k α - (1 - α) * T.θ k| ≤ Cθ * α ^ 2 ∧
        |T.fTrial k α - T.f k - T.linearModel k α| ≤ Cf * α ^ 2)
    (hdesc : ∀ k, ENNReal.ofReal ε ≤ T.χ k → T.θ k ≤ ε₁ → k ∉ T.ℛinc ∧ T.d k ≤ -ε₂)
    {k : ℕ} (hχ : ENNReal.ofReal ε ≤ T.χ k) (hθ_pos : 0 < T.θ k)
    (hθ_le : T.θ k ≤ switchingInfeasibilityThreshold T.P T.αMax Cθ Cf ε₁ ε₂) :
    k ∉ T.ℛinc ∧
      (∀ α ∈ Set.Icc (T.P.τ₁ * T.θ k / Cθ) (T.θ k / Cθ),
        filterMinStep T.P (T.θ k) (T.d k) < α ∧
          SatisfiesSwitching T.P (T.θ k) α (T.linearModel k α) ∧
          SatisfiesFilterArmijo T.P (T.f k) (T.fTrial k α) (T.linearModel k α) ∧
          IsFilterAcceptable (T.F k) (T.θTrial k α) (T.fTrial k α)) ∧
      k ∉ T.ℛ ∧ k ∉ T.augmentSet ∧ filterMinStep T.P (T.θ k) (T.d k) < T.P.τ₁ * T.θ k / Cθ ∧
      T.P.τ₁ * T.θ k / Cθ ≤ T.acceptedStep k := by
  have hP := hT.params_isAdmissible
  rw [switchingInfeasibilityThreshold_def] at hθ_le
  have hθ_ε₁ : T.θ k ≤ ε₁ := hθ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hθ_αMax : T.θ k ≤ T.αMax * Cθ := hθ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hθ_arm : T.θ k ≤ (1 - T.P.ηf) * ε₂ * Cθ / Cf :=
    hθ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθ_sw : T.θ k ≤
      (1 / 2) * (T.P.τ₁ * ε₂ ^ T.P.sf / (T.P.δ * Cθ)) ^ (1 / (T.P.sθ - 1)) :=
    hθ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hk_inc, hdk_le⟩ := hdesc k hχ hθ_ε₁
  have hdk_neg : T.d k < 0 := by linarith
  let αHigh : ℝ := T.θ k / Cθ
  have hαHigh_pos : 0 < αHigh := div_pos hθ_pos hCθ
  have hαHigh_max : αHigh ≤ T.αMax := (div_le_iff₀ hCθ).mpr hθ_αMax
  have hαHigh_arm : αHigh ≤ armijoStepThreshold T.P T.αMax Cf ε₂ := by
    rw [armijoStepThreshold_def]
    exact le_min hαHigh_max ((div_le_iff₀ hCθ).mpr (by rwa [div_mul_eq_mul_div]))
  let B : ℝ := T.P.τ₁ * ε₂ ^ T.P.sf / (T.P.δ * Cθ)
  have hB_pos : 0 < B :=
    div_pos (mul_pos hP.τ₁_pos (Real.rpow_pos_of_pos hε₂ T.P.sf)) (mul_pos hP.δ_pos hCθ)
  have hsθ1_pos : 0 < T.P.sθ - 1 := sub_pos.mpr hP.one_lt_sθ
  have hrpow_lt : (T.θ k) ^ (T.P.sθ - 1) < B := by
    have hle1 : (T.θ k) ^ (T.P.sθ - 1) ≤ ((1 / 2) * B ^ (1 / (T.P.sθ - 1))) ^ (T.P.sθ - 1) :=
      Real.rpow_le_rpow hθ_pos.le hθ_sw hsθ1_pos.le
    have heq_rhs : ((1 / 2) * B ^ (1 / (T.P.sθ - 1))) ^ (T.P.sθ - 1) =
        (1 / 2 : ℝ) ^ (T.P.sθ - 1) * B := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hB_pos.le _),
        ← Real.rpow_mul hB_pos.le, one_div_mul_cancel hsθ1_pos.ne', Real.rpow_one]
    have hhalf_lt : (1 / 2 : ℝ) ^ (T.P.sθ - 1) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) hsθ1_pos
    exact (hle1.trans_eq heq_rhs).trans_lt ((mul_lt_mul_of_pos_right hhalf_lt hB_pos).trans_eq
      (one_mul B))
  have hδθ_lt : T.P.δ * (T.θ k) ^ T.P.sθ < (T.P.τ₁ * αHigh) * (-T.d k) ^ T.P.sf := by
    have hsplit : (T.θ k) ^ T.P.sθ = T.θ k * (T.θ k) ^ (T.P.sθ - 1) := by
      conv_lhs => rw [show T.P.sθ = 1 + (T.P.sθ - 1) by ring]
      rw [Real.rpow_add hθ_pos, Real.rpow_one]
    have hprod1 : (T.P.δ * T.θ k) * (T.θ k) ^ (T.P.sθ - 1) < (T.P.δ * T.θ k) * B :=
      mul_lt_mul_of_pos_left hrpow_lt (mul_pos hP.δ_pos hθ_pos)
    have hsimp_B : (T.P.δ * T.θ k) * B = (T.P.τ₁ * αHigh) * ε₂ ^ T.P.sf := by
      have := hP.δ_pos.ne'; have := hCθ.ne'; dsimp only [B, αHigh]; field_simp
    have hd_rpow : ε₂ ^ T.P.sf ≤ (-T.d k) ^ T.P.sf :=
      Real.rpow_le_rpow hε₂.le (by linarith) hP.sf_pos.le
    calc
      T.P.δ * (T.θ k) ^ T.P.sθ = (T.P.δ * T.θ k) * (T.θ k) ^ (T.P.sθ - 1) := by rw [hsplit]; ring
      _ < (T.P.τ₁ * αHigh) * ε₂ ^ T.P.sf := hprod1.trans_eq hsimp_B
      _ ≤ (T.P.τ₁ * αHigh) * (-T.d k) ^ T.P.sf :=
        mul_le_mul_of_nonneg_left hd_rpow (mul_pos hP.τ₁_pos hαHigh_pos).le
  have hnd_rpow_pos : 0 < (-T.d k) ^ T.P.sf := Real.rpow_pos_of_pos (neg_pos.mpr hdk_neg) T.P.sf
  have hsw_ge : ∀ α : ℝ, T.P.τ₁ * αHigh ≤ α →
      filterMinStep T.P (T.θ k) (T.d k) < α ∧
        SatisfiesSwitching T.P (T.θ k) α (T.linearModel k α) := by
    intro α hα_lb
    have hα_pos : 0 < α := (mul_pos hP.τ₁_pos hαHigh_pos).trans_le hα_lb
    have hsw_ineq : T.P.δ * (T.θ k) ^ T.P.sθ < α * (-T.d k) ^ T.P.sf :=
      hδθ_lt.trans_le (mul_le_mul_of_nonneg_right hα_lb hnd_rpow_pos.le)
    refine ⟨(filterMinStep_le_switching_threshold hP hθ_pos.le hdk_neg).trans_lt
      ((div_lt_iff₀ hnd_rpow_pos).mpr hsw_ineq), ?_⟩
    rw [T.linearModel_apply, satisfiesSwitching_mul_iff T.P (T.θ k) hα_pos hdk_neg]
    exact hsw_ineq
  have hlow_eq : T.P.τ₁ * T.θ k / Cθ = T.P.τ₁ * αHigh := mul_div_assoc T.P.τ₁ (T.θ k) Cθ
  have hJ : ∀ α ∈ Set.Icc (T.P.τ₁ * αHigh) αHigh,
      filterMinStep T.P (T.θ k) (T.d k) < α ∧
        SatisfiesSwitching T.P (T.θ k) α (T.linearModel k α) ∧
        SatisfiesFilterArmijo T.P (T.f k) (T.fTrial k α) (T.linearModel k α) ∧
        IsFilterAcceptable (T.F k) (T.θTrial k α) (T.fTrial k α) := by
    rintro α ⟨hα_lb, hα_ub⟩
    have hα_pos : 0 < α := (mul_pos hP.τ₁_pos hαHigh_pos).trans_le hα_lb
    obtain ⟨hmin_lt, hsw⟩ := hsw_ge α hα_lb
    have harm : SatisfiesFilterArmijo T.P (T.f k) (T.fTrial k α) (T.linearModel k α) :=
      T.satisfiesFilterArmijo_of_le_armijoStepThreshold hT hCf
        (fun β hβ ↦ (hquad k hk_inc β hβ).2) hdk_le hα_pos (hα_ub.trans hαHigh_arm)
    have hf_le : T.fTrial k α ≤ T.f k := by
      have harm' := (satisfiesFilterArmijo_iff T.P _ _ _).mp harm
      rw [T.linearModel_apply] at harm'
      linarith [mul_neg_of_pos_of_neg hP.ηf_pos (mul_neg_of_pos_of_neg hα_pos hdk_neg)]
    have hθ_trial_le : T.θTrial k α ≤ T.θ k := by
      have h1 : T.θTrial k α - (1 - α) * T.θ k ≤ Cθ * α ^ 2 :=
        (le_abs_self _).trans (hquad k hk_inc α ⟨hα_pos.le, hα_ub.trans hαHigh_max⟩).1
      have hCθ_α : Cθ * α ≤ T.θ k := by linarith [(le_div_iff₀ hCθ).mp hα_ub]
      nlinarith
    exact ⟨hmin_lt, hsw, harm, (T.isUpperFilter_filter hT k).isFilterAcceptable_of_le
      (hT.iterate_acceptable k) hθ_trial_le hf_le⟩
  obtain ⟨hk_notR, hacc_ge⟩ :=
    backtracking_accepts_above_lower_bound hT hk_inc hαHigh_pos hαHigh_max hJ
  have hk_not_aug : k ∉ T.augmentSet :=
    (T.not_mem_augmentSet_iff k).mpr ⟨hk_notR, (hsw_ge (T.acceptedStep k) hacc_ge).2⟩
  refine ⟨hk_inc, fun α hα ↦ hJ α (hlow_eq ▸ hα), hk_notR, hk_not_aug, ?_, hlow_eq.symm ▸ hacc_ge⟩
  rw [hlow_eq]; exact (hsw_ge (T.P.τ₁ * αHigh) le_rfl).1

/-! ### Eventual filter freezing and uniform step-size / objective-drop floor -/

/-- Eventual suppression of restoration and filter freezing: if `T.θ → 0` and `T.χ k ≥ ε > 0` for
all `k ≥ K₀`, then there exists `K₁ ≥ K₀` beyond which no iteration enters restoration or augments
the filter (`T.F k = T.F K₁`). -/
theorem eventually_not_restoration_and_filter_frozen {T : FilterExecutionTrace}
    (hT : T.IsAdmissible) (hG : T.SatisfiesGlobalRegularity)
    (hθ : Filter.Tendsto T.θ Filter.atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε)
    {K₀ : ℕ} (hχ : ∀ k ≥ K₀, ENNReal.ofReal ε ≤ T.χ k) :
    ∃ K₁ ≥ K₀, ∀ k ≥ K₁, k ∉ T.ℛ ∧ k ∉ T.augmentSet ∧ T.F k = T.F K₁ := by
  have hP := hT.params_isAdmissible
  obtain ⟨Cθ, hCθ, Cf, hCf, hquad⟩ := hG.quadratic_approx
  obtain ⟨ε₁, hε₁, ε₂, hε₂, hdesc⟩ := hG.uniform_descent ε hε
  let θBar : ℝ := switchingInfeasibilityThreshold T.P T.αMax Cθ Cf ε₁ ε₂
  have hθBar_pos : 0 < θBar :=
    switchingInfeasibilityThreshold_pos hP hT.αMax_pos hCθ hCf hε₁ hε₂
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hθ.eventually (Iio_mem_nhds hθBar_pos))
  let K₁ : ℕ := max K₀ N
  have hno_aug : ∀ k ≥ K₁, k ∉ T.ℛ ∧ k ∉ T.augmentSet := by
    intro k hk
    rcases (hT.θ_nonneg k).eq_or_lt with hθ0_eq | hθk_pos
    · have hk_not_aug : k ∉ T.augmentSet := fun hk_aug ↦
        (T.theta_pos_of_mem_augmentSet hT hG hk_aug).ne' hθ0_eq.symm
      exact ⟨fun hkR ↦ hk_not_aug (T.restoration_subset_augmentSet hkR), hk_not_aug⟩
    · have hev := T.eventual_switching_acceptance hT hCθ hCf hε₂ hquad hdesc
        (hχ k ((le_max_left K₀ N).trans hk)) hθk_pos (hN k ((le_max_right K₀ N).trans hk)).le
      exact ⟨hev.2.2.1, hev.2.2.2.1⟩
  have hfreeze : ∀ k ≥ K₁, T.F k = T.F K₁ := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [hT.filter_succ m, ite_eq_right_iff.mpr (fun h ↦ False.elim ((hno_aug m hm).2 h)), ih]
  exact ⟨K₁, le_max_left K₀ N, fun k hk ↦ ⟨(hno_aug k hk).1, (hno_aug k hk).2, hfreeze k hk⟩⟩

/-- Uniform accepted step-size floor and per-iteration Armijo objective decrease when `T.θ → 0`
and `T.χ k ≥ ε > 0` for all `k ≥ K₀`. -/
theorem eventually_acceptedStep_ge_and_armijo_drop {T : FilterExecutionTrace}
    (hT : T.IsAdmissible) (hG : T.SatisfiesGlobalRegularity)
    (hθ : Filter.Tendsto T.θ Filter.atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε)
    {K₀ : ℕ} (hχ : ∀ k ≥ K₀, ENNReal.ofReal ε ≤ T.χ k) :
    ∃ K₂ ≥ K₀, ∃ αFloor > 0, ∃ ε₂ > 0, ∀ k ≥ K₂,
      k ∉ T.ℛ ∧ k ∉ T.augmentSet ∧ αFloor ≤ T.acceptedStep k ∧
        T.f (k + 1) ≤ T.f k - T.P.ηf * αFloor * ε₂ := by
  have hP := hT.params_isAdmissible
  obtain ⟨K₁, hK₀K₁, hK₁⟩ := T.eventually_not_restoration_and_filter_frozen hT hG hθ hε hχ
  obtain ⟨τFloor, hτFloor_pos, hFloor⟩ :=
    (hasFilterPosFloor_iff (T.F K₁)).mp (T.hasFilterPosFloor_filter hT hG K₁)
  obtain ⟨Cθ, hCθ, Cf, hCf, hquad⟩ := hG.quadratic_approx
  obtain ⟨ε₁, hε₁, ε₂, hε₂, hdesc⟩ := hG.uniform_descent ε hε
  let θHat : ℝ := τFloor / 2
  have hθHat_pos : 0 < θHat := half_pos hτFloor_pos
  have hrad_pos : 0 < θHat / (2 * Cθ) := div_pos hθHat_pos (mul_pos zero_lt_two hCθ)
  let αHat : ℝ := min (armijoStepThreshold T.P T.αMax Cf ε₂) (Real.sqrt (θHat / (2 * Cθ)))
  have hαHat_pos : 0 < αHat :=
    lt_min (armijoStepThreshold_pos hP hT.αMax_pos hCf hε₂) (Real.sqrt_pos.mpr hrad_pos)
  have hαHat_arm : αHat ≤ armijoStepThreshold T.P T.αMax Cf ε₂ := min_le_left _ _
  have hαHat_max : αHat ≤ T.αMax :=
    hαHat_arm.trans ((armijoStepThreshold_def T.P T.αMax Cf ε₂).le.trans (min_le_left _ _))
  have hαHat_sq : Cθ * αHat ^ 2 ≤ θHat / 2 := by
    have hsq : αHat ^ 2 ≤ θHat / (2 * Cθ) :=
      (pow_le_pow_left₀ hαHat_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt hrad_pos.le)
    calc
      Cθ * αHat ^ 2 ≤ Cθ * (θHat / (2 * Cθ)) := mul_le_mul_of_nonneg_left hsq hCθ.le
      _ = θHat / 2 := by have := hCθ.ne'; field_simp
  let αFloor : ℝ := T.P.τ₁ * αHat
  have hαFloor_pos : 0 < αFloor := mul_pos hP.τ₁_pos hαHat_pos
  have hsw_rhs_pos : 0 < αFloor * ε₂ ^ T.P.sf :=
    mul_pos hαFloor_pos (Real.rpow_pos_of_pos hε₂ T.P.sf)
  have hbase_sw_pos : 0 < αFloor * ε₂ ^ T.P.sf / (2 * T.P.δ) :=
    div_pos hsw_rhs_pos (mul_pos zero_lt_two hP.δ_pos)
  let θSw : ℝ := (αFloor * ε₂ ^ T.P.sf / (2 * T.P.δ)) ^ (1 / T.P.sθ)
  have hθ_bound_pos : 0 < min (min ε₁ (θHat / 2)) θSw :=
    lt_min (lt_min hε₁ (half_pos hθHat_pos)) (Real.rpow_pos_of_pos hbase_sw_pos _)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hθ.eventually (Iio_mem_nhds hθ_bound_pos))
  let K₂ : ℕ := max K₁ N₁
  have hK₁K₂ : K₁ ≤ K₂ := le_max_left _ _
  refine ⟨K₂, hK₀K₁.trans hK₁K₂, αFloor, hαFloor_pos, ε₂, hε₂, fun k hk ↦ ?_⟩
  obtain ⟨hk_notR, hk_not_aug, hFk_eq⟩ := hK₁ k (hK₁K₂.trans hk)
  have hθk_all : T.θ k ≤ min (min ε₁ (θHat / 2)) θSw := (hN₁ k ((le_max_right K₁ N₁).trans hk)).le
  have hθk_small : T.θ k ≤ min ε₁ (θHat / 2) := hθk_all.trans (min_le_left _ _)
  obtain ⟨hk_inc, hdk_le⟩ :=
    hdesc k (hχ k (hK₀K₁.trans (hK₁K₂.trans hk))) (hθk_small.trans (min_le_left _ _))
  have hdk_neg : T.d k < 0 := by linarith
  have hδθ_lt : T.P.δ * (T.θ k) ^ T.P.sθ < αFloor * ε₂ ^ T.P.sf := by
    have hrpow_le : (T.θ k) ^ T.P.sθ ≤ αFloor * ε₂ ^ T.P.sf / (2 * T.P.δ) := by
      calc
        (T.θ k) ^ T.P.sθ ≤ θSw ^ T.P.sθ :=
          Real.rpow_le_rpow (hT.θ_nonneg k) (hθk_all.trans (min_le_right _ _)) hP.sθ_pos.le
        _ = αFloor * ε₂ ^ T.P.sf / (2 * T.P.δ) := by
          dsimp only [θSw]
          rw [← Real.rpow_mul hbase_sw_pos.le, one_div_mul_cancel hP.sθ_ne_zero, Real.rpow_one]
    have hmul_le : T.P.δ * (T.θ k) ^ T.P.sθ ≤ αFloor * ε₂ ^ T.P.sf / 2 := by
      calc
        T.P.δ * (T.θ k) ^ T.P.sθ ≤ T.P.δ * (αFloor * ε₂ ^ T.P.sf / (2 * T.P.δ)) :=
          mul_le_mul_of_nonneg_left hrpow_le hP.δ_pos.le
        _ = αFloor * ε₂ ^ T.P.sf / 2 := by have := hP.δ_pos.ne'; field_simp
    exact hmul_le.trans_lt (half_lt_self hsw_rhs_pos)
  have hd_rpow : ε₂ ^ T.P.sf ≤ (-T.d k) ^ T.P.sf :=
    Real.rpow_le_rpow hε₂.le (by linarith) hP.sf_pos.le
  have hnd_rpow_pos : 0 < (-T.d k) ^ T.P.sf := Real.rpow_pos_of_pos (neg_pos.mpr hdk_neg) T.P.sf
  have hJ : ∀ α ∈ Set.Icc (T.P.τ₁ * αHat) αHat,
      filterMinStep T.P (T.θ k) (T.d k) < α ∧
        SatisfiesSwitching T.P (T.θ k) α (T.linearModel k α) ∧
        SatisfiesFilterArmijo T.P (T.f k) (T.fTrial k α) (T.linearModel k α) ∧
        IsFilterAcceptable (T.F k) (T.θTrial k α) (T.fTrial k α) := by
    rintro α ⟨hα_lb, hα_ub⟩
    have hα_pos : 0 < α := hαFloor_pos.trans_le hα_lb
    have hsw_ineq : T.P.δ * (T.θ k) ^ T.P.sθ < α * (-T.d k) ^ T.P.sf :=
      (hδθ_lt.trans_le (mul_le_mul_of_nonneg_left hd_rpow hαFloor_pos.le)).trans_le
        (mul_le_mul_of_nonneg_right hα_lb hnd_rpow_pos.le)
    have hmin_lt : filterMinStep T.P (T.θ k) (T.d k) < α :=
      (filterMinStep_le_switching_threshold hP (hT.θ_nonneg k) hdk_neg).trans_lt
        ((div_lt_iff₀ hnd_rpow_pos).mpr hsw_ineq)
    have hsw : SatisfiesSwitching T.P (T.θ k) α (T.linearModel k α) := by
      rw [T.linearModel_apply, satisfiesSwitching_mul_iff T.P (T.θ k) hα_pos hdk_neg]
      exact hsw_ineq
    have harm : SatisfiesFilterArmijo T.P (T.f k) (T.fTrial k α) (T.linearModel k α) :=
      T.satisfiesFilterArmijo_of_le_armijoStepThreshold hT hCf
        (fun β hβ ↦ (hquad k hk_inc β hβ).2) hdk_le hα_pos (hα_ub.trans hαHat_arm)
    have hθ_trial_le_hat : T.θTrial k α ≤ θHat := by
      have h1 : T.θTrial k α - (1 - α) * T.θ k ≤ Cθ * α ^ 2 :=
        (le_abs_self _).trans (hquad k hk_inc α ⟨hα_pos.le, hα_ub.trans hαHat_max⟩).1
      have hα_le_one : α ≤ 1 := (hα_ub.trans hαHat_max).trans hT.αMax_le_one
      have hθk_half : T.θ k ≤ θHat / 2 := hθk_small.trans (min_le_right _ _)
      have hlin_le : (1 - α) * T.θ k ≤ θHat / 2 :=
        (mul_le_mul_of_nonneg_right (show 1 - α ≤ 1 by linarith) (hT.θ_nonneg k)).trans
          (by linarith)
      have hsq_le : Cθ * α ^ 2 ≤ θHat / 2 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα_pos.le hα_ub 2) hCθ.le).trans hαHat_sq
      linarith
    have hacc : IsFilterAcceptable (T.F k) (T.θTrial k α) (T.fTrial k α) := by
      rw [hFk_eq, isFilterAcceptable_iff]; intro hmem
      have hθHat_lt : θHat < τFloor := half_lt_self hτFloor_pos
      linarith [hFloor _ hmem]
    exact ⟨hmin_lt, hsw, harm, hacc⟩
  have hacc_ge : αFloor ≤ T.acceptedStep k :=
    (backtracking_accepts_above_lower_bound hT hk_inc hαHat_pos hαHat_max hJ).2
  have harm_acc :=
    (satisfiesFilterArmijo_iff T.P _ _ _).mp (hT.armijo_of_not_mem_augmentSet hk_not_aug)
  rw [T.linearModel_apply] at harm_acc
  have hprod_le : T.acceptedStep k * T.d k ≤ -(αFloor * ε₂) := by
    have hacc_nonneg : 0 ≤ T.acceptedStep k := hαFloor_pos.le.trans hacc_ge
    nlinarith
  exact ⟨hk_notR, hk_not_aug, hacc_ge, by nlinarith [hP.ηf_pos]⟩

/-! ### Global feasibility, liminf criticality, and critical subsequence extraction -/

/-- Global feasibility convergence `T.θ k → 0` for any admissible globally regular execution
trace. -/
theorem tendsto_theta_zero {T : FilterExecutionTrace} (hT : T.IsAdmissible)
    (hG : T.SatisfiesGlobalRegularity) : Filter.Tendsto T.θ Filter.atTop (nhds 0) := by
  have hP := hT.params_isAdmissible
  rcases hP.one_le_sf.eq_or_lt with hsf_eq | hsf_gt
  · exact tendsto_theta_zero_of_filterArmijo_sf_eq_one hP hsf_eq.symm hT.θ_nonneg
      hT.filter_subset_succ (fun k hk ↦ hT.taboo_subset_filter_succ hk) hT.iterate_acceptable
      hG.bddBelow (fun k hk ↦ ((T.not_mem_augmentSet_iff k).mp hk).2)
      (fun k hk ↦ hT.armijo_of_not_mem_augmentSet hk)
  · obtain ⟨Md, hMd_pos, hMd⟩ := hG.slope_bound hsf_gt
    refine tendsto_theta_zero_of_filterArmijo_bdd (α := T.acceptedStep) (d := T.d)
      hP hT.θ_nonneg hT.filter_subset_succ
      (fun k hk ↦ hT.taboo_subset_filter_succ hk) hT.iterate_acceptable hG.bddBelow hMd_pos
      (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · obtain ⟨hk_notR, _⟩ := (T.not_mem_augmentSet_iff k).mp hk
      exact hT.acceptedStep_pos (fun hk_inc ↦ hk_notR (hT.ℛinc_subset hk_inc))
    · obtain ⟨hk_notR, hsw⟩ := (T.not_mem_augmentSet_iff k).mp hk
      have hα_pos : 0 < T.acceptedStep k :=
        hT.acceptedStep_pos (fun hk_inc ↦ hk_notR (hT.ℛinc_subset hk_inc))
      have hm_neg : T.acceptedStep k * T.d k < 0 := by
        simpa [T.linearModel_apply] using hsw.model_neg
      exact ⟨neg_of_mul_neg_right hm_neg hα_pos.le, hMd k hk_notR⟩
    · simpa [T.linearModel_apply] using ((T.not_mem_augmentSet_iff k).mp hk).2
    · simpa [T.linearModel_apply] using hT.armijo_of_not_mem_augmentSet hk

/-- Liminf first-order criticality `liminf_{k → ∞} T.χ k = 0` for any admissible globally regular
execution trace. -/
theorem liminf_chi_eq_zero {T : FilterExecutionTrace} (hT : T.IsAdmissible)
    (hG : T.SatisfiesGlobalRegularity) : Filter.liminf T.χ Filter.atTop = 0 := by
  by_contra hne
  let M : ENNReal := min (Filter.liminf T.χ Filter.atTop) 1
  have hM_ne_zero : M ≠ 0 := by simp [M, hne]
  have hM_ne_top : M ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hM_pos : 0 < M.toReal := ENNReal.toReal_pos hM_ne_zero hM_ne_top
  let ε : ℝ := M.toReal / 2
  have hofReal_lt : ENNReal.ofReal ε < Filter.liminf T.χ Filter.atTop := by
    have hlt_M : ENNReal.ofReal ε < ENNReal.ofReal M.toReal :=
      (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (half_lt_self hM_pos)
    rw [ENNReal.ofReal_toReal hM_ne_top] at hlt_M
    exact hlt_M.trans_le (min_le_left _ _)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_lt_liminf hofReal_lt)
  obtain ⟨K₂, _, αFloor, hαFloor_pos, ε₂, hε₂_pos, hstep⟩ :=
    T.eventually_acceptedStep_ge_and_armijo_drop hT hG (T.tendsto_theta_zero hT hG)
      (half_pos hM_pos) (fun k hk ↦ (hK₀ k hk).le)
  let δf : ℝ := T.P.ηf * αFloor * ε₂
  have hδf_pos : 0 < δf := mul_pos (mul_pos hT.params_isAdmissible.ηf_pos hαFloor_pos) hε₂_pos
  have hiter : ∀ N : ℕ, T.f (K₂ + N) ≤ T.f K₂ - (N : ℝ) * δf := by
    intro N; induction N with
    | zero => simp
    | succ m ih =>
      have hd := (hstep (K₂ + m) (Nat.le_add_right K₂ m)).2.2.2
      rw [Nat.add_succ]; push_cast; linarith
  obtain ⟨fMin, hfMin⟩ := hG.bddBelow
  obtain ⟨N, hN⟩ := exists_nat_gt ((T.f K₂ - fMin) / δf)
  have hN' : T.f K₂ - fMin < (N : ℝ) * δf := (div_lt_iff₀ hδf_pos).mp hN
  exact (by linarith [hiter N] : T.f (K₂ + N) < fMin).not_ge (hfMin (K₂ + N))

/-- Joint global feasibility (`T.θ k → 0`) and liminf first-order criticality
(`liminf_{k → ∞} T.χ k = 0`) for any admissible globally regular execution trace. -/
theorem tendsto_theta_zero_and_liminf_chi_zero {T : FilterExecutionTrace}
    (hT : T.IsAdmissible) (hG : T.SatisfiesGlobalRegularity) :
    Filter.Tendsto T.θ Filter.atTop (nhds 0) ∧ Filter.liminf T.χ Filter.atTop = 0 :=
  ⟨T.tendsto_theta_zero hT hG, T.liminf_chi_eq_zero hT hG⟩

private lemma exists_subseq_lt_inv_succ_of_liminf_eq_zero {χ : ℕ → ENNReal}
    (hlim : Filter.liminf χ Filter.atTop = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : ℕ, χ (φ i) < ENNReal.ofReal (1 / ((i : ℝ) + 1)) := by
  have hstep : ∀ (i N : ℕ), ∃ k ≥ N, χ k < ENNReal.ofReal (1 / ((i : ℝ) + 1)) := by
    intro i N
    have hlt_lim : Filter.liminf χ Filter.atTop < ENNReal.ofReal (1 / ((i : ℝ) + 1)) := by
      rw [hlim]; exact ENNReal.ofReal_pos.mpr (by positivity)
    exact Filter.frequently_atTop.mp
      (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_lim) N
  let φ : ℕ → ℕ :=
    Nat.rec (Classical.choose (hstep 0 0))
      (fun i prev ↦ Classical.choose (hstep (i + 1) (prev + 1)))
  have hmono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun i ↦ (Classical.choose_spec (hstep (i + 1) (φ i + 1))).1
  refine ⟨φ, hmono, fun i ↦ ?_⟩
  cases i with
  | zero => simpa [φ] using (Classical.choose_spec (hstep 0 0)).2
  | succ m => simpa [φ] using (Classical.choose_spec (hstep (m + 1) (φ m + 1))).2

private lemma tendsto_ennreal_inv_succ_zero :
    Filter.Tendsto (fun i : ℕ ↦ ENNReal.ofReal (1 / ((i : ℝ) + 1))) Filter.atTop (nhds 0) := by
  simpa [Function.comp_def] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat

/-- Extraction of a strictly increasing iterate subsequence along which first-order criticality
converges to zero (`T.χ (φ i) → 0`). -/
theorem exists_subseq_tendsto_chi_zero {T : FilterExecutionTrace}
    (hT : T.IsAdmissible) (hG : T.SatisfiesGlobalRegularity) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (fun i ↦ T.χ (φ i)) Filter.atTop (nhds 0) := by
  obtain ⟨φ, hmono, hlt⟩ :=
    exists_subseq_lt_inv_succ_of_liminf_eq_zero (T.liminf_chi_eq_zero hT hG)
  exact ⟨φ, hmono, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_ennreal_inv_succ_zero (fun _ ↦ zero_le) (fun i ↦ (hlt i).le)⟩

/-- Extraction of a strictly increasing subsequence outside `T.ℛinc` along which `T.χ (φ i) → 0`
whenever incompatible iterations carry infinite criticality `T.χ k = ⊤`. -/
theorem exists_subseq_not_mem_ℛinc_tendsto_chi_zero {T : FilterExecutionTrace}
    (hT : T.IsAdmissible) (hG : T.SatisfiesGlobalRegularity)
    (hinc : ∀ k ∈ T.ℛinc, T.χ k = ⊤) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i, φ i ∉ T.ℛinc) ∧
      Filter.Tendsto (fun i ↦ T.χ (φ i)) Filter.atTop (nhds 0) := by
  obtain ⟨φ, hmono, hlt⟩ :=
    exists_subseq_lt_inv_succ_of_liminf_eq_zero (T.liminf_chi_eq_zero hT hG)
  exact ⟨φ, hmono, fun i hi ↦ (ne_top_of_lt (hlt i)) (hinc (φ i) hi),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_ennreal_inv_succ_zero
      (fun _ ↦ zero_le) (fun i ↦ (hlt i).le)⟩

end FilterExecutionTrace

/-! ### Analytical witness for global filter line-search convergence -/

/-- Explicit analytical witness for Wächter–Biegler backtracking filter line-search convergence
modeling damped reduced-Newton steps for minimizing `(1 / 2) * y ^ 2` subject to `x = 0` from
`(1, 1)` (`θ_k = (1 / 2) ^ k`, `f_k = (1 / 2) * (1 / 4) ^ k`, `d_k = -(1 / 4) ^ k`,
`χ_k = (1 / 2) ^ k`, `αMax = 1 / 2`, `ℛ = ℛinc = ∅`), satisfying `IsAdmissible`,
`SatisfiesGlobalRegularity`, `augmentSet = Set.univ`, `θ_k → 0`, and `liminf χ_k = 0`. -/
theorem exists_admissible_filterExecutionTrace_converging :
    ∃ T : FilterExecutionTrace,
      T.IsAdmissible ∧ T.SatisfiesGlobalRegularity ∧ T.ℛ = ∅ ∧ T.ℛinc = ∅ ∧
        T.augmentSet = Set.univ ∧ (∀ k, 0 < T.θ k) ∧
        Filter.Tendsto T.θ Filter.atTop (nhds 0) ∧ Filter.liminf T.χ Filter.atTop = 0 := by
  let P : FilterParams :=
    { γθ := 1 / 4, γf := 1 / 4, δ := 1, γα := 1 / 2,
      sθ := 2, sf := 1, ηf := 1 / 4, τ₁ := 1 / 2, τ₂ := 1 / 2 }
  have hP : P.IsAdmissible := by rw [FilterParams.isAdmissible_iff]; norm_num [P]
  let θ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let f : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k
  let F : ℕ → Set (ℝ × ℝ) :=
    Nat.rec (initialFilter ⊤) (fun k Fk ↦ augmentFilter P Fk (θ k) (f k))
  let T : FilterExecutionTrace :=
    { P := P, θMax := ⊤, αMax := 1 / 2, θ := θ, f := f, d := fun k ↦ -((1 / 4 : ℝ) ^ k),
      χ := fun k ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ k), ℛinc := ∅, ℛ := ∅,
      θTrial := fun k α ↦ (1 - α) * (1 / 2 : ℝ) ^ k,
      fTrial := fun k α ↦ (1 / 2 : ℝ) * (1 - α) ^ 2 * (1 / 4 : ℝ) ^ k,
      lMax := fun _ ↦ 0, αTrial := fun _ _ ↦ 1 / 2, F := F }
  have hθ_pos : ∀ k, 0 < T.θ k := fun k ↦ pow_pos (by norm_num) k
  have hnot_sw : ∀ k, ¬ SatisfiesSwitching T.P (T.θ k) (T.acceptedStep k)
      (T.linearModel k (T.acceptedStep k)) := by
    intro k; rw [satisfiesSwitching_iff]; rintro ⟨_, hbound⟩
    have h4_pos : 0 < (1 / 4 : ℝ) ^ k := pow_pos (by norm_num) k
    have hθ_sq : (T.θ k) ^ T.P.sθ = (1 / 4 : ℝ) ^ k := by
      change ((1 / 2 : ℝ) ^ k) ^ (2 : ℝ) = (1 / 4 : ℝ) ^ k
      rw [Real.rpow_two, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have hrhs : (-T.linearModel k (T.acceptedStep k)) ^ T.P.sf *
        (T.acceptedStep k) ^ (1 - T.P.sf) = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
      change (-((1 / 2 : ℝ) * -((1 / 4 : ℝ) ^ k))) ^ (1 : ℝ) *
        (1 / 2 : ℝ) ^ ((1 : ℝ) - 1) = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k
      rw [sub_self, Real.rpow_zero, mul_one, Real.rpow_one]; ring
    have hδ : T.P.δ = 1 := rfl
    rw [hδ, one_mul, hθ_sq, hrhs] at hbound; linarith
  have haug_univ : T.augmentSet = Set.univ := by
    ext k; rw [T.mem_augmentSet_iff]
    exact iff_true_intro (Or.inr ⟨Set.notMem_empty k, hnot_sw k⟩)
  have hacc_aux : ∀ m k, m ≤ k → (T.θ k, T.f k) ∉ T.F m := by
    intro m; induction m with
    | zero =>
      intro k _; change (T.θ k, T.f k) ∉ initialFilter ⊤
      rw [initialFilter_top]; exact Set.notMem_empty _
    | succ m ih =>
      intro k hmk
      change (T.θ k, T.f k) ∉ augmentFilter P (F m) (θ m) (f m)
      rw [augmentFilter_def, Set.mem_union, not_or,
        not_mem_filterTabooCone_iff_isFilterSufficientDecrease, isFilterSufficientDecrease_iff]
      refine ⟨ih k (Nat.le_of_succ_le hmk), Or.inl ?_⟩
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmk
      have hr1 : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hpow : θ (m + 1 + r) ≤ (1 / 2 : ℝ) * θ m := by
        calc
          (1 / 2 : ℝ) ^ (m + 1 + r) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ r := by ring
          _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m * 1 :=
            mul_le_mul_of_nonneg_left hr1 (mul_nonneg (by norm_num) (hθ_pos m).le)
          _ = (1 / 2 : ℝ) * θ m := mul_one _
      have hγ : P.γθ = 1 / 4 := rfl
      rw [hγ]; linarith [hθ_pos m]
  have hT : T.IsAdmissible := by
    rw [T.isAdmissible_iff]
    refine ⟨hP, WithTop.coe_lt_top (0 : ℝ), by norm_num [T], by norm_num [T],
      fun k ↦ (hθ_pos k).le, fun k h0 ↦ (hθ_pos k).ne' h0.1, Set.Subset.rfl, rfl,
      fun k ↦ (isFilterAcceptable_iff _ _ _).mpr (hacc_aux k k le_rfl),
      fun k ↦ by rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (haug_univ ▸ Set.mem_univ k)))],
      fun k _ ↦ ⟨⟨by norm_num [T], by norm_num [T]⟩, fun l hl ↦ False.elim (Nat.not_lt_zero l hl)⟩,
      fun _ _ l hl ↦ False.elim (Nat.not_lt_zero l hl), ?_, fun _ hk ↦ False.elim hk⟩
    intro k _
    have hmin_le : filterMinStep T.P (T.θ k) (T.d k) ≤ T.acceptedStep k :=
      (filterMinStep_le_γθ hP _ _).trans (by norm_num [T, P])
    have hθ_step : T.θ (k + 1) = T.θTrial k (T.acceptedStep k) := by
      change (1 / 2 : ℝ) ^ (k + 1) = (1 - 1 / 2) * (1 / 2 : ℝ) ^ k; ring
    have hf_step : T.f (k + 1) = T.fTrial k (T.acceptedStep k) := by
      change (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) =
        (1 / 2 : ℝ) * (1 - 1 / 2) ^ 2 * (1 / 4 : ℝ) ^ k
      ring
    have hsuff : IsFilterSufficientDecrease T.P (T.θ k) (T.f k) (T.θ (k + 1)) (T.f (k + 1)) := by
      rw [isFilterSufficientDecrease_iff]; left
      change (1 / 2 : ℝ) ^ (k + 1) ≤ (1 - 1 / 4) * (1 / 2 : ℝ) ^ k
      have hstep_pow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
      linarith [hθ_pos k]
    exact ⟨hmin_le, by norm_num [T], hθ_step, hf_step,
      (isFilterAcceptable_iff _ _ _).mpr (hacc_aux k (k + 1) (Nat.le_succ k)),
      Or.inr ⟨hnot_sw k, hsuff⟩⟩
  have hG : T.SatisfiesGlobalRegularity := by
    rw [T.satisfiesGlobalRegularity_iff]
    refine ⟨⟨0, fun k ↦ by positivity⟩, fun hsf ↦ by norm_num [T, P] at hsf,
      ⟨1, zero_lt_one, fun _ hk ↦ False.elim hk⟩, ?_, ?_⟩
    · refine ⟨1, zero_lt_one, 1 / 2, by norm_num, fun k _ α _ ↦ ⟨?_, ?_⟩⟩
      · rw [sub_self, abs_zero, one_mul]; exact sq_nonneg α
      · have herr : T.fTrial k α - T.f k - T.linearModel k α =
            (1 / 2 : ℝ) * α ^ 2 * (1 / 4 : ℝ) ^ k := by
          change (1 / 2 : ℝ) * (1 - α) ^ 2 * (1 / 4 : ℝ) ^ k -
            (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k - α * -((1 / 4 : ℝ) ^ k) =
            (1 / 2 : ℝ) * α ^ 2 * (1 / 4 : ℝ) ^ k
          ring
        have h4_le : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        rw [herr, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left h4_le (by positivity)).trans_eq (mul_one _)
    · intro ε hε
      refine ⟨1, zero_lt_one, ε ^ 2, sq_pos_of_pos hε, fun k hχ _ ↦ ⟨Set.notMem_empty k, ?_⟩⟩
      have hε_le : ε ≤ (1 / 2 : ℝ) ^ k := (ENNReal.ofReal_le_ofReal_iff (hθ_pos k).le).mp hχ
      have hsq_le : ε ^ 2 ≤ (1 / 4 : ℝ) ^ k := by
        calc
          ε ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ hε.le hε_le 2
          _ = (1 / 4 : ℝ) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      change -((1 / 4 : ℝ) ^ k) ≤ -(ε ^ 2); linarith
  obtain ⟨hθ_lim, hχ_liminf⟩ := T.tendsto_theta_zero_and_liminf_chi_zero hT hG
  exact ⟨T, hT, hG, rfl, rfl, haug_univ, hθ_pos, hθ_lim, hχ_liminf⟩

end Optimization
