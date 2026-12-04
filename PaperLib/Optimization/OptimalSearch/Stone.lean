/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.OptimalSearch.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stone's Characterization of Uniformly Optimal Search Plans

Analytical and measure-theoretic characterization of Stone search plans for stationary-target
optimal search on a measurable space `(α : Type*) [MeasurableSpace α]` with search space
`X : Set α` and base measure `μ : Measure α`:

1. **Regular detection calculus bounds** (`Optimization.IsRegularDetection.mul_deriv_lt_sub`,
   `Optimization.IsRegularDetection.sub_lt_mul_deriv`,
   `Optimization.IsRegularDetection.mul_deriv_le`,
   `Optimization.IsRegularDetection.mul_deriv_le_one`, `Optimization.IsRegularDetection.lt_one`,
   `Optimization.IsRegularDetection.tendsto_deriv_atTop_zero`).
2. **Inverse marginal attractiveness** (`Optimization.invMarginalAttractiveness_eq_zero_of_gt`,
   `Optimization.invMarginalAttractiveness_spec`,
   `Optimization.invMarginalAttractiveness_eq_of_eq`,
   `Optimization.invMarginalAttractiveness_le_div`,
   `Optimization.invMarginalAttractiveness_antitoneOn`,
   `Optimization.invMarginalAttractiveness_strictAntiOn`,
   `Optimization.continuousOn_invMarginalAttractiveness`,
   `Optimization.tendsto_invMarginalAttractiveness_nhdsWithin_zero`,
   `Optimization.invMarginalAttractiveness_expDetection`).
3. **Total effort and generalized inverse**
   (`Optimization.aestronglyMeasurable_invMarginalAttractiveness`,
   `Optimization.integrableOn_invMarginalAttractiveness`, `Optimization.totalEffort_le_one_div`,
   `Optimization.totalEffort_antitoneOn`, `Optimization.strictAntiOn_totalEffort`,
   `Optimization.totalEffort_strictAntiOn`,
   `Optimization.continuousOn_totalEffort`, `Optimization.tendsto_totalEffort_nhdsWithin_zero`,
   `Optimization.invTotalEffort_pos`, `Optimization.invTotalEffort_le_one_div`,
   `Optimization.totalEffort_invTotalEffort`, `Optimization.invTotalEffort_totalEffort`,
   `Optimization.invTotalEffort_eq_of_eq`, `Optimization.invTotalEffort_strictAntiOn`,
   `Optimization.tendsto_invTotalEffort_atTop`).
4. **Stone's optimality characterization** (`Optimization.stoneSearchPlan_pointwise_le`,
   `Optimization.stoneSearchPlan_isBudgetSearchPlan`,
   `Optimization.stoneSearchPlan_isUniformlyOptimal`).
5. **Posterior target density updates and unit-interval example**
   (`Optimization.posteriorDenom_stoneSearchPlan_pos`,
   `Optimization.posteriorDensity_stoneSearchPlan_eq_on_compl`,
   `Optimization.posteriorDensity_stoneSearchPlan_eq_on_searched_expDetection`,
   `Optimization.expUnitInterval_stoneSearchPlan_eq`,
   `Optimization.expUnitInterval_detectionProb_eq`,
   `Optimization.expUnitInterval_isUniformlyOptimal`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Optimization

/-! ### 1. Regular detection calculus bounds -/

section RegularBounds

/-- Lower secant bound `(b - a) * dy x b < d x b - d x a` for a regular detection function on `X`
when `0 ≤ a < b`. -/
theorem IsRegularDetection.mul_deriv_lt_sub {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (b - a) * dy x b < d x b - d x a := by
  have hcont : ContinuousOn (d x) (Set.Icc a b) :=
    (hd.continuousOn hx).mono fun _ hz ↦ ha.trans hz.1
  have hderiv : ∀ c ∈ Set.Ioo a b, HasDerivAt (d x) (dy x c) c := fun c hc ↦
    (hd.hasDerivWithinAt hx (ha.trans hc.1.le)).hasDerivAt (Ici_mem_nhds (ha.trans_lt hc.1))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (d x) (dy x) hab hcont hderiv
  have hba : 0 < b - a := sub_pos.mpr hab
  have hanti : dy x b < dy x c :=
    hd.strictAntiOn_deriv hx (ha.trans hc.1.le) (ha.trans hab.le) hc.2
  have hmul : (b - a) * dy x b < (b - a) * dy x c := mul_lt_mul_of_pos_left hanti hba
  rw [hslope, mul_div_cancel₀ _ hba.ne'] at hmul
  exact hmul

/-- Upper secant bound `d x b - d x a < (b - a) * dy x a` for a regular detection function on `X`
when `0 ≤ a < b`. -/
theorem IsRegularDetection.sub_lt_mul_deriv {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    d x b - d x a < (b - a) * dy x a := by
  have hcont : ContinuousOn (d x) (Set.Icc a b) :=
    (hd.continuousOn hx).mono fun _ hz ↦ ha.trans hz.1
  have hderiv : ∀ c ∈ Set.Ioo a b, HasDerivAt (d x) (dy x c) c := fun c hc ↦
    (hd.hasDerivWithinAt hx (ha.trans hc.1.le)).hasDerivAt (Ici_mem_nhds (ha.trans_lt hc.1))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (d x) (dy x) hab hcont hderiv
  have hba : 0 < b - a := sub_pos.mpr hab
  have hanti : dy x c < dy x a :=
    hd.strictAntiOn_deriv hx ha (ha.trans hc.1.le) hc.1
  have hmul : (b - a) * dy x c < (b - a) * dy x a := mul_lt_mul_of_pos_left hanti hba
  rw [hslope, mul_div_cancel₀ _ hba.ne'] at hmul
  exact hmul

/-- Effort-derivative bound `y * dy x y ≤ d x y` for a regular detection function on `X`
at `y ≥ 0`. -/
theorem IsRegularDetection.mul_deriv_le {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X)
    {y : ℝ} (hy : 0 ≤ y) :
    y * dy x y ≤ d x y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [hd.zero hx]
  · have hlt := hd.mul_deriv_lt_sub hx le_rfl hy_pos
    rw [sub_zero, hd.zero hx, sub_zero] at hlt
    exact hlt.le

/-- Effort-derivative bound `y * dy x y ≤ 1` for a regular detection function on `X` at `y ≥ 0`. -/
theorem IsRegularDetection.mul_deriv_le_one {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X)
    {y : ℝ} (hy : 0 ≤ y) :
    y * dy x y ≤ 1 :=
  (hd.mul_deriv_le hx hy).trans (hd.le_one hx hy)

/-- Strict upper bound `d x y < 1` for a regular detection function on `X` at `y ≥ 0`. -/
theorem IsRegularDetection.lt_one {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X)
    {y : ℝ} (hy : 0 ≤ y) :
    d x y < 1 := by
  have hlt := hd.mul_deriv_lt_sub hx hy (lt_add_one y)
  have hpos : 0 < dy x (y + 1) := hd.deriv_pos hx (by linarith)
  have hle : d x (y + 1) ≤ 1 := hd.le_one hx (by linarith)
  have hsub : (y + 1 - y) * dy x (y + 1) = dy x (y + 1) := by ring
  rw [hsub] at hlt
  linarith

/-- Asymptotic decay `dy x y → 0` as `y → ∞` for a regular detection function on `X`. -/
theorem IsRegularDetection.tendsto_deriv_atTop_zero {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {x : α} (hx : x ∈ X) :
    Tendsto (dy x) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    exact (hd.deriv_pos hx hy).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hy_pos : 0 < y := by linarith
    rw [inv_eq_one_div, le_div_iff₀ hy_pos, mul_comm]
    exact hd.mul_deriv_le_one hx hy_pos.le

end RegularBounds

/-! ### 2. Inverse marginal attractiveness -/

section InvMarginalAttractiveness

private theorem invMarginalAttractiveness_bddAbove {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X)
    {lam : ℝ} (hlam : 0 < lam) :
    BddAbove {y : ℝ | 0 ≤ y ∧ lam ≤ π x * dy x y} := by
  refine ⟨max 0 (π x / lam), fun y hy ↦ ?_⟩
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · exact le_max_left 0 _
  · have hπ_pos : 0 < π x := pos_of_mul_pos_left (hlam.trans_le hy.2) (hd.deriv_pos hx hy.1).le
    have hmul : y * dy x y ≤ 1 := hd.mul_deriv_le_one hx hy.1
    refine le_trans ?_ (le_max_right 0 _)
    rw [le_div_iff₀ hlam]
    calc
      y * lam ≤ y * (π x * dy x y) := mul_le_mul_of_nonneg_left hy.2 hy.1
      _ = π x * (y * dy x y) := by ring
      _ ≤ π x * 1 := mul_le_mul_of_nonneg_left hmul hπ_pos.le
      _ = π x := mul_one _

/-- When `π x * dy x 0 < lam`, `invMarginalAttractiveness dy π x lam = 0`. -/
theorem invMarginalAttractiveness_eq_zero_of_gt {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X)
    (hπ : 0 ≤ π x) {lam : ℝ} (hgt : π x * dy x 0 < lam) :
    invMarginalAttractiveness dy π x lam = 0 := by
  rw [invMarginalAttractiveness_def]
  have hempty : {y : ℝ | 0 ≤ y ∧ lam ≤ π x * dy x y} = ∅ := by
    ext y
    change (0 ≤ y ∧ lam ≤ π x * dy x y) ↔ False
    simp only [iff_false, not_and, not_le]
    intro hy
    have hdy : dy x y ≤ dy x 0 := (hd.strictAntiOn_deriv hx).antitoneOn le_rfl hy hy
    exact (mul_le_mul_of_nonneg_left hdy hπ).trans_lt hgt
  rw [hempty, Real.sSup_empty]

/-- For `0 < lam ≤ π x * dy x 0`, `y = invMarginalAttractiveness dy π x lam` satisfies `0 ≤ y` and
`π x * dy x y = lam`. -/
theorem invMarginalAttractiveness_spec {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X)
    {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ π x * dy x 0) :
    0 ≤ invMarginalAttractiveness dy π x lam ∧
      π x * dy x (invMarginalAttractiveness dy π x lam) = lam := by
  have hπ_pos : 0 < π x := pos_of_mul_pos_left (hlam.trans_le hle) (hd.deriv_pos hx le_rfl).le
  have htend : Tendsto (fun y ↦ π x * dy x y) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hd.tendsto_deriv_atTop_zero hx)
  obtain ⟨M, hM0, hMlt⟩ := ((eventually_ge_atTop (0 : ℝ)).and (htend (Iio_mem_nhds hlam))).exists
  have hcont : ContinuousOn (fun y ↦ π x * dy x y) (Set.Icc 0 M) :=
    continuousOn_const.mul ((hd.continuousOn_deriv hx).mono fun _ hz ↦ hz.1)
  obtain ⟨ystar, hystar_mem, hystar_eq⟩ :=
    intermediate_value_Icc' hM0 hcont ⟨hMlt.le, hle⟩
  rw [invMarginalAttractiveness_def]
  have hmem : ystar ∈ {y : ℝ | 0 ≤ y ∧ lam ≤ π x * dy x y} := ⟨hystar_mem.1, hystar_eq.ge⟩
  have hle_sup : ystar ≤ sSup {y : ℝ | 0 ≤ y ∧ lam ≤ π x * dy x y} :=
    le_csSup (invMarginalAttractiveness_bddAbove hd hx hlam) hmem
  have hsup_le : sSup {y : ℝ | 0 ≤ y ∧ lam ≤ π x * dy x y} ≤ ystar := by
    refine csSup_le ⟨ystar, hmem⟩ fun y hy ↦ ?_
    by_contra! hlt
    have hmul_lt : π x * dy x y < π x * dy x ystar :=
      mul_lt_mul_of_pos_left (hd.strictAntiOn_deriv hx hystar_mem.1 hy.1 hlt) hπ_pos
    linarith [hy.2, hystar_eq]
  have heq : sSup {y : ℝ | 0 ≤ y ∧ lam ≤ π x * dy x y} = ystar := le_antisymm hsup_le hle_sup
  exact ⟨heq ▸ hystar_mem.1, heq ▸ hystar_eq⟩

/-- Uniqueness characterization: if `0 ≤ y`, `0 < lam`, and `π x * dy x y = lam`, then
`invMarginalAttractiveness dy π x lam = y`. -/
theorem invMarginalAttractiveness_eq_of_eq {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X)
    {y lam : ℝ} (hy : 0 ≤ y) (hlam : 0 < lam) (heq : π x * dy x y = lam) :
    invMarginalAttractiveness dy π x lam = y := by
  have hπ_pos : 0 < π x := pos_of_mul_pos_left (heq ▸ hlam) (hd.deriv_pos hx hy).le
  rw [invMarginalAttractiveness_def]
  have hmem : y ∈ {z : ℝ | 0 ≤ z ∧ lam ≤ π x * dy x z} := ⟨hy, heq.ge⟩
  refine le_antisymm (csSup_le ⟨y, hmem⟩ fun z hz ↦ ?_)
    (le_csSup (invMarginalAttractiveness_bddAbove hd hx hlam) hmem)
  by_contra! hlt
  have hmul_lt : π x * dy x z < π x * dy x y :=
    mul_lt_mul_of_pos_left (hd.strictAntiOn_deriv hx hy hz.1 hlt) hπ_pos
  linarith [hz.2, heq]

/-- Upper bound `invMarginalAttractiveness dy π x lam ≤ π x / lam` for `0 < lam`. -/
theorem invMarginalAttractiveness_le_div {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X)
    (hπ : 0 ≤ π x) {lam : ℝ} (hlam : 0 < lam) :
    invMarginalAttractiveness dy π x lam ≤ π x / lam := by
  rcases lt_or_ge (π x * dy x 0) lam with hgt | hle
  · rw [invMarginalAttractiveness_eq_zero_of_gt hd hx hπ hgt]
    exact div_nonneg hπ hlam.le
  · obtain ⟨hy, heq⟩ := invMarginalAttractiveness_spec hd hx hlam hle
    have hmul : invMarginalAttractiveness dy π x lam *
        dy x (invMarginalAttractiveness dy π x lam) ≤ 1 :=
      hd.mul_deriv_le_one hx hy
    rw [le_div_iff₀ hlam]
    calc
      invMarginalAttractiveness dy π x lam * lam
        = invMarginalAttractiveness dy π x lam *
            (π x * dy x (invMarginalAttractiveness dy π x lam)) := by rw [heq]
      _ = π x * (invMarginalAttractiveness dy π x lam *
            dy x (invMarginalAttractiveness dy π x lam)) := by ring
      _ ≤ π x * 1 := mul_le_mul_of_nonneg_left hmul hπ
      _ = π x := mul_one _

/-- Antitonicity of `invMarginalAttractiveness dy π x` on `(0, ∞)`. -/
theorem invMarginalAttractiveness_antitoneOn {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X) :
    AntitoneOn (invMarginalAttractiveness dy π x) (Set.Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  rw [invMarginalAttractiveness_def, invMarginalAttractiveness_def]
  by_cases hne : {y : ℝ | 0 ≤ y ∧ lam₂ ≤ π x * dy x y}.Nonempty
  · exact csSup_le_csSup (invMarginalAttractiveness_bddAbove hd hx hlam₁) hne
      fun y hy ↦ ⟨hy.1, hle.trans hy.2⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact Real.sSup_nonneg fun _ hy ↦ hy.1

/-- Strict antitonicity of `invMarginalAttractiveness dy π x` on `(0, π x * dy x 0]` when
`0 < π x`. -/
theorem invMarginalAttractiveness_strictAntiOn {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X)
    (hπ : 0 < π x) :
    StrictAntiOn (invMarginalAttractiveness dy π x) (Set.Ioc 0 (π x * dy x 0)) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  obtain ⟨hy₁, heq₁⟩ := invMarginalAttractiveness_spec hd hx hlam₁.1 hlam₁.2
  obtain ⟨hy₂, heq₂⟩ := invMarginalAttractiveness_spec hd hx hlam₂.1 hlam₂.2
  by_contra! hle
  have hdy : dy x (invMarginalAttractiveness dy π x lam₂) ≤
      dy x (invMarginalAttractiveness dy π x lam₁) :=
    (hd.strictAntiOn_deriv hx).antitoneOn hy₁ hy₂ hle
  have hmul : π x * dy x (invMarginalAttractiveness dy π x lam₂) ≤
      π x * dy x (invMarginalAttractiveness dy π x lam₁) :=
    mul_le_mul_of_nonneg_left hdy hπ.le
  linarith

/-- Continuity of `invMarginalAttractiveness dy π x` on `(0, ∞)`. -/
theorem continuousOn_invMarginalAttractiveness {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X)
    (hπ : 0 ≤ π x) :
    ContinuousOn (invMarginalAttractiveness dy π x) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le hπ with hπ0 | hπ_pos
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun lam hlam ↦ ?_
    exact invMarginalAttractiveness_eq_zero_of_gt hd hx hπ (by simpa [← hπ0] using hlam)
  · rw [Metric.continuousOn_iff]
    intro lam₀ hlam₀ ε hε
    let M : ℝ := π x * dy x 0
    rcases lt_or_ge M lam₀ with hgt | hle
    · refine ⟨lam₀ - M, sub_pos.mpr hgt, fun lam hlam hdist ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hdist
      have hlam_gt : M < lam := by linarith
      rw [invMarginalAttractiveness_eq_zero_of_gt hd hx hπ hlam_gt,
        invMarginalAttractiveness_eq_zero_of_gt hd hx hπ hgt, dist_self]
      exact hε
    · obtain ⟨hy₀, heq₀⟩ := invMarginalAttractiveness_spec hd hx hlam₀ hle
      let y₀ : ℝ := invMarginalAttractiveness dy π x lam₀
      let y_hi : ℝ := y₀ + ε / 2
      have hy_hi : 0 ≤ y_hi := by dsimp [y_hi]; linarith
      have hy_lt : y₀ < y_hi := by dsimp [y_hi]; linarith
      have hlam_hi : π x * dy x y_hi < lam₀ := by
        rw [← heq₀]
        exact mul_lt_mul_of_pos_left (hd.strictAntiOn_deriv hx hy₀ hy_hi hy_lt) hπ_pos
      have hy_hi_eq : invMarginalAttractiveness dy π x (π x * dy x y_hi) = y_hi :=
        invMarginalAttractiveness_eq_of_eq hd hx hy_hi (mul_pos hπ_pos (hd.deriv_pos hx hy_hi)) rfl
      rcases eq_or_lt_of_le hy₀ with hy₀_eq | hy₀_pos
      · refine ⟨lam₀ - π x * dy x y_hi, sub_pos.mpr hlam_hi, fun lam hlam hdist ↦ ?_⟩
        rw [Real.dist_eq, abs_lt] at hdist
        have hlt_lam : π x * dy x y_hi < lam := by linarith
        have hle_hi : invMarginalAttractiveness dy π x lam ≤ y_hi := by
          rw [← hy_hi_eq]
          exact invMarginalAttractiveness_antitoneOn hd hx
            (mul_pos hπ_pos (hd.deriv_pos hx hy_hi)) hlam hlt_lam.le
        have hnn : 0 ≤ invMarginalAttractiveness dy π x lam :=
          invMarginalAttractiveness_nonneg dy π x lam
        rw [Real.dist_eq, ← hy₀_eq, sub_zero, abs_of_nonneg hnn]
        dsimp [y_hi, y₀] at hle_hi ⊢
        rw [← hy₀_eq, zero_add] at hle_hi
        linarith
      · let y_lo : ℝ := max 0 (y₀ - ε / 2)
        have hy_lo : 0 ≤ y_lo := le_max_left 0 _
        have hy_lo_lt : y_lo < y₀ := max_lt hy₀_pos (by linarith)
        have hlam_lo : lam₀ < π x * dy x y_lo := by
          rw [← heq₀]
          exact mul_lt_mul_of_pos_left (hd.strictAntiOn_deriv hx hy_lo hy₀ hy_lo_lt) hπ_pos
        have hy_lo_eq : invMarginalAttractiveness dy π x (π x * dy x y_lo) = y_lo :=
          invMarginalAttractiveness_eq_of_eq hd hx hy_lo
            (mul_pos hπ_pos (hd.deriv_pos hx hy_lo)) rfl
        refine ⟨min (lam₀ - π x * dy x y_hi) (π x * dy x y_lo - lam₀),
          lt_min (sub_pos.mpr hlam_hi) (sub_pos.mpr hlam_lo), fun lam hlam hdist ↦ ?_⟩
        rw [Real.dist_eq, abs_lt] at hdist
        have hmin1 : min (lam₀ - π x * dy x y_hi) (π x * dy x y_lo - lam₀) ≤
            lam₀ - π x * dy x y_hi := min_le_left _ _
        have hmin2 : min (lam₀ - π x * dy x y_hi) (π x * dy x y_lo - lam₀) ≤
            π x * dy x y_lo - lam₀ := min_le_right _ _
        have hlt_hi : π x * dy x y_hi < lam := by linarith
        have hlt_lo : lam < π x * dy x y_lo := by linarith
        have hle_hi : invMarginalAttractiveness dy π x lam ≤ y_hi := by
          rw [← hy_hi_eq]
          exact invMarginalAttractiveness_antitoneOn hd hx
            (mul_pos hπ_pos (hd.deriv_pos hx hy_hi)) hlam hlt_hi.le
        have hlo_le : y_lo ≤ invMarginalAttractiveness dy π x lam := by
          rw [← hy_lo_eq]
          exact invMarginalAttractiveness_antitoneOn hd hx hlam
            (mul_pos hπ_pos (hd.deriv_pos hx hy_lo)) hlt_lo.le
        rw [Real.dist_eq, abs_lt]
        have hlo_sub : y₀ - ε / 2 ≤ y_lo := le_max_right 0 _
        dsimp [y_hi] at hle_hi
        refine ⟨?_, ?_⟩ <;> linarith

/-- Divergence of `invMarginalAttractiveness dy π x` to `+∞` as `lam → 0⁺` when `0 < π x`. -/
theorem tendsto_invMarginalAttractiveness_nhdsWithin_zero {α : Type*} [MeasurableSpace α]
    {X : Set α} {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α}
    (hx : x ∈ X) (hπ : 0 < π x) :
    Tendsto (invMarginalAttractiveness dy π x) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  let y : ℝ := max 0 M
  have hy : 0 ≤ y := le_max_left 0 M
  have hlam₀ : 0 < π x * dy x y := mul_pos hπ (hd.deriv_pos hx hy)
  filter_upwards [Ioo_mem_nhdsGT hlam₀] with lam hlam
  have hy_eq : invMarginalAttractiveness dy π x (π x * dy x y) = y :=
    invMarginalAttractiveness_eq_of_eq hd hx hy hlam₀ rfl
  have hle : y ≤ invMarginalAttractiveness dy π x lam := by
    rw [← hy_eq]
    exact invMarginalAttractiveness_antitoneOn hd hx hlam.1 hlam₀ hlam.2.le
  exact (le_max_right 0 M).trans hle

/-- Closed-form inverse marginal attractiveness for exponential detection `expDetectionDeriv α`. -/
theorem invMarginalAttractiveness_expDetection {β : Type*} {α : ℝ} (hα : 0 < α)
    {π : β → ℝ} {x : β} (hπ : 0 ≤ π x) {lam : ℝ} (hlam : 0 < lam) :
    invMarginalAttractiveness (expDetectionDeriv α) π x lam =
      if lam ≤ α * π x then (-Real.log lam + Real.log (α * π x)) / α else 0 := by
  let m : MeasurableSpace β := ⊤
  have hd : @IsRegularDetection β m Set.univ (expDetection α) (expDetectionDeriv α) :=
    @isRegularDetection_expDetection β m Set.univ α hα
  split_ifs with hle
  · have hπ_pos : 0 < π x := pos_of_mul_pos_left (by linarith) hα.le
    let y : ℝ := (-Real.log lam + Real.log (α * π x)) / α
    have hy : 0 ≤ y := by
      have hlog : Real.log lam ≤ Real.log (α * π x) := Real.log_le_log hlam hle
      exact div_nonneg (by linarith) hα.le
    have heq : π x * expDetectionDeriv α x y = lam := by
      rw [expDetectionDeriv_apply]
      have hexp_arg : -α * y = Real.log (lam / (α * π x)) := by
        rw [Real.log_div hlam.ne' (hlam.trans_le hle).ne']
        dsimp [y]
        field_simp
        ring
      rw [hexp_arg, Real.exp_log (div_pos hlam (hlam.trans_le hle))]
      field_simp
    exact @invMarginalAttractiveness_eq_of_eq β m Set.univ _ _ hd π x (Set.mem_univ x) y lam hy
      hlam heq
  · have hgt : π x * expDetectionDeriv α x 0 < lam := by
      rw [expDetectionDeriv_apply]
      simpa [mul_comm] using not_le.mp hle
    exact @invMarginalAttractiveness_eq_zero_of_gt β m Set.univ _ _ hd π x (Set.mem_univ x) hπ
      lam hgt

end InvMarginalAttractiveness

/-! ### 3. Total effort and generalized inverse -/

section TotalEffort

/-- Almost-everywhere strong measurability of `x ↦ invMarginalAttractiveness dy π x lam` on
`μ.restrict X` for `lam > 0`. -/
theorem aestronglyMeasurable_invMarginalAttractiveness {α : Type*} [MeasurableSpace α]
    {X : Set α} (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {lam : ℝ} (hlam : 0 < lam) :
    AEStronglyMeasurable (fun x ↦ invMarginalAttractiveness dy π x lam) (μ.restrict X) := by
  classical
  let πt : α → ℝ := hπ.aestronglyMeasurable.mk π
  have hπt_meas : Measurable πt := hπ.aestronglyMeasurable.measurable_mk
  have hπt_ae : π =ᵐ[μ.restrict X] πt := hπ.aestronglyMeasurable.ae_eq_mk
  let g : α → ℝ := fun x ↦ if x ∈ X then invMarginalAttractiveness dy πt x lam else 0
  have hg_meas : Measurable g := by
    refine measurable_of_Ici fun r ↦ ?_
    rcases le_or_gt r 0 with hr | hr
    · have hpre : g ⁻¹' Set.Ici r = Set.univ := by
        ext x
        change (r ≤ if x ∈ X then invMarginalAttractiveness dy πt x lam else 0) ↔ True
        simp only [iff_true]
        split_ifs
        · exact hr.trans (invMarginalAttractiveness_nonneg dy πt x lam)
        · exact hr
      rw [hpre]
      exact MeasurableSet.univ
    · have hpre : g ⁻¹' Set.Ici r = X ∩ {x : α | lam ≤ πt x * dy x r} := by
        ext x
        change (r ≤ if x ∈ X then invMarginalAttractiveness dy πt x lam else 0) ↔
          x ∈ X ∧ lam ≤ πt x * dy x r
        split_ifs with hx
        · simp only [hx, true_and]
          constructor
          · intro hle
            have hpos : 0 < invMarginalAttractiveness dy πt x lam := hr.trans_le hle
            have hπt_pos : 0 < πt x := by
              by_contra! hle_zero
              have hempty : {y : ℝ | 0 ≤ y ∧ lam ≤ πt x * dy x y} = ∅ := by
                ext y
                change (0 ≤ y ∧ lam ≤ πt x * dy x y) ↔ False
                simp only [iff_false, not_and, not_le]
                intro hy
                have hdy : 0 < dy x y := hd.deriv_pos hx hy
                nlinarith
              have hzero : invMarginalAttractiveness dy πt x lam = 0 := by
                rw [invMarginalAttractiveness_def, hempty, Real.sSup_empty]
              linarith
            have hle0 : lam ≤ πt x * dy x 0 := by
              by_contra! hgt
              rw [invMarginalAttractiveness_eq_zero_of_gt hd hx hπt_pos.le hgt] at hpos
              exact lt_irrefl 0 hpos
            obtain ⟨_, heq⟩ := invMarginalAttractiveness_spec hd hx hlam hle0
            have hdy : dy x (invMarginalAttractiveness dy πt x lam) ≤ dy x r :=
              (hd.strictAntiOn_deriv hx).antitoneOn hr.le
                (invMarginalAttractiveness_nonneg dy πt x lam) hle
            calc
              lam = πt x * dy x (invMarginalAttractiveness dy πt x lam) := heq.symm
              _ ≤ πt x * dy x r := mul_le_mul_of_nonneg_left hdy hπt_pos.le
          · intro hle
            rw [invMarginalAttractiveness_def]
            exact le_csSup (invMarginalAttractiveness_bddAbove hd hx hlam) ⟨hr.le, hle⟩
        · simp only [hx, false_and, iff_false, not_le]
          exact hr
      rw [hpre]
      exact hX.inter
        (measurableSet_le measurable_const (hπt_meas.mul (hd.measurable_deriv_fst hr.le)))
  refine hg_meas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hX, hπt_ae] with x hx hπeq
  change (if x ∈ X then invMarginalAttractiveness dy πt x lam else 0) = _
  split_ifs
  rw [invMarginalAttractiveness_def, invMarginalAttractiveness_def, hπeq]

/-- Integrability on `X` of `x ↦ invMarginalAttractiveness dy π x lam` for `lam > 0`. -/
theorem integrableOn_invMarginalAttractiveness {α : Type*} [MeasurableSpace α]
    {X : Set α} (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun x ↦ invMarginalAttractiveness dy π x lam) X μ := by
  refine Integrable.mono' (hπ.integrableOn.div_const lam)
    (aestronglyMeasurable_invMarginalAttractiveness hX hd hπ hlam) ?_
  refine ae_restrict_of_forall_mem hX fun x hx ↦ ?_
  rw [Real.norm_of_nonneg (invMarginalAttractiveness_nonneg dy π x lam)]
  exact invMarginalAttractiveness_le_div hd hx (hπ.nonneg hx) hlam

/-- Upper bound `totalEffort X μ dy π lam ≤ 1 / lam` for `lam > 0`. -/
theorem totalEffort_le_one_div {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {lam : ℝ} (hlam : 0 < lam) :
    totalEffort X μ dy π lam ≤ 1 / lam := by
  rw [totalEffort_def]
  calc
    ∫ x in X, invMarginalAttractiveness dy π x lam ∂μ
      ≤ ∫ x in X, π x / lam ∂μ :=
        setIntegral_mono_on (integrableOn_invMarginalAttractiveness hX hd hπ hlam)
          (hπ.integrableOn.div_const lam) hX fun x hx ↦
          invMarginalAttractiveness_le_div hd hx (hπ.nonneg hx) hlam
    _ = (∫ x in X, π x ∂μ) / lam := integral_div lam π
    _ = 1 / lam := by rw [hπ.integral_eq_one]

/-- Antitonicity of `totalEffort X μ dy π` on `(0, ∞)`. -/
theorem totalEffort_antitoneOn {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π) :
    AntitoneOn (totalEffort X μ dy π) (Set.Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle
  rw [totalEffort_def, totalEffort_def]
  exact setIntegral_mono_on (integrableOn_invMarginalAttractiveness hX hd hπ hlam₂)
    (integrableOn_invMarginalAttractiveness hX hd hπ hlam₁) hX fun x hx ↦
    invMarginalAttractiveness_antitoneOn hd hx hlam₁ hlam₂ hle

/-- Strict antitonicity of `totalEffort X μ dy π` wherever `0 < totalEffort X μ dy π lam₁`. -/
theorem strictAntiOn_totalEffort {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlt : lam₁ < lam₂)
    (hpos : 0 < totalEffort X μ dy π lam₁) :
    totalEffort X μ dy π lam₂ < totalEffort X μ dy π lam₁ := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlt
  have hle : totalEffort X μ dy π lam₂ ≤ totalEffort X μ dy π lam₁ :=
    totalEffort_antitoneOn hX hd hπ hlam₁ hlam₂ hlt.le
  by_contra! hge
  have heq : totalEffort X μ dy π lam₁ = totalEffort X μ dy π lam₂ := le_antisymm hge hle
  rw [totalEffort_def, totalEffort_def] at heq
  have hint₁ := integrableOn_invMarginalAttractiveness hX hd hπ hlam₁
  have hint₂ := integrableOn_invMarginalAttractiveness hX hd hπ hlam₂
  have hsub_zero :
      ∫ x in X, (invMarginalAttractiveness dy π x lam₁ - invMarginalAttractiveness dy π x lam₂) ∂μ =
        0 := by
    rw [integral_sub hint₁ hint₂, heq, sub_self]
  have hsub_nn : ∀ᵐ x ∂(μ.restrict X),
      0 ≤ invMarginalAttractiveness dy π x lam₁ - invMarginalAttractiveness dy π x lam₂ :=
    ae_restrict_of_forall_mem hX fun x hx ↦
      sub_nonneg.mpr (invMarginalAttractiveness_antitoneOn hd hx hlam₁ hlam₂ hlt.le)
  have hae_eq : ∀ᵐ x ∂(μ.restrict X),
      invMarginalAttractiveness dy π x lam₁ - invMarginalAttractiveness dy π x lam₂ = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hsub_nn (hint₁.sub hint₂)).mp hsub_zero
  have hae_zero : ∀ᵐ x ∂(μ.restrict X), invMarginalAttractiveness dy π x lam₁ = 0 := by
    filter_upwards [ae_restrict_mem hX, hae_eq] with x hx hdiff
    have hfx : invMarginalAttractiveness dy π x lam₁ = invMarginalAttractiveness dy π x lam₂ :=
      sub_eq_zero.mp hdiff
    by_contra! hne
    have hpos_x : 0 < invMarginalAttractiveness dy π x lam₁ :=
      lt_of_le_of_ne (invMarginalAttractiveness_nonneg dy π x lam₁) (Ne.symm hne)
    have hle_q0 : lam₁ ≤ π x * dy x 0 := by
      by_contra! hgt
      rw [invMarginalAttractiveness_eq_zero_of_gt hd hx (hπ.nonneg hx) hgt] at hpos_x
      exact lt_irrefl 0 hpos_x
    have hπ_pos : 0 < π x := pos_of_mul_pos_left (hlam₁.trans_le hle_q0) (hd.deriv_pos hx le_rfl).le
    let lam₂' : ℝ := min lam₂ (π x * dy x 0)
    have hlam₂' : 0 < lam₂' := lt_min hlam₂ (hlam₁.trans_le hle_q0)
    have hlt' : lam₁ < lam₂' := by
      refine lt_min hlt ?_
      by_contra! hle'
      have h2 : lam₁ = π x * dy x 0 := le_antisymm hle_q0 hle'
      rw [invMarginalAttractiveness_eq_of_eq hd hx le_rfl hlam₁ h2.symm] at hpos_x
      exact lt_irrefl 0 hpos_x
    have hanti_strict :
        invMarginalAttractiveness dy π x lam₂' < invMarginalAttractiveness dy π x lam₁ :=
      invMarginalAttractiveness_strictAntiOn hd hx hπ_pos ⟨hlam₁, hle_q0⟩
        ⟨hlam₂', min_le_right _ _⟩ hlt'
    have hanti_weak :
        invMarginalAttractiveness dy π x lam₂ ≤ invMarginalAttractiveness dy π x lam₂' :=
      invMarginalAttractiveness_antitoneOn hd hx hlam₂' hlam₂ (min_le_left _ _)
    linarith
  have hzero_int : totalEffort X μ dy π lam₁ = 0 := by
    rw [totalEffort_def, integral_congr_ae hae_zero, integral_zero]
  linarith

/-- Strict antitonicity of `totalEffort X μ dy π` on the set of positive multipliers where the
total effort is strictly positive. -/
theorem totalEffort_strictAntiOn {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π) :
    StrictAntiOn (totalEffort X μ dy π)
      {lam : ℝ | 0 < lam ∧ 0 < totalEffort X μ dy π lam} :=
  fun _ hlam₁ _ _ hlt ↦ strictAntiOn_totalEffort hX hd hπ hlam₁.1 hlt hlam₁.2

/-- Continuity of `totalEffort X μ dy π` on `(0, ∞)`. -/
theorem continuousOn_totalEffort {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π) :
    ContinuousOn (totalEffort X μ dy π) (Set.Ioi 0) := by
  rw [isOpen_Ioi.continuousOn_iff]
  intro lam₀ hlam₀
  rw [ContinuousAt]
  have hhalf : 0 < lam₀ / 2 := half_pos hlam₀
  have hhalf_lt : lam₀ / 2 < lam₀ := half_lt_self hlam₀
  have hmeas : ∀ᶠ lam in 𝓝 lam₀,
      AEStronglyMeasurable (fun x ↦ invMarginalAttractiveness dy π x lam) (μ.restrict X) := by
    filter_upwards [Ioi_mem_nhds hhalf_lt] with lam hlam
    exact aestronglyMeasurable_invMarginalAttractiveness hX hd hπ (hhalf.trans hlam)
  have hbound : ∀ᶠ lam in 𝓝 lam₀, ∀ᵐ x ∂(μ.restrict X),
      ‖invMarginalAttractiveness dy π x lam‖ ≤ 2 * π x / lam₀ := by
    filter_upwards [Ioi_mem_nhds hhalf_lt] with lam hlam
    refine ae_restrict_of_forall_mem hX fun x hx ↦ ?_
    rw [Real.norm_of_nonneg (invMarginalAttractiveness_nonneg dy π x lam)]
    calc
      invMarginalAttractiveness dy π x lam
        ≤ π x / lam := invMarginalAttractiveness_le_div hd hx (hπ.nonneg hx) (hhalf.trans hlam)
      _ ≤ π x / (lam₀ / 2) := div_le_div_of_nonneg_left (hπ.nonneg hx) hhalf hlam.le
      _ = 2 * π x / lam₀ := by ring
  have hint_bound : Integrable (fun x ↦ 2 * π x / lam₀) (μ.restrict X) :=
    (hπ.integrableOn.const_mul 2).div_const lam₀
  have hlim : ∀ᵐ x ∂(μ.restrict X),
      Tendsto (fun lam ↦ invMarginalAttractiveness dy π x lam) (𝓝 lam₀)
        (𝓝 (invMarginalAttractiveness dy π x lam₀)) := by
    refine ae_restrict_of_forall_mem hX fun x hx ↦ ?_
    exact (continuousOn_invMarginalAttractiveness hd hx (hπ.nonneg hx)).continuousAt
      (Ioi_mem_nhds hlam₀)
  have htend := tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * π x / lam₀)
    hmeas hbound hint_bound hlim
  have hfun : totalEffort X μ dy π = fun lam ↦ ∫ x in X, invMarginalAttractiveness dy π x lam ∂μ :=
    funext fun lam ↦ totalEffort_def X μ dy π lam
  rw [hfun]
  exact htend

/-- Divergence of `totalEffort X μ dy π` to `+∞` as `lam → 0⁺` when `μ.restrict X` is
`σ`-finite. -/
theorem tendsto_totalEffort_nhdsWithin_zero {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} [SigmaFinite (μ.restrict X)] {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π) :
    Tendsto (totalEffort X μ dy π) (𝓝[>] 0) atTop := by
  let πt : α → ℝ := hπ.aestronglyMeasurable.mk π
  have hπt_meas : Measurable πt := hπ.aestronglyMeasurable.measurable_mk
  have hπt_ae : π =ᵐ[μ.restrict X] πt := hπ.aestronglyMeasurable.ae_eq_mk
  have hpos_meas : 0 < (μ.restrict X) {x | 0 < πt x} := by
    by_contra! hnot
    have hzero' : (μ.restrict X) {x | 0 < πt x} = 0 := nonpos_iff_eq_zero.mp hnot
    have hsub : {x | 0 < π x} ⊆ {x | 0 < πt x} ∪ {x : α | π x ≠ πt x} := by
      intro x hx
      by_cases heq : π x = πt x
      · refine Or.inl ?_
        change 0 < πt x
        rw [← heq]
        exact hx
      · exact Or.inr heq
    have hzero : (μ.restrict X) {x | 0 < π x} = 0 :=
      measure_mono_null hsub (measure_union_null hzero' (ae_iff.mp hπt_ae))
    exact hπ.measure_restrict_pos_of_pos.ne' hzero
  let S : ℕ → Set α := spanningSets (μ.restrict X)
  have hex_n : ∃ n : ℕ, 0 < (μ.restrict X) ({x | 0 < πt x} ∩ S n) := by
    by_contra! hnot
    have hzero_n : ∀ n : ℕ, (μ.restrict X) ({x | 0 < πt x} ∩ S n) = 0 :=
      fun n ↦ nonpos_iff_eq_zero.mp (hnot n)
    have hsub : {x | 0 < πt x} ⊆ ⋃ n : ℕ, ({x | 0 < πt x} ∩ S n) := by
      intro x hx
      have huniv : x ∈ ⋃ n : ℕ, S n := (iUnion_spanningSets (μ.restrict X)).symm ▸ Set.mem_univ x
      obtain ⟨n, hn⟩ := mem_iUnion.mp huniv
      exact mem_iUnion.mpr ⟨n, hx, hn⟩
    have hzero : (μ.restrict X) {x | 0 < πt x} = 0 :=
      measure_mono_null hsub (measure_iUnion_null hzero_n)
    exact hpos_meas.ne' hzero
  obtain ⟨n, hA_pos⟩ := hex_n
  let A : Set α := {x | 0 < πt x} ∩ S n
  have hA_meas : MeasurableSet A :=
    (measurableSet_lt measurable_const hπt_meas).inter (measurableSet_spanningSets _ n)
  have hA_lt_top : (μ.restrict X) A < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top _ n)
  let c : ℝ := ((μ.restrict X) A).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hA_pos.ne' hA_lt_top.ne
  rw [tendsto_atTop]
  intro M
  let K : ℝ := max 0 (M / c) + 1
  have hK_pos : 0 < K := by positivity
  let F : ℝ → α → ℝ := fun lam x ↦ min K (invMarginalAttractiveness dy π x lam)
  have hF_meas : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F lam) ((μ.restrict X).restrict A) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with lam hlam
    exact (aestronglyMeasurable_const.inf
      (aestronglyMeasurable_invMarginalAttractiveness hX hd hπ hlam.1)).restrict
  have hF_bound : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂((μ.restrict X).restrict A),
      ‖F lam x‖ ≤ K := by
    refine Eventually.of_forall fun lam ↦ ae_of_all _ fun x ↦ ?_
    have hnn : 0 ≤ F lam x := le_min hK_pos.le (invMarginalAttractiveness_nonneg dy π x lam)
    rw [Real.norm_of_nonneg hnn]
    exact min_le_left K _
  have hbound_int : Integrable (fun _ : α ↦ K) ((μ.restrict X).restrict A) :=
    integrableOn_const hA_lt_top.ne
  have hF_lim : ∀ᵐ x ∂((μ.restrict X).restrict A),
      Tendsto (fun lam ↦ F lam x) (𝓝[>] 0) (𝓝 K) := by
    have hx_mem : ∀ᵐ x ∂((μ.restrict X).restrict A), x ∈ X :=
      ae_restrict_of_ae (ae_restrict_mem hX)
    have hπ_ae_A : ∀ᵐ x ∂((μ.restrict X).restrict A), π x = πt x :=
      ae_restrict_of_ae hπt_ae
    filter_upwards [ae_restrict_mem hA_meas, hx_mem, hπ_ae_A] with x hxA hxX hπeq
    have htend_x : Tendsto (invMarginalAttractiveness dy π x) (𝓝[>] 0) atTop :=
      tendsto_invMarginalAttractiveness_nhdsWithin_zero hd hxX (hπeq ▸ hxA.1)
    refine (tendsto_const_nhds (x := K)).congr' ?_
    filter_upwards [htend_x (Ici_mem_atTop K)] with lam hlam
    exact (min_eq_left hlam).symm
  have htend_int :
      Tendsto (fun lam ↦ ∫ x in A, F lam x ∂(μ.restrict X)) (𝓝[>] 0)
        (𝓝 (∫ _ in A, K ∂(μ.restrict X))) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ : α ↦ K)
      hF_meas hF_bound hbound_int hF_lim
  have hint_const : ∫ _ in A, K ∂(μ.restrict X) = c * K := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
  have hM_lt : M < c * K := by
    have h1 : M / c < K := lt_of_le_of_lt (le_max_right 0 (M / c)) (lt_add_one _)
    calc
      M = c * (M / c) := by field_simp
      _ < c * K := mul_lt_mul_of_pos_left h1 hc_pos
  rw [hint_const] at htend_int
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, htend_int (Ioi_mem_nhds hM_lt)] with lam hlam hM_int
  have hint_F : IntegrableOn (F lam) A (μ.restrict X) := by
    refine Integrable.mono' hbound_int
      (aestronglyMeasurable_const.inf
        (aestronglyMeasurable_invMarginalAttractiveness hX hd hπ hlam.1)).restrict ?_
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (le_min hK_pos.le (invMarginalAttractiveness_nonneg dy π x lam))]
    exact min_le_left K _
  have hint_inv : IntegrableOn (fun x ↦ invMarginalAttractiveness dy π x lam) A (μ.restrict X) :=
    (integrableOn_invMarginalAttractiveness hX hd hπ hlam.1).integrableOn
  have hle_A :
      ∫ x in A, F lam x ∂(μ.restrict X) ≤
        ∫ x in A, invMarginalAttractiveness dy π x lam ∂(μ.restrict X) :=
    setIntegral_mono_on hint_F hint_inv hA_meas fun x _ ↦ min_le_right K _
  have hle_all :
      ∫ x in A, invMarginalAttractiveness dy π x lam ∂(μ.restrict X) ≤
        ∫ x, invMarginalAttractiveness dy π x lam ∂(μ.restrict X) :=
    setIntegral_le_integral (integrableOn_invMarginalAttractiveness hX hd hπ hlam.1)
      (ae_of_all _ fun x ↦ invMarginalAttractiveness_nonneg dy π x lam)
  rw [totalEffort_def]
  exact hM_int.le.trans (hle_A.trans hle_all)

private theorem invTotalEffort_mem_upperBounds {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {B : ℝ} (hB : 0 < B) :
    1 / B ∈ upperBounds {lam : ℝ | 0 < lam ∧ B ≤ totalEffort X μ dy π lam} := by
  intro lam hlam
  have hle : totalEffort X μ dy π lam ≤ 1 / lam := totalEffort_le_one_div hX hd hπ hlam.1
  rw [le_div_iff₀ hB]
  rw [le_div_iff₀ hlam.1] at hle
  nlinarith [hlam.1, hlam.2]

private theorem invTotalEffort_bddAbove {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {B : ℝ} (hB : 0 < B) :
    BddAbove {lam : ℝ | 0 < lam ∧ B ≤ totalEffort X μ dy π lam} :=
  ⟨1 / B, invTotalEffort_mem_upperBounds hX hd hπ hB⟩

/-- Strict positivity `0 < invTotalEffort X μ dy π B` for `B > 0` when `μ.restrict X` is
`σ`-finite. -/
theorem invTotalEffort_pos {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} [SigmaFinite (μ.restrict X)] {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {B : ℝ} (hB : 0 < B) :
    0 < invTotalEffort X μ dy π B := by
  have htend := tendsto_totalEffort_nhdsWithin_zero hX hd hπ
  obtain ⟨lam₀, hlam₀_pos, hlam₀_ge⟩ :=
    (Filter.Eventually.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
      (htend (Ici_mem_atTop B))).exists
  rw [invTotalEffort_def]
  exact lt_of_lt_of_le hlam₀_pos
    (le_csSup (invTotalEffort_bddAbove hX hd hπ hB) ⟨hlam₀_pos, hlam₀_ge⟩)

/-- Upper bound `invTotalEffort X μ dy π B ≤ 1 / B` for `B > 0`. -/
theorem invTotalEffort_le_one_div {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {B : ℝ} (hB : 0 < B) :
    invTotalEffort X μ dy π B ≤ 1 / B := by
  rw [invTotalEffort_def]
  by_cases hne : {lam : ℝ | 0 < lam ∧ B ≤ totalEffort X μ dy π lam}.Nonempty
  · exact csSup_le hne (invTotalEffort_mem_upperBounds hX hd hπ hB)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact div_nonneg zero_le_one hB.le

/-- Right-inverse identity `totalEffort X μ dy π (invTotalEffort X μ dy π B) = B` for `B > 0`
when `μ.restrict X` is `σ`-finite. -/
theorem totalEffort_invTotalEffort {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} [SigmaFinite (μ.restrict X)] {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {B : ℝ} (hB : 0 < B) :
    totalEffort X μ dy π (invTotalEffort X μ dy π B) = B := by
  let lamstar : ℝ := invTotalEffort X μ dy π B
  have hlamstar_pos : 0 < lamstar := invTotalEffort_pos hX hd hπ hB
  have hcont : ContinuousAt (totalEffort X μ dy π) lamstar :=
    (continuousOn_totalEffort hX hd hπ).continuousAt (Ioi_mem_nhds hlamstar_pos)
  have hbdd := invTotalEffort_bddAbove hX hd hπ hB
  have hne : {lam : ℝ | 0 < lam ∧ B ≤ totalEffort X μ dy π lam}.Nonempty := by
    by_cases hne' : {lam : ℝ | 0 < lam ∧ B ≤ totalEffort X μ dy π lam}.Nonempty
    · exact hne'
    · have hzero : lamstar = 0 := by
        dsimp [lamstar]
        rw [invTotalEffort_def, Set.not_nonempty_iff_eq_empty.mp hne', Real.sSup_empty]
      linarith
  have hle_B : B ≤ totalEffort X μ dy π lamstar := by
    have hseq : ∀ n : ℕ, ∃ lam ∈ {lam : ℝ | 0 < lam ∧ B ≤ totalEffort X μ dy π lam},
        lamstar - 1 / (n + 1 : ℝ) < lam := by
      intro n
      have hlt : lamstar - 1 / (n + 1 : ℝ) <
          sSup {lam : ℝ | 0 < lam ∧ B ≤ totalEffort X μ dy π lam} := by
        dsimp [lamstar]
        rw [invTotalEffort_def]
        linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
      exact exists_lt_of_lt_csSup hne hlt
    choose u hu_mem hu_lt using hseq
    have hu_le : ∀ n : ℕ, u n ≤ lamstar := by
      intro n
      dsimp [lamstar]
      rw [invTotalEffort_def]
      exact le_csSup hbdd (hu_mem n)
    have htend_u : Tendsto u atTop (𝓝 lamstar) := by
      have hlow : Tendsto (fun n : ℕ ↦ lamstar - 1 / (n + 1 : ℝ)) atTop (𝓝 lamstar) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun n ↦ (hu_lt n).le) hu_le
    exact ge_of_tendsto (hcont.tendsto.comp htend_u) (Eventually.of_forall fun n ↦ (hu_mem n).2)
  have hB_le : totalEffort X μ dy π lamstar ≤ B := by
    by_contra! hgt
    obtain ⟨delta, hdelta_pos, hdelta⟩ :=
      Metric.tendsto_nhds_nhds.mp hcont (totalEffort X μ dy π lamstar - B) (sub_pos.mpr hgt)
    let lam₁ : ℝ := lamstar + delta / 2
    have hlam₁_pos : 0 < lam₁ := by dsimp [lam₁]; linarith
    have hdist : dist lam₁ lamstar < delta := by
      dsimp [lam₁]
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hdelta_pos)]
      exact half_lt_self hdelta_pos
    have hdist_Q := hdelta hdist
    rw [Real.dist_eq, abs_lt] at hdist_Q
    have hQ_ge : B ≤ totalEffort X μ dy π lam₁ := by linarith
    have hle_sup : lam₁ ≤ lamstar := by
      dsimp [lamstar]
      rw [invTotalEffort_def]
      exact le_csSup hbdd ⟨hlam₁_pos, hQ_ge⟩
    dsimp [lam₁] at hle_sup
    linarith
  exact le_antisymm hB_le hle_B

/-- Left-inverse identity `invTotalEffort X μ dy π (totalEffort X μ dy π lam) = lam` when
`0 < lam` and `0 < totalEffort X μ dy π lam`. -/
theorem invTotalEffort_totalEffort {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {lam : ℝ} (hlam : 0 < lam) (hpos : 0 < totalEffort X μ dy π lam) :
    invTotalEffort X μ dy π (totalEffort X μ dy π lam) = lam := by
  rw [invTotalEffort_def]
  have hmem : lam ∈ {lam' : ℝ | 0 < lam' ∧ totalEffort X μ dy π lam ≤ totalEffort X μ dy π lam'} :=
    ⟨hlam, le_rfl⟩
  refine le_antisymm (csSup_le ⟨lam, hmem⟩ fun lam' hlam' ↦ ?_)
    (le_csSup (invTotalEffort_bddAbove hX hd hπ hpos) hmem)
  by_contra! hlt
  have hstrict := strictAntiOn_totalEffort hX hd hπ hlam hlt hpos
  linarith [hlam'.2]

/-- Uniqueness characterization: if `0 < lam`, `0 < B`, and `totalEffort X μ dy π lam = B`, then
`invTotalEffort X μ dy π B = lam`. -/
theorem invTotalEffort_eq_of_eq {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    {lam B : ℝ} (hlam : 0 < lam) (hB : 0 < B) (heq : totalEffort X μ dy π lam = B) :
    invTotalEffort X μ dy π B = lam := by
  rw [← heq]
  exact invTotalEffort_totalEffort hX hd hπ hlam (heq ▸ hB)

/-- Strict antitonicity of `invTotalEffort X μ dy π` on `(0, ∞)` when `μ.restrict X` is
`σ`-finite. -/
theorem invTotalEffort_strictAntiOn {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} [SigmaFinite (μ.restrict X)] {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π) :
    StrictAntiOn (invTotalEffort X μ dy π) (Set.Ioi 0) := by
  intro B₁ hB₁ B₂ hB₂ hlt
  have hpos₁ : 0 < invTotalEffort X μ dy π B₁ := invTotalEffort_pos hX hd hπ hB₁
  have hpos₂ : 0 < invTotalEffort X μ dy π B₂ := invTotalEffort_pos hX hd hπ hB₂
  have heq₁ : totalEffort X μ dy π (invTotalEffort X μ dy π B₁) = B₁ :=
    totalEffort_invTotalEffort hX hd hπ hB₁
  have heq₂ : totalEffort X μ dy π (invTotalEffort X μ dy π B₂) = B₂ :=
    totalEffort_invTotalEffort hX hd hπ hB₂
  by_contra! hle
  have hanti :
      totalEffort X μ dy π (invTotalEffort X μ dy π B₂) ≤
        totalEffort X μ dy π (invTotalEffort X μ dy π B₁) :=
    totalEffort_antitoneOn hX hd hπ hpos₁ hpos₂ hle
  linarith

/-- Asymptotic decay `invTotalEffort X μ dy π B → 0` as `B → ∞`. -/
theorem tendsto_invTotalEffort_atTop {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π) :
    Tendsto (invTotalEffort X μ dy π) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
  · exact Eventually.of_forall fun B ↦ invTotalEffort_nonneg X μ dy π B
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
    rw [inv_eq_one_div]
    exact invTotalEffort_le_one_div hX hd hπ (by linarith)

end TotalEffort

/-! ### 4. Stone's characterization of uniformly optimal search plans -/

section StoneOptimality

/-- Pointwise Lagrangian optimality inequality: for `x ∈ X`, `0 ≤ π x`, `lam > 0`, and `y ≥ 0`,
`y⋆ = invMarginalAttractiveness dy π x lam` maximizes `d x y * π x - lam * y`. -/
theorem stoneSearchPlan_pointwise_le {α : Type*} [MeasurableSpace α] {X : Set α}
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ} {x : α} (hx : x ∈ X)
    (hπ : 0 ≤ π x) {lam y : ℝ} (hlam : 0 < lam) (hy : 0 ≤ y) :
    d x y * π x - lam * y ≤
      d x (invMarginalAttractiveness dy π x lam) * π x -
        lam * invMarginalAttractiveness dy π x lam := by
  let ystar : ℝ := invMarginalAttractiveness dy π x lam
  have hystar_nn : 0 ≤ ystar := invMarginalAttractiveness_nonneg dy π x lam
  rcases lt_trichotomy y ystar with hlt | heq | hgt
  · have hystar_pos : 0 < ystar := hy.trans_lt hlt
    have hle0 : lam ≤ π x * dy x 0 := by
      by_contra! hgt0
      have hz : ystar = 0 := invMarginalAttractiveness_eq_zero_of_gt hd hx hπ hgt0
      linarith
    obtain ⟨_, hspec⟩ := invMarginalAttractiveness_spec hd hx hlam hle0
    have hsec := hd.mul_deriv_lt_sub hx hy hlt
    have hmul : π x * ((ystar - y) * dy x ystar) ≤ π x * (d x ystar - d x y) :=
      mul_le_mul_of_nonneg_left hsec.le hπ
    have hring : π x * ((ystar - y) * dy x ystar) = (π x * dy x ystar) * (ystar - y) := by ring
    rw [hring, hspec] at hmul
    linarith
  · rw [heq]
  · have hsec := hd.sub_lt_mul_deriv hx hystar_nn hgt
    have hmul : π x * (d x y - d x ystar) ≤ π x * ((y - ystar) * dy x ystar) :=
      mul_le_mul_of_nonneg_left hsec.le hπ
    have hring : π x * ((y - ystar) * dy x ystar) = (π x * dy x ystar) * (y - ystar) := by ring
    rw [hring] at hmul
    have hq_le : π x * dy x ystar ≤ lam := by
      rcases le_or_gt lam (π x * dy x 0) with hle0 | hgt0
      · exact (invMarginalAttractiveness_spec hd hx hlam hle0).2.le
      · have hz : invMarginalAttractiveness dy π x lam = 0 :=
          invMarginalAttractiveness_eq_zero_of_gt hd hx hπ hgt0
        dsimp [ystar]
        rw [hz]
        exact hgt0.le
    have hmul2 : (π x * dy x ystar) * (y - ystar) ≤ lam * (y - ystar) :=
      mul_le_mul_of_nonneg_right hq_le (sub_nonneg.mpr hgt.le)
    linarith

/-- Budget-class feasibility: under `σ`-finiteness of `μ.restrict X`, regularity of `(d, dy)`,
and monotonicity/nonnegativity of `E` on `[0, ∞)`, `stoneSearchPlan X μ dy π E` belongs to the
budget class `E`. -/
theorem stoneSearchPlan_isBudgetSearchPlan {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} [SigmaFinite (μ.restrict X)]
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ}
    (hπ : IsTargetPDF X μ π) {E : ℝ → ℝ} (hE_mono : MonotoneOn E (Set.Ici 0))
    (hE_nonneg : ∀ t ≥ 0, 0 ≤ E t) :
    IsBudgetSearchPlan X μ E (stoneSearchPlan X μ dy π E) := by
  rw [isBudgetSearchPlan_iff, isSearchPlan_iff]
  refine ⟨⟨fun t ht ↦ ?_, fun x hx t₁ ht₁ t₂ ht₂ hle ↦ ?_⟩, fun t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le (hE_nonneg t ht) with ht0 | ht_pos
    · have hzero : (fun x ↦ stoneSearchPlan X μ dy π E x t) = 0 :=
        funext fun x ↦ stoneSearchPlan_apply_nonpos ht0.symm.le
      rw [hzero]
      exact isAllocation_zero X μ
    · have hfun : (fun x ↦ stoneSearchPlan X μ dy π E x t) =
          fun x ↦ invMarginalAttractiveness dy π x (invTotalEffort X μ dy π (E t)) :=
        funext fun x ↦ stoneSearchPlan_apply_pos ht_pos
      rw [hfun, isAllocation_iff]
      have hlam : 0 < invTotalEffort X μ dy π (E t) := invTotalEffort_pos hX hd hπ ht_pos
      exact ⟨aestronglyMeasurable_invMarginalAttractiveness hX hd hπ hlam,
        fun x _ ↦ invMarginalAttractiveness_nonneg dy π x _,
        integrableOn_invMarginalAttractiveness hX hd hπ hlam⟩
  · rcases eq_or_lt_of_le (hE_nonneg t₁ ht₁) with ht₁0 | ht₁_pos
    · rw [stoneSearchPlan_apply_nonpos ht₁0.symm.le]
      exact stoneSearchPlan_nonneg X μ dy π E x t₂
    · have ht₂_pos : 0 < E t₂ := ht₁_pos.trans_le (hE_mono ht₁ ht₂ hle)
      rw [stoneSearchPlan_apply_pos ht₁_pos, stoneSearchPlan_apply_pos ht₂_pos]
      have hlam_le : invTotalEffort X μ dy π (E t₂) ≤ invTotalEffort X μ dy π (E t₁) :=
        (invTotalEffort_strictAntiOn hX hd hπ).antitoneOn ht₁_pos ht₂_pos (hE_mono ht₁ ht₂ hle)
      exact invMarginalAttractiveness_antitoneOn hd hx
        (invTotalEffort_pos hX hd hπ ht₂_pos) (invTotalEffort_pos hX hd hπ ht₁_pos) hlam_le
  · rcases eq_or_lt_of_le (hE_nonneg t ht) with ht0 | ht_pos
    · have hzero : (fun x ↦ stoneSearchPlan X μ dy π E x t) = 0 :=
        funext fun x ↦ stoneSearchPlan_apply_nonpos ht0.symm.le
      rw [hzero, allocationCost_zero, ht0]
    · have hfun : (fun x ↦ stoneSearchPlan X μ dy π E x t) =
          fun x ↦ invMarginalAttractiveness dy π x (invTotalEffort X μ dy π (E t)) :=
        funext fun x ↦ stoneSearchPlan_apply_pos ht_pos
      rw [allocationCost_def, hfun, ← totalEffort_def, totalEffort_invTotalEffort hX hd hπ ht_pos]

/-- Stone's theorem: under `σ`-finiteness of `μ.restrict X`, regularity of `(d, dy)`, target
probability density `π`, and monotone nonnegative effort budget `E` on `[0, ∞)`,
`stoneSearchPlan X μ dy π E` is uniformly optimal within the budget class `E`. -/
theorem stoneSearchPlan_isUniformlyOptimal {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} [SigmaFinite (μ.restrict X)]
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ}
    (hπ : IsTargetPDF X μ π) {E : ℝ → ℝ} (hE_mono : MonotoneOn E (Set.Ici 0))
    (hE_nonneg : ∀ t ≥ 0, 0 ≤ E t) :
    IsUniformlyOptimal X μ d π E (stoneSearchPlan X μ dy π E) := by
  have hbudget := stoneSearchPlan_isBudgetSearchPlan hX hd hπ hE_mono hE_nonneg
  rw [isUniformlyOptimal_iff]
  refine ⟨hbudget, fun φ hφ t ht ↦ ?_⟩
  let f : α → ℝ := fun x ↦ φ x t
  let fstar : α → ℝ := fun x ↦ stoneSearchPlan X μ dy π E x t
  have hf : IsAllocation X μ f := hφ.isSearchPlan.isAllocation ht
  have hfstar : IsAllocation X μ fstar := hbudget.isSearchPlan.isAllocation ht
  rcases eq_or_lt_of_le (hE_nonneg t ht) with ht0 | ht_pos
  · have hf_int_zero : ∫ x in X, f x ∂μ = 0 := by
      rw [← allocationCost_def, hφ.cost_eq ht, ← ht0]
    have hae_zero : f =ᵐ[μ.restrict X] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hf.ae_nonneg hf.integrableOn).mp hf_int_zero
    have hae_det : ∀ᵐ x ∂(μ.restrict X), d x (f x) * π x = d x (fstar x) * π x := by
      filter_upwards [ae_restrict_mem hX, hae_zero] with x _ hfx
      have hfstar_x : fstar x = 0 := stoneSearchPlan_apply_nonpos ht0.symm.le
      dsimp [f, fstar] at hfx hfstar_x ⊢
      rw [hfx, hfstar_x]
    rw [detectionProb_def, detectionProb_def]
    exact (integral_congr_ae hae_det).le
  · let lam : ℝ := invTotalEffort X μ dy π (E t)
    have hlam : 0 < lam := invTotalEffort_pos hX hd hπ ht_pos
    have hint_pf : IntegrableOn (fun x ↦ d x (f x) * π x) X μ :=
      detectionProb_integrableOn hX hd hπ hf
    have hint_pfstar : IntegrableOn (fun x ↦ d x (fstar x) * π x) X μ :=
      detectionProb_integrableOn hX hd hπ hfstar
    have hint_lf : IntegrableOn (fun x ↦ lam * f x) X μ := hf.integrableOn.const_mul lam
    have hint_lfstar : IntegrableOn (fun x ↦ lam * fstar x) X μ :=
      hfstar.integrableOn.const_mul lam
    have hmono :
        ∫ x in X, (d x (f x) * π x - lam * f x) ∂μ ≤
          ∫ x in X, (d x (fstar x) * π x - lam * fstar x) ∂μ := by
      refine setIntegral_mono_on (hint_pf.sub hint_lf) (hint_pfstar.sub hint_lfstar) hX
        fun x hx ↦ ?_
      have hfstar_eq : fstar x = invMarginalAttractiveness dy π x lam :=
        stoneSearchPlan_apply_pos ht_pos
      rw [hfstar_eq]
      exact stoneSearchPlan_pointwise_le hd hx (hπ.nonneg hx) hlam (hf.nonneg hx)
    rw [integral_sub hint_pf hint_lf, integral_sub hint_pfstar hint_lfstar,
      integral_const_mul lam f, integral_const_mul lam fstar] at hmono
    have hcost_f : ∫ x in X, f x ∂μ = E t := by
      rw [← allocationCost_def]
      exact hφ.cost_eq ht
    have hcost_fstar : ∫ x in X, fstar x ∂μ = E t := by
      rw [← allocationCost_def]
      exact hbudget.cost_eq ht
    rw [hcost_f, hcost_fstar, ← detectionProb_def, ← detectionProb_def] at hmono
    linarith

end StoneOptimality

/-! ### 5. Posterior target density updates and unit-interval witness -/

section PosteriorUpdates

/-- Strict positivity `0 < posteriorDenom X μ d π (stoneSearchPlan X μ dy π E) T` of the
non-detection denominator under the Stone search plan for `T ≥ 0`. -/
theorem posteriorDenom_stoneSearchPlan_pos {α : Type*} [MeasurableSpace α] {X : Set α}
    (hX : MeasurableSet X) {μ : Measure α} [SigmaFinite (μ.restrict X)]
    {d dy : α → ℝ → ℝ} (hd : IsRegularDetection X d dy) {π : α → ℝ}
    (hπ : IsTargetPDF X μ π) {E : ℝ → ℝ} (hE_mono : MonotoneOn E (Set.Ici 0))
    (hE_nonneg : ∀ t ≥ 0, 0 ≤ E t) {T : ℝ} (hT : 0 ≤ T) :
    0 < posteriorDenom X μ d π (stoneSearchPlan X μ dy π E) T := by
  have hbudget := stoneSearchPlan_isBudgetSearchPlan hX hd hπ hE_mono hE_nonneg
  have halloc := hbudget.isSearchPlan.isAllocation hT
  let g : α → ℝ := fun x ↦ (1 - d x (stoneSearchPlan X μ dy π E x T)) * π x
  have hg_int : Integrable g (μ.restrict X) :=
    (hπ.integrableOn.sub (detectionProb_integrableOn hX hd hπ halloc)).congr_fun
      (fun x _ ↦ by dsimp [g]; ring) hX
  have hg_nn : 0 ≤ᵐ[μ.restrict X] g := by
    refine ae_restrict_of_forall_mem hX fun x hx ↦ ?_
    exact mul_nonneg (sub_nonneg.mpr (hd.le_one hx (halloc.nonneg hx))) (hπ.nonneg hx)
  rw [posteriorDenom_def, integral_pos_iff_support_of_nonneg_ae hg_nn hg_int]
  have hsub : {x | 0 < π x} ∩ X ⊆ Function.support g := by
    intro x ⟨hπ_pos, hx⟩
    have hlt : d x (stoneSearchPlan X μ dy π E x T) < 1 :=
      hd.lt_one hx (halloc.nonneg hx)
    have hg_pos : 0 < g x := mul_pos (sub_pos.mpr hlt) hπ_pos
    exact hg_pos.ne'
  have hae_eq : ({x | 0 < π x} : Set α) =ᵐ[μ.restrict X] ({x | 0 < π x} ∩ X : Set α) := by
    filter_upwards [ae_restrict_mem hX] with x hx
    simp [hx]
  have hpos_inter : 0 < (μ.restrict X) ({x | 0 < π x} ∩ X) := by
    rw [← measure_congr hae_eq]
    exact hπ.measure_restrict_pos_of_pos
  exact hpos_inter.trans_le (measure_mono hsub)

/-- Outside the searched region `searchedRegion X μ dy π E T`, the Stone search plan allocates zero
effort and the Bayesian posterior density reduces to `π x / Z_T`. -/
theorem posteriorDensity_stoneSearchPlan_eq_on_compl {α : Type*} [MeasurableSpace α]
    {X : Set α} {μ : Measure α} {d dy : α → ℝ → ℝ}
    (hd : IsRegularDetection X d dy) {π : α → ℝ} (hπ : IsTargetPDF X μ π)
    (E : ℝ → ℝ) (T : ℝ) {x : α} (hx : x ∈ X \ searchedRegion X μ dy π E T) :
    posteriorDensity X μ d π (stoneSearchPlan X μ dy π E) T x =
      π x / posteriorDenom X μ d π (stoneSearchPlan X μ dy π E) T := by
  have hxX : x ∈ X := hx.1
  have hx_not : x ∉ searchedRegion X μ dy π E T := hx.2
  rw [mem_searchedRegion_iff, marginalAttractiveness_apply] at hx_not
  have hgt : π x * dy x 0 < invTotalEffort X μ dy π (E T) := by
    by_contra! hle
    exact hx_not ⟨hxX, hle⟩
  have hplan_zero : stoneSearchPlan X μ dy π E x T = 0 := by
    rcases le_or_gt (E T) 0 with hET | hET
    · exact stoneSearchPlan_apply_nonpos hET
    · rw [stoneSearchPlan_apply_pos hET]
      exact invMarginalAttractiveness_eq_zero_of_gt hd hxX (hπ.nonneg hxX) hgt
  rw [posteriorDensity_apply, hplan_zero, hd.zero hxX, sub_zero, one_mul]

/-- For exponential detection `expDetection α` (`α > 0`) and `E T > 0`, the Bayesian posterior
density is spatially constant across `searchedRegion X μ (expDetectionDeriv α) π E T`, equal to
`(invTotalEffort X μ (expDetectionDeriv α) π (E T) / α) / Z_T`. -/
theorem posteriorDensity_stoneSearchPlan_eq_on_searched_expDetection
    {β : Type*} [MeasurableSpace β] {X : Set β} (hX : MeasurableSet X)
    {μ : Measure β} [SigmaFinite (μ.restrict X)] {α : ℝ} (hα : 0 < α)
    {π : β → ℝ} (hπ : IsTargetPDF X μ π) {E : ℝ → ℝ} {T : ℝ} (hET : 0 < E T)
    {x : β} (hx : x ∈ searchedRegion X μ (expDetectionDeriv α) π E T) :
    posteriorDensity X μ (expDetection α) π
        (stoneSearchPlan X μ (expDetectionDeriv α) π E) T x =
      (invTotalEffort X μ (expDetectionDeriv α) π (E T) / α) /
        posteriorDenom X μ (expDetection α) π
          (stoneSearchPlan X μ (expDetectionDeriv α) π E) T := by
  rw [mem_searchedRegion_iff, marginalAttractiveness_apply, expDetectionDeriv_apply] at hx
  have hxX : x ∈ X := hx.1
  let lam : ℝ := invTotalEffort X μ (expDetectionDeriv α) π (E T)
  have hle : lam ≤ α * π x := by
    dsimp [lam]
    simpa [mul_comm] using hx.2
  have hd := isRegularDetection_expDetection X hα
  have hlam : 0 < lam := invTotalEffort_pos hX hd hπ hET
  have hπ_pos : 0 < π x := pos_of_mul_pos_left (by linarith) hα.le
  rw [posteriorDensity_apply, stoneSearchPlan_apply_pos hET]
  change ((1 - expDetection α x (invMarginalAttractiveness (expDetectionDeriv α) π x lam)) * π x) /
      posteriorDenom X μ (expDetection α) π (stoneSearchPlan X μ (expDetectionDeriv α) π E) T =
    (lam / α) /
      posteriorDenom X μ (expDetection α) π (stoneSearchPlan X μ (expDetectionDeriv α) π E) T
  rw [invMarginalAttractiveness_expDetection hα (hπ.nonneg hxX) hlam]
  split_ifs
  rw [expDetection_apply]
  have hexp_arg : -α * ((-Real.log lam + Real.log (α * π x)) / α) =
      Real.log (lam / (α * π x)) := by
    rw [Real.log_div hlam.ne' (by positivity)]
    field_simp
    ring
  rw [hexp_arg, Real.exp_log (div_pos hlam (by positivity))]
  have hnum : (1 - (1 - lam / (α * π x))) * π x = lam / α := by
    field_simp
    ring
  rw [hnum]

/-- Explicit unit-interval witness: on `X = Set.Icc (0 : ℝ) 1` with Lebesgue measure `volume`,
uniform target density `π = fun _ ↦ 1`, unit-rate exponential detection `d = expDetection 1`, and
linear effort budget `E = fun t ↦ t`, the Stone search plan satisfies
`stoneSearchPlan ... x t = t` for all `t ≥ 0`. -/
theorem expUnitInterval_stoneSearchPlan_eq (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    stoneSearchPlan (Set.Icc (0 : ℝ) 1) volume (expDetectionDeriv 1) (fun _ ↦ 1) (fun t ↦ t) x t =
      t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact stoneSearchPlan_apply_nonpos le_rfl
  · have hπ_unit : IsTargetPDF (Set.Icc (0 : ℝ) 1) volume (fun _ ↦ 1) := by
      refine IsTargetPDF.of_measurable measurable_const (fun _ _ ↦ zero_le_one) ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
    have hd_exp : IsRegularDetection (Set.Icc (0 : ℝ) 1) (expDetection 1) (expDetectionDeriv 1) :=
      isRegularDetection_expDetection (Set.Icc (0 : ℝ) 1) zero_lt_one
    have hQ_eq :
        totalEffort (Set.Icc (0 : ℝ) 1) volume (expDetectionDeriv 1) (fun _ ↦ 1) (Real.exp (-t)) =
          t := by
      rw [totalEffort_def]
      have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
      have hexp_le : Real.exp (-t) ≤ 1 * (1 : ℝ) := by
        rw [one_mul, Real.exp_le_one_iff]
        linarith
      have hcongr :
          ∀ y : ℝ, invMarginalAttractiveness (expDetectionDeriv 1) (fun _ ↦ 1) y (Real.exp (-t)) =
            t := by
        intro y
        rw [invMarginalAttractiveness_expDetection (π := fun _ : ℝ ↦ (1 : ℝ))
          zero_lt_one zero_le_one hexp_pos]
        split_ifs
        rw [mul_one, Real.log_one, add_zero, Real.log_exp, neg_neg, div_one]
      simp_rw [hcongr]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
    have hQinv_eq :
        invTotalEffort (Set.Icc (0 : ℝ) 1) volume (expDetectionDeriv 1) (fun _ ↦ 1) t =
          Real.exp (-t) :=
      invTotalEffort_eq_of_eq measurableSet_Icc hd_exp hπ_unit (Real.exp_pos (-t)) ht_pos hQ_eq
    have hexp_le : Real.exp (-t) ≤ 1 * (1 : ℝ) := by
      rw [one_mul, Real.exp_le_one_iff]
      linarith
    rw [stoneSearchPlan_apply_pos ht_pos, hQinv_eq,
      invMarginalAttractiveness_expDetection (π := fun _ : ℝ ↦ (1 : ℝ))
        zero_lt_one zero_le_one (Real.exp_pos (-t))]
    split_ifs
    rw [mul_one, Real.log_one, add_zero, Real.log_exp, neg_neg, div_one]

/-- Explicit unit-interval witness: on `X = Set.Icc (0 : ℝ) 1` with Lebesgue measure `volume`,
uniform target density `π = fun _ ↦ 1`, unit-rate exponential detection `d = expDetection 1`, and
linear effort budget `E = fun t ↦ t`, the uniform plan `fun _ t ↦ t` achieves detection probability
`1 - Real.exp (-t)` at time `t`. -/
theorem expUnitInterval_detectionProb_eq (t : ℝ) :
    detectionProb (Set.Icc (0 : ℝ) 1) volume (expDetection 1) (fun _ ↦ 1) (fun _ ↦ t) =
      1 - Real.exp (-t) := by
  rw [detectionProb_def]
  simp only [expDetection_apply, neg_mul, one_mul, mul_one]
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]

/-- Explicit unit-interval witness: on `X = Set.Icc (0 : ℝ) 1` with Lebesgue measure `volume`,
uniform target density `π = fun _ ↦ 1`, unit-rate exponential detection `d = expDetection 1`, and
linear effort budget `E = fun t ↦ t`, the uniform plan `fun _ t ↦ t` is uniformly optimal. -/
theorem expUnitInterval_isUniformlyOptimal :
    IsUniformlyOptimal (Set.Icc (0 : ℝ) 1) volume (expDetection 1) (fun _ ↦ 1) (fun t ↦ t)
      (fun _ t ↦ t) := by
  have hπ_unit : IsTargetPDF (Set.Icc (0 : ℝ) 1) volume (fun _ ↦ 1) := by
    refine IsTargetPDF.of_measurable measurable_const (fun _ _ ↦ zero_le_one) ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
  have hd_exp : IsRegularDetection (Set.Icc (0 : ℝ) 1) (expDetection 1) (expDetectionDeriv 1) :=
    isRegularDetection_expDetection (Set.Icc (0 : ℝ) 1) zero_lt_one
  have hstone :=
    stoneSearchPlan_isUniformlyOptimal measurableSet_Icc hd_exp hπ_unit
      (fun _ _ _ _ hle ↦ hle) (fun _ ht ↦ ht)
  rw [isUniformlyOptimal_iff, isBudgetSearchPlan_iff, isSearchPlan_iff]
  refine ⟨⟨⟨fun t ht ↦ ?_, fun _ _ _ _ _ _ hle ↦ hle⟩, fun t _ ↦ ?_⟩, fun φ hφ t ht ↦ ?_⟩
  · refine IsAllocation.of_measurable measurable_const (fun _ _ ↦ ht) ?_
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  · rw [allocationCost_def, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
  · have hle := hstone.le hφ ht
    have hfun :
        (fun x ↦ stoneSearchPlan (Set.Icc (0 : ℝ) 1) volume (expDetectionDeriv 1)
          (fun _ ↦ 1) (fun t ↦ t) x t) = fun _ ↦ t :=
      funext fun x ↦ expUnitInterval_stoneSearchPlan_eq x ht
    rwa [hfun] at hle

end PosteriorUpdates

end Optimization
