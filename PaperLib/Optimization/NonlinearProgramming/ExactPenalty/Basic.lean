module

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import PaperLib.Optimization.Convex.ParametricStability.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Lipschitz
import PaperLib.Optimization.Convex.PolyhedralErrorBound

/-!
# Metric Error Bounds, Fractional-Power Exact Penalization, and Polyhedral Residuals

Exact penalization theory via metric and Hölder error bounds on pseudometric spaces, together with
combined polyhedral Hoffman bounds and quadratic sharpness witnesses:

1. **Metric error bounds and global exact penalization**:
   `PaperLib.Optimization.IsExactPenaltyEquivalent`, global minimizer equality
   (`PaperLib.Optimization.argminOn_add_mul_eq_of_infDist_le`,
   `PaperLib.Optimization.isExactPenaltyEquivalent_of_infDist_le`) under
   `Metric.infDist x W ≤ c * ψ x` and `c * L < α_pen` (without compactness or closedness), and
   infimal-value equality (`PaperLib.Optimization.sInf_image_add_mul_eq_of_infDist_le`,
   `PaperLib.Optimization.mem_argminOn_add_mul_and_sInf_eq_of_mem_argminOn`).
2. **Hölder error bounds and uniform fractional-power penalization**:
   `PaperLib.Optimization.HasHolderErrorBoundOn`, exponent shifting
   (`PaperLib.Optimization.mul_le_rpow_inv_nat_of_le`,
   `PaperLib.Optimization.rpow_inv_nat_error_bound_of_pow_le`), uniform thresholds across
   `N ≥ N_star` on bounded sets
   (`PaperLib.Optimization.exists_uniform_exact_penalty_rpow_of_error_bound`,
   `PaperLib.Optimization.exists_uniform_exact_penalty_rpow_of_pow_le`), and unit-weight absorption
   (`PaperLib.Optimization.mul_rpow_inv_nat_le_of_two_mul_le`).
3. **Local recovery and infeasible isolated minimizers**: recovery of feasible local and strict
   local minimizers (`PaperLib.Optimization.isLocalMinOn_of_penalized_rpow`,
   `PaperLib.Optimization.isStrictLocalMinOn_of_penalized_rpow`), local unit-weight equivalence
   (`PaperLib.Optimization.isLocalMinOn_rpow_penalty_iff_of_local_error_bound`,
   `PaperLib.Optimization.isLocalMinOn_rpow_penalty_iff_of_local_error_bound_inter`), isolated
   minimizer recovery (`PaperLib.Optimization.isIsolatedLocalMinOn_of_penalized_rpow`) with
   threshold sharpness
   (`PaperLib.Optimization.not_isIsolatedLocalMinOn_of_penalized_without_error_bound`), and global
   exactness with an infeasible isolated minimizer
   (`PaperLib.Optimization.exists_infeasible_isIsolatedLocalMin_exactPenalty_real`).
4. **Combined polyhedral Hoffman bounds and quadratic sharpness**: mixed inequality-equality
   polyhedral bounds (`PaperLib.Optimization.exists_hoffman_infDist_polyhedralSystem`,
   `PaperLib.Optimization.exists_hoffman_infDist_polyhedralSystem_sum`,
   `PaperLib.Optimization.exists_hoffman_infDist_polyhedralSystem_lp`), plus quadratic sharpness
   witnesses (`PaperLib.Optimization.not_exists_linear_error_bound_sq_real`,
   `PaperLib.Optimization.hasHolderErrorBoundOn_sq_real`,
   `PaperLib.Optimization.not_exists_half_error_bound_indefinite_quadratic_compact_finTwo`,
   `PaperLib.Optimization.not_exists_half_error_bound_nonneg_quadratic_unbounded_finTwo`).

## Main declarations

- `PaperLib.Optimization.IsExactPenaltyEquivalent`,
  `PaperLib.Optimization.isExactPenaltyEquivalent_def`,
  `PaperLib.Optimization.isExactPenaltyEquivalent_iff`,
  `PaperLib.Optimization.IsExactPenaltyEquivalent.mono_threshold`,
  `PaperLib.Optimization.argminOn_add_mul_eq_of_infDist_le`,
  `PaperLib.Optimization.isExactPenaltyEquivalent_of_infDist_le`,
  `PaperLib.Optimization.sInf_image_add_mul_eq_of_infDist_le`,
  `PaperLib.Optimization.mem_argminOn_add_mul_and_sInf_eq_of_mem_argminOn`.
- `PaperLib.Optimization.HasHolderErrorBoundOn`,
  `PaperLib.Optimization.hasHolderErrorBoundOn_def`,
  `PaperLib.Optimization.hasHolderErrorBoundOn_iff`,
  `PaperLib.Optimization.isExactPenaltyEquivalent_rpow_of_hasHolderErrorBoundOn`,
  `PaperLib.Optimization.mul_le_rpow_inv_nat_of_le`,
  `PaperLib.Optimization.rpow_inv_nat_error_bound_of_pow_le`,
  `PaperLib.Optimization.exists_uniform_exact_penalty_rpow_of_error_bound`,
  `PaperLib.Optimization.exists_uniform_exact_penalty_rpow_of_pow_le`,
  `PaperLib.Optimization.mul_rpow_inv_nat_le_of_two_mul_le`.
- `PaperLib.Optimization.isLocalMinOn_of_penalized_rpow`,
  `PaperLib.Optimization.isStrictLocalMinOn_of_penalized_rpow`,
  `PaperLib.Optimization.isLocalMinOn_rpow_penalty_iff_of_local_error_bound`,
  `PaperLib.Optimization.isLocalMinOn_rpow_penalty_iff_of_local_error_bound_inter`,
  `PaperLib.Optimization.isIsolatedLocalMinOn_of_penalized_rpow`,
  `PaperLib.Optimization.not_isIsolatedLocalMinOn_of_penalized_without_error_bound`,
  `PaperLib.Optimization.exists_infeasible_isIsolatedLocalMin_exactPenalty_real`.
- `PaperLib.Optimization.exists_hoffman_infDist_polyhedralSystem`,
  `PaperLib.Optimization.exists_hoffman_infDist_polyhedralSystem_sum`,
  `PaperLib.Optimization.exists_hoffman_infDist_polyhedralSystem_lp`,
  `PaperLib.Optimization.not_exists_linear_error_bound_sq_real`,
  `PaperLib.Optimization.hasHolderErrorBoundOn_sq_real`,
  `PaperLib.Optimization.not_exists_half_error_bound_indefinite_quadratic_compact_finTwo`,
  `PaperLib.Optimization.not_exists_half_error_bound_nonneg_quadratic_unbounded_finTwo`.
-/

public section

open Filter Metric Set Optimization
open scoped BigOperators RealInnerProductSpace Topology

namespace PaperLib.Optimization

/-! ### 1. Exact Penalization of Global Minimizers via Metric Error Bounds -/

section GlobalExactPenalty

/-- Exact penalty equivalence for `θ` on `(X, W)` with penalty `ψ`: there exists a threshold
`α_star > 0` such that `argminOn X (fun x ↦ θ x + α_pen * ψ x) = argminOn W θ` for all
`α_pen ≥ α_star`. -/
@[expose]
def IsExactPenaltyEquivalent {α : Type*} (X W : Set α) (θ ψ : α → ℝ) : Prop :=
  ∃ α_star > 0, ∀ α_pen ≥ α_star, argminOn X (fun x ↦ θ x + α_pen * ψ x) = argminOn W θ

/-- Definitional unfolding of `PaperLib.Optimization.IsExactPenaltyEquivalent`. -/
theorem isExactPenaltyEquivalent_def {α : Type*} (X W : Set α) (θ ψ : α → ℝ) :
    IsExactPenaltyEquivalent X W θ ψ =
      (∃ α_star > 0, ∀ α_pen ≥ α_star,
        argminOn X (fun x ↦ θ x + α_pen * ψ x) = argminOn W θ) := rfl

@[grind =]
theorem isExactPenaltyEquivalent_iff {α : Type*} (X W : Set α) (θ ψ : α → ℝ) :
    IsExactPenaltyEquivalent X W θ ψ ↔
      ∃ α_star > 0, ∀ α_pen ≥ α_star,
        argminOn X (fun x ↦ θ x + α_pen * ψ x) = argminOn W θ := Iff.rfl

/-- An exact penalty equivalence remains valid above any larger threshold `α_star > M`. -/
theorem IsExactPenaltyEquivalent.mono_threshold {α : Type*} {X W : Set α} {θ ψ : α → ℝ}
    (h : IsExactPenaltyEquivalent X W θ ψ) (M : ℝ) :
    ∃ α_star > M, 0 < α_star ∧
      ∀ α_pen ≥ α_star, argminOn X (fun x ↦ θ x + α_pen * ψ x) = argminOn W θ := by
  obtain ⟨α₀, hα₀_pos, hα₀⟩ := h
  refine ⟨max α₀ (max M 0 + 1), lt_of_lt_of_le (by linarith [le_max_left M 0]) (le_max_right _ _),
    lt_of_lt_of_le hα₀_pos (le_max_left _ _), fun α_pen hα ↦
      hα₀ α_pen ((le_max_left _ _).trans hα)⟩

private lemma exists_feasible_strict_lt_of_infDist_le {α : Type*} [PseudoMetricSpace α]
    {X W : Set α} (hWX : W ⊆ X) (hW : W.Nonempty) {θ ψ : α → ℝ} {L : NNReal}
    (hLip : LipschitzOnWith L θ X) (hψ_nn : ∀ x ∈ X, 0 ≤ ψ x)
    (hψ_zero : ∀ x ∈ X, ψ x = 0 ↔ x ∈ W) {c : ℝ} (heb : ∀ x ∈ X, Metric.infDist x W ≤ c * ψ x)
    {α_pen : ℝ} (hα : c * (L : ℝ) < α_pen) {x : α} (hxX : x ∈ X) (hxW : x ∉ W) :
    ∃ w ∈ W, θ w + α_pen * ψ w < θ x + α_pen * ψ x := by
  have hψx_pos : 0 < ψ x :=
    lt_of_le_of_ne (hψ_nn x hxX) (Ne.symm ((hψ_zero x hxX).not.mpr hxW))
  let δ : ℝ := α_pen - c * (L : ℝ)
  have hδ_pos : 0 < δ := sub_pos.mpr hα
  have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  let ε : ℝ := (δ * ψ x) / (2 * ((L : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨w, hwW, hdist⟩ := (Metric.infDist_lt_iff hW).mp (lt_add_of_pos_right _ hε_pos)
  have hψw : ψ w = 0 := (hψ_zero w (hWX hwW)).mpr hwW
  have hθ_sub : θ w - θ x ≤ (L : ℝ) * dist x w := by
    have h2 : |θ w - θ x| ≤ (L : ℝ) * dist w x := by
      simpa [Real.dist_eq] using hLip.dist_le_mul w (hWX hwW) x hxX
    rw [dist_comm] at h2; exact (le_abs_self _).trans h2
  have hL_ε : (L : ℝ) * ε ≤ (δ / 2) * ψ x :=
    (mul_le_mul_of_nonneg_right (by linarith : (L : ℝ) ≤ (L : ℝ) + 1) hε_pos.le).trans_eq
      (by dsimp [ε]; field_simp [hL1_pos.ne'])
  have hL_inf : (L : ℝ) * Metric.infDist x W ≤ (L : ℝ) * (c * ψ x) :=
    mul_le_mul_of_nonneg_left (heb x hxX) L.coe_nonneg
  have hL_dist : (L : ℝ) * dist x w ≤ (L : ℝ) * (Metric.infDist x W + ε) :=
    mul_le_mul_of_nonneg_left hdist.le L.coe_nonneg
  have hstrict : (L : ℝ) * (c * ψ x) + (δ / 2) * ψ x < α_pen * ψ x := by
    rw [show (L : ℝ) * (c * ψ x) + (δ / 2) * ψ x = (α_pen - δ / 2) * ψ x by dsimp [δ]; ring]
    nlinarith
  refine ⟨w, hwW, ?_⟩; rw [hψw, mul_zero, add_zero]; linarith

/-- **Global exact penalization via metric error bounds**: if `W ⊆ X` is nonempty, `θ` is
`L`-Lipschitz on `X`, `ψ ≥ 0` vanishes on `X` precisely on `W`, and
`Metric.infDist x W ≤ c * ψ x` on `X`, then `argminOn X (fun x ↦ θ x + α_pen * ψ x) = argminOn W θ`
for every `α_pen > c * L`, without compactness of `X` or closedness of `W`. -/
theorem argminOn_add_mul_eq_of_infDist_le {α : Type*} [PseudoMetricSpace α]
    {X W : Set α} (hWX : W ⊆ X) (hW : W.Nonempty) {θ ψ : α → ℝ} {L : NNReal}
    (hLip : LipschitzOnWith L θ X) (hψ_nn : ∀ x ∈ X, 0 ≤ ψ x)
    (hψ_zero : ∀ x ∈ X, ψ x = 0 ↔ x ∈ W) {c : ℝ}
    (heb : ∀ x ∈ X, Metric.infDist x W ≤ c * ψ x) {α_pen : ℝ} (hα : c * (L : ℝ) < α_pen) :
    argminOn X (fun x ↦ θ x + α_pen * ψ x) = argminOn W θ := by
  ext x; simp only [mem_argminOn_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hxX, hmin⟩
    have hxW : x ∈ W := by_contra fun hxW ↦ by
      obtain ⟨w, hwW, hlt⟩ :=
        exists_feasible_strict_lt_of_infDist_le hWX hW hLip hψ_nn hψ_zero heb hα hxX hxW
      exact not_lt_of_ge (hmin w (hWX hwW)) hlt
    exact ⟨hxW, fun w hwW ↦ by
      simpa [(hψ_zero x hxX).mpr hxW, (hψ_zero w (hWX hwW)).mpr hwW] using hmin w (hWX hwW)⟩
  · rintro ⟨hxW, hmin⟩
    have hxX : x ∈ X := hWX hxW
    have hψx : ψ x = 0 := (hψ_zero x hxX).mpr hxW
    refine ⟨hxX, fun y hyX ↦ ?_⟩
    by_cases hyW : y ∈ W
    · simpa [hψx, (hψ_zero y hyX).mpr hyW] using hmin y hyW
    · obtain ⟨w, hwW, hlt⟩ :=
        exists_feasible_strict_lt_of_infDist_le hWX hW hLip hψ_nn hψ_zero heb hα hyX hyW
      rw [(hψ_zero w (hWX hwW)).mpr hwW, mul_zero, add_zero] at hlt
      rw [hψx, mul_zero, add_zero]; exact (hmin w hwW).trans hlt.le

/-- Metric error bounds imply `PaperLib.Optimization.IsExactPenaltyEquivalent` with threshold
`α_star := c * (L : ℝ) + 1`. -/
theorem isExactPenaltyEquivalent_of_infDist_le {α : Type*} [PseudoMetricSpace α]
    {X W : Set α} (hWX : W ⊆ X) (hW : W.Nonempty) {θ ψ : α → ℝ} {L : NNReal}
    (hLip : LipschitzOnWith L θ X) (hψ_nn : ∀ x ∈ X, 0 ≤ ψ x)
    (hψ_zero : ∀ x ∈ X, ψ x = 0 ↔ x ∈ W) {c : ℝ} (hc : 0 ≤ c)
    (heb : ∀ x ∈ X, Metric.infDist x W ≤ c * ψ x) :
    IsExactPenaltyEquivalent X W θ ψ :=
  ⟨c * (L : ℝ) + 1, by positivity, fun _ hα ↦
    argminOn_add_mul_eq_of_infDist_le hWX hW hLip hψ_nn hψ_zero heb
      (lt_of_lt_of_le (by linarith) hα)⟩

/-- Infimal-value equality under a metric error bound: for every `α_pen > c * L`,
`sInf ((fun x ↦ θ x + α_pen * ψ x) '' X) = sInf (θ '' W)`. -/
theorem sInf_image_add_mul_eq_of_infDist_le {α : Type*} [PseudoMetricSpace α]
    {X W : Set α} (hWX : W ⊆ X) (hW : W.Nonempty) {θ ψ : α → ℝ} {L : NNReal}
    (hLip : LipschitzOnWith L θ X) (hψ_nn : ∀ x ∈ X, 0 ≤ ψ x)
    (hψ_zero : ∀ x ∈ X, ψ x = 0 ↔ x ∈ W) {c : ℝ}
    (heb : ∀ x ∈ X, Metric.infDist x W ≤ c * ψ x) {α_pen : ℝ} (hα : c * (L : ℝ) < α_pen) :
    sInf ((fun x ↦ θ x + α_pen * ψ x) '' X) = sInf (θ '' W) := by
  let F : α → ℝ := fun x ↦ θ x + α_pen * ψ x
  have hsub : θ '' W ⊆ F '' X := fun _ ⟨w, hwW, h⟩ ↦
    ⟨w, hWX hwW, h ▸ by simp [F, (hψ_zero w (hWX hwW)).mpr hwW]⟩
  have hlower : ∀ m : ℝ, (∀ r ∈ θ '' W, m ≤ r) → ∀ r ∈ F '' X, m ≤ r := by
    rintro m hm _ ⟨x, hxX, rfl⟩
    by_cases hxW : x ∈ W
    · simpa [F, (hψ_zero x hxX).mpr hxW] using hm (θ x) ⟨x, hxW, rfl⟩
    · obtain ⟨w, hwW, hlt⟩ :=
        exists_feasible_strict_lt_of_infDist_le hWX hW hLip hψ_nn hψ_zero heb hα hxX hxW
      rw [(hψ_zero w (hWX hwW)).mpr hwW, mul_zero, add_zero] at hlt
      exact (hm (θ w) ⟨w, hwW, rfl⟩).trans hlt.le
  by_cases hbdd : BddBelow (θ '' W)
  · obtain ⟨m, hm⟩ := hbdd
    exact le_antisymm (csInf_le_csInf ⟨m, hlower m hm⟩ (hW.image θ) hsub)
      (le_csInf (hW.mono hWX |>.image F)
        (hlower (sInf (θ '' W)) fun _ hr ↦ csInf_le ⟨m, hm⟩ hr))
  · rw [Real.sInf_of_not_bddBelow (fun hF ↦ hbdd (hF.mono hsub)), Real.sInf_of_not_bddBelow hbdd]

/-- When `x_star ∈ argminOn W θ` and `α_pen > c * L`, `x_star` minimizes `θ + α_pen * ψ` on `X`
and the optimal value on `X` equals `θ x_star`. -/
theorem mem_argminOn_add_mul_and_sInf_eq_of_mem_argminOn {α : Type*} [PseudoMetricSpace α]
    {X W : Set α} (hWX : W ⊆ X) {θ ψ : α → ℝ} {L : NNReal} (hLip : LipschitzOnWith L θ X)
    (hψ_nn : ∀ x ∈ X, 0 ≤ ψ x) (hψ_zero : ∀ x ∈ X, ψ x = 0 ↔ x ∈ W) {c : ℝ}
    (heb : ∀ x ∈ X, Metric.infDist x W ≤ c * ψ x) {α_pen : ℝ} (hα : c * (L : ℝ) < α_pen)
    {x_star : α} (hx_star : x_star ∈ argminOn W θ) :
    x_star ∈ argminOn X (fun x ↦ θ x + α_pen * ψ x) ∧
      sInf ((fun x ↦ θ x + α_pen * ψ x) '' X) = θ x_star := by
  have hW : W.Nonempty := ⟨x_star, hx_star.1⟩
  have hmem := (argminOn_add_mul_eq_of_infDist_le hWX hW hLip hψ_nn hψ_zero heb hα) ▸ hx_star
  have hsInf_W : sInf (θ '' W) = θ x_star :=
    le_antisymm
      (csInf_le ⟨θ x_star, fun _ ⟨_, hwW, h⟩ ↦ h ▸ hx_star.2 hwW⟩ ⟨x_star, hx_star.1, rfl⟩)
      (le_csInf (hW.image θ) fun _ ⟨_, hwW, h⟩ ↦ h ▸ hx_star.2 hwW)
  exact ⟨hmem, (sInf_image_add_mul_eq_of_infDist_le hWX hW hLip hψ_nn hψ_zero heb hα).trans
    hsInf_W⟩

end GlobalExactPenalty

/-! ### 2. Hölder Error-Bound Calculus and Uniform Exponent Shifting -/

section HolderErrorBounds

/-- A Hölder (fractional-power) error bound on `(X, W)` with residual `r`, constant `τ > 0`, and
exponent `γ > 0`: `Metric.infDist x W ≤ τ * r x ^ γ` for all `x ∈ X`. -/
@[expose]
def HasHolderErrorBoundOn {α : Type*} [PseudoMetricSpace α] (X W : Set α) (r : α → ℝ)
    (τ γ : ℝ) : Prop :=
  0 < τ ∧ 0 < γ ∧ ∀ x ∈ X, Metric.infDist x W ≤ τ * r x ^ γ

/-- Definitional unfolding of `PaperLib.Optimization.HasHolderErrorBoundOn`. -/
theorem hasHolderErrorBoundOn_def {α : Type*} [PseudoMetricSpace α] (X W : Set α) (r : α → ℝ)
    (τ γ : ℝ) :
    HasHolderErrorBoundOn X W r τ γ =
      (0 < τ ∧ 0 < γ ∧ ∀ x ∈ X, Metric.infDist x W ≤ τ * r x ^ γ) := rfl

@[grind =]
theorem hasHolderErrorBoundOn_iff {α : Type*} [PseudoMetricSpace α] (X W : Set α) (r : α → ℝ)
    (τ γ : ℝ) :
    HasHolderErrorBoundOn X W r τ γ ↔
      0 < τ ∧ 0 < γ ∧ ∀ x ∈ X, Metric.infDist x W ≤ τ * r x ^ γ := Iff.rfl

theorem HasHolderErrorBoundOn.pos_const {α : Type*} [PseudoMetricSpace α] {X W : Set α}
    {r : α → ℝ} {τ γ : ℝ} (h : HasHolderErrorBoundOn X W r τ γ) : 0 < τ := h.1

theorem HasHolderErrorBoundOn.pos_exp {α : Type*} [PseudoMetricSpace α] {X W : Set α}
    {r : α → ℝ} {τ γ : ℝ} (h : HasHolderErrorBoundOn X W r τ γ) : 0 < γ := h.2.1

theorem HasHolderErrorBoundOn.infDist_le {α : Type*} [PseudoMetricSpace α] {X W : Set α}
    {r : α → ℝ} {τ γ : ℝ} (h : HasHolderErrorBoundOn X W r τ γ) {x : α} (hx : x ∈ X) :
    Metric.infDist x W ≤ τ * r x ^ γ := h.2.2 x hx

theorem HasHolderErrorBoundOn.mono_set {α : Type*} [PseudoMetricSpace α] {X X' W : Set α}
    {r : α → ℝ} {τ γ : ℝ} (hsub : X' ⊆ X) (h : HasHolderErrorBoundOn X W r τ γ) :
    HasHolderErrorBoundOn X' W r τ γ := ⟨h.1, h.2.1, fun x hx ↦ h.2.2 x (hsub hx)⟩

theorem HasHolderErrorBoundOn.mono_const {α : Type*} [PseudoMetricSpace α] {X W : Set α}
    {r : α → ℝ} {τ τ' γ : ℝ} (hr : ∀ x ∈ X, 0 ≤ r x) (hτ : τ ≤ τ')
    (h : HasHolderErrorBoundOn X W r τ γ) :
    HasHolderErrorBoundOn X W r τ' γ :=
  ⟨lt_of_lt_of_le h.1 hτ, h.2.1, fun x hx ↦
    (h.2.2 x hx).trans (mul_le_mul_of_nonneg_right hτ (Real.rpow_nonneg (hr x hx) γ))⟩

/-- Any Hölder error bound on `(X, W)` implies exact penalty equivalence for `x ↦ r x ^ γ`. -/
theorem isExactPenaltyEquivalent_rpow_of_hasHolderErrorBoundOn {α : Type*} [PseudoMetricSpace α]
    {X W : Set α} (hWX : W ⊆ X) (hW : W.Nonempty) {θ r : α → ℝ} {L : NNReal}
    (hLip : LipschitzOnWith L θ X) (hr_nn : ∀ x ∈ X, 0 ≤ r x)
    (hr_zero : ∀ x ∈ X, r x = 0 ↔ x ∈ W) {τ γ : ℝ}
    (heb : HasHolderErrorBoundOn X W r τ γ) :
    IsExactPenaltyEquivalent X W θ (fun x ↦ r x ^ γ) :=
  isExactPenaltyEquivalent_of_infDist_le hWX hW hLip
    (fun x hx ↦ Real.rpow_nonneg (hr_nn x hx) γ)
    (fun x hx ↦ by rw [Real.rpow_eq_zero (hr_nn x hx) heb.pos_exp.ne', hr_zero x hx])
    heb.pos_const.le heb.2.2

/-- Exponent-shifting inequality: on a bounded range `0 ≤ d ≤ D`, `ρ * d ≤ r ^ (1 / N_star)`
transfers uniformly to `min ρ (D + 1)⁻¹ * d ≤ r ^ (1 / N)` for all `N ≥ N_star`. -/
theorem mul_le_rpow_inv_nat_of_le {ρ D r d : ℝ} {N_star N : ℕ}
    (hρ : 0 < ρ) (hD : 0 ≤ D) (hN_star : 1 ≤ N_star) (hN : N_star ≤ N)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hdD : d ≤ D) (hbound : ρ * d ≤ r ^ (1 / (N_star : ℝ))) :
    min ρ (D + 1)⁻¹ * d ≤ r ^ (1 / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le hN_star hN)
  have hNs_pos : (0 : ℝ) < N_star := Nat.cast_pos.mpr hN_star
  rcases le_or_gt r 1 with hr1 | hr1
  · rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [Real.zero_rpow (one_div_pos.mpr hNs_pos).ne'] at hbound
      rw [Real.zero_rpow (one_div_pos.mpr hN_pos).ne']
      simp [le_antisymm (nonpos_of_mul_nonpos_right hbound hρ) hd]
    · have hrpow_le : r ^ (1 / (N_star : ℝ)) ≤ r ^ (1 / (N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hr_pos hr1
          (one_div_le_one_div_of_le hNs_pos (Nat.cast_le.mpr hN))
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hd).trans (hbound.trans hrpow_le)
  · have hD1_pos : 0 < D + 1 := add_pos_of_nonneg_of_pos hD zero_lt_one
    have hmul_le : min ρ (D + 1)⁻¹ * d ≤ 1 := calc
      min ρ (D + 1)⁻¹ * d ≤ (D + 1)⁻¹ * d := mul_le_mul_of_nonneg_right (min_le_right _ _) hd
      _ ≤ (D + 1)⁻¹ * (D + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hD1_pos.le)
      _ = 1 := inv_mul_cancel₀ hD1_pos.ne'
    exact hmul_le.trans (Real.one_le_rpow hr1.le (one_div_nonneg.mpr hN_pos.le))

/-- Power-to-root bridge: `ρ * d ^ N_star ≤ r` implies `ρ ^ (1 / N_star) * d ≤ r ^ (1 / N_star)`. -/
theorem rpow_inv_nat_error_bound_of_pow_le {ρ d r : ℝ} {N_star : ℕ}
    (hρ : 0 < ρ) (hN_star : 1 ≤ N_star) (hd : 0 ≤ d)
    (hbound : ρ * d ^ N_star ≤ r) :
    ρ ^ (1 / (N_star : ℝ)) * d ≤ r ^ (1 / (N_star : ℝ)) := by
  have hNs_pos : (0 : ℝ) < N_star := Nat.cast_pos.mpr hN_star
  have hpow_rpow : (d ^ N_star) ^ (1 / (N_star : ℝ)) = d := by
    rw [← Real.rpow_natCast d N_star, ← Real.rpow_mul hd,
      mul_one_div_cancel hNs_pos.ne', Real.rpow_one]
  calc ρ ^ (1 / (N_star : ℝ)) * d
      = ρ ^ (1 / (N_star : ℝ)) * (d ^ N_star) ^ (1 / (N_star : ℝ)) := by rw [hpow_rpow]
    _ = (ρ * d ^ N_star) ^ (1 / (N_star : ℝ)) := (Real.mul_rpow hρ.le (pow_nonneg hd N_star)).symm
    _ ≤ r ^ (1 / (N_star : ℝ)) :=
        Real.rpow_le_rpow (mul_nonneg hρ.le (pow_nonneg hd N_star)) hbound
          (one_div_pos.mpr hNs_pos).le

/-- **Uniform exact penalization across fractional powers**: on a bounded domain `X`, a fractional
error bound `ρ * Metric.infDist x W ≤ r x ^ (1 / N_star)` yields a single penalty threshold
`α_star > 0` valid simultaneously for every `α_pen ≥ α_star` and every `N ≥ N_star`. -/
theorem exists_uniform_exact_penalty_rpow_of_error_bound {α : Type*} [PseudoMetricSpace α]
    {X W : Set α} (hX : Bornology.IsBounded X) (hWX : W ⊆ X) (hW : W.Nonempty)
    {θ r : α → ℝ} {L : NNReal} (hLip : LipschitzOnWith L θ X) (hr_nn : ∀ x ∈ X, 0 ≤ r x)
    (hr_zero : ∀ x ∈ X, r x = 0 ↔ x ∈ W) {ρ : ℝ} (hρ : 0 < ρ) {N_star : ℕ}
    (hN_star : 1 ≤ N_star) (heb : ∀ x ∈ X, ρ * Metric.infDist x W ≤ r x ^ (1 / (N_star : ℝ))) :
    ∃ α_star > 0, ∀ α_pen ≥ α_star, ∀ N ≥ N_star,
      argminOn X (fun x ↦ θ x + α_pen * r x ^ (1 / (N : ℝ))) = argminOn W θ := by
  obtain ⟨w₀, hw₀W⟩ := hW
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hX
  let ρ' : ℝ := min ρ (max C 0 + 1)⁻¹
  have hρ'_pos : 0 < ρ' := lt_min hρ (inv_pos.mpr (by linarith [le_max_right C 0]))
  let c : ℝ := ρ'⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hρ'_pos
  refine ⟨c * (L : ℝ) + 1, by positivity, fun α_pen hα N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (le_trans hN_star hN)
  have hebN : ∀ x ∈ X, Metric.infDist x W ≤ c * r x ^ (1 / (N : ℝ)) := fun x hx ↦ by
    have hdD : Metric.infDist x W ≤ max C 0 :=
      (Metric.infDist_le_dist_of_mem hw₀W).trans ((hC hx (hWX hw₀W)).trans (le_max_left C 0))
    have hmul := mul_le_rpow_inv_nat_of_le hρ (le_max_right C 0) hN_star hN (hr_nn x hx)
      Metric.infDist_nonneg hdD (heb x hx)
    calc Metric.infDist x W = c * (ρ' * Metric.infDist x W) := by
          dsimp [c]; rw [inv_mul_cancel_left₀ hρ'_pos.ne']
      _ ≤ c * r x ^ (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hmul hc_pos.le
  refine argminOn_add_mul_eq_of_infDist_le hWX ⟨w₀, hw₀W⟩ hLip
    (fun x hx ↦ Real.rpow_nonneg (hr_nn x hx) _)
    (fun x hx ↦ by rw [Real.rpow_eq_zero (hr_nn x hx) (one_div_pos.mpr hN_pos).ne', hr_zero x hx])
    hebN (lt_of_lt_of_le (by linarith) hα)

/-- Uniform exact penalization across fractional powers starting from a polynomial-order error
bound `ρ * (Metric.infDist x W) ^ N_star ≤ r x`. -/
theorem exists_uniform_exact_penalty_rpow_of_pow_le {α : Type*} [PseudoMetricSpace α]
    {X W : Set α} (hX : Bornology.IsBounded X) (hWX : W ⊆ X) (hW : W.Nonempty)
    {θ r : α → ℝ} {L : NNReal} (hLip : LipschitzOnWith L θ X) (hr_nn : ∀ x ∈ X, 0 ≤ r x)
    (hr_zero : ∀ x ∈ X, r x = 0 ↔ x ∈ W) {ρ : ℝ} (hρ : 0 < ρ) {N_star : ℕ}
    (hN_star : 1 ≤ N_star) (heb : ∀ x ∈ X, ρ * (Metric.infDist x W) ^ N_star ≤ r x) :
    ∃ α_star > 0, ∀ α_pen ≥ α_star, ∀ N ≥ N_star,
      argminOn X (fun x ↦ θ x + α_pen * r x ^ (1 / (N : ℝ))) = argminOn W θ :=
  exists_uniform_exact_penalty_rpow_of_error_bound hX hWX hW hLip hr_nn hr_zero
    (Real.rpow_pos_of_pos hρ _) hN_star fun x hx ↦
    rpow_inv_nat_error_bound_of_pow_le hρ hN_star Metric.infDist_nonneg (heb x hx)

/-- Local unit-weight absorption: for `0 < α_star`, `1 ≤ N_star`, `2 * N_star ≤ N`, and
`0 ≤ u ≤ min 1 ((max α_star 1) ^ (-(2 * (N_star : ℝ))))`, we have
`α_star * u ^ (1 / (N_star : ℝ)) ≤ u ^ (1 / (N : ℝ))`. -/
theorem mul_rpow_inv_nat_le_of_two_mul_le {α_star u : ℝ} {N_star N : ℕ}
    (hα : 0 < α_star) (hN_star : 1 ≤ N_star) (hN : 2 * N_star ≤ N) (hu0 : 0 ≤ u)
    (hu : u ≤ min 1 ((max α_star 1) ^ (-(2 * (N_star : ℝ))))) :
    α_star * u ^ (1 / (N_star : ℝ)) ≤ u ^ (1 / (N : ℝ)) := by
  have hNs_pos : (0 : ℝ) < N_star := Nat.cast_pos.mpr hN_star
  have h2Ns_pos : (0 : ℝ) < 2 * (N_star : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hN)
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · rw [Real.zero_rpow (one_div_pos.mpr hNs_pos).ne',
      Real.zero_rpow (one_div_pos.mpr hN_pos).ne', mul_zero]
  · let M : ℝ := max α_star 1
    have hM_pos : 0 < M := lt_of_lt_of_le hα (le_max_left _ _)
    have hu_half_le : u ^ (1 / (2 * (N_star : ℝ))) ≤ u ^ (1 / (N : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hu_pos (hu.trans (min_le_left _ _))
        (one_div_le_one_div_of_le h2Ns_pos (by exact_mod_cast hN))
    have hu_rpow_M : u ^ (1 / (2 * (N_star : ℝ))) ≤ M⁻¹ := by
      have h1 := Real.rpow_le_rpow hu_pos.le (hu.trans (min_le_right _ _))
        (one_div_pos.mpr h2Ns_pos).le
      rwa [← Real.rpow_mul hM_pos.le, neg_mul, mul_one_div_cancel h2Ns_pos.ne',
        Real.rpow_neg_one] at h1
    have hα_half_le : α_star * u ^ (1 / (2 * (N_star : ℝ))) ≤ 1 :=
      (mul_le_mul (le_max_left _ _) hu_rpow_M (Real.rpow_nonneg hu_pos.le _) hM_pos.le).trans_eq
        (mul_inv_cancel₀ hM_pos.ne')
    have hsplit : (1 : ℝ) / (N_star : ℝ) = 1 / (2 * (N_star : ℝ)) + 1 / (2 * (N_star : ℝ)) := by
      field_simp [hNs_pos.ne']; ring
    calc α_star * u ^ (1 / (N_star : ℝ))
        = (α_star * u ^ (1 / (2 * (N_star : ℝ)))) * u ^ (1 / (2 * (N_star : ℝ))) := by
          rw [hsplit, Real.rpow_add hu_pos, mul_assoc]
      _ ≤ 1 * u ^ (1 / (2 * (N_star : ℝ))) :=
          mul_le_mul_of_nonneg_right hα_half_le (Real.rpow_nonneg hu_pos.le _)
      _ ≤ u ^ (1 / (N : ℝ)) := (one_mul _).trans_le hu_half_le

end HolderErrorBounds

/-! ### 3. Local Minimizer Recovery, Local Equivalence, and Infeasible Local Minima -/

section LocalRecovery

private lemma exists_mem_ball_feasible_theta_sub_le {α : Type*} [PseudoMetricSpace α]
    {W S : Set α} {θ : α → ℝ} {L : NNReal} (hLip : LipschitzOnWith L θ S)
    {y x : α} (hyW : y ∈ W) (hxS : x ∈ S) {ε r_val ρ η : ℝ} (hε : dist x y < ε)
    (hball_S : W ∩ Metric.ball y (2 * ε) ⊆ S) (hρ : 0 < ρ) (hη : 0 < η)
    (hinf : ρ * Metric.infDist x W ≤ r_val) :
    ∃ w ∈ W ∩ Metric.ball y (2 * ε), θ w - θ x ≤ (L : ℝ) * ρ⁻¹ * r_val + η := by
  have hinf_lt : Metric.infDist x W < ε := (Metric.infDist_le_dist_of_mem hyW).trans_lt hε
  have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  let step : ℝ := min (ε - Metric.infDist x W) (η / ((L : ℝ) + 1))
  have hstep_pos : 0 < step := lt_min (sub_pos.mpr hinf_lt) (by positivity)
  obtain ⟨w, hwW, hdist_xw⟩ := (Metric.infDist_lt_iff ⟨y, hyW⟩).mp (lt_add_of_pos_right _ hstep_pos)
  have hdist_xw_lt : dist x w < ε := by
    linarith [min_le_left (ε - Metric.infDist x W) (η / ((L : ℝ) + 1))]
  have hdist_wy : dist w y < 2 * ε := by
    have h1 := dist_triangle w x y; rw [dist_comm w x] at h1; linarith
  have hw_ball : w ∈ W ∩ Metric.ball y (2 * ε) := ⟨hwW, Metric.mem_ball.mpr hdist_wy⟩
  have hθ_wx : θ w - θ x ≤ (L : ℝ) * dist x w := by
    have h2 : |θ w - θ x| ≤ (L : ℝ) * dist w x := by
      simpa [Real.dist_eq] using hLip.dist_le_mul w (hball_S hw_ball) x hxS
    rw [dist_comm] at h2; exact (le_abs_self _).trans h2
  have hinf_le : Metric.infDist x W ≤ ρ⁻¹ * r_val := (le_inv_mul_iff₀ hρ).mpr (by linarith)
  have hL_step : (L : ℝ) * step ≤ η :=
    ((mul_le_mul_of_nonneg_right (by linarith) hstep_pos.le).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hL1_pos.le)).trans_eq
      (by field_simp [hL1_pos.ne'])
  have hL_dist : (L : ℝ) * dist x w ≤ (L : ℝ) * (Metric.infDist x W + step) :=
    mul_le_mul_of_nonneg_left hdist_xw.le L.coe_nonneg
  have hL_inf : (L : ℝ) * Metric.infDist x W ≤ (L : ℝ) * (ρ⁻¹ * r_val) :=
    mul_le_mul_of_nonneg_left hinf_le L.coe_nonneg
  exact ⟨w, hw_ball, by linarith [show (L : ℝ) * (ρ⁻¹ * r_val) = (L : ℝ) * ρ⁻¹ * r_val by ring]⟩

/-- Feasible local minimizer recovery: if `x_star ∈ W`, `W ⊆ X`, `r` vanishes on `W`, and `0 < γ`,
any local minimizer of `θ + α_pen * r ^ γ` on `X` at `x_star` is a local minimizer of `θ` on `W`
at `x_star`. -/
theorem isLocalMinOn_of_penalized_rpow {α : Type*} [TopologicalSpace α]
    {X W : Set α} (hWX : W ⊆ X) {x_star : α} (hx_star : x_star ∈ W) {θ r : α → ℝ}
    (hr_W : ∀ x ∈ W, r x = 0) (α_pen : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hmin : IsLocalMinOn (fun x ↦ θ x + α_pen * r x ^ γ) X x_star) :
    IsLocalMinOn θ W x_star := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
  filter_upwards [hmin] with x hx hxW
  simpa [hr_W x hxW, hr_W x_star hx_star, Real.zero_rpow hγ.ne'] using hx (hWX hxW)

/-- Feasible strict local minimizer recovery: if `x_star ∈ W`, `W ⊆ X`, `r` vanishes on `W`, and
`0 < γ`, any strict local minimizer of `θ + α_pen * r ^ γ` on `X` at `x_star` is a strict local
minimizer of `θ` on `W` at `x_star`. -/
theorem isStrictLocalMinOn_of_penalized_rpow {α : Type*} [TopologicalSpace α]
    {X W : Set α} (hWX : W ⊆ X) {x_star : α} (hx_star : x_star ∈ W) {θ r : α → ℝ}
    (hr_W : ∀ x ∈ W, r x = 0) (α_pen : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hmin : IsStrictLocalMinOn (fun x ↦ θ x + α_pen * r x ^ γ) X x_star) :
    IsStrictLocalMinOn θ W x_star := by
  refine ⟨hx_star, ?_⟩
  filter_upwards [hmin.2] with y hy hyW hyne
  simpa [hr_W y hyW, hr_W x_star hx_star, Real.zero_rpow hγ.ne'] using hy (hWX hyW) hyne

/-- **Local unit-weight equivalence for fractional penalties**: under local Lipschitz regularity of
`θ`, continuity of `r` within `X` at `x_star`, and a local fractional error bound
`ρ * Metric.infDist x W ≤ r x ^ (1 / N_star)`, `IsLocalMinOn θ W x_star` is equivalent to
`∃ N₀ ≥ (1 : ℕ), ∀ N ≥ N₀, IsLocalMinOn (fun x ↦ θ x + r x ^ (1 / (N : ℝ))) X x_star`. -/
theorem isLocalMinOn_rpow_penalty_iff_of_local_error_bound {α : Type*} [PseudoMetricSpace α]
    {X W : Set α} (hWX : W ⊆ X) {x_star : α} (hx_star : x_star ∈ W) {θ r : α → ℝ}
    (hr_cont : ContinuousWithinAt r X x_star) (hr_nn : ∀ x ∈ X, 0 ≤ r x)
    (hr_zero : ∀ x ∈ X, r x = 0 ↔ x ∈ W) {U : Set α} (hU : U ∈ 𝓝 x_star) {L : NNReal}
    (hLip : LipschitzOnWith L θ (X ∩ U)) {ρ : ℝ} (hρ : 0 < ρ) {N_star : ℕ}
    (hN_star : 1 ≤ N_star) (heb : ∀ x ∈ X ∩ U, ρ * Metric.infDist x W ≤ r x ^ (1 / (N_star : ℝ))) :
    IsLocalMinOn θ W x_star ↔
      ∃ N₀ ≥ (1 : ℕ), ∀ N ≥ N₀,
        IsLocalMinOn (fun x ↦ θ x + r x ^ (1 / (N : ℝ))) X x_star := by
  constructor
  · intro hmin
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
    obtain ⟨V, hV_nhds, hV_min⟩ := eventually_iff_exists_mem.mp hmin
    obtain ⟨δ, hδ_pos, hball_UV⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU hV_nhds)
    let α_star : ℝ := ρ⁻¹ * (L : ℝ) + 1
    have hα_pos : 0 < α_star := by positivity
    let η : ℝ := min 1 ((max α_star 1) ^ (-(2 * (N_star : ℝ))))
    have hη_pos : 0 < η := lt_min zero_lt_one (Real.rpow_pos_of_pos
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _)
    have hr_x0 : r x_star = 0 := (hr_zero x_star (hWX hx_star)).mpr hx_star
    have hr_ev : ∀ᶠ x in 𝓝[X] x_star, r x ≤ η := by
      have htend : Tendsto r (𝓝[X] x_star) (𝓝 (r x_star)) := hr_cont
      rw [hr_x0] at htend; exact htend.eventually (Iic_mem_nhds hη_pos)
    obtain ⟨S, hS_nhds, hS_le⟩ := eventually_iff_exists_mem.mp (eventually_nhdsWithin_iff.mp hr_ev)
    have h2N : 1 ≤ 2 * N_star := Nat.le_trans hN_star (Nat.le_mul_of_pos_left N_star (by decide))
    refine ⟨2 * N_star, h2N, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le h2N hN)
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, eventually_iff_exists_mem]
    refine ⟨Metric.ball x_star (δ / 3) ∩ S,
      Filter.inter_mem (Metric.ball_mem_nhds x_star (by positivity)) hS_nhds,
      fun x ⟨hx_ball, hxS⟩ hxX ↦ ?_⟩
    change θ x_star + r x_star ^ (1 / (N : ℝ)) ≤ θ x + r x ^ (1 / (N : ℝ))
    rw [hr_x0, Real.zero_rpow (one_div_pos.mpr hN_pos).ne', add_zero]
    by_cases hxW : x ∈ W
    · have hθ_le := hV_min x (hball_UV (Metric.ball_subset_ball (by linarith) hx_ball)).2 hxW
      rw [(hr_zero x hxX).mpr hxW, Real.zero_rpow (one_div_pos.mpr hN_pos).ne', add_zero]
      exact hθ_le
    · have hrx_pos : 0 < r x :=
        lt_of_le_of_ne (hr_nn x hxX) (Ne.symm ((hr_zero x hxX).not.mpr hxW))
      have hrx_rpow_pos : 0 < r x ^ (1 / (N_star : ℝ)) := Real.rpow_pos_of_pos hrx_pos _
      have hxU : x ∈ U := (hball_UV (Metric.ball_subset_ball (by linarith) hx_ball)).1
      have hball_S : W ∩ Metric.ball x_star (2 * (δ / 3)) ⊆ X ∩ U := fun w ⟨hwW, hw_ball⟩ ↦
        ⟨hWX hwW, (hball_UV (Metric.ball_subset_ball (by linarith) hw_ball)).1⟩
      obtain ⟨w, ⟨hwW, hw_ball⟩, hθ_wx⟩ := exists_mem_ball_feasible_theta_sub_le hLip hx_star
        ⟨hxX, hxU⟩ (Metric.mem_ball.mp hx_ball) hball_S hρ hrx_rpow_pos (heb x ⟨hxX, hxU⟩)
      have hθ_x0_w : θ x_star ≤ θ w :=
        hV_min w (hball_UV (Metric.ball_subset_ball (by linarith) hw_ball)).2 hwW
      have habs := mul_rpow_inv_nat_le_of_two_mul_le hα_pos hN_star hN (hr_nn x hxX)
        (hS_le x hxS hxX)
      dsimp [α_star] at habs; linarith
  · rintro ⟨N₀, hN₀, hmin⟩
    have hr_W : ∀ x ∈ W, r x = 0 := fun x hxW ↦ (hr_zero x (hWX hxW)).mpr hxW
    have hfun : (fun x ↦ θ x + (1 : ℝ) * r x ^ (1 / (N₀ : ℝ))) =
        fun x ↦ θ x + r x ^ (1 / (N₀ : ℝ)) := funext fun x ↦ by rw [one_mul]
    exact isLocalMinOn_of_penalized_rpow hWX hx_star hr_W 1
      (one_div_pos.mpr (Nat.cast_pos.mpr hN₀)) (hfun ▸ hmin N₀ le_rfl)

/-- Variant of `PaperLib.Optimization.isLocalMinOn_rpow_penalty_iff_of_local_error_bound` when the
local error bound is stated relative to `W ∩ Metric.closedBall x_star ε`. -/
theorem isLocalMinOn_rpow_penalty_iff_of_local_error_bound_inter
    {α : Type*} [PseudoMetricSpace α]
    {X W : Set α} (hWX : W ⊆ X) {x_star : α} (hx_star : x_star ∈ W) {θ r : α → ℝ}
    (hr_cont : ContinuousWithinAt r X x_star) (hr_nn : ∀ x ∈ X, 0 ≤ r x)
    (hr_zero : ∀ x ∈ X, r x = 0 ↔ x ∈ W) {U : Set α} (hU : U ∈ 𝓝 x_star) {L : NNReal}
    (hLip : LipschitzOnWith L θ (X ∩ U)) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) {N_star : ℕ}
    (hN_star : 1 ≤ N_star)
    (heb : ∀ x ∈ X ∩ U,
      ρ * Metric.infDist x (W ∩ Metric.closedBall x_star ε) ≤ r x ^ (1 / (N_star : ℝ))) :
    IsLocalMinOn θ W x_star ↔
      ∃ N₀ ≥ (1 : ℕ), ∀ N ≥ N₀,
        IsLocalMinOn (fun x ↦ θ x + r x ^ (1 / (N : ℝ))) X x_star :=
  isLocalMinOn_rpow_penalty_iff_of_local_error_bound hWX hx_star hr_cont hr_nn hr_zero hU hLip
    hρ hN_star fun x hx ↦
    (mul_le_mul_of_nonneg_left (Metric.infDist_le_infDist_of_subset Set.inter_subset_left
      ⟨x_star, hx_star, Metric.mem_closedBall_self hε.le⟩) hρ.le).trans (heb x hx)

/-- Recovery of isolated local minimizers under a local Hölder error bound above the Lipschitz
threshold: if `x_star ∈ W` is an isolated local minimizer of `θ + α_pen * r ^ γ` on `X`, and on
`U ∈ 𝓝 x_star`, `θ` is `L`-Lipschitz on `X ∩ U` and `ρ * Metric.infDist x W ≤ r x ^ γ` with
`L < α_pen * ρ`, then `x_star` is an isolated local minimizer of `θ` on `W`. -/
theorem isIsolatedLocalMinOn_of_penalized_rpow {α : Type*} [PseudoMetricSpace α]
    {X W : Set α} (hWX : W ⊆ X) {x_star : α} (hx_star : x_star ∈ W) {θ r : α → ℝ}
    (hr_nn : ∀ x ∈ X, 0 ≤ r x) (hr_zero : ∀ x ∈ X, r x = 0 ↔ x ∈ W)
    {U : Set α} (hU : U ∈ 𝓝 x_star) {L : NNReal} (hLip : LipschitzOnWith L θ (X ∩ U))
    {ρ α_pen γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) (hα : (L : ℝ) < α_pen * ρ)
    (heb : ∀ x ∈ X ∩ U, ρ * Metric.infDist x W ≤ r x ^ γ)
    (hiso : IsIsolatedLocalMinOn (fun x ↦ θ x + α_pen * r x ^ γ) X x_star) :
    IsIsolatedLocalMinOn θ W x_star := by
  have hr_W : ∀ x ∈ W, r x = 0 := fun x hxW ↦ (hr_zero x (hWX hxW)).mpr hxW
  refine ⟨hx_star, isLocalMinOn_of_penalized_rpow hWX hx_star hr_W α_pen hγ hiso.isLocalMinOn, ?_⟩
  obtain ⟨V₀, hV₀_nhds, hV₀_iso⟩ := eventually_iff_exists_mem.mp hiso.2.2
  obtain ⟨δ, hδ_pos, hball_UV⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU hV₀_nhds)
  refine eventually_iff_exists_mem.mpr ⟨Metric.ball x_star (δ / 2),
    Metric.ball_mem_nhds x_star (half_pos hδ_pos), fun y hy_ball hyW hy_min ↦ ?_⟩
  have hy_min_F : IsLocalMinOn (fun x ↦ θ x + α_pen * r x ^ γ) X y := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hy_min ⊢
    obtain ⟨V₁, hV₁_nhds, hV₁_min⟩ := eventually_iff_exists_mem.mp hy_min
    obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := Metric.mem_nhds_iff.mp hV₁_nhds
    let ε : ℝ := min (ε₁ / 3) (δ / 6)
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    refine eventually_iff_exists_mem.mpr ⟨Metric.ball y ε, Metric.ball_mem_nhds y hε_pos,
      fun x hx_ball hxX ↦ ?_⟩
    change θ y + α_pen * r y ^ γ ≤ θ x + α_pen * r x ^ γ
    rw [hr_W y hyW, Real.zero_rpow hγ.ne', mul_zero, add_zero]
    by_cases hxW : x ∈ W
    · have hθ_le := hV₁_min x (hε₁_sub (Metric.ball_subset_ball
        (by linarith [min_le_left (ε₁ / 3) (δ / 6)]) hx_ball)) hxW
      rw [hr_W x hxW, Real.zero_rpow hγ.ne', mul_zero, add_zero]; exact hθ_le
    · have hrx_pos : 0 < r x :=
        lt_of_le_of_ne (hr_nn x hxX) (Ne.symm ((hr_zero x hxX).not.mpr hxW))
      have hrxγ_pos : 0 < r x ^ γ := Real.rpow_pos_of_pos hrx_pos γ
      have hdy : dist y x_star < δ / 2 := Metric.mem_ball.mp hy_ball
      have hε_le : ε ≤ δ / 6 := min_le_right _ _
      have hxU : x ∈ U := (hball_UV (Metric.mem_ball.mpr (by
        linarith [dist_triangle x y x_star, Metric.mem_ball.mp hx_ball]))).1
      have hball_S : W ∩ Metric.ball y (2 * ε) ⊆ X ∩ U := fun w ⟨hwW, hw_ball⟩ ↦
        ⟨hWX hwW, (hball_UV (Metric.mem_ball.mpr (by
          linarith [dist_triangle w y x_star, Metric.mem_ball.mp hw_ball]))).1⟩
      let δ_pen : ℝ := α_pen - (L : ℝ) * ρ⁻¹
      have hδ_pen_pos : 0 < δ_pen := by dsimp [δ_pen]; linarith [(mul_inv_lt_iff₀ hρ).mpr hα]
      obtain ⟨w, ⟨hwW, hw_ball⟩, hθ_wx⟩ := exists_mem_ball_feasible_theta_sub_le hLip hyW
        ⟨hxX, hxU⟩ (Metric.mem_ball.mp hx_ball) hball_S hρ
        (by positivity : 0 < (δ_pen / 2) * r x ^ γ) (heb x ⟨hxX, hxU⟩)
      have hθ_yw : θ y ≤ θ w := hV₁_min w (hε₁_sub (Metric.ball_subset_ball
        (by linarith [min_le_left (ε₁ / 3) (δ / 6)]) hw_ball)) hwW
      nlinarith [hδ_pen_pos, hrxγ_pos, show (L : ℝ) * ρ⁻¹ + δ_pen = α_pen by dsimp [δ_pen]; ring]
  exact hV₀_iso y (hball_UV (Metric.ball_subset_ball (by linarith) hy_ball)).2 (hWX hyW) hy_min_F

/-- Sharpness witness for isolated local minimizer recovery: without `L < α_pen * ρ`, `0` can be
an isolated local minimizer of `θ + α_pen * r ^ 1` on `ℝ` without being an isolated local
minimizer of `θ` on `W`. -/
theorem not_isIsolatedLocalMinOn_of_penalized_without_error_bound :
    ∃ (W : Set ℝ) (θ r : ℝ → ℝ),
      (0 : ℝ) ∈ W ∧ (∀ x, 0 ≤ r x) ∧ (∀ x, r x = 0 ↔ x ∈ W) ∧
      IsIsolatedLocalMinOn (fun x ↦ θ x + (1 / 2 : ℝ) * r x ^ (1 : ℝ)) Set.univ 0 ∧
      ¬ IsIsolatedLocalMinOn θ W 0 := by
  let s : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let W : Set ℝ := insert 0 (Set.range s)
  let θ : ℝ → ℝ := fun x ↦ |x|
  let rfn : ℝ → ℝ := fun x ↦ Metric.infDist x W
  have hW_closed : IsClosed W := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hxW
    rcases lt_or_gt_of_ne (fun h0 : x = 0 ↦ hxW (by rw [h0]; exact Set.mem_insert 0 _)) with
        hxneg | hxpos
    · refine mem_nhds_iff.mpr ⟨Metric.ball x (-x), fun y hy hyW ↦ ?_,
        Metric.isOpen_ball, Metric.mem_ball_self (neg_pos.mpr hxneg)⟩
      have hylt : y < 0 := by linarith [(abs_sub_lt_iff.mp (Metric.mem_ball.mp hy)).1]
      rcases hyW with rfl | ⟨n, rfl⟩
      · exact lt_irrefl 0 hylt
      · exact not_lt_of_ge (one_div_nonneg.mpr (Nat.cast_add_one_pos n).le) hylt
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hxpos
      let Fset : Set ℝ := insert 0 (Finset.image s (Finset.range (N + 1)) : Set ℝ)
      have hF_sub : Fset ⊆ W := by
        rintro y (rfl | hy)
        · exact Set.mem_insert 0 _
        · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          exact Set.mem_insert_of_mem 0 ⟨n, rfl⟩
      refine mem_nhds_iff.mpr ⟨Metric.ball x (x - s N) ∩ Fsetᶜ, fun y hy hyW ↦ ?_,
        Metric.isOpen_ball.inter ((Finset.finite_toSet _).insert 0).isClosed.isOpen_compl,
        Metric.mem_ball_self (sub_pos.mpr (by simpa [s] using hN)), fun hF ↦ hxW (hF_sub hF)⟩
      rcases hyW with rfl | ⟨n, rfl⟩
      · exact hy.2 (Set.mem_insert 0 _)
      · have hsn : s N < s n := by linarith [(abs_sub_lt_iff.mp (Metric.mem_ball.mp hy.1)).2]
        have hnN : n < N := by
          by_contra hge; push Not at hge
          have hle : s n ≤ s N := one_div_le_one_div_of_le (Nat.cast_add_one_pos N)
            (by exact_mod_cast Nat.succ_le_succ hge)
          linarith
        exact hy.2 (Set.mem_insert_of_mem 0 (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)))
  refine ⟨W, θ, rfn, Set.mem_insert 0 _, fun _ ↦ Metric.infDist_nonneg,
    fun x ↦ (hW_closed.mem_iff_infDist_zero ⟨0, Set.mem_insert 0 _⟩).symm, ?_, ?_⟩
  · refine ⟨Set.mem_univ _, ?_, ?_⟩
    · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
      filter_upwards with x _
      change |0| + (1 / 2 : ℝ) * rfn 0 ^ (1 : ℝ) ≤ |x| + (1 / 2 : ℝ) * rfn x ^ (1 : ℝ)
      dsimp [rfn]; simp only [abs_zero, Real.rpow_one]
      rw [Metric.infDist_zero_of_mem (Set.mem_insert 0 _), mul_zero, add_zero]
      exact add_nonneg (abs_nonneg x) (mul_nonneg (by norm_num) Metric.infDist_nonneg)
    · filter_upwards with y _ hy_min
      by_contra hy0
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, eventually_iff_exists_mem] at hy_min
      obtain ⟨U, hU_nhds, hU_min⟩ := hy_min
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
      let ε : ℝ := min (δ / 2) (|y| / 2)
      have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
      have hdec : ∀ t : ℝ, dist t y = ε → |t| = |y| - ε → False := fun t hdist htabs ↦ by
        have ht_ball : t ∈ Metric.ball y δ := by
          rw [Metric.mem_ball, hdist]; linarith [min_le_left (δ / 2) (|y| / 2)]
        have hle := hU_min t (hball ht_ball) (Set.mem_univ _)
        have hr_le : rfn t ≤ rfn y + ε := by
          have := Metric.infDist_le_infDist_add_dist (x := t) (y := y) (s := W); rwa [hdist] at this
        change |y| + (1 / 2 : ℝ) * rfn y ^ (1 : ℝ) ≤ |t| + (1 / 2 : ℝ) * rfn t ^ (1 : ℝ) at hle
        simp only [Real.rpow_one] at hle; linarith
      rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
      · have hle : ε ≤ (-y) / 2 := (min_le_right _ _).trans_eq (by rw [abs_of_neg hy_neg])
        exact hdec (y + ε) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos])
          (by rw [abs_of_neg (by linarith : y + ε < 0), abs_of_neg hy_neg]; ring)
      · have hle : ε ≤ y / 2 := (min_le_right _ _).trans_eq (by rw [abs_of_pos hy_pos])
        exact hdec (y - ε) (by rw [Real.dist_eq, show y - ε - y = -ε by ring, abs_neg,
          abs_of_pos hε_pos]) (by rw [abs_of_pos (by linarith : 0 < y - ε), abs_of_pos hy_pos])
  · intro hiso
    obtain ⟨U, hU_nhds, hU_iso⟩ := eventually_iff_exists_mem.mp hiso.2.2
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ_pos
    let y : ℝ := s n
    have hyW : y ∈ W := Set.mem_insert_of_mem 0 ⟨n, rfl⟩
    have hy_pos : 0 < y := one_div_pos.mpr (Nat.cast_add_one_pos n)
    have hyU : y ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy_pos]; exact hn)
    have hy_min : IsLocalMinOn θ W y := by
      let ε : ℝ := 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, eventually_iff_exists_mem]
      refine ⟨Metric.ball y ε, Metric.ball_mem_nhds y (by positivity), fun w hw_ball hwW ↦ ?_⟩
      have hdist : |w - y| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hw_ball
      have hw_eq : w = y := by
        rcases hwW with rfl | ⟨m, rfl⟩
        · exfalso
          have h1 : ε < y := by
            dsimp [ε, y, s]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
          rw [zero_sub, abs_neg, abs_of_pos hy_pos] at hdist; linarith
        · rcases lt_trichotomy m n with hmn | rfl | hmn
          · exfalso
            have hm1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hmn
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hmn)
            have hle1 : 1 / (n : ℝ) ≤ s m := one_div_le_one_div_of_le (by positivity) hm1
            have hε_le : ε ≤ 1 / (n : ℝ) - s n := by
              rw [show 1 / (n : ℝ) - s n = 1 / ((n : ℝ) * ((n : ℝ) + 1)) by
                dsimp [s]; field_simp [hn_pos.ne', (Nat.cast_add_one_pos n).ne']; ring]
              exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
            have hdiff_nn : 0 ≤ s m - s n := by linarith [show 0 < ε by positivity]
            rw [show y = s n from rfl, abs_of_nonneg hdiff_nn] at hdist; linarith
          · rfl
          · exfalso
            have hm1 : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by
              exact_mod_cast show n + 2 ≤ m + 1 from Nat.succ_le_succ hmn
            have hle : s m ≤ 1 / ((n : ℝ) + 2) := one_div_le_one_div_of_le (by positivity) hm1
            have hε_eq : s n - 1 / ((n : ℝ) + 2) = ε := by
              dsimp [s, ε]; field_simp [(Nat.cast_add_one_pos n).ne']; ring
            have hdiff_nn : 0 ≤ s n - s m := by linarith [show 0 < ε by positivity]
            rw [show y = s n from rfl, abs_sub_comm, abs_of_nonneg hdiff_nn] at hdist; linarith
      rw [hw_eq]
    exact hy_pos.ne' (hU_iso y hyU hyW hy_min)

/-- **Global exactness with an infeasible isolated local minimizer**: on `X = ℝ` and `W = {0}`,
for `f t = (t - 1) ^ 2` and `r t = min |t| ((t - 1) ^ 2 + 1 / 2)`, every `α_pen > 3` gives global
exact penalization `argminOn Set.univ (fun t ↦ f t + α_pen * r t) = argminOn W f`, while `t = 1`
is an isolated local minimizer of `f + α_pen * r` on `ℝ` with `0 < r 1` and `1 ∉ W`. -/
theorem exists_infeasible_isIsolatedLocalMin_exactPenalty_real :
    ∃ (W : Set ℝ) (f r : ℝ → ℝ),
      (∀ t, 0 ≤ r t) ∧ (∀ t, r t = 0 ↔ t ∈ W) ∧
      ∀ α_pen > (3 : ℝ),
        argminOn Set.univ (fun t ↦ f t + α_pen * r t) = argminOn W f ∧
        IsIsolatedLocalMinOn (fun t ↦ f t + α_pen * r t) Set.univ 1 ∧
        0 < r 1 ∧ (1 : ℝ) ∉ W := by
  let W : Set ℝ := ({0} : Set ℝ)
  let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  let r : ℝ → ℝ := fun t ↦ min |t| ((t - 1) ^ 2 + 1 / 2)
  refine ⟨W, f, r, fun t ↦ le_min (abs_nonneg t) (by positivity), fun t ↦ ?_,
    fun α_pen hα ↦ ?_⟩
  · refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · dsimp [r] at ht
      rcases min_cases |t| ((t - 1) ^ 2 + 1 / 2) with ⟨h, _⟩ | ⟨h, _⟩
      · rwa [h, abs_eq_zero] at ht
      · exfalso; linarith [show 0 < (t - 1) ^ 2 + 1 / 2 by positivity]
    · rw [ht]; dsimp [r]; norm_num
  · have hargmin_W : argminOn W f = {0} := by
      ext t; simp only [mem_argminOn_iff, Set.mem_singleton_iff, W]
      exact ⟨fun ⟨ht, _⟩ ↦ ht, fun ht ↦ ⟨ht, fun y hy ↦ by rw [ht, hy]⟩⟩
    have hgt1 : ∀ t ≠ (0 : ℝ), 1 < f t + α_pen * r t := fun t ht0 ↦ by
      dsimp [f, r]
      rcases le_total |t| ((t - 1) ^ 2 + 1 / 2) with hcase | hcase
      · rw [min_eq_left hcase]; nlinarith [abs_pos.mpr ht0, le_abs_self t, sq_nonneg t]
      · rw [min_eq_right hcase]; nlinarith [sq_nonneg (t - 1)]
    have h0_val : f 0 + α_pen * r 0 = 1 := by dsimp [f, r]; norm_num
    have hargmin_univ : argminOn Set.univ (fun t ↦ f t + α_pen * r t) = {0} := by
      ext t; simp only [mem_argminOn_iff, Set.mem_univ, true_and, Set.mem_singleton_iff]
      refine ⟨fun hmin ↦ by_contra fun ht0 ↦ by linarith [hmin 0 trivial, hgt1 t ht0, h0_val],
        fun ht y _ ↦ ?_⟩
      subst ht; rcases eq_or_ne y 0 with rfl | hy0
      · exact le_rfl
      · linarith [hgt1 y hy0, h0_val]
    have hlocal_r : ∀ t ∈ Metric.ball (1 : ℝ) (1 / 4), r t = (t - 1) ^ 2 + 1 / 2 := fun t ht ↦ by
      have hdist : |t - 1| < 1 / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have htabs : 3 / 4 < |t| := lt_of_lt_of_le (by linarith [(abs_sub_lt_iff.mp hdist).2])
        (le_abs_self t)
      exact min_eq_right (le_of_lt ((by nlinarith [abs_lt.mp hdist] :
        (t - 1) ^ 2 + 1 / 2 < 3 / 4).trans htabs))
    have hiso : IsIsolatedLocalMinOn (fun t ↦ f t + α_pen * r t) Set.univ 1 := by
      refine ⟨Set.mem_univ _, ?_, ?_⟩
      · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, eventually_iff_exists_mem]
        refine ⟨Metric.ball 1 (1 / 4), Metric.ball_mem_nhds 1 (by norm_num), fun t ht _ ↦ ?_⟩
        change f 1 + α_pen * r 1 ≤ f t + α_pen * r t
        rw [hlocal_r 1 (Metric.mem_ball_self (by norm_num)), hlocal_r t ht]
        dsimp [f]; nlinarith [sq_nonneg (t - 1)]
      · rw [eventually_iff_exists_mem]
        refine ⟨Metric.ball 1 (1 / 4), Metric.ball_mem_nhds 1 (by norm_num),
          fun y hy _ hy_min ↦ by_contra fun hy1 ↦ ?_⟩
        rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, eventually_iff_exists_mem]
          at hy_min
        obtain ⟨U, hU_nhds, hU_min⟩ := hy_min
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
        have hy1_abs_pos : 0 < |y - 1| := abs_pos.mpr (sub_ne_zero.mpr hy1)
        let s_step : ℝ := min (1 / 2 : ℝ) (δ / (2 * |y - 1|))
        have hs_pos : 0 < s_step := lt_min (by norm_num) (by positivity)
        have hs_lt1 : s_step < 1 := (min_le_left _ _).trans_lt (by norm_num)
        let t : ℝ := (1 - s_step) * y + s_step * 1
        have ht_sub : t - 1 = (1 - s_step) * (y - 1) := by dsimp [t]; ring
        have ht_ball_y : dist t y < δ := by
          rw [Real.dist_eq, show t - y = -s_step * (y - 1) by dsimp [t]; ring,
            abs_mul, abs_neg, abs_of_pos hs_pos]
          have h1 : s_step * |y - 1| ≤ (δ / (2 * |y - 1|)) * |y - 1| :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hy1_abs_pos.le
          rw [show (δ / (2 * |y - 1|)) * |y - 1| = δ / 2 by field_simp [hy1_abs_pos.ne']] at h1
          linarith
        have ht_ball_1 : t ∈ Metric.ball (1 : ℝ) (1 / 4) := by
          rw [Metric.mem_ball, Real.dist_eq, ht_sub, abs_mul, abs_of_pos (sub_pos.mpr hs_lt1)]
          have : |y - 1| < 1 / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
          nlinarith [hs_pos, hs_lt1, hy1_abs_pos]
        have hle := hU_min t (hball ht_ball_y) (Set.mem_univ _)
        change f y + α_pen * r y ≤ f t + α_pen * r t at hle
        rw [hlocal_r y hy, hlocal_r t ht_ball_1] at hle; dsimp [f] at hle; rw [ht_sub] at hle
        have hsq_lt : ((1 - s_step) * (y - 1)) ^ 2 < (y - 1) ^ 2 := by
          rw [mul_pow]
          exact mul_lt_of_lt_one_left (sq_pos_of_ne_zero (sub_ne_zero.mpr hy1)) (by nlinarith)
        nlinarith [hsq_lt, hα]
    exact ⟨hargmin_univ.trans hargmin_W.symm, hiso, by dsimp [r]; norm_num, by simp [W]⟩

end LocalRecovery

/-! ### 4. Combined Polyhedral Hoffman Bounds and Quadratic Sharpness -/

section PolyhedralSystems

private lemma riesz_coord_apply {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] (ι → ℝ)) (i : ι) (x : E) :
    ⟪(InnerProductSpace.toDual ℝ E).symm ((ContinuousLinearMap.proj i).comp T), x⟫ = T x i :=
  InnerProductSpace.toDual_symm_apply

/-- **Hoffman error bound for mixed polyhedral systems (`ℓ²`/`ℓ^∞` form)**: if
`S = {x : E | (∀ i, A x i ≤ a i) ∧ B x = b}` is nonempty in a finite-dimensional real inner
product space `E`, then `Metric.infDist x S` is globally bounded by a constant multiple of
`‖WithLp.toLp 2 (fun i ↦ max (A x i - a i) 0)‖ + ‖B x - b‖`. -/
theorem exists_hoffman_infDist_polyhedralSystem {E ι₁ ι₂ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι₁] [Fintype ι₂]
    (A : E →L[ℝ] (ι₁ → ℝ)) (B : E →L[ℝ] (ι₂ → ℝ)) (a : ι₁ → ℝ) (b : ι₂ → ℝ)
    (hne : ({x : E | (∀ i, A x i ≤ a i) ∧ B x = b}).Nonempty) :
    ∃ τ > 0, ∀ x : E,
      Metric.infDist x {x : E | (∀ i, A x i ≤ a i) ∧ B x = b} ≤
        τ * (‖WithLp.toLp 2 (fun i ↦ max (A x i - a i) 0)‖ + ‖B x - b‖) := by
  classical
  let u : ι₁ → E := fun i ↦
    (InnerProductSpace.toDual ℝ E).symm ((ContinuousLinearMap.proj i).comp A)
  let v : ι₂ → E := fun j ↦
    (InnerProductSpace.toDual ℝ E).symm ((ContinuousLinearMap.proj j).comp B)
  let c : ι₁ ⊕ ι₂ ⊕ ι₂ → E := Sum.elim u (Sum.elim v (-v))
  let d : ι₁ ⊕ ι₂ ⊕ ι₂ → ℝ := Sum.elim a (Sum.elim b (-b))
  have hS_eq : {x : E | ∀ k, ⟪c k, x⟫ ≤ d k} = {x : E | (∀ i, A x i ≤ a i) ∧ B x = b} := by
    ext x
    simp only [Set.mem_ofPred_eq, Sum.forall, c, d, Sum.elim_inl, Sum.elim_inr,
      Pi.neg_apply, inner_neg_left, neg_le_neg_iff]
    simp only [u, v, riesz_coord_apply]
    exact ⟨fun ⟨hA, hB₁, hB₂⟩ ↦ ⟨hA, funext fun j ↦ le_antisymm (hB₁ j) (hB₂ j)⟩,
      fun ⟨hA, hB⟩ ↦ ⟨hA, fun j ↦ by rw [hB], fun j ↦ by rw [hB]⟩⟩
  have hne' : ({x : E | ∀ k, ⟪c k, x⟫ ≤ d k}).Nonempty := by rwa [hS_eq]
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := TauCeti.exists_hoffman_bound c d hne'
  refine ⟨c₀ * (Real.sqrt (Fintype.card ι₂) + 1), mul_pos hc₀_pos (by positivity), fun x ↦ ?_⟩
  let P : Set E := {x : E | ∀ k, ⟪c k, x⟫ ≤ d k}
  let p := GameTheory.hilbertProjection P hne'
    (TauCeti.isConvexPolyhedron_halfspaceInter c d).isClosed.isComplete
    (TauCeti.isConvexPolyhedron_halfspaceInter c d).convex x
  have hp : p ∈ {x : E | (∀ i, A x i ≤ a i) ∧ B x = b} :=
    hS_eq ▸ GameTheory.hilbertProjection_mem P hne' _ _ x
  have hinf : Metric.infDist x {x : E | (∀ i, A x i ≤ a i) ∧ B x = b} ≤ ‖x - p‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hp
  have hsum : ∑ k : ι₁ ⊕ ι₂ ⊕ ι₂, (max 0 (⟪c k, x⟫ - d k)) ^ 2 =
      (∑ i : ι₁, (max (A x i - a i) 0) ^ 2) + ∑ j : ι₂, (B x j - b j) ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hpair (j : ι₂) :
        (max 0 (⟪v j, x⟫ - b j)) ^ 2 + (max 0 (⟪-v j, x⟫ - -b j)) ^ 2 = (B x j - b j) ^ 2 := by
      rw [riesz_coord_apply, inner_neg_left, riesz_coord_apply,
        show -B x j - -b j = -(B x j - b j) by ring]
      rcases le_total 0 (B x j - b j) with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h)]; ring
    have h1 : ∑ i : ι₁, (max 0 (⟪u i, x⟫ - a i)) ^ 2 = ∑ i : ι₁, (max (A x i - a i) 0) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [riesz_coord_apply, max_comm]
    have h2 : ∑ j : ι₂, (max 0 (⟪v j, x⟫ - b j)) ^ 2 +
        ∑ j : ι₂, (max 0 (⟪-v j, x⟫ - -b j)) ^ 2 = ∑ j : ι₂, (B x j - b j) ^ 2 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ hpair j
    simp only [c, d, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, h1]; linarith
  let SA : ℝ := ∑ i : ι₁, (max (A x i - a i) 0) ^ 2
  let SB : ℝ := ∑ j : ι₂, (B x j - b j) ^ 2
  have hsqrt_add : Real.sqrt (SA + SB) ≤ Real.sqrt SA + Real.sqrt SB := by
    rw [Real.sqrt_le_iff]
    refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    linarith [mul_nonneg (Real.sqrt_nonneg SA) (Real.sqrt_nonneg SB)]
  have hnorm_A : Real.sqrt SA = ‖WithLp.toLp 2 (fun i ↦ max (A x i - a i) 0)‖ := by
    rw [PiLp.norm_eq_of_L2]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hnorm_B : Real.sqrt SB ≤ (Real.sqrt (Fintype.card ι₂) + 1) * ‖B x - b‖ := by
    have hsum_le : SB ≤ (Fintype.card ι₂ : ℝ) * ‖B x - b‖ ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ by
        have hj : |B x j - b j| ≤ ‖B x - b‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (B x - b) j
        exact sq_le_sq' (by linarith [(abs_le.mp hj).1]) (abs_le.mp hj).2).trans_eq (by simp)
    have hsq : Real.sqrt SB ≤ Real.sqrt (Fintype.card ι₂) * ‖B x - b‖ :=
      (Real.sqrt_le_sqrt hsum_le).trans_eq
        (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)])
    exact hsq.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have h1 := hinf.trans (hc₀ x); rw [hsum] at h1
  have hscale : ‖WithLp.toLp 2 (fun i ↦ max (A x i - a i) 0)‖ ≤
      (Real.sqrt (Fintype.card ι₂) + 1) * ‖WithLp.toLp 2 (fun i ↦ max (A x i - a i) 0)‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.sqrt_nonneg (Fintype.card ι₂)])
  have h2 : Real.sqrt (SA + SB) ≤ (Real.sqrt (Fintype.card ι₂) + 1) *
      (‖WithLp.toLp 2 (fun i ↦ max (A x i - a i) 0)‖ + ‖B x - b‖) := by
    linarith [hsqrt_add, hnorm_A, hnorm_B]
  calc Metric.infDist x {x : E | (∀ i, A x i ≤ a i) ∧ B x = b} ≤ c₀ * Real.sqrt (SA + SB) := h1
    _ ≤ c₀ * ((Real.sqrt (Fintype.card ι₂) + 1) *
          (‖WithLp.toLp 2 (fun i ↦ max (A x i - a i) 0)‖ + ‖B x - b‖)) :=
        mul_le_mul_of_nonneg_left h2 hc₀_pos.le
    _ = c₀ * (Real.sqrt (Fintype.card ι₂) + 1) *
          (‖WithLp.toLp 2 (fun i ↦ max (A x i - a i) 0)‖ + ‖B x - b‖) := by ring

private lemma norm_toLp_le_sum_abs {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ‖WithLp.toLp 2 f‖ ≤ ∑ i : ι, |f i| := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  simpa [Real.norm_eq_abs, sq_abs] using
    Finset.sum_sq_le_sq_sum_of_nonneg (f := fun i ↦ |f i|) fun _ _ ↦ abs_nonneg _

/-- **Hoffman error bound for mixed polyhedral systems (`ℓ¹` sum form)**: under the hypotheses of
`PaperLib.Optimization.exists_hoffman_infDist_polyhedralSystem`, there exists `τ' > 0` such that
`Metric.infDist x S ≤ τ' * ((∑ i, max (A x i - a i) 0) + ∑ j, |B x j - b j|)`. -/
theorem exists_hoffman_infDist_polyhedralSystem_sum {E ι₁ ι₂ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι₁] [Fintype ι₂]
    (A : E →L[ℝ] (ι₁ → ℝ)) (B : E →L[ℝ] (ι₂ → ℝ)) (a : ι₁ → ℝ) (b : ι₂ → ℝ)
    (hne : ({x : E | (∀ i, A x i ≤ a i) ∧ B x = b}).Nonempty) :
    ∃ τ' > 0, ∀ x : E,
      Metric.infDist x {x : E | (∀ i, A x i ≤ a i) ∧ B x = b} ≤
        τ' * ((∑ i : ι₁, max (A x i - a i) 0) + ∑ j : ι₂, |B x j - b j|) := by
  obtain ⟨τ, hτ_pos, hτ⟩ := exists_hoffman_infDist_polyhedralSystem A B a b hne
  refine ⟨τ, hτ_pos, fun x ↦ (hτ x).trans (mul_le_mul_of_nonneg_left ?_ hτ_pos.le)⟩
  have hA : ‖WithLp.toLp 2 (fun i ↦ max (A x i - a i) 0)‖ ≤ ∑ i : ι₁, max (A x i - a i) 0 :=
    (norm_toLp_le_sum_abs _).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (le_max_right _ _))
  have hB : ‖B x - b‖ ≤ ∑ j : ι₂, |B x j - b j| :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun j ↦
      (Real.norm_eq_abs _).le.trans
        (Finset.single_le_sum (fun k _ ↦ abs_nonneg (B x k - b k)) (Finset.mem_univ j))
  exact add_le_add hA hB

/-- Euclidean-codomain variant of
`PaperLib.Optimization.exists_hoffman_infDist_polyhedralSystem` when `A` and `B` map into
`EuclideanSpace ℝ ι₁` and `EuclideanSpace ℝ ι₂`. -/
theorem exists_hoffman_infDist_polyhedralSystem_lp {E ι₁ ι₂ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι₁] [Fintype ι₂]
    (A : E →L[ℝ] EuclideanSpace ℝ ι₁) (B : E →L[ℝ] EuclideanSpace ℝ ι₂)
    (a : ι₁ → ℝ) (b : EuclideanSpace ℝ ι₂)
    (hne : ({x : E | (∀ i, A x i ≤ a i) ∧ B x = b}).Nonempty) :
    ∃ τ > 0, ∀ x : E,
      Metric.infDist x {x : E | (∀ i, A x i ≤ a i) ∧ B x = b} ≤
        τ * (‖WithLp.toLp 2 (fun i ↦ max (A x i - a i) 0)‖ + ‖B x - b‖) := by
  let A' : E →L[ℝ] (ι₁ → ℝ) := ContinuousLinearMap.pi fun i ↦ (EuclideanSpace.proj i).comp A
  let B' : E →L[ℝ] (ι₂ → ℝ) := ContinuousLinearMap.pi fun j ↦ (EuclideanSpace.proj j).comp B
  have hS : {x : E | (∀ i, A' x i ≤ a i) ∧ B' x = b.ofLp} =
      {x : E | (∀ i, A x i ≤ a i) ∧ B x = b} := by
    ext x; simp only [Set.mem_ofPred_eq, A', B', ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply]
    exact ⟨fun ⟨hA, hB⟩ ↦ ⟨hA, by ext j; exact congr_fun hB j⟩,
      fun ⟨hA, hB⟩ ↦ ⟨hA, congrArg WithLp.ofLp hB⟩⟩
  have hne' : ({x : E | (∀ i, A' x i ≤ a i) ∧ B' x = b.ofLp}).Nonempty := by rwa [hS]
  obtain ⟨τ, hτ_pos, hτ⟩ := exists_hoffman_infDist_polyhedralSystem A' B' a b.ofLp hne'
  refine ⟨τ, hτ_pos, fun x ↦ ?_⟩
  rw [← hS]
  have hB_le : ‖B' x - b.ofLp‖ ≤ ‖B x - b‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg (B x - b))]
    intro j; simpa [B', Real.norm_eq_abs] using PiLp.norm_apply_le (B x - b) j
  have hA' : (fun i ↦ max (A' x i - a i) 0) = fun i ↦ max (A x i - a i) 0 := rfl
  refine (hτ x).trans (mul_le_mul_of_nonneg_left ?_ hτ_pos.le)
  rw [hA']
  exact add_le_add le_rfl hB_le

/-- Quadratic scalar witness: `g x = x ^ 2` on `ℝ` fails every global order-`1` error bound
`Metric.infDist x {0} ≤ τ * x ^ 2`. -/
theorem not_exists_linear_error_bound_sq_real :
    ¬ ∃ τ > 0, ∀ x : ℝ, Metric.infDist x ({0} : Set ℝ) ≤ τ * x ^ 2 := by
  rintro ⟨τ, hτ_pos, hτ⟩
  let x : ℝ := (2 * τ)⁻¹
  have hbound := hτ x
  rw [Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hbound
  have hmul : τ * x = 1 / 2 := by dsimp [x]; field_simp [hτ_pos.ne']
  have : x ≤ (1 / 2 : ℝ) * x := calc
    x ≤ τ * (x * x) := by simpa [sq] using hbound
    _ = (τ * x) * x := by ring
    _ = (1 / 2 : ℝ) * x := by rw [hmul]
  have : (0 : ℝ) < x := by positivity
  linarith

/-- Quadratic scalar witness: `g x = x ^ 2` satisfies a global Hölder error bound on `(ℝ, {0})`
with constant `1` and exponent `1 / 2`. -/
theorem hasHolderErrorBoundOn_sq_real :
    HasHolderErrorBoundOn Set.univ ({0} : Set ℝ) (fun x ↦ x ^ 2) 1 (1 / 2) := by
  refine ⟨zero_lt_one, by norm_num, fun x _ ↦ ?_⟩
  rw [Metric.infDist_singleton, Real.dist_eq, sub_zero, one_mul, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq_eq_abs]

/-- **Quadratic sharpness witness (failure without nonnegativity)**: on the compact convex
polyhedron `P = [-1, 1]² ⊆ EuclideanSpace ℝ (Fin 2)`, `q₁(x, y) = x ^ 2 - y ≤ 0` and
`q₂(x, y) = y ^ 2 ≤ 0` cut out `{0}`, `q₁` takes negative values on `P`, and no global
order-`1 / 2` error bound holds on `P`. -/
theorem not_exists_half_error_bound_indefinite_quadratic_compact_finTwo :
    let P : Set (EuclideanSpace ℝ (Fin 2)) := {z | ∀ i, (-1 : ℝ) ≤ z i ∧ z i ≤ 1}
    let q₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 0) ^ 2 - z 1
    let q₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 1) ^ 2
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {z ∈ P | q₁ z ≤ 0 ∧ q₂ z ≤ 0}
    let r : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ max (q₁ z) 0 + max (q₂ z) 0
    TauCeti.IsConvexPolyhedron P ∧ IsCompact P ∧
    (∃ z ∈ P, q₁ z < 0) ∧ S = {0} ∧
    ¬ ∃ τ > 0, ∀ z ∈ P, Metric.infDist z S ≤ τ * r z ^ (1 / 2 : ℝ) := by
  intro P q₁ q₂ S r
  have hP_poly : TauCeti.IsConvexPolyhedron P := TauCeti.isConvexPolyhedron_box _ _
  have hP_comp : IsCompact P := by
    have hsub : P ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg z), Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : ‖z 0‖ ^ 2 ≤ 1 := by
        have := (hz 0).1; have := (hz 0).2; rw [Real.norm_eq_abs, sq_abs]; nlinarith
      have h1 : ‖z 1‖ ^ 2 ≤ 1 := by
        have := (hz 1).1; have := (hz 1).2; rw [Real.norm_eq_abs, sq_abs]; nlinarith
      linarith
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset
      hP_poly.isClosed hsub
  have hneg : ∃ z ∈ P, q₁ z < 0 :=
    ⟨WithLp.toLp 2 ![0, 1], Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩, by simp [q₁]⟩
  have hS_eq : S = {0} := by
    ext z; simp only [S, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hq1, hq2⟩ ↦ ?_,
      fun h ↦ by subst h; exact ⟨fun _ ↦ by norm_num, by simp [q₁, q₂]⟩⟩
    have hz1 : z 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hq2 (sq_nonneg _))
    have hz0 : z 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by simpa [q₁, hz1] using hq1)
      (sq_nonneg _))
    ext i; fin_cases i <;> simp [hz0, hz1]
  refine ⟨hP_poly, hP_comp, hneg, hS_eq, ?_⟩
  rintro ⟨τ, hτ_pos, hτ⟩
  let t : ℝ := min (1 / 2) (1 / (2 * τ))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_tau : t ≤ 1 / (2 * τ) := min_le_right _ _
  let zt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, t ^ 2]
  have hz0 : zt 0 = t := rfl
  have hz1 : zt 1 = t ^ 2 := rfl
  have hzt_P : zt ∈ P := Fin.forall_fin_two.mpr
    ⟨⟨by rw [hz0]; linarith, by rw [hz0]; linarith⟩,
     ⟨by rw [hz1]; nlinarith, by rw [hz1]; nlinarith⟩⟩
  have hr_zt : r zt = t ^ 4 := by
    have h1 : q₁ zt = 0 := by simp [q₁, hz0, hz1]
    have h2 : q₂ zt = t ^ 4 := by simp [q₂, hz1]; ring
    simp [r, h1, h2, show 0 ≤ t ^ 4 by positivity]
  have hr_sqrt : r zt ^ (1 / 2 : ℝ) = t ^ 2 := by
    rw [hr_zt, ← Real.sqrt_eq_rpow, show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg t)]
  have hinf_zt : t ≤ Metric.infDist zt S := by
    rw [hS_eq, Metric.infDist_singleton, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      hz0, hz1]
    simp only [Real.norm_eq_abs, sq_abs]
    calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht_pos.le).symm
      _ ≤ Real.sqrt (t ^ 2 + (t ^ 2) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (t ^ 2)])
  have hbound := hτ zt hzt_P; rw [hr_sqrt] at hbound
  have h1 : τ * t ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left ht_le_tau hτ_pos.le).trans_eq (by field_simp [hτ_pos.ne'])
  nlinarith

/-- **Quadratic sharpness witness (failure without compactness)**: on the unbounded convex
polyhedron `P = [0, ∞)² ⊆ EuclideanSpace ℝ (Fin 2)`, both `q₁(x, y) = x * y` and
`q₂(x, y) = (y - 1) ^ 2` are nonnegative on `P` and cut out the compact singleton `{(0, 1)}`, yet
no global order-`1 / 2` error bound holds on `P`. -/
theorem not_exists_half_error_bound_nonneg_quadratic_unbounded_finTwo :
    let P : Set (EuclideanSpace ℝ (Fin 2)) := {z | (0 : ℝ) ≤ z 0 ∧ 0 ≤ z 1}
    let q₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0 * z 1
    let q₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 1 - 1) ^ 2
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {z ∈ P | q₁ z ≤ 0 ∧ q₂ z ≤ 0}
    let r : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ max (q₁ z) 0 + max (q₂ z) 0
    TauCeti.IsConvexPolyhedron P ∧
    (∀ z ∈ P, 0 ≤ q₁ z ∧ 0 ≤ q₂ z) ∧
    S = {WithLp.toLp 2 ![0, 1]} ∧
    ¬ ∃ τ > 0, ∀ z ∈ P, Metric.infDist z S ≤ τ * r z ^ (1 / 2 : ℝ) := by
  intro P q₁ q₂ S r
  have hP_poly : TauCeti.IsConvexPolyhedron P := by
    let a : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![-(EuclideanSpace.single 0 1), -(EuclideanSpace.single 1 1)]
    rw [show P = {z : EuclideanSpace ℝ (Fin 2) | ∀ i, ⟪a i, z⟫ ≤ 0} by
      ext z; simp [P, Fin.forall_fin_two, a, EuclideanSpace.inner_single_left]]
    exact TauCeti.isConvexPolyhedron_halfspaceInter a 0
  have hS_eq : S = {WithLp.toLp 2 ![0, 1]} := by
    ext z; simp only [S, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨hz0, _⟩, hq1, hq2⟩ ↦ ?_,
      fun h ↦ by subst h; exact ⟨⟨le_rfl, zero_le_one⟩, by simp [q₁, q₂]⟩⟩
    have hz1 : z 1 = 1 := by linarith [sq_eq_zero_iff.mp (le_antisymm hq2 (sq_nonneg _))]
    have hz0' : z 0 = 0 := by linarith [show z 0 * 1 ≤ 0 by simpa [q₁, hz1] using hq1]
    ext i; fin_cases i <;> simp [hz0', hz1]
  refine ⟨hP_poly, fun z hz ↦ ⟨mul_nonneg hz.1 hz.2, sq_nonneg _⟩, hS_eq, ?_⟩
  rintro ⟨τ, hτ_pos, hτ⟩
  let t : ℝ := τ + 1
  let zt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
  have hinf_zt : t ≤ Metric.infDist zt S := by
    rw [hS_eq, Metric.infDist_singleton, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : (zt - WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)).ofLp 0 = t := by simp [zt]
    have h1 : (zt - WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)).ofLp 1 = -1 := by simp [zt]
    change t ≤ Real.sqrt (‖(zt - WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)).ofLp 0‖ ^ 2 +
      ‖(zt - WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)).ofLp 1‖ ^ 2)
    rw [h0, h1]; simp only [Real.norm_eq_abs, sq_abs, abs_neg, abs_one, one_pow]
    calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq (by dsimp [t]; linarith)).symm
      _ ≤ Real.sqrt (t ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
  have hbound := hτ zt ⟨by dsimp [zt, t]; linarith, le_rfl⟩
  have hr_sqrt : r zt ^ (1 / 2 : ℝ) = 1 := by simp [r, q₁, q₂, zt]
  rw [hr_sqrt, mul_one] at hbound; dsimp [t] at hinf_zt; linarith

end PolyhedralSystems

end PaperLib.Optimization
