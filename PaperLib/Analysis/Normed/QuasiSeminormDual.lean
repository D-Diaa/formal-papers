module

public import PaperLib.MeasureTheory.Function.StrongOperatorMeasurable
public import Mathlib.Analysis.Normed.Module.HahnBanach

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# $u$-Seminorms, $u$-Norms, Extended Dual Norms, and Probability-Space Operator Duality

Let `X` be a vector space or normed space over a normed field `𝕜`. In harmonic analysis on
quasi-Banach function spaces and operator-weighted Muckenhoupt theory, families of quasi-norms
typically arise as `u`-norms (`0 < u ≤ 1`, satisfying `ρ (x + z) ^ u ≤ ρ x ^ u + ρ z ^ u`), while
duality conditions are governed by the **dual norm**
`ρ^*(x') = sup_{x ≠ 0} ‖x' x‖ / ρ(x)` on `StrongDual 𝕜 X` (which is always a genuine norm, even when
`ρ` is merely a quasi-norm or lacks convexity).

This module develops:

1. **$u$-Seminorms and $u$-norms** (`NormedSpace.IsUSeminorm`, `NormedSpace.IsUNorm`):
   - Every standard norm `‖·‖` is a `u`-norm for every `u ∈ (0, 1]`.
   - Monotonicity in the exponent: if `0 < s ≤ u ≤ 1`, every `u`-(semi)norm is an `s`-(semi)norm.
   - Quasi-triangle inequality with constant `2 ^ (u⁻¹ - 1)`, finite-sum `u`-subadditivity, reverse
     `u`-power inequality `|ρ x ^ u - ρ y ^ u| ≤ ρ (x - y) ^ u`, and automatic continuity of any
     norm-dominated `u`-seminorm (`ρ x ≤ C * ‖x‖`).
2. **Extended dual and predual norms** (`NormedSpace.eDualNorm`, `NormedSpace.ePredualNorm`):
   - Exact extended-norm properties (`eDualNorm ρ 0 = 0`, scalar homogeneity, subadditivity
     `eDualNorm ρ (x' + y') ≤ eDualNorm ρ x' + eDualNorm ρ y'`), duality pairing bound
     `‖x' x‖ₑ ≤ ρ x * eDualNorm ρ x'`, order reversal, and Hahn–Banach recovery
     `eDualNorm (fun x ↦ ‖x‖ₑ) x' = ‖x'‖ₑ` and `ePredualNorm (fun x' ↦ ‖x'‖ₑ) x = ‖x‖ₑ`.
3. **Probability-space operator-duality inequality**:
   - On any probability space `(Ω, μ)`, if `V : Ω → X →L[𝕜] Y` and
     `W : Ω → StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y` are a.e. strong-operator measurable and satisfy
     `∀ᵐ ω ∂μ, (W ω x') (V ω x) = x' x`, then for all `u, v ∈ (0, ∞]`,
     `‖x' x‖ₑ ≤ eInducedLpNorm V u μ x * eInducedLpNorm W v μ x'`, yielding
     `eDualNorm (eInducedLpNorm V u μ) x' ≤ eInducedLpNorm W v μ x'` and
     `ePredualNorm (eInducedLpNorm W v μ) x ≤ eInducedLpNorm V u μ x`.

## Main declarations

* `NormedSpace.IsUSeminorm`, `NormedSpace.IsUNorm`: `u`-seminorms and `u`-norms for `0 < u ≤ 1`.
* `NormedSpace.isUNorm_norm`, `NormedSpace.IsUSeminorm.mono_exponent`,
  `NormedSpace.IsUSeminorm.rpow_finset_sum_le`, `NormedSpace.IsUSeminorm.add_le_quasi`,
  `NormedSpace.IsUSeminorm.continuous_of_le_mul_norm`: structural and continuity properties.
* `NormedSpace.eDualNorm`, `NormedSpace.ePredualNorm`, `NormedSpace.eDualNorm_add_le`,
  `NormedSpace.eDualNorm_enorm`, `NormedSpace.ePredualNorm_enorm`: extended dual and predual norms.
* `NormedSpace.enorm_apply_le_eInducedLpNorm_mul`,
  `NormedSpace.eDualNorm_eInducedLpNorm_le`,
  `NormedSpace.ePredualNorm_eInducedLpNorm_le`: probability-space Hölder operator duality.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace NormedSpace

/-! ### $u$-Seminorms and $u$-Norms -/

section USeminorm

variable (𝕜 : Type*) [SeminormedRing 𝕜] {X : Type*} [AddCommGroup X] [Module 𝕜 X]

/-- A real-valued functional `ρ : X → ℝ` on a `𝕜`-module `X` is a **$u$-seminorm** (`0 < u ≤ 1`) if
it is nonnegative, vanishes at `0`, is absolutely `𝕜`-homogeneous, and satisfies the `u`-triangle
inequality `ρ (x + z) ^ u ≤ ρ x ^ u + ρ z ^ u`. -/
def IsUSeminorm (u : ℝ) (ρ : X → ℝ) : Prop :=
  0 < u ∧ u ≤ 1 ∧ (∀ x, 0 ≤ ρ x) ∧ ρ 0 = 0 ∧ (∀ (c : 𝕜) (x : X), ρ (c • x) = ‖c‖ * ρ x) ∧
    ∀ x z : X, ρ (x + z) ^ u ≤ ρ x ^ u + ρ z ^ u

theorem isUSeminorm_def (u : ℝ) (ρ : X → ℝ) :
    IsUSeminorm 𝕜 u ρ ↔
      0 < u ∧ u ≤ 1 ∧ (∀ x, 0 ≤ ρ x) ∧ ρ 0 = 0 ∧ (∀ (c : 𝕜) (x : X), ρ (c • x) = ‖c‖ * ρ x) ∧
        ∀ x z : X, ρ (x + z) ^ u ≤ ρ x ^ u + ρ z ^ u := by
  rfl

theorem isUSeminorm_iff {u : ℝ} {ρ : X → ℝ} :
    IsUSeminorm 𝕜 u ρ ↔
      0 < u ∧ u ≤ 1 ∧ (∀ x, 0 ≤ ρ x) ∧ ρ 0 = 0 ∧ (∀ (c : 𝕜) (x : X), ρ (c • x) = ‖c‖ * ρ x) ∧
        ∀ x z : X, ρ (x + z) ^ u ≤ ρ x ^ u + ρ z ^ u := by
  rfl

/-- A **$u$-norm** (`0 < u ≤ 1`) is a `u`-seminorm that vanishes only at `0`. -/
def IsUNorm (u : ℝ) (ρ : X → ℝ) : Prop :=
  IsUSeminorm 𝕜 u ρ ∧ ∀ x : X, ρ x = 0 → x = 0

theorem isUNorm_def (u : ℝ) (ρ : X → ℝ) :
    IsUNorm 𝕜 u ρ ↔ IsUSeminorm 𝕜 u ρ ∧ ∀ x : X, ρ x = 0 → x = 0 := by
  rfl

theorem isUNorm_iff {u : ℝ} {ρ : X → ℝ} :
    IsUNorm 𝕜 u ρ ↔ IsUSeminorm 𝕜 u ρ ∧ ∀ x : X, ρ x = 0 → x = 0 := by
  rfl

end USeminorm

section USeminormProperties

variable {𝕜 : Type*}

private lemma real_rpow_add_le_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  have h := ENNReal.rpow_add_le_add_rpow (ENNReal.ofReal a) (ENNReal.ofReal b) hp₀ hp₁
  rw [← ENNReal.ofReal_add ha hb, ENNReal.ofReal_rpow_of_nonneg (add_nonneg ha hb) hp₀,
    ENNReal.ofReal_rpow_of_nonneg ha hp₀, ENNReal.ofReal_rpow_of_nonneg hb hp₀,
    ← ENNReal.ofReal_add (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p)] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p))).mp h

/-- Every norm on a normed `𝕜`-space is a `u`-norm for all `u ∈ (0, 1]`. -/
theorem isUNorm_norm (𝕜 : Type*) [NormedField 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {u : ℝ} (hu₀ : 0 < u) (hu₁ : u ≤ 1) :
    IsUNorm 𝕜 u (fun x : X ↦ ‖x‖) := by
  refine ⟨⟨hu₀, hu₁, norm_nonneg, norm_zero, norm_smul, fun x z ↦ ?_⟩,
    fun x hx ↦ norm_eq_zero.mp hx⟩
  calc
    ‖x + z‖ ^ u ≤ (‖x‖ + ‖z‖) ^ u :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_add_le x z) hu₀.le
    _ ≤ ‖x‖ ^ u + ‖z‖ ^ u :=
      real_rpow_add_le_add_rpow (norm_nonneg x) (norm_nonneg z) hu₀.le hu₁

section Module

variable [NormedRing 𝕜] {X : Type*} [AddCommGroup X] [Module 𝕜 X] {u : ℝ} {ρ : X → ℝ}

theorem IsUSeminorm.pos (h : IsUSeminorm 𝕜 u ρ) : 0 < u := h.1

theorem IsUSeminorm.le_one (h : IsUSeminorm 𝕜 u ρ) : u ≤ 1 := h.2.1

theorem IsUSeminorm.nonneg (h : IsUSeminorm 𝕜 u ρ) (x : X) : 0 ≤ ρ x := h.2.2.1 x

theorem IsUSeminorm.map_zero (h : IsUSeminorm 𝕜 u ρ) : ρ 0 = 0 := h.2.2.2.1

theorem IsUSeminorm.map_smul (h : IsUSeminorm 𝕜 u ρ) (c : 𝕜) (x : X) : ρ (c • x) = ‖c‖ * ρ x :=
  h.2.2.2.2.1 c x

theorem IsUSeminorm.rpow_add_le (h : IsUSeminorm 𝕜 u ρ) (x z : X) :
    ρ (x + z) ^ u ≤ ρ x ^ u + ρ z ^ u :=
  h.2.2.2.2.2 x z

theorem IsUNorm.isUSeminorm {u : ℝ} {ρ : X → ℝ} (h : IsUNorm 𝕜 u ρ) : IsUSeminorm 𝕜 u ρ := h.1

theorem IsUNorm.eq_zero_iff {u : ℝ} {ρ : X → ℝ} (h : IsUNorm 𝕜 u ρ) {x : X} :
    ρ x = 0 ↔ x = 0 :=
  ⟨h.2 x, fun hx ↦ hx ▸ h.1.map_zero⟩

/-- Symmetry under negation when `‖(1 : 𝕜)‖ = 1` (`[NormOneClass 𝕜]`). -/
theorem IsUSeminorm.map_neg [NormOneClass 𝕜] (h : IsUSeminorm 𝕜 u ρ) (x : X) :
    ρ (-x) = ρ x := by
  have hneg : (-x : X) = (-1 : 𝕜) • x := by simp
  rw [hneg, h.map_smul, norm_neg, norm_one, one_mul]

/-- Exponent monotonicity: if `0 < s ≤ u`, every `u`-seminorm is an `s`-seminorm. -/
theorem IsUSeminorm.mono_exponent {s : ℝ} (hs₀ : 0 < s) (hsu : s ≤ u) (h : IsUSeminorm 𝕜 u ρ) :
    IsUSeminorm 𝕜 s ρ := by
  refine ⟨hs₀, hsu.trans h.le_one, h.nonneg, h.map_zero, h.map_smul, fun x z ↦ ?_⟩
  have hq₀ : 0 ≤ s / u := div_nonneg hs₀.le h.pos.le
  have hq₁ : s / u ≤ 1 := (div_le_one h.pos).mpr hsu
  have h_eq : ∀ a : ℝ, 0 ≤ a → a ^ s = (a ^ u) ^ (s / u) := fun a ha ↦ by
    rw [← Real.rpow_mul ha, mul_div_cancel₀ _ h.pos.ne']
  rw [h_eq (ρ (x + z)) (h.nonneg _), h_eq (ρ x) (h.nonneg _), h_eq (ρ z) (h.nonneg _)]
  calc
    (ρ (x + z) ^ u) ^ (s / u) ≤ (ρ x ^ u + ρ z ^ u) ^ (s / u) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (h.nonneg _) u) (h.rpow_add_le x z) hq₀
    _ ≤ (ρ x ^ u) ^ (s / u) + (ρ z ^ u) ^ (s / u) :=
      real_rpow_add_le_add_rpow (Real.rpow_nonneg (h.nonneg _) u)
        (Real.rpow_nonneg (h.nonneg _) u) hq₀ hq₁

/-- Exponent monotonicity for `u`-norms. -/
theorem IsUNorm.mono_exponent {s : ℝ} (hs₀ : 0 < s) (hsu : s ≤ u) (h : IsUNorm 𝕜 u ρ) :
    IsUNorm 𝕜 s ρ :=
  ⟨h.1.mono_exponent hs₀ hsu, h.2⟩

/-- Finite-sum `u`-subadditivity: `ρ (∑ i ∈ t, f i) ^ u ≤ ∑ i ∈ t, ρ (f i) ^ u`. -/
theorem IsUSeminorm.rpow_finset_sum_le {ι : Type*} (h : IsUSeminorm 𝕜 u ρ) (t : Finset ι)
    (f : ι → X) : ρ (∑ i ∈ t, f i) ^ u ≤ ∑ i ∈ t, ρ (f i) ^ u := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [h.map_zero, Real.zero_rpow h.pos.ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hstep := h.rpow_add_le (f a) (∑ i ∈ s, f i)
    linarith

/-- Quasi-triangle inequality: `ρ (x + z) ≤ 2 ^ (u⁻¹ - 1) * (ρ x + ρ z)`. -/
theorem IsUSeminorm.add_le_quasi (h : IsUSeminorm 𝕜 u ρ) (x z : X) :
    ρ (x + z) ≤ (2 : ℝ) ^ (u⁻¹ - 1) * (ρ x + ρ z) := by
  have hu_inv_ge : 1 ≤ u⁻¹ := (one_le_inv₀ h.pos).mpr h.le_one
  have h1 : ρ (x + z) ≤ (ρ x ^ u + ρ z ^ u) ^ u⁻¹ := by
    calc
      ρ (x + z) = (ρ (x + z) ^ u) ^ u⁻¹ := by
        rw [← Real.rpow_mul (h.nonneg _), mul_inv_cancel₀ h.pos.ne', Real.rpow_one]
      _ ≤ (ρ x ^ u + ρ z ^ u) ^ u⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (h.nonneg _) u) (h.rpow_add_le x z)
          (inv_nonneg.mpr h.pos.le)
  have h2 : (ENNReal.ofReal (ρ x ^ u) + ENNReal.ofReal (ρ z ^ u)) ^ u⁻¹ ≤
      (2 : ℝ≥0∞) ^ (u⁻¹ - 1) *
        (ENNReal.ofReal (ρ x ^ u) ^ u⁻¹ + ENNReal.ofReal (ρ z ^ u) ^ u⁻¹) :=
    ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hu_inv_ge
  have hx_nn : 0 ≤ ρ x ^ u := Real.rpow_nonneg (h.nonneg x) u
  have hz_nn : 0 ≤ ρ z ^ u := Real.rpow_nonneg (h.nonneg z) u
  have h_inv_nn : 0 ≤ u⁻¹ := inv_nonneg.mpr h.pos.le
  rw [← ENNReal.ofReal_add hx_nn hz_nn, ENNReal.ofReal_rpow_of_nonneg (add_nonneg hx_nn hz_nn)
    h_inv_nn, ENNReal.ofReal_rpow_of_nonneg hx_nn h_inv_nn,
    ENNReal.ofReal_rpow_of_nonneg hz_nn h_inv_nn,
    ← Real.rpow_mul (h.nonneg x), mul_inv_cancel₀ h.pos.ne', Real.rpow_one,
    ← Real.rpow_mul (h.nonneg z), mul_inv_cancel₀ h.pos.ne', Real.rpow_one,
    ← ENNReal.ofReal_add (h.nonneg x) (h.nonneg z),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ENNReal.ofReal_rpow_of_pos two_pos,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)] at h2
  have h2_real : (ρ x ^ u + ρ z ^ u) ^ u⁻¹ ≤ (2 : ℝ) ^ (u⁻¹ - 1) * (ρ x + ρ z) :=
    (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.rpow_nonneg two_pos.le _) (add_nonneg (h.nonneg x) (h.nonneg z)))).mp h2
  exact h1.trans h2_real

/-- Reverse `u`-power inequality: `|ρ x ^ u - ρ y ^ u| ≤ ρ (x - y) ^ u`. -/
theorem IsUSeminorm.abs_rpow_sub_rpow_le [NormOneClass 𝕜] (h : IsUSeminorm 𝕜 u ρ) (x y : X) :
    |ρ x ^ u - ρ y ^ u| ≤ ρ (x - y) ^ u := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 := h.rpow_add_le (x - y) y
    rw [sub_add_cancel] at h1
    linarith
  · have h2 := h.rpow_add_le (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, h.map_neg] at h2
    linarith

/-- Any `u`-seminorm dominated by a multiple of the ambient norm (`ρ y ≤ C * ‖y‖`) is continuous. -/
theorem IsUSeminorm.continuous_of_le_mul_norm [NormOneClass 𝕜] {Y : Type*}
    [SeminormedAddCommGroup Y] [Module 𝕜 Y] {ρ : Y → ℝ} (h : IsUSeminorm 𝕜 u ρ)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ y : Y, ρ y ≤ C * ‖y‖) : Continuous ρ := by
  have h_rpow : Continuous (fun y : Y ↦ ρ y ^ u) := by
    rw [Metric.continuous_iff]
    intro y ε hε
    by_cases hC0 : C = 0
    · refine ⟨1, zero_lt_one, fun z _ ↦ ?_⟩
      have hy0 : ρ y = 0 := le_antisymm ((hbdd y).trans (by simp [hC0])) (h.nonneg y)
      have hz0 : ρ z = 0 := le_antisymm ((hbdd z).trans (by simp [hC0])) (h.nonneg z)
      simpa [hy0, hz0, Real.zero_rpow h.pos.ne'] using hε
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      refine ⟨(ε / 2) ^ u⁻¹ / C, by positivity, fun z hz ↦ ?_⟩
      rw [Real.dist_eq]
      have h_diff : |ρ z ^ u - ρ y ^ u| ≤ (C * dist z y) ^ u := by
        calc
          |ρ z ^ u - ρ y ^ u| ≤ ρ (z - y) ^ u := h.abs_rpow_sub_rpow_le z y
          _ ≤ (C * ‖z - y‖) ^ u :=
            Real.rpow_le_rpow (h.nonneg _) (hbdd (z - y)) h.pos.le
          _ = (C * dist z y) ^ u := by rw [dist_eq_norm]
      have h_lt : C * dist z y < (ε / 2) ^ u⁻¹ := (lt_div_iff₀' hCpos).mp hz
      calc
        |ρ z ^ u - ρ y ^ u| ≤ (C * dist z y) ^ u := h_diff
        _ ≤ ((ε / 2) ^ u⁻¹) ^ u :=
          Real.rpow_le_rpow (mul_nonneg hC dist_nonneg) h_lt.le h.pos.le
        _ = ε / 2 := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h.pos.ne', Real.rpow_one]
        _ < ε := half_lt_self hε
  have h_eq : ρ = (fun r : ℝ ↦ r ^ u⁻¹) ∘ (fun y : Y ↦ ρ y ^ u) := by
    ext y
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul (h.nonneg y), mul_inv_cancel₀ h.pos.ne', Real.rpow_one]
  rw [h_eq]
  exact (continuous_id.rpow_const fun _ ↦ Or.inr (inv_nonneg.mpr h.pos.le)).comp h_rpow

end Module

end USeminormProperties

/-! ### Extended Dual Norms and Predual Norms -/

section DualNorm

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The **extended dual norm** `ρ^*(x') = sup_{x ≠ 0} (‖x' x‖ₑ / ρ x)` on `StrongDual 𝕜 X` induced
by an arbitrary functional `ρ : X → ℝ≥0∞`. Working in `ℝ≥0∞` avoids unbounded truncation. -/
def eDualNorm (ρ : X → ℝ≥0∞) (x' : StrongDual 𝕜 X) : ℝ≥0∞ :=
  ⨆ (x : X) (_ : x ≠ 0), ‖x' x‖ₑ / ρ x

theorem eDualNorm_def (ρ : X → ℝ≥0∞) (x' : StrongDual 𝕜 X) :
    eDualNorm ρ x' = ⨆ (x : X) (_ : x ≠ 0), ‖x' x‖ₑ / ρ x := by
  rfl

/-- The **extended predual norm** `σ^*(x) = sup_{x' ≠ 0} (‖x' x‖ₑ / σ x')` on `X` induced by an
arbitrary functional `σ : StrongDual 𝕜 X → ℝ≥0∞`. -/
def ePredualNorm (σ : StrongDual 𝕜 X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ (x' : StrongDual 𝕜 X) (_ : x' ≠ 0), ‖x' x‖ₑ / σ x'

theorem ePredualNorm_def (σ : StrongDual 𝕜 X → ℝ≥0∞) (x : X) :
    ePredualNorm σ x = ⨆ (x' : StrongDual 𝕜 X) (_ : x' ≠ 0), ‖x' x‖ₑ / σ x' := by
  rfl

@[simp]
theorem eDualNorm_zero (ρ : X → ℝ≥0∞) : eDualNorm ρ (0 : StrongDual 𝕜 X) = 0 := by
  simp [eDualNorm]

@[simp]
theorem ePredualNorm_zero (σ : StrongDual 𝕜 X → ℝ≥0∞) : ePredualNorm σ 0 = 0 := by
  simp [ePredualNorm]

theorem eDualNorm_smul (ρ : X → ℝ≥0∞) (c : 𝕜) (x' : StrongDual 𝕜 X) :
    eDualNorm ρ (c • x') = ‖c‖ₑ * eDualNorm ρ x' := by
  by_cases hc : c = 0
  · simp [hc, eDualNorm_zero]
  · simp only [eDualNorm, smul_apply, smul_eq_mul, eNorm_mul]
    rw [ENNReal.mul_iSup]
    congr 1 with x
    rw [ENNReal.mul_iSup]
    congr 1 with _
    simp only [div_eq_mul_inv, mul_assoc]

theorem ePredualNorm_smul (σ : StrongDual 𝕜 X → ℝ≥0∞) (c : 𝕜) (x : X) :
    ePredualNorm σ (c • x) = ‖c‖ₑ * ePredualNorm σ x := by
  by_cases hc : c = 0
  · simp [hc]
  · simp only [ePredualNorm, map_smul, smul_eq_mul, eNorm_mul]
    rw [ENNReal.mul_iSup]
    congr 1 with x'
    rw [ENNReal.mul_iSup]
    congr 1 with _
    simp only [div_eq_mul_inv, mul_assoc]

@[simp]
theorem eDualNorm_neg (ρ : X → ℝ≥0∞) (x' : StrongDual 𝕜 X) :
    eDualNorm ρ (-x') = eDualNorm ρ x' := by
  have h : (-x' : StrongDual 𝕜 X) = (-1 : 𝕜) • x' := by simp
  rw [h, eDualNorm_smul, eNorm_neg, eNorm_one, one_mul]

@[simp]
theorem ePredualNorm_neg (σ : StrongDual 𝕜 X → ℝ≥0∞) (x : X) :
    ePredualNorm σ (-x) = ePredualNorm σ x := by
  have h : (-x : X) = (-1 : 𝕜) • x := by simp
  rw [h, ePredualNorm_smul, eNorm_neg, eNorm_one, one_mul]

/-- **Triangle Inequality for the Dual Norm**: `eDualNorm ρ` is always subadditive, even when `ρ`
is only a quasi-norm or an arbitrary `[0, ∞]`-valued map. -/
theorem eDualNorm_add_le (ρ : X → ℝ≥0∞) (x' y' : StrongDual 𝕜 X) :
    eDualNorm ρ (x' + y') ≤ eDualNorm ρ x' + eDualNorm ρ y' := by
  refine iSup₂_le fun x hx ↦ ?_
  calc
    ‖(x' + y') x‖ₑ / ρ x ≤ (‖x' x‖ₑ + ‖y' x‖ₑ) / ρ x := by
      gcongr
      exact eNorm_add_le (x' x) (y' x)
    _ = ‖x' x‖ₑ / ρ x + ‖y' x‖ₑ / ρ x := ENNReal.add_div
    _ ≤ eDualNorm ρ x' + eDualNorm ρ y' :=
      add_le_add (le_iSup₂ (f := fun (z : X) (_ : z ≠ 0) ↦ ‖x' z‖ₑ / ρ z) x hx)
        (le_iSup₂ (f := fun (z : X) (_ : z ≠ 0) ↦ ‖y' z‖ₑ / ρ z) x hx)

/-- **Triangle Inequality for the Predual Norm**: `ePredualNorm σ` is always subadditive. -/
theorem ePredualNorm_add_le (σ : StrongDual 𝕜 X → ℝ≥0∞) (x y : X) :
    ePredualNorm σ (x + y) ≤ ePredualNorm σ x + ePredualNorm σ y := by
  refine iSup₂_le fun x' hx' ↦ ?_
  calc
    ‖x' (x + y)‖ₑ / σ x' ≤ (‖x' x‖ₑ + ‖x' y‖ₑ) / σ x' := by
      rw [map_add]
      gcongr
      exact eNorm_add_le (x' x) (x' y)
    _ = ‖x' x‖ₑ / σ x' + ‖x' y‖ₑ / σ x' := ENNReal.add_div
    _ ≤ ePredualNorm σ x + ePredualNorm σ y :=
      add_le_add (le_iSup₂ (f := fun (z' : StrongDual 𝕜 X) (_ : z' ≠ 0) ↦ ‖z' x‖ₑ / σ z') x' hx')
        (le_iSup₂ (f := fun (z' : StrongDual 𝕜 X) (_ : z' ≠ 0) ↦ ‖z' y‖ₑ / σ z') x' hx')

/-- Fundamental duality pairing bound: if `0 < ρ x < ∞` for every `x ≠ 0`, then
`‖x' x‖ₑ ≤ ρ x * eDualNorm ρ x'` for all `x' : StrongDual 𝕜 X` and `x : X`. -/
theorem enorm_apply_le_mul_eDualNorm {ρ : X → ℝ≥0∞} (hpos : ∀ x ≠ 0, ρ x ≠ 0)
    (hfin : ∀ x ≠ 0, ρ x ≠ ∞) (x' : StrongDual 𝕜 X) (x : X) :
    ‖x' x‖ₑ ≤ ρ x * eDualNorm ρ x' := by
  by_cases hx : x = 0
  · simp [hx]
  · calc
      ‖x' x‖ₑ = ρ x * (‖x' x‖ₑ / ρ x) :=
        (ENNReal.mul_div_cancel (hpos x hx) (hfin x hx)).symm
      _ ≤ ρ x * eDualNorm ρ x' :=
        mul_le_mul_right (le_iSup₂ (f := fun (z : X) (_ : z ≠ 0) ↦ ‖x' z‖ₑ / ρ z) x hx) (ρ x)

/-- Upper-bound characterization of `eDualNorm ρ x' ≤ K` when `0 < ρ x < ∞` for `x ≠ 0`. -/
theorem eDualNorm_le_iff {ρ : X → ℝ≥0∞} (hpos : ∀ x ≠ 0, ρ x ≠ 0)
    (hfin : ∀ x ≠ 0, ρ x ≠ ∞) {x' : StrongDual 𝕜 X} {K : ℝ≥0∞} :
    eDualNorm ρ x' ≤ K ↔ ∀ x : X, ‖x' x‖ₑ ≤ K * ρ x := by
  refine ⟨fun h x ↦ ?_, fun h ↦ iSup₂_le fun x _ ↦ ENNReal.div_le_of_le_mul (h x)⟩
  calc
    ‖x' x‖ₑ ≤ ρ x * eDualNorm ρ x' := enorm_apply_le_mul_eDualNorm hpos hfin x' x
    _ ≤ ρ x * K := mul_le_mul_right h (ρ x)
    _ = K * ρ x := mul_comm _ _

/-- Upper-bound characterization of `ePredualNorm σ x ≤ K` when `0 < σ x' < ∞` for `x' ≠ 0`. -/
theorem ePredualNorm_le_iff {σ : StrongDual 𝕜 X → ℝ≥0∞} (hpos : ∀ x' ≠ 0, σ x' ≠ 0)
    (hfin : ∀ x' ≠ 0, σ x' ≠ ∞) {x : X} {K : ℝ≥0∞} :
    ePredualNorm σ x ≤ K ↔ ∀ x' : StrongDual 𝕜 X, ‖x' x‖ₑ ≤ K * σ x' := by
  refine ⟨fun h x' ↦ ?_, fun h ↦ iSup₂_le fun x' _ ↦ ENNReal.div_le_of_le_mul (h x')⟩
  by_cases hx' : x' = 0
  · simp [hx']
  · calc
      ‖x' x‖ₑ = σ x' * (‖x' x‖ₑ / σ x') :=
        (ENNReal.mul_div_cancel (hpos x' hx') (hfin x' hx')).symm
      _ ≤ σ x' * ePredualNorm σ x :=
        mul_le_mul_right
          (le_iSup₂ (f := fun (z' : StrongDual 𝕜 X) (_ : z' ≠ 0) ↦ ‖z' x‖ₑ / σ z') x' hx') (σ x')
      _ ≤ σ x' * K := mul_le_mul_right h (σ x')
      _ = K * σ x' := mul_comm _ _

/-- Order reversal of `eDualNorm`: if `ρ₁ ≤ ρ₂` pointwise, then `eDualNorm ρ₂ ≤ eDualNorm ρ₁`. -/
theorem eDualNorm_anti {ρ₁ ρ₂ : X → ℝ≥0∞} (h : ∀ x, ρ₁ x ≤ ρ₂ x) (x' : StrongDual 𝕜 X) :
    eDualNorm ρ₂ x' ≤ eDualNorm ρ₁ x' :=
  iSup₂_mono fun x _ ↦ ENNReal.div_le_div_left (h x) ‖x' x‖ₑ

/-- Order reversal of `ePredualNorm`: if `σ₁ ≤ σ₂` pointwise, then
`ePredualNorm σ₂ ≤ ePredualNorm σ₁`. -/
theorem ePredualNorm_anti {σ₁ σ₂ : StrongDual 𝕜 X → ℝ≥0∞} (h : ∀ x', σ₁ x' ≤ σ₂ x') (x : X) :
    ePredualNorm σ₂ x ≤ ePredualNorm σ₁ x :=
  iSup₂_mono fun x' _ ↦ ENNReal.div_le_div_left (h x') ‖x' x‖ₑ

/-- On any normed space `Y`, the extended dual norm of `fun y ↦ ‖y‖ₑ` recovers the operator norm
`‖y'‖ₑ`. -/
@[simp]
theorem eDualNorm_enorm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (y' : StrongDual 𝕜 Y) : eDualNorm (fun y : Y ↦ ‖y‖ₑ) y' = ‖y'‖ₑ := by
  apply le_antisymm
  · refine iSup₂_le fun y _ ↦ ENNReal.div_le_of_le_mul (ContinuousLinearMap.le_opENorm y' y)
  · by_cases htop : eDualNorm (fun y : Y ↦ ‖y‖ₑ) y' = ∞
    · simp [htop]
    · have hpos : ∀ y : Y, y ≠ 0 → ‖y‖ₑ ≠ 0 := fun y hy ↦ by simpa using hy
      have hfin : ∀ y : Y, y ≠ 0 → ‖y‖ₑ ≠ ∞ := fun y _ ↦ eNorm_ne_top
      have hbound : ‖y'‖ ≤ (eDualNorm (fun y : Y ↦ ‖y‖ₑ) y').toReal := by
        refine ContinuousLinearMap.opNorm_le_bound y' ENNReal.toReal_nonneg fun y ↦ ?_
        have h_e := enorm_apply_le_mul_eDualNorm hpos hfin y' y
        rw [mul_comm] at h_e
        have h_real := ENNReal.toReal_mono (ENNReal.mul_ne_top htop eNorm_ne_top) h_e
        simpa [ENNReal.toReal_mul, toReal_eNorm] using h_real
      calc
        ‖y'‖ₑ = ENNReal.ofReal ‖y'‖ := by rw [ofReal_norm]
        _ ≤ ENNReal.ofReal (eDualNorm (fun y : Y ↦ ‖y‖ₑ) y').toReal :=
          ENNReal.ofReal_le_ofReal hbound
        _ = eDualNorm (fun y : Y ↦ ‖y‖ₑ) y' := ENNReal.ofReal_toReal htop

/-- By Hahn–Banach over `ℝ` or `ℂ` (`[RCLike 𝕜]`), the extended predual norm of `fun y' ↦ ‖y'‖ₑ`
recovers the vector norm `‖y‖ₑ`. -/
@[simp]
theorem ePredualNorm_enorm {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (y : Y) : ePredualNorm (fun y' : StrongDual 𝕜 Y ↦ ‖y'‖ₑ) y = ‖y‖ₑ := by
  apply le_antisymm
  · refine iSup₂_le fun y' _ ↦ ENNReal.div_le_of_le_mul ?_
    rw [mul_comm]
    exact ContinuousLinearMap.le_opENorm y' y
  · by_cases hy : ‖y‖ = 0
    · rw [norm_eq_zero.mp hy]
      simp
    · obtain ⟨g, hg_norm, hg_eval⟩ := exists_dual_vector 𝕜 y hy
      have hg_ne : g ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hg_norm
        exact zero_ne_one hg_norm
      have hg_enorm : ‖g‖ₑ = 1 := by simp [← ofReal_norm, hg_norm]
      have hgy_enorm : ‖g y‖ₑ = ‖y‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, hg_eval, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg y)]
      calc
        ‖y‖ₑ = ‖g y‖ₑ / ‖g‖ₑ := by rw [hgy_enorm, hg_enorm, div_one]
        _ ≤ ePredualNorm (fun y' : StrongDual 𝕜 Y ↦ ‖y'‖ₑ) y :=
          le_iSup₂ (f := fun (z' : StrongDual 𝕜 Y) (_ : z' ≠ 0) ↦ ‖z' y‖ₑ / ‖z'‖ₑ) g hg_ne

end DualNorm

/-! ### Probability-Space Operator Duality -/

section ProbabilityDuality

variable {Ω 𝕜 X Y : Type*} [MeasurableSpace Ω]
  [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma enorm_apply_le_eInducedLpNorm_mul_finite {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Ω → X →L[𝕜] Y} {W : Ω → StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y}
    (hV : AEStrongOpMeasurable V μ) (hW : AEStrongOpMeasurable W μ)
    {x : X} {x' : StrongDual 𝕜 X}
    (hpair : ∀ᵐ ω ∂μ, (W ω x') (V ω x) = x' x)
    {u v : ℝ≥0∞} (hu₀ : u ≠ 0) (hu_top : u ≠ ∞) (hv₀ : v ≠ 0) (hv_top : v ≠ ∞) :
    ‖x' x‖ₑ ≤ eInducedLpNorm V u μ x * eInducedLpNorm W v μ x' := by
  let p : ℝ := u.toReal
  let q : ℝ := v.toReal
  have hp : 0 < p := ENNReal.toReal_pos hu₀ hu_top
  have hq : 0 < q := ENNReal.toReal_pos hv₀ hv_top
  let s : ℝ := p * q / (p + q)
  have hs : 0 < s := by positivity
  have hpqs : Real.HolderTriple p q s := by
    refine ⟨?_, hp, hq⟩
    have hpq : p + q ≠ 0 := (add_pos hp hq).ne'
    have hp0 : p ≠ 0 := hp.ne'
    have hq0 : q ≠ 0 := hq.ne'
    dsimp [s]
    field_simp
    ring
  have h_ae : ∀ᵐ ω ∂μ, ‖x' x‖ₑ ^ s ≤ (‖V ω x‖ₑ * ‖W ω x'‖ₑ) ^ s := by
    filter_upwards [hpair] with ω hω
    refine ENNReal.rpow_le_rpow ?_ hs.le
    calc
      ‖x' x‖ₑ = ‖(W ω x') (V ω x)‖ₑ := by rw [hω]
      _ ≤ ‖W ω x'‖ₑ * ‖V ω x‖ₑ := ContinuousLinearMap.le_opENorm (W ω x') (V ω x)
      _ = ‖V ω x‖ₑ * ‖W ω x'‖ₑ := mul_comm _ _
  have hVx : AEStronglyMeasurable (fun ω ↦ V ω x) μ := aeStrongOpMeasurable_iff.mp hV x
  have hWx' : AEStronglyMeasurable (fun ω ↦ W ω x') μ := aeStrongOpMeasurable_iff.mp hW x'
  calc
    ‖x' x‖ₑ = (‖x' x‖ₑ ^ s) ^ (1 / s) := by
      rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ hs.ne', ENNReal.rpow_one]
    _ = (∫⁻ _, ‖x' x‖ₑ ^ s ∂μ) ^ (1 / s) := by simp [measure_univ]
    _ ≤ (∫⁻ ω, (‖V ω x‖ₑ * ‖W ω x'‖ₑ) ^ s ∂μ) ^ (1 / s) :=
      ENNReal.rpow_le_rpow (lintegral_mono_ae h_ae) (by positivity)
    _ ≤ (∫⁻ ω, ‖V ω x‖ₑ ^ p ∂μ) ^ (1 / p) * (∫⁻ ω, ‖W ω x'‖ₑ ^ q ∂μ) ^ (1 / q) :=
      ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hpqs μ hVx.eNorm hWx'.eNorm
    _ = eInducedLpNorm V u μ x * eInducedLpNorm W v μ x' := by
      rw [eInducedLpNorm_def, eInducedLpNorm_def,
        eLpNorm_eq_eLpNorm' hu₀ hu_top hVx, eLpNorm_eq_eLpNorm' hv₀ hv_top hWx']
      simp [eLpNorm'_eq_lintegral_eNorm, p, q]

/-- **Probability-Space Operator-Duality Inequality**: Let `(Ω, μ)` be a probability space, and let
`V : Ω → X →L[𝕜] Y` and `W : Ω → StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y` be `μ`-a.e. strong-operator
measurable operator fields satisfying `(W ω x') (V ω x) = x' x` for `μ`-a.e. `ω` (for instance,
`W ω = ((V ω)⁻¹)^*`). Then for all exponents `u, v : ℝ≥0∞` with `u ≠ 0` and `v ≠ 0`,
`‖x' x‖ₑ ≤ eInducedLpNorm V u μ x * eInducedLpNorm W v μ x'`. -/
theorem enorm_apply_le_eInducedLpNorm_mul {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Ω → X →L[𝕜] Y} {W : Ω → StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y}
    (hV : AEStrongOpMeasurable V μ) (hW : AEStrongOpMeasurable W μ)
    {x : X} {x' : StrongDual 𝕜 X}
    (hpair : ∀ᵐ ω ∂μ, (W ω x') (V ω x) = x' x)
    {u v : ℝ≥0∞} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖x' x‖ₑ ≤ eInducedLpNorm V u μ x * eInducedLpNorm W v μ x' := by
  let u' : ℝ≥0∞ := min u 1
  let v' : ℝ≥0∞ := min v 1
  have hu'₀ : u' ≠ 0 := by simp [u', hu]
  have hu'_top : u' ≠ ∞ := ((min_le_right u 1).trans_lt ENNReal.one_lt_top).ne
  have hv'₀ : v' ≠ 0 := by simp [v', hv]
  have hv'_top : v' ≠ ∞ := ((min_le_right v 1).trans_lt ENNReal.one_lt_top).ne
  calc
    ‖x' x‖ₑ ≤ eInducedLpNorm V u' μ x * eInducedLpNorm W v' μ x' :=
      enorm_apply_le_eInducedLpNorm_mul_finite hV hW hpair hu'₀ hu'_top hv'₀ hv'_top
    _ ≤ eInducedLpNorm V u μ x * eInducedLpNorm W v μ x' :=
      mul_le_mul' (eInducedLpNorm_mono_exponent V (min_le_left u 1) μ x)
        (eInducedLpNorm_mono_exponent W (min_le_left v 1) μ x')

/-- **Dual Bound on Probability Spaces**: Under a.e. dual-pairing compatibility
`∀ x : X, ∀ᵐ ω ∂μ, (W ω x') (V ω x) = x' x`, the dual norm of `eInducedLpNorm V u μ` is bounded by
`eInducedLpNorm W v μ` for all `u, v ∈ (0, ∞]`. -/
theorem eDualNorm_eInducedLpNorm_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Ω → X →L[𝕜] Y} {W : Ω → StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y}
    (hV : AEStrongOpMeasurable V μ) (hW : AEStrongOpMeasurable W μ)
    (x' : StrongDual 𝕜 X)
    (hpair : ∀ x : X, ∀ᵐ ω ∂μ, (W ω x') (V ω x) = x' x)
    {u v : ℝ≥0∞} (hu : u ≠ 0) (hv : v ≠ 0) :
    eDualNorm (eInducedLpNorm V u μ) x' ≤ eInducedLpNorm W v μ x' := by
  refine iSup₂_le fun x _ ↦ ENNReal.div_le_of_le_mul ?_
  rw [mul_comm]
  exact enorm_apply_le_eInducedLpNorm_mul hV hW (hpair x) hu hv

/-- **Predual Bound on Probability Spaces**: Under a.e. dual-pairing compatibility
`∀ x' : StrongDual 𝕜 X, ∀ᵐ ω ∂μ, (W ω x') (V ω x) = x' x`, the predual norm of
`eInducedLpNorm W v μ` is bounded by `eInducedLpNorm V u μ` for all `u, v ∈ (0, ∞]`. -/
theorem ePredualNorm_eInducedLpNorm_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Ω → X →L[𝕜] Y} {W : Ω → StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 Y}
    (hV : AEStrongOpMeasurable V μ) (hW : AEStrongOpMeasurable W μ)
    (x : X)
    (hpair : ∀ x' : StrongDual 𝕜 X, ∀ᵐ ω ∂μ, (W ω x') (V ω x) = x' x)
    {u v : ℝ≥0∞} (hu : u ≠ 0) (hv : v ≠ 0) :
    ePredualNorm (eInducedLpNorm W v μ) x ≤ eInducedLpNorm V u μ x := by
  refine iSup₂_le fun x' _ ↦ ENNReal.div_le_of_le_mul ?_
  exact enorm_apply_le_eInducedLpNorm_mul hV hW (hpair x') hu hv

end ProbabilityDuality

end NormedSpace
