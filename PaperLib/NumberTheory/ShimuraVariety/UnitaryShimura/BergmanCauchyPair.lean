/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial Bergman Weights, Hyperbolic Logarithmic Potentials, and Polydisc Cauchy Pairing

This module develops classical radial Bergman weights and hyperbolic logarithmic potentials on the
open unit disc together with discrete Cauchy-Schwarz pairing and polydisc rate inequalities:

1. Unit-disc radial Bergman weight `bergmanDiscWeight` ($1 - r^2$) and hyperbolic logarithmic
   potential `bergmanLogPotential` ($1 - \log(1 - r^2)$), normalized at the origin via
   `bergmanLogPotential_zero` and bounded on $[0, 1)$ via
   `bergmanDiscWeight_pos_and_potential_ge_one`.
2. Universal scalar logarithmic-product estimate `one_add_log_le_mul_bergmanLogPotential` showing
   $1 + \log K \le (1 + (1 - r^2) K)(1 - \log(1 - r^2))$ for $0 \le r < 1$ and $1 \le K$.
3. Polydisc regularized and shifted Bergman average operators `polydiscRegularizedRate` and
   `polydiscShiftedRate`, discrete finite-sum Cauchy-Schwarz inequality
   `finset_sum_mul_sq_le_sq_mul_sq`, and geometric-mean Bergman-Cauchy pairing bound
   `polydisc_bergman_cauchy_pair_le`.
4. Polydisc Bergman-Cauchy rate sandwich `polydisc_bergman_cauchy_rate_bounds` and closed
  evaluations over finite
   index sets `polydisc_rates_ground_fin2_zero_and_fin3_half`.

## Main declarations

- `BergmanCauchyPair.bergmanDiscWeight`
- `BergmanCauchyPair.bergmanLogPotential`
- `BergmanCauchyPair.bergmanLogPotential_zero`
- `BergmanCauchyPair.bergmanDiscWeight_pos_and_potential_ge_one`
- `BergmanCauchyPair.one_add_log_le_mul_bergmanLogPotential`
- `BergmanCauchyPair.polydiscRegularizedRate`
- `BergmanCauchyPair.polydiscShiftedRate`
- `BergmanCauchyPair.finset_sum_mul_sq_le_sq_mul_sq`
- `BergmanCauchyPair.polydisc_bergman_cauchy_pair_le`
-
  `BergmanCauchyPair.polydisc_bergman_cauchy_rate_bounds`
- `BergmanCauchyPair.polydisc_rates_ground_fin2_zero_and_fin3_half`
-/

public section

open Finset Complex
open scoped BigOperators Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair

/-! ### 0. Classical Unit-Disc Bergman Logarithmic Metric Factor -/

/-- Classical Bergman logarithmic metric factor `1 - log(1 - r²)` on the open unit disc
`|z| ≤ r`. -/
@[expose] noncomputable def bergmanLogWeight (r : ℝ) : ℝ :=
  1 - Real.log (1 - r ^ 2)

/-- Definitional unfolding of `bergmanLogWeight`. -/
theorem bergmanLogWeight_def (r : ℝ) :
    bergmanLogWeight r = 1 - Real.log (1 - r ^ 2) :=
  rfl

/-- Evaluation at the origin `r = 0`: `bergmanLogWeight 0 = 1`. -/
@[scoped simp]
theorem bergmanLogWeight_zero : bergmanLogWeight 0 = 1 := by
  rw [bergmanLogWeight_def]
  norm_num

/-- **Base-Case Positivity**: for every open-unit-disc radius `r ∈ [0, 1)`,
`1 ≤ bergmanLogWeight r`. -/
theorem one_le_bergmanLogWeight {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 ≤ bergmanLogWeight r := by
  rw [bergmanLogWeight_def]
  have h1mr : 0 < 1 - r ^ 2 := by nlinarith
  have hle1 : 1 - r ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
  have hlog_np : Real.log (1 - r ^ 2) ≤ 0 := by
    simpa using Real.log_le_log h1mr hle1
  linarith [hr0]

/-! ### 1. Radial Bergman Weight and Hyperbolic Logarithmic Potential on the Unit Disc -/

/-- Radial Bergman weight $1 - r^2$ associated with radius $r \in \mathbb{R}$ on the unit disc. -/
@[expose] noncomputable def bergmanDiscWeight (r : ℝ) : ℝ :=
  1 - r ^ 2

/-- Hyperbolic logarithmic potential $1 - \log(1 - r^2)$ for radial parameter $r \in \mathbb{R}$. -/
@[expose] noncomputable def bergmanLogPotential (r : ℝ) : ℝ :=
  1 - Real.log (1 - r ^ 2)

private theorem bergmanDiscWeight_zero_eq : bergmanDiscWeight 0 = 1 := by
  norm_num [bergmanDiscWeight]

private theorem bergmanDiscWeight_one_eq : bergmanDiscWeight 1 = 0 := by
  norm_num [bergmanDiscWeight]

private theorem bergmanLogPotential_one_eq : bergmanLogPotential 1 = 1 := by
  simp [bergmanLogPotential]

/-- At the origin $r = 0$, the hyperbolic logarithmic potential equals $1$. -/
@[scoped simp]
theorem bergmanLogPotential_zero : bergmanLogPotential 0 = 1 := by
  simp [bergmanLogPotential]

private theorem one_sub_sq_pos_of_nonneg_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < 1 - r ^ 2 := by
  have hsub : 0 < 1 - r := sub_pos.mpr hr1
  have hadd : 0 < 1 + r := by linarith
  have hprod : 0 < (1 - r) * (1 + r) := mul_pos hsub hadd
  have hfact : (1 - r) * (1 + r) = 1 - r ^ 2 := by ring
  linarith

private theorem one_sub_sq_le_one (r : ℝ) : 1 - r ^ 2 ≤ 1 := by
  have hsq : 0 ≤ r ^ 2 := sq_nonneg r
  linarith

private theorem bergmanDiscWeight_antitone_on_nonneg {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    bergmanDiscWeight r₂ ≤ bergmanDiscWeight r₁ := by
  unfold bergmanDiscWeight
  have hsum : 0 ≤ r₁ + r₂ := by linarith
  have hdiff : 0 ≤ r₂ - r₁ := sub_nonneg.mpr h12
  have hprod : 0 ≤ (r₂ - r₁) * (r₁ + r₂) := mul_nonneg hdiff hsum
  have hfact : (r₂ - r₁) * (r₁ + r₂) = r₂ ^ 2 - r₁ ^ 2 := by ring
  linarith

/-- On the half-open radial interval $[0, 1)$, the radial Bergman weight lies in $(0, 1]$ and the
hyperbolic logarithmic potential is bounded below by $1$. -/
theorem bergmanDiscWeight_pos_and_potential_ge_one (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < bergmanDiscWeight r ∧
      bergmanDiscWeight r ≤ 1 ∧
      1 ≤ bergmanLogPotential r := by
  have ht_pos : 0 < 1 - r ^ 2 := one_sub_sq_pos_of_nonneg_of_lt_one hr0 hr1
  have ht_le : 1 - r ^ 2 ≤ 1 := one_sub_sq_le_one r
  have hlog_nonpos : Real.log (1 - r ^ 2) ≤ 0 :=
    Real.log_nonpos (le_of_lt ht_pos) ht_le
  refine ⟨?_, ?_, ?_⟩
  · exact ht_pos
  · exact ht_le
  · unfold bergmanLogPotential
    linarith

private theorem bergmanLogPotential_pos_of_mem {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < bergmanLogPotential r := by
  have hge : 1 ≤ bergmanLogPotential r :=
    (bergmanDiscWeight_pos_and_potential_ge_one r hr0 hr1).2.2
  linarith

private theorem sqrt_bergmanLogPotential_ge_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 ≤ Real.sqrt (bergmanLogPotential r) := by
  have hge : 1 ≤ bergmanLogPotential r :=
    (bergmanDiscWeight_pos_and_potential_ge_one r hr0 hr1).2.2
  have hsqrt : Real.sqrt 1 ≤ Real.sqrt (bergmanLogPotential r) :=
    Real.sqrt_le_sqrt hge
  simpa using hsqrt

private theorem bergmanLogPotential_monotone_on_disc {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    bergmanLogPotential r₁ ≤ bergmanLogPotential r₂ := by
  have hr₁_lt : r₁ < 1 := lt_of_le_of_lt h12 hr₂
  have hr₂_nonneg : 0 ≤ r₂ := le_trans hr₁ h12
  have hw₂_pos : 0 < bergmanDiscWeight r₂ :=
    (bergmanDiscWeight_pos_and_potential_ge_one r₂ hr₂_nonneg hr₂).1
  have hw_le : bergmanDiscWeight r₂ ≤ bergmanDiscWeight r₁ :=
    bergmanDiscWeight_antitone_on_nonneg hr₁ h12
  have hlog : Real.log (bergmanDiscWeight r₂) ≤ Real.log (bergmanDiscWeight r₁) :=
    Real.log_le_log hw₂_pos hw_le
  unfold bergmanLogPotential bergmanDiscWeight at *
  linarith

/-! ### 2. Universal Scalar Hyperbolic-Logarithmic Product Inequality -/

private theorem scalar_one_add_log_le_of_mul_le_one {t K : ℝ}
    (ht_pos : 0 < t) (ht_le : t ≤ 1) (hK : 1 ≤ K) (htK : t * K ≤ 1) :
    1 + Real.log K ≤ (1 + t * K) * (1 - Real.log t) := by
  have hK_pos : 0 < K := by linarith
  have hK_ne : K ≠ 0 := ne_of_gt hK_pos
  have hinv_pos : 0 < K⁻¹ := inv_pos.mpr hK_pos
  have ht_le_inv : t ≤ K⁻¹ := by
    have hmul : (t * K) * K⁻¹ ≤ 1 * K⁻¹ :=
      mul_le_mul_of_nonneg_right htK (le_of_lt hinv_pos)
    have hcancel : (t * K) * K⁻¹ = t := by
      rw [mul_assoc, mul_inv_cancel₀ hK_ne, mul_one]
    linarith
  have hlog_cmp : Real.log t ≤ Real.log K⁻¹ := Real.log_le_log ht_pos ht_le_inv
  have hlog_inv : Real.log K⁻¹ = -Real.log K := Real.log_inv K
  have hbase : 1 + Real.log K ≤ 1 - Real.log t := by linarith
  have hlog_t_nonpos : Real.log t ≤ 0 := Real.log_nonpos (le_of_lt ht_pos) ht_le
  have hL_nonneg : 0 ≤ 1 - Real.log t := by linarith
  have htK_nonneg : 0 ≤ t * K := mul_nonneg (le_of_lt ht_pos) (le_of_lt hK_pos)
  have hextra : 0 ≤ (t * K) * (1 - Real.log t) := mul_nonneg htK_nonneg hL_nonneg
  have hexpand :
      (1 + t * K) * (1 - Real.log t) = (1 - Real.log t) + (t * K) * (1 - Real.log t) := by
    ring
  linarith

private theorem scalar_one_add_log_le_of_one_le_mul {t K : ℝ}
    (ht_pos : 0 < t) (ht_le : t ≤ 1) (hK : 1 ≤ K) (htK : 1 ≤ t * K) :
    1 + Real.log K ≤ (1 + t * K) * (1 - Real.log t) := by
  have hK_pos : 0 < K := by linarith
  have htK_pos : 0 < t * K := lt_of_lt_of_le zero_lt_one htK
  have hlog_ub : Real.log (t * K) ≤ t * K - 1 := Real.log_le_sub_one_of_pos htK_pos
  have hlog_add : Real.log (t * K) = Real.log t + Real.log K :=
    Real.log_mul (ne_of_gt ht_pos) (ne_of_gt hK_pos)
  have hlin : 1 + Real.log K ≤ t * K - Real.log t := by linarith
  have hlog_t_nonpos : Real.log t ≤ 0 := Real.log_nonpos (le_of_lt ht_pos) ht_le
  have hneg_log_nonneg : 0 ≤ -Real.log t := by linarith
  have hprod_nonneg : 0 ≤ (t * K) * (-Real.log t) :=
    mul_nonneg (le_of_lt htK_pos) hneg_log_nonneg
  have hexpand :
      (1 + t * K) * (1 - Real.log t) = (t * K - Real.log t) + 1 + (t * K) * (-Real.log t) := by
    ring
  linarith

/-- Universal scalar hyperbolic-logarithmic product bound: for every $r \in [0, 1)$ and $K \ge 1$,
$1 + \log K \le (1 + (1 - r^2) K)(1 - \log(1 - r^2))$. -/
theorem one_add_log_le_mul_bergmanLogPotential (r K : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hK : 1 ≤ K) :
    1 + Real.log K ≤ (1 + bergmanDiscWeight r * K) * bergmanLogPotential r := by
  have hb := bergmanDiscWeight_pos_and_potential_ge_one r hr0 hr1
  have ht_pos : 0 < bergmanDiscWeight r := hb.1
  have ht_le : bergmanDiscWeight r ≤ 1 := hb.2.1
  change 1 + Real.log K ≤ (1 + bergmanDiscWeight r * K) * (1 - Real.log (bergmanDiscWeight r))
  rcases le_total (bergmanDiscWeight r * K) 1 with htK | htK
  · exact scalar_one_add_log_le_of_mul_le_one ht_pos ht_le hK htK
  · exact scalar_one_add_log_le_of_one_le_mul ht_pos ht_le hK htK

private theorem summand_ge_one_add_log_div {R_ten K_ord m : ℕ} {r : ℝ}
    (hR : 1 ≤ R_ten) (hRK : R_ten ≤ K_ord) (hm : 1 ≤ m)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 + Real.log (K_ord : ℝ)) / (R_ten : ℝ) ≤
      (((m : ℝ) / (R_ten : ℝ)) + bergmanDiscWeight r * ((K_ord : ℝ) / (R_ten : ℝ))) *
        bergmanLogPotential r := by
  have hR_pos_nat : 0 < R_ten := Nat.lt_of_lt_of_le Nat.zero_lt_one hR
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR_pos_nat
  have hR_ne : (R_ten : ℝ) ≠ 0 := ne_of_gt hR_pos
  have hK_ge_one_nat : 1 ≤ K_ord := le_trans hR hRK
  have hK_ge_one : (1 : ℝ) ≤ (K_ord : ℝ) := Nat.one_le_cast.mpr hK_ge_one_nat
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hscalar :
      1 + Real.log (K_ord : ℝ) ≤
        (1 + bergmanDiscWeight r * (K_ord : ℝ)) * bergmanLogPotential r :=
    one_add_log_le_mul_bergmanLogPotential r (K_ord : ℝ) hr0 hr1 hK_ge_one
  have hdiv :
      (1 + Real.log (K_ord : ℝ)) / (R_ten : ℝ) ≤
        ((1 + bergmanDiscWeight r * (K_ord : ℝ)) * bergmanLogPotential r) / (R_ten : ℝ) :=
    div_le_div_of_nonneg_right hscalar (le_of_lt hR_pos)
  have hL_nonneg : 0 ≤ bergmanLogPotential r :=
    le_of_lt (bergmanLogPotential_pos_of_mem hr0 hr1)
  have hnum_le :
      (1 : ℝ) / (R_ten : ℝ) ≤ (m : ℝ) / (R_ten : ℝ) :=
    div_le_div_of_nonneg_right hm_ge_one (le_of_lt hR_pos)
  have hfactor_eq :
      ((1 + bergmanDiscWeight r * (K_ord : ℝ)) * bergmanLogPotential r) / (R_ten : ℝ) =
        (((1 : ℝ) / (R_ten : ℝ)) + bergmanDiscWeight r * ((K_ord : ℝ) / (R_ten : ℝ))) *
          bergmanLogPotential r := by
    field_simp [hR_ne]
  have hmono :
      (((1 : ℝ) / (R_ten : ℝ)) + bergmanDiscWeight r * ((K_ord : ℝ) / (R_ten : ℝ))) *
          bergmanLogPotential r ≤
        (((m : ℝ) / (R_ten : ℝ)) + bergmanDiscWeight r * ((K_ord : ℝ) / (R_ten : ℝ))) *
          bergmanLogPotential r := by
    apply mul_le_mul_of_nonneg_right _ hL_nonneg
    linarith
  linarith

/-! ### 3. Polydisc Bergman Rate Operators and Discrete Cauchy-Schwarz Pairing -/

/-- Polydisc regularized Bergman rate over a finite mode set $\Phi$. -/
@[expose] noncomputable def polydiscRegularizedRate {ι : Type*} (Φ : Finset ι)
    (R_ten K_ord : ℕ) (ν : ι → ℕ) (rad : ι → ℝ) : ℝ :=
  (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ,
    (((ν σ : ℝ) / (R_ten : ℝ)) + bergmanDiscWeight (rad σ) * ((K_ord : ℝ) / (R_ten : ℝ))) *
      bergmanLogPotential (rad σ)

/-- Polydisc shifted Bergman upper rate augmenting `polydiscRegularizedRate` by the reciprocal
square-root potential shift. -/
@[expose] noncomputable def polydiscShiftedRate {ι : Type*} (Φ : Finset ι)
    (R_ten K_ord : ℕ) (ν : ι → ℕ) (rad : ι → ℝ) : ℝ :=
  polydiscRegularizedRate Φ R_ten K_ord ν rad + (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ,
    ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (bergmanLogPotential (rad σ))

private theorem finset_lagrange_inner {ι : Type*} (Φ : Finset ι) (f g : ι → ℝ) (σ : ι) :
    ∑ τ ∈ Φ, (f σ * g τ - f τ * g σ) ^ 2 =
      f σ ^ 2 * (∑ τ ∈ Φ, g τ ^ 2) + (∑ τ ∈ Φ, f τ ^ 2) * g σ ^ 2 -
        (2 * (f σ * g σ)) * (∑ τ ∈ Φ, f τ * g τ) := by
  have hpoint :
      ∀ τ ∈ Φ,
        (f σ * g τ - f τ * g σ) ^ 2 =
          (f σ ^ 2 * g τ ^ 2 + f τ ^ 2 * g σ ^ 2) - (2 * (f σ * g σ)) * (f τ * g τ) := by
    intro τ _
    ring
  rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]

private theorem finset_lagrange_identity {ι : Type*} (Φ : Finset ι) (f g : ι → ℝ) :
    ∑ σ ∈ Φ, ∑ τ ∈ Φ, (f σ * g τ - f τ * g σ) ^ 2 =
      2 * ((∑ σ ∈ Φ, f σ ^ 2) * (∑ τ ∈ Φ, g τ ^ 2) - (∑ σ ∈ Φ, f σ * g σ) ^ 2) := by
  have hinner :
      ∀ σ ∈ Φ,
        ∑ τ ∈ Φ, (f σ * g τ - f τ * g σ) ^ 2 =
          f σ ^ 2 * (∑ τ ∈ Φ, g τ ^ 2) + (∑ τ ∈ Φ, f τ ^ 2) * g σ ^ 2 -
            (2 * (f σ * g σ)) * (∑ τ ∈ Φ, f τ * g τ) := by
    intro σ _
    exact finset_lagrange_inner Φ f g σ
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- Discrete Cauchy-Schwarz inequality over an arbitrary finite index set $\Phi$:
$(\sum_{\sigma \in \Phi} f(\sigma) g(\sigma))^2 \le
(\sum_{\sigma \in \Phi} f(\sigma)^2)(\sum_{\sigma \in \Phi} g(\sigma)^2)$. -/
theorem finset_sum_mul_sq_le_sq_mul_sq {ι : Type*} (Φ : Finset ι) (f g : ι → ℝ) :
    (∑ σ ∈ Φ, f σ * g σ) ^ 2 ≤ (∑ σ ∈ Φ, f σ ^ 2) * (∑ σ ∈ Φ, g σ ^ 2) := by
  have hnonneg : 0 ≤ ∑ σ ∈ Φ, ∑ τ ∈ Φ, (f σ * g τ - f τ * g σ) ^ 2 := by
    apply Finset.sum_nonneg
    intro σ _
    apply Finset.sum_nonneg
    intro τ _
    exact sq_nonneg (f σ * g τ - f τ * g σ)
  have hid := finset_lagrange_identity Φ f g
  linarith

private theorem finset_card_inv_mul_sum_ge_of_pointwise {ι : Type*}
    {Φ : Finset ι} (hΦ : Φ.Nonempty) {c : ℝ} {h : ι → ℝ}
    (hpt : ∀ σ ∈ Φ, c ≤ h σ) :
    c ≤ (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ, h σ := by
  have hcard_pos_nat : 0 < Φ.card := Finset.card_pos.mpr hΦ
  have hcard_pos : (0 : ℝ) < (Φ.card : ℝ) := Nat.cast_pos.mpr hcard_pos_nat
  have hcard_ne : (Φ.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hsum_ge : ∑ _σ ∈ Φ, c ≤ ∑ σ ∈ Φ, h σ := Finset.sum_le_sum hpt
  have hconst : ∑ _σ ∈ Φ, c = (Φ.card : ℝ) * c := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hmul :
      (Φ.card : ℝ)⁻¹ * ((Φ.card : ℝ) * c) ≤ (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ, h σ := by
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hcard_pos))
    linarith
  have hleft : (Φ.card : ℝ)⁻¹ * ((Φ.card : ℝ) * c) = c := by
    rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
  linarith

private theorem regular_summand_ge_one_div {R_ten K_ord m : ℕ} {r : ℝ}
    (hR : 1 ≤ R_ten) (hm : 1 ≤ m) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 : ℝ) / (R_ten : ℝ) ≤
      (((m : ℝ) / (R_ten : ℝ)) + bergmanDiscWeight r * ((K_ord : ℝ) / (R_ten : ℝ))) *
        bergmanLogPotential r := by
  have hR_pos_nat : 0 < R_ten := Nat.lt_of_lt_of_le Nat.zero_lt_one hR
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR_pos_nat
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hm_div : (1 : ℝ) / (R_ten : ℝ) ≤ (m : ℝ) / (R_ten : ℝ) :=
    div_le_div_of_nonneg_right hm_ge (le_of_lt hR_pos)
  have hb := bergmanDiscWeight_pos_and_potential_ge_one r hr0 hr1
  have hw_nonneg : 0 ≤ bergmanDiscWeight r := le_of_lt hb.1
  have hL_ge_one : 1 ≤ bergmanLogPotential r := hb.2.2
  have hK_nonneg : (0 : ℝ) ≤ (K_ord : ℝ) / (R_ten : ℝ) := by positivity
  have hterm_nonneg : 0 ≤ bergmanDiscWeight r * ((K_ord : ℝ) / (R_ten : ℝ)) :=
    mul_nonneg hw_nonneg hK_nonneg
  have hbase_ge :
      (1 : ℝ) / (R_ten : ℝ) ≤
        ((m : ℝ) / (R_ten : ℝ)) + bergmanDiscWeight r * ((K_ord : ℝ) / (R_ten : ℝ)) := by
    linarith
  have hone_div_pos : (0 : ℝ) < (1 : ℝ) / (R_ten : ℝ) := one_div_pos.mpr hR_pos
  have hbase_nonneg :
      0 ≤ ((m : ℝ) / (R_ten : ℝ)) + bergmanDiscWeight r * ((K_ord : ℝ) / (R_ten : ℝ)) := by
    linarith
  have hmul :
      ((m : ℝ) / (R_ten : ℝ) + bergmanDiscWeight r * ((K_ord : ℝ) / (R_ten : ℝ))) * 1 ≤
        (((m : ℝ) / (R_ten : ℝ)) + bergmanDiscWeight r * ((K_ord : ℝ) / (R_ten : ℝ))) *
          bergmanLogPotential r :=
    mul_le_mul_of_nonneg_left hL_ge_one hbase_nonneg
  linarith

private theorem polydiscRegularizedRate_ge_one_div
    {ι : Type*} (Φ : Finset ι) (hΦ : Φ.Nonempty)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten)
    (ν : ι → ℕ) (hν : ∀ σ ∈ Φ, 1 ≤ ν σ)
    (rad : ι → ℝ) (hrad : ∀ σ ∈ Φ, 0 ≤ rad σ ∧ rad σ < 1) :
    (1 : ℝ) / (R_ten : ℝ) ≤ polydiscRegularizedRate Φ R_ten K_ord ν rad := by
  unfold polydiscRegularizedRate
  apply finset_card_inv_mul_sum_ge_of_pointwise hΦ
  intro σ hσ
  exact regular_summand_ge_one_div hR (hν σ hσ) (hrad σ hσ).1 (hrad σ hσ).2

private theorem polydiscRegularizedRate_nonneg
    {ι : Type*} (Φ : Finset ι) (hΦ : Φ.Nonempty)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten)
    (ν : ι → ℕ) (hν : ∀ σ ∈ Φ, 1 ≤ ν σ)
    (rad : ι → ℝ) (hrad : ∀ σ ∈ Φ, 0 ≤ rad σ ∧ rad σ < 1) :
    0 ≤ polydiscRegularizedRate Φ R_ten K_ord ν rad := by
  have hge : (1 : ℝ) / (R_ten : ℝ) ≤ polydiscRegularizedRate Φ R_ten K_ord ν rad :=
    polydiscRegularizedRate_ge_one_div Φ hΦ hR ν hν rad hrad
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hR)
  have hdiv_pos : (0 : ℝ) < (1 : ℝ) / (R_ten : ℝ) := one_div_pos.mpr hR_pos
  linarith

private theorem polydiscRegularizedRate_le_shiftedRate
    {ι : Type*} (Φ : Finset ι) (R_ten K_ord : ℕ) (ν : ι → ℕ) (rad : ι → ℝ) :
    polydiscRegularizedRate Φ R_ten K_ord ν rad ≤
      polydiscShiftedRate Φ R_ten K_ord ν rad := by
  unfold polydiscShiftedRate
  have hshift_nonneg :
      0 ≤ (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ,
        ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (bergmanLogPotential (rad σ)) := by
    apply mul_nonneg
    · positivity
    · apply Finset.sum_nonneg
      intro σ _
      positivity
  linarith

private theorem polydiscRegularizedRate_ge_one_add_log_div
    {ι : Type*} (Φ : Finset ι) (hΦ : Φ.Nonempty)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hRK : R_ten ≤ K_ord)
    (ν : ι → ℕ) (hν : ∀ σ ∈ Φ, 1 ≤ ν σ)
    (rad : ι → ℝ) (hrad : ∀ σ ∈ Φ, 0 ≤ rad σ ∧ rad σ < 1) :
    (1 + Real.log (K_ord : ℝ)) / (R_ten : ℝ) ≤
      polydiscRegularizedRate Φ R_ten K_ord ν rad := by
  unfold polydiscRegularizedRate
  apply finset_card_inv_mul_sum_ge_of_pointwise hΦ
  intro σ hσ
  exact summand_ge_one_add_log_div hR hRK (hν σ hσ) (hrad σ hσ).1 (hrad σ hσ).2

private theorem pointwise_cauchy_summand_bound {R_ten K_ord m : ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ((K_ord : ℝ) / (R_ten : ℝ)) * Real.sqrt (bergmanDiscWeight r) ≤
      Real.sqrt ((((m : ℝ) / (R_ten : ℝ)) + bergmanDiscWeight r * ((K_ord : ℝ) / (R_ten : ℝ))) *
          bergmanLogPotential r) *
        Real.sqrt (((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (bergmanLogPotential r)) := by
  set q : ℝ := (K_ord : ℝ) / (R_ten : ℝ)
  set w : ℝ := bergmanDiscWeight r
  set L : ℝ := bergmanLogPotential r
  set u : ℝ := (((m : ℝ) / (R_ten : ℝ)) + w * q) * L
  set v : ℝ := q / Real.sqrt L
  have hb := bergmanDiscWeight_pos_and_potential_ge_one r hr0 hr1
  have hw_nonneg : 0 ≤ w := le_of_lt hb.1
  have hL_ge_one : 1 ≤ L := hb.2.2
  have hL_nonneg : 0 ≤ L := by linarith
  have hsqrtL_ge_one : 1 ≤ Real.sqrt L := sqrt_bergmanLogPotential_ge_one hr0 hr1
  have hsqrtL_pos : 0 < Real.sqrt L := by linarith
  have hsqrtL_ne : Real.sqrt L ≠ 0 := ne_of_gt hsqrtL_pos
  have hq_nonneg : 0 ≤ q := by positivity
  have hm_div_nonneg : 0 ≤ (m : ℝ) / (R_ten : ℝ) := by positivity
  have hu_nonneg : 0 ≤ u :=
    mul_nonneg (add_nonneg hm_div_nonneg (mul_nonneg hw_nonneg hq_nonneg)) hL_nonneg
  have hv_nonneg : 0 ≤ v := div_nonneg hq_nonneg (le_of_lt hsqrtL_pos)
  have hv_cancel : v * Real.sqrt L = q := div_mul_cancel₀ q hsqrtL_ne
  have hsqrtL_le_L : Real.sqrt L ≤ L := by
    have hmul : Real.sqrt L * 1 ≤ Real.sqrt L * Real.sqrt L :=
      mul_le_mul_of_nonneg_left hsqrtL_ge_one (le_of_lt hsqrtL_pos)
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_nonneg
    linarith
  have hw_sq : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw_nonneg
  have hlhs_sq : (q * Real.sqrt w) ^ 2 = (w * q * v) * Real.sqrt L := by
    calc
      (q * Real.sqrt w) ^ 2 = Real.sqrt w ^ 2 * (q * q) := by ring
      _ = w * (q * (v * Real.sqrt L)) := by rw [hw_sq, hv_cancel]
      _ = (w * q * v) * Real.sqrt L := by ring
  have hwqv_nonneg : 0 ≤ w * q * v := mul_nonneg (mul_nonneg hw_nonneg hq_nonneg) hv_nonneg
  have hstep1 : (w * q * v) * Real.sqrt L ≤ (w * q * v) * L :=
    mul_le_mul_of_nonneg_left hsqrtL_le_L hwqv_nonneg
  have hstep2 : (w * q * v) * L ≤ u * v := by
    have hdiff : u * v - (w * q * v) * L = ((m : ℝ) / (R_ten : ℝ)) * L * v := by
      dsimp [u]
      ring
    have hrem : 0 ≤ ((m : ℝ) / (R_ten : ℝ)) * L * v :=
      mul_nonneg (mul_nonneg hm_div_nonneg hL_nonneg) hv_nonneg
    linarith
  have hsq_le : (q * Real.sqrt w) ^ 2 ≤ u * v := by linarith
  have hlhs_nonneg : 0 ≤ q * Real.sqrt w := mul_nonneg hq_nonneg (Real.sqrt_nonneg w)
  calc
    q * Real.sqrt w = Real.sqrt ((q * Real.sqrt w) ^ 2) := (Real.sqrt_sq hlhs_nonneg).symm
    _ ≤ Real.sqrt (u * v) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt u * Real.sqrt v := Real.sqrt_mul hu_nonneg v

/-- Polydisc Bergman-Cauchy pairing bound: the finite-mode average of the scaled square-root
radial Bergman weight $\frac{K_{\mathrm{ord}}}{R_{\mathrm{ten}}} \sqrt{1 - \mathrm{rad}(\sigma)^2}$
is bounded above by the geometric mean of `polydiscRegularizedRate` and `polydiscShiftedRate`. -/
theorem polydisc_bergman_cauchy_pair_le
    {ι : Type*} (Φ : Finset ι) (hΦ : Φ.Nonempty)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hRK : R_ten ≤ K_ord)
    (ν : ι → ℕ) (hν : ∀ σ ∈ Φ, 1 ≤ ν σ)
    (rad : ι → ℝ) (hrad : ∀ σ ∈ Φ, 0 ≤ rad σ ∧ rad σ < 1) :
    (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ,
        ((K_ord : ℝ) / (R_ten : ℝ)) * Real.sqrt (bergmanDiscWeight (rad σ)) ≤
      Real.sqrt (polydiscRegularizedRate Φ R_ten K_ord ν rad *
        polydiscShiftedRate Φ R_ten K_ord ν rad) := by
  have hK_ge_one : 1 ≤ K_ord := le_trans hR hRK
  have hK_pos : (0 : ℝ) < (K_ord : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hK_ge_one)
  set u : ι → ℝ := fun σ =>
    (((ν σ : ℝ) / (R_ten : ℝ)) + bergmanDiscWeight (rad σ) * ((K_ord : ℝ) / (R_ten : ℝ))) *
      bergmanLogPotential (rad σ)
  set v : ι → ℝ := fun σ =>
    ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (bergmanLogPotential (rad σ))
  have hsum_le :
      ∑ σ ∈ Φ, ((K_ord : ℝ) / (R_ten : ℝ)) * Real.sqrt (bergmanDiscWeight (rad σ)) ≤
        ∑ σ ∈ Φ, Real.sqrt (u σ) * Real.sqrt (v σ) := by
    apply Finset.sum_le_sum
    intro σ hσ
    exact pointwise_cauchy_summand_bound (hrad σ hσ).1 (hrad σ hσ).2
  have hsum_nonneg :
      0 ≤ ∑ σ ∈ Φ, ((K_ord : ℝ) / (R_ten : ℝ)) * Real.sqrt (bergmanDiscWeight (rad σ)) := by
    apply Finset.sum_nonneg
    intro σ _
    have hq_nonneg : 0 ≤ (K_ord : ℝ) / (R_ten : ℝ) :=
      div_nonneg (le_of_lt hK_pos) (Nat.cast_nonneg R_ten)
    exact mul_nonneg hq_nonneg (Real.sqrt_nonneg (bergmanDiscWeight (rad σ)))
  have hsq_step :
      (∑ σ ∈ Φ, ((K_ord : ℝ) / (R_ten : ℝ)) * Real.sqrt (bergmanDiscWeight (rad σ))) ^ 2 ≤
        (∑ σ ∈ Φ, Real.sqrt (u σ) * Real.sqrt (v σ)) ^ 2 :=
    pow_le_pow_left₀ hsum_nonneg hsum_le 2
  have hcs := finset_sum_mul_sq_le_sq_mul_sq Φ (fun σ => Real.sqrt (u σ)) (fun σ => Real.sqrt (v σ))
  have hu_sq : ∑ σ ∈ Φ, Real.sqrt (u σ) ^ 2 = ∑ σ ∈ Φ, u σ := by
    apply Finset.sum_congr rfl
    intro σ hσ
    have hpos_L : 0 ≤ bergmanLogPotential (rad σ) :=
      le_of_lt (bergmanLogPotential_pos_of_mem (hrad σ hσ).1 (hrad σ hσ).2)
    have hw_pos : 0 ≤ bergmanDiscWeight (rad σ) :=
      le_of_lt (bergmanDiscWeight_pos_and_potential_ge_one (rad σ) (hrad σ hσ).1 (hrad σ hσ).2).1
    have hu_nn : 0 ≤ u σ := by
      dsimp [u]
      positivity
    exact Real.sq_sqrt hu_nn
  have hv_sq : ∑ σ ∈ Φ, Real.sqrt (v σ) ^ 2 = ∑ σ ∈ Φ, v σ := by
    apply Finset.sum_congr rfl
    intro σ _
    have hv_nn : 0 ≤ v σ := by
      dsimp [v]
      positivity
    exact Real.sq_sqrt hv_nn
  have hprod_sum :
      (∑ σ ∈ Φ, ((K_ord : ℝ) / (R_ten : ℝ)) * Real.sqrt (bergmanDiscWeight (rad σ))) ^ 2 ≤
        (∑ σ ∈ Φ, u σ) * (∑ σ ∈ Φ, v σ) := by
    rw [hu_sq, hv_sq] at hcs
    exact le_trans hsq_step hcs
  have hinv_sq_nonneg : 0 ≤ ((Φ.card : ℝ)⁻¹) ^ 2 := sq_nonneg (Φ.card : ℝ)⁻¹
  have hscaled :
      ((Φ.card : ℝ)⁻¹ *
          ∑ σ ∈ Φ, ((K_ord : ℝ) / (R_ten : ℝ)) * Real.sqrt (bergmanDiscWeight (rad σ))) ^ 2 ≤
        polydiscRegularizedRate Φ R_ten K_ord ν rad * ((Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ, v σ) := by
    have hmul := mul_le_mul_of_nonneg_left hprod_sum hinv_sq_nonneg
    have hrew_l :
        ((Φ.card : ℝ)⁻¹) ^ 2 *
            (∑ σ ∈ Φ, ((K_ord : ℝ) / (R_ten : ℝ)) * Real.sqrt (bergmanDiscWeight (rad σ))) ^ 2 =
          ((Φ.card : ℝ)⁻¹ *
            ∑ σ ∈ Φ, ((K_ord : ℝ) / (R_ten : ℝ)) * Real.sqrt (bergmanDiscWeight (rad σ))) ^ 2 := by
      ring
    have hrew_r :
        ((Φ.card : ℝ)⁻¹) ^ 2 * ((∑ σ ∈ Φ, u σ) * (∑ σ ∈ Φ, v σ)) =
          polydiscRegularizedRate Φ R_ten K_ord ν rad * ((Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ, v σ) := by
      unfold polydiscRegularizedRate
      dsimp [u]
      ring
    linarith
  have hRc_nonneg : 0 ≤ polydiscRegularizedRate Φ R_ten K_ord ν rad :=
    polydiscRegularizedRate_nonneg Φ hΦ hR ν hν rad hrad
  have hv_le_Bs :
      (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ, v σ ≤ polydiscShiftedRate Φ R_ten K_ord ν rad := by
    unfold polydiscShiftedRate
    dsimp [v]
    linarith
  have hRc_Bs :
      polydiscRegularizedRate Φ R_ten K_ord ν rad * ((Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ, v σ) ≤
        polydiscRegularizedRate Φ R_ten K_ord ν rad *
          polydiscShiftedRate Φ R_ten K_ord ν rad :=
    mul_le_mul_of_nonneg_left hv_le_Bs hRc_nonneg
  have hlhs_nn :
      0 ≤ (Φ.card : ℝ)⁻¹ *
        ∑ σ ∈ Φ, ((K_ord : ℝ) / (R_ten : ℝ)) * Real.sqrt (bergmanDiscWeight (rad σ)) :=
    mul_nonneg (by positivity) hsum_nonneg
  have hfinal_sq :
      ((Φ.card : ℝ)⁻¹ *
          ∑ σ ∈ Φ, ((K_ord : ℝ) / (R_ten : ℝ)) * Real.sqrt (bergmanDiscWeight (rad σ))) ^ 2 ≤
        polydiscRegularizedRate Φ R_ten K_ord ν rad *
          polydiscShiftedRate Φ R_ten K_ord ν rad :=
    le_trans hscaled hRc_Bs
  calc
    (Φ.card : ℝ)⁻¹ *
        ∑ σ ∈ Φ, ((K_ord : ℝ) / (R_ten : ℝ)) * Real.sqrt (bergmanDiscWeight (rad σ)) =
        Real.sqrt (((Φ.card : ℝ)⁻¹ *
          ∑ σ ∈ Φ, ((K_ord : ℝ) / (R_ten : ℝ)) * Real.sqrt (bergmanDiscWeight (rad σ))) ^ 2) :=
      (Real.sqrt_sq hlhs_nn).symm
    _ ≤ Real.sqrt (polydiscRegularizedRate Φ R_ten K_ord ν rad *
          polydiscShiftedRate Φ R_ten K_ord ν rad) :=
      Real.sqrt_le_sqrt hfinal_sq

/-! ### 4. Main Polydisc Bergman-Cauchy Rate Sandwich -/

/-- Polydisc Bergman-Cauchy rate inequality bounding the regularized rate $R_c$, the shifted rate
$B_s$, and the logarithmic order ratio $(1 + \log K_{\mathrm{ord}}) / R_{\mathrm{ten}}$ by the
quadratic-geometric envelope $2 R_c + 2 \sqrt{R_c B_s}$. -/
theorem polydisc_bergman_cauchy_rate_bounds
    {ι : Type*} (Φ : Finset ι) (hΦ : Φ.Nonempty)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hRK : R_ten ≤ K_ord)
    (ν : ι → ℕ) (hν : ∀ σ ∈ Φ, 1 ≤ ν σ)
    (rad : ι → ℝ) (hrad : ∀ σ ∈ Φ, 0 ≤ rad σ ∧ rad σ < 1) :
    let R_c : ℝ := (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ,
      (((ν σ : ℝ) / (R_ten : ℝ)) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
        (1 - Real.log (1 - (rad σ) ^ 2))
    let B_s : ℝ := R_c + (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ,
      ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (1 - Real.log (1 - (rad σ) ^ 2))
    (1 : ℝ) / (R_ten : ℝ) ≤ R_c ∧
      R_c ≤ B_s ∧
      (1 + Real.log (K_ord : ℝ)) / (R_ten : ℝ) ≤ 2 * R_c + 2 * Real.sqrt (R_c * B_s) := by
  intro R_c B_s
  have hRc_eq : R_c = polydiscRegularizedRate Φ R_ten K_ord ν rad := rfl
  have hBs_eq : B_s = polydiscShiftedRate Φ R_ten K_ord ν rad := rfl
  have hpart1 : (1 : ℝ) / (R_ten : ℝ) ≤ R_c := by
    rw [hRc_eq]
    exact polydiscRegularizedRate_ge_one_div Φ hΦ hR ν hν rad hrad
  have hpart2 : R_c ≤ B_s := by
    rw [hRc_eq, hBs_eq]
    exact polydiscRegularizedRate_le_shiftedRate Φ R_ten K_ord ν rad
  have hRc_nonneg : 0 ≤ R_c := by
    rw [hRc_eq]
    exact polydiscRegularizedRate_nonneg Φ hΦ hR ν hν rad hrad
  have hlog_le_Rc : (1 + Real.log (K_ord : ℝ)) / (R_ten : ℝ) ≤ R_c := by
    rw [hRc_eq]
    exact polydiscRegularizedRate_ge_one_add_log_div Φ hΦ hR hRK ν hν rad hrad
  have hsqrt_nonneg : 0 ≤ Real.sqrt (R_c * B_s) := Real.sqrt_nonneg (R_c * B_s)
  have hpart3 :
      (1 + Real.log (K_ord : ℝ)) / (R_ten : ℝ) ≤ 2 * R_c + 2 * Real.sqrt (R_c * B_s) := by
    linarith
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### 5. Closed Ground Realizations and Hypothesis-Sharpness Witnesses -/

private theorem ground_fin2_regularized_eq :
    polydiscRegularizedRate (Finset.univ : Finset (Fin 2)) 2 4
        (fun i => i.val + 1) (Function.const (Fin 2) 0) = 11 / 4 := by
  unfold polydiscRegularizedRate
  rw [Fin.sum_univ_two]
  simp [bergmanDiscWeight_zero_eq, bergmanLogPotential_zero]
  norm_num

private theorem ground_fin2_shifted_eq :
    polydiscShiftedRate (Finset.univ : Finset (Fin 2)) 2 4
        (fun i => i.val + 1) (Function.const (Fin 2) 0) = 19 / 4 := by
  unfold polydiscShiftedRate
  rw [ground_fin2_regularized_eq, Fin.sum_univ_two]
  simp [bergmanLogPotential_zero]
  norm_num

private theorem ground_fin3_half_eq :
    polydiscRegularizedRate (Finset.univ : Finset (Fin 3)) 1 4
        (Function.const (Fin 3) 1) (Function.const (Fin 3) (1 / 2)) =
      4 * (1 - Real.log (3 / 4)) := by
  unfold polydiscRegularizedRate bergmanDiscWeight bergmanLogPotential
  rw [Fin.sum_univ_three]
  simp only [Finset.card_univ, Fintype.card_fin, Function.const_apply]
  norm_num
  ring

/-- Closed evaluations of `polydiscRegularizedRate` and `polydiscShiftedRate` over `Fin 2` at
radius $r = 0$ and over `Fin 3` at radius $r = 1 / 2$. -/
theorem polydisc_rates_ground_fin2_zero_and_fin3_half :
    polydiscRegularizedRate (Finset.univ : Finset (Fin 2)) 2 4
        (fun i => i.val + 1) (Function.const (Fin 2) 0) = 11 / 4 ∧
      polydiscShiftedRate (Finset.univ : Finset (Fin 2)) 2 4
        (fun i => i.val + 1) (Function.const (Fin 2) 0) = 19 / 4 ∧
      polydiscRegularizedRate (Finset.univ : Finset (Fin 3)) 1 4
        (Function.const (Fin 3) 1) (Function.const (Fin 3) (1 / 2)) =
        4 * (1 - Real.log (3 / 4)) :=
  ⟨ground_fin2_regularized_eq, ground_fin2_shifted_eq, ground_fin3_half_eq⟩

private theorem zero_mult_regularized_eq_zero :
    polydiscRegularizedRate ({0} : Finset (Fin 1)) 2 0
        (Function.const (Fin 1) 0) (Function.const (Fin 1) 0) = 0 := by
  unfold polydiscRegularizedRate
  simp [bergmanDiscWeight_zero_eq, bergmanLogPotential_zero]

private theorem subcritical_order_log_neg :
    (1 + Real.log (1 / 8 : ℝ)) / (2 : ℝ) < 0 := by
  have hhalf : Real.log (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have hpow : ((1 / 2 : ℝ) ^ (3 : ℕ)) = (1 / 8 : ℝ) := by norm_num
  have hlog8 : Real.log (1 / 8 : ℝ) = 3 * Real.log (1 / 2 : ℝ) := by
    rw [← hpow, Real.log_pow]
    norm_num
  linarith

/-- Hypothesis-sharpness witnesses: at the unit-circle boundary $r = 1$ the radial Bergman weight
vanishes (`bergmanDiscWeight 1 = 0`), dropping `ν = 0` at $K_{\mathrm{ord}} = 0$ and
$R_{\mathrm{ten}} = 2$ makes `polydiscRegularizedRate` vanish strictly below $1 / 2$, and at
subcritical order $1 / 8 < 1$ the logarithmic numerator $1 + \log(1 / 8)$ becomes strictly
negative. -/
private theorem polydisc_rates_sharpness_witnesses :
    bergmanDiscWeight 1 = 0 ∧
      polydiscRegularizedRate ({0} : Finset (Fin 1)) 2 0
        (Function.const (Fin 1) 0) (Function.const (Fin 1) 0) < (1 : ℝ) / (2 : ℝ) ∧
      (1 + Real.log (1 / 8 : ℝ)) / (2 : ℝ) < 0 := by
  refine ⟨bergmanDiscWeight_one_eq, ?_, subcritical_order_log_neg⟩
  rw [zero_mult_regularized_eq_zero]
  norm_num

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
