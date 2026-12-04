module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpness of Weil's Convergence Range and Cusp Divergence at the Boundary

This module develops the sharpness of Weil's convergence range `m - r > n` for an isotropic
unitary group of ambient Hermitian dimension `m`, Witt index `r ≥ 1`, and dual Siegel degree `n`
(Weil, *Acta Math.* **113** (1965), §34, Kudla–Rallis, *Ann. of Math.* **140** (1994), §1, and
Yamana, *J. Reine Angew. Math.* **689** (2014), §2):

1. **Isotropic Wall Cusp Exponents**: Defines `wallExponent m r n = 2 * r * (n - m + r) - 1` and
   establishes exact order equivalences characterizing the convergent Weil regime (`n < m - r`),
   critical boundary (`m - r = n`), supercritical (`m - r < n`), and complement (`m - r ≤ n`).
2. **Truncated Radial Cusp Integrals and Asymptotic Trichotomy**: Defines
   `truncatedWallIntegral m r n t₀ T = ∫ t in t₀..T, t ^ wallExponent m r n` and proves explicit
   closed-form evaluations, `Filter.atTop` convergence/divergence limits, and exact improper
   `IntegrableOn ... (Set.Ici t₀)` equivalences across all three regimes.
3. **Genuine Gaussian Lattice-Sum Divergence on Split `U(1,1)`**: Defines the infinite `2n`-variable
   Gaussian theta series `splitHyperbolicTheta n t` over `Fin (2 * n) → ℤ`, proves unconditional
   summability, establishes the explicit hypercube lower bound
   `exp(-2 * n * π) * t ^ (2 * n - 3) ≤ splitHyperbolicTheta n t * t ^ (-3)` via `latticeCube`,
   deduces `¬ IntegrableOn (fun t => splitHyperbolicTheta n t * t ^ (-3)) (Set.Ici 1) volume` for
   all `n ≥ 1`, and proves the exact Poisson modular inversion `Θ(t) = t ^ (2 * n) * Θ(t⁻¹)`.
4. **Concrete Tower Witnesses**: Instantiates all definitions on `U(2,1)` (`n = 1`), `U(2,2)`
   (`n = 1`), and split `U(1,1)` (`n = 1` logarithmic boundary and `n = 2` quadratic divergence).

## Main declarations

- `wallExponent`, `wallExponent_zero_rank`, `wallExponent_at_boundary`,
  `wallExponent_lt_neg_one_iff`, `wallExponent_eq_neg_one_iff`, `wallExponent_gt_neg_one_iff`,
  `wallExponent_ge_neg_one_iff`, `wallExponent_split_u11`.
- `truncatedWallIntegral`, `truncatedWallIntegral_same`, `weilConvergentLimit`,
  `truncatedWallIntegral_eq_of_ne_neg_one`, `tendsto_truncatedWallIntegral_of_weilRange`,
  `integrableOn_wallPower_of_weilRange`, `truncatedWallIntegral_eq_log_of_boundary`,
  `tendsto_truncatedWallIntegral_atTop_of_boundary`,
  `truncatedWallIntegral_eq_rpow_of_supercritical`,
  `tendsto_truncatedWallIntegral_atTop_of_supercritical`,
  `integrableOn_wallPower_iff_weilRange`, `divergence_outside_weilRange`.
- `splitHyperbolicTheta`, `splitHyperbolicTheta_zero`, `latticeCube`, `card_latticeCube`,
  `zero_mem_latticeCube`, `thetaLowerConstant`, `thetaLowerConstant_zero`,
  `summable_splitHyperbolicTheta_term`, `splitHyperbolicTheta_lower_bound`,
  `splitHyperbolicTheta_haar_lower_bound`, `not_integrableOn_splitHyperbolicTheta_haar`,
  `splitHyperbolicTheta_poisson_inversion`, `pow_le_splitHyperbolicTheta`.
- `u21_deg1_convergent_witness`, `u22_deg1_convergent_witness`, `u11_deg1_boundary_witness`,
  `u11_deg2_supercritical_witness`, `splitHyperbolicTheta_cube_witnesses`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped Real Topology

namespace UnitaryShimura.BoundaryDivergence

/-! ### 1. Isotropic Wall Exponents and the Regime Trichotomy -/

/-- The `r`-th isotropic wall cusp exponent `α(m, r, n) = 2 * r * (n - m + r) - 1` along the
Levi torus cone of an isotropic unitary group of ambient dimension `m`, Witt index `r`, and dual
Siegel degree `n` (\label{def:us-bd-wall-exponent}). -/
def wallExponent (m r n : ℕ) : ℝ :=
  2 * (r : ℝ) * ((n : ℝ) - (m : ℝ) + (r : ℝ)) - 1

/-- Anisotropic specialization (`r = 0`) of `wallExponent` (\label{lem:us-bd-wall-zero-rank}). -/
@[simp]
theorem wallExponent_zero_rank (m n : ℕ) :
    wallExponent m 0 n = -1 := by
  simp [wallExponent]

/-- At the critical boundary degree `n = m - r` (`r ≤ m`), the wall cusp exponent equals `-1`
(\label{lem:us-bd-wall-boundary}). -/
theorem wallExponent_at_boundary {m r : ℕ} (hrm : r ≤ m) :
    wallExponent m r (m - r) = -1 := by
  unfold wallExponent
  rw [Nat.cast_sub hrm]
  ring

private lemma two_mul_rank_pos {r : ℕ} (hr : 1 ≤ r) : (0 : ℝ) < 2 * (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mp hr
  linarith

/-- Characterization of Weil's convergence range `n < m - r` via `wallExponent m r n < -1`
(\label{lem:us-bd-wall-lt-iff}). -/
theorem wallExponent_lt_neg_one_iff {m r n : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    wallExponent m r n < -1 ↔ n < m - r := by
  have h2r : (0 : ℝ) < 2 * (r : ℝ) := two_mul_rank_pos hr
  constructor
  · intro hlt
    unfold wallExponent at hlt
    have hmul_neg : 2 * (r : ℝ) * ((n : ℝ) - (m : ℝ) + (r : ℝ)) < 0 := by
      linarith
    have hfac_neg : (n : ℝ) - (m : ℝ) + (r : ℝ) < 0 := by
      nlinarith
    have hcast_lt : ((n + r : ℕ) : ℝ) < (m : ℝ) := by
      push_cast
      linarith
    have hnat_lt : n + r < m := Nat.cast_lt.mp hcast_lt
    omega
  · intro hlt
    have hnat_lt : n + r < m := by
      omega
    have hcast_lt : ((n + r : ℕ) : ℝ) < (m : ℝ) := by
      exact_mod_cast hnat_lt
    have hfac_neg : (n : ℝ) - (m : ℝ) + (r : ℝ) < 0 := by
      push_cast at hcast_lt
      linarith
    unfold wallExponent
    nlinarith

/-- Characterization of the critical boundary `m - r = n` via `wallExponent m r n = -1`
(\label{lem:us-bd-wall-eq-iff}). -/
theorem wallExponent_eq_neg_one_iff {m r n : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    wallExponent m r n = -1 ↔ m - r = n := by
  have h2r : (0 : ℝ) < 2 * (r : ℝ) := two_mul_rank_pos hr
  constructor
  · intro heq
    unfold wallExponent at heq
    have hfac_zero : (n : ℝ) - (m : ℝ) + (r : ℝ) = 0 := by
      nlinarith
    have hcast_eq : ((n + r : ℕ) : ℝ) = (m : ℝ) := by
      push_cast
      linarith
    have hnat_eq : n + r = m := Nat.cast_injective hcast_eq
    omega
  · intro heq
    rw [← heq]
    exact wallExponent_at_boundary hrm

/-- Characterization of the supercritical regime `m - r < n` via `-1 < wallExponent m r n`
(\label{lem:us-bd-wall-gt-iff}). -/
theorem wallExponent_gt_neg_one_iff {m r n : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    -1 < wallExponent m r n ↔ m - r < n := by
  have h2r : (0 : ℝ) < 2 * (r : ℝ) := two_mul_rank_pos hr
  constructor
  · intro hgt
    unfold wallExponent at hgt
    have hfac_pos : 0 < (n : ℝ) - (m : ℝ) + (r : ℝ) := by
      nlinarith
    have hcast_lt : (m : ℝ) < ((n + r : ℕ) : ℝ) := by
      push_cast
      linarith
    have hnat_lt : m < n + r := Nat.cast_lt.mp hcast_lt
    omega
  · intro hgt
    have hnat_lt : m < n + r := by
      omega
    have hcast_lt : (m : ℝ) < ((n + r : ℕ) : ℝ) := by
      exact_mod_cast hnat_lt
    have hfac_pos : 0 < (n : ℝ) - (m : ℝ) + (r : ℝ) := by
      push_cast at hcast_lt
      linarith
    unfold wallExponent
    nlinarith

/-- Characterization of the complement of Weil's convergence range `m - r ≤ n` via
`-1 ≤ wallExponent m r n` (\label{lem:us-bd-wall-ge-iff}). -/
theorem wallExponent_ge_neg_one_iff {m r n : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    -1 ≤ wallExponent m r n ↔ m - r ≤ n := by
  rw [← not_lt, wallExponent_lt_neg_one_iff hr hrm, not_lt]

/-- On the split hyperbolic plane `U(1,1)` (`m = 2`, `r = 1`), the wall cusp exponent equals
`2 * n - 3` (\label{lem:us-bd-wall-split-u11}). -/
@[simp]
theorem wallExponent_split_u11 (n : ℕ) :
    wallExponent 2 1 n = 2 * (n : ℝ) - 3 := by
  unfold wallExponent
  norm_num
  ring

/-! ### 2. Truncated Radial Cusp Integrals and Asymptotic Trichotomy -/

/-- The truncated radial wall cusp integral `∫ t in t₀..T, t ^ wallExponent m r n`
(\label{def:us-bd-truncated-wall-integral}). -/
def truncatedWallIntegral (m r n : ℕ) (t₀ T : ℝ) : ℝ :=
  ∫ t in t₀..T, t ^ wallExponent m r n

/-- Vanishing of `truncatedWallIntegral` at equal lower and upper cutoffs `T = t₀`
(\label{lem:us-bd-truncated-same}). -/
@[simp]
theorem truncatedWallIntegral_same (m r n : ℕ) (t₀ : ℝ) :
    truncatedWallIntegral m r n t₀ t₀ = 0 := by
  simp [truncatedWallIntegral]

/-- Closed-form improper cusp value `-t₀ ^ (wallExponent m r n + 1) / (wallExponent m r n + 1)`
in Weil's convergent regime (\label{def:us-bd-weil-convergent-limit}). -/
def weilConvergentLimit (m r n : ℕ) (t₀ : ℝ) : ℝ :=
  -t₀ ^ (wallExponent m r n + 1) / (wallExponent m r n + 1)

/-- Explicit closed-form evaluation of `truncatedWallIntegral m r n t₀ T` whenever `0 < t₀ ≤ T`
and `wallExponent m r n ≠ -1` (\label{lem:us-bd-truncated-ne-boundary}). -/
theorem truncatedWallIntegral_eq_of_ne_neg_one {m r n : ℕ} {t₀ T : ℝ}
    (ht₀ : 0 < t₀) (hT : t₀ ≤ T) (hne : wallExponent m r n ≠ -1) :
    truncatedWallIntegral m r n t₀ T =
      (T ^ (wallExponent m r n + 1) - t₀ ^ (wallExponent m r n + 1)) /
        (wallExponent m r n + 1) := by
  have hT_pos : 0 < T := ht₀.trans_le hT
  have h0_not_mem : (0 : ℝ) ∉ Set.uIcc t₀ T := notMem_uIcc_of_lt ht₀ hT_pos
  unfold truncatedWallIntegral
  exact integral_rpow (Or.inr ⟨hne, h0_not_mem⟩)

/-- In Weil's convergence range `n < m - r` (`1 ≤ r ≤ m`), `weilConvergentLimit m r n t₀` is
strictly positive and `truncatedWallIntegral m r n t₀ T` converges to it as `T → +∞`
(\label{thm:us-bd-convergent-tendsto}). -/
theorem tendsto_truncatedWallIntegral_of_weilRange {m r n : ℕ}
    (hr : 1 ≤ r) (hrm : r ≤ m) (hw : n < m - r) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Tendsto (truncatedWallIntegral m r n t₀) atTop (𝓝 (weilConvergentLimit m r n t₀)) ∧
      0 < weilConvergentLimit m r n t₀ := by
  have hlt : wallExponent m r n < -1 := (wallExponent_lt_neg_one_iff hr hrm).mpr hw
  have hne : wallExponent m r n ≠ -1 := ne_of_lt hlt
  let p : ℝ := wallExponent m r n + 1
  have hneg : p < 0 := by linarith
  have hpos_neg : 0 < -p := by linarith
  have htend_rpow : Tendsto (fun T : ℝ => T ^ p) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop hpos_neg
  have htend_formula :
      Tendsto (fun T : ℝ => (T ^ p - t₀ ^ p) / p) atTop (𝓝 ((0 - t₀ ^ p) / p)) :=
    (htend_rpow.sub_const (t₀ ^ p)).div_const p
  have heq_lim : (0 - t₀ ^ p) / p = weilConvergentLimit m r n t₀ := by
    unfold weilConvergentLimit
    dsimp [p]
    ring
  rw [heq_lim] at htend_formula
  have hev : (fun T : ℝ => (T ^ p - t₀ ^ p) / p) =ᶠ[atTop] truncatedWallIntegral m r n t₀ := by
    filter_upwards [eventually_ge_atTop t₀] with T hT
    exact (truncatedWallIntegral_eq_of_ne_neg_one ht₀ hT hne).symm
  refine ⟨htend_formula.congr' hev, ?_⟩
  unfold weilConvergentLimit
  exact div_pos_of_neg_of_neg (neg_neg_of_pos (Real.rpow_pos_of_pos ht₀ p)) hneg

/-- In Weil's convergence range `n < m - r` (`1 ≤ r ≤ m`), `t ↦ t ^ wallExponent m r n` is
Lebesgue integrable on `Set.Ici t₀` with integral equal to `weilConvergentLimit m r n t₀`
(\label{thm:us-bd-convergent-integrable}). -/
theorem integrableOn_wallPower_of_weilRange {m r n : ℕ}
    (hr : 1 ≤ r) (hrm : r ≤ m) (hw : n < m - r) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    IntegrableOn (fun t : ℝ => t ^ wallExponent m r n) (Set.Ici t₀) volume ∧
      (∫ t in Set.Ici t₀, t ^ wallExponent m r n) = weilConvergentLimit m r n t₀ := by
  have hlt : wallExponent m r n < -1 := (wallExponent_lt_neg_one_iff hr hrm).mpr hw
  have hint_ioi : IntegrableOn (fun t : ℝ => t ^ wallExponent m r n) (Set.Ioi t₀) volume :=
    integrableOn_Ioi_rpow_of_lt hlt ht₀
  have hint_ici : IntegrableOn (fun t : ℝ => t ^ wallExponent m r n) (Set.Ici t₀) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hint_ioi
  refine ⟨hint_ici, ?_⟩
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  rw [integral_Ioi_rpow_of_lt hlt ht₀]
  rfl

/-- At the critical boundary `m - r = n` (`1 ≤ r ≤ m`), the truncated radial wall integral
evaluates to `Real.log (T / t₀)` for `0 < t₀ ≤ T` (\label{thm:us-bd-boundary-log-eval}). -/
theorem truncatedWallIntegral_eq_log_of_boundary {m r n : ℕ}
    (hr : 1 ≤ r) (hrm : r ≤ m) (hb : m - r = n) {t₀ T : ℝ} (ht₀ : 0 < t₀) (hT : t₀ ≤ T) :
    truncatedWallIntegral m r n t₀ T = Real.log (T / t₀) := by
  have hexp : wallExponent m r n = -1 := (wallExponent_eq_neg_one_iff hr hrm).mpr hb
  have hT_pos : 0 < T := ht₀.trans_le hT
  unfold truncatedWallIntegral
  rw [hexp]
  simp_rw [Real.rpow_neg_one]
  exact integral_inv_of_pos ht₀ hT_pos

private lemma not_integrableOn_rpow_Ici_of_neg_one_le {s t₀ : ℝ} (hs : -1 ≤ s) :
    ¬ IntegrableOn (fun t : ℝ => t ^ s) (Set.Ici t₀) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact not_integrableOn_Ioi_rpow_of_neg_one_le hs

/-- At the critical boundary `m - r = n` (`1 ≤ r ≤ m`), `truncatedWallIntegral m r n t₀ T`
diverges logarithmically to `+∞` as `T → +∞` and `t ↦ t ^ wallExponent m r n` is not integrable
on `Set.Ici t₀` (\label{thm:us-bd-boundary-divergence}). -/
theorem tendsto_truncatedWallIntegral_atTop_of_boundary {m r n : ℕ}
    (hr : 1 ≤ r) (hrm : r ≤ m) (hb : m - r = n) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Tendsto (truncatedWallIntegral m r n t₀) atTop atTop ∧
      ¬ IntegrableOn (fun t : ℝ => t ^ wallExponent m r n) (Set.Ici t₀) volume := by
  have hexp : wallExponent m r n = -1 := (wallExponent_eq_neg_one_iff hr hrm).mpr hb
  have hdiv : Tendsto (fun T : ℝ => T / t₀) atTop atTop :=
    tendsto_id.atTop_div_const ht₀
  have hlog : Tendsto (fun T : ℝ => Real.log (T / t₀)) atTop atTop :=
    Real.tendsto_log_atTop.comp hdiv
  have hev : (fun T : ℝ => Real.log (T / t₀)) =ᶠ[atTop] truncatedWallIntegral m r n t₀ := by
    filter_upwards [eventually_ge_atTop t₀] with T hT
    exact (truncatedWallIntegral_eq_log_of_boundary hr hrm hb ht₀ hT).symm
  refine ⟨hlog.congr' hev, ?_⟩
  exact not_integrableOn_rpow_Ici_of_neg_one_le (le_of_eq hexp.symm)

/-- In the supercritical regime `m - r < n` (`1 ≤ r ≤ m`), `truncatedWallIntegral m r n t₀ T`
evaluates to `(T ^ (α + 1) - t₀ ^ (α + 1)) / (α + 1)` (\label{thm:us-bd-supercritical-eval}). -/
theorem truncatedWallIntegral_eq_rpow_of_supercritical {m r n : ℕ}
    (hr : 1 ≤ r) (hrm : r ≤ m) (hs : m - r < n) {t₀ T : ℝ} (ht₀ : 0 < t₀) (hT : t₀ ≤ T) :
    truncatedWallIntegral m r n t₀ T =
      (T ^ (wallExponent m r n + 1) - t₀ ^ (wallExponent m r n + 1)) /
        (wallExponent m r n + 1) := by
  have hgt : -1 < wallExponent m r n := (wallExponent_gt_neg_one_iff hr hrm).mpr hs
  exact truncatedWallIntegral_eq_of_ne_neg_one ht₀ hT (ne_of_gt hgt)

/-- In the supercritical regime `m - r < n` (`1 ≤ r ≤ m`), `truncatedWallIntegral m r n t₀ T`
diverges polynomially to `+∞` as `T → +∞` and `t ↦ t ^ wallExponent m r n` is not integrable
on `Set.Ici t₀` (\label{thm:us-bd-supercritical-divergence}). -/
theorem tendsto_truncatedWallIntegral_atTop_of_supercritical {m r n : ℕ}
    (hr : 1 ≤ r) (hrm : r ≤ m) (hs : m - r < n) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Tendsto (truncatedWallIntegral m r n t₀) atTop atTop ∧
      ¬ IntegrableOn (fun t : ℝ => t ^ wallExponent m r n) (Set.Ici t₀) volume := by
  have hgt : -1 < wallExponent m r n := (wallExponent_gt_neg_one_iff hr hrm).mpr hs
  have hp_pos : 0 < wallExponent m r n + 1 := by
    linarith
  have hrpow : Tendsto (fun T : ℝ => T ^ (wallExponent m r n + 1)) atTop atTop :=
    tendsto_rpow_atTop hp_pos
  have hsub :
      Tendsto
        (fun T : ℝ => T ^ (wallExponent m r n + 1) - t₀ ^ (wallExponent m r n + 1))
        atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-t₀ ^ (wallExponent m r n + 1)) hrpow
  have hdiv :
      Tendsto
        (fun T : ℝ =>
          (T ^ (wallExponent m r n + 1) - t₀ ^ (wallExponent m r n + 1)) /
            (wallExponent m r n + 1))
        atTop atTop :=
    hsub.atTop_div_const hp_pos
  have hev :
      (fun T : ℝ =>
          (T ^ (wallExponent m r n + 1) - t₀ ^ (wallExponent m r n + 1)) /
            (wallExponent m r n + 1)) =ᶠ[atTop]
        truncatedWallIntegral m r n t₀ := by
    filter_upwards [eventually_ge_atTop t₀] with T hT
    exact (truncatedWallIntegral_eq_rpow_of_supercritical hr hrm hs ht₀ hT).symm
  refine ⟨hdiv.congr' hev, ?_⟩
  exact not_integrableOn_rpow_Ici_of_neg_one_le hgt.le

/-- Exact sharpness of Weil's convergence range: `t ↦ t ^ wallExponent m r n` is integrable on
`Set.Ici t₀` (`t₀ > 0`) if and only if `n < m - r` (\label{thm:us-bd-weil-range-sharpness}). -/
theorem integrableOn_wallPower_iff_weilRange {m r n : ℕ}
    (hr : 1 ≤ r) (hrm : r ≤ m) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    IntegrableOn (fun t : ℝ => t ^ wallExponent m r n) (Set.Ici t₀) volume ↔ n < m - r := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  rw [integrableOn_Ioi_rpow_iff ht₀]
  exact wallExponent_lt_neg_one_iff hr hrm

/-- Outside Weil's convergence range (`1 ≤ r ≤ m` and `m - r ≤ n`), the truncated radial wall
integral diverges to `+∞` and the improper integral on `Set.Ici t₀` is not integrable
(\label{cor:us-bd-outside-weil-divergence}). -/
theorem divergence_outside_weilRange {m r n : ℕ}
    (hr : 1 ≤ r) (hrm : r ≤ m) (hout : m - r ≤ n) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    Tendsto (truncatedWallIntegral m r n t₀) atTop atTop ∧
      ¬ IntegrableOn (fun t : ℝ => t ^ wallExponent m r n) (Set.Ici t₀) volume := by
  rcases eq_or_lt_of_le hout with hb | hs
  · exact tendsto_truncatedWallIntegral_atTop_of_boundary hr hrm hb ht₀
  · exact tendsto_truncatedWallIntegral_atTop_of_supercritical hr hrm hs ht₀

/-! ### 3. Genuine Gaussian Lattice-Sum Divergence on Split `U(1,1)` -/

/-- The infinite `2n`-variable Gaussian theta series on the split hyperbolic plane `U(1,1)`
evaluated along the Iwasawa torus `diag(t, t⁻¹)` (\label{def:us-bd-split-theta}). -/
def splitHyperbolicTheta (n : ℕ) (t : ℝ) : ℝ :=
  ∑' (v : Fin (2 * n) → ℤ), Real.exp (-Real.pi * (t⁻¹) ^ 2 * ∑ i, (v i : ℝ) ^ 2)

/-- At Siegel degree `n = 0`, `splitHyperbolicTheta 0 t` equals `1`
(\label{lem:us-bd-split-theta-zero}). -/
@[simp]
theorem splitHyperbolicTheta_zero (t : ℝ) :
    splitHyperbolicTheta 0 t = 1 := by
  unfold splitHyperbolicTheta
  rw [tsum_eq_single (0 : Fin (2 * 0) → ℤ)]
  · simp
  · intro v hv
    exact False.elim (hv (funext fun i => Fin.elim0 i))

/-- The finite lattice hypercube `{v : Fin (2 * n) → ℤ | ∀ i, -⌊t⌋₊ ≤ v i ≤ ⌊t⌋₊}`
(\label{def:us-bd-lattice-cube}). -/
def latticeCube (n : ℕ) (t : ℝ) : Finset (Fin (2 * n) → ℤ) :=
  Fintype.piFinset fun _ : Fin (2 * n) => Finset.Icc (-(⌊t⌋₊ : ℤ)) (⌊t⌋₊ : ℤ)

/-- Exact cardinality `(2 * ⌊t⌋₊ + 1) ^ (2 * n)` of `latticeCube n t`
(\label{lem:us-bd-card-lattice-cube}). -/
@[simp]
theorem card_latticeCube (n : ℕ) (t : ℝ) :
    (latticeCube n t).card = (2 * ⌊t⌋₊ + 1) ^ (2 * n) := by
  unfold latticeCube
  rw [Fintype.card_piFinset_const]
  have hicc : (Finset.Icc (-(⌊t⌋₊ : ℤ)) (⌊t⌋₊ : ℤ)).card = 2 * ⌊t⌋₊ + 1 := by
    rw [Int.card_Icc]
    omega
  rw [hicc]

/-- The zero lattice vector belongs to `latticeCube n t` for all `n` and `t`
(\label{lem:us-bd-zero-mem-lattice-cube}). -/
@[simp]
theorem zero_mem_latticeCube (n : ℕ) (t : ℝ) :
    (0 : Fin (2 * n) → ℤ) ∈ latticeCube n t := by
  unfold latticeCube
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  simp

/-- The explicit positive lower-bound constant `c_n = exp(-2 * n * π)` on `latticeCube n t`
(\label{def:us-bd-theta-lower-const}). -/
def thetaLowerConstant (n : ℕ) : ℝ :=
  Real.exp (-2 * (n : ℝ) * Real.pi)

/-- At degree `n = 0`, `thetaLowerConstant 0 = 1` (\label{lem:us-bd-theta-lower-const-zero}). -/
@[simp]
theorem thetaLowerConstant_zero :
    thetaLowerConstant 0 = 1 := by
  simp [thetaLowerConstant]

private lemma summable_exp_neg_mul_int_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun m : ℤ => Real.exp (-a * (m : ℝ) ^ 2)) := by
  have hdom_sum :
      Summable (fun m : ℤ => (if m = 0 then (1 : ℝ) else 0) + a⁻¹ * |(m : ℝ)| ^ (-2 : ℝ)) := by
    refine Summable.add ?_ ((Real.summable_abs_int_rpow one_lt_two).mul_left a⁻¹)
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro m hm
    rw [Finset.mem_singleton] at hm
    simp [hm]
  refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) ?_ hdom_sum
  intro m
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [hm, ↓reduceIte, zero_add]
    have hm_real : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hsq_pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_ne_zero hm_real
    have ham_pos : 0 < a * (m : ℝ) ^ 2 := mul_pos ha hsq_pos
    have hexp_ge : a * (m : ℝ) ^ 2 ≤ Real.exp (a * (m : ℝ) ^ 2) := by
      linarith [Real.add_one_le_exp (a * (m : ℝ) ^ 2)]
    have hinv_le : (Real.exp (a * (m : ℝ) ^ 2))⁻¹ ≤ (a * (m : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ ham_pos hexp_ge
    have hrew_lhs : Real.exp (-a * (m : ℝ) ^ 2) = (Real.exp (a * (m : ℝ) ^ 2))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    have habs_rpow : |(m : ℝ)| ^ (-2 : ℝ) = ((m : ℝ) ^ 2)⁻¹ := by
      have habs_pos : 0 < |(m : ℝ)| := abs_pos.mpr hm_real
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num]
      rw [Real.rpow_neg habs_pos.le]
      rw [Real.rpow_natCast]
      rw [sq_abs]
    rw [hrew_lhs, habs_rpow, ← mul_inv]
    exact hinv_le

private lemma summable_and_tsum_gaussian_fin (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable (fun v : Fin k → ℤ => Real.exp (-a * ∑ i, (v i : ℝ) ^ 2)) ∧
      (∑' v : Fin k → ℤ, Real.exp (-a * ∑ i, (v i : ℝ) ^ 2)) =
        (∑' m : ℤ, Real.exp (-a * (m : ℝ) ^ 2)) ^ k := by
  induction k with
  | zero =>
    have hsingle :
        HasSum (fun v : Fin 0 → ℤ => Real.exp (-a * ∑ i, (v i : ℝ) ^ 2)) 1 := by
      have hraw :=
        hasSum_single (f := fun v : Fin 0 → ℤ => Real.exp (-a * ∑ i, (v i : ℝ) ^ 2)) 0
          (fun v hv => False.elim (hv (funext fun i => Fin.elim0 i)))
      simpa only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.exp_zero] using hraw
    refine ⟨hsingle.summable, ?_⟩
    rw [hsingle.tsum_eq, pow_zero]
  | succ k ih =>
    obtain ⟨hsum_k, htsum_k⟩ := ih
    have hsum_1 : Summable (fun m : ℤ => Real.exp (-a * (m : ℝ) ^ 2)) :=
      summable_exp_neg_mul_int_sq ha
    let f₁ : ℤ → ℝ := fun m => Real.exp (-a * (m : ℝ) ^ 2)
    let fk : (Fin k → ℤ) → ℝ := fun w => Real.exp (-a * ∑ j, (w j : ℝ) ^ 2)
    have hprod_nonneg : 0 ≤ fun p : ℤ × (Fin k → ℤ) => f₁ p.1 * fk p.2 := by
      intro p
      exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    have hsum_prod : Summable (fun p : ℤ × (Fin k → ℤ) => f₁ p.1 * fk p.2) := by
      rw [summable_prod_of_nonneg hprod_nonneg]
      refine ⟨fun x => hsum_k.mul_left (f₁ x), ?_⟩
      simp_rw [tsum_mul_left]
      exact hsum_1.mul_right (∑' y, fk y)
    let e : (ℤ × (Fin k → ℤ)) ≃ (Fin (k + 1) → ℤ) := Fin.consEquiv fun _ => ℤ
    have hcomp :
        (fun v : Fin (k + 1) → ℤ => Real.exp (-a * ∑ i, (v i : ℝ) ^ 2)) ∘ e =
          fun p : ℤ × (Fin k → ℤ) => f₁ p.1 * fk p.2 := by
      funext p
      dsimp [e, f₁, fk]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [mul_add, Real.exp_add]
    have hsum_succ : Summable (fun v : Fin (k + 1) → ℤ => Real.exp (-a * ∑ i, (v i : ℝ) ^ 2)) := by
      rw [← e.summable_iff]
      rw [hcomp]
      exact hsum_prod
    refine ⟨hsum_succ, ?_⟩
    rw [← e.tsum_eq]
    have hfun :
        (fun p : ℤ × (Fin k → ℤ) => Real.exp (-a * ∑ i, (e p i : ℝ) ^ 2)) =
          fun p : ℤ × (Fin k → ℤ) => f₁ p.1 * fk p.2 := hcomp
    rw [hfun]
    rw [← hsum_1.tsum_mul_tsum hsum_k hsum_prod]
    rw [htsum_k]
    rw [pow_succ']

/-- For every degree `n` and nonzero `t`, the multi-variable Gaussian lattice series defining
`splitHyperbolicTheta n t` is unconditionally summable
(\label{lem:us-bd-summable-split-theta}). -/
theorem summable_splitHyperbolicTheta_term (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    Summable (fun v : Fin (2 * n) → ℤ => Real.exp (-Real.pi * (t⁻¹) ^ 2 * ∑ i, (v i : ℝ) ^ 2)) := by
  have ha : 0 < Real.pi * (t⁻¹) ^ 2 := by
    have hinv : t⁻¹ ≠ 0 := inv_ne_zero ht
    exact mul_pos Real.pi_pos (sq_pos_of_ne_zero hinv)
  have h := (summable_and_tsum_gaussian_fin (2 * n) ha).1
  simpa only [neg_mul] using h

private lemma cube_term_ge_thetaLowerConstant {n : ℕ} {t : ℝ} (ht : 0 < t)
    {v : Fin (2 * n) → ℤ} (hv : v ∈ latticeCube n t) :
    thetaLowerConstant n ≤ Real.exp (-Real.pi * (t⁻¹) ^ 2 * ∑ i, (v i : ℝ) ^ 2) := by
  unfold latticeCube at hv
  rw [Fintype.mem_piFinset] at hv
  have hcoord_sq : ∀ i : Fin (2 * n), (v i : ℝ) ^ 2 ≤ t ^ 2 := by
    intro i
    have hi := Finset.mem_Icc.mp (hv i)
    have hfl_le : ((⌊t⌋₊ : ℕ) : ℝ) ≤ t := Nat.floor_le ht.le
    have hlo : -t ≤ (v i : ℝ) := by
      have h1 : -((⌊t⌋₊ : ℕ) : ℝ) ≤ (v i : ℝ) := by
        exact_mod_cast hi.1
      linarith
    have hhi : (v i : ℝ) ≤ t := by
      have h2 : (v i : ℝ) ≤ ((⌊t⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast hi.2
      linarith
    nlinarith [sq_nonneg ((v i : ℝ) - t), sq_nonneg ((v i : ℝ) + t)]
  have hsum_sq : (∑ i : Fin (2 * n), (v i : ℝ) ^ 2) ≤ (2 * (n : ℝ)) * t ^ 2 := by
    calc
      (∑ i : Fin (2 * n), (v i : ℝ) ^ 2) ≤ ∑ _i : Fin (2 * n), t ^ 2 :=
        Finset.sum_le_sum fun i _ => hcoord_sq i
      _ = (2 * (n : ℝ)) * t ^ 2 := by
        simp [Finset.sum_const, mul_assoc]
  have h_prod_one : (t⁻¹) ^ 2 * t ^ 2 = 1 := by
    field_simp [ht.ne']
  have hexp_arg :
      -2 * (n : ℝ) * Real.pi ≤ -Real.pi * (t⁻¹) ^ 2 * ∑ i, (v i : ℝ) ^ 2 := by
    have hfac_nonneg : 0 ≤ Real.pi * (t⁻¹) ^ 2 :=
      mul_nonneg Real.pi_pos.le (sq_nonneg _)
    have hmul :
        (Real.pi * (t⁻¹) ^ 2) * ∑ i, (v i : ℝ) ^ 2 ≤
          (Real.pi * (t⁻¹) ^ 2) * ((2 * (n : ℝ)) * t ^ 2) :=
      mul_le_mul_of_nonneg_left hsum_sq hfac_nonneg
    have hrhs : (Real.pi * (t⁻¹) ^ 2) * ((2 * (n : ℝ)) * t ^ 2) = 2 * (n : ℝ) * Real.pi := by
      calc
        (Real.pi * (t⁻¹) ^ 2) * ((2 * (n : ℝ)) * t ^ 2) =
            2 * (n : ℝ) * Real.pi * ((t⁻¹) ^ 2 * t ^ 2) := by
          ring
        _ = 2 * (n : ℝ) * Real.pi := by
          rw [h_prod_one, mul_one]
    linarith
  unfold thetaLowerConstant
  exact Real.exp_le_exp.mpr hexp_arg

/-- Explicit hypercube lower bound `c_n * t ^ (2 * n) ≤ splitHyperbolicTheta n t` for all `t > 0`,
with `c_n = exp(-2 * n * π) > 0` (\label{thm:us-bd-split-theta-lower}). -/
theorem splitHyperbolicTheta_lower_bound (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < thetaLowerConstant n ∧
      thetaLowerConstant n * t ^ (2 * (n : ℝ)) ≤ splitHyperbolicTheta n t := by
  have hc_pos : 0 < thetaLowerConstant n := Real.exp_pos _
  refine ⟨hc_pos, ?_⟩
  have hsum :
      Summable (fun v : Fin (2 * n) → ℤ => Real.exp (-Real.pi * (t⁻¹) ^ 2 * ∑ i, (v i : ℝ) ^ 2)) :=
    summable_splitHyperbolicTheta_term n ht.ne'
  have hfin_le :
      (∑ v ∈ latticeCube n t, Real.exp (-Real.pi * (t⁻¹) ^ 2 * ∑ i, (v i : ℝ) ^ 2)) ≤
        splitHyperbolicTheta n t := by
    unfold splitHyperbolicTheta
    exact hsum.sum_le_tsum (latticeCube n t) (fun _ _ => Real.exp_nonneg _)
  have hconst_le_fin :
      ((latticeCube n t).card : ℝ) * thetaLowerConstant n ≤
        ∑ v ∈ latticeCube n t, Real.exp (-Real.pi * (t⁻¹) ^ 2 * ∑ i, (v i : ℝ) ^ 2) := by
    calc
      ((latticeCube n t).card : ℝ) * thetaLowerConstant n =
          ∑ _v ∈ latticeCube n t, thetaLowerConstant n := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ latticeCube n t, Real.exp (-Real.pi * (t⁻¹) ^ 2 * ∑ i, (v i : ℝ) ^ 2) :=
        Finset.sum_le_sum fun v hv => cube_term_ge_thetaLowerConstant ht hv
  have ht_le_box : t ≤ (2 * (⌊t⌋₊ : ℝ) + 1) := by
    have hlt1 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    have hfl_nn : (0 : ℝ) ≤ (⌊t⌋₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have hpow_le_card : t ^ (2 * (n : ℝ)) ≤ ((latticeCube n t).card : ℝ) := by
    have hrpow_eq : t ^ (2 * (n : ℝ)) = t ^ (2 * n : ℕ) := by
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    rw [hrpow_eq, card_latticeCube]
    push_cast
    exact pow_le_pow_left₀ ht.le ht_le_box (2 * n)
  calc
    thetaLowerConstant n * t ^ (2 * (n : ℝ)) ≤
        thetaLowerConstant n * ((latticeCube n t).card : ℝ) :=
      mul_le_mul_of_nonneg_left hpow_le_card hc_pos.le
    _ = ((latticeCube n t).card : ℝ) * thetaLowerConstant n := mul_comm _ _
    _ ≤ ∑ v ∈ latticeCube n t, Real.exp (-Real.pi * (t⁻¹) ^ 2 * ∑ i, (v i : ℝ) ^ 2) :=
      hconst_le_fin
    _ ≤ splitHyperbolicTheta n t := hfin_le

/-- Haar-weighted lower bound `c_n * t ^ (2 * n - 3) ≤ splitHyperbolicTheta n t * t ^ (-3)`
for `1 ≤ t` on split `U(1,1)` (\label{thm:us-bd-split-theta-haar-lower}). -/
theorem splitHyperbolicTheta_haar_lower_bound (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    0 < thetaLowerConstant n ∧
      thetaLowerConstant n * t ^ (2 * (n : ℝ) - 3) ≤
        splitHyperbolicTheta n t * t ^ (-3 : ℝ) := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨hc_pos, htheta⟩ := splitHyperbolicTheta_lower_bound n ht_pos
  refine ⟨hc_pos, ?_⟩
  have hhaar_nn : 0 ≤ t ^ (-3 : ℝ) := Real.rpow_nonneg ht_pos.le (-3 : ℝ)
  have hmul :
      (thetaLowerConstant n * t ^ (2 * (n : ℝ))) * t ^ (-3 : ℝ) ≤
        splitHyperbolicTheta n t * t ^ (-3 : ℝ) :=
    mul_le_mul_of_nonneg_right htheta hhaar_nn
  have hrpow_comb : t ^ (2 * (n : ℝ)) * t ^ (-3 : ℝ) = t ^ (2 * (n : ℝ) - 3) := by
    rw [← Real.rpow_add ht_pos]
    rfl
  rwa [mul_assoc, hrpow_comb] at hmul

/-- Unconditional non-integrability of the Haar-weighted Gaussian theta kernel
`t ↦ splitHyperbolicTheta n t * t ^ (-3)` on `[1, ∞)` for every Siegel degree `n ≥ 1`
(\label{thm:us-bd-split-theta-not-integrable}). -/
theorem not_integrableOn_splitHyperbolicTheta_haar {n : ℕ} (hn : 1 ≤ n) :
    ¬ IntegrableOn (fun t : ℝ => splitHyperbolicTheta n t * t ^ (-3 : ℝ)) (Set.Ici 1) volume := by
  intro hint
  let s : ℝ := 2 * (n : ℝ) - 3
  have hs_ge : -1 ≤ s := by
    have hn_cast : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn
    dsimp [s]
    linarith
  have hcont : ContinuousOn (fun t : ℝ => thetaLowerConstant n * t ^ s) (Set.Ici 1) := by
    refine ContinuousOn.const_mul ?_ _
    refine ContinuousOn.rpow_const continuousOn_id ?_
    intro x hx
    left
    have hx1 : (1 : ℝ) ≤ x := mem_Ici.mp hx
    linarith
  have hmeas :
      AEStronglyMeasurable
        (fun t : ℝ => thetaLowerConstant n * t ^ s)
        (volume.restrict (Set.Ici 1)) :=
    hcont.aestronglyMeasurable measurableSet_Ici
  have hbound :
      ∀ᵐ t ∂volume.restrict (Set.Ici 1),
        ‖thetaLowerConstant n * t ^ s‖ ≤ splitHyperbolicTheta n t * t ^ (-3 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht1 : 1 ≤ t := mem_Ici.mp ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    obtain ⟨hc_pos, hle⟩ := splitHyperbolicTheta_haar_lower_bound n ht1
    have hnonneg : 0 ≤ thetaLowerConstant n * t ^ s :=
      mul_nonneg hc_pos.le (Real.rpow_nonneg ht_pos.le s)
    rw [Real.norm_of_nonneg hnonneg]
    exact hle
  have hint_low :
      IntegrableOn (fun t : ℝ => thetaLowerConstant n * t ^ s) (Set.Ici 1) volume :=
    hint.mono' hmeas hbound
  have hc_ne : thetaLowerConstant n ≠ 0 := (Real.exp_pos _).ne'
  have hint_scaled :
      IntegrableOn
        (fun t : ℝ => (thetaLowerConstant n)⁻¹ * (thetaLowerConstant n * t ^ s))
        (Set.Ici 1) volume :=
    hint_low.const_mul (thetaLowerConstant n)⁻¹
  have hint_rpow : IntegrableOn (fun t : ℝ => t ^ s) (Set.Ici 1) volume := by
    refine hint_scaled.congr_fun ?_ measurableSet_Ici
    intro t _
    field_simp [hc_ne]
  exact not_integrableOn_rpow_Ici_of_neg_one_le hs_ge hint_rpow

/-- Exact Poisson modular inversion
`splitHyperbolicTheta n t = t ^ (2 * n) * splitHyperbolicTheta n t⁻¹` for `t > 0`
(\label{thm:us-bd-split-theta-poisson}). -/
theorem splitHyperbolicTheta_poisson_inversion (n : ℕ) {t : ℝ} (ht : 0 < t) :
    splitHyperbolicTheta n t = t ^ (2 * n) * splitHyperbolicTheta n t⁻¹ := by
  have ha : 0 < (t⁻¹) ^ 2 := sq_pos_of_ne_zero (inv_ne_zero ht.ne')
  have hpa : 0 < Real.pi * (t⁻¹) ^ 2 := mul_pos Real.pi_pos ha
  have hpb : 0 < Real.pi * ((t⁻¹)⁻¹) ^ 2 := by
    rw [inv_inv]
    exact mul_pos Real.pi_pos (sq_pos_of_pos ht)
  have hfac_t :
      splitHyperbolicTheta n t =
        (∑' m : ℤ, Real.exp (-(Real.pi * (t⁻¹) ^ 2) * (m : ℝ) ^ 2)) ^ (2 * n) := by
    unfold splitHyperbolicTheta
    simpa only [neg_mul] using (summable_and_tsum_gaussian_fin (2 * n) hpa).2
  have hfac_inv :
      splitHyperbolicTheta n t⁻¹ =
        (∑' m : ℤ, Real.exp (-(Real.pi * ((t⁻¹)⁻¹) ^ 2) * (m : ℝ) ^ 2)) ^ (2 * n) := by
    unfold splitHyperbolicTheta
    simpa only [neg_mul] using (summable_and_tsum_gaussian_fin (2 * n) hpb).2
  have h1d := Real.tsum_exp_neg_mul_int_sq ha
  have hsqrt_a : ((t⁻¹) ^ 2) ^ (1 / 2 : ℝ) = t⁻¹ := by
    have hinv_nn : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
    rw [← Real.rpow_natCast (t⁻¹) 2]
    rw [← Real.rpow_mul hinv_nn]
    norm_num
  have hone_div : (1 : ℝ) / ((t⁻¹) ^ 2) ^ (1 / 2 : ℝ) = t := by
    rw [hsqrt_a, one_div, inv_inv]
  have harg_lhs :
      (fun m : ℤ => Real.exp (-(Real.pi * (t⁻¹) ^ 2) * (m : ℝ) ^ 2)) =
        fun m : ℤ => Real.exp (-Real.pi * (t⁻¹) ^ 2 * (m : ℝ) ^ 2) := by
    funext m
    congr 1
    ring
  have harg_rhs :
      (fun m : ℤ => Real.exp (-Real.pi / (t⁻¹) ^ 2 * (m : ℝ) ^ 2)) =
        fun m : ℤ => Real.exp (-(Real.pi * ((t⁻¹)⁻¹) ^ 2) * (m : ℝ) ^ 2) := by
    funext m
    congr 1
    rw [inv_inv]
    field_simp [ht.ne']
  rw [hfac_t, hfac_inv, harg_lhs, h1d, hone_div, harg_rhs, mul_pow]

/-- Sharp constant-`1` polynomial cusp lower bound `t ^ (2 * n) ≤ splitHyperbolicTheta n t` for
all `t > 0`, deduced from Poisson modular inversion (\label{cor:us-bd-split-theta-sharp-lower}). -/
theorem pow_le_splitHyperbolicTheta (n : ℕ) {t : ℝ} (ht : 0 < t) :
    t ^ (2 * n) ≤ splitHyperbolicTheta n t := by
  have ht_inv_ne : t⁻¹ ≠ 0 := inv_ne_zero ht.ne'
  have hsum_inv := summable_splitHyperbolicTheta_term n ht_inv_ne
  have hone_le_inv : 1 ≤ splitHyperbolicTheta n t⁻¹ := by
    have h0 := hsum_inv.sum_le_tsum ({0} : Finset (Fin (2 * n) → ℤ)) (fun _ _ => Real.exp_nonneg _)
    simpa [splitHyperbolicTheta] using h0
  rw [splitHyperbolicTheta_poisson_inversion n ht]
  calc
    t ^ (2 * n) = t ^ (2 * n) * 1 := (mul_one _).symm
    _ ≤ t ^ (2 * n) * splitHyperbolicTheta n t⁻¹ :=
      mul_le_mul_of_nonneg_left hone_le_inv (pow_nonneg ht.le _)

/-! ### 4. Concrete Tower Witnesses Across Convergent, Boundary, and Supercritical Regimes -/

/-- Concrete convergent-regime witness on `U(2,1)` (`m = 3, r = 1`) at Siegel degree `n = 1`
(\label{prop:us-bd-witness-u21-n1}). -/
theorem u21_deg1_convergent_witness :
    wallExponent 3 1 1 = -3 ∧
      weilConvergentLimit 3 1 1 1 = 1 / 2 ∧
      truncatedWallIntegral 3 1 1 1 2 = 3 / 8 ∧
      IntegrableOn (fun t : ℝ => t ^ wallExponent 3 1 1) (Set.Ici 1) volume := by
  have hexp : wallExponent 3 1 1 = -3 := by
    unfold wallExponent
    norm_num
  have hlim : weilConvergentLimit 3 1 1 1 = 1 / 2 := by
    unfold weilConvergentLimit
    rw [hexp]
    norm_num
  have hne : wallExponent 3 1 1 ≠ -1 := by
    rw [hexp]
    norm_num
  have htrunc : truncatedWallIntegral 3 1 1 1 2 = 3 / 8 := by
    rw [truncatedWallIntegral_eq_of_ne_neg_one zero_lt_one (by norm_num) hne]
    rw [hexp]
    norm_num
  have hint : IntegrableOn (fun t : ℝ => t ^ wallExponent 3 1 1) (Set.Ici 1) volume :=
    (integrableOn_wallPower_of_weilRange (by omega) (by omega) (by omega) zero_lt_one).1
  exact ⟨hexp, hlim, htrunc, hint⟩

/-- Concrete higher-rank convergent witness on split `U(2,2)` (`m = 4, r = 2`) at degree `n = 1`
(\label{prop:us-bd-witness-u22-n1}). -/
theorem u22_deg1_convergent_witness :
    wallExponent 4 2 1 = -5 ∧
      weilConvergentLimit 4 2 1 1 = 1 / 4 ∧
      truncatedWallIntegral 4 2 1 1 2 = 15 / 64 ∧
      IntegrableOn (fun t : ℝ => t ^ wallExponent 4 2 1) (Set.Ici 1) volume := by
  have hexp : wallExponent 4 2 1 = -5 := by
    unfold wallExponent
    norm_num
  have hlim : weilConvergentLimit 4 2 1 1 = 1 / 4 := by
    unfold weilConvergentLimit
    rw [hexp]
    norm_num
  have hne : wallExponent 4 2 1 ≠ -1 := by
    rw [hexp]
    norm_num
  have htrunc : truncatedWallIntegral 4 2 1 1 2 = 15 / 64 := by
    rw [truncatedWallIntegral_eq_of_ne_neg_one zero_lt_one (by norm_num) hne]
    rw [hexp]
    norm_num
  have hint : IntegrableOn (fun t : ℝ => t ^ wallExponent 4 2 1) (Set.Ici 1) volume :=
    (integrableOn_wallPower_of_weilRange (by omega) (by omega) (by omega) zero_lt_one).1
  exact ⟨hexp, hlim, htrunc, hint⟩

/-- Concrete critical-boundary witness on split `U(1,1)` (`m = 2, r = 1`) at degree `n = 1`,
exhibiting exact `Real.log T` growth and non-integrability of `splitHyperbolicTheta 1 t * t ^ (-3)`
(\label{prop:us-bd-witness-u11-n1}). -/
theorem u11_deg1_boundary_witness :
    wallExponent 2 1 1 = -1 ∧
      (∀ T : ℝ, 1 ≤ T → truncatedWallIntegral 2 1 1 1 T = Real.log T) ∧
      Tendsto (truncatedWallIntegral 2 1 1 1) atTop atTop ∧
      ¬ IntegrableOn (fun t : ℝ => splitHyperbolicTheta 1 t * t ^ (-3 : ℝ)) (Set.Ici 1) volume := by
  have hexp : wallExponent 2 1 1 = -1 := by
    simp
    norm_num
  have hlog : ∀ T : ℝ, 1 ≤ T → truncatedWallIntegral 2 1 1 1 T = Real.log T := by
    intro T hT
    have h :=
      truncatedWallIntegral_eq_log_of_boundary (m := 2) (r := 1) (n := 1)
        (by omega) (by omega) rfl zero_lt_one hT
    simpa only [div_one] using h
  have htend : Tendsto (truncatedWallIntegral 2 1 1 1) atTop atTop :=
    (tendsto_truncatedWallIntegral_atTop_of_boundary (m := 2) (r := 1) (n := 1)
      (by omega) (by omega) rfl zero_lt_one).1
  have hnot :
      ¬ IntegrableOn (fun t : ℝ => splitHyperbolicTheta 1 t * t ^ (-3 : ℝ)) (Set.Ici 1) volume :=
    not_integrableOn_splitHyperbolicTheta_haar (le_refl 1)
  exact ⟨hexp, hlog, htend, hnot⟩

/-- Concrete supercritical quadratic-divergence witness on split `U(1,1)` (`m = 2, r = 1`) at
Siegel degree `n = 2` (\label{prop:us-bd-witness-u11-n2}). -/
theorem u11_deg2_supercritical_witness :
    wallExponent 2 1 2 = 1 ∧
      truncatedWallIntegral 2 1 2 1 3 = 4 ∧
      Tendsto (truncatedWallIntegral 2 1 2 1) atTop atTop ∧
      ¬ IntegrableOn (fun t : ℝ => splitHyperbolicTheta 2 t * t ^ (-3 : ℝ)) (Set.Ici 1) volume := by
  have hexp : wallExponent 2 1 2 = 1 := by
    simp
    norm_num
  have htrunc : truncatedWallIntegral 2 1 2 1 3 = 4 := by
    rw [truncatedWallIntegral_eq_rpow_of_supercritical
      (by omega) (by omega) (by omega) zero_lt_one (by norm_num)]
    rw [hexp]
    norm_num
  have htend : Tendsto (truncatedWallIntegral 2 1 2 1) atTop atTop :=
    (tendsto_truncatedWallIntegral_atTop_of_supercritical
      (by omega) (by omega) (by omega) zero_lt_one).1
  have hnot :
      ¬ IntegrableOn (fun t : ℝ => splitHyperbolicTheta 2 t * t ^ (-3 : ℝ)) (Set.Ici 1) volume :=
    not_integrableOn_splitHyperbolicTheta_haar (by omega)
  exact ⟨hexp, htrunc, htend, hnot⟩

private lemma one_lt_splitHyperbolicTheta_at_one {n : ℕ} (hn : 1 ≤ n) :
    1 < splitHyperbolicTheta n 1 := by
  have hpos : 0 < 2 * n := by
    omega
  let e₀ : Fin (2 * n) := ⟨0, hpos⟩
  let v₁ : Fin (2 * n) → ℤ := fun i => if i = e₀ then 1 else 0
  have hv₁_ne : (0 : Fin (2 * n) → ℤ) ≠ v₁ := by
    intro heq
    have hval := congrFun heq e₀
    simp [v₁] at hval
  let s : Finset (Fin (2 * n) → ℤ) := {0, v₁}
  have hsum := summable_splitHyperbolicTheta_term n one_ne_zero
  have hle :
      (∑ v ∈ s, Real.exp (-Real.pi * ((1 : ℝ)⁻¹) ^ 2 * ∑ i, (v i : ℝ) ^ 2)) ≤
        splitHyperbolicTheta n 1 := by
    unfold splitHyperbolicTheta
    exact hsum.sum_le_tsum s (fun _ _ => Real.exp_nonneg _)
  have hs_eval :
      (∑ v ∈ s, Real.exp (-Real.pi * ((1 : ℝ)⁻¹) ^ 2 * ∑ i, (v i : ℝ) ^ 2)) =
        1 + Real.exp (-Real.pi) := by
    dsimp [s]
    rw [Finset.sum_pair hv₁_ne]
    have hv₁_sq : (∑ i : Fin (2 * n), (v₁ i : ℝ) ^ 2) = 1 := by
      have hterm :
          (fun i : Fin (2 * n) => (v₁ i : ℝ) ^ 2) =
            fun i : Fin (2 * n) => if i = e₀ then (1 : ℝ) else 0 := by
        funext i
        by_cases hi : i = e₀
        · simp [v₁, hi]
        · simp [v₁, hi]
      rw [hterm]
      simp
    simp [hv₁_sq]
  linarith [Real.exp_pos (-Real.pi)]

/-- Concrete evaluations and strict bounds for `latticeCube`, `thetaLowerConstant`, and
`splitHyperbolicTheta` at degrees `n = 1` and `n = 2` (\label{prop:us-bd-witness-cube-theta}). -/
theorem splitHyperbolicTheta_cube_witnesses :
    (latticeCube 1 1).card = 9 ∧
      (latticeCube 2 1).card = 81 ∧
      thetaLowerConstant 1 = Real.exp (-2 * Real.pi) ∧
      thetaLowerConstant 2 = Real.exp (-4 * Real.pi) ∧
      1 < splitHyperbolicTheta 1 1 ∧
      1 < splitHyperbolicTheta 2 1 := by
  have hc1 : (latticeCube 1 1).card = 9 := by
    rw [card_latticeCube]
    norm_num
  have hc2 : (latticeCube 2 1).card = 81 := by
    rw [card_latticeCube]
    norm_num
  have hl1 : thetaLowerConstant 1 = Real.exp (-2 * Real.pi) := by
    unfold thetaLowerConstant
    norm_num
  have hl2 : thetaLowerConstant 2 = Real.exp (-4 * Real.pi) := by
    unfold thetaLowerConstant
    norm_num
  exact ⟨hc1, hc2, hl1, hl2,
    one_lt_splitHyperbolicTheta_at_one (le_refl 1),
    one_lt_splitHyperbolicTheta_at_one (by omega)⟩

end UnitaryShimura.BoundaryDivergence
