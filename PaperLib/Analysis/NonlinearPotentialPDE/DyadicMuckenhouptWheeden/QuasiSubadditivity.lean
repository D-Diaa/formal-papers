/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.WolffPotential

/-!
# Quasi-Subadditivity of Hedberg–Wolff Nonlinear Potentials

This module establishes sharp quasi-subadditivity in the measure for the radial integrand,
$R$-truncated, continuous, and dyadic Hedberg–Wolff nonlinear potentials (`1 < p`), with exact
constant $\max(1, 2^{(2 - p)/(p - 1)})$:

1. Pointwise power quasi-subadditivity on $\mathbb{R}_{\ge 0}^\infty$
   (`TauCeti.PDE.ennreal_rpow_add_le_of_pos`): $(a + b)^\theta \le \max(1, 2^{\theta - 1})
   (a^\theta + b^\theta)$ for every $\theta > 0$.
2. Quasi-subadditivity of `TauCeti.wolffIntegrand`, `TauCeti.truncatedWolffPotential`,
   `TauCeti.wolffPotential`, and `TauCeti.dyadicWolffPotential` for $1 < p$, collapsing to pure
   subadditivity ($\max = 1$) in the regime $2 \le p$.
3. Exact sharpness equality on equal measures $\mu + \mu$, together with concrete non-vacuity and
   sharpness witnesses on $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) in the subquadratic regime
   $1 < p < 2$ (including $p = 3 / 2$).

## Main declarations

* `TauCeti.PDE.ennreal_rpow_add_le_of_pos`: sharp $\theta$-power quasi-subadditivity on
  $\mathbb{R}_{\ge 0}^\infty$ for $\theta > 0$.
* `TauCeti.PDE.wolffIntegrand_add_le_of_one_lt`,
  `TauCeti.PDE.truncatedWolffPotential_add_le_of_one_lt`,
  `TauCeti.PDE.wolffPotential_add_le_of_one_lt`,
  `TauCeti.PDE.dyadicWolffPotential_add_le_of_one_lt`: quasi-subadditivity for $1 < p$.
* `TauCeti.PDE.wolffPotential_add_le_of_two_le`,
  `TauCeti.PDE.dyadicWolffPotential_add_le_of_two_le`: pure subadditivity for $2 \le p$.
* `TauCeti.PDE.truncatedWolffPotential_add_self_eq`,
  `TauCeti.PDE.truncatedWolffPotential_add_self_eq_max`,
  `TauCeti.PDE.truncatedWolffPotential_add_dirac_euclideanThree_pos_lt_top`,
  `TauCeti.PDE.truncatedWolffPotential_dirac_euclideanThree_sharpness`: sharpness equalities and
  active finite witnesses on $\mathbb{R}^3$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti.PDE

/-! ### 1. Power Quasi-Subadditivity on $\mathbb{R}_{\ge 0}^\infty$ -/

section PowerQuasiSubadditivity

/-- Sharp quasi-subadditivity for positive powers $\theta > 0$ on $\mathbb{R}_{\ge 0}^\infty$:
$(a + b)^\theta \le \max(1, 2^{\theta - 1}) (a^\theta + b^\theta)$. -/
theorem ennreal_rpow_add_le_of_pos {θ : ℝ} (hθ : 0 < θ) (a b : ℝ≥0∞) :
    (a + b) ^ θ ≤ ENNReal.ofReal (max 1 ((2 : ℝ) ^ (θ - 1))) * (a ^ θ + b ^ θ) := by
  rcases le_or_gt θ 1 with hθ1 | hθ1
  · have h2 : (2 : ℝ) ^ (θ - 1) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (sub_nonpos.mpr hθ1)
    rw [max_eq_left h2, ENNReal.ofReal_one, one_mul]
    exact ENNReal.rpow_add_le_add_rpow a b hθ.le hθ1
  · have h2 : 1 ≤ (2 : ℝ) ^ (θ - 1) := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (sub_nonneg.mpr hθ1.le)
    rw [max_eq_right h2, ← ENNReal.ofReal_rpow_of_pos zero_lt_two,
      show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num]
    exact ENNReal.rpow_add_le_mul_rpow_add_rpow a b hθ1.le

private lemma measurable_wolffIntegrand_local {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (α p s : ℝ) (x : X) :
    Measurable (TauCeti.wolffIntegrand μ α p s x) := by
  have heq : TauCeti.wolffIntegrand μ α p s x = fun r : ℝ ↦
      (μ (ball x r) * ENNReal.ofReal (r ^ (α * p - s))) ^ (1 / (p - 1)) / ENNReal.ofReal r :=
    funext fun r ↦ TauCeti.wolffIntegrand_def μ α p s x r
  rw [heq]
  have hball : Measurable fun r : ℝ ↦ μ (ball x r) :=
    Monotone.measurable fun _ _ hr ↦ measure_mono (ball_subset_ball hr)
  exact ((hball.mul (by fun_prop)).pow_const _).div (by fun_prop)

private lemma wolffExponent_sub_one {p : ℝ} (hp : 1 < p) :
    1 / (p - 1) - 1 = (2 - p) / (p - 1) := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  field_simp [hp1]
  ring

private lemma wolffQuasiConst_eq_one_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    ENNReal.ofReal (max 1 ((2 : ℝ) ^ ((2 - p) / (p - 1)))) = 1 := by
  have h1p : 0 < p - 1 := sub_pos.mpr (one_lt_two.trans_le hp)
  have hexp : (2 - p) / (p - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) h1p.le
  have h2 : (2 : ℝ) ^ ((2 - p) / (p - 1)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hexp
  rw [max_eq_left h2, ENNReal.ofReal_one]

end PowerQuasiSubadditivity

/-! ### 2. Quasi-Subadditivity for `1 < p` and Subadditivity for `2 ≤ p` -/

section WolffQuasiSubadditivity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Pointwise quasi-subadditivity of the radial Hedberg–Wolff integrand `TauCeti.wolffIntegrand`
in the measure for $1 < p$. -/
theorem wolffIntegrand_add_le_of_one_lt (μ₁ μ₂ : Measure X) (α : ℝ) {p : ℝ} (hp : 1 < p)
    (s : ℝ) (x : X) (r : ℝ) :
    TauCeti.wolffIntegrand (μ₁ + μ₂) α p s x r ≤
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ ((2 - p) / (p - 1)))) *
        (TauCeti.wolffIntegrand μ₁ α p s x r + TauCeti.wolffIntegrand μ₂ α p s x r) := by
  have hθ : 0 < 1 / (p - 1) := div_pos one_pos (sub_pos.mpr hp)
  simp only [TauCeti.wolffIntegrand_def, FunLike.coe_add, Pi.add_apply, add_mul]
  have hrpow := ennreal_rpow_add_le_of_pos hθ
    (μ₁ (ball x r) * ENNReal.ofReal (r ^ (α * p - s)))
    (μ₂ (ball x r) * ENNReal.ofReal (r ^ (α * p - s)))
  rw [wolffExponent_sub_one hp] at hrpow
  calc
    (μ₁ (ball x r) * ENNReal.ofReal (r ^ (α * p - s)) +
        μ₂ (ball x r) * ENNReal.ofReal (r ^ (α * p - s))) ^ (1 / (p - 1)) / ENNReal.ofReal r
      ≤ (ENNReal.ofReal (max 1 ((2 : ℝ) ^ ((2 - p) / (p - 1)))) *
          ((μ₁ (ball x r) * ENNReal.ofReal (r ^ (α * p - s))) ^ (1 / (p - 1)) +
            (μ₂ (ball x r) * ENNReal.ofReal (r ^ (α * p - s))) ^ (1 / (p - 1)))) /
          ENNReal.ofReal r := ENNReal.div_le_div_right hrpow _
    _ = ENNReal.ofReal (max 1 ((2 : ℝ) ^ ((2 - p) / (p - 1)))) *
          ((μ₁ (ball x r) * ENNReal.ofReal (r ^ (α * p - s))) ^ (1 / (p - 1)) / ENNReal.ofReal r +
            (μ₂ (ball x r) * ENNReal.ofReal (r ^ (α * p - s))) ^ (1 / (p - 1)) /
              ENNReal.ofReal r) := by
        simp only [div_eq_mul_inv, mul_assoc, add_mul]

/-- Quasi-subadditivity of the $R$-truncated Hedberg–Wolff potential
`TauCeti.truncatedWolffPotential` for $1 < p$ with sharp constant $\max(1, 2^{(2 - p)/(p - 1)})$. -/
theorem truncatedWolffPotential_add_le_of_one_lt (μ₁ μ₂ : Measure X) (α : ℝ) {p : ℝ} (hp : 1 < p)
    (s R : ℝ) (x : X) :
    TauCeti.truncatedWolffPotential (μ₁ + μ₂) α p s R x ≤
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ ((2 - p) / (p - 1)))) *
        (TauCeti.truncatedWolffPotential μ₁ α p s R x +
          TauCeti.truncatedWolffPotential μ₂ α p s R x) := by
  set c : ℝ≥0∞ := ENNReal.ofReal (max 1 ((2 : ℝ) ^ ((2 - p) / (p - 1))))
  have hm₁ : Measurable (TauCeti.wolffIntegrand μ₁ α p s x) :=
    measurable_wolffIntegrand_local μ₁ α p s x
  have hm₂ : Measurable (TauCeti.wolffIntegrand μ₂ α p s x) :=
    measurable_wolffIntegrand_local μ₂ α p s x
  simp only [TauCeti.truncatedWolffPotential_def]
  calc
    ∫⁻ r in Ioc (0 : ℝ) R, TauCeti.wolffIntegrand (μ₁ + μ₂) α p s x r
      ≤ ∫⁻ r in Ioc (0 : ℝ) R,
          c * (TauCeti.wolffIntegrand μ₁ α p s x r + TauCeti.wolffIntegrand μ₂ α p s x r) :=
        lintegral_mono fun r ↦ wolffIntegrand_add_le_of_one_lt μ₁ μ₂ α hp s x r
    _ = c * ∫⁻ r in Ioc (0 : ℝ) R,
          (TauCeti.wolffIntegrand μ₁ α p s x r + TauCeti.wolffIntegrand μ₂ α p s x r) :=
        lintegral_const_mul _ (hm₁.add hm₂)
    _ = c * ((∫⁻ r in Ioc (0 : ℝ) R, TauCeti.wolffIntegrand μ₁ α p s x r) +
          (∫⁻ r in Ioc (0 : ℝ) R, TauCeti.wolffIntegrand μ₂ α p s x r)) := by
        rw [lintegral_add_left hm₁]

/-- Quasi-subadditivity of the continuous Hedberg–Wolff potential `TauCeti.wolffPotential`
for $1 < p$ with sharp constant $\max(1, 2^{(2 - p)/(p - 1)})$. -/
theorem wolffPotential_add_le_of_one_lt (μ₁ μ₂ : Measure X) (α : ℝ) {p : ℝ} (hp : 1 < p)
    (s : ℝ) (x : X) :
    TauCeti.wolffPotential (μ₁ + μ₂) α p s x ≤
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ ((2 - p) / (p - 1)))) *
        (TauCeti.wolffPotential μ₁ α p s x + TauCeti.wolffPotential μ₂ α p s x) := by
  set c : ℝ≥0∞ := ENNReal.ofReal (max 1 ((2 : ℝ) ^ ((2 - p) / (p - 1))))
  have hm₁ : Measurable (TauCeti.wolffIntegrand μ₁ α p s x) :=
    measurable_wolffIntegrand_local μ₁ α p s x
  have hm₂ : Measurable (TauCeti.wolffIntegrand μ₂ α p s x) :=
    measurable_wolffIntegrand_local μ₂ α p s x
  simp only [TauCeti.wolffPotential_def]
  calc
    ∫⁻ r in Ioi (0 : ℝ), TauCeti.wolffIntegrand (μ₁ + μ₂) α p s x r
      ≤ ∫⁻ r in Ioi (0 : ℝ),
          c * (TauCeti.wolffIntegrand μ₁ α p s x r + TauCeti.wolffIntegrand μ₂ α p s x r) :=
        lintegral_mono fun r ↦ wolffIntegrand_add_le_of_one_lt μ₁ μ₂ α hp s x r
    _ = c * ∫⁻ r in Ioi (0 : ℝ),
          (TauCeti.wolffIntegrand μ₁ α p s x r + TauCeti.wolffIntegrand μ₂ α p s x r) :=
        lintegral_const_mul _ (hm₁.add hm₂)
    _ = c * ((∫⁻ r in Ioi (0 : ℝ), TauCeti.wolffIntegrand μ₁ α p s x r) +
          (∫⁻ r in Ioi (0 : ℝ), TauCeti.wolffIntegrand μ₂ α p s x r)) := by
        rw [lintegral_add_left hm₁]

/-- Quasi-subadditivity of the dyadic Hedberg–Wolff series `TauCeti.dyadicWolffPotential`
for $1 < p$ with sharp constant $\max(1, 2^{(2 - p)/(p - 1)})$. -/
theorem dyadicWolffPotential_add_le_of_one_lt (μ₁ μ₂ : Measure X) (α : ℝ) {p : ℝ} (hp : 1 < p)
    (s : ℝ) (x : X) :
    TauCeti.dyadicWolffPotential (μ₁ + μ₂) α p s x ≤
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ ((2 - p) / (p - 1)))) *
        (TauCeti.dyadicWolffPotential μ₁ α p s x + TauCeti.dyadicWolffPotential μ₂ α p s x) := by
  have hθ : 0 < 1 / (p - 1) := div_pos one_pos (sub_pos.mpr hp)
  set c : ℝ≥0∞ := ENNReal.ofReal (max 1 ((2 : ℝ) ^ ((2 - p) / (p - 1))))
  let f₁ : ℤ → ℝ≥0∞ := fun k ↦
    (μ₁ (ball x ((2 : ℝ) ^ k)) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (α * p - s))) ^ (1 / (p - 1))
  let f₂ : ℤ → ℝ≥0∞ := fun k ↦
    (μ₂ (ball x ((2 : ℝ) ^ k)) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (α * p - s))) ^ (1 / (p - 1))
  simp only [TauCeti.dyadicWolffPotential_def]
  calc
    ∑' k : ℤ,
        ((μ₁ + μ₂) (ball x ((2 : ℝ) ^ k)) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (α * p - s))) ^
          (1 / (p - 1))
      ≤ ∑' k : ℤ, c * (f₁ k + f₂ k) := by
        refine tsum_le_tsum fun k ↦ ?_
        rw [FunLike.coe_add, Pi.add_apply, add_mul]
        have hrpow := ennreal_rpow_add_le_of_pos hθ
          (μ₁ (ball x ((2 : ℝ) ^ k)) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (α * p - s)))
          (μ₂ (ball x ((2 : ℝ) ^ k)) * ENNReal.ofReal (((2 : ℝ) ^ k) ^ (α * p - s)))
        rwa [wolffExponent_sub_one hp] at hrpow
    _ = c * ∑' k : ℤ, (f₁ k + f₂ k) := ENNReal.tsum_mul_left
    _ = c * (∑' k : ℤ, f₁ k + ∑' k : ℤ, f₂ k) := by rw [tsum_add]

/-- Pure subadditivity of `TauCeti.wolffPotential` in the superquadratic regime $2 \le p$. -/
theorem wolffPotential_add_le_of_two_le (μ₁ μ₂ : Measure X) (α : ℝ) {p : ℝ} (hp : 2 ≤ p)
    (s : ℝ) (x : X) :
    TauCeti.wolffPotential (μ₁ + μ₂) α p s x ≤
      TauCeti.wolffPotential μ₁ α p s x + TauCeti.wolffPotential μ₂ α p s x := by
  have h := wolffPotential_add_le_of_one_lt μ₁ μ₂ α (one_lt_two.trans_le hp) s x
  rwa [wolffQuasiConst_eq_one_of_two_le hp, one_mul] at h

/-- Pure subadditivity of `TauCeti.dyadicWolffPotential` in the superquadratic regime $2 \le p$. -/
theorem dyadicWolffPotential_add_le_of_two_le (μ₁ μ₂ : Measure X) (α : ℝ) {p : ℝ} (hp : 2 ≤ p)
    (s : ℝ) (x : X) :
    TauCeti.dyadicWolffPotential (μ₁ + μ₂) α p s x ≤
      TauCeti.dyadicWolffPotential μ₁ α p s x + TauCeti.dyadicWolffPotential μ₂ α p s x := by
  have h := dyadicWolffPotential_add_le_of_one_lt μ₁ μ₂ α (one_lt_two.trans_le hp) s x
  rwa [wolffQuasiConst_eq_one_of_two_le hp, one_mul] at h

end WolffQuasiSubadditivity

/-! ### 3. Sharpness Equality and Concrete $\mathbb{R}^3$ Witnesses -/

section SharpnessAndWitnesses

/-- Exact attainment on equal measures `μ + μ` for `1 < p`: the $R$-truncated Hedberg–Wolff
potential of `μ + μ` equals `2 ^ ((2 - p) / (p - 1))` times the sum of the two potentials. -/
theorem truncatedWolffPotential_add_self_eq
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (α : ℝ) {p : ℝ} (hp : 1 < p) (s R : ℝ) (x : X) :
    TauCeti.truncatedWolffPotential (μ + μ) α p s R x =
      ENNReal.ofReal ((2 : ℝ) ^ ((2 - p) / (p - 1))) *
        (TauCeti.truncatedWolffPotential μ α p s R x +
          TauCeti.truncatedWolffPotential μ α p s R x) := by
  have hadd : μ + μ = (2 : ℝ≥0∞) • μ := by
    ext A _
    simp [two_mul]
  have hexp : (2 - p) / (p - 1) + 1 = 1 / (p - 1) := by
    have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
    field_simp [hp1]
    ring
  have h2pow : ENNReal.ofReal ((2 : ℝ) ^ ((2 - p) / (p - 1))) * 2 = (2 : ℝ≥0∞) ^ (1 / (p - 1)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _),
      ← Real.rpow_add_one two_ne_zero, hexp, ENNReal.ofReal_rpow_of_pos zero_lt_two]
  rw [hadd, TauCeti.truncatedWolffPotential_smul_ennreal 2 μ α hp s R x, ← two_mul, ← mul_assoc,
    h2pow]

/-- For `1 < p ≤ 2`, equal measures `μ + μ` attain the exact `max 1 (2 ^ ((2 - p) / (p - 1)))`
factor in `truncatedWolffPotential_add_le_of_one_lt`. -/
theorem truncatedWolffPotential_add_self_eq_max
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (α : ℝ) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (s R : ℝ) (x : X) :
    TauCeti.truncatedWolffPotential (μ + μ) α p s R x =
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ ((2 - p) / (p - 1)))) *
        (TauCeti.truncatedWolffPotential μ α p s R x +
          TauCeti.truncatedWolffPotential μ α p s R x) := by
  have hexp : 0 ≤ (2 - p) / (p - 1) := div_nonneg (sub_nonneg.mpr hp2) (sub_pos.mpr hp1).le
  have h2 : 1 ≤ (2 : ℝ) ^ ((2 - p) / (p - 1)) := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hexp
  rw [max_eq_right h2]
  exact truncatedWolffPotential_add_self_eq μ α hp1 s R x

/-- Non-vacuity witness on $\mathbb{R}^3$ at $p = 3 / 2$ ($1 < p < 2$) away from the supports of
two Dirac measures $\mu_1 = \delta_0$ and $\mu_2 = \delta_{-e_0}$: at $x = e_0$, the truncated
Hedberg–Wolff potential of $\mu_1 + \mu_2$ at radius $R = 3$ is strictly positive and finite. -/
theorem truncatedWolffPotential_add_dirac_euclideanThree_pos_lt_top :
    0 < TauCeti.truncatedWolffPotential
        (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3)) +
          Measure.dirac (-EuclideanSpace.single 0 (1 : ℝ))) 1 (3 / 2 : ℝ) 3 3
        (EuclideanSpace.single 0 (1 : ℝ)) ∧
      TauCeti.truncatedWolffPotential
        (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3)) +
          Measure.dirac (-EuclideanSpace.single 0 (1 : ℝ))) 1 (3 / 2 : ℝ) 3 3
        (EuclideanSpace.single 0 (1 : ℝ)) < ∞ := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let e₀ : E3 := EuclideanSpace.single 0 (1 : ℝ)
  let x₁ : E3 := -e₀
  let μ₁ : Measure E3 := Measure.dirac 0
  let μ₂ : Measure E3 := Measure.dirac x₁
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 0
  have hd0 : dist e₀ 0 = 1 := by rw [dist_zero_right, he₀_norm]
  have hne0 : e₀ ≠ 0 := fun h ↦ zero_ne_one (by rw [h, dist_self] at hd0; exact hd0)
  have hx₁_eq : e₀ - x₁ = (2 : ℝ) • e₀ := by
    dsimp only [x₁]
    rw [sub_neg_eq_add, two_smul]
  have hd1 : dist e₀ x₁ = 2 := by
    rw [dist_eq_norm, hx₁_eq, norm_smul, Real.norm_ofNat, he₀_norm, mul_one]
  have hne1 : e₀ ≠ x₁ := fun h ↦ absurd (by rw [h, dist_self] at hd1; exact hd1) (by norm_num)
  have hw₁ : TauCeti.truncatedWolffPotential μ₁ 1 (3 / 2 : ℝ) 3 3 e₀ =
      ENNReal.ofReal (((3 / 2 : ℝ) - 1) / (3 - 1 * (3 / 2)) *
        (dist e₀ 0 ^ (-(3 - 1 * (3 / 2 : ℝ)) / ((3 / 2 : ℝ) - 1)) -
          (3 : ℝ) ^ (-(3 - 1 * (3 / 2 : ℝ)) / ((3 / 2 : ℝ) - 1)))) :=
    TauCeti.truncatedWolffPotential_dirac_of_dist_lt hne0 (by norm_num) (by norm_num)
      (by rw [hd0]; norm_num)
  have hw₂ : TauCeti.truncatedWolffPotential μ₂ 1 (3 / 2 : ℝ) 3 3 e₀ =
      ENNReal.ofReal (((3 / 2 : ℝ) - 1) / (3 - 1 * (3 / 2)) *
        (dist e₀ x₁ ^ (-(3 - 1 * (3 / 2 : ℝ)) / ((3 / 2 : ℝ) - 1)) -
          (3 : ℝ) ^ (-(3 - 1 * (3 / 2 : ℝ)) / ((3 / 2 : ℝ) - 1)))) :=
    TauCeti.truncatedWolffPotential_dirac_of_dist_lt hne1 (by norm_num) (by norm_num)
      (by rw [hd1]; norm_num)
  have hw₁_pos : 0 < TauCeti.truncatedWolffPotential μ₁ 1 (3 / 2 : ℝ) 3 3 e₀ := by
    rw [hw₁, hd0, ENNReal.ofReal_pos]
    norm_num
  have hw₁_lt : TauCeti.truncatedWolffPotential μ₁ 1 (3 / 2 : ℝ) 3 3 e₀ < ∞ :=
    hw₁ ▸ ENNReal.ofReal_lt_top
  have hw₂_lt : TauCeti.truncatedWolffPotential μ₂ 1 (3 / 2 : ℝ) 3 3 e₀ < ∞ :=
    hw₂ ▸ ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · exact hw₁_pos.trans_le
      (TauCeti.truncatedWolffPotential_mono (Measure.le_add_right le_rfl) 1 (by norm_num) 3 3 e₀)
  · have hup :=
      truncatedWolffPotential_add_le_of_one_lt μ₁ μ₂ 1 (by norm_num : (1 : ℝ) < 3 / 2) 3 3 e₀
    exact hup.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hw₁_lt, hw₂_lt⟩))

/-- Concrete sharpness witness on $\mathbb{R}^3$ for $1 < p < 2$: for $\mu = \delta_0$ and
$x = e_0 = \mathrm{EuclideanSpace.single}\,0\,1$, the truncated potential at $R = 2$ is strictly
positive and finite, the quasi-subadditivity factor $2^{(2 - p)/(p - 1)}$ is strictly greater than
$1$, and $\mu + \mu$ attains exact equality. -/
theorem truncatedWolffPotential_dirac_euclideanThree_sharpness {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    0 < TauCeti.truncatedWolffPotential (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))) 1 p 3 2
        (EuclideanSpace.single 0 (1 : ℝ)) ∧
      TauCeti.truncatedWolffPotential (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))) 1 p 3 2
        (EuclideanSpace.single 0 (1 : ℝ)) < ∞ ∧
      1 < (2 : ℝ) ^ ((2 - p) / (p - 1)) ∧
      TauCeti.truncatedWolffPotential
          (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3)) +
            Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))) 1 p 3 2
          (EuclideanSpace.single 0 (1 : ℝ)) =
        ENNReal.ofReal ((2 : ℝ) ^ ((2 - p) / (p - 1))) *
          (TauCeti.truncatedWolffPotential
              (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))) 1 p 3 2
              (EuclideanSpace.single 0 (1 : ℝ)) +
            TauCeti.truncatedWolffPotential
              (Measure.dirac (0 : EuclideanSpace ℝ (Fin 3))) 1 p 3 2
              (EuclideanSpace.single 0 (1 : ℝ))) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let e₀ : E3 := EuclideanSpace.single 0 (1 : ℝ)
  have hd : dist e₀ 0 = 1 := by
    rw [dist_zero_right, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 0]
  have hne : e₀ ≠ 0 := fun h ↦ zero_ne_one (by rw [h, dist_self] at hd; exact hd)
  have hp3 : 1 * p < 3 := by linarith
  have hw : TauCeti.truncatedWolffPotential (Measure.dirac (0 : E3)) 1 p 3 2 e₀ =
      ENNReal.ofReal ((p - 1) / (3 - 1 * p) *
        (dist e₀ 0 ^ (-(3 - 1 * p) / (p - 1)) - (2 : ℝ) ^ (-(3 - 1 * p) / (p - 1)))) :=
    TauCeti.truncatedWolffPotential_dirac_of_dist_lt hne hp1 hp3 (by rw [hd]; norm_num)
  have hw_pos : 0 < TauCeti.truncatedWolffPotential (Measure.dirac (0 : E3)) 1 p 3 2 e₀ := by
    rw [hw, hd, Real.one_rpow, ENNReal.ofReal_pos]
    have hcoeff : 0 < (p - 1) / (3 - 1 * p) := div_pos (sub_pos.mpr hp1) (sub_pos.mpr hp3)
    have hexp_neg : -(3 - 1 * p) / (p - 1) < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr hp3)) (sub_pos.mpr hp1)
    have h2lt : (2 : ℝ) ^ (-(3 - 1 * p) / (p - 1)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hexp_neg
    exact mul_pos hcoeff (sub_pos.mpr h2lt)
  have hw_lt : TauCeti.truncatedWolffPotential (Measure.dirac (0 : E3)) 1 p 3 2 e₀ < ∞ :=
    hw ▸ ENNReal.ofReal_lt_top
  have hconst_gt : 1 < (2 : ℝ) ^ ((2 - p) / (p - 1)) :=
    Real.one_lt_rpow one_lt_two (div_pos (sub_pos.mpr hp2) (sub_pos.mpr hp1))
  exact ⟨hw_pos, hw_lt, hconst_gt,
    truncatedWolffPotential_add_self_eq (Measure.dirac (0 : E3)) 1 hp1 3 2 e₀⟩

end SharpnessAndWitnesses

end TauCeti.PDE

end
