module

public import PaperLib.Statistics.LinearModel.SphericalAngle
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm
import TauCeti.Probability.Distributions.Gamma.Beta

/-!
# Elliptical Gaussian Spherical-Cap Bounds and Subspace $\Psi$-Tail Inequalities

Sharp $2 / \pi$ spherical-cap upper tail bounds for isotropic standard Gaussian vectors,
density-comparison spherical-cap upper bounds for anisotropic (elliptical) centered Gaussian
vectors with covariance satisfying $c I \le S \le I$ (both in ambient Euclidean space and on
arbitrary linear subspaces), and a Chernoff $\Psi$-tail inequality for the squared Euclidean norm
of subspace projections of centered Gaussian vectors with covariance $D \le I$.

## Main declarations

- `ProbabilityTheory.HasLaw.measureReal_cosSqAngle_ge_le_two_div_pi`,
  `ProbabilityTheory.HasLaw.measureReal_cosSqAngle_starProjection_ge_le_two_div_pi`: sharp
  $(2 / \pi)(\arccos \gamma)^{d - 1}$ spherical-cap upper tail bounds for isotropic standard
  Gaussian vectors in ambient space and on orthogonal complements of dimension at least $2$.
- `ProbabilityTheory.HasLaw.measureReal_cosSqAngle_ge_le_of_le_posSemidef`,
  `ProbabilityTheory.HasLaw.measureReal_cosSqAngle_starProjection_ge_le_of_le`: elliptical
  Gaussian spherical-cap upper tail bounds under Loewner sandwiching $c I \le S \le I$ and under
  subspace coercivity $c \|v\|^2 \le \langle v, D v \rangle$ with $0 \le D \le I$.
- `ProbabilityTheory.HasLaw.measureReal_norm_sq_starProjection_ge_psi_of_le_one`: quadratic
  subspace projection Chernoff $\Psi$-tail bound
  $\mathbb{P}(\|P_K Z\|^2 \ge d x) \le \exp(-(d / 2)(x - 1 - \log x))$ for
  $Z \sim \mathcal{N}(0, D)$ with $0 \le D \le I$, $d = \dim K$, and $x \ge 1$.
- `ProbabilityTheory.measureReal_cosSqAngle_ge_fin_two_eq_two_div_pi`,
  `ProbabilityTheory.ellipticalAngle_fin_three_witness`: planar $d = 2$ exact sharpness witness for
  the $2 / \pi$ prefactor and concrete `EuclideanSpace ℝ (Fin 3)` non-vacuity witness exercising
  the $c = 1 / 2$ elliptical bound, $c = 1$ isotropic recovery, subspace projection cap bound, and
  $\Psi$-tail bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Matrix MatrixOrder ENNReal

namespace ProbabilityTheory

/-! ### Part 1: Sharp `2 / π` Spherical-Cap Upper Tail Bounds -/

section SharpSphericalCap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Trigonometric integral representation of the incomplete beta kernel at `sin α ^ 2` for
`d ≥ 2` and `α ∈ [0, π / 2]`. -/
private theorem integral_sin_sq_beta_kernel' {d : ℕ} (hd : 2 ≤ d) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) (π / 2)) :
    ∫ t in (0 : ℝ)..(sin α ^ 2),
        t ^ (((d : ℝ) - 1) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) =
      2 * ∫ θ in (0 : ℝ)..α, sin θ ^ (d - 2) := by
  rcases hα.1.eq_or_lt with rfl | hα0
  · simp
  set g : ℝ → ℝ := fun θ ↦ sin θ ^ 2
  set f : ℝ → ℝ := fun t ↦ t ^ (((d : ℝ) - 1) / 2 - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) α,
      HasDerivWithinAt g (2 * sin θ * cos θ) (Ioo 0 α) θ := by
    intro θ _
    have hd1 : HasDerivAt (fun θ ↦ sin θ ^ 2) (2 * sin θ ^ 1 * cos θ) θ :=
      (Real.hasDerivAt_sin θ).pow 2
    simpa only [pow_one] using hd1.hasDerivWithinAt
  have hinj : InjOn g (Ioo (0 : ℝ) α) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hs₁ : 0 ≤ sin θ₁ := sin_nonneg_of_nonneg_of_le_pi hθ₁.1.le (by linarith [hα.2, hθ₁.2])
    have hs₂ : 0 ≤ sin θ₂ := sin_nonneg_of_nonneg_of_le_pi hθ₂.1.le (by linarith [hα.2, hθ₂.2])
    have hsin_eq : sin θ₁ = sin θ₂ := by nlinarith
    exact strictMonoOn_sin.injOn
      ⟨by linarith [pi_pos, hθ₁.1], hθ₁.2.le.trans hα.2⟩
      ⟨by linarith [pi_pos, hθ₂.1], hθ₂.2.le.trans hα.2⟩ hsin_eq
  have himg : g '' Ioo (0 : ℝ) α = Ioo (0 : ℝ) (sin α ^ 2) := by
    apply Subset.antisymm
    · rintro _ ⟨θ, hθ, rfl⟩
      have hs0 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hα.2, hθ.2])
      have hsα : sin θ < sin α :=
        strictMonoOn_sin ⟨by linarith [pi_pos, hθ.1], hθ.2.le.trans hα.2⟩
          ⟨by linarith [pi_pos], hα.2⟩ hθ.2
      exact ⟨pow_pos hs0 2, sq_lt_sq' (by linarith) hsα⟩
    · intro y hy
      have hy_sqrt_pos : 0 < √y := Real.sqrt_pos.mpr hy.1
      have hsinα_pos : 0 < sin α := sin_pos_of_pos_of_lt_pi hα0 (by linarith [hα.2, pi_pos])
      have hy_sqrt_lt : √y < sin α := by
        rw [← Real.sqrt_sq hsinα_pos.le]
        exact Real.sqrt_lt_sqrt hy.1.le hy.2
      refine ⟨arcsin (√y), ⟨arcsin_pos.mpr hy_sqrt_pos, ?_⟩, ?_⟩
      · have harcsin_sin : arcsin (sin α) = α := arcsin_sin (by linarith [pi_pos]) hα.2
        rw [← harcsin_sin]
        exact arcsin_lt_arcsin (by linarith) hy_sqrt_lt (sin_le_one α)
      · dsimp [g]
        rw [sin_arcsin (by linarith) (hy_sqrt_lt.le.trans (sin_le_one α)),
          Real.sq_sqrt hy.1.le]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj f
  rw [himg] at hcov
  have hcongr : ∀ θ ∈ Ioo (0 : ℝ) α,
      |2 * sin θ * cos θ| • f (g θ) = 2 * sin θ ^ (d - 2) := by
    intro θ hθ
    have hs_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hα.2, hθ.2])
    have hc_pos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hθ.1], hθ.2.trans_le hα.2⟩
    change |2 * sin θ * cos θ| *
      ((sin θ ^ 2) ^ (((d : ℝ) - 1) / 2 - 1) * (1 - sin θ ^ 2) ^ ((1 / 2 : ℝ) - 1)) = _
    have h1mc : 1 - sin θ ^ 2 = cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
    rw [abs_of_pos (by positivity), h1mc,
      ← Real.rpow_natCast (sin θ) 2, ← Real.rpow_natCast (cos θ) 2,
      ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul hc_pos.le]
    have hexp1 : ((2 : ℕ) : ℝ) * (((d : ℝ) - 1) / 2 - 1) = (d : ℝ) - 3 := by push_cast; ring
    have hexp2 : ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) - 1) = -1 := by norm_num
    rw [hexp1, hexp2, Real.rpow_neg_one]
    have hsin_pow : sin θ * sin θ ^ ((d : ℝ) - 3) = sin θ ^ (d - 2) := by
      have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub hd
      rw [← Real.rpow_natCast (sin θ) (d - 2), hd2,
        show (d : ℝ) - 2 = 1 + ((d : ℝ) - 3) by ring, Real.rpow_add hs_pos, Real.rpow_one]
    calc
      2 * sin θ * cos θ * (sin θ ^ ((d : ℝ) - 3) * (cos θ)⁻¹)
          = 2 * (cos θ * (cos θ)⁻¹) * (sin θ * sin θ ^ ((d : ℝ) - 3)) := by ring
      _ = 2 * sin θ ^ (d - 2) := by rw [mul_inv_cancel₀ hc_pos.ne', mul_one, hsin_pow]
  have hsin_pos : 0 ≤ sin α ^ 2 := sq_nonneg _
  rw [intervalIntegral.integral_of_le hsin_pos, integral_Ioc_eq_integral_Ioo,
    show (fun x ↦ x ^ (((d : ℝ) - 1) / 2 - 1) * (1 - x) ^ ((1 / 2 : ℝ) - 1)) = f from rfl,
    hcov, setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hα0.le]

/-- Exact spherical-cap integral ratio for `regularizedIncompleteBeta ((d - 1) / 2) (1 / 2)
(sin α ^ 2)` when `d ≥ 2` and `α ∈ [0, π / 2]`. -/
private theorem regularizedIncompleteBeta_sin_sq_eq_div_integral_sin_pow'
    {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) (π / 2)) :
    regularizedIncompleteBeta (((d : ℝ) - 1) / 2) (1 / 2) (sin α ^ 2) =
      (∫ θ in (0 : ℝ)..α, sin θ ^ (d - 2)) /
        (∫ θ in (0 : ℝ)..(π / 2), sin θ ^ (d - 2)) := by
  have ha : 0 < ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    linarith
  have hmem : sin α ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, sin_sq_le_one α⟩
  have hfull := integral_sin_sq_beta_kernel' hd ⟨(by positivity : (0 : ℝ) ≤ π / 2), le_rfl⟩
  rw [sin_pi_div_two, one_pow, integral_rpow_mul_one_sub_rpow ha (by norm_num)] at hfull
  rw [regularizedIncompleteBeta_def_of_mem_Icc ha (by norm_num) hmem,
    integral_sin_sq_beta_kernel' hd hα, hfull,
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- Closed and open upper tails agree for `betaMeasure α β` with positive parameters. -/
private theorem betaMeasure_real_Ici_eq_Ioi' {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    (betaMeasure α β).real (Ici x) = (betaMeasure α β).real (Ioi x) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have h0 : betaMeasure α β {x} = 0 :=
    (Measure.continuousAt_cdf_iff (betaMeasure α β) x).mp
      (continuous_cdf_betaMeasure hα hβ).continuousAt
  exact measureReal_congr (Ioi_ae_eq_Ici' h0).symm

/-- Exact trigonometric integral formula for `P.real {ω | γ ^ 2 ≤ cosSqAngle (U ω) v}` when
`U ~ N(0, I_E)`, `2 ≤ finrank ℝ E`, `v ≠ 0`, and `γ ∈ [0, 1]`. -/
private theorem HasLaw.measureReal_cosSqAngle_ge_eq_div_integral_sin_pow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → E}
    (hU : HasLaw U (stdGaussian E) P) (hd : 2 ≤ Module.finrank ℝ E)
    {v : E} (hv : v ≠ 0) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    P.real {ω | γ ^ 2 ≤ cosSqAngle (U ω) v} =
      (∫ θ in (0 : ℝ)..arccos γ, sin θ ^ (Module.finrank ℝ E - 2)) /
        (∫ θ in (0 : ℝ)..(π / 2), sin θ ^ (Module.finrank ℝ E - 2)) := by
  set d := Module.finrank ℝ E
  have hlaw := hU.cosSqAngle_stdGaussian_right hd hv
  have hb_pos : 0 < ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
    linarith
  have hprob : P.real {ω | γ ^ 2 ≤ cosSqAngle (U ω) v} =
      regularizedIncompleteBeta (((d : ℝ) - 1) / 2) (1 / 2) (1 - γ ^ 2) := by
    rw [hlaw.measureReal_eq (p := fun y ↦ γ ^ 2 ≤ y) measurableSet_Ici]
    change (betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)).real (Ici (γ ^ 2)) = _
    rw [betaMeasure_real_Ici_eq_Ioi' (by norm_num) hb_pos,
      measureReal_Ioi_betaMeasure (by norm_num) hb_pos,
      regularizedIncompleteBeta_symm hb_pos (by norm_num) (1 - γ ^ 2)]
    ring_nf
  have hφ_mem : arccos γ ∈ Icc (0 : ℝ) (π / 2) :=
    ⟨arccos_nonneg γ, arccos_le_pi_div_two.mpr hγ.1⟩
  have hsin_φ : sin (arccos γ) ^ 2 = 1 - γ ^ 2 := by
    rw [sin_arccos, Real.sq_sqrt (by nlinarith [hγ.1, hγ.2])]
  rw [hprob, ← hsin_φ, regularizedIncompleteBeta_sin_sq_eq_div_integral_sin_pow' hd hφ_mem]

/-- **Sharp `2 / π` Spherical-Cap Upper Tail Bound**:
for `U ~ N(0, I_E)` in dimension `d ≥ 2`, any vector `v : E` (including `v = 0`), and
`γ ∈ [0, 1]`, `P.real {ω | γ ^ 2 ≤ cosSqAngle (U ω) v} ≤ (2 / π) * (arccos γ) ^ (d - 1)`.
This improves the prefactor `2` of `HasLaw.measureReal_cosSqAngle_ge_le` to the sharp constant
`2 / π`, which is attained with equality in dimension `d = 2`. -/
theorem HasLaw.measureReal_cosSqAngle_ge_le_two_div_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → E}
    (hU : HasLaw U (stdGaussian E) P) (hd : 2 ≤ Module.finrank ℝ E)
    (v : E) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    P.real {ω | γ ^ 2 ≤ cosSqAngle (U ω) v} ≤
      (2 / π) * (arccos γ) ^ (Module.finrank ℝ E - 1) := by
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  set d := Module.finrank ℝ E
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [cosSqAngle_zero_right]
    rcases hγ.1.eq_or_lt with rfl | hγ0
    · rw [arccos_zero]
      have hpi2 : 1 ≤ π / 2 := by linarith [Real.two_le_pi]
      have hpow : 1 ≤ (π / 2) ^ (d - 2) := one_le_pow₀ hpi2
      have hsplit : d - 1 = (d - 2) + 1 := by omega
      have hcancel : (2 / π) * (π / 2) ^ (d - 1) = (π / 2) ^ (d - 2) := by
        rw [hsplit, pow_succ, ← mul_assoc, mul_comm (2 / π), mul_assoc,
          show (2 / π) * (π / 2) = (1 : ℝ) by field_simp [pi_ne_zero], mul_one]
      calc
        P.real _ ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
        _ ≤ (π / 2) ^ (d - 2) := hpow
        _ = (2 / π) * (π / 2) ^ (d - 1) := hcancel.symm
    · have hemp : {ω : Ω | γ ^ 2 ≤ (0 : ℝ)} = ∅ := by
        ext ω
        simp [not_le.mpr (pow_pos hγ0 2)]
      rw [hemp, measureReal_empty]
      have harc : 0 ≤ arccos γ := arccos_nonneg γ
      positivity
  · rw [hU.measureReal_cosSqAngle_ge_eq_div_integral_sin_pow hd hv hγ]
    set φ : ℝ := arccos γ
    have hφ_mem : φ ∈ Icc (0 : ℝ) (π / 2) :=
      ⟨arccos_nonneg γ, arccos_le_pi_div_two.mpr hγ.1⟩
    set k : ℕ := d - 2
    have hk1 : k + 1 = d - 1 := by omega
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hcast_k : ((k : ℝ) + 1) = (d : ℝ) - 1 := by
      have : ((k + 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [hk1, hcast]
      push_cast at this
      exact this
    have hnum_le : (∫ θ in (0 : ℝ)..φ, sin θ ^ k) ≤ φ ^ (d - 1) / ((d : ℝ) - 1) := by
      have hint1 : IntervalIntegrable (fun θ ↦ sin θ ^ k) volume 0 φ :=
        (continuous_sin.pow k).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun θ ↦ θ ^ k) volume 0 φ :=
        (continuous_pow k).intervalIntegrable _ _
      have hle : (∫ θ in (0 : ℝ)..φ, sin θ ^ k) ≤ ∫ θ in (0 : ℝ)..φ, θ ^ k := by
        refine intervalIntegral.integral_mono_on hφ_mem.1 hint1 hint2 fun θ hθ ↦ ?_
        have hs0 : 0 ≤ sin θ :=
          sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, hφ_mem.2, pi_pos])
        exact pow_le_pow_left₀ hs0 (sin_le hθ.1) k
      rw [integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, hk1, hcast_k] at hle
      exact hle
    have hden_ge : π / (2 * ((d : ℝ) - 1)) ≤ ∫ θ in (0 : ℝ)..(π / 2), sin θ ^ k := by
      have hint1 : IntervalIntegrable (fun θ : ℝ ↦ ((2 / π) * θ) ^ k) volume 0 (π / 2) :=
        ((continuous_const.mul continuous_id).pow k).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun θ ↦ sin θ ^ k) volume 0 (π / 2) :=
        (continuous_sin.pow k).intervalIntegrable _ _
      have hle : (∫ θ in (0 : ℝ)..(π / 2), ((2 / π) * θ) ^ k) ≤
          ∫ θ in (0 : ℝ)..(π / 2), sin θ ^ k := by
        refine intervalIntegral.integral_mono_on (by positivity) hint1 hint2 fun θ hθ ↦ ?_
        have hjordan : (2 / π) * θ ≤ sin θ := by
          simpa [div_mul_eq_mul_div, mul_comm] using mul_le_sin hθ.1 hθ.2
        exact pow_le_pow_left₀ (mul_nonneg (by positivity) hθ.1) hjordan k
      have heval : (∫ θ in (0 : ℝ)..(π / 2), ((2 / π) * θ) ^ k) = π / (2 * ((d : ℝ) - 1)) := by
        simp_rw [mul_pow]
        rw [intervalIntegral.integral_const_mul, integral_pow,
          zero_pow (Nat.succ_ne_zero k), sub_zero]
        have hcancel : (2 / π) ^ k * (π / 2) ^ (k + 1) = π / 2 := by
          rw [pow_succ, ← mul_assoc, ← mul_pow,
            show (2 / π) * (π / 2) = (1 : ℝ) by field_simp [pi_ne_zero], one_pow, one_mul]
        rw [← mul_div_assoc, hcancel, hcast_k, div_div]
      linarith
    have hd1_pos : 0 < (d : ℝ) - 1 := by
      have : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
      linarith
    have hden_pos : 0 < π / (2 * ((d : ℝ) - 1)) := by positivity
    have hnum_nn : 0 ≤ φ ^ (d - 1) / ((d : ℝ) - 1) := div_nonneg (pow_nonneg hφ_mem.1 _) hd1_pos.le
    calc
      (∫ θ in (0 : ℝ)..φ, sin θ ^ k) / (∫ θ in (0 : ℝ)..(π / 2), sin θ ^ k)
          ≤ (φ ^ (d - 1) / ((d : ℝ) - 1)) / (π / (2 * ((d : ℝ) - 1))) :=
            div_le_div₀ hnum_nn hnum_le hden_pos hden_ge
      _ = (2 / π) * φ ^ (d - 1) := by
            field_simp [pi_ne_zero, hd1_pos.ne']

/-- **Projected Sharp `2 / π` Spherical-Cap Upper Tail Bound**:
for `U ~ N(0, I_E)`, any subspace `K` with `2 ≤ finrank Kᗮ`, any vector `x : E` (including
`Kᗮ.starProjection x = 0`), and `γ ∈ [0, 1]`,
`P.real {ω | γ ^ 2 ≤ cosSqAngle (Kᗮ.starProjection (U ω)) (Kᗮ.starProjection x)} ≤
  (2 / π) * (arccos γ) ^ (finrank Kᗮ - 1)`. -/
theorem HasLaw.measureReal_cosSqAngle_starProjection_ge_le_two_div_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → E}
    (hU : HasLaw U (stdGaussian E) P) {K : Submodule ℝ E}
    (hd : 2 ≤ Module.finrank ℝ ↥(Kᗮ)) (x : E) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    P.real {ω | γ ^ 2 ≤ cosSqAngle (Kᗮ.starProjection (U ω)) (Kᗮ.starProjection x)} ≤
      (2 / π) * (arccos γ) ^ (Module.finrank ℝ ↥(Kᗮ) - 1) := by
  have hiso : ∀ y z : E,
      cosSqAngle (Kᗮ.starProjection y) (Kᗮ.starProjection z) =
        cosSqAngle (Kᗮ.orthogonalProjectionOnto y) (Kᗮ.orthogonalProjectionOnto z) :=
    fun y z ↦ Kᗮ.subtypeₗᵢ.cosSqAngle_map _ _
  simp_rw [hiso]
  exact (hU.orthogonalProjectionOnto_stdGaussian Kᗮ).measureReal_cosSqAngle_ge_le_two_div_pi hd
    (Kᗮ.orthogonalProjectionOnto x) hγ

end SharpSphericalCap

/-! ### Part 2: Anisotropic / Elliptical Gaussian Spherical-Cap Bounds -/

section EllipticalSphericalCap

/-- A real Hermitian matrix with nonnegative quadratic form on `EuclideanSpace ℝ ι` is positive
semidefinite. -/
private theorem posSemidef_of_isHermitian_inner_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hpos : ∀ x : EuclideanSpace ℝ ι, 0 ≤ ⟪x, A.toEuclideanLin x⟫) :
    A.PosSemidef := by
  rw [hA.posSemidef_iff_eigenvalues_nonneg]
  intro j
  have heig := hA.toEuclideanLin_eigenvectorBasis j
  simp only [RCLike.ofReal_real_eq_id, id_eq] at heig
  have hnorm : ⟪hA.eigenvectorBasis j, hA.eigenvectorBasis j⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.norm_eq_one j, one_pow]
  have h0 := hpos (hA.eigenvectorBasis j)
  rw [heig, real_inner_smul_right, hnorm, mul_one] at h0
  exact h0

/-- A positive-definite real matrix `S` satisfying `S ≤ 1` obeys `‖z‖ ^ 2 ≤ ⟪z, S⁻¹ z⟫` for every
`z : EuclideanSpace ℝ ι`. -/
private theorem norm_sq_le_inner_inv_toEuclideanLin
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS_pd : S.PosDef) (hS_le : S ≤ 1) (z : EuclideanSpace ℝ ι) :
    ‖z‖ ^ 2 ≤ ⟪z, S⁻¹.toEuclideanLin z⟫ := by
  set R : Matrix ι ι ℝ := CFC.sqrt S
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS_pd.posSemidef.nonneg
  have hR_det_ne : R.det ≠ 0 := by
    intro h0
    have hdet := hS_pd.det_pos
    rw [← hRR, Matrix.det_mul, h0, mul_zero] at hdet
    exact lt_irrefl 0 hdet
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hR_det_ne)
  set x : EuclideanSpace ℝ ι := R⁻¹.toEuclideanLin z
  have hRx : R.toEuclideanLin x = z := by
    change R.toEuclideanLin (R⁻¹.toEuclideanLin z) = z
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      hR_mul_inv, Matrix.toLpLin_one, LinearMap.id_apply]
  have hx_norm_sq : ‖x‖ ^ 2 = ⟪z, S⁻¹.toEuclideanLin z⟫ := by
    have hconj : (R⁻¹).conjTranspose * 1 * R⁻¹ = S⁻¹ := by
      rw [mul_one, hR_psd.isHermitian.inv.eq, ← Matrix.mul_inv_rev, hRR]
    rw [← real_inner_self_eq_norm_sq, ← hconj,
      ← Matrix.inner_toEuclideanLin_toEuclideanLin R⁻¹ 1 z]
    simp [x]
  have hxSx : ⟪x, S.toEuclideanLin x⟫ = ‖z‖ ^ 2 := by
    have hS_conj : R.conjTranspose * 1 * R = S := by
      rw [mul_one, hR_psd.isHermitian.eq, hRR]
    rw [← hS_conj, ← Matrix.inner_toEuclideanLin_toEuclideanLin R 1 x, hRx]
    simp
  have h1mS : (1 - S).PosSemidef := Matrix.le_iff.mp hS_le
  have hnonneg : 0 ≤ ⟪x, (1 - S).toEuclideanLin x⟫ := by
    have h := (Matrix.isPositive_toEuclideanLin_iff.mpr h1mS).re_inner_nonneg_left x
    simpa only [RCLike.re_to_real, real_inner_comm] using h
  rw [map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
    inner_sub_right, real_inner_self_eq_norm_sq, hx_norm_sq, hxSx] at hnonneg
  linarith

/-- Density domination of a centered multivariate Gaussian `N(0, S)` with `c • 1 ≤ S ≤ 1` (`0 < c`)
by `c ^ (-d / 2)` times the standard isotropic Gaussian measure on `EuclideanSpace ℝ ι`. -/
private theorem multivariateGaussian_real_le_stdGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} {c : ℝ}
    (hc : 0 < c) (hc_le : c • (1 : Matrix ι ι ℝ) ≤ S) (hS_le : S ≤ 1)
    {A : Set (EuclideanSpace ℝ ι)} (hA : MeasurableSet A) :
    (multivariateGaussian 0 S).real A ≤
      c ^ (-(Fintype.card ι : ℝ) / 2) * (stdGaussian (EuclideanSpace ℝ ι)).real A := by
  have hc1_pd : (c • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hc
  have hS_pd : S.PosDef := by
    have hdiff : (S - c • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.le_iff.mp hc_le
    simpa only [add_sub_cancel] using hc1_pd.add_posSemidef hdiff
  have hdet_ge : c ^ Fintype.card ι ≤ S.det := by
    have h := hc1_pd.posSemidef.det_le_det hc_le
    simpa only [Matrix.det_smul, Matrix.det_one, mul_one] using h
  have hdet_rpow : S.det ^ (-(1 : ℝ) / 2) ≤ c ^ (-(Fintype.card ι : ℝ) / 2) := by
    have hc_pow_pos : 0 < c ^ Fintype.card ι := pow_pos hc _
    calc
      S.det ^ (-(1 : ℝ) / 2) ≤ (c ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos hc_pow_pos hdet_ge (by norm_num)
      _ = c ^ (-(Fintype.card ι : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
        congr 1
        ring
  set g : EuclideanSpace ℝ ι → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * exp (-‖z‖ ^ 2 / 2))
  have hpointwise : ∀ z : EuclideanSpace ℝ ι,
      multivariateGaussianPDF 0 S z ≤
        ENNReal.ofReal (c ^ (-(Fintype.card ι : ℝ) / 2)) * g z := by
    intro z
    rw [multivariateGaussianPDF_def, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
    apply ENNReal.ofReal_le_ofReal
    rw [multivariateGaussianPDFReal_def]
    simp only [sub_zero]
    have hexp : exp (-⟪z, S⁻¹.toEuclideanLin z⟫ / 2) ≤ exp (-‖z‖ ^ 2 / 2) := by
      apply exp_le_exp.mpr
      have hq := norm_sq_le_inner_inv_toEuclideanLin hS_pd hS_le z
      linarith
    have h2pi_nn : 0 ≤ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    calc
      (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          exp (-⟪z, S⁻¹.toEuclideanLin z⟫ / 2)
          ≤ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * c ^ (-(Fintype.card ι : ℝ) / 2) *
              exp (-‖z‖ ^ 2 / 2) := by
            have h1 : (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) ≤
                (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * c ^ (-(Fintype.card ι : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hdet_rpow h2pi_nn
            exact mul_le_mul h1 hexp (exp_nonneg _)
              (mul_nonneg h2pi_nn (Real.rpow_nonneg hc.le _))
      _ = c ^ (-(Fintype.card ι : ℝ) / 2) *
            ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * exp (-‖z‖ ^ 2 / 2)) := by ring
  have hmeas_le : multivariateGaussian 0 S A ≤
      ENNReal.ofReal (c ^ (-(Fintype.card ι : ℝ) / 2)) * stdGaussian (EuclideanSpace ℝ ι) A := by
    rw [multivariateGaussian_eq_withDensity hS_pd 0, stdGaussian_eq_withDensity,
      withDensity_apply _ hA, withDensity_apply _ hA,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun z _ ↦ hpointwise z)
  have hfin_rhs :
      ENNReal.ofReal (c ^ (-(Fintype.card ι : ℝ) / 2)) * stdGaussian (EuclideanSpace ℝ ι) A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  simpa only [Measure.real, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le _)] using
    ENNReal.toReal_mono hfin_rhs hmeas_le

/-- **Anisotropic / Elliptical Gaussian Spherical-Cap Upper Tail Bound**:
for a centered multivariate Gaussian vector `Z ~ N(0, S)` on `EuclideanSpace ℝ ι` with positive
dimension `0 < card ι` and covariance satisfying `c • 1 ≤ S ≤ 1` for `0 < c ≤ 1`, any vector
`w : EuclideanSpace ℝ ι`, and `γ ∈ [0, 1]`,
`P.real {ω | γ ^ 2 ≤ cosSqAngle (Z ω) w} ≤ 2 * c ^ (-card ι / 2) * (arccos γ) ^ (card ι - 1)`. -/
theorem HasLaw.measureReal_cosSqAngle_ge_le_of_le_posSemidef
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P) (hd : 0 < Fintype.card ι)
    {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hc_le : c • (1 : Matrix ι ι ℝ) ≤ S) (hS_le : S ≤ 1)
    (w : EuclideanSpace ℝ ι) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    P.real {ω | γ ^ 2 ≤ cosSqAngle (Z ω) w} ≤
      2 * c ^ (-(Fintype.card ι : ℝ) / 2) * (arccos γ) ^ (Fintype.card ι - 1) := by
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  rcases (by omega : Fintype.card ι = 1 ∨ 2 ≤ Fintype.card ι) with h1 | h2
  · rw [h1]
    simp only [Nat.cast_one, tsub_self, pow_zero, mul_one]
    have hc_ge_one : 1 ≤ c ^ (-(1 : ℝ) / 2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc hc₁ (by norm_num)
    calc
      P.real _ ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
      _ ≤ 2 * c ^ (-(1 : ℝ) / 2) := by linarith
  · have hA_meas : MeasurableSet {z : EuclideanSpace ℝ ι | γ ^ 2 ≤ cosSqAngle z w} :=
      measurableSet_Ici.preimage
        (measurable_cosSqAngle.comp (measurable_id.prodMk measurable_const))
    have hlaw_eq : P.real {ω | γ ^ 2 ≤ cosSqAngle (Z ω) w} =
        (multivariateGaussian 0 S).real {z | γ ^ 2 ≤ cosSqAngle z w} :=
      hZ.measureReal_eq hA_meas
    have hstd_law : HasLaw (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
        (stdGaussian (EuclideanSpace ℝ ι)) (stdGaussian (EuclideanSpace ℝ ι)) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι :=
      finrank_euclideanSpace
    have hstd_cap : (stdGaussian (EuclideanSpace ℝ ι)).real {z | γ ^ 2 ≤ cosSqAngle z w} ≤
        2 * (arccos γ) ^ (Fintype.card ι - 1) := by
      simpa only [id_eq, hfinrank] using
        hstd_law.measureReal_cosSqAngle_ge_le (hfinrank.symm ▸ h2) w hγ
    calc
      P.real {ω | γ ^ 2 ≤ cosSqAngle (Z ω) w}
          = (multivariateGaussian 0 S).real {z | γ ^ 2 ≤ cosSqAngle z w} := hlaw_eq
      _ ≤ c ^ (-(Fintype.card ι : ℝ) / 2) *
            (stdGaussian (EuclideanSpace ℝ ι)).real {z | γ ^ 2 ≤ cosSqAngle z w} :=
          multivariateGaussian_real_le_stdGaussian hc hc_le hS_le hA_meas
      _ ≤ c ^ (-(Fintype.card ι : ℝ) / 2) * (2 * (arccos γ) ^ (Fintype.card ι - 1)) :=
          mul_le_mul_of_nonneg_left hstd_cap (Real.rpow_nonneg hc.le _)
      _ = 2 * c ^ (-(Fintype.card ι : ℝ) / 2) * (arccos γ) ^ (Fintype.card ι - 1) := by ring

/-- Matrix representing the orthonormal-basis projection
`z ↦ (stdOrthonormalBasis ℝ K).repr (K.orthogonalProjectionOnto z)` from `EuclideanSpace ℝ κ` to
`EuclideanSpace ℝ (Fin (Module.finrank ℝ K))`. -/
private def subspaceProjMatrix {κ : Type*} [Fintype κ]
    (K : Submodule ℝ (EuclideanSpace ℝ κ)) : Matrix (Fin (Module.finrank ℝ K)) κ ℝ :=
  Matrix.of fun i j ↦ ((stdOrthonormalBasis ℝ K i : K) : EuclideanSpace ℝ κ) j

/-- Action of `subspaceProjMatrix K` on `EuclideanSpace ℝ κ` equals the orthonormal coordinate
representation of `K.orthogonalProjectionOnto`. -/
private theorem subspaceProjMatrix_toEuclideanLin
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : Submodule ℝ (EuclideanSpace ℝ κ))
    (x : EuclideanSpace ℝ κ) :
    (subspaceProjMatrix K).toEuclideanLin x =
      (stdOrthonormalBasis ℝ K).repr (K.orthogonalProjectionOnto x) := by
  ext i
  rw [OrthonormalBasis.repr_apply_apply]
  change ∑ j, ((stdOrthonormalBasis ℝ K i : K) : EuclideanSpace ℝ κ) j * x j = _
  have hinner : ⟪((stdOrthonormalBasis ℝ K i : K) : EuclideanSpace ℝ κ), x⟫ =
      ∑ j, ((stdOrthonormalBasis ℝ K i : K) : EuclideanSpace ℝ κ) j * x j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  rw [← hinner]
  have hproj : ⟪((stdOrthonormalBasis ℝ K i : K) : EuclideanSpace ℝ κ), x⟫ =
      ⟪((stdOrthonormalBasis ℝ K i : K) : EuclideanSpace ℝ κ), K.starProjection x⟫ := by
    have hortho : ⟪((stdOrthonormalBasis ℝ K i : K) : EuclideanSpace ℝ κ),
        x - K.starProjection x⟫ = 0 :=
      (Submodule.mem_orthogonal K _).mp (K.sub_starProjection_mem_orthogonal x) _
        (stdOrthonormalBasis ℝ K i).2
    rw [inner_sub_right] at hortho
    linarith
  rw [hproj, Submodule.starProjection_apply]
  rfl

/-- Transpose action of `subspaceProjMatrix K` is the isometric embedding of `Fin (finrank K)`
coordinates back into `K ≤ EuclideanSpace ℝ κ`. -/
private theorem subspaceProjMatrix_transpose_toEuclideanLin
    {κ : Type*} [Fintype κ] (K : Submodule ℝ (EuclideanSpace ℝ κ))
    (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ K))) :
    (subspaceProjMatrix K)ᵀ.toEuclideanLin u =
      (((stdOrthonormalBasis ℝ K).repr.symm u : K) : EuclideanSpace ℝ κ) := by
  have hsum : (stdOrthonormalBasis ℝ K).repr.symm u =
      ∑ i, u i • stdOrthonormalBasis ℝ K i := by
    have h := (stdOrthonormalBasis ℝ K).sum_repr ((stdOrthonormalBasis ℝ K).repr.symm u)
    simpa only [LinearIsometryEquiv.apply_symm_apply] using h.symm
  ext j
  rw [hsum, Submodule.coe_sum]
  change ∑ i, ((stdOrthonormalBasis ℝ K i : K) : EuclideanSpace ℝ κ) j * u i = _
  simp [Finset.sum_apply, mul_comm]

/-- `subspaceProjMatrix K * (subspaceProjMatrix K)ᵀ = 1`. -/
private theorem subspaceProjMatrix_mul_transpose
    {κ : Type*} [Fintype κ] (K : Submodule ℝ (EuclideanSpace ℝ κ)) :
    subspaceProjMatrix K * (subspaceProjMatrix K)ᵀ = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  change ∑ j, ((stdOrthonormalBasis ℝ K i : K) : EuclideanSpace ℝ κ) j *
      ((stdOrthonormalBasis ℝ K k : K) : EuclideanSpace ℝ κ) j = _
  have hinner : ⟪stdOrthonormalBasis ℝ K i, stdOrthonormalBasis ℝ K k⟫ =
      ∑ j, ((stdOrthonormalBasis ℝ K i : K) : EuclideanSpace ℝ κ) j *
        ((stdOrthonormalBasis ℝ K k : K) : EuclideanSpace ℝ κ) j := by
    change ⟪((stdOrthonormalBasis ℝ K i : K) : EuclideanSpace ℝ κ),
      ((stdOrthonormalBasis ℝ K k : K) : EuclideanSpace ℝ κ)⟫ = _
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  rw [← hinner, orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ K).orthonormal]

/-- **Projected Elliptical Gaussian Spherical-Cap Upper Tail Bound**:
for `Z ~ N(0, D)` on `EuclideanSpace ℝ κ` with `0 ≤ D ≤ 1`, a subspace `K` of positive dimension
`0 < finrank K` on which `D` is coercive with constant `c ∈ (0, 1]`
(`∀ v ∈ K, c * ‖v‖ ^ 2 ≤ ⟪v, D v⟫`), any `w : EuclideanSpace ℝ κ`, and `γ ∈ [0, 1]`,
`P.real {ω | γ ^ 2 ≤ cosSqAngle (K.starProjection (Z ω)) (K.starProjection w)} ≤
  2 * c ^ (-finrank K / 2) * (arccos γ) ^ (finrank K - 1)`. -/
theorem HasLaw.measureReal_cosSqAngle_starProjection_ge_le_of_le
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ κ}
    {D : Matrix κ κ ℝ} (hZ : HasLaw Z (multivariateGaussian 0 D) P)
    {K : Submodule ℝ (EuclideanSpace ℝ κ)} (hd : 0 < Module.finrank ℝ K)
    (hD_psd : D.PosSemidef) (hD_le : D ≤ 1)
    {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hc_sub : ∀ v : EuclideanSpace ℝ κ, v ∈ K → c * ‖v‖ ^ 2 ≤ ⟪v, D.toEuclideanLin v⟫)
    (w : EuclideanSpace ℝ κ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    P.real {ω | γ ^ 2 ≤ cosSqAngle (K.starProjection (Z ω)) (K.starProjection w)} ≤
      2 * c ^ (-(Module.finrank ℝ K : ℝ) / 2) * (arccos γ) ^ (Module.finrank ℝ K - 1) := by
  set L : Matrix (Fin (Module.finrank ℝ K)) κ ℝ := subspaceProjMatrix K
  set S : Matrix (Fin (Module.finrank ℝ K)) (Fin (Module.finrank ℝ K)) ℝ := L * D * Lᵀ
  have hL_map : (multivariateGaussian 0 D).map L.toEuclideanLin = multivariateGaussian 0 S := by
    simpa only [add_zero, map_zero] using map_affine_multivariateGaussian 0 hD_psd L 0
  have hLZ : HasLaw (fun ω ↦ L.toEuclideanLin (Z ω)) (multivariateGaussian 0 S) P :=
    (HasLaw.mk (by fun_prop) hL_map).fun_comp hZ
  have hS_psd : S.PosSemidef := by
    simpa only [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD_psd.mul_mul_conjTranspose_same L
  have hS_le : S ≤ 1 := by
    rw [Matrix.le_iff]
    have hdiff : 1 - S = L * (1 - D) * Lᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, subspaceProjMatrix_mul_transpose K]
    rw [hdiff]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.le_iff.mp hD_le).mul_mul_conjTranspose_same L
  have hc_le : c • (1 : Matrix (Fin (Module.finrank ℝ K)) (Fin (Module.finrank ℝ K)) ℝ) ≤ S := by
    rw [Matrix.le_iff]
    refine posSemidef_of_isHermitian_inner_nonneg
      (hS_psd.isHermitian.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c))) fun u ↦ ?_
    set v : EuclideanSpace ℝ κ := Lᵀ.toEuclideanLin u
    have hv_eq : v = (((stdOrthonormalBasis ℝ K).repr.symm u : K) : EuclideanSpace ℝ κ) :=
      subspaceProjMatrix_transpose_toEuclideanLin K u
    have hv_mem : v ∈ K := hv_eq ▸ ((stdOrthonormalBasis ℝ K).repr.symm u).2
    have hv_norm : ‖v‖ = ‖u‖ := by
      rw [hv_eq, Submodule.norm_coe, LinearIsometryEquiv.norm_map]
    have huSu : ⟪u, S.toEuclideanLin u⟫ = ⟪v, D.toEuclideanLin v⟫ := by
      have hS_eq : S = Lᵀᴴ * D * Lᵀ := by
        simp [S, Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [hS_eq, ← Matrix.inner_toEuclideanLin_toEuclideanLin Lᵀ D u]
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.id_apply, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, huSu, ← hv_norm]
    linarith [hc_sub v hv_mem]
  have hcos_eq : ∀ y z : EuclideanSpace ℝ κ,
      cosSqAngle (K.starProjection y) (K.starProjection z) =
        cosSqAngle (L.toEuclideanLin y) (L.toEuclideanLin z) := fun y z ↦ by
    rw [subspaceProjMatrix_toEuclideanLin, subspaceProjMatrix_toEuclideanLin]
    have h1 := ((stdOrthonormalBasis ℝ K).repr.toLinearIsometry).cosSqAngle_map
      (K.orthogonalProjectionOnto y) (K.orthogonalProjectionOnto z)
    have h2 := K.subtypeₗᵢ.cosSqAngle_map
      (K.orthogonalProjectionOnto y) (K.orthogonalProjectionOnto z)
    exact h2.trans h1.symm
  simp_rw [hcos_eq]
  have hbound := hLZ.measureReal_cosSqAngle_ge_le_of_le_posSemidef
    (by simpa only [Fintype.card_fin] using hd) hc hc₁ hc_le hS_le (L.toEuclideanLin w) hγ
  simpa only [Fintype.card_fin] using hbound

end EllipticalSphericalCap

/-! ### Part 3: Quadratic Subspace Chernoff $\Psi$-Tail for `D ≤ 1` -/

section QuadraticPsiTail

/-- Ambient quadratic Chernoff $\Psi$-tail bound: for `Z ~ N(0, S)` on `EuclideanSpace ℝ ι` with
`0 ≤ S ≤ 1` and `1 ≤ x`,
`P.real {ω | card ι * x ≤ ‖Z ω‖ ^ 2} ≤ exp (-(card ι / 2) * (x - 1 - log x))`. -/
private theorem HasLaw.measureReal_norm_sq_ge_psi_of_le_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hZ : HasLaw Z (multivariateGaussian 0 S) P)
    (hS_psd : S.PosSemidef) (hS_le : S ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    P.real {ω | (Fintype.card ι : ℝ) * x ≤ ‖Z ω‖ ^ 2} ≤
      Real.exp (-((Fintype.card ι : ℝ) / 2) * (x - 1 - Real.log x)) := by
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hx_pos : 0 < x := by linarith
  have hx_inv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
  have hx_inv_le : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  set t : ℝ := (1 - x⁻¹) / 2
  have ht_nn : 0 ≤ t := by dsimp [t]; linarith
  have h2t_eq : 2 * t = 1 - x⁻¹ := by dsimp [t]; ring
  have hlam_le_one : ∀ j : ι, hS_psd.isHermitian.eigenvalues j ≤ 1 := fun j ↦ by
    have h1mS : (1 - S).PosSemidef := Matrix.le_iff.mp hS_le
    have hnonneg : 0 ≤ ⟪hS_psd.isHermitian.eigenvectorBasis j,
        (1 - S).toEuclideanLin (hS_psd.isHermitian.eigenvectorBasis j)⟫ := by
      have h := (Matrix.isPositive_toEuclideanLin_iff.mpr h1mS).re_inner_nonneg_left
        (hS_psd.isHermitian.eigenvectorBasis j)
      simpa only [RCLike.re_to_real, real_inner_comm] using h
    have heig := hS_psd.isHermitian.toEuclideanLin_eigenvectorBasis j
    simp only [RCLike.ofReal_real_eq_id, id_eq] at heig
    have hnorm : ⟪hS_psd.isHermitian.eigenvectorBasis j,
        hS_psd.isHermitian.eigenvectorBasis j⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq,
        hS_psd.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one j, one_pow]
    rw [map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
      inner_sub_right, heig, real_inner_smul_right, hnorm, mul_one] at hnonneg
    linarith
  have hsand : CFC.sqrt S * (1 : Matrix ι ι ℝ) * CFC.sqrt S = S := by
    rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self S hS_psd.nonneg]
  have heig_bound : ∀ j : ι, x⁻¹ ≤ 1 - 2 * t * hS_psd.isHermitian.eigenvalues j := fun j ↦ by
    have hmul : 2 * t * hS_psd.isHermitian.eigenvalues j ≤ 2 * t * 1 :=
      mul_le_mul_of_nonneg_left (hlam_le_one j) (by linarith)
    linarith
  have hpd : (1 - (2 * t) • (CFC.sqrt S * (1 : Matrix ι ι ℝ) * CFC.sqrt S)).PosDef := by
    rw [hsand, hS_psd.isHermitian.posDef_one_sub_smul_iff]
    intro j
    linarith [heig_bound j]
  have hnorm_eq : (fun y : EuclideanSpace ℝ ι ↦ ⟪y, (1 : Matrix ι ι ℝ).toEuclideanLin y⟫) =
      fun y ↦ ‖y‖ ^ 2 := by
    ext y
    simp
  have hint_law : Integrable (fun y : EuclideanSpace ℝ ι ↦ exp (t * ‖y‖ ^ 2))
      (multivariateGaussian 0 S) := by
    have hmem := (mem_integrableExpSet_inner_toEuclideanLin_multivariateGaussian_iff S
      Matrix.isHermitian_one t).mpr hpd
    have hnorm_pt : ∀ y : EuclideanSpace ℝ ι, ⟪y, (1 : Matrix ι ι ℝ).toEuclideanLin y⟫ = ‖y‖ ^ 2 :=
      congrFun hnorm_eq
    simpa only [integrableExpSet, Set.mem_ofPred_eq, hnorm_pt] using hmem
  have hint : Integrable (fun ω ↦ exp (t * ‖Z ω‖ ^ 2)) P := by
    rw [← hZ.map_eq] at hint_law
    exact (integrable_map_measure hint_law.aestronglyMeasurable hZ.aemeasurable).mp hint_law
  have hmgf : mgf (fun ω ↦ ‖Z ω‖ ^ 2) P t = (1 - (2 * t) • S).det ^ (-1 / 2 : ℝ) := by
    have hmap : mgf (fun ω ↦ ‖Z ω‖ ^ 2) P t =
        mgf (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) (multivariateGaussian 0 S) t := by
      change mgf ((fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) ∘ Z) P t = _
      rw [← mgf_map hZ.aemeasurable (by fun_prop), hZ.map_eq]
    rw [hmap, ← hnorm_eq,
      mgf_inner_toEuclideanLin_multivariateGaussian_sqrt S Matrix.isHermitian_one hpd, hsand]
  have hdet_ge : (x⁻¹) ^ Fintype.card ι ≤ (1 - (2 * t) • S).det := by
    have hdet_eq := hS_psd.isHermitian.det_one_sub_smul (2 * t)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet_eq
    rw [hdet_eq]
    calc
      (x⁻¹) ^ Fintype.card ι = ∏ _j : ι, x⁻¹ := by simp
      _ ≤ ∏ j : ι, (1 - 2 * t * hS_psd.isHermitian.eigenvalues j) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hx_inv_pos.le) (fun j _ ↦ heig_bound j)
  have hmgf_le : (1 - (2 * t) • S).det ^ (-1 / 2 : ℝ) ≤ x ^ ((Fintype.card ι : ℝ) / 2) := by
    calc
      (1 - (2 * t) • S).det ^ (-1 / 2 : ℝ)
          ≤ ((x⁻¹) ^ Fintype.card ι) ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (pow_pos hx_inv_pos _) hdet_ge (by norm_num)
      _ = (x ^ (-1 : ℝ)) ^ ((Fintype.card ι : ℝ) * (-1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_inv_pos.le, Real.rpow_neg_one]
      _ = x ^ ((Fintype.card ι : ℝ) / 2) := by
        rw [← Real.rpow_mul hx_pos.le]
        congr 1
        ring
  have hchernoff := measure_ge_le_exp_mul_mgf ((Fintype.card ι : ℝ) * x) ht_nn hint
  calc
    P.real {ω | (Fintype.card ι : ℝ) * x ≤ ‖Z ω‖ ^ 2}
        ≤ exp (-t * ((Fintype.card ι : ℝ) * x)) * mgf (fun ω ↦ ‖Z ω‖ ^ 2) P t := hchernoff
    _ = exp (-t * ((Fintype.card ι : ℝ) * x)) * (1 - (2 * t) • S).det ^ (-1 / 2 : ℝ) := by
          rw [hmgf]
    _ ≤ exp (-t * ((Fintype.card ι : ℝ) * x)) * x ^ ((Fintype.card ι : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hmgf_le (exp_nonneg _)
    _ = exp (-((Fintype.card ι : ℝ) / 2) * (x - 1 - Real.log x)) := by
          rw [Real.rpow_def_of_pos hx_pos, ← exp_add]
          congr 1
          dsimp [t]
          have hinv : x⁻¹ * x = 1 := inv_mul_cancel₀ hx_pos.ne'
          calc
            -((1 - x⁻¹) / 2) * ((Fintype.card ι : ℝ) * x) +
                Real.log x * ((Fintype.card ι : ℝ) / 2)
                = -((Fintype.card ι : ℝ) / 2) * (x - x⁻¹ * x - Real.log x) := by ring
            _ = -((Fintype.card ι : ℝ) / 2) * (x - 1 - Real.log x) := by rw [hinv]

/-- **Quadratic Subspace Chernoff $\Psi$-Tail Bound for `D ≤ 1`**:
for a centered multivariate Gaussian vector `Z ~ N(0, D)` on `EuclideanSpace ℝ ι` with covariance
`0 ≤ D ≤ 1`, any linear subspace `K` (of dimension `d = finrank K`), and any `1 ≤ x`,
`P.real {ω | d * x ≤ ‖K.starProjection (Z ω)‖ ^ 2} ≤ exp (-(d / 2) * (x - 1 - log x))`. -/
theorem HasLaw.measureReal_norm_sq_starProjection_ge_psi_of_le_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    {D : Matrix ι ι ℝ} (hZ : HasLaw Z (multivariateGaussian 0 D) P)
    (hD_psd : D.PosSemidef) (hD_le : D ≤ 1)
    (K : Submodule ℝ (EuclideanSpace ℝ ι))
    {x : ℝ} (hx : 1 ≤ x) :
    P.real {ω | (Module.finrank ℝ K : ℝ) * x ≤ ‖K.starProjection (Z ω)‖ ^ 2} ≤
      Real.exp (-((Module.finrank ℝ K : ℝ) / 2) * (x - 1 - Real.log x)) := by
  set L : Matrix (Fin (Module.finrank ℝ K)) ι ℝ := subspaceProjMatrix K
  set S : Matrix (Fin (Module.finrank ℝ K)) (Fin (Module.finrank ℝ K)) ℝ := L * D * Lᵀ
  have hL_map : (multivariateGaussian 0 D).map L.toEuclideanLin = multivariateGaussian 0 S := by
    simpa only [add_zero, map_zero] using map_affine_multivariateGaussian 0 hD_psd L 0
  have hLZ : HasLaw (fun ω ↦ L.toEuclideanLin (Z ω)) (multivariateGaussian 0 S) P :=
    (HasLaw.mk (by fun_prop) hL_map).fun_comp hZ
  have hS_psd : S.PosSemidef := by
    simpa only [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD_psd.mul_mul_conjTranspose_same L
  have hS_le : S ≤ 1 := by
    rw [Matrix.le_iff]
    have hdiff : 1 - S = L * (1 - D) * Lᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, subspaceProjMatrix_mul_transpose K]
    rw [hdiff]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.le_iff.mp hD_le).mul_mul_conjTranspose_same L
  have hnorm_eq : ∀ z : EuclideanSpace ℝ ι, ‖K.starProjection z‖ = ‖L.toEuclideanLin z‖ :=
    fun z ↦ by
      rw [subspaceProjMatrix_toEuclideanLin, LinearIsometryEquiv.norm_map,
        Submodule.starProjection_apply, Submodule.norm_coe]
  simp_rw [hnorm_eq]
  simpa only [Fintype.card_fin] using
    hLZ.measureReal_norm_sq_ge_psi_of_le_one hS_psd hS_le hx

end QuadraticPsiTail

/-! ### Part 4: Sharpness and Concrete Non-Vacuity Witnesses -/

section Examples

/-- **Planar Sharpness Witness (`d = 2`) for the `2 / π` Spherical-Cap Bound**:
for a standard Gaussian vector on `EuclideanSpace ℝ (Fin 2)` and the first coordinate axis
`e₀ = single 0 1`, at `γ = 1 / 2` the upper tail equals `(2 / π) * arccos (1 / 2) = 2 / 3`,
attaining the upper bound of `HasLaw.measureReal_cosSqAngle_ge_le_two_div_pi` with exact equality
and certifying that the prefactor `2 / π` is sharp. -/
theorem measureReal_cosSqAngle_ge_fin_two_eq_two_div_pi :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let P₂ := stdGaussian E₂
    let e₀ : E₂ := EuclideanSpace.single 0 1
    P₂.real {u : E₂ | (1 / 2 : ℝ) ^ 2 ≤ cosSqAngle u e₀} =
        (2 / π) * (arccos (1 / 2 : ℝ)) ^ (Module.finrank ℝ E₂ - 1) ∧
      P₂.real {u : E₂ | (1 / 2 : ℝ) ^ 2 ≤ cosSqAngle u e₀} = 2 / 3 := by
  intro E₂ P₂ e₀
  have hU : HasLaw (id : E₂ → E₂) (stdGaussian E₂) P₂ := ⟨aemeasurable_id, Measure.map_id⟩
  have hdim : Module.finrank ℝ E₂ = 2 := by simp [E₂]
  have he₀ : e₀ ≠ 0 := by
    intro h
    have := congrArg (fun x : E₂ ↦ x 0) h
    simp [e₀] at this
  have hexact := hU.measureReal_cosSqAngle_ge_eq_div_integral_sin_pow
    (by omega : 2 ≤ Module.finrank ℝ E₂) he₀ (γ := 1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [id_eq, hdim, tsub_self, pow_zero, intervalIntegral.integral_const, smul_eq_mul,
    mul_one, sub_zero] at hexact
  have harccos : arccos (1 / 2 : ℝ) = π / 3 := by
    rw [show (1 / 2 : ℝ) = cos (π / 3) by rw [cos_pi_div_three]]
    exact arccos_cos (by positivity) (by linarith [pi_pos])
  have hratio : arccos (1 / 2 : ℝ) / (π / 2) = (2 / π) * arccos (1 / 2 : ℝ) := by
    field_simp [pi_ne_zero]
  have hval : (2 / π) * (arccos (1 / 2 : ℝ)) = 2 / 3 := by
    rw [harccos]
    field_simp [pi_ne_zero]
  rw [hdim]
  refine ⟨?_, ?_⟩
  · simpa only [show 2 - 1 = 1 by rfl, pow_one, hratio] using hexact
  · rw [hexact, hratio, hval]

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` exercising:
1. the anisotropic elliptical spherical-cap bound with `c = 1 / 2` and diagonal covariance
   `S = diag(1, 1 / 2, 1 / 2)`;
2. isotropic `c = 1` recovery on `stdGaussian (EuclideanSpace ℝ (Fin 3))`;
3. the projected elliptical spherical-cap bound on the 2D coordinate plane `K = (ℝ ∙ e₂)ᗮ` under
   singular covariance `D = diag(1, 3 / 4, 0)` with subspace coercivity `c = 3 / 4`; and
4. the strict sub-unit quadratic subspace Chernoff $\Psi$-tail bound on `K` at `x = 2`. -/
theorem ellipticalAngle_fin_three_witness :
    let E₃ := EuclideanSpace ℝ (Fin 3)
    let S : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then 1 else 1 / 2
    let D : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.diagonal fun i : Fin 3 ↦ if i = 0 then 1 else if i = 1 then 3 / 4 else 0
    let P_S := multivariateGaussian 0 S
    let P_D := multivariateGaussian 0 D
    let P_I := stdGaussian E₃
    let K : Submodule ℝ E₃ := (ℝ ∙ (EuclideanSpace.single 2 1 : E₃))ᗮ
    let e₀ : E₃ := EuclideanSpace.single 0 1
    P_S.real {z : E₃ | (1 / 2 : ℝ) ^ 2 ≤ cosSqAngle z e₀} ≤
        2 * (1 / 2 : ℝ) ^ (-(3 : ℝ) / 2) * (arccos (1 / 2 : ℝ)) ^ 2 ∧
      P_I.real {z : E₃ | (1 / 2 : ℝ) ^ 2 ≤ cosSqAngle z e₀} ≤
        2 * (arccos (1 / 2 : ℝ)) ^ 2 ∧
      P_D.real {z : E₃ | (1 / 2 : ℝ) ^ 2 ≤ cosSqAngle (K.starProjection z) (K.starProjection e₀)} ≤
        2 * (3 / 4 : ℝ) ^ (-(2 : ℝ) / 2) * (arccos (1 / 2 : ℝ)) ^ 1 ∧
      P_D.real {z : E₃ | (2 : ℝ) * 2 ≤ ‖K.starProjection z‖ ^ 2} ≤
        Real.exp (-((2 : ℝ) / 2) * (2 - 1 - Real.log 2)) ∧
      Real.exp (-((2 : ℝ) / 2) * (2 - 1 - Real.log 2)) < 1 := by
  intro E₃ S D P_S P_D P_I K e₀
  let svec : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 1 / 2
  let dvec : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then 3 / 4 else 0
  have hS_le : S ≤ 1 := by
    rw [Matrix.le_iff]
    have hdiff : (1 : Matrix (Fin 3) (Fin 3) ℝ) - S =
        Matrix.diagonal fun i : Fin 3 ↦ 1 - svec i := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
    rw [hdiff]
    refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> norm_num [svec]
  have hhalf_le_S : (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤ S := by
    rw [Matrix.le_iff]
    have hdiff : S - (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
        Matrix.diagonal fun i : Fin 3 ↦ svec i - 1 / 2 := by
      ext i j
      by_cases hij : i = j <;> simp [S, svec, hij]
    rw [hdiff]
    refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> norm_num [svec]
  have hD_psd : D.PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> norm_num
  have hD_le : D ≤ 1 := by
    rw [Matrix.le_iff]
    have hdiff : (1 : Matrix (Fin 3) (Fin 3) ℝ) - D =
        Matrix.diagonal fun i : Fin 3 ↦ 1 - dvec i := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]
    rw [hdiff]
    refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> norm_num [dvec]
  have hZS : HasLaw (id : E₃ → E₃) (multivariateGaussian 0 S) P_S :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hZD : HasLaw (id : E₃ → E₃) (multivariateGaussian 0 D) P_D :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hZI : HasLaw (id : E₃ → E₃) (multivariateGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)) P_I := by
    rw [multivariateGaussian_zero_one]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have he₂_ne : (EuclideanSpace.single 2 (1 : ℝ) : E₃) ≠ 0 := by
    intro h
    have := congrArg (fun x : E₃ ↦ x 2) h
    simp at this
  have hdim_K : Module.finrank ℝ K = 2 := by
    have hsum := (ℝ ∙ (EuclideanSpace.single 2 (1 : ℝ) : E₃)).finrank_add_finrank_orthogonal
    have h1 : Module.finrank ℝ (ℝ ∙ (EuclideanSpace.single 2 (1 : ℝ) : E₃)) = 1 :=
      finrank_span_singleton he₂_ne
    have h3 : Module.finrank ℝ E₃ = 3 := by simp [E₃]
    change Module.finrank ℝ (ℝ ∙ (EuclideanSpace.single 2 (1 : ℝ) : E₃)) +
        Module.finrank ℝ K = Module.finrank ℝ E₃ at hsum
    omega
  have hc_sub : ∀ v : E₃, v ∈ K → (3 / 4 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, D.toEuclideanLin v⟫ := by
    intro v hv
    have hv2 : v 2 = 0 := by
      have h0 : ⟪(EuclideanSpace.single 2 (1 : ℝ) : E₃), v⟫ = 0 :=
        (Submodule.mem_orthogonal _ v).mp hv _ (Submodule.mem_span_singleton_self _)
      simpa [EuclideanSpace.inner_single_left] using h0
    have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hv2]
      ring
    have hquad : ⟪v, D.toEuclideanLin v⟫ = v 0 ^ 2 + (3 / 4 : ℝ) * v 1 ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      have hDv : ∀ i : Fin 3, (D.toEuclideanLin v) i = dvec i * v i := fun i ↦ by
        change (D.mulVec v.ofLp) i = dvec i * v i
        simp [D, dvec, Matrix.mulVec_diagonal]
      simp only [RCLike.inner_apply, conj_trivial, hDv, hv2]
      norm_num [dvec]
      ring
    rw [hnorm, hquad]
    nlinarith [sq_nonneg (v 0)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [id_eq, Fintype.card_fin, Nat.cast_ofNat] using
      hZS.measureReal_cosSqAngle_ge_le_of_le_posSemidef (by decide)
        (by norm_num) (by norm_num) hhalf_le_S hS_le e₀ (γ := 1 / 2) ⟨by norm_num, by norm_num⟩
  · have h1 := hZI.measureReal_cosSqAngle_ge_le_of_le_posSemidef (by decide)
      (c := 1) (by norm_num) le_rfl (by simp) le_rfl e₀ (γ := 1 / 2) ⟨by norm_num, by norm_num⟩
    simpa only [id_eq, Fintype.card_fin, Real.one_rpow, mul_one] using h1
  · have hproj := hZD.measureReal_cosSqAngle_starProjection_ge_le_of_le (K := K)
      (by rw [hdim_K]; norm_num) hD_psd hD_le (by norm_num) (by norm_num) hc_sub e₀
      (γ := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [hdim_K] at hproj
    simpa only [id_eq, Nat.cast_ofNat] using hproj
  · have hpsi := hZD.measureReal_norm_sq_starProjection_ge_psi_of_le_one hD_psd hD_le K
      (x := 2) (by norm_num)
    rw [hdim_K] at hpsi
    simpa only [id_eq, Nat.cast_ofNat] using hpsi
  · have hlog2 : Real.log 2 < 1 :=
      (Real.log_lt_iff_lt_exp zero_lt_two).mpr
        (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    exact Real.exp_lt_one_iff.mpr (by linarith)

end Examples

end ProbabilityTheory

end
