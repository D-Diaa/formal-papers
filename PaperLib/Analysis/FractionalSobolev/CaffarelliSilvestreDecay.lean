module

public import PaperLib.Analysis.FractionalSobolev.CaffarelliSilvestrePDE

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Degenerate Elliptic PDE and Spatial/Vertical Decay of Caffarelli--Silvestre Extensions

For a finite-dimensional real inner product space `E` and fractional order `0 < s`, this module
establishes the divergence-form and weighted degenerate elliptic PDEs for the spatial
Caffarelli--Silvestre Poisson extension `csPoissonExtension s g x y = (P_y^s * g)(x)` together
with its spatial and vertical decay estimates for `L¹(E)` boundary data:

1. **Degenerate elliptic PDEs on `E × (0, ∞)`** (`csPoissonExtension_pde`,
   `csPoissonExtension_weighted_pde`):
   `Δ_x U(x, y) + y^{2s - 1} ∂_y (y^{1 - 2s} ∂_y U(x, y)) = 0` and
   `Δ_x U(x, y) + ∂_y² U(x, y) + ((1 - 2s) / y) ∂_y U(x, y) = 0`.
2. **Spatial and vertical decay** (`tendsto_csPoissonExtension_cocompact`,
   `abs_csPoissonExtension_le_of_ae_zero_compl_ball`,
   `norm_fderiv_csPoissonExtension_le_of_ae_zero_compl_ball`,
   `tendsto_csPoissonExtension_atTop_t`):
   vanishing along `cocompact E` and as `y → +∞`, plus explicit polynomial tail bounds
   `O(y^{2s} ‖x‖^{-(n + 2s)})` for `U` and `O(y^{2s} ‖x‖^{-(n + 2s + 1)})` for `∇_x U` when
   `g` vanishes a.e. outside `ball 0 R`.

## Main declarations

* `TauCeti.RealFracSobolev.csPoissonExtension_pde`,
  `TauCeti.RealFracSobolev.csPoissonExtension_weighted_pde`:
  divergence-form and weighted degenerate elliptic PDEs on `E × (0, ∞)`.
* `TauCeti.RealFracSobolev.tendsto_csPoissonExtension_cocompact`,
  `TauCeti.RealFracSobolev.abs_csPoissonExtension_le_of_ae_zero_compl_ball`,
  `TauCeti.RealFracSobolev.norm_fderiv_csPoissonExtension_le_of_ae_zero_compl_ball`,
  `TauCeti.RealFracSobolev.tendsto_csPoissonExtension_atTop_t`:
  spatial and vertical decay estimates for `L¹` boundary data.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

section ExtensionPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Pointwise degenerate elliptic PDE in divergence form** (`0 < s`, `g ∈ L_s(E)`, `y > 0`):
`Δ_x U(x, y) + y^{2s - 1} ∂_y (y^{1 - 2s} ∂_y U(x, y)) = 0`. -/
theorem csPoissonExtension_pde {s y : ℝ} (hs : 0 < s) (hy : 0 < y) {g : E → ℝ}
    (hg : MemWeightedLs s g) (x : E) :
    Laplacian.laplacian (fun w : E ↦ csPoissonExtension s g w y) x +
      y ^ (2 * s - 1) * deriv (fun τ : ℝ ↦ τ ^ (1 - 2 * s) *
        deriv (fun σ : ℝ ↦ csPoissonExtension s g x σ) τ) y = 0 := by
  set n : ℕ := Module.finrank ℝ E
  set α : ℝ := (n : ℝ) + 2 * s
  set β : ℝ := α / 2
  set c_n : ℝ := fracPoissonConst n s
  have hα : 0 < α := by positivity
  have hc_nn : 0 ≤ c_n := (fracPoissonConst_pos n hs).le
  have hpos : 0 < ‖x - 0‖ ^ 2 + y ^ 2 := by positivity
  -- Differentiate under the integral sign for `τ ↦ τ^{1 - 2s} ∂_τ U(x, τ)` at `y`.
  have h_tau_eq : ∀ τ ∈ Ioi (0 : ℝ),
      τ ^ (1 - 2 * s) * deriv (fun σ : ℝ ↦ csPoissonExtension s g x σ) τ =
        ∫ z : E, (τ ^ (1 - 2 * s) * deriv (fun σ : ℝ ↦ fracPoissonKernel s σ (x - z)) τ) * g z :=
    fun τ hτ ↦ by
      rw [(hasDerivAt_csPoissonExtension_t hs hτ hg x).deriv, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z ↦ by dsimp only; ring)
  set δ : ℝ := y / 2
  have hδ : 0 < δ := half_pos hy
  set Y₁ : ℝ := 3 * y / 2
  let G : ℝ → E → ℝ := fun τ z ↦
    (τ ^ (1 - 2 * s) * deriv (fun σ : ℝ ↦ fracPoissonKernel s σ (x - z)) τ) * g z
  let G' : ℝ → E → ℝ := fun τ z ↦
    deriv (fun u : ℝ ↦
      u ^ (1 - 2 * s) * deriv (fun σ : ℝ ↦ fracPoissonKernel s σ (x - z)) u) τ * g z
  have hG_formula : ∀ {τ : ℝ}, 0 < τ → ∀ z : E,
      τ ^ (1 - 2 * s) * deriv (fun σ : ℝ ↦ fracPoissonKernel s σ (x - z)) τ =
        c_n * (2 * s * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-β) -
          α * τ ^ 2 * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(β + 1))) := fun {τ} hτ z ↦ by
    rw [(hasDerivAt_fracPoissonKernel_t s x z hτ).deriv]
    have h1 : τ ^ (1 - 2 * s) * τ ^ (2 * s - 1) = 1 := by
      rw [← Real.rpow_add hτ, show (1 - 2 * s) + (2 * s - 1) = 0 by ring, Real.rpow_zero]
    have h2 : τ ^ (1 - 2 * s) * τ ^ (2 * s + 1) = τ ^ 2 := by
      rw [← Real.rpow_add hτ, show (1 - 2 * s) + (2 * s + 1) = 2 by ring,
        ← Real.rpow_natCast τ 2, Nat.cast_ofNat]
    dsimp only [c_n, β, α, n]
    calc τ ^ (1 - 2 * s) * (fracPoissonConst (Module.finrank ℝ E) s *
          (2 * s * τ ^ (2 * s - 1) *
              (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2)) -
            ((Module.finrank ℝ E : ℝ) + 2 * s) * τ ^ (2 * s + 1) *
              (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 1))))
        = fracPoissonConst (Module.finrank ℝ E) s *
            (2 * s * (τ ^ (1 - 2 * s) * τ ^ (2 * s - 1)) *
              (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2)) -
            ((Module.finrank ℝ E : ℝ) + 2 * s) * (τ ^ (1 - 2 * s) * τ ^ (2 * s + 1)) *
              (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 1))) := by ring
      _ = _ := by rw [h1, h2, mul_one]
  set K_t : ℝ := c_n * (2 * (s + 1) * α * Y₁ *
      (δ ^ (-(α + 2 - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α)) +
    2 * α * (β + 1) * Y₁ ^ 3 * (δ ^ (-(α + 4 - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α)))
  have hG_meas : ∀ᶠ τ in 𝓝 y, AEStronglyMeasurable (G τ) volume := by
    filter_upwards [Ioi_mem_nhds hy] with τ hτ
    have hτ_pos : 0 < τ := hτ
    have hcongr : G τ = fun z : E ↦ c_n * (2 * s * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-β) -
        α * τ ^ 2 * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(β + 1))) * g z := by
      ext z; dsimp only [G]; rw [hG_formula hτ_pos z]
    rw [hcongr]
    have hcont : Continuous (fun z : E ↦ c_n * (2 * s * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-β) -
        α * τ ^ 2 * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(β + 1)))) := by
      refine continuous_const.mul (Continuous.sub ?_ ?_)
      · exact continuous_const.mul (Continuous.rpow_const (by fun_prop)
          fun z ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hτ_pos)).ne')
      · exact continuous_const.mul (Continuous.rpow_const (by fun_prop)
          fun z ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hτ_pos)).ne')
    exact hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hG_int : Integrable (G y) volume := by
    have hcongr : G y = fun z : E ↦ c_n * (2 * s * (‖x - z‖ ^ 2 + y ^ 2) ^ (-β) -
        α * y ^ 2 * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1))) * g z := by
      ext z; dsimp only [G]; rw [hG_formula hy z]
    refine (hg.abs.integrable_weighted.const_mul
      (c_n * (2 * s * (y ^ (-(α - α)) * (y ^ (-α) + (1 + ‖x‖ / y) ^ α)) +
        α * y ^ 2 * (y ^ (-(α + 2 - α)) * (y ^ (-α) + (1 + ‖x‖ / y) ^ α))))).mono'
      hG_meas.self_of_nhds (.of_forall fun z ↦ ?_)
    rw [hcongr, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hc_nn]
    have ht1 := rpow_norm_sq_add_sq_le_tail (z := z) (norm_nonneg x) hy hα (γ := α)
      le_rfl le_rfl le_rfl
    have ht2 := rpow_norm_sq_add_sq_le_tail (z := z) (norm_nonneg x) hy hα (γ := α + 2)
      (by linarith) le_rfl le_rfl
    rw [show (α + 2) / 2 = β + 1 by dsimp only [β]; ring] at ht2
    have hsub_le : |2 * s * (‖x - z‖ ^ 2 + y ^ 2) ^ (-β) -
        α * y ^ 2 * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1))| ≤
        (2 * s * (y ^ (-(α - α)) * (y ^ (-α) + (1 + ‖x‖ / y) ^ α)) +
          α * y ^ 2 * (y ^ (-(α + 2 - α)) * (y ^ (-α) + (1 + ‖x‖ / y) ^ α))) /
          (1 + ‖z‖ ^ α) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), add_div]
      refine add_le_add ?_ ?_
      · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ht1 (by positivity)
      · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left ht2 (by positivity)
    calc c_n * |2 * s * (‖x - z‖ ^ 2 + y ^ 2) ^ (-β) -
          α * y ^ 2 * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1))| * |g z|
        ≤ c_n * ((2 * s * (y ^ (-(α - α)) * (y ^ (-α) + (1 + ‖x‖ / y) ^ α)) +
            α * y ^ 2 * (y ^ (-(α + 2 - α)) * (y ^ (-α) + (1 + ‖x‖ / y) ^ α))) /
            (1 + ‖z‖ ^ α)) * |g z| := by gcongr
      _ = _ := by ring
  have hG'_meas : AEStronglyMeasurable (G' y) volume := by
    have hcongr : G' y = fun z : E ↦
        c_n * (-2 * (s + 1) * α * y * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) +
          2 * α * (β + 1) * y ^ 3 * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 2))) * g z := by
      ext z; dsimp only [G']; rw [(hasDerivAt_weighted_deriv_fracPoissonKernel_t s x z hy).deriv]
    rw [hcongr]
    have hcont : Continuous (fun z : E ↦
        c_n * (-2 * (s + 1) * α * y * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) +
          2 * α * (β + 1) * y ^ 3 * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 2)))) := by
      refine continuous_const.mul (Continuous.add ?_ ?_)
      · exact continuous_const.mul (Continuous.rpow_const (by fun_prop)
          fun z ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)).ne')
      · exact continuous_const.mul (Continuous.rpow_const (by fun_prop)
          fun z ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)).ne')
    exact hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hG'_bound : ∀ᵐ z ∂volume, ∀ τ ∈ ball y δ, ‖G' τ z‖ ≤ K_t * (|g z| / (1 + ‖z‖ ^ α)) :=
    .of_forall fun z τ hτ ↦ by
      have hτ_dist : |τ - y| < δ := by simpa [mem_ball, Real.dist_eq] using hτ
      have hτ_ge : δ ≤ τ := by
        have h1 := (abs_lt.mp hτ_dist).1
        linarith [show y - δ = δ by dsimp only [δ]; ring]
      have hτ_le : τ ≤ Y₁ := by
        have h2 := (abs_lt.mp hτ_dist).2
        linarith [show y + δ = Y₁ by dsimp only [Y₁, δ]; ring]
      have hτ_pos : 0 < τ := hδ.trans_le hτ_ge
      have ht1 := rpow_norm_sq_add_sq_le_tail (z := z) (norm_nonneg x) hδ hα (γ := α + 2)
        (by linarith) le_rfl hτ_ge
      have ht2 := rpow_norm_sq_add_sq_le_tail (z := z) (norm_nonneg x) hδ hα (γ := α + 4)
        (by linarith) le_rfl hτ_ge
      rw [show (α + 2) / 2 = β + 1 by dsimp only [β]; ring] at ht1
      rw [show (α + 4) / 2 = β + 2 by dsimp only [β]; ring] at ht2
      dsimp only [G']
      rw [(hasDerivAt_weighted_deriv_fracPoissonKernel_t s x z hτ_pos).deriv,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hc_nn]
      have hadd_le : |-2 * (s + 1) * α * τ * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(β + 1)) +
          2 * α * (β + 1) * τ ^ 3 * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(β + 2))| ≤
          (2 * (s + 1) * α * Y₁ * (δ ^ (-(α + 2 - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α)) +
            2 * α * (β + 1) * Y₁ ^ 3 * (δ ^ (-(α + 4 - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α))) /
            (1 + ‖z‖ ^ α) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity), add_div]
        refine add_le_add ?_ ?_
        · calc 2 * (s + 1) * α * τ * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(β + 1))
              ≤ 2 * (s + 1) * α * Y₁ *
                  ((δ ^ (-(α + 2 - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α)) / (1 + ‖z‖ ^ α)) := by
                refine mul_le_mul (by gcongr) ht1 (by positivity) (by positivity)
            _ = _ := by ring
        · calc 2 * α * (β + 1) * τ ^ 3 * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(β + 2))
              ≤ 2 * α * (β + 1) * Y₁ ^ 3 *
                  ((δ ^ (-(α + 4 - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α)) / (1 + ‖z‖ ^ α)) := by
                refine mul_le_mul (by gcongr) ht2 (by positivity) (by positivity)
            _ = _ := by ring
      calc c_n * |-2 * (s + 1) * α * τ * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(β + 1)) +
            2 * α * (β + 1) * τ ^ 3 * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(β + 2))| * |g z|
          ≤ c_n * ((2 * (s + 1) * α * Y₁ * (δ ^ (-(α + 2 - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α)) +
              2 * α * (β + 1) * Y₁ ^ 3 * (δ ^ (-(α + 4 - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α))) /
              (1 + ‖z‖ ^ α)) * |g z| := by gcongr
        _ = K_t * (|g z| / (1 + ‖z‖ ^ α)) := by dsimp only [K_t]; ring
  have hG_diff : ∀ᵐ z ∂volume, ∀ τ ∈ ball y δ, HasDerivAt (G · z) (G' τ z) τ :=
    .of_forall fun z τ hτ ↦ by
      have hτ_dist : |τ - y| < δ := by simpa [mem_ball, Real.dist_eq] using hτ
      have hτ_pos : 0 < τ := hδ.trans_le (by
        have h1 := (abs_lt.mp hτ_dist).1; linarith [show y - δ = δ by dsimp only [δ]; ring])
      have hd := (hasDerivAt_weighted_deriv_fracPoissonKernel_t s x z hτ_pos).mul_const (g z)
      refine hd.congr_deriv ?_
      dsimp only [G']
      rw [(hasDerivAt_weighted_deriv_fracPoissonKernel_t s x z hτ_pos).deriv]
  have hmain_t := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds y hδ)
    hG_meas hG_int hG'_meas hG'_bound (hg.abs.integrable_weighted.const_mul K_t) hG_diff
  have hderiv_t : deriv (fun τ : ℝ ↦ τ ^ (1 - 2 * s) *
        deriv (fun σ : ℝ ↦ csPoissonExtension s g x σ) τ) y =
      ∫ z : E, G' y z := by
    have hev : (fun τ : ℝ ↦ τ ^ (1 - 2 * s) *
        deriv (fun σ : ℝ ↦ csPoissonExtension s g x σ) τ) =ᶠ[𝓝 y] fun τ ↦ ∫ z : E, G τ z := by
      filter_upwards [Ioi_mem_nhds hy] with τ hτ
      exact h_tau_eq τ hτ
    rw [hev.deriv_eq, hmain_t.2.deriv]
  -- Differentiate twice in `x` along `stdOrthonormalBasis ℝ E`.
  set b := stdOrthonormalBasis ℝ E
  have h_lap_x : Integrable (fun z : E ↦
        Laplacian.laplacian (fun w : E ↦ fracPoissonKernel s y (w - z)) x * g z) volume ∧
      Laplacian.laplacian (fun w : E ↦ csPoissonExtension s g w y) x =
        ∫ z : E, Laplacian.laplacian (fun w : E ↦ fracPoissonKernel s y (w - z)) x * g z := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    have h_fderiv_x : ∀ w : E,
        fderiv ℝ (fun u : E ↦ csPoissonExtension s g u y) w =
          ∫ z : E, g z • fderiv ℝ (fun u : E ↦ fracPoissonKernel s y (u - z)) w := fun w ↦
      (hasFDerivAt_csPoissonExtension_x hs hy hg w).fderiv
    have h_dir : ∀ i : Fin n,
        Integrable (fun z : E ↦ iteratedFDeriv ℝ 2
          (fun u : E ↦ fracPoissonKernel s y (u - z)) x ![b i, b i] * g z) volume ∧
        iteratedFDeriv ℝ 2 (fun u : E ↦ csPoissonExtension s g u y) x ![b i, b i] =
          ∫ z : E, iteratedFDeriv ℝ 2 (fun u : E ↦ fracPoissonKernel s y (u - z)) x
            ![b i, b i] * g z := fun i ↦ by
      set R : ℝ := ‖x‖ + 1
      have hR : 0 ≤ R := by positivity
      set c : ℝ := c_n * y ^ (2 * s)
      have hc_c : 0 ≤ c := mul_nonneg hc_nn (Real.rpow_nonneg hy.le _)
      set K_x : ℝ := (α + α * (α + 2)) * c *
        (y ^ (-(α + 2 - α)) * (y ^ (-α) + (1 + R / y) ^ α))
      let H : E → E → ℝ := fun w z ↦
        g z * (fderiv ℝ (fun u : E ↦ fracPoissonKernel s y (u - z)) w (b i))
      let H' : E → E → E →L[ℝ] ℝ := fun w z ↦
        g z • (fderiv ℝ
          (fun v : E ↦ fderiv ℝ (fun u : E ↦ fracPoissonKernel s y (u - z)) v (b i)) w)
      have hH_eq : ∀ w : E, ∀ z : E,
          H w z = g z * ((-α * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1))) * ⟪w - z, b i⟫_ℝ) :=
        fun w z ↦ by
          dsimp only [H]
          rw [(hasFDerivAt_fracPoissonKernel_sub (s := s) hy z w).fderiv,
            smul_apply, smul_eq_mul, innerSL_apply_apply]
      have hH_meas : ∀ w : E, AEStronglyMeasurable (H w) volume := fun w ↦ by
        have hcon : H w = fun z : E ↦
            (-α * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) * ⟪w - z, b i⟫_ℝ) * g z := by
          ext z; rw [hH_eq w z]; ring
        rw [hcon]
        have hcont : Continuous (fun z : E ↦
            -α * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) * ⟪w - z, b i⟫_ℝ) := by
          refine (continuous_const.mul (Continuous.rpow_const (by fun_prop) fun z ↦
            Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)).ne')).mul ?_
          exact (continuous_const.sub continuous_id).inner continuous_const
        exact hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable
      have hH_int : Integrable (H x) volume := by
        refine (hg.abs.integrable_weighted.const_mul
          (α * c * (y ^ (-(α + 1 - α)) * (y ^ (-α) + (1 + R / y) ^ α)))).mono'
          (hH_meas x) (.of_forall fun z ↦ ?_)
        have hpos_x : 0 < ‖x - z‖ ^ 2 + y ^ 2 :=
          add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)
        rw [hH_eq x z, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg,
          abs_of_pos hα, abs_of_nonneg hc_c, abs_of_nonneg (Real.rpow_nonneg hpos_x.le _)]
        have hcs : |⟪x - z, b i⟫_ℝ| ≤ ‖x - z‖ := by
          simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (x - z) (b i)
        have hnorm_le : ‖x - z‖ ≤ (‖x - z‖ ^ 2 + y ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          calc ‖x - z‖ = Real.sqrt (‖x - z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (x - z))).symm
            _ ≤ Real.sqrt (‖x - z‖ ^ 2 + y ^ 2) :=
              Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg y))
        have hcomb : (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) * ‖x - z‖ ≤
            (‖x - z‖ ^ 2 + y ^ 2) ^ (-((α + 1) / 2)) := by
          calc (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) * ‖x - z‖
              ≤ (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) * (‖x - z‖ ^ 2 + y ^ 2) ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_left hnorm_le (Real.rpow_nonneg hpos_x.le _)
            _ = (‖x - z‖ ^ 2 + y ^ 2) ^ (-((α + 1) / 2)) := by
                rw [← Real.rpow_add hpos_x]; congr 1; dsimp only [β]; ring
        have htail_x := rpow_norm_sq_add_sq_le_tail (z := z) hR hy hα (γ := α + 1) (by linarith)
          (show ‖x‖ ≤ R by dsimp only [R]; linarith) le_rfl
        have hnn_x : 0 ≤ α * c * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) := by positivity
        have hstep1 : α * c * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) * |⟪x - z, b i⟫_ℝ| ≤
            α * c * ((‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) * ‖x - z‖) := by
          simp only [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hpos_x.le _))
              hc_c)
            hα.le
        calc |g z| * (α * c * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) * |⟪x - z, b i⟫_ℝ|)
            ≤ |g z| * (α * c * ((‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) * ‖x - z‖)) :=
              mul_le_mul_of_nonneg_left hstep1 (abs_nonneg _)
          _ ≤ |g z| * (α * c * (‖x - z‖ ^ 2 + y ^ 2) ^ (-((α + 1) / 2))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hcomb (mul_nonneg hα.le hc_c))
                (abs_nonneg _)
          _ ≤ |g z| * (α * c * ((y ^ (-(α + 1 - α)) * (y ^ (-α) + (1 + R / y) ^ α)) /
                (1 + ‖z‖ ^ α))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left htail_x (mul_nonneg hα.le hc_c))
                (abs_nonneg _)
          _ = _ := by ring
      have hH'_eq : ∀ w z : E, H' w z =
          g z • ((-α * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1))) • innerSL ℝ (b i) +
            (α * (α + 2) * c * ⟪w - z, b i⟫_ℝ * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 2))) •
              innerSL ℝ (w - z)) := fun w z ↦ by
        dsimp only [H']
        rw [(hasFDerivAt_dirDeriv_fracPoissonKernel_sub (s := s) hy z (b i) w).fderiv]
        dsimp only [α, β, c, n]
        congr 1
        congr 1; congr 1; ring
      have hH_deriv : ∀ (w : E) (z : E), HasFDerivAt (H · z) (H' w z) w := fun w z ↦ by
        have h_fn : (H · z) = g z • fun u : E ↦
            fderiv ℝ (fun v : E ↦ fracPoissonKernel s y (v - z)) u (b i) := rfl
        have h_df : H' w z = g z •
            fderiv ℝ (fun v : E ↦
              fderiv ℝ (fun u : E ↦ fracPoissonKernel s y (u - z)) v (b i)) w := rfl
        rw [h_fn, h_df, (hasFDerivAt_dirDeriv_fracPoissonKernel_sub (s := s) hy z (b i) w).fderiv]
        exact (hasFDerivAt_dirDeriv_fracPoissonKernel_sub (s := s) hy z (b i) w).const_smul (g z)
      have hH'_meas : AEStronglyMeasurable (H' x) volume := by
        rw [funext (hH'_eq x)]
        have h1 : Continuous (fun z : E ↦
            (-α * c * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1))) • innerSL ℝ (b i) +
              (α * (α + 2) * c * ⟪x - z, b i⟫_ℝ * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 2))) •
                innerSL ℝ (x - z)) := by
          refine Continuous.add ?_ ?_
          · exact (continuous_const.mul (Continuous.rpow_const (by fun_prop) fun z ↦
              Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)).ne')).smul
              continuous_const
          · refine (((continuous_const.mul
              ((continuous_const.sub continuous_id).inner continuous_const)).mul
              (Continuous.rpow_const (by fun_prop) fun z ↦
                Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)).ne'))).smul
              ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id))
        exact hg.aestronglyMeasurable.smul h1.aestronglyMeasurable
      have hH'_bound : ∀ᵐ z ∂volume, ∀ w ∈ ball x 1, ‖H' w z‖ ≤ K_x * (|g z| / (1 + ‖z‖ ^ α)) :=
        .of_forall fun z w hw ↦ by
          have hwR : ‖w‖ ≤ R := by
            have hxw : ‖w - x‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
            linarith [norm_sub_norm_le w x]
          have hpos_w : 0 < ‖w - z‖ ^ 2 + y ^ 2 :=
            add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)
          have htail := rpow_norm_sq_add_sq_le_tail (z := z) hR hy hα (γ := α + 2)
            (by linarith) hwR le_rfl
          rw [show (α + 2) / 2 = β + 1 by dsimp only [β]; ring] at htail
          have hcs : |⟪w - z, b i⟫_ℝ| ≤ ‖w - z‖ := by
            simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (w - z) (b i)
          have hsq_le : ‖w - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 + y ^ 2 := le_add_of_nonneg_right (sq_nonneg y)
          have hcomb : ‖w - z‖ ^ 2 * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 2)) ≤
              (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) := by
            calc ‖w - z‖ ^ 2 * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 2))
                ≤ (‖w - z‖ ^ 2 + y ^ 2) * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 2)) :=
                  mul_le_mul_of_nonneg_right hsq_le (Real.rpow_nonneg hpos_w.le _)
              _ = (‖w - z‖ ^ 2 + y ^ 2) ^ (1 : ℝ) * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 2)) := by
                  rw [Real.rpow_one]
              _ = (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) := by
                  rw [← Real.rpow_add hpos_w]; congr 1; ring
          rw [hH'_eq w z, norm_smul, Real.norm_eq_abs]
          have hnorm_add : ‖(-α * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1))) • innerSL ℝ (b i) +
              (α * (α + 2) * c * ⟪w - z, b i⟫_ℝ * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 2))) •
                innerSL ℝ (w - z)‖ ≤
              (α + α * (α + 2)) * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, innerSL_apply_norm, innerSL_apply_norm,
              b.orthonormal.1 i, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_mul, abs_mul, abs_neg, abs_of_pos hα, abs_of_nonneg hc_c,
              abs_of_nonneg (Real.rpow_nonneg hpos_w.le _),
              abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hα,
              abs_of_pos (by positivity : 0 < α + 2),
              abs_of_nonneg hc_c, abs_of_nonneg (Real.rpow_nonneg hpos_w.le _)]
            have hterm2 : α * (α + 2) * c * |⟪w - z, b i⟫_ℝ| *
                (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 2)) * ‖w - z‖ ≤
                α * (α + 2) * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) := by
              calc α * (α + 2) * c * |⟪w - z, b i⟫_ℝ| *
                    (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 2)) * ‖w - z‖
                  ≤ α * (α + 2) * c * ‖w - z‖ *
                      (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 2)) * ‖w - z‖ := by gcongr
                _ = α * (α + 2) * c * (‖w - z‖ ^ 2 * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 2))) := by
                    ring
                _ ≤ α * (α + 2) * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) := by gcongr
            calc α * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) +
                  α * (α + 2) * c * |⟪w - z, b i⟫_ℝ| *
                    (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 2)) * ‖w - z‖
                ≤ α * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) +
                    α * (α + 2) * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) :=
                  add_le_add_right hterm2 _
              _ = _ := by ring
          calc |g z| * ‖(-α * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1))) • innerSL ℝ (b i) +
                (α * (α + 2) * c * ⟪w - z, b i⟫_ℝ * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 2))) •
                  innerSL ℝ (w - z)‖
              ≤ |g z| * ((α + α * (α + 2)) * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1))) :=
                mul_le_mul_of_nonneg_left hnorm_add (abs_nonneg _)
            _ ≤ |g z| * ((α + α * (α + 2)) * c *
                  ((y ^ (-(α + 2 - α)) * (y ^ (-α) + (1 + R / y) ^ α)) / (1 + ‖z‖ ^ α))) := by
                gcongr
            _ = K_x * (|g z| / (1 + ‖z‖ ^ α)) := by dsimp only [K_x]; ring
      have hmain_x := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x one_pos)
        (.of_forall hH_meas) hH_int hH'_meas hH'_bound
        (hg.abs.integrable_weighted.const_mul K_x) (.of_forall fun z w _ ↦ hH_deriv w z)
      have h_ev : (fun w : E ↦ fderiv ℝ (fun u : E ↦ csPoissonExtension s g u y) w (b i)) =
          fun w : E ↦ ∫ z : E, H w z := by
        ext w
        rw [h_fderiv_x w]
        have h_int_w : Integrable
            (fun z : E ↦ g z • fderiv ℝ (fun u : E ↦ fracPoissonKernel s y (u - z)) w) volume := by
          have hcon : (fun z : E ↦ g z • fderiv ℝ (fun u : E ↦ fracPoissonKernel s y (u - z)) w) =
              fun z : E ↦ g z • ((-α * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1))) •
                innerSL ℝ (w - z)) := by
            ext z v
            rw [(hasFDerivAt_fracPoissonKernel_sub (s := s) hy z w).fderiv]
          rw [hcon]
          have hcont_k' : Continuous (fun z : E ↦
              (-α * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1))) • innerSL ℝ (w - z)) := by
            have h1 : Continuous (fun z : E ↦ -α * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1))) :=
              continuous_const.mul ((Continuous.rpow_const (by fun_prop)
                fun z ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)).ne'))
            exact h1.smul ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id))
          refine (hg.abs.integrable_weighted.const_mul
            (α * c * (y ^ (-(α + 1 - α)) * (y ^ (-α) + (1 + (‖w‖ + 1) / y) ^ α)))).mono'
            (hg.aestronglyMeasurable.smul hcont_k'.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
          have hpos_w : 0 < ‖w - z‖ ^ 2 + y ^ 2 :=
            add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, innerSL_apply_norm,
            abs_mul, abs_mul, abs_neg, abs_of_pos hα, abs_of_nonneg hc_c,
            abs_of_nonneg (Real.rpow_nonneg hpos_w.le _)]
          have hnorm_le : ‖w - z‖ ≤ (‖w - z‖ ^ 2 + y ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]
            calc ‖w - z‖ = Real.sqrt (‖w - z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (w - z))).symm
              _ ≤ Real.sqrt (‖w - z‖ ^ 2 + y ^ 2) :=
                Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg y))
          have hcomb : (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) * ‖w - z‖ ≤
              (‖w - z‖ ^ 2 + y ^ 2) ^ (-((α + 1) / 2)) := by
            calc (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) * ‖w - z‖
                ≤ (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) * (‖w - z‖ ^ 2 + y ^ 2) ^ (1 / 2 : ℝ) :=
                  mul_le_mul_of_nonneg_left hnorm_le (Real.rpow_nonneg hpos_w.le _)
              _ = (‖w - z‖ ^ 2 + y ^ 2) ^ (-((α + 1) / 2)) := by
                  rw [← Real.rpow_add hpos_w]; congr 1; dsimp only [β]; ring
          have htail_w := rpow_norm_sq_add_sq_le_tail (R := ‖w‖ + 1) (z := z) (by positivity) hy hα
            (γ := α + 1) (by linarith) (le_add_of_nonneg_right zero_le_one) le_rfl
          calc |g z| * (α * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) * ‖w - z‖)
              = |g z| * (α * c * ((‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) * ‖w - z‖)) := by ring
            _ ≤ |g z| * (α * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-((α + 1) / 2))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hcomb (mul_nonneg hα.le hc_c))
                  (abs_nonneg _)
            _ ≤ |g z| * (α * c * ((y ^ (-(α + 1 - α)) * (y ^ (-α) + (1 + (‖w‖ + 1) / y) ^ α)) /
                  (1 + ‖z‖ ^ α))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left htail_w (mul_nonneg hα.le hc_c))
                  (abs_nonneg _)
            _ = _ := by ring
        exact ContinuousLinearMap.integral_apply h_int_w (b i)
      have hcd2 : ContDiffAt ℝ 2 (fun u : E ↦ csPoissonExtension s g u y) x :=
        (((contDiffOn_csPoissonExtension_upperHalf hs hg).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn
          fun u _ ↦ ⟨trivial, hy⟩).contDiffAt univ_mem).of_le (WithTop.coe_le_coe.mpr le_top)
      have hf' : DifferentiableAt ℝ (fderiv ℝ (fun u : E ↦ csPoissonExtension s g u y)) x :=
        (hcd2.fderiv_right (by norm_num)).differentiableAt one_ne_zero
      have hclm : HasFDerivAt
          (fun w : E ↦ fderiv ℝ (fun u : E ↦ csPoissonExtension s g u y) w (b i))
          ((fderiv ℝ (fderiv ℝ (fun u : E ↦ csPoissonExtension s g u y)) x).flip (b i)) x :=
        (ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp x hf'.hasFDerivAt
      have hfd_eq := (hclm.congr_of_eventuallyEq (.of_forall (congrFun h_ev.symm))).unique hmain_x
      have hH'_int : Integrable (H' x) volume :=
        (hg.abs.integrable_weighted.const_mul K_x).mono' hH'_meas
          (hH'_bound.mono fun z hz ↦ hz x (mem_ball_self one_pos))
      have h_int_H' : Integrable (fun z : E ↦ H' x z (b i)) volume :=
        (ContinuousLinearMap.apply ℝ ℝ (b i)).integrable_comp hH'_int
      have h_pt_eq : (fun z : E ↦ H' x z (b i)) =
          fun z : E ↦ iteratedFDeriv ℝ 2
            (fun u : E ↦ fracPoissonKernel s y (u - z)) x ![b i, b i] * g z := by
        ext z
        have hcd2_z : ContDiffAt ℝ 2 (fun u : E ↦ fracPoissonKernel s y (u - z)) x :=
          (((contDiffOn_fracPoissonKernel_sub z).comp
            (contDiff_id.prodMk contDiff_const).contDiffOn
            fun u _ ↦ ⟨trivial, hy⟩).contDiffAt univ_mem).of_le
            (WithTop.coe_le_coe.mpr le_top)
        have hf'_z : DifferentiableAt ℝ (fderiv ℝ (fun u : E ↦ fracPoissonKernel s y (u - z))) x :=
          (hcd2_z.fderiv_right (by norm_num)).differentiableAt one_ne_zero
        have hclm_z : HasFDerivAt
            (fun w : E ↦ fderiv ℝ (fun u : E ↦ fracPoissonKernel s y (u - z)) w (b i))
            ((fderiv ℝ (fderiv ℝ (fun u : E ↦ fracPoissonKernel s y (u - z))) x).flip (b i)) x :=
          (ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp x hf'_z.hasFDerivAt
        have h_clm_eq := hclm_z.fderiv
        dsimp only [H']
        rw [smul_apply, smul_eq_mul, h_clm_eq,
          ContinuousLinearMap.flip_apply, mul_comm, iteratedFDeriv_two_apply]
        rfl
      refine ⟨h_pt_eq ▸ h_int_H', ?_⟩
      rw [iteratedFDeriv_two_apply]
      have h_bi := congrArg (fun L : E →L[ℝ] ℝ ↦ L (b i)) hfd_eq
      simp only [ContinuousLinearMap.flip_apply] at h_bi
      change ((fderiv ℝ (fderiv ℝ (fun u : E ↦ csPoissonExtension s g u y)) x) (b i)) (b i) = _
      rw [h_bi, ContinuousLinearMap.integral_apply hH'_int (b i)]
      exact integral_congr_ae (.of_forall fun z ↦ congrFun h_pt_eq z)
    have h_int_S : ∀ S : Finset (Fin n), Integrable (fun z : E ↦ ∑ i ∈ S,
        iteratedFDeriv ℝ 2 (fun u : E ↦ fracPoissonKernel s y (u - z)) x ![b i, b i] * g z)
        volume := by
      classical
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        have h_eq : (fun z : E ↦ ∑ i ∈ insert a S,
            iteratedFDeriv ℝ 2 (fun u : E ↦ fracPoissonKernel s y (u - z)) x ![b i, b i] * g z) =
            fun z : E ↦
              iteratedFDeriv ℝ 2 (fun u : E ↦ fracPoissonKernel s y (u - z)) x ![b a, b a] * g z +
              ∑ i ∈ S,
                iteratedFDeriv ℝ 2 (fun u : E ↦ fracPoissonKernel s y (u - z)) x
                  ![b i, b i] * g z := by
          ext z; exact Finset.sum_insert ha
        rw [h_eq]; exact (h_dir a).1.add ih
    have h_int_sum : Integrable (fun z : E ↦ ∑ i : Fin n,
        iteratedFDeriv ℝ 2 (fun u : E ↦ fracPoissonKernel s y (u - z)) x ![b i, b i] * g z)
        volume :=
      h_int_S Finset.univ
    have h_sum_eq : (∑ i : Fin n,
        iteratedFDeriv ℝ 2 (fun u : E ↦ csPoissonExtension s g u y) x ![b i, b i]) =
        ∫ z : E, ∑ i : Fin n,
          iteratedFDeriv ℝ 2 (fun u : E ↦ fracPoissonKernel s y (u - z)) x ![b i, b i] * g z := by
      classical
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, (h_dir a).2, ih, ← integral_add (h_dir a).1 (h_int_S S)]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        exact (Finset.sum_insert (f := fun i : Fin n ↦
          iteratedFDeriv ℝ 2 (fun u : E ↦ fracPoissonKernel s y (u - z)) x ![b i, b i] * g z)
          ha).symm
    have h_eq_sum : (fun z : E ↦
        Laplacian.laplacian (fun w : E ↦ fracPoissonKernel s y (w - z)) x * g z) =
        fun z : E ↦ ∑ i : Fin n, iteratedFDeriv ℝ 2
          (fun w : E ↦ fracPoissonKernel s y (w - z)) x ![b i, b i] * g z := by
      ext z
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, Finset.sum_mul]
    refine ⟨h_eq_sum ▸ h_int_sum, ?_⟩
    dsimp only
    rw [h_sum_eq]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, Finset.sum_mul]
  rw [h_lap_x.2, hderiv_t, ← integral_const_mul, ← integral_add]
  · refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
    dsimp only [G']
    have hpt := laplacian_add_weighted_second_deriv_fracPoissonKernel s z x hy
    calc Laplacian.laplacian (fun w : E ↦ fracPoissonKernel s y (w - z)) x * g z +
          y ^ (2 * s - 1) *
            (deriv (fun u : ℝ ↦ u ^ (1 - 2 * s) *
              deriv (fun σ : ℝ ↦ fracPoissonKernel s σ (x - z)) u) y * g z)
        = (Laplacian.laplacian (fun w : E ↦ fracPoissonKernel s y (w - z)) x +
            y ^ (2 * s - 1) * deriv (fun τ : ℝ ↦ τ ^ (1 - 2 * s) *
              deriv (fun σ : ℝ ↦ fracPoissonKernel s σ (x - z)) τ) y) * g z := by ring
      _ = 0 * g z := by rw [hpt]
      _ = 0 := zero_mul _
  · exact h_lap_x.1
  · exact hmain_t.1.const_mul (y ^ (2 * s - 1))

/-- **Weighted PDE identity**: `Δ_x U(x, y) + ∂_y² U(x, y) + ((1 - 2s) / y) ∂_y U(x, y) = 0`. -/
theorem csPoissonExtension_weighted_pde {s y : ℝ} (hs : 0 < s) (hy : 0 < y) {g : E → ℝ}
    (hg : MemWeightedLs s g) (x : E) :
    Laplacian.laplacian (fun w : E ↦ csPoissonExtension s g w y) x +
      deriv (deriv (fun τ : ℝ ↦ csPoissonExtension s g x τ)) y +
      (1 - 2 * s) / y * deriv (fun τ : ℝ ↦ csPoissonExtension s g x τ) y = 0 := by
  let f : ℝ → ℝ := fun τ ↦ csPoissonExtension s g x τ
  have hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioi (0 : ℝ)) :=
    (contDiffOn_csPoissonExtension_upperHalf hs hg).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun τ hτ ↦ ⟨trivial, hτ⟩
  have hf_diff : HasDerivAt f (deriv f y) y :=
    ((hf_cd.differentiableOn (by simp) y hy).differentiableAt (isOpen_Ioi.mem_nhds hy)).hasDerivAt
  have hdf_cd : ContDiffOn ℝ 1 (deriv f) (Ioi (0 : ℝ)) :=
    hf_cd.deriv_of_isOpen isOpen_Ioi (m := 1) (by simp)
  have hdf_diff : HasDerivAt (deriv f) (deriv (deriv f) y) y :=
    ((hdf_cd.differentiableOn one_ne_zero y hy).differentiableAt
      (isOpen_Ioi.mem_nhds hy)).hasDerivAt
  have hpow_diff : HasDerivAt (fun τ : ℝ ↦ τ ^ (1 - 2 * s))
      ((1 - 2 * s) * y ^ (1 - 2 * s - 1)) y := by
    simpa only [one_mul, mul_comm] using
      (hasDerivAt_id' y).rpow_const (p := 1 - 2 * s) (Or.inl hy.ne')
  have hprod : HasDerivAt (fun τ : ℝ ↦ τ ^ (1 - 2 * s) * deriv f τ)
      ((1 - 2 * s) * y ^ (1 - 2 * s - 1) * deriv f y + y ^ (1 - 2 * s) * deriv (deriv f) y) y :=
    hpow_diff.mul hdf_diff
  have hpde := csPoissonExtension_pde hs hy hg x
  change Laplacian.laplacian (fun w : E ↦ csPoissonExtension s g w y) x +
    y ^ (2 * s - 1) * deriv (fun τ : ℝ ↦ τ ^ (1 - 2 * s) * deriv f τ) y = 0 at hpde
  rw [hprod.deriv] at hpde
  have hpow_cancel : y ^ (2 * s - 1) * y ^ (1 - 2 * s) = 1 := by
    rw [← Real.rpow_add hy, show (2 * s - 1) + (1 - 2 * s) = 0 by ring, Real.rpow_zero]
  have hpow_inv : y ^ (2 * s - 1) * y ^ (1 - 2 * s - 1) = y⁻¹ := by
    rw [← Real.rpow_add hy, show (2 * s - 1) + (1 - 2 * s - 1) = -1 by ring, Real.rpow_neg_one]
  have hterm : y ^ (2 * s - 1) *
      ((1 - 2 * s) * y ^ (1 - 2 * s - 1) * deriv f y + y ^ (1 - 2 * s) * deriv (deriv f) y) =
      deriv (deriv f) y + (1 - 2 * s) / y * deriv f y := by
    calc y ^ (2 * s - 1) *
          ((1 - 2 * s) * y ^ (1 - 2 * s - 1) * deriv f y + y ^ (1 - 2 * s) * deriv (deriv f) y)
        = (1 - 2 * s) * (y ^ (2 * s - 1) * y ^ (1 - 2 * s - 1)) * deriv f y +
            (y ^ (2 * s - 1) * y ^ (1 - 2 * s)) * deriv (deriv f) y := by ring
      _ = (1 - 2 * s) * y⁻¹ * deriv f y + 1 * deriv (deriv f) y := by
          rw [hpow_inv, hpow_cancel]
      _ = deriv (deriv f) y + (1 - 2 * s) / y * deriv f y := by
          rw [div_eq_mul_inv]; ring
  rw [hterm, ← add_assoc] at hpde
  exact hpde

end ExtensionPDE

section SpatialAndVerticalDecay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Spatial decay at infinity for `L¹` boundary data: for `0 < s`, `0 < y`, and `g ∈ L¹(E)`,
`csPoissonExtension s g x y → 0` along `cocompact E`. -/
theorem tendsto_csPoissonExtension_cocompact {s y : ℝ} (hs : 0 < s) (hy : 0 < y) {g : E → ℝ}
    (hg : Integrable g volume) :
    Tendsto (fun x : E ↦ csPoissonExtension s g x y) (cocompact E) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact, Metric.tendsto_nhds]
  intro ε hε
  set n : ℕ := Module.finrank ℝ E
  set α : ℝ := (n : ℝ) + 2 * s
  have hα : 0 < α := by positivity
  set c : ℝ := fracPoissonConst n s * y ^ (2 * s)
  have hc_nn : 0 ≤ c := mul_nonneg (fracPoissonConst_pos n hs).le (Real.rpow_nonneg hy.le _)
  set B_const : ℝ := fracPoissonConst n s * y ^ (-(n : ℝ))
  have hB_nn : 0 ≤ B_const := mul_nonneg (fracPoissonConst_pos n hs).le (Real.rpow_nonneg hy.le _)
  have hker_ub : ∀ (x z : E), fracPoissonKernel s y (x - z) ≤ B_const := fun x z ↦ by
    rw [fracPoissonKernel_def, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
    have hle : (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((n : ℝ) + 2 * s) / 2)) ≤
        (y ^ 2) ^ (-(((n : ℝ) + 2 * s) / 2)) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy) (le_add_of_nonneg_left (sq_nonneg _))
        (neg_nonpos.mpr (by positivity))
    have hy2 : (y ^ 2) ^ (-(((n : ℝ) + 2 * s) / 2)) = y ^ (-((n : ℝ) + 2 * s)) := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy.le]; congr 1; push_cast; ring
    calc fracPoissonConst n s * y ^ (2 * s) * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((n : ℝ) + 2 * s) / 2))
        ≤ fracPoissonConst n s * y ^ (2 * s) * (y ^ 2) ^ (-(((n : ℝ) + 2 * s) / 2)) := by gcongr
      _ = fracPoissonConst n s * (y ^ (2 * s) * y ^ (-((n : ℝ) + 2 * s))) := by rw [hy2]; ring
      _ = B_const := by dsimp only [B_const]; rw [← Real.rpow_add hy]; congr 2; ring
  have hint_B : Integrable (fun z : E ↦ B_const * |g z|) volume := hg.abs.const_mul B_const
  -- Tail of `∫ B_const * |g|` outside `closedBall 0 K` tends to `0` as `K : ℕ → ∞`.
  have htail_lim : Tendsto
      (fun K : ℕ ↦ ∫ z in (closedBall (0 : E) (K : ℝ))ᶜ, B_const * |g z|) atTop (𝓝 0) := by
    have h_eq : ∀ K : ℕ, ∫ z in (closedBall (0 : E) (K : ℝ))ᶜ, B_const * |g z| =
        (∫ z : E, B_const * |g z|) -
          ∫ z : E, (closedBall (0 : E) (K : ℝ)).indicator (fun z ↦ B_const * |g z|) z := by
      intro K
      rw [integral_indicator measurableSet_closedBall,
        ← integral_add_compl measurableSet_closedBall hint_B]
      ring
    simp_rw [h_eq]
    have h_ind_lim : Tendsto
        (fun K : ℕ ↦ ∫ z : E, (closedBall (0 : E) (K : ℝ)).indicator (fun z ↦ B_const * |g z|) z)
        atTop (𝓝 (∫ z : E, B_const * |g z|)) := by
      refine tendsto_integral_of_dominated_convergence (fun z ↦ B_const * |g z|)
        (fun K ↦ hint_B.aestronglyMeasurable.indicator measurableSet_closedBall)
        hint_B
        (fun K ↦ .of_forall fun z ↦ by
          by_cases hz : z ∈ closedBall (0 : E) (K : ℝ)
          · simp [hz, abs_of_nonneg hB_nn]
          · simp [hz, mul_nonneg hB_nn (abs_nonneg _)])
        (.of_forall fun z ↦ ?_)
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨K₀, hK₀⟩ := exists_nat_ge ‖z‖
      filter_upwards [eventually_ge_atTop K₀] with K hK
      have hzK : z ∈ closedBall (0 : E) (K : ℝ) := by
        rw [mem_closedBall, dist_zero_right]
        exact hK₀.trans (Nat.cast_le.mpr hK)
      rw [indicator_of_mem hzK]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∫ z : E, B_const * |g z|)).sub h_ind_lim
  obtain ⟨K, hK⟩ := (Metric.tendsto_nhds.mp htail_lim (ε / 2) (half_pos hε)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_closedBall.compl
    fun _ _ ↦ mul_nonneg hB_nn (abs_nonneg _))] at hK
  -- On `closedBall 0 K`, choose `M ≥ 0` so `c * (M^2 + y^2)^{-α/2} * ∫ |g| < ε / 2`.
  set I_g : ℝ := ∫ z : E, |g z|
  have hIg_nn : 0 ≤ I_g := integral_nonneg fun _ ↦ abs_nonneg _
  have hrp_atTop : Tendsto (fun M : ℝ ↦ c * (M ^ 2 + y ^ 2) ^ (-(α / 2)) * I_g) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ ↦ (M ^ 2 + y ^ 2) ^ (-(α / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity : 0 < α / 2)).comp
        (Filter.tendsto_atTop_add_const_right _ (y ^ 2) (tendsto_pow_atTop two_ne_zero))
    simpa only [mul_zero, zero_mul] using (h1.const_mul c).mul_const I_g
  obtain ⟨M, hM_pos, hM⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and
      (Metric.tendsto_nhds.mp hrp_atTop (ε / 2) (half_pos hε))).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (mul_nonneg hc_nn (Real.rpow_nonneg (by positivity) _)) hIg_nn)] at hM
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop ((K : ℝ) + max M 0)] with x hx
  rw [Real.dist_eq, sub_zero, csPoissonExtension_def]
  have hint_prod : Integrable (fun z : E ↦ fracPoissonKernel s y (x - z) * g z) volume :=
    integrable_fracPoissonKernel_mul hs hy
      (memWeightedLs_of_memLp hs le_rfl (memLp_one_iff_integrable.mpr hg)) x
  set δ_in : ℝ := c * ((max M 0) ^ 2 + y ^ 2) ^ (-(α / 2))
  have hδ_in_nn : 0 ≤ δ_in := mul_nonneg hc_nn (Real.rpow_nonneg (by positivity) _)
  have hδ_in_lt : δ_in * I_g < ε / 2 := by
    dsimp only [δ_in]; rw [max_eq_left hM_pos.le]; exact hM
  have hdom_in : Integrable (fun z : E ↦ δ_in * |g z|) volume := hg.abs.const_mul δ_in
  have hin_le : ∫ z in closedBall (0 : E) (K : ℝ), |fracPoissonKernel s y (x - z) * g z| ≤
      δ_in * I_g := by
    calc ∫ z in closedBall (0 : E) (K : ℝ), |fracPoissonKernel s y (x - z) * g z|
        ≤ ∫ z in closedBall (0 : E) (K : ℝ), δ_in * |g z| := by
          refine setIntegral_mono_on hint_prod.abs.integrableOn hdom_in.integrableOn
            measurableSet_closedBall fun z hz ↦ ?_
          rw [abs_mul, abs_of_nonneg (fracPoissonKernel_nonneg hs hy.le _)]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [fracPoissonKernel_def, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
          have hzK : ‖z‖ ≤ (K : ℝ) := by simpa [mem_closedBall] using hz
          have hxz_ge : max M 0 ≤ ‖x - z‖ := by linarith [norm_sub_norm_le x z]
          have hsq_ge : (max M 0) ^ 2 + y ^ 2 ≤ ‖x - z‖ ^ 2 + y ^ 2 := by
            nlinarith [le_max_right M 0]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hsq_ge (neg_nonpos.mpr (by positivity)))
            hc_nn
      _ ≤ ∫ z : E, δ_in * |g z| :=
          setIntegral_le_integral hdom_in (.of_forall fun _ ↦ mul_nonneg hδ_in_nn (abs_nonneg _))
      _ = δ_in * I_g := integral_const_mul _ _
  have hout_le : ∫ z in (closedBall (0 : E) (K : ℝ))ᶜ, |fracPoissonKernel s y (x - z) * g z| ≤
      ∫ z in (closedBall (0 : E) (K : ℝ))ᶜ, B_const * |g z| := by
    refine setIntegral_mono_on hint_prod.abs.integrableOn hint_B.integrableOn
      measurableSet_closedBall.compl fun z _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (fracPoissonKernel_nonneg hs hy.le _)]
    exact mul_le_mul_of_nonneg_right (hker_ub x z) (abs_nonneg _)
  calc |∫ z : E, fracPoissonKernel s y (x - z) * g z|
      ≤ ∫ z : E, |fracPoissonKernel s y (x - z) * g z| := abs_integral_le_integral_abs
    _ = (∫ z in closedBall (0 : E) (K : ℝ), |fracPoissonKernel s y (x - z) * g z|) +
          (∫ z in (closedBall (0 : E) (K : ℝ))ᶜ, |fracPoissonKernel s y (x - z) * g z|) :=
        (integral_add_compl measurableSet_closedBall hint_prod.abs).symm
    _ < ε / 2 + ε / 2 := add_lt_add (hin_le.trans_lt hδ_in_lt) (hout_le.trans_lt hK)
    _ = ε := add_halves ε

/-- Explicit polynomial spatial decay when `g ∈ L¹(E)` vanishes a.e. outside `ball 0 R`:
for `‖x‖ ≥ 2R` (`x ≠ 0`), `|csPoissonExtension s g x y| ≤ C * y^{2s} * ‖x‖^{-(n + 2s)}`. -/
theorem abs_csPoissonExtension_le_of_ae_zero_compl_ball {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R)
    {g : E → ℝ} (hg_int : Integrable g volume)
    (hg_supp : ∀ᵐ z ∂volume, z ∉ ball (0 : E) R → g z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : E) {y : ℝ}, 0 < y → 2 * R ≤ ‖x‖ → x ≠ 0 →
      |csPoissonExtension s g x y| ≤
        C * y ^ (2 * s) * ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) := by
  set n : ℕ := Module.finrank ℝ E
  set α : ℝ := (n : ℝ) + 2 * s
  have hα : 0 < α := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (mul_pos zero_lt_two hs)
  set c_n : ℝ := fracPoissonConst n s
  have hc_nn : 0 ≤ c_n := (fracPoissonConst_pos n hs).le
  refine ⟨c_n * 2 ^ α * ∫ z : E, |g z|,
    mul_nonneg (mul_nonneg hc_nn (Real.rpow_nonneg zero_le_two _))
      (integral_nonneg fun _ ↦ abs_nonneg _),
    fun x {y} hy hx2 hx0 ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hint_prod : Integrable (fun z : E ↦ fracPoissonKernel s y (x - z) * g z) volume :=
    integrable_fracPoissonKernel_mul hs hy
      (memWeightedLs_of_memLp hs le_rfl (memLp_one_iff_integrable.mpr hg_int)) x
  rw [csPoissonExtension_def]
  calc |∫ z : E, fracPoissonKernel s y (x - z) * g z|
      ≤ ∫ z : E, |fracPoissonKernel s y (x - z) * g z| := abs_integral_le_integral_abs
    _ ≤ ∫ z : E, (c_n * 2 ^ α * y ^ (2 * s) * ‖x‖ ^ (-α)) * |g z| := by
        refine integral_mono_ae hint_prod.abs (hg_int.abs.const_mul _) ?_
        filter_upwards [hg_supp] with z hz
        by_cases hzB : z ∈ ball (0 : E) R
        · have hz_lt : ‖z‖ < R := by simpa [mem_ball] using hzB
          have hxz_ge : ‖x‖ / 2 ≤ ‖x - z‖ := by linarith [norm_sub_norm_le x z]
          have hsq_ge : (‖x‖ / 2) ^ 2 ≤ ‖x - z‖ ^ 2 + y ^ 2 := by
            nlinarith [sq_nonneg y, half_pos hx_pos]
          have hrp_le : (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2)) ≤ ((‖x‖ / 2) ^ 2) ^ (-(α / 2)) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (half_pos hx_pos)) hsq_ge
              (neg_nonpos.mpr (by positivity))
          have hhalf_eq : ((‖x‖ / 2) ^ 2) ^ (-(α / 2)) = 2 ^ α * ‖x‖ ^ (-α) := by
            rw [← Real.rpow_natCast (‖x‖ / 2) 2, ← Real.rpow_mul (half_pos hx_pos).le,
              Nat.cast_ofNat, show (2 : ℝ) * -(α / 2) = -α by ring,
              Real.div_rpow hx_pos.le zero_le_two, div_eq_mul_inv,
              Real.rpow_neg zero_le_two, inv_inv, mul_comm]
          rw [abs_mul, abs_of_nonneg (fracPoissonKernel_nonneg hs hy.le _),
            fracPoissonKernel_def, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
          dsimp only [c_n, α, n]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc c_n * y ^ (2 * s) * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2))
              ≤ c_n * y ^ (2 * s) * (2 ^ α * ‖x‖ ^ (-α)) :=
                mul_le_mul_of_nonneg_left (hrp_le.trans_eq hhalf_eq) (by positivity)
            _ = c_n * 2 ^ α * y ^ (2 * s) * ‖x‖ ^ (-α) := by ring
        · simp [hz hzB]
    _ = (c_n * 2 ^ α * ∫ z : E, |g z|) * y ^ (2 * s) * ‖x‖ ^ (-α) := by
        rw [integral_const_mul]; ring

/-- Explicit polynomial spatial decay of the spatial gradient when `g ∈ L¹(E)` vanishes a.e.
outside `ball 0 R`: for `‖x‖ ≥ 2R` (`x ≠ 0`),
`‖fderiv ℝ (csPoissonExtension s g · y) x‖ ≤ C * y^{2s} * ‖x‖^{-(n + 2s + 1)}`. -/
theorem norm_fderiv_csPoissonExtension_le_of_ae_zero_compl_ball {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R)
    {g : E → ℝ} (hg_int : Integrable g volume)
    (hg_supp : ∀ᵐ z ∂volume, z ∉ ball (0 : E) R → g z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : E) {y : ℝ}, 0 < y → 2 * R ≤ ‖x‖ → x ≠ 0 →
      ‖fderiv ℝ (fun w : E ↦ csPoissonExtension s g w y) x‖ ≤
        C * y ^ (2 * s) * ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s + 1)) := by
  set n : ℕ := Module.finrank ℝ E
  set α : ℝ := (n : ℝ) + 2 * s
  have hα : 0 < α := by linarith [Nat.cast_nonneg (α := ℝ) n]
  set c_n : ℝ := fracPoissonConst n s
  have hc_nn : 0 ≤ c_n := (fracPoissonConst_pos n hs).le
  refine ⟨α * c_n * 2 ^ (α + 1) * ∫ z : E, |g z|,
    by positivity,
    fun x {y} hy hx2 hx0 ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hg_ls : MemWeightedLs s g :=
    memWeightedLs_of_memLp hs le_rfl (memLp_one_iff_integrable.mpr hg_int)
  rw [(hasFDerivAt_csPoissonExtension_x hs hy hg_ls x).fderiv]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ z : E, ‖g z • fderiv ℝ (fun w : E ↦ fracPoissonKernel s y (w - z)) x‖
      ≤ ∫ z : E, (α * c_n * 2 ^ (α + 1) * y ^ (2 * s) * ‖x‖ ^ (-(α + 1))) * |g z| := by
        refine integral_mono_ae ?_ (hg_int.abs.const_mul _) ?_
        · -- Integrability of `‖g z • fderiv ...‖`
          set R₁ : ℝ := ‖x‖ + 1
          set c : ℝ := c_n * y ^ (2 * s)
          have hcon : (fun z : E ↦
              ‖g z • fderiv ℝ (fun w : E ↦ fracPoissonKernel s y (w - z)) x‖) =
              fun z : E ↦ |g z| * (α * c * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)) * ‖x - z‖) := by
            ext z
            rw [(hasFDerivAt_fracPoissonKernel_sub (s := s) hy z x).fderiv,
              norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, innerSL_apply_norm,
              abs_mul, abs_mul, abs_neg, abs_of_pos hα,
              abs_of_nonneg (mul_nonneg hc_nn (Real.rpow_nonneg hy.le _)),
              abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          rw [hcon]
          have hcont_rpow : Continuous (fun z : E ↦ (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1))) :=
            ((by fun_prop : Continuous fun z : E ↦ ‖x - z‖ ^ 2 + y ^ 2).rpow_const fun z ↦
              Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)).ne')
          have hcont_tot : Continuous
              (fun z : E ↦ α * c * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)) * ‖x - z‖) :=
            (continuous_const.mul hcont_rpow).mul (continuous_const.sub continuous_id).norm
          have hmeas : AEStronglyMeasurable (fun z : E ↦
              |g z| * (α * c * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)) * ‖x - z‖)) volume :=
            hg_int.abs.aestronglyMeasurable.mul hcont_tot.aestronglyMeasurable
          refine (hg_ls.abs.integrable_weighted.const_mul
            (α * c * (y ^ (-(α + 1 - α)) * (y ^ (-α) + (1 + R₁ / y) ^ α)))).mono'
            hmeas (.of_forall fun z ↦ ?_)
          have hpos_x : 0 < ‖x - z‖ ^ 2 + y ^ 2 :=
            add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)
          have hnorm_le : ‖x - z‖ ≤ (‖x - z‖ ^ 2 + y ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]
            calc ‖x - z‖ = Real.sqrt (‖x - z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (x - z))).symm
              _ ≤ Real.sqrt (‖x - z‖ ^ 2 + y ^ 2) :=
                Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg y))
          have hcomb : (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)) * ‖x - z‖ ≤
              (‖x - z‖ ^ 2 + y ^ 2) ^ (-((α + 1) / 2)) := by
            calc (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)) * ‖x - z‖
                ≤ (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)) * (‖x - z‖ ^ 2 + y ^ 2) ^ (1 / 2 : ℝ) :=
                  mul_le_mul_of_nonneg_left hnorm_le (Real.rpow_nonneg hpos_x.le _)
              _ = (‖x - z‖ ^ 2 + y ^ 2) ^ (-((α + 1) / 2)) := by
                  rw [← Real.rpow_add hpos_x]; congr 1; ring
          have htail := rpow_norm_sq_add_sq_le_tail (z := z) (by positivity) hy hα (γ := α + 1)
            (by linarith) (show ‖x‖ ≤ R₁ by dsimp only [R₁]; linarith) le_rfl
          rw [Real.norm_of_nonneg (by positivity)]
          have hc_c_nn : 0 ≤ c := mul_nonneg hc_nn (Real.rpow_nonneg hy.le _)
          calc |g z| * (α * c * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)) * ‖x - z‖)
              = |g z| * (α * c * ((‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)) * ‖x - z‖)) := by ring
            _ ≤ |g z| * (α * c * (‖x - z‖ ^ 2 + y ^ 2) ^ (-((α + 1) / 2))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hcomb (mul_nonneg hα.le hc_c_nn))
                  (abs_nonneg _)
            _ ≤ |g z| * (α * c * ((y ^ (-(α + 1 - α)) * (y ^ (-α) + (1 + R₁ / y) ^ α)) /
                  (1 + ‖z‖ ^ α))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left htail (mul_nonneg hα.le hc_c_nn))
                  (abs_nonneg _)
            _ = _ := by ring
        · filter_upwards [hg_supp] with z hz
          by_cases hzB : z ∈ ball (0 : E) R
          · have hz_lt : ‖z‖ < R := by simpa [mem_ball] using hzB
            have hxz_ge : ‖x‖ / 2 ≤ ‖x - z‖ := by linarith [norm_sub_norm_le x z]
            have hpos_x : 0 < ‖x - z‖ ^ 2 + y ^ 2 :=
              add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)
            have hsq_ge : (‖x‖ / 2) ^ 2 ≤ ‖x - z‖ ^ 2 + y ^ 2 := by
              nlinarith [sq_nonneg y, half_pos hx_pos]
            have hnorm_le : ‖x - z‖ ≤ (‖x - z‖ ^ 2 + y ^ 2) ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow]
              calc ‖x - z‖ = Real.sqrt (‖x - z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (x - z))).symm
                _ ≤ Real.sqrt (‖x - z‖ ^ 2 + y ^ 2) :=
                  Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg y))
            have hcomb : (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)) * ‖x - z‖ ≤
                (‖x - z‖ ^ 2 + y ^ 2) ^ (-((α + 1) / 2)) := by
              calc (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)) * ‖x - z‖
                  ≤ (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)) * (‖x - z‖ ^ 2 + y ^ 2) ^ (1 / 2 : ℝ) :=
                    mul_le_mul_of_nonneg_left hnorm_le (Real.rpow_nonneg hpos_x.le _)
                _ = (‖x - z‖ ^ 2 + y ^ 2) ^ (-((α + 1) / 2)) := by
                    rw [← Real.rpow_add hpos_x]; congr 1; ring
            have hrp_le : (‖x - z‖ ^ 2 + y ^ 2) ^ (-((α + 1) / 2)) ≤
                ((‖x‖ / 2) ^ 2) ^ (-((α + 1) / 2)) :=
              Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (half_pos hx_pos)) hsq_ge
                (neg_nonpos.mpr (by positivity))
            have hhalf_eq : ((‖x‖ / 2) ^ 2) ^ (-((α + 1) / 2)) =
                2 ^ (α + 1) * ‖x‖ ^ (-(α + 1)) := by
              rw [← Real.rpow_natCast (‖x‖ / 2) 2, ← Real.rpow_mul (half_pos hx_pos).le,
                Nat.cast_ofNat, show (2 : ℝ) * -((α + 1) / 2) = -(α + 1) by ring,
                Real.div_rpow hx_pos.le zero_le_two, div_eq_mul_inv,
                Real.rpow_neg zero_le_two, inv_inv, mul_comm]
            rw [(hasFDerivAt_fracPoissonKernel_sub (s := s) hy z x).fderiv,
              norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, innerSL_apply_norm,
              abs_mul, abs_mul, abs_neg, abs_of_pos hα,
              abs_of_nonneg (mul_nonneg hc_nn (Real.rpow_nonneg hy.le _)),
              abs_of_nonneg (Real.rpow_nonneg hpos_x.le _)]
            calc |g z| * (α * (c_n * y ^ (2 * s)) *
                  (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((n : ℝ) + 2 * s) / 2 + 1)) * ‖x - z‖)
                = |g z| * (α * (c_n * y ^ (2 * s)) *
                    ((‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)) * ‖x - z‖)) := by ring
              _ ≤ |g z| * (α * (c_n * y ^ (2 * s)) * (2 ^ (α + 1) * ‖x‖ ^ (-(α + 1)))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (hcomb.trans (hrp_le.trans_eq hhalf_eq))
                      (by positivity)) (abs_nonneg _)
              _ = _ := by ring
          · simp [hz hzB]
    _ = (α * c_n * 2 ^ (α + 1) * ∫ z : E, |g z|) * y ^ (2 * s) * ‖x‖ ^ (-(α + 1)) := by
        rw [integral_const_mul]; ring

/-- Vertical decay as `y → +∞` for `L¹` boundary data on a nontrivial space `E`: for `0 < s`,
`g ∈ L¹(E)`, and `x : E`, `csPoissonExtension s g x y → 0` as `y → +∞`. -/
theorem tendsto_csPoissonExtension_atTop_t [Nontrivial E] {s : ℝ} (hs : 0 < s) {g : E → ℝ}
    (hg : Integrable g volume) (x : E) :
    Tendsto (fun y : ℝ ↦ csPoissonExtension s g x y) atTop (𝓝 0) := by
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  set c_n : ℝ := fracPoissonConst n s
  have hc_nn : 0 ≤ c_n := (fracPoissonConst_pos n hs).le
  have h0 : (0 : ℝ) = ∫ _ : E, (0 : ℝ) := (integral_zero (α := E) (G := ℝ)).symm
  simp only [csPoissonExtension_def]
  rw [h0]
  have hker_le : ∀ {y : ℝ}, 0 < y → ∀ z : E,
      fracPoissonKernel s y (x - z) ≤ c_n * y ^ (-(n : ℝ)) := fun {y} hy z ↦ by
    rw [fracPoissonKernel_def, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
    dsimp only [c_n, n]
    have hle : (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((n : ℝ) + 2 * s) / 2)) ≤
        (y ^ 2) ^ (-(((n : ℝ) + 2 * s) / 2)) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hy) (le_add_of_nonneg_left (sq_nonneg _))
        (neg_nonpos.mpr (by positivity))
    have hy2 : (y ^ 2) ^ (-(((n : ℝ) + 2 * s) / 2)) = y ^ (-((n : ℝ) + 2 * s)) := by
      rw [← Real.rpow_natCast y 2, ← Real.rpow_mul hy.le]; congr 1; push_cast; ring
    calc fracPoissonConst n s * y ^ (2 * s) * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((n : ℝ) + 2 * s) / 2))
        ≤ fracPoissonConst n s * y ^ (2 * s) * (y ^ 2) ^ (-(((n : ℝ) + 2 * s) / 2)) := by gcongr
      _ = fracPoissonConst n s * (y ^ (2 * s) * y ^ (-((n : ℝ) + 2 * s))) := by rw [hy2]; ring
      _ = c_n * y ^ (-(n : ℝ)) := by rw [← Real.rpow_add hy]; congr 2; ring
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun z : E ↦ c_n * |g z|)
    ?_ ?_ (hg.abs.const_mul c_n) (.of_forall fun z ↦ ?_)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact ((continuous_fracPoissonKernel s hy).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    filter_upwards with z
    have hy_pos : 0 < y := zero_lt_one.trans_le hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fracPoissonKernel_nonneg hs hy_pos.le _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc fracPoissonKernel s y (x - z) ≤ c_n * y ^ (-(n : ℝ)) := hker_le hy_pos z
      _ ≤ c_n * (1 : ℝ) ^ (-(n : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos zero_lt_one hy (neg_nonpos.mpr (by positivity)))
            hc_nn
      _ = c_n := by simp
  · have hlim : Tendsto (fun y : ℝ ↦ c_n * y ^ (-(n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < (n : ℝ))).const_mul c_n
    refine squeeze_zero_norm' ?_ (by simpa only [zero_mul] using hlim.mul_const |g z|)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fracPoissonKernel_nonneg hs hy.le _)]
    exact mul_le_mul_of_nonneg_right (hker_le hy z) (abs_nonneg _)

end SpatialAndVerticalDecay

end TauCeti.RealFracSobolev
