module

public import PaperLib.Analysis.FractionalSobolev.CaffarelliSilvestre
public import PaperLib.Analysis.FractionalSobolev.PoissonKernel
public import PaperLib.Analysis.FractionalSobolev.WeightedSpace

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spatial Caffarelli--Silvestre Smoothness, Degenerate Elliptic PDE, and Decay

For a finite-dimensional real inner product space `E` and fractional order `0 < s < 1`, this
module develops the pointwise kernel estimates, smoothness, degenerate elliptic PDE, and
spatial/vertical decay of the spatial Caffarelli--Silvestre Poisson extension
`csPoissonExtension s g x y = (P_y^s * g)(x)`:

1. **Normalization constant identity (`paperCSConst`)**:
   `paperCSConst s = 4^s Γ(s + 1) / (2 s Γ(1 - s)) = (caffarelliSilvestreConst s)⁻¹` for
   `0 < s < 1`, giving `u.fracSeminormSq = paperCSConst s * csExtensionEnergy s u`.
2. **Kernel tail bounds and first-order differentiation under the integral sign**:
   for `0 < s` and `g ∈ L_s(E)`, `csPoissonExtension s g · y` is Fréchet differentiable on `E`
   (`hasFDerivAt_csPoissonExtension_x`) and `csPoissonExtension s g x ·` is differentiable on
   `(0, ∞)` (`hasDerivAt_csPoissonExtension_t`).
3. **Higher regularity (`C^∞`) and pointwise kernel PDE in `E × (0, ∞)`**:
   for `0 < s` and `g ∈ L_s(E)`, `(x, y) ↦ csPoissonExtension s g x y` is smooth (`C^∞`) on
   `E × (0, ∞)` (`contDiffOn_csPoissonExtension_upperHalf`), and the fractional Poisson kernel
   satisfies `Δ_x P_y^s(x - z) + y^{2s - 1} ∂_y (y^{1 - 2s} ∂_y P_y^s(x - z)) = 0`
   (`laplacian_add_weighted_second_deriv_fracPoissonKernel`).

## Main declarations

* `TauCeti.RealFracSobolev.paperCSConst`, `TauCeti.RealFracSobolev.paperCSConst_def`,
  `TauCeti.RealFracSobolev.paperCSConst_eq_inv_caffarelliSilvestreConst`,
  `TauCeti.RealFracSobolev.paperCSConst_pos`,
  `TauCeti.RealFracSobolev.fracSeminormSq_eq_paperCSConst_mul_csExtensionEnergy`:
  reciprocal Caffarelli--Silvestre normalization constant.
* `TauCeti.RealFracSobolev.rpow_norm_sq_add_sq_le_tail`,
  `TauCeti.RealFracSobolev.hasFDerivAt_fracPoissonKernel_sub`,
  `TauCeti.RealFracSobolev.hasDerivAt_fracPoissonKernel_t`:
  pointwise kernel derivatives and uniform tail bounds.
* `TauCeti.RealFracSobolev.hasFDerivAt_csPoissonExtension_x`,
  `TauCeti.RealFracSobolev.hasDerivAt_csPoissonExtension_t`,
  `TauCeti.RealFracSobolev.contDiffOn_csPoissonExtension_upperHalf`,
  `TauCeti.RealFracSobolev.hasDerivAt_weighted_deriv_fracPoissonKernel_t`,
  `TauCeti.RealFracSobolev.laplacian_add_weighted_second_deriv_fracPoissonKernel`:
  smoothness on the upper half-space and pointwise degenerate elliptic kernel PDE.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Real Topology

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
namespace TauCeti.RealFracSobolev

section PaperConstant

/-- Reciprocal Caffarelli--Silvestre normalization constant
`paperCSConst s = 4^s Γ(s + 1) / (2 s Γ(1 - s))`. -/
def paperCSConst (s : ℝ) : ℝ :=
  4 ^ s * Real.Gamma (s + 1) / (2 * s * Real.Gamma (1 - s))

/-- Definitional formula for `paperCSConst`. -/
theorem paperCSConst_def (s : ℝ) :
    paperCSConst s = 4 ^ s * Real.Gamma (s + 1) / (2 * s * Real.Gamma (1 - s)) := by rfl

/-- For `0 < s < 1`, `paperCSConst s = (caffarelliSilvestreConst s)⁻¹`. -/
theorem paperCSConst_eq_inv_caffarelliSilvestreConst {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    paperCSConst s = (caffarelliSilvestreConst s)⁻¹ := by
  rw [paperCSConst_def, caffarelliSilvestreConst_def, inv_div, Real.Gamma_add_one hs₀.ne']
  have h4 : (4 : ℝ) ^ s = (2 : ℝ) ^ (2 * s) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
  have h2pow : (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (1 - 2 * s) = 2 := by
    rw [← Real.rpow_add two_pos, show 2 * s + (1 - 2 * s) = 1 by ring, Real.rpow_one]
  have hg_s : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs₀).ne'
  have hg_1s : Real.Gamma (1 - s) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hs₁)).ne'
  have h2s : (2 : ℝ) ^ (1 - 2 * s) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  rw [h4]
  field_simp [hs₀.ne', hg_s, hg_1s, h2s]
  exact h2pow

/-- For `0 < s < 1`, `paperCSConst s > 0`. -/
theorem paperCSConst_pos {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) : 0 < paperCSConst s := by
  rw [paperCSConst_eq_inv_caffarelliSilvestreConst hs₀ hs₁]
  exact inv_pos.mpr (caffarelliSilvestreConst_pos hs₀ hs₁)

/-- For `0 < s < 1` and `u : RealFracSobolev E s`,
`u.fracSeminormSq = paperCSConst s * csExtensionEnergy s u`. -/
theorem fracSeminormSq_eq_paperCSConst_mul_csExtensionEnergy
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (u : RealFracSobolev E s) :
    u.fracSeminormSq = paperCSConst s * csExtensionEnergy s u := by
  rw [paperCSConst_eq_inv_caffarelliSilvestreConst hs₀ hs₁,
    csExtensionEnergy_eq_mul_fracSeminormSq hs₀ hs₁ u, ← mul_assoc,
    inv_mul_cancel₀ (caffarelliSilvestreConst_pos hs₀ hs₁).ne', one_mul]

end PaperConstant

section KernelBoundsAndFirstDerivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Uniform tail bound for `(‖x - z‖² + y²)^{-γ/2}` when `‖x‖ ≤ R` and `y ≥ δ > 0`. -/
theorem rpow_norm_sq_add_sq_le_tail {R δ α γ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    (hα : 0 < α) (hαγ : α ≤ γ) {x z : E} {y : ℝ} (hx : ‖x‖ ≤ R) (hy : δ ≤ y) :
    (‖x - z‖ ^ 2 + y ^ 2) ^ (-(γ / 2)) ≤
      (δ ^ (-(γ - α)) * (δ ^ (-α) + (1 + R / δ) ^ α)) / (1 + ‖z‖ ^ α) := by
  have hpos : 0 < ‖x - z‖ ^ 2 + y ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hδ.trans_le hy))
  have hsq_ge : δ ^ 2 ≤ ‖x - z‖ ^ 2 + y ^ 2 := by
    linarith [sq_nonneg ‖x - z‖, sq_le_sq' (by linarith) hy]
  have hnorm_add : δ ≤ Real.sqrt (‖x - z‖ ^ 2 + y ^ 2) := by
    rw [← Real.sqrt_sq hδ.le]
    exact Real.sqrt_le_sqrt hsq_ge
  set r : ℝ := Real.sqrt (‖x - z‖ ^ 2 + y ^ 2)
  have hr_pos : 0 < r := hδ.trans_le hnorm_add
  have hr_sq : r ^ 2 = ‖x - z‖ ^ 2 + y ^ 2 := Real.sq_sqrt hpos.le
  have h1 : (1 : ℝ) ≤ δ ^ (-α) * r ^ α := by
    rw [Real.rpow_neg hδ.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hδ α)]
    exact Real.rpow_le_rpow hδ.le hnorm_add hα.le
  have h2 : ‖z‖ ≤ (1 + R / δ) * r := by
    have hxr : ‖x - z‖ ≤ r := by
      rw [← Real.sqrt_sq (norm_nonneg (x - z))]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
    have hzn : ‖z‖ ≤ r + R := by
      calc ‖z‖ = ‖(z - x) + x‖ := by abel_nf
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ = ‖x - z‖ + ‖x‖ := by rw [norm_sub_rev]
        _ ≤ r + R := add_le_add hxr hx
    have h3 : R ≤ (R / δ) * r := by
      calc R = (R / δ) * δ := by field_simp [hδ.ne']
        _ ≤ (R / δ) * r := by gcongr
    linarith
  have h2p : ‖z‖ ^ α ≤ (1 + R / δ) ^ α * r ^ α := by
    rw [← Real.mul_rpow (by positivity) hr_pos.le]
    exact Real.rpow_le_rpow (norm_nonneg z) h2 hα.le
  have hα_bd : (r ^ α)⁻¹ ≤ (δ ^ (-α) + (1 + R / δ) ^ α) / (1 + ‖z‖ ^ α) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ α),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr_pos α)]
    linarith
  have hdiff_bd : (r ^ (γ - α))⁻¹ ≤ δ ^ (-(γ - α)) := by
    rw [Real.rpow_neg hδ.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hδ _)
      (Real.rpow_le_rpow hδ.le hnorm_add (sub_nonneg.mpr hαγ))
  have hsplit : (‖x - z‖ ^ 2 + y ^ 2) ^ (-(γ / 2)) = (r ^ (γ - α))⁻¹ * (r ^ α)⁻¹ := by
    rw [← hr_sq, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le, Nat.cast_ofNat,
      show (2 : ℝ) * -(γ / 2) = -γ by ring, Real.rpow_neg hr_pos.le, ← mul_inv,
      ← Real.rpow_add hr_pos, sub_add_cancel]
  rw [hsplit, mul_div_assoc]
  exact mul_le_mul hdiff_bd hα_bd (by positivity) (by positivity)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Spatial Fréchet derivative of `w ↦ fracPoissonKernel s y (w - z)` at `x` for `y > 0`. -/
theorem hasFDerivAt_fracPoissonKernel_sub {s y : ℝ} (hy : 0 < y) (z x : E) :
    HasFDerivAt (fun w : E ↦ fracPoissonKernel s y (w - z))
      ((-((Module.finrank ℝ E : ℝ) + 2 * s) *
        (fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s)) *
        (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 1))) •
        innerSL ℝ (x - z))
      x := by
  set n : ℕ := Module.finrank ℝ E
  set α : ℝ := (n : ℝ) + 2 * s
  set β : ℝ := α / 2
  set c : ℝ := fracPoissonConst n s * y ^ (2 * s)
  have hpos : 0 < ‖x - z‖ ^ 2 + y ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)
  have heq : (fun w : E ↦ fracPoissonKernel s y (w - z)) =
      fun w : E ↦ c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-β) := by
    ext w
    rw [fracPoissonKernel_def, div_eq_mul_inv,
      ← Real.rpow_neg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  rw [heq]
  have hsub : HasFDerivAt (fun w : E ↦ w - z) (ContinuousLinearMap.id ℝ E) x :=
    hasFDerivAt_sub_const z
  have hsq : HasFDerivAt (fun w : E ↦ ‖w - z‖ ^ 2 + y ^ 2) (2 • innerSL ℝ (x - z)) x := by
    have h1 := ((hasStrictFDerivAt_norm_sq (x - z)).hasFDerivAt.comp x hsub).add_const (y ^ 2)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h1
  have hrp := (hsq.rpow_const (p := -β) (Or.inl hpos.ne')).const_mul c
  refine hrp.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  rw [show -β - 1 = -(β + 1) by ring]
  dsimp only [β, α, n]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Vertical `y`-derivative of `τ ↦ fracPoissonKernel s τ (x - z)` at `y > 0`. -/
theorem hasDerivAt_fracPoissonKernel_t (s : ℝ) (x z : E) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun τ : ℝ ↦ fracPoissonKernel s τ (x - z))
      (fracPoissonConst (Module.finrank ℝ E) s *
        (2 * s * y ^ (2 * s - 1) *
          (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2)) -
        ((Module.finrank ℝ E : ℝ) + 2 * s) * y ^ (2 * s + 1) *
          (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 1))))
      y := by
  set n : ℕ := Module.finrank ℝ E
  set α : ℝ := (n : ℝ) + 2 * s
  set β : ℝ := α / 2
  have hpos : 0 < ‖x - z‖ ^ 2 + y ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)
  have heq : (fun τ : ℝ ↦ fracPoissonKernel s τ (x - z)) =
      fun τ : ℝ ↦ fracPoissonConst n s *
        (τ ^ (2 * s) * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-β)) := by
    ext τ
    rw [fracPoissonKernel_def, div_eq_mul_inv,
      ← Real.rpow_neg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    dsimp only [n, β, α]; ring
  rw [heq]
  have h1 : HasDerivAt (fun τ : ℝ ↦ τ ^ (2 * s)) (2 * s * y ^ (2 * s - 1)) y := by
    simpa only [one_mul, mul_comm] using
      (hasDerivAt_id' y).rpow_const (p := 2 * s) (Or.inl hy.ne')
  have h2sq : HasDerivAt (fun τ : ℝ ↦ ‖x - z‖ ^ 2 + τ ^ 2) (2 * y) y := by
    simpa using ((hasDerivAt_pow 2 y).const_add (‖x - z‖ ^ 2))
  have h2 : HasDerivAt (fun τ : ℝ ↦ (‖x - z‖ ^ 2 + τ ^ 2) ^ (-β))
      ((2 * y) * (-β) * (‖x - z‖ ^ 2 + y ^ 2) ^ (-β - 1)) y :=
    h2sq.rpow_const (Or.inl hpos.ne')
  have hmul := (h1.mul h2).const_mul (fracPoissonConst n s)
  refine hmul.congr_deriv ?_
  have hy_pow : y ^ (2 * s) * y = y ^ (2 * s + 1) := by
    rw [← Real.rpow_add_one hy.ne' (2 * s)]
  rw [show -β - 1 = -(β + 1) by ring]
  dsimp only [β, α, n]
  calc fracPoissonConst (Module.finrank ℝ E) s *
        (2 * s * y ^ (2 * s - 1) *
          (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2)) +
          y ^ (2 * s) * (2 * y * (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2)) *
            (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 1))))
      = fracPoissonConst (Module.finrank ℝ E) s *
          (2 * s * y ^ (2 * s - 1) *
            (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2)) -
          ((Module.finrank ℝ E : ℝ) + 2 * s) * (y ^ (2 * s) * y) *
            (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 1))) := by ring
    _ = _ := by rw [hy_pow]

/-- Spatial Fréchet differentiability of `csPoissonExtension s g · y` for `g ∈ L_s(E)` and
`0 < s`, `0 < y`. -/
theorem hasFDerivAt_csPoissonExtension_x {s y : ℝ} (hs : 0 < s) (hy : 0 < y) {g : E → ℝ}
    (hg : MemWeightedLs s g) (x : E) :
    HasFDerivAt (fun w : E ↦ csPoissonExtension s g w y)
      (∫ z : E, g z • fderiv ℝ (fun w : E ↦ fracPoissonKernel s y (w - z)) x) x := by
  set n : ℕ := Module.finrank ℝ E
  set α : ℝ := (n : ℝ) + 2 * s
  have hα : 0 < α := by positivity
  set R : ℝ := ‖x‖ + 1
  have hR : 0 ≤ R := by positivity
  set c : ℝ := fracPoissonConst n s * y ^ (2 * s)
  have hc_nn : 0 ≤ c := mul_nonneg (fracPoissonConst_pos n hs).le (Real.rpow_nonneg hy.le _)
  set K : ℝ := α * c * (y ^ (-(α + 1 - α)) * (y ^ (-α) + (1 + R / y) ^ α))
  let F : E → E → ℝ := fun w z ↦ fracPoissonKernel s y (w - z) * g z
  let F' : E → E → E →L[ℝ] ℝ :=
    fun w z ↦ g z • fderiv ℝ (fun u : E ↦ fracPoissonKernel s y (u - z)) w
  have hF_meas : ∀ w : E, AEStronglyMeasurable (F w) volume := fun w ↦
    ((continuous_fracPoissonKernel s hy).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hF_int : Integrable (F x) volume := integrable_fracPoissonKernel_mul hs hy hg x
  have hF'_meas : AEStronglyMeasurable (F' x) volume := by
    have hcont_k' : Continuous (fun z : E ↦
        (-α * c * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1))) • innerSL ℝ (x - z)) := by
      have h1 : Continuous (fun z : E ↦ -α * c * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1))) :=
        continuous_const.mul ((Continuous.rpow_const (by fun_prop)
          fun z ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)).ne'))
      exact h1.smul ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_id))
    have hcongr : F' x = fun z : E ↦
        g z • ((-α * c * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1))) • innerSL ℝ (x - z)) := by
      ext z v
      simp only [F', (hasFDerivAt_fracPoissonKernel_sub hy z x).fderiv]
      rfl
    rw [hcongr]
    exact hg.aestronglyMeasurable.smul hcont_k'.aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂volume, ∀ w ∈ ball x 1, ‖F' w z‖ ≤ K * (|g z| / (1 + ‖z‖ ^ α)) :=
    .of_forall fun z w hw ↦ by
      have hwR : ‖w‖ ≤ R := by
        have hxw : ‖w - x‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
        linarith [norm_sub_norm_le w x]
      have hpos : 0 < ‖w - z‖ ^ 2 + y ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)
      have hfd := (hasFDerivAt_fracPoissonKernel_sub (s := s) hy z w).fderiv
      dsimp only [F']
      rw [hfd, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, innerSL_apply_norm]
      have habs : |-α * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1))| =
          α * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)) := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hα, abs_of_nonneg hc_nn,
          abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
      rw [habs]
      have hnorm_le : ‖w - z‖ ≤ (‖w - z‖ ^ 2 + y ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        calc ‖w - z‖ = Real.sqrt (‖w - z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (w - z))).symm
          _ ≤ Real.sqrt (‖w - z‖ ^ 2 + y ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg y))
      have hcomb : (‖w - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)) * ‖w - z‖ ≤
          (‖w - z‖ ^ 2 + y ^ 2) ^ (-((α + 1) / 2)) := by
        calc (‖w - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)) * ‖w - z‖
            ≤ (‖w - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)) *
                (‖w - z‖ ^ 2 + y ^ 2) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hnorm_le (Real.rpow_nonneg hpos.le _)
          _ = (‖w - z‖ ^ 2 + y ^ 2) ^ (-((α + 1) / 2)) := by
              rw [← Real.rpow_add hpos]; congr 1; ring
      have htail := rpow_norm_sq_add_sq_le_tail (z := z) hR hy hα (γ := α + 1)
        (by linarith) hwR le_rfl
      calc |g z| * (α * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)) * ‖w - z‖)
          = |g z| * (α * c * ((‖w - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)) * ‖w - z‖)) := by ring
        _ ≤ |g z| * (α * c * (‖w - z‖ ^ 2 + y ^ 2) ^ (-((α + 1) / 2))) := by gcongr
        _ ≤ |g z| * (α * c * ((y ^ (-(α + 1 - α)) * (y ^ (-α) + (1 + R / y) ^ α)) /
              (1 + ‖z‖ ^ α))) := by gcongr
        _ = K * (|g z| / (1 + ‖z‖ ^ α)) := by dsimp only [K]; ring
  have h_diff : ∀ᵐ z ∂volume, ∀ w ∈ ball x 1, HasFDerivAt (F · z) (F' w z) w :=
    .of_forall fun z w _ ↦ by
      dsimp only [F, F']
      have h1 := (hasFDerivAt_fracPoissonKernel_sub (s := s) hy z w).mul_const (g z)
      refine h1.congr_fderiv ?_
      rw [(hasFDerivAt_fracPoissonKernel_sub (s := s) hy z w).fderiv]
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x one_pos)
    (.of_forall hF_meas) hF_int hF'_meas h_bound (hg.abs.integrable_weighted.const_mul K) h_diff
  refine hmain.congr_of_eventuallyEq (.of_forall fun w ↦ ?_)
  simp only [csPoissonExtension_def, F]

/-- Vertical `y`-differentiability of `csPoissonExtension s g x ·` on `(0, ∞)` for
`g ∈ L_s(E)` and `0 < s`. -/
theorem hasDerivAt_csPoissonExtension_t {s y : ℝ} (hs : 0 < s) (hy : 0 < y) {g : E → ℝ}
    (hg : MemWeightedLs s g) (x : E) :
    HasDerivAt (fun τ : ℝ ↦ csPoissonExtension s g x τ)
      (∫ z : E, deriv (fun τ : ℝ ↦ fracPoissonKernel s τ (x - z)) y * g z) y := by
  set n : ℕ := Module.finrank ℝ E
  set α : ℝ := (n : ℝ) + 2 * s
  have hα : 0 < α := by positivity
  set δ : ℝ := y / 2
  have hδ : 0 < δ := half_pos hy
  set Y₁ : ℝ := 3 * y / 2
  set c_n : ℝ := fracPoissonConst n s
  have hc_nn : 0 ≤ c_n := (fracPoissonConst_pos n hs).le
  set K : ℝ := c_n * (2 * s * max (δ ^ (2 * s - 1)) (Y₁ ^ (2 * s - 1)) *
      (δ ^ (-(α - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α)) +
    α * Y₁ ^ (2 * s + 1) * (δ ^ (-(α + 2 - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α)))
  let F : ℝ → E → ℝ := fun τ z ↦ fracPoissonKernel s τ (x - z) * g z
  let F' : ℝ → E → ℝ := fun τ z ↦ deriv (fun u : ℝ ↦ fracPoissonKernel s u (x - z)) τ * g z
  have hF_meas : ∀ᶠ τ in 𝓝 y, AEStronglyMeasurable (F τ) volume := by
    filter_upwards [Ioi_mem_nhds hy] with τ hτ
    exact ((continuous_fracPoissonKernel s hτ).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hF_int : Integrable (F y) volume := integrable_fracPoissonKernel_mul hs hy hg x
  have hF'_meas : AEStronglyMeasurable (F' y) volume := by
    have hcongr : F' y = fun z : E ↦
        (c_n * (2 * s * y ^ (2 * s - 1) * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2)) -
          α * y ^ (2 * s + 1) * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)))) * g z := by
      ext z
      dsimp only [F']
      rw [(hasDerivAt_fracPoissonKernel_t s x z hy).deriv]
    rw [hcongr]
    have hcont : Continuous (fun z : E ↦
        c_n * (2 * s * y ^ (2 * s - 1) * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2)) -
          α * y ^ (2 * s + 1) * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(α / 2 + 1)))) := by
      refine continuous_const.mul (Continuous.sub ?_ ?_)
      · exact continuous_const.mul (Continuous.rpow_const (by fun_prop)
          fun z ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)).ne')
      · exact continuous_const.mul (Continuous.rpow_const (by fun_prop)
          fun z ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)).ne')
    exact hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂volume, ∀ τ ∈ ball y δ, ‖F' τ z‖ ≤ K * (|g z| / (1 + ‖z‖ ^ α)) :=
    .of_forall fun z τ hτ ↦ by
      have hτ_dist : |τ - y| < δ := by simpa [mem_ball, Real.dist_eq] using hτ
      have hτ_ge : δ ≤ τ := by
        have h1 := (abs_lt.mp hτ_dist).1
        linarith [show y - δ = δ by dsimp only [δ]; ring]
      have hτ_le : τ ≤ Y₁ := by
        have h2 := (abs_lt.mp hτ_dist).2
        linarith [show y + δ = Y₁ by dsimp only [Y₁, δ]; ring]
      have hτ_pos : 0 < τ := hδ.trans_le hτ_ge
      have hder := (hasDerivAt_fracPoissonKernel_t s x z hτ_pos).deriv
      dsimp only [F']
      rw [hder, Real.norm_eq_abs, abs_mul]
      have hτ_pow1 : τ ^ (2 * s - 1) ≤ max (δ ^ (2 * s - 1)) (Y₁ ^ (2 * s - 1)) := by
        rcases le_or_gt (2 * s - 1) 0 with h2s | h2s
        · exact (Real.rpow_le_rpow_of_nonpos hδ hτ_ge h2s).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow hτ_pos.le hτ_le h2s.le).trans (le_max_right _ _)
      have hτ_pow2 : τ ^ (2 * s + 1) ≤ Y₁ ^ (2 * s + 1) :=
        Real.rpow_le_rpow hτ_pos.le hτ_le (by positivity)
      have ht1 := rpow_norm_sq_add_sq_le_tail (z := z) (norm_nonneg x) hδ hα (γ := α)
        le_rfl le_rfl hτ_ge
      have ht2 := rpow_norm_sq_add_sq_le_tail (z := z) (norm_nonneg x) hδ hα (γ := α + 2)
        (by linarith) le_rfl hτ_ge
      rw [show (α + 2) / 2 = α / 2 + 1 by ring] at ht2
      have hpos_z : 0 < ‖x - z‖ ^ 2 + τ ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hτ_pos)
      have habs_sub : |c_n * (2 * s * τ ^ (2 * s - 1) * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(α / 2)) -
          α * τ ^ (2 * s + 1) * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(α / 2 + 1)))| ≤
          c_n * (2 * s * τ ^ (2 * s - 1) * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(α / 2)) +
          α * τ ^ (2 * s + 1) * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(α / 2 + 1))) := by
        rw [abs_mul, abs_of_nonneg hc_nn]
        refine mul_le_mul_of_nonneg_left ?_ hc_nn
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
      have hK_bd : c_n * (2 * s * τ ^ (2 * s - 1) * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(α / 2)) +
            α * τ ^ (2 * s + 1) * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(α / 2 + 1))) ≤
          K / (1 + ‖z‖ ^ α) := by
        have ht1' : (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(α / 2)) ≤
            (δ ^ (-(α - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α)) / (1 + ‖z‖ ^ α) := ht1
        have ht2' : (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(α / 2 + 1)) ≤
            (δ ^ (-(α + 2 - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α)) / (1 + ‖z‖ ^ α) := ht2
        have hsum_le :
            2 * s * τ ^ (2 * s - 1) * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(α / 2)) +
              α * τ ^ (2 * s + 1) * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(α / 2 + 1)) ≤
            (2 * s * max (δ ^ (2 * s - 1)) (Y₁ ^ (2 * s - 1)) *
                (δ ^ (-(α - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α)) +
              α * Y₁ ^ (2 * s + 1) *
                (δ ^ (-(α + 2 - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α))) /
              (1 + ‖z‖ ^ α) := by
          rw [show (2 * s * max (δ ^ (2 * s - 1)) (Y₁ ^ (2 * s - 1)) *
                (δ ^ (-(α - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α)) +
              α * Y₁ ^ (2 * s + 1) *
                (δ ^ (-(α + 2 - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α))) /
              (1 + ‖z‖ ^ α) =
            (2 * s * max (δ ^ (2 * s - 1)) (Y₁ ^ (2 * s - 1)) *
                (δ ^ (-(α - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α))) /
              (1 + ‖z‖ ^ α) +
              (α * Y₁ ^ (2 * s + 1) *
                (δ ^ (-(α + 2 - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α))) /
              (1 + ‖z‖ ^ α) by ring]
          refine add_le_add ?_ ?_
          · calc 2 * s * τ ^ (2 * s - 1) * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(α / 2))
                ≤ 2 * s * max (δ ^ (2 * s - 1)) (Y₁ ^ (2 * s - 1)) *
                    (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(α / 2)) := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hτ_pow1 (by positivity))
                    (Real.rpow_nonneg hpos_z.le _)
              _ ≤ 2 * s * max (δ ^ (2 * s - 1)) (Y₁ ^ (2 * s - 1)) *
                    ((δ ^ (-(α - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α)) / (1 + ‖z‖ ^ α)) := by
                  exact mul_le_mul_of_nonneg_left ht1'
                    (mul_nonneg (by positivity) (by positivity))
              _ = _ := by ring
          · calc α * τ ^ (2 * s + 1) * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(α / 2 + 1))
                ≤ α * Y₁ ^ (2 * s + 1) * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(α / 2 + 1)) := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hτ_pow2 (by positivity))
                    (Real.rpow_nonneg hpos_z.le _)
              _ ≤ α * Y₁ ^ (2 * s + 1) *
                    ((δ ^ (-(α + 2 - α)) * (δ ^ (-α) + (1 + ‖x‖ / δ) ^ α)) / (1 + ‖z‖ ^ α)) := by
                  exact mul_le_mul_of_nonneg_left ht2' (by positivity)
              _ = _ := by ring
        dsimp only [K]
        rw [mul_div_assoc c_n]
        exact mul_le_mul_of_nonneg_left hsum_le hc_nn
      calc |c_n * (2 * s * τ ^ (2 * s - 1) * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(((n : ℝ) + 2 * s) / 2)) -
            ((n : ℝ) + 2 * s) * τ ^ (2 * s + 1) *
              (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(((n : ℝ) + 2 * s) / 2 + 1)))| * |g z|
          ≤ (K / (1 + ‖z‖ ^ α)) * |g z| :=
            mul_le_mul_of_nonneg_right (habs_sub.trans hK_bd) (abs_nonneg _)
        _ = K * (|g z| / (1 + ‖z‖ ^ α)) := by ring
  have h_diff : ∀ᵐ z ∂volume, ∀ τ ∈ ball y δ, HasDerivAt (F · z) (F' τ z) τ :=
    .of_forall fun z τ hτ ↦ by
      have hτ_dist : |τ - y| < δ := by simpa [mem_ball, Real.dist_eq] using hτ
      have hτ_pos : 0 < τ := hδ.trans_le (by
        have h1 := (abs_lt.mp hτ_dist).1; linarith [show y - δ = δ by dsimp only [δ]; ring])
      have hd := (hasDerivAt_fracPoissonKernel_t s x z hτ_pos).mul_const (g z)
      refine hd.congr_deriv ?_
      dsimp only [F']
      rw [(hasDerivAt_fracPoissonKernel_t s x z hτ_pos).deriv]
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds y hδ)
    hF_meas hF_int hF'_meas h_bound (hg.abs.integrable_weighted.const_mul K) h_diff
  simpa only [csPoissonExtension_def, F, F'] using hmain.2

end KernelBoundsAndFirstDerivatives

section SmoothnessAndPDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Smoothness (`C^∞`) of `p ↦ fracPoissonKernel s p.2 (p.1 - z)` on `E × Ioi 0`. -/
theorem contDiffOn_fracPoissonKernel_sub {s : ℝ} (z : E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × ℝ ↦ fracPoissonKernel s p.2 (p.1 - z))
      (univ ×ˢ Ioi (0 : ℝ)) := by
  have heq : EqOn (fun p : E × ℝ ↦ fracPoissonKernel s p.2 (p.1 - z))
      (fun p : E × ℝ ↦ fracPoissonConst (Module.finrank ℝ E) s *
        (p.2 ^ (2 * s) * (‖p.1 - z‖ ^ 2 + p.2 ^ 2) ^
          (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2)))) (univ ×ˢ Ioi (0 : ℝ)) := by
    intro p _
    dsimp only
    rw [fracPoissonKernel_def, div_eq_mul_inv,
      ← Real.rpow_neg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    ring
  refine ContDiffOn.congr ?_ heq
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × ℝ ↦ p.2) (univ ×ˢ Ioi (0 : ℝ)) :=
    contDiff_snd.contDiffOn
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × ℝ ↦ p.1 - z) (univ ×ˢ Ioi (0 : ℝ)) :=
    (contDiff_fst.sub contDiff_const).contDiffOn
  have hnorm_sq : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × ℝ ↦ ‖p.1 - z‖ ^ 2 + p.2 ^ 2)
      (univ ×ˢ Ioi (0 : ℝ)) :=
    (h1.norm_sq ℝ).add (h2.pow 2)
  have hpow1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × ℝ ↦ p.2 ^ (2 * s)) (univ ×ˢ Ioi (0 : ℝ)) :=
    fun p hp ↦ (h2 p hp).rpow_const_of_ne (mem_Ioi.mp hp.2).ne'
  have hpow2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : E × ℝ ↦ (‖p.1 - z‖ ^ 2 + p.2 ^ 2) ^
        (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2))) (univ ×ˢ Ioi (0 : ℝ)) :=
    hnorm_sq.rpow_const_of_ne fun p hp ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mem_Ioi.mp hp.2))).ne'
  exact contDiffOn_const.mul (hpow1.mul hpow2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private def prodInnerCLM :
    (E × ℝ) →L[ℝ] ((E × ℝ) →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦
        LinearMap.mkContinuous
          { toFun := fun v ↦ ⟪w.1, v.1⟫_ℝ + w.2 * v.2
            map_add' := fun v₁ v₂ ↦ by
              rw [Prod.fst_add, Prod.snd_add, inner_add_right, mul_add, add_add_add_comm]
            map_smul' := fun c v ↦ by
              rw [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul, smul_eq_mul,
                RingHom.id_apply, ← mul_assoc, mul_comm (w.2) c, mul_assoc, mul_add] }
          (‖w.1‖ + |w.2|)
          (fun v ↦ by
            calc |⟪w.1, v.1⟫_ℝ + w.2 * v.2| ≤ |⟪w.1, v.1⟫_ℝ| + |w.2 * v.2| := abs_add_le _ _
              _ ≤ ‖w.1‖ * ‖v.1‖ + |w.2| * |v.2| := by
                  rw [abs_mul]; exact add_le_add (abs_real_inner_le_norm _ _) le_rfl
              _ ≤ ‖w.1‖ * ‖v‖ + |w.2| * ‖v‖ :=
                  add_le_add
                    (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg w.1))
                    (mul_le_mul_of_nonneg_left (norm_snd_le v) (abs_nonneg w.2))
              _ = (‖w.1‖ + |w.2|) * ‖v‖ := (add_mul _ _ _).symm)
      map_add' := fun w₁ w₂ ↦ by
        apply ContinuousLinearMap.ext; intro v
        change ⟪(w₁ + w₂).1, v.1⟫_ℝ + (w₁ + w₂).2 * v.2 =
          (⟪w₁.1, v.1⟫_ℝ + w₁.2 * v.2) + (⟪w₂.1, v.1⟫_ℝ + w₂.2 * v.2)
        rw [Prod.fst_add, Prod.snd_add, inner_add_left, add_mul, add_add_add_comm]
      map_smul' := fun c w ↦ by
        apply ContinuousLinearMap.ext; intro v
        change ⟪(c • w).1, v.1⟫_ℝ + (c • w).2 * v.2 =
          c • (⟪w.1, v.1⟫_ℝ + w.2 * v.2)
        rw [Prod.smul_fst, Prod.smul_snd, real_inner_smul_left, smul_eq_mul, smul_eq_mul,
          mul_assoc, mul_add] }
    2
    (fun w ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg zero_le_two (norm_nonneg w)) fun v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mkContinuous_apply]
      calc |⟪w.1, v.1⟫_ℝ + w.2 * v.2| ≤ |⟪w.1, v.1⟫_ℝ| + |w.2 * v.2| := abs_add_le _ _
        _ ≤ ‖w.1‖ * ‖v.1‖ + |w.2| * |v.2| := by
            rw [abs_mul]; exact add_le_add (abs_real_inner_le_norm _ _) le_rfl
        _ ≤ ‖w‖ * ‖v‖ + ‖w‖ * ‖v‖ :=
            add_le_add
              (mul_le_mul (norm_fst_le w) (norm_fst_le v) (norm_nonneg v.1) (norm_nonneg w))
              (mul_le_mul (norm_snd_le w) (norm_snd_le v) (abs_nonneg v.2) (norm_nonneg w))
        _ = 2 * ‖w‖ * ‖v‖ := by rw [← two_mul, mul_assoc])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp]
private lemma prodInnerCLM_apply (w v : E × ℝ) :
    prodInnerCLM w v = ⟪w.1, v.1⟫_ℝ + w.2 * v.2 := by
  simp [prodInnerCLM, LinearMap.mkContinuous_apply]

private def powHalf (γ : ℝ) (q : E × ℝ) : ℝ :=
  (‖q.1‖ ^ 2 + q.2 ^ 2) ^ (-(γ / 2))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma contDiffOn_powHalf (γ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (powHalf (E := E) γ) (univ ×ˢ Ioi (0 : ℝ)) :=
  ((contDiff_fst.norm_sq ℝ).add (contDiff_snd.pow 2)).contDiffOn.rpow_const_of_ne fun _ hp ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mem_Ioi.mp hp.2))).ne'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasFDerivAt_powHalf (γ : ℝ) (w : E × ℝ) (hw : 0 < w.2) :
    HasFDerivAt (powHalf (E := E) γ)
      ((-γ) • (powHalf (E := E) (γ + 2) w • prodInnerCLM w)) w := by
  have hpos : 0 < ‖w.1‖ ^ 2 + w.2 ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hw)
  have h1 : HasFDerivAt (fun q : E × ℝ ↦ ‖q.1‖ ^ 2)
      ((2 • innerSL ℝ w.1).comp (ContinuousLinearMap.fst ℝ E ℝ)) w :=
    (hasStrictFDerivAt_norm_sq w.1).hasFDerivAt.comp w (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun q : E × ℝ ↦ q.2 ^ 2)
      ((2 * w.2) • ContinuousLinearMap.snd ℝ E ℝ) w := by
    refine ((hasDerivAt_pow 2 w.2).comp_hasFDerivAt w
      (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v; simp
  have hsum : HasFDerivAt (fun q : E × ℝ ↦ ‖q.1‖ ^ 2 + q.2 ^ 2) (2 • prodInnerCLM w) w := by
    refine (h1.add h2).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v; simp; ring
  have hrp := hsum.rpow_const (p := -(γ / 2)) (Or.inl hpos.ne')
  refine hrp.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp only [powHalf, smul_apply, smul_eq_mul, prodInnerCLM_apply]
  rw [show -(γ / 2) - 1 = -((γ + 2) / 2) by ring]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_bound_iteratedFDeriv_powHalf (k : ℕ) (γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : E × ℝ, 0 < w.2 →
      ‖iteratedFDeriv ℝ k (powHalf (E := E) γ) w‖ ≤
        C * (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (-((γ + (k : ℝ)) / 2)) := by
  set A : (E × ℝ) →L[ℝ] ((E × ℝ) →L[ℝ] ℝ) := prodInnerCLM (E := E)
  induction k using Nat.strongRecOn generalizing γ with
  | ind k ih =>
    rcases k with _ | m
    · refine ⟨1, zero_le_one, fun w hw ↦ ?_⟩
      have hpos : 0 < ‖w.1‖ ^ 2 + w.2 ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hw)
      rw [norm_iteratedFDeriv_zero]
      simp only [powHalf, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), Nat.cast_zero,
        add_zero, one_mul, le_refl]
    · set U : Set (E × ℝ) := univ ×ˢ Ioi (0 : ℝ)
      have hU : IsOpen U := isOpen_univ.prod isOpen_Ioi
      have hA_cont : ContDiff ℝ (⊤ : ℕ∞) A := A.contDiff
      have hA_d1 : ∀ w : E × ℝ, ‖iteratedFDeriv ℝ 1 A w‖ = ‖A‖ :=
        fun w ↦ by
          rw [norm_iteratedFDeriv_one]
          congr 1; apply ContinuousLinearMap.ext; intro v; simp
      have hA_d2 : ∀ (l : ℕ) (w : E × ℝ),
          ‖iteratedFDeriv ℝ (l + 2) A w‖ = 0 := fun l w ↦ by
        rw [← norm_iteratedFDeriv_fderiv]
        have hfderiv : fderiv ℝ A = fun _ : E × ℝ ↦ A := funext fun _ ↦ A.fderiv
        rw [hfderiv, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      have hA_d0 : ∀ w : E × ℝ,
          ‖iteratedFDeriv ℝ 0 A w‖ ≤
            ‖A‖ * (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (1 / 2 : ℝ) := fun w ↦ by
        rw [norm_iteratedFDeriv_zero]
        refine (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        rw [Prod.norm_def, ← Real.sqrt_eq_rpow]
        refine max_le ?_ ?_
        · calc ‖w.1‖ = Real.sqrt (‖w.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
            _ ≤ Real.sqrt (‖w.1‖ ^ 2 + w.2 ^ 2) :=
              Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
        · calc ‖w.2‖ = Real.sqrt (w.2 ^ 2) := by
                rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
            _ ≤ Real.sqrt (‖w.1‖ ^ 2 + w.2 ^ 2) :=
              Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
      have hstep_sum : ∀ w : E × ℝ, 0 < w.2 →
          ‖iteratedFDeriv ℝ (m + 1) (powHalf (E := E) γ) w‖ ≤
            |γ| * ∑ i ∈ Finset.range (m + 1),
              (m.choose (m - i) : ℝ) * ‖iteratedFDeriv ℝ (m - i) (powHalf (E := E) (γ + 2)) w‖ *
                ‖iteratedFDeriv ℝ i A w‖ := fun w hw ↦ by
        have hwU : w ∈ U := ⟨trivial, hw⟩
        have hev : fderiv ℝ (powHalf (E := E) γ) =ᶠ[𝓝 w]
            fun q : E × ℝ ↦ (-γ) • (powHalf (E := E) (γ + 2) q • A q) := by
          filter_upwards [hU.mem_nhds hwU] with q hq
          exact (hasFDerivAt_powHalf γ q (mem_Ioi.mp hq.2)).fderiv
        have hcd_prod : ContDiffAt ℝ m
            (fun q : E × ℝ ↦ powHalf (E := E) (γ + 2) q • A q) w := by
          have h1 : ContDiffOn ℝ m (powHalf (E := E) (γ + 2)) U :=
            (contDiffOn_powHalf (γ + 2)).of_le (WithTop.coe_le_coe.mpr le_top)
          have h2 : ContDiffOn ℝ m A U :=
            (hA_cont.contDiffOn.mono (subset_univ U)).of_le (WithTop.coe_le_coe.mpr le_top)
          exact (h1.smul h2).contDiffAt (hU.mem_nhds hwU)
        rw [← norm_iteratedFDeriv_fderiv, (Filter.EventuallyEq.iteratedFDeriv ℝ hev m).self_of_nhds]
        change ‖iteratedFDeriv ℝ m ((-γ) • fun q : E × ℝ ↦ powHalf (E := E) (γ + 2) q • A q) w‖ ≤ _
        rw [iteratedFDeriv_const_smul_apply hcd_prod, norm_smul, Real.norm_eq_abs, abs_neg,
          ← iteratedFDerivWithin_of_isOpen m hU hwU]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hle := norm_iteratedFDerivWithin_smul_le (contDiffOn_powHalf (E := E) (γ + 2))
          hA_cont.contDiffOn hU.uniqueDiffOn hwU (n := m) (WithTop.coe_le_coe.mpr le_top)
        have hcongr_sum :
            (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
              ‖iteratedFDerivWithin ℝ i (powHalf (E := E) (γ + 2)) U w‖ *
              ‖iteratedFDerivWithin ℝ (m - i) A U w‖) =
            ∑ i ∈ Finset.range (m + 1), (m.choose (m - i) : ℝ) *
              ‖iteratedFDeriv ℝ (m - i) (powHalf (E := E) (γ + 2)) w‖ *
              ‖iteratedFDeriv ℝ i A w‖ := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hmi1 : m + 1 - 1 - i = m - i := by omega
          have hmi2 : m - (m - i) = i := by
            have := Finset.mem_range.mp hi; omega
          rw [hmi1, hmi2, iteratedFDerivWithin_of_isOpen (m - i) hU hwU,
            iteratedFDerivWithin_of_isOpen i hU hwU]
        exact hle.trans_eq hcongr_sum
      rcases m with _ | m'
      · obtain ⟨C₀, hC₀, h0⟩ := ih 0 zero_lt_one (γ + 2)
        refine ⟨|γ| * (C₀ * ‖A‖), by positivity, fun w hw ↦ ?_⟩
        have hpos : 0 < ‖w.1‖ ^ 2 + w.2 ^ 2 :=
          add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hw)
        refine (hstep_sum w hw).trans ?_
        rw [Finset.sum_range_one]
        simp only [Nat.sub_zero, Nat.choose_self, Nat.cast_one, one_mul]
        calc |γ| * (‖iteratedFDeriv ℝ 0 (powHalf (E := E) (γ + 2)) w‖ *
              ‖iteratedFDeriv ℝ 0 A w‖)
            ≤ |γ| * ((C₀ * (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (-((γ + 2 + (0 : ℕ)) / 2))) *
                (‖A‖ * (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (1 / 2 : ℝ))) := by
              gcongr
              · exact h0 w hw
              · exact hA_d0 w
          _ = |γ| * (C₀ * ‖A‖) *
                ((‖w.1‖ ^ 2 + w.2 ^ 2) ^ (-((γ + 2 + 0) / 2)) *
                  (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (1 / 2 : ℝ)) := by
              simp only [Nat.cast_zero]; ring
          _ = |γ| * (C₀ * ‖A‖) *
                (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (-((γ + ((0 + 1 : ℕ) : ℝ)) / 2)) := by
              rw [← Real.rpow_add hpos]; congr 2; push_cast; ring
      · obtain ⟨C_hi, hC_hi, h_hi⟩ := ih (m' + 1) (by omega) (γ + 2)
        obtain ⟨C_lo, hC_lo, h_lo⟩ := ih m' (by omega) (γ + 2)
        refine ⟨|γ| * (((m' + 1).choose m' : ℝ) * C_lo * ‖A‖ +
          C_hi * ‖A‖), by positivity, fun w hw ↦ ?_⟩
        have hpos : 0 < ‖w.1‖ ^ 2 + w.2 ^ 2 :=
          add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hw)
        refine (hstep_sum w hw).trans ?_
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hzero : (∑ x ∈ Finset.range m',
            ((m' + 1).choose (m' + 1 - (x + 2)) : ℝ) *
              ‖iteratedFDeriv ℝ (m' + 1 - (x + 2)) (powHalf (E := E) (γ + 2)) w‖ *
              ‖iteratedFDeriv ℝ (x + 2) A w‖) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by rw [hA_d2 x w, mul_zero]
        rw [hzero, zero_add]
        simp only [Nat.sub_zero, Nat.choose_self, Nat.cast_one, one_mul,
          show m' + 1 - 1 = m' by omega, hA_d1 w]
        have hpow_hi : (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (-((γ + 2 + ((m' + 1 : ℕ) : ℝ)) / 2)) *
            (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (1 / 2 : ℝ) =
            (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (-((γ + ((m' + 1 + 1 : ℕ) : ℝ)) / 2)) := by
          rw [← Real.rpow_add hpos]; congr 1; push_cast; ring
        have hpow_lo : (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (-((γ + 2 + (m' : ℝ)) / 2)) =
            (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (-((γ + ((m' + 1 + 1 : ℕ) : ℝ)) / 2)) := by
          congr 1; push_cast; ring
        have ht1 : ((m' + 1).choose m' : ℝ) * ‖iteratedFDeriv ℝ m' (powHalf (E := E) (γ + 2)) w‖ *
            ‖A‖ ≤ ((m' + 1).choose m' : ℝ) * C_lo * ‖A‖ *
              (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (-((γ + ((m' + 1 + 1 : ℕ) : ℝ)) / 2)) := by
          calc ((m' + 1).choose m' : ℝ) * ‖iteratedFDeriv ℝ m' (powHalf (E := E) (γ + 2)) w‖ *
                ‖A‖
              ≤ ((m' + 1).choose m' : ℝ) *
                  (C_lo * (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (-((γ + 2 + (m' : ℝ)) / 2))) *
                  ‖A‖ := by gcongr; exact h_lo w hw
            _ = ((m' + 1).choose m' : ℝ) * C_lo * ‖A‖ *
                  (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (-((γ + 2 + (m' : ℝ)) / 2)) := by ring
            _ = _ := by rw [hpow_lo]
        have ht0 : ‖iteratedFDeriv ℝ (m' + 1) (powHalf (E := E) (γ + 2)) w‖ *
            ‖iteratedFDeriv ℝ 0 A w‖ ≤ C_hi * ‖A‖ *
              (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (-((γ + ((m' + 1 + 1 : ℕ) : ℝ)) / 2)) := by
          calc ‖iteratedFDeriv ℝ (m' + 1) (powHalf (E := E) (γ + 2)) w‖ *
                ‖iteratedFDeriv ℝ 0 A w‖
              ≤ (C_hi * (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (-((γ + 2 + ((m' + 1 : ℕ) : ℝ)) / 2))) *
                  (‖A‖ * (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (1 / 2 : ℝ)) := by
                gcongr
                · exact h_hi w hw
                · exact hA_d0 w
            _ = C_hi * ‖A‖ *
                  ((‖w.1‖ ^ 2 + w.2 ^ 2) ^ (-((γ + 2 + ((m' + 1 : ℕ) : ℝ)) / 2)) *
                    (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (1 / 2 : ℝ)) := by ring
            _ = _ := by rw [hpow_hi]
        calc |γ| * (((m' + 1).choose m' : ℝ) * ‖iteratedFDeriv ℝ m' (powHalf (E := E) (γ + 2)) w‖ *
              ‖A‖ + ‖iteratedFDeriv ℝ (m' + 1) (powHalf (E := E) (γ + 2)) w‖ *
              ‖iteratedFDeriv ℝ 0 A w‖)
            ≤ |γ| * (((m' + 1).choose m' : ℝ) * C_lo * ‖A‖ *
                  (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (-((γ + ((m' + 1 + 1 : ℕ) : ℝ)) / 2)) +
                C_hi * ‖A‖ *
                  (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (-((γ + ((m' + 1 + 1 : ℕ) : ℝ)) / 2))) := by
              gcongr
          _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_bound_iteratedFDeriv_fracPoissonKernel_sub {s : ℝ} (hs : 0 < s)
    (k : ℕ) {R δ Y : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (_hδY : δ ≤ Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : E × ℝ), p ∈ closedBall (0 : E) R ×ˢ Icc δ Y → ∀ z : E,
      ‖iteratedFDeriv ℝ k (fun q : E × ℝ ↦ fracPoissonKernel s q.2 (q.1 - z)) p‖ ≤
        C / (1 + ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)) := by
  set n : ℕ := Module.finrank ℝ E
  set α : ℝ := (n : ℝ) + 2 * s
  have hα : 0 < α := by positivity
  set c_n : ℝ := fracPoissonConst n s
  have hc_nn : 0 ≤ c_n := (fracPoissonConst_pos n hs).le
  set U : Set (E × ℝ) := univ ×ˢ Ioi (0 : ℝ)
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioi
  have hIcc_sub : Icc δ Y ⊆ Ioi (0 : ℝ) := fun y hy ↦ hδ.trans_le hy.1
  -- Bound derivatives of `t ↦ t^{2s}` on the compact interval `[δ, Y]`.
  have hf1_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ t ^ (2 * s)) (Ioi (0 : ℝ)) :=
    contDiffOn_id.rpow_const_of_ne fun t ht ↦ (mem_Ioi.mp ht).ne'
  have hM_exists : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Icc δ Y,
      ‖iteratedFDeriv ℝ j (fun t : ℝ ↦ t ^ (2 * s)) y‖ ≤ M := fun j ↦ by
    have hcont : ContinuousOn (fun y : ℝ ↦ ‖iteratedFDeriv ℝ j (fun t : ℝ ↦ t ^ (2 * s)) y‖)
        (Icc δ Y) := by
      have h1 := (hf1_cd.continuousOn_iteratedFDerivWithin (m := j) (mod_cast le_top)
        isOpen_Ioi.uniqueDiffOn).mono hIcc_sub
      exact continuous_norm.comp_continuousOn
        (h1.congr fun y hy ↦ (iteratedFDerivWithin_of_isOpen j isOpen_Ioi (hIcc_sub hy)).symm)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max 0 M, le_max_left _ _, fun y hy ↦ ?_⟩
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using (hM y hy).trans (le_max_right _ _)
  choose M hM_nn hM using hM_exists
  -- Bound derivatives of `powHalf α` via `exists_bound_iteratedFDeriv_powHalf`.
  have hC2_exists : ∀ j : ℕ, ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ w : E × ℝ, 0 < w.2 →
      ‖iteratedFDeriv ℝ j (powHalf (E := E) α) w‖ ≤
        C₂ * (‖w.1‖ ^ 2 + w.2 ^ 2) ^ (-((α + (j : ℝ)) / 2)) :=
    fun j ↦ exists_bound_iteratedFDeriv_powHalf j α
  choose C₂ hC₂_nn hC₂ using hC2_exists
  -- Combine via the Leibniz rule on `U = univ ×ˢ Ioi 0`.
  set B : ℕ → ℝ := fun j ↦
    (k.choose j : ℝ) * M j * (C₂ (k - j) *
      (δ ^ (-(((k - j : ℕ) : ℝ))) * (δ ^ (-α) + (1 + R / δ) ^ α)))
  refine ⟨c_n * ∑ j ∈ Finset.range (k + 1), B j,
    mul_nonneg hc_nn (Finset.sum_nonneg fun j _ ↦ by
      dsimp only [B]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM_nn j))
        (mul_nonneg (hC₂_nn (k - j)) (mul_nonneg (Real.rpow_nonneg hδ.le _)
          (add_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg (by positivity) _))))),
    fun p hp z ↦ ?_⟩
  have hpU : p ∈ U := ⟨trivial, hIcc_sub hp.2⟩
  have hpR : ‖p.1‖ ≤ R := mem_closedBall_zero_iff.mp hp.1
  have hpδ : δ ≤ p.2 := hp.2.1
  have heq : (fun q : E × ℝ ↦ fracPoissonKernel s q.2 (q.1 - z)) =
      c_n • fun q : E × ℝ ↦ q.2 ^ (2 * s) * powHalf (E := E) α (q - (z, (0 : ℝ))) := by
    ext q
    change fracPoissonKernel s q.2 (q.1 - z) =
      c_n * (q.2 ^ (2 * s) * powHalf (E := E) α (q - (z, (0 : ℝ))))
    rw [fracPoissonKernel_def, div_eq_mul_inv,
      ← Real.rpow_neg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    simp only [powHalf, Prod.fst_sub, Prod.snd_sub, sub_zero, c_n, α, n]
    ring
  have hcd_g1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : E × ℝ ↦ q.2 ^ (2 * s)) U :=
    fun q hq ↦ (contDiff_snd.contDiffOn q hq).rpow_const_of_ne (mem_Ioi.mp hq.2).ne'
  have hcd_g2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : E × ℝ ↦ powHalf (E := E) α (q - (z, (0 : ℝ)))) U := by
    have hmap : MapsTo (fun q : E × ℝ ↦ q - (z, (0 : ℝ))) U U :=
      fun q hq ↦ ⟨trivial, by simpa using hq.2⟩
    exact (contDiffOn_powHalf α).comp (contDiff_id.sub contDiff_const).contDiffOn hmap
  have hcd_prod : ContDiffAt ℝ k
      (fun q : E × ℝ ↦ q.2 ^ (2 * s) * powHalf (E := E) α (q - (z, (0 : ℝ)))) p :=
    ((hcd_g1.mul hcd_g2).of_le (mod_cast le_top)).contDiffAt (hU.mem_nhds hpU)
  rw [heq, iteratedFDeriv_const_smul_apply hcd_prod, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hc_nn, ← iteratedFDerivWithin_of_isOpen k hU hpU, mul_div_assoc c_n]
  refine mul_le_mul_of_nonneg_left ?_ hc_nn
  have hle := norm_iteratedFDerivWithin_mul_le hcd_g1 hcd_g2 hU.uniqueDiffOn hpU (n := k)
    (WithTop.coe_le_coe.mpr le_top)
  refine hle.trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [iteratedFDerivWithin_of_isOpen j hU hpU, iteratedFDerivWithin_of_isOpen (k - j) hU hpU]
  have hg1_bd : ‖iteratedFDeriv ℝ j (fun q : E × ℝ ↦ q.2 ^ (2 * s)) p‖ ≤ M j := by
    have hpre : (ContinuousLinearMap.snd ℝ E ℝ) ⁻¹' Ioi (0 : ℝ) = U := by
      ext q; simp [U]
    have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right
      (ContinuousLinearMap.snd ℝ E ℝ) hf1_cd isOpen_Ioi.uniqueDiffOn
      (hpre ▸ hU.uniqueDiffOn) (hIcc_sub hp.2) (i := j) (WithTop.coe_le_coe.mpr le_top)
    rw [hpre, iteratedFDerivWithin_of_isOpen j hU hpU, ContinuousLinearMap.coe_snd',
      iteratedFDerivWithin_of_isOpen j isOpen_Ioi (hIcc_sub hp.2)] at hcomp
    change ‖iteratedFDeriv ℝ j ((fun t : ℝ ↦ t ^ (2 * s)) ∘ Prod.snd) p‖ ≤ _
    rw [hcomp]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hsnd_le : ‖ContinuousLinearMap.snd ℝ E ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
        (norm_snd_le v).trans_eq (one_mul _).symm
    have hprod_le : (∏ _ : Fin j, ‖ContinuousLinearMap.snd ℝ E ℝ‖) ≤ 1 := by simp
    calc ‖iteratedFDeriv ℝ j (fun t : ℝ ↦ t ^ (2 * s)) p.2‖ *
          ∏ _ : Fin j, ‖ContinuousLinearMap.snd ℝ E ℝ‖
        ≤ ‖iteratedFDeriv ℝ j (fun t : ℝ ↦ t ^ (2 * s)) p.2‖ * 1 :=
          mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ ≤ M j * 1 := mul_le_mul_of_nonneg_right (hM j p.2 hp.2) zero_le_one
      _ = M j := mul_one _
  have hg2_bd : ‖iteratedFDeriv ℝ (k - j)
      (fun q : E × ℝ ↦ powHalf (E := E) α (q - (z, (0 : ℝ)))) p‖ ≤
      C₂ (k - j) * ((δ ^ (-(((k - j : ℕ) : ℝ))) * (δ ^ (-α) + (1 + R / δ) ^ α)) /
        (1 + ‖z‖ ^ α)) := by
    rw [iteratedFDeriv_comp_sub (k - j) (z, (0 : ℝ)) p]
    refine (hC₂ (k - j) (p - (z, (0 : ℝ))) (by simpa using hIcc_sub hp.2)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (hC₂_nn (k - j))
    simpa [show α + ((k - j : ℕ) : ℝ) - α = ((k - j : ℕ) : ℝ) by ring] using
      rpow_norm_sq_add_sq_le_tail hR hδ hα (γ := α + ((k - j : ℕ) : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) (k - j)]) hpR hpδ
  have hMj_nn : 0 ≤ M j := hM_nn j
  calc (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun q : E × ℝ ↦ q.2 ^ (2 * s)) p‖ *
        ‖iteratedFDeriv ℝ (k - j) (fun q : E × ℝ ↦ powHalf (E := E) α (q - (z, (0 : ℝ)))) p‖
      ≤ (k.choose j : ℝ) * M j *
          (C₂ (k - j) * ((δ ^ (-(((k - j : ℕ) : ℝ))) * (δ ^ (-α) + (1 + R / δ) ^ α)) /
            (1 + ‖z‖ ^ α))) := by gcongr
    _ = B j / (1 + ‖z‖ ^ α) := by dsimp only [B]; ring

/-- For `0 < s` and `g ∈ L_s(E)`, the Caffarelli--Silvestre Poisson extension
`(x, y) ↦ csPoissonExtension s g x y` is smooth (`C^∞`) on the open upper half-space
`E × Ioi 0`. -/
theorem contDiffOn_csPoissonExtension_upperHalf {s : ℝ} (hs : 0 < s) {g : E → ℝ}
    (hg : MemWeightedLs s g) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × ℝ ↦ csPoissonExtension s g p.1 p.2)
      (univ ×ˢ Ioi (0 : ℝ)) := by
  intro p₀ hp₀
  set x₀ : E := p₀.1
  set y₀ : ℝ := p₀.2
  have hy₀ : 0 < y₀ := mem_Ioi.mp hp₀.2
  set U : Set (E × ℝ) := ball x₀ 1 ×ˢ Ioo (y₀ / 2) (3 * y₀ / 2)
  have hU_open : IsOpen U := isOpen_ball.prod isOpen_Ioo
  have hp₀U : p₀ ∈ U := ⟨mem_ball_self zero_lt_one, ⟨by linarith, by linarith⟩⟩
  have hU_sub : U ⊆ closedBall (0 : E) (‖x₀‖ + 1) ×ˢ Icc (y₀ / 2) (3 * y₀ / 2) := by
    intro q hq
    refine ⟨?_, ⟨hq.2.1.le, hq.2.2.le⟩⟩
    rw [mem_closedBall_zero_iff]
    have hx : ‖q.1 - x₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hq.1
    linarith [norm_sub_norm_le q.1 x₀]
  have hU_pos : ∀ q ∈ U, 0 < q.2 := fun q hq ↦ (half_pos hy₀).trans hq.2.1
  have hK_cd : ∀ z : E, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : E × ℝ ↦ fracPoissonKernel s q.2 (q.1 - z)) U :=
    fun z ↦ (contDiffOn_fracPoissonKernel_sub (s := s) z).mono fun q hq ↦
      ⟨trivial, hU_pos q hq⟩
  have hK0_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : E × ℝ ↦ fracPoissonKernel s w.2 w.1) (univ ×ˢ Ioi (0 : ℝ)) :=
    (contDiffOn_fracPoissonKernel_sub (s := s) (0 : E)).congr fun w _ ↦ by simp
  have hbound_k : ∀ k : ℕ, ∃ C : ℝ, ∀ q ∈ U, ∀ z : E,
      ‖iteratedFDeriv ℝ k (fun w : E × ℝ ↦ g z • fracPoissonKernel s w.2 (w.1 - z)) q‖ ≤
        C * (|g z| / (1 + ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) := fun k ↦ by
    obtain ⟨C, _, hC⟩ := exists_bound_iteratedFDeriv_fracPoissonKernel_sub (E := E) hs k
      (R := ‖x₀‖ + 1) (δ := y₀ / 2) (Y := 3 * y₀ / 2)
      (by positivity) (half_pos hy₀) (by linarith)
    refine ⟨C, fun q hq z ↦ ?_⟩
    have hsm : iteratedFDeriv ℝ k (fun w : E × ℝ ↦ g z • fracPoissonKernel s w.2 (w.1 - z)) q =
        g z • iteratedFDeriv ℝ k (fun w : E × ℝ ↦ fracPoissonKernel s w.2 (w.1 - z)) q := by
      have hcd : ContDiffAt ℝ k (fun w : E × ℝ ↦ fracPoissonKernel s w.2 (w.1 - z)) q :=
        ((hK_cd z).contDiffAt (hU_open.mem_nhds hq)).of_le (mod_cast le_top)
      have hsmul : (fun w : E × ℝ ↦ g z • fracPoissonKernel s w.2 (w.1 - z)) =
          g z • fun w : E × ℝ ↦ fracPoissonKernel s w.2 (w.1 - z) := rfl
      rw [hsmul]
      exact iteratedFDeriv_const_smul_apply hcd
    rw [hsm, norm_smul, Real.norm_eq_abs]
    calc |g z| * ‖iteratedFDeriv ℝ k (fun w : E × ℝ ↦ fracPoissonKernel s w.2 (w.1 - z)) q‖
        ≤ |g z| * (C / (1 + ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) :=
          mul_le_mul_of_nonneg_left (hC q (hU_sub hq) z) (abs_nonneg _)
      _ = C * (|g z| / (1 + ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))) := by ring
  choose C hC using hbound_k
  let p_fun : (E × ℝ) → E → FormalMultilinearSeries ℝ (E × ℝ) ℝ := fun q z i ↦
    iteratedFDeriv ℝ i (fun w : E × ℝ ↦ g z • fracPoissonKernel s w.2 (w.1 - z)) q
  have hTaylor : ∀ m : ℕ, HasFTaylorSeriesUpToOn m
      (fun q : E × ℝ ↦ ∫ z : E, g z • fracPoissonKernel s q.2 (q.1 - z))
      (fun q i ↦ ∫ z : E, p_fun q z i) U := fun m ↦ by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound
      (bound := fun i z ↦ C i * (|g z| / (1 + ‖z‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s))))
      hU_open ?_ ?_ ?_ ?_
    · intro q hq i _
      have hcd_i : ContinuousOn
          (iteratedFDeriv ℝ i (fun w : E × ℝ ↦ fracPoissonKernel s w.2 w.1))
          (univ ×ˢ Ioi (0 : ℝ)) :=
        (hK0_cd.continuousOn_iteratedFDerivWithin (m := i) (mod_cast le_top)
          (isOpen_univ.prod isOpen_Ioi).uniqueDiffOn).congr fun w hw ↦
            (iteratedFDerivWithin_of_isOpen i (isOpen_univ.prod isOpen_Ioi) hw).symm
      have hsub_cont : Continuous (fun z : E ↦ q - (z, (0 : ℝ))) :=
        continuous_const.sub (continuous_id.prodMk continuous_const)
      have hmaps : MapsTo (fun z : E ↦ q - (z, (0 : ℝ))) univ (univ ×ˢ Ioi (0 : ℝ)) :=
        fun z _ ↦ ⟨trivial, by simpa using hU_pos q hq⟩
      have hcont_z : Continuous (fun z : E ↦
          iteratedFDeriv ℝ i (fun w : E × ℝ ↦ fracPoissonKernel s w.2 (w.1 - z)) q) := by
        have heq_z : (fun z : E ↦
            iteratedFDeriv ℝ i (fun w : E × ℝ ↦ fracPoissonKernel s w.2 (w.1 - z)) q) =
            (iteratedFDeriv ℝ i (fun w : E × ℝ ↦ fracPoissonKernel s w.2 w.1)) ∘
              (fun z : E ↦ q - (z, (0 : ℝ))) := by
          funext z
          have hfun : (fun w : E × ℝ ↦ fracPoissonKernel s w.2 (w.1 - z)) =
              fun z_1 : E × ℝ ↦
                fracPoissonKernel s (z_1 - (z, (0 : ℝ))).2 (z_1 - (z, (0 : ℝ))).1 := by
            funext z_1; simp
          rw [hfun]
          exact iteratedFDeriv_comp_sub (𝕜 := ℝ) (E := E × ℝ) (F := ℝ)
            (f := fun w : E × ℝ ↦ fracPoissonKernel s w.2 w.1) i (z, (0 : ℝ)) q
        rw [heq_z]
        exact continuousOn_univ.mp (hcd_i.comp hsub_cont.continuousOn hmaps)
      have hcongr_z : (fun z : E ↦ p_fun q z i) = fun z : E ↦
          g z • iteratedFDeriv ℝ i (fun w : E × ℝ ↦ fracPoissonKernel s w.2 (w.1 - z)) q := by
        funext z
        dsimp only [p_fun]
        have hcd : ContDiffAt ℝ i (fun w : E × ℝ ↦ fracPoissonKernel s w.2 (w.1 - z)) q :=
          ((hK_cd z).contDiffAt (hU_open.mem_nhds hq)).of_le (mod_cast le_top)
        have hsmul : (fun w : E × ℝ ↦ g z • fracPoissonKernel s w.2 (w.1 - z)) =
            g z • fun w : E × ℝ ↦ fracPoissonKernel s w.2 (w.1 - z) := rfl
        rw [hsmul]
        exact iteratedFDeriv_const_smul_apply hcd
      rw [hcongr_z]
      exact hg.aestronglyMeasurable.smul hcont_z.aestronglyMeasurable
    · exact .of_forall fun z q hq i _ ↦ hC i q hq z
    · intro i _
      exact hg.abs.integrable_weighted.const_mul (C i)
    · exact .of_forall fun z ↦
        ((((hK_cd z).const_smul (g z)).of_le (mod_cast le_top)).ftaylorSeriesWithin
          hU_open.uniqueDiffOn).congr_series fun i _ q hq ↦
            iteratedFDerivWithin_of_isOpen i hU_open hq
  have hcongr : EqOn (fun q : E × ℝ ↦ csPoissonExtension s g q.1 q.2)
      (fun q : E × ℝ ↦ ∫ z : E, g z • fracPoissonKernel s q.2 (q.1 - z)) U := by
    intro q _
    dsimp only
    rw [csPoissonExtension_def]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  have hcdU : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × ℝ ↦ csPoissonExtension s g p.1 p.2) U :=
    contDiffOn_infty.mpr fun m ↦ (hTaylor m).contDiffOn.congr hcongr
  exact (hcdU.contDiffAt (hU_open.mem_nhds hp₀U)).contDiffWithinAt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Vertical derivative of `τ ↦ τ^{1 - 2s} ∂_τ P_τ^s(x - z)` at `y > 0`. -/
theorem hasDerivAt_weighted_deriv_fracPoissonKernel_t (s : ℝ) (x z : E) {y : ℝ}
    (hy : 0 < y) :
    HasDerivAt (fun τ : ℝ ↦ τ ^ (1 - 2 * s) * deriv (fun σ : ℝ ↦ fracPoissonKernel s σ (x - z)) τ)
      (fracPoissonConst (Module.finrank ℝ E) s *
        (-2 * (s + 1) * ((Module.finrank ℝ E : ℝ) + 2 * s) * y *
          (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 1)) +
        2 * ((Module.finrank ℝ E : ℝ) + 2 * s) *
          (((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 1) * y ^ 3 *
          (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 2)))) y := by
  set n : ℕ := Module.finrank ℝ E
  set α : ℝ := (n : ℝ) + 2 * s
  set β : ℝ := α / 2
  set c_n : ℝ := fracPoissonConst n s
  have hpos : 0 < ‖x - z‖ ^ 2 + y ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)
  have hτ_prod : ∀ τ ∈ Ioi (0 : ℝ),
      τ ^ (1 - 2 * s) * deriv (fun σ : ℝ ↦ fracPoissonKernel s σ (x - z)) τ =
        c_n * (2 * s * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-β) -
          α * τ ^ 2 * (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(β + 1))) := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := hτ
    rw [(hasDerivAt_fracPoissonKernel_t s x z hτ_pos).deriv]
    have h1 : τ ^ (1 - 2 * s) * τ ^ (2 * s - 1) = 1 := by
      rw [← Real.rpow_add hτ_pos, show (1 - 2 * s) + (2 * s - 1) = 0 by ring, Real.rpow_zero]
    have h2 : τ ^ (1 - 2 * s) * τ ^ (2 * s + 1) = τ ^ 2 := by
      rw [← Real.rpow_add hτ_pos, show (1 - 2 * s) + (2 * s + 1) = 2 by ring,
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
      _ = _ := by rw [h1, h2]; ring
  have hq : HasDerivAt (fun τ : ℝ ↦ ‖x - z‖ ^ 2 + τ ^ 2) (2 * y) y := by
    simpa using ((hasDerivAt_pow 2 y).const_add (‖x - z‖ ^ 2))
  have hr1 : HasDerivAt (fun τ : ℝ ↦ (‖x - z‖ ^ 2 + τ ^ 2) ^ (-β))
      ((2 * y) * (-β) * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1))) y := by
    simpa only [show -β - 1 = -(β + 1) by ring] using hq.rpow_const (p := -β) (Or.inl hpos.ne')
  have hr2 : HasDerivAt (fun τ : ℝ ↦ (‖x - z‖ ^ 2 + τ ^ 2) ^ (-(β + 1)))
      ((2 * y) * (-(β + 1)) * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 2))) y := by
    simpa only [show -(β + 1) - 1 = -(β + 2) by ring] using
      hq.rpow_const (p := -(β + 1)) (Or.inl hpos.ne')
  have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have hcomb := ((hr1.const_mul (2 * s)).sub ((hsq.const_mul α).mul hr2)).const_mul c_n
  refine (hcomb.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hy] with τ hτ
    exact hτ_prod τ hτ
  · ring_nf; dsimp only [β, α]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Fréchet derivative of the directional spatial derivative of the translated fractional
Poisson kernel `w ↦ D_w P_s(w - z, y)(v)` for `y > 0`. -/
theorem hasFDerivAt_dirDeriv_fracPoissonKernel_sub {s y : ℝ} (hy : 0 < y) (z v x : E) :
    HasFDerivAt
      (fun w : E ↦ fderiv ℝ (fun u : E ↦ fracPoissonKernel s y (u - z)) w v)
      ((-(((Module.finrank ℝ E : ℝ) + 2 * s) *
        (fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s)) *
        (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 1)))) • innerSL ℝ v +
        ((((Module.finrank ℝ E : ℝ) + 2 * s) *
          (((Module.finrank ℝ E : ℝ) + 2 * s) + 2) *
          (fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s)) *
          ⟪x - z, v⟫_ℝ *
          (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 2)))) •
          innerSL ℝ (x - z)) x := by
  set n : ℕ := Module.finrank ℝ E
  set α : ℝ := (n : ℝ) + 2 * s
  set β : ℝ := α / 2
  set c : ℝ := fracPoissonConst n s * y ^ (2 * s)
  have hpos : 0 < ‖x - z‖ ^ 2 + y ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)
  have h_eq : (fun w : E ↦ fderiv ℝ (fun u : E ↦ fracPoissonKernel s y (u - z)) w v) =
      fun w : E ↦ (-α * c) * ((‖w - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) * ⟪w - z, v⟫_ℝ) := by
    ext w
    rw [(hasFDerivAt_fracPoissonKernel_sub (s := s) hy z w).fderiv,
      smul_apply, smul_eq_mul, innerSL_apply_apply]
    dsimp only [α, β, c, n]; ring
  rw [h_eq]
  have hsub : HasFDerivAt (fun u : E ↦ u - z) (ContinuousLinearMap.id ℝ E) x :=
    hasFDerivAt_sub_const z
  have hinner : HasFDerivAt (fun u : E ↦ ⟪u - z, v⟫_ℝ) (innerSL ℝ v) x := by
    have h1 : (fun u : E ↦ ⟪u - z, v⟫_ℝ) = (innerSL ℝ v) ∘ (fun u : E ↦ u - z) := by
      ext u; exact real_inner_comm _ _
    rw [h1]; simpa using (innerSL ℝ v).hasFDerivAt.comp x hsub
  have hsq : HasFDerivAt (fun u : E ↦ ‖u - z‖ ^ 2 + y ^ 2) (2 • innerSL ℝ (x - z)) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      ((hasStrictFDerivAt_norm_sq (x - z)).hasFDerivAt.comp x hsub).add_const (y ^ 2)
  have hrp : HasFDerivAt (fun u : E ↦ (‖u - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)))
      ((-(β + 1) * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 2))) • (2 • innerSL ℝ (x - z))) x := by
    simpa only [show -(β + 1) - 1 = -(β + 2) by ring] using
      hsq.rpow_const (p := -(β + 1)) (Or.inl hpos.ne')
  refine ((hrp.mul hinner).const_mul (-α * c)).congr_fderiv ?_
  ext u
  have hba : 2 * (β + 1) = α + 2 := by dsimp only [β]; ring
  simp only [smul_apply, add_apply, smul_eq_mul,
    innerSL_apply_apply]
  calc -α * c * ((‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) * ⟪v, u⟫_ℝ +
        ⟪x - z, v⟫_ℝ * (-(β + 1) * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 2)) * (2 • ⟪x - z, u⟫_ℝ)))
      = (-α * c * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1))) * ⟪v, u⟫_ℝ +
          (α * (2 * (β + 1)) * c * ⟪x - z, v⟫_ℝ * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 2))) *
            ⟪x - z, u⟫_ℝ := by ring
    _ = _ := by rw [hba]; ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- Second spatial partial derivatives and Laplacian of `fracPoissonKernel s y (w - z)` plus
weighted vertical second derivative vanish pointwise for `w : E`, `z : E`, `y > 0`. -/
theorem laplacian_add_weighted_second_deriv_fracPoissonKernel (s : ℝ) (z x : E) {y : ℝ}
    (hy : 0 < y) :
    Laplacian.laplacian (fun w : E ↦ fracPoissonKernel s y (w - z)) x +
      y ^ (2 * s - 1) * deriv (fun τ : ℝ ↦ τ ^ (1 - 2 * s) *
        deriv (fun σ : ℝ ↦ fracPoissonKernel s σ (x - z)) τ) y = 0 := by
  set n : ℕ := Module.finrank ℝ E
  set α : ℝ := (n : ℝ) + 2 * s
  set β : ℝ := α / 2
  set c_n : ℝ := fracPoissonConst n s
  have hpos : 0 < ‖x - z‖ ^ 2 + y ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)
  set b := stdOrthonormalBasis ℝ E
  have hlap_x : Laplacian.laplacian (fun w : E ↦ fracPoissonKernel s y (w - z)) x =
      c_n * y ^ (2 * s) * (-n * α * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) +
        α * (α + 2) * ‖x - z‖ ^ 2 * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 2))) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    have hdir_i : ∀ i : Fin n,
        iteratedFDeriv ℝ 2 (fun w : E ↦ fracPoissonKernel s y (w - z)) x ![b i, b i] =
          c_n * y ^ (2 * s) * (-α * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) +
            α * (α + 2) * ⟪x - z, b i⟫_ℝ ^ 2 * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 2))) := fun i ↦ by
      rw [iteratedFDeriv_two_apply]
      have hcd2 : ContDiffAt ℝ 2 (fun u : E ↦ fracPoissonKernel s y (u - z)) x := by
        have hcd_all : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : E × ℝ ↦ fracPoissonKernel s p.2 (p.1 - z))
            (univ ×ˢ Ioi (0 : ℝ)) := contDiffOn_fracPoissonKernel_sub z
        exact ((hcd_all.comp (contDiff_id.prodMk contDiff_const).contDiffOn
          fun u _ ↦ ⟨trivial, hy⟩).contDiffAt univ_mem).of_le (WithTop.coe_le_coe.mpr le_top)
      have hf' : DifferentiableAt ℝ (fderiv ℝ (fun u : E ↦ fracPoissonKernel s y (u - z))) x :=
        (hcd2.fderiv_right (by norm_num)).differentiableAt one_ne_zero
      have hclm : HasFDerivAt
          (fun w : E ↦ fderiv ℝ (fun u : E ↦ fracPoissonKernel s y (u - z)) w (b i))
          ((fderiv ℝ (fderiv ℝ (fun u : E ↦ fracPoissonKernel s y (u - z))) x).flip (b i)) x :=
        (ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp x hf'.hasFDerivAt
      have hderiv_eq := congrArg (fun L : E →L[ℝ] ℝ ↦ L (b i))
        (hclm.unique (hasFDerivAt_dirDeriv_fracPoissonKernel_sub hy z (b i) x))
      simp only [ContinuousLinearMap.flip_apply,
        add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, (b.orthonormal.1 i), one_pow, mul_one] at hderiv_eq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hderiv_eq]
      dsimp only [c_n, β, α, n]; ring
    dsimp only
    rw [Finset.sum_congr rfl fun i _ ↦ hdir_i i]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hsum_sq : (∑ i : Fin n, α * (α + 2) * ⟪x - z, b i⟫_ℝ ^ 2 *
        (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 2))) =
        α * (α + 2) * ‖x - z‖ ^ 2 * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 2)) := by
      have hfac : ∀ i : Fin n, α * (α + 2) * ⟪x - z, b i⟫_ℝ ^ 2 *
          (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 2)) =
          (α * (α + 2) * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 2))) * ⟪x - z, b i⟫_ℝ ^ 2 := fun _ ↦ by ring
      simp_rw [hfac]
      rw [← Finset.mul_sum, b.sum_sq_inner_left (x - z)]
      ring
    rw [hsum_sq]; ring
  rw [hlap_x, (hasDerivAt_weighted_deriv_fracPoissonKernel_t s x z hy).deriv]
  have hyp1 : y ^ (2 * s - 1) * y = y ^ (2 * s) := by
    rw [← Real.rpow_add_one hy.ne', sub_add_cancel]
  have hyp3 : y ^ (2 * s - 1) * y ^ 3 = y ^ (2 * s) * y ^ 2 := by
    calc y ^ (2 * s - 1) * y ^ 3 = (y ^ (2 * s - 1) * y) * y ^ 2 := by ring
      _ = y ^ (2 * s) * y ^ 2 := by rw [hyp1]
  have hpow_comb : (‖x - z‖ ^ 2 + y ^ 2) * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 2)) =
      (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) := by
    calc (‖x - z‖ ^ 2 + y ^ 2) * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 2))
        = (‖x - z‖ ^ 2 + y ^ 2) ^ (1 : ℝ) * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 2)) := by
          rw [Real.rpow_one]
      _ = (‖x - z‖ ^ 2 + y ^ 2) ^ (1 + -(β + 2)) := (Real.rpow_add hpos _ _).symm
      _ = (‖x - z‖ ^ 2 + y ^ 2) ^ (-(β + 1)) := by congr 1; ring
  dsimp only [c_n, β, α, n]
  calc fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s) *
        (-(Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2 * s) *
          (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 1)) +
        ((Module.finrank ℝ E : ℝ) + 2 * s) * (((Module.finrank ℝ E : ℝ) + 2 * s) + 2) *
          ‖x - z‖ ^ 2 * (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 2))) +
      y ^ (2 * s - 1) * (fracPoissonConst (Module.finrank ℝ E) s *
        (-2 * (s + 1) * ((Module.finrank ℝ E : ℝ) + 2 * s) * y *
          (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 1)) +
        2 * ((Module.finrank ℝ E : ℝ) + 2 * s) *
          (((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 1) * y ^ 3 *
          (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 2))))
      = fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s) *
          (-((Module.finrank ℝ E : ℝ) + 2 * s + 2) * ((Module.finrank ℝ E : ℝ) + 2 * s) *
            (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 1)) +
          ((Module.finrank ℝ E : ℝ) + 2 * s) * (((Module.finrank ℝ E : ℝ) + 2 * s) + 2) *
            ((‖x - z‖ ^ 2 + y ^ 2) *
              (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 2)))) := by
          have hy1 : y ^ (2 * s - 1) * y = y ^ (2 * s) := hyp1
          have hy3 : y ^ (2 * s - 1) * y ^ 3 = y ^ (2 * s) * y ^ 2 := hyp3
          calc _ = fracPoissonConst (Module.finrank ℝ E) s * y ^ (2 * s) *
                (-(Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) + 2 * s) *
                  (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 1)) +
                ((Module.finrank ℝ E : ℝ) + 2 * s) * (((Module.finrank ℝ E : ℝ) + 2 * s) + 2) *
                  ‖x - z‖ ^ 2 *
                  (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 2))) +
              fracPoissonConst (Module.finrank ℝ E) s *
                (-2 * (s + 1) * ((Module.finrank ℝ E : ℝ) + 2 * s) * (y ^ (2 * s - 1) * y) *
                  (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 1)) +
                2 * ((Module.finrank ℝ E : ℝ) + 2 * s) *
                  (((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 1) * (y ^ (2 * s - 1) * y ^ 3) *
                  (‖x - z‖ ^ 2 + y ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2 * s) / 2 + 2))) := by
                ring
            _ = _ := by rw [hy1, hy3]; ring
    _ = 0 := by rw [hpow_comb]; ring


end SmoothnessAndPDE

end TauCeti.RealFracSobolev
