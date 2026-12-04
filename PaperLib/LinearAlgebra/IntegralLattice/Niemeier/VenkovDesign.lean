/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.ModelShell
public import TauCeti.Algebra.Module.ZLattice.RealModel
public import TauCeti.Algebra.Module.ZLattice.Shell
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Finite
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.RankTwentyFour
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.NumberTheory.ModularForms.BoundedAtCusp
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Basic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion
import TauCeti.NumberTheory.ModularForms.ThetaSeries.LevelOne
import TauCeti.NumberTheory.ModularForms.ThetaSeries.QExpansion

/-!
# Venkov's 2-design identity and rank-24 rootless shell counts

For an even unimodular lattice `L` of rank `24` in a real inner product space `E`, every shell
`L_{2m} = {x ∈ L | ‖x‖² = 2m}` forms a spherical `2`-design: for every `y ∈ E`,
`∑_{x ∈ L_{2m}} ⟪x, y⟫² = (m / 12) ‖y‖² r_L(2m)`.

The proof considers the harmonic-weighted theta series
`g_y(τ) = ∑_{x ∈ L} (⟪x, y⟫² - (‖y‖² / 24) ‖x‖²) exp(π i ‖x‖² τ)` on the upper half-plane `ℍ`.
Differentiating the shifted Poisson summation identity `θ_{ty + L}(-1/τ)` twice at `t = 0` and
combining with the `τ`-derivative of `Θ_L(-1/τ) = τ^{12} Θ_L(τ)` cancels the quasi-modular
`τ^{13} Θ_L(τ)` term and shows that `g_y` is a level-one cusp form of weight `14`. Since
`dim S_{14}(SL(2, ℤ)) = 0`, we have `g_y = 0`, and equating `q`-expansion coefficients yields
Venkov's identity on every shell.

We also compute the explicit shell sizes `r_L(4) = 196560`, `r_L(6) = 16773120`, and
`r_L(8) = 398034000` for every rootless even unimodular lattice of rank `24` from
`Θ_L = E₄³ - 720 Δ`, and transfer both Venkov's identity and the shell counts to
positive-definite `TauCeti.IntegralLattice`s via `realModel`. All results are proved under
standard Lean axioms.

## Main results

* `PaperLib.ZLattice.IsEven.sum_inner_sq_shell_eq_of_finrank_eq_twenty_four`: Venkov's `2`-design
  identity on every shell `L_{2m}` of a rank-`24` even unimodular `ZLattice`.
* `PaperLib.ZLattice.IsEven.representationNumber_six_of_rootless` and
  `PaperLib.ZLattice.IsEven.representationNumber_eight_of_rootless`: explicit shell counts
  `r_L(6)` and `r_L(8)` for a rootless rank-`24` even unimodular `ZLattice`.
* `PaperLib.IntegralLattice.sum_form_sq_vectorsOfNorm_two_mul_eq` and
  `PaperLib.IntegralLattice.sum_form_sq_vectorsOfNorm_two_eq`: Venkov's `2`-design identity on
  `TauCeti.IntegralLattice`.
* `PaperLib.IntegralLattice.representationNumber_four_of_rootless_rank24`,
  `PaperLib.IntegralLattice.representationNumber_six_of_rootless_rank24`, and
  `PaperLib.IntegralLattice.representationNumber_eight_of_rootless_rank24`: explicit shell counts
  for rootless rank-`24` even unimodular integral lattices.
-/

public section

open Complex Filter Function ModularForm SlashInvariantForm
open UpperHalfPlane (IsZeroAtImInfty atImInfty cuspFunction mdifferentiable_iff modular_S_smul
  ofComplex ofComplex_apply ofComplex_apply_of_im_pos qExpansion)
open scoped Manifold MatrixGroups ModularForm Real RealInnerProductSpace Topology UpperHalfPlane

namespace PaperLib.ZLattice

open _root_.ZLattice

section WeightedTheta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

/-! ### Gaussian domination and weighted theta series -/

private theorem mul_exp_neg_le {c w : ℝ} (hc : 0 < c) :
    w * Real.exp (-c * w) ≤ (2 / c) * Real.exp (-(c / 2) * w) := by
  have h1 : (c / 2) * w ≤ Real.exp ((c / 2) * w) := by
    linarith [Real.add_one_le_exp ((c / 2) * w)]
  have h2 : w * Real.exp (-(c / 2) * w) ≤ 2 / c := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc w = (2 / c) * ((c / 2) * w) := by field_simp
      _ ≤ (2 / c) * Real.exp ((c / 2) * w) := mul_le_mul_of_nonneg_left h1 (by positivity)
  calc w * Real.exp (-c * w)
      = (w * Real.exp (-(c / 2) * w)) * Real.exp (-(c / 2) * w) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (2 / c) * Real.exp (-(c / 2) * w) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

private theorem sq_mul_exp_neg_le {c w : ℝ} (hc : 0 < c) (hw : 0 ≤ w) :
    w ^ 2 * Real.exp (-c * w) ≤ (9 / c ^ 2) * Real.exp (-(c / 3) * w) := by
  have h1 : (c / 3) * w ≤ Real.exp ((c / 3) * w) := by
    linarith [Real.add_one_le_exp ((c / 3) * w)]
  have h2 : w * Real.exp (-(c / 3) * w) ≤ 3 / c := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc w = (3 / c) * ((c / 3) * w) := by field_simp
      _ ≤ (3 / c) * Real.exp ((c / 3) * w) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : (w * Real.exp (-(c / 3) * w)) ^ 2 ≤ (3 / c) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  calc w ^ 2 * Real.exp (-c * w)
      = (w * Real.exp (-(c / 3) * w)) ^ 2 * Real.exp (-(c / 3) * w) := by
        rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 2; push_cast; ring
    _ ≤ (3 / c) ^ 2 * Real.exp (-(c / 3) * w) :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = (9 / c ^ 2) * Real.exp (-(c / 3) * w) := by ring

private theorem summable_norm_sq_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    Summable fun x : L ↦ ‖(x : E)‖ ^ 2 * Real.exp (-c * ‖(x : E)‖ ^ 2) := by
  have hbase : Summable fun x : L ↦ (2 / c) * Real.exp (-(c / 2) * ‖(x : E)‖ ^ 2) := by
    simpa only [zero_add] using
      (summable_exp_neg_mul_norm_add_sq L (c := c / 2) (half_pos hc) 0).mul_left (2 / c)
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun _ ↦ mul_exp_neg_le hc) hbase

private theorem summable_one_add_norm_sq_mul_exp {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Summable fun x : L ↦ C * (1 + ‖(x : E)‖ ^ 2) * Real.exp (-c * ‖(x : E)‖ ^ 2) := by
  have hs0 : Summable fun x : L ↦ Real.exp (-c * ‖(x : E)‖ ^ 2) := by
    simpa only [zero_add] using summable_exp_neg_mul_norm_add_sq L hc 0
  exact ((hs0.add (summable_norm_sq_mul_exp_neg L hc)).mul_left C).congr fun _ ↦ by ring

private theorem summable_two_add_norm_pow_four_mul_exp {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Summable fun x : L ↦ C * (2 + 2 * ‖(x : E)‖ ^ 4) * Real.exp (-c * ‖(x : E)‖ ^ 2) := by
  have hs0 : Summable fun x : L ↦ Real.exp (-c * ‖(x : E)‖ ^ 2) := by
    simpa only [zero_add] using summable_exp_neg_mul_norm_add_sq L hc 0
  have hs4 : Summable fun x : L ↦ ‖(x : E)‖ ^ 4 * Real.exp (-c * ‖(x : E)‖ ^ 2) := by
    have hbase : Summable fun x : L ↦ (9 / c ^ 2) * Real.exp (-(c / 3) * ‖(x : E)‖ ^ 2) := by
      simpa only [zero_add] using
        (summable_exp_neg_mul_norm_add_sq L (c := c / 3) (by positivity) 0).mul_left (9 / c ^ 2)
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun x ↦ by rw [show ‖(x : E)‖ ^ 4 =
        (‖(x : E)‖ ^ 2) ^ 2 by ring]; exact sq_mul_exp_neg_le hc (sq_nonneg _))
      hbase
  exact (((hs0.mul_left 2).add (hs4.mul_left 2)).mul_left C).congr fun _ ↦ by ring

omit [FiniteDimensional ℝ E] in
private theorem inner_sq_le_norm_sq_mul (x y : E) : ⟪x, y⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  calc ⟪x, y⟫ ^ 2 = |⟪x, y⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (‖x‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
    _ = ‖x‖ ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ 2

omit [FiniteDimensional ℝ E] in
private theorem abs_inner_le_mul_one_add_sq (x y : E) : |⟪x, y⟫| ≤ ‖y‖ * (1 + ‖x‖ ^ 2) := by
  have h1 := abs_real_inner_le_norm x y
  have h2 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  nlinarith [norm_nonneg y]

/-- The directional second-moment theta series `∑_{x ∈ L} ⟪x, y⟫² exp(π i ‖x‖² τ)`. -/
private noncomputable def innerTheta (y : E) (τ : ℍ) : ℂ :=
  ∑' x : L, ((⟪(x : E), y⟫ ^ 2 : ℝ) : ℂ) * cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ)

/-- The norm-weighted theta series `∑_{x ∈ L} ‖x‖² exp(π i ‖x‖² τ)`. -/
private noncomputable def normTheta (τ : ℍ) : ℂ :=
  ∑' x : L, ((‖(x : E)‖ ^ 2 : ℝ) : ℂ) * cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ)

/-- The rank-24 harmonic-weighted theta series `innerTheta L y τ - (‖y‖² / 24) * normTheta L τ`. -/
private noncomputable def harmonicTheta (y : E) (τ : ℍ) : ℂ :=
  innerTheta L y τ - ((‖y‖ ^ 2 / 24 : ℝ) : ℂ) * normTheta L τ

private theorem summable_weightedTheta (w : L → ℂ) (C : ℝ) (hw : ∀ x : L, ‖w x‖ ≤ C * ‖(x : E)‖ ^ 2)
    (τ : ℍ) :
    Summable fun x : L ↦ w x * cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ) := by
  refine Summable.of_norm_bounded
    ((summable_norm_sq_mul_exp_neg L (c := π * τ.im) (mul_pos Real.pi_pos τ.im_pos)).mul_left C)
    fun x ↦ ?_
  rw [norm_mul, Complex.norm_exp_pi_mul_I_mul_ofReal_mul, UpperHalfPlane.coe_im]
  have hexp : Real.exp (-(π * ‖(x : E)‖ ^ 2) * τ.im) =
      Real.exp (-(π * τ.im) * ‖(x : E)‖ ^ 2) := by congr 1; ring
  rw [hexp]
  calc ‖w x‖ * Real.exp (-(π * τ.im) * ‖(x : E)‖ ^ 2)
      ≤ (C * ‖(x : E)‖ ^ 2) * Real.exp (-(π * τ.im) * ‖(x : E)‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hw x) (Real.exp_pos _).le
    _ = C * (‖(x : E)‖ ^ 2 * Real.exp (-(π * τ.im) * ‖(x : E)‖ ^ 2)) := by ring

private theorem mdifferentiable_weightedTheta (w : L → ℂ) (C : ℝ)
    (hw : ∀ x : L, ‖w x‖ ≤ C * ‖(x : E)‖ ^ 2) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun τ : ℍ ↦ ∑' x : L, w x * cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ)) := by
  rw [mdifferentiable_iff]
  intro z hz
  set U : Set ℂ := {ζ : ℂ | z.im / 2 < ζ.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ U := show z.im / 2 < z.im from half_lt_self hz
  have hdiff : DifferentiableOn ℂ
      (fun ζ : ℂ ↦ ∑' x : L, w x * cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * ζ)) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_norm_sq_mul_exp_neg L (c := π * (z.im / 2))
        (mul_pos Real.pi_pos (half_pos hz))).mul_left C)
      (fun x ↦ (((differentiable_id.const_mul _).cexp).const_mul _).differentiableOn) hU
      fun x ζ hζ ↦ ?_
    rw [norm_mul]
    have hexp := Complex.norm_exp_pi_mul_I_mul_ofReal_mul_le (sq_nonneg ‖(x : E)‖) (le_of_lt hζ)
    calc ‖w x‖ * ‖cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * ζ)‖
        ≤ (C * ‖(x : E)‖ ^ 2) * Real.exp (-(π * (z.im / 2)) * ‖(x : E)‖ ^ 2) :=
          mul_le_mul (hw x) hexp (norm_nonneg _)
            (le_trans (norm_nonneg (w x)) (hw x))
      _ = C * (‖(x : E)‖ ^ 2 * Real.exp (-(π * (z.im / 2)) * ‖(x : E)‖ ^ 2)) := by ring
  refine ((hdiff z hzU).differentiableAt (hU.mem_nhds hzU)).congr_of_eventuallyEq ?_
    |>.differentiableWithinAt
  filter_upwards [hU.mem_nhds hzU] with ζ hζ
  have hζ' : 0 < ζ.im := lt_trans (half_pos hz) hζ
  simp [ofComplex_apply_of_im_pos hζ']

private theorem isZeroAtImInfty_weightedTheta (w : L → ℂ) (C : ℝ)
    (hw : ∀ x : L, ‖w x‖ ≤ C * ‖(x : E)‖ ^ 2) :
    IsZeroAtImInfty (fun τ : ℍ ↦ ∑' x : L, w x * cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ)) := by
  change Tendsto (fun τ : ℍ ↦ ∑' x : L, w x * cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ))
    atImInfty (𝓝 0)
  rw [show (0 : ℂ) = ∑' _ : L, (0 : ℂ) by simp]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_norm_sq_mul_exp_neg L (c := π * 1) (mul_pos Real.pi_pos one_pos)).mul_left C)
    (fun x ↦ ?_) ?_
  · by_cases hx : (x : E) = 0
    · have hwx : w x = 0 := norm_le_zero_iff.mp (by simpa [hx] using hw x)
      simp [hwx]
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ τ : ℍ,
          ‖w x * cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ)‖ =
            ‖w x‖ * Real.exp (-(π * ‖(x : E)‖ ^ 2) * τ.im) := fun τ ↦ by
        rw [norm_mul, Complex.norm_exp_pi_mul_I_mul_ofReal_mul, UpperHalfPlane.coe_im]
      simp_rw [hnorm]
      have hexp : Tendsto (fun τ : ℍ ↦ Real.exp (-(π * ‖(x : E)‖ ^ 2) * τ.im)) atImInfty (𝓝 0) :=
        Real.tendsto_exp_atBot.comp <|
          (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).const_mul_atTop_of_neg
            (neg_lt_zero.mpr (mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hx) 2)))
      simpa only [mul_zero] using hexp.const_mul ‖w x‖
  · filter_upwards [(UpperHalfPlane.atImInfty_mem {τ : ℍ | (1 : ℝ) ≤ τ.im}).mpr ⟨1, fun _ h ↦ h⟩]
      with τ hτ x
    rw [norm_mul]
    have hexp := Complex.norm_exp_pi_mul_I_mul_ofReal_mul_le (sq_nonneg ‖(x : E)‖) hτ
    calc ‖w x‖ * ‖cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ)‖
        ≤ (C * ‖(x : E)‖ ^ 2) * Real.exp (-(π * 1) * ‖(x : E)‖ ^ 2) :=
          mul_le_mul (hw x) hexp (norm_nonneg _) (le_trans (norm_nonneg (w x)) (hw x))
      _ = C * (‖(x : E)‖ ^ 2 * Real.exp (-(π * 1) * ‖(x : E)‖ ^ 2)) := by ring

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
private theorem norm_inner_sq_le (y : E) (x : L) :
    ‖((⟪(x : E), y⟫ ^ 2 : ℝ) : ℂ)‖ ≤ ‖y‖ ^ 2 * ‖(x : E)‖ ^ 2 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_comm]
  exact inner_sq_le_norm_sq_mul (x : E) y

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
private theorem norm_norm_sq_le (x : L) :
    ‖((‖(x : E)‖ ^ 2 : ℝ) : ℂ)‖ ≤ 1 * ‖(x : E)‖ ^ 2 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), one_mul]

private theorem summable_innerTheta (y : E) (τ : ℍ) :
    Summable fun x : L ↦
      ((⟪(x : E), y⟫ ^ 2 : ℝ) : ℂ) * cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ) :=
  summable_weightedTheta L _ (‖y‖ ^ 2) (norm_inner_sq_le L y) τ

private theorem summable_normTheta (τ : ℍ) :
    Summable fun x : L ↦
      ((‖(x : E)‖ ^ 2 : ℝ) : ℂ) * cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ) :=
  summable_weightedTheta L _ 1 (norm_norm_sq_le L) τ

private theorem mdifferentiable_harmonicTheta (y : E) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (harmonicTheta L y) :=
  (mdifferentiable_weightedTheta L _ (‖y‖ ^ 2) (norm_inner_sq_le L y)).sub
    (mdifferentiable_const.mul (mdifferentiable_weightedTheta L _ 1 (norm_norm_sq_le L)))

private theorem isZeroAtImInfty_harmonicTheta (y : E) :
    IsZeroAtImInfty (harmonicTheta L y) := by
  change Tendsto (fun τ ↦ innerTheta L y τ - ((‖y‖ ^ 2 / 24 : ℝ) : ℂ) * normTheta L τ)
    atImInfty (𝓝 0)
  have h1 : Tendsto (innerTheta L y) atImInfty (𝓝 0) :=
    isZeroAtImInfty_weightedTheta L _ (‖y‖ ^ 2) (norm_inner_sq_le L y)
  have h2 : Tendsto (normTheta L) atImInfty (𝓝 0) :=
    isZeroAtImInfty_weightedTheta L _ 1 (norm_norm_sq_le L)
  simpa only [mul_zero, sub_zero] using h1.sub (h2.const_mul _)

/-! ### Derivatives and `S`-transformation law -/

private theorem hasDerivAt_thetaSeries_comp_ofComplex (τ : ℍ) :
    HasDerivAt (thetaSeries L ∘ ofComplex) (π * I * normTheta L τ) (τ : ℂ) := by
  set U : Set ℂ := {w : ℂ | (τ : ℂ).im / 2 < w.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_pre : IsPreconnected U := by
    refine Convex.isPreconnected fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_
    have hw₁' : (τ : ℂ).im / 2 < w₁.im := hw₁
    have hw₂' : (τ : ℂ).im / 2 < w₂.im := hw₂
    change (τ : ℂ).im / 2 < (a • w₁ + b • w₂).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [show b = 1 by linarith]; linarith
    · have h1 := mul_lt_mul_of_pos_left hw₁' ha'
      have h2 := mul_le_mul_of_nonneg_left hw₂'.le hb
      have hsum : (a + b) * ((τ : ℂ).im / 2) = (τ : ℂ).im / 2 := by rw [hab, one_mul]
      linarith
  have hτU : (τ : ℂ) ∈ U := show (τ : ℂ).im / 2 < (τ : ℂ).im from half_lt_self τ.im_pos
  have hderiv : HasDerivAt
      (fun w : ℂ ↦ ∑' x : L, cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * w))
      (∑' x : L, (π * I * (‖(x : E)‖ ^ 2 : ℝ)) * cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * (τ : ℂ)))
      (τ : ℂ) := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (x : L) (w : ℂ) ↦ cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * w))
      (g' := fun (x : L) (w : ℂ) ↦
        (π * I * (‖(x : E)‖ ^ 2 : ℝ)) * cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * w))
      ((summable_norm_sq_mul_exp_neg L (c := π * ((τ : ℂ).im / 2))
        (mul_pos Real.pi_pos (half_pos τ.im_pos))).mul_left π)
      hU hU_pre (fun x w _ ↦ ?_) (fun x w hw ↦ ?_) hτU (summable_thetaSeries L τ) hτU
    · have h1 : HasDerivAt (fun w : ℂ ↦ (π * I * (‖(x : E)‖ ^ 2 : ℝ)) * w)
          (π * I * (‖(x : E)‖ ^ 2 : ℝ)) w := by
        convert (hasDerivAt_id' w).const_mul (π * I * (‖(x : E)‖ ^ 2 : ℝ)) using 1
        ring
      simpa only [mul_comm (cexp _)] using h1.cexp
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (Complex.norm_exp_pi_mul_I_mul_ofReal_mul_le (sq_nonneg ‖(x : E)‖) (le_of_lt hw))
          (sq_nonneg _)) Real.pi_pos.le
  have hsum : (∑' x : L,
        (π * I * (‖(x : E)‖ ^ 2 : ℝ)) * cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * (τ : ℂ))) =
      π * I * normTheta L τ := by
    rw [normTheta, ← tsum_mul_left]
    exact tsum_congr fun _ ↦ by ring
  rw [hsum] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hτU] with w hw
  have hw' : 0 < w.im := lt_trans (half_pos τ.im_pos) hw
  simp [thetaSeries_apply, ofComplex_apply_of_im_pos hw']

private theorem thetaSeries_S_smul_rank24 [IsZLattice ℝ L] (hL : IsEven L) (hU : IsUnimodular L)
    (hr : Module.finrank ℝ E = 24) (w : ℍ) :
    thetaSeries L (ModularGroup.S • w) = (w : ℂ) ^ 12 * thetaSeries L w := by
  have h := congrFun (hL.thetaSeries_slash_S hU (k := 12) hr) w
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, zpow_neg, zpow_natCast] at h
  have hw : (w : ℂ) ≠ 0 := w.ne_zero
  calc thetaSeries L (ModularGroup.S • w)
      = (w : ℂ) ^ 12 * (thetaSeries L (ModularGroup.S • w) * ((w : ℂ) ^ 12)⁻¹) := by field_simp
    _ = (w : ℂ) ^ 12 * thetaSeries L w := by rw [h]

private theorem normTheta_S_smul [IsZLattice ℝ L] (hL : IsEven L) (hU : IsUnimodular L)
    (hr : Module.finrank ℝ E = 24) (τ : ℍ) :
    normTheta L (ModularGroup.S • τ) =
      (τ : ℂ) ^ 14 * normTheta L τ - (12 * I / π) * (τ : ℂ) ^ 13 * thetaSeries L τ := by
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hω_eq : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [modular_S_smul]; simp [inv_neg]
  have hinv_deriv : HasDerivAt (fun w : ℂ ↦ -w⁻¹) ((τ : ℂ) ^ 2)⁻¹ (τ : ℂ) := by
    simpa [Pi.neg_def] using (hasDerivAt_inv hτ0).neg
  have hLHS : HasDerivAt (fun w : ℂ ↦ (thetaSeries L ∘ ofComplex) (-w⁻¹))
      ((π * I * normTheta L (ModularGroup.S • τ)) * ((τ : ℂ) ^ 2)⁻¹) (τ : ℂ) := by
    have h1 := hasDerivAt_thetaSeries_comp_ofComplex L (ModularGroup.S • τ)
    rw [hω_eq] at h1
    exact h1.comp (τ : ℂ) hinv_deriv
  have hRHS : HasDerivAt (fun w : ℂ ↦ w ^ 12 * (thetaSeries L ∘ ofComplex) w)
      ((12 * (τ : ℂ) ^ 11) * thetaSeries L τ + (τ : ℂ) ^ 12 * (π * I * normTheta L τ)) (τ : ℂ) := by
    have hp : HasDerivAt (fun w : ℂ ↦ w ^ 12) (12 * (τ : ℂ) ^ 11) (τ : ℂ) := by
      simpa using hasDerivAt_pow 12 (τ : ℂ)
    convert hp.mul (hasDerivAt_thetaSeries_comp_ofComplex L τ) using 1
    simp only [Function.comp_apply, ofComplex_apply]
  have heq : (fun w : ℂ ↦ (thetaSeries L ∘ ofComplex) (-w⁻¹)) =ᶠ[𝓝 (τ : ℂ)]
      fun w : ℂ ↦ w ^ 12 * (thetaSeries L ∘ ofComplex) w := by
    have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hopen.mem_nhds τ.im_pos] with w hw
    have hw_eq : (ofComplex w : ℂ) = w := congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos hw)
    have hSw : ((ModularGroup.S • ofComplex w : ℍ) : ℂ) = -w⁻¹ := by
      rw [modular_S_smul]; change (-(ofComplex w : ℂ))⁻¹ = -w⁻¹; rw [hw_eq, inv_neg]
    have hof : ofComplex (-w⁻¹) = ModularGroup.S • ofComplex w := by
      apply UpperHalfPlane.ext
      have him : 0 < (-w⁻¹).im := hSw ▸ (ModularGroup.S • ofComplex w).im_pos
      rw [hSw]
      exact congrArg UpperHalfPlane.coe (ofComplex_apply_of_im_pos him)
    simp only [Function.comp_apply, hof, thetaSeries_S_smul_rank24 L hL hU hr, hw_eq]
  have hder := (hLHS.congr_of_eventuallyEq heq.symm).unique hRHS
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hcalc : normTheta L (ModularGroup.S • τ) =
      ((12 * (τ : ℂ) ^ 11 * thetaSeries L τ + (τ : ℂ) ^ 12 * (π * I * normTheta L τ)) *
        (τ : ℂ) ^ 2) / (π * I) := by
    field_simp [hpi, hI, hτ0] at hder ⊢
    linear_combination hder
  rw [hcalc]
  field_simp [hpi, hI, hτ0]
  ring_nf
  simp only [Complex.I_sq]
  ring

omit [FiniteDimensional ℝ E] in
private theorem norm_cexp_shifted_le {t : ℝ} (ht : |t| ≤ 1) (x y : E) (ω : ℍ) :
    ‖cexp (π * I * (‖t • y + x‖ ^ 2 : ℝ) * ω)‖ ≤
      Real.exp (π * ω.im * ‖y‖ ^ 2) * Real.exp (-(π * ω.im / 2) * ‖x‖ ^ 2) := by
  have htri : ‖x‖ ≤ ‖t • y + x‖ + ‖t • y‖ := by
    simpa [sub_eq_add_neg, add_assoc] using norm_sub_le (t • y + x) (t • y)
  have hty : ‖t • y‖ ≤ ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg y) ht
  have hlb : ‖x‖ ^ 2 / 2 - ‖y‖ ^ 2 ≤ ‖t • y + x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖t • y + x‖ - ‖y‖), norm_nonneg x, norm_nonneg (t • y + x), norm_nonneg y]
  rw [Complex.norm_exp_pi_mul_I_mul_ofReal_mul, UpperHalfPlane.coe_im, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hpos : 0 < π * ω.im := mul_pos Real.pi_pos ω.im_pos
  nlinarith

omit [FiniteDimensional ℝ E] in
private theorem norm_inner_add_smul_le {s : ℝ} (hs : |s| ≤ 1) (x y : E) :
    ‖(((⟪x, y⟫ : ℝ) : ℂ) + (s : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))‖ ≤
      (‖y‖ + ‖y‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
  calc ‖(((⟪x, y⟫ : ℝ) : ℂ) + (s : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))‖
      ≤ ‖((⟪x, y⟫ : ℝ) : ℂ)‖ + ‖(s : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |⟪x, y⟫| + |s| * ‖y‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    _ ≤ ‖y‖ * (1 + ‖x‖ ^ 2) + 1 * ‖y‖ ^ 2 :=
        add_le_add (abs_inner_le_mul_one_add_sq x y) (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
    _ ≤ (‖y‖ + ‖y‖ ^ 2) * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]

omit [FiniteDimensional ℝ E] in
private theorem norm_smul_add_sq_cast (t : ℝ) (x y : E) :
    ((‖t • y + x‖ ^ 2 : ℝ) : ℂ) =
      ((‖x‖ ^ 2 : ℝ) : ℂ) + 2 * (t : ℂ) * ((⟪x, y⟫ : ℝ) : ℂ) +
        (t : ℂ) ^ 2 * ((‖y‖ ^ 2 : ℝ) : ℂ) := by
  have h : ‖t • y + x‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪x, y⟫ + t ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_comm]; ring
  rw [h]; push_cast; ring

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_cexp_shifted (x y : E) (ω : ℍ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cexp (π * I * (‖s • y + x‖ ^ 2 : ℝ) * ω))
      (2 * π * I * ω * (((⟪x, y⟫ : ℝ) : ℂ) + (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
        cexp (π * I * (‖t • y + x‖ ^ 2 : ℝ) * ω)) t := by
  have hrew : (fun s : ℝ ↦ cexp (π * I * (‖s • y + x‖ ^ 2 : ℝ) * ω)) =
      fun s : ℝ ↦ cexp (π * I * ω * (((‖x‖ ^ 2 : ℝ) : ℂ) +
        2 * (s : ℂ) * ((⟪x, y⟫ : ℝ) : ℂ) + (s : ℂ) ^ 2 * ((‖y‖ ^ 2 : ℝ) : ℂ))) := by
    ext s; rw [norm_smul_add_sq_cast]; congr 1; ring
  rw [hrew]
  have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (s : ℂ) * ((⟪x, y⟫ : ℝ) : ℂ))
      (2 * ((⟪x, y⟫ : ℝ) : ℂ)) t := by
    convert (hof.const_mul (2 : ℂ)).mul_const ((⟪x, y⟫ : ℝ) : ℂ) using 1; ring
  have hsq : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2 * ((‖y‖ ^ 2 : ℝ) : ℂ))
      (2 * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) t :=
    (by convert hof.pow 2 using 1; ring : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) (2 * (t : ℂ)) t)
      |>.mul_const ((‖y‖ ^ 2 : ℝ) : ℂ)
  have hpoly : HasDerivAt
      (fun s : ℝ ↦ ((‖x‖ ^ 2 : ℝ) : ℂ) + 2 * (s : ℂ) * ((⟪x, y⟫ : ℝ) : ℂ) +
        (s : ℂ) ^ 2 * ((‖y‖ ^ 2 : ℝ) : ℂ))
      (2 * ((⟪x, y⟫ : ℝ) : ℂ) + 2 * (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) t := by
    convert ((hasDerivAt_const t ((‖x‖ ^ 2 : ℝ) : ℂ)).add hlin).add hsq using 1; ring
  convert (hpoly.const_mul (π * I * (ω : ℂ))).cexp using 1
  rw [norm_smul_add_sq_cast]; ring_nf

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_deriv_cexp_shifted (x y : E) (ω : ℍ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        2 * π * I * ω * (((⟪x, y⟫ : ℝ) : ℂ) + (s : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
          cexp (π * I * (‖s • y + x‖ ^ 2 : ℝ) * ω))
      ((2 * π * I * ω * ((‖y‖ ^ 2 : ℝ) : ℂ) +
        (2 * π * I * ω * (((⟪x, y⟫ : ℝ) : ℂ) + (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))) ^ 2) *
          cexp (π * I * (‖t • y + x‖ ^ 2 : ℝ) * ω)) t := by
  have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ ↦ ((⟪x, y⟫ : ℝ) : ℂ) + (s : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))
      ((‖y‖ ^ 2 : ℝ) : ℂ) t := by
    convert (hasDerivAt_const t ((⟪x, y⟫ : ℝ) : ℂ)).add (hof.mul_const ((‖y‖ ^ 2 : ℝ) : ℂ))
      using 1; ring
  convert (h1.const_mul (2 * π * I * (ω : ℂ))).mul (hasDerivAt_cexp_shifted x y ω t) using 1
  ring

private theorem hasDerivAt_thetaCoset_shifted_first (y : E) (ω : ℍ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ thetaCoset L (s • y) ω)
      (∑' x : L,
        2 * π * I * ω * (((⟪(x : E), y⟫ : ℝ) : ℂ) + (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
          cexp (π * I * (‖t • y + (x : E)‖ ^ 2 : ℝ) * ω)) t := by
  set c : ℝ := π * ω.im / 2
  set C₁ : ℝ := 2 * π * ‖(ω : ℂ)‖ * (‖y‖ + ‖y‖ ^ 2) * Real.exp (π * ω.im * ‖y‖ ^ 2)
  have hraw := hasDerivAt_tsum_of_isPreconnected
    (summable_one_add_norm_sq_mul_exp L (c := c) (by positivity) C₁)
    isOpen_Ioo isPreconnected_Ioo (fun x s _ ↦ hasDerivAt_cexp_shifted (x : E) y ω s)
    (fun x s hs ↦ ?_) (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)
    (summable_thetaCoset L (0 • y) ω) ht
  · convert hraw using 1; ext s; exact thetaCoset_apply L (s • y) ω
  · have hs1 : |s| ≤ 1 := abs_le.mpr ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hpref : ‖2 * π * I * ω * (((⟪(x : E), y⟫ : ℝ) : ℂ) + (s : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))‖ ≤
        2 * π * ‖(ω : ℂ)‖ * (‖y‖ + ‖y‖ ^ 2) * (1 + ‖(x : E)‖ ^ 2) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have h := mul_le_mul_of_nonneg_left (norm_inner_add_smul_le hs1 (x : E) y)
        (show 0 ≤ 2 * π * ‖(ω : ℂ)‖ by positivity)
      linarith
    rw [norm_mul]
    calc _ ≤ (2 * π * ‖(ω : ℂ)‖ * (‖y‖ + ‖y‖ ^ 2) * (1 + ‖(x : E)‖ ^ 2)) *
              (Real.exp (π * ω.im * ‖y‖ ^ 2) * Real.exp (-c * ‖(x : E)‖ ^ 2)) :=
            mul_le_mul hpref (norm_cexp_shifted_le hs1 (x : E) y ω) (norm_nonneg _) (by positivity)
      _ = C₁ * (1 + ‖(x : E)‖ ^ 2) * Real.exp (-c * ‖(x : E)‖ ^ 2) := by ring

private theorem hasDerivAt_thetaCoset_shifted_second (y : E) (ω : ℍ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑' x : L,
        2 * π * I * ω * (((⟪(x : E), y⟫ : ℝ) : ℂ) + (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
          cexp (π * I * (‖t • y + (x : E)‖ ^ 2 : ℝ) * ω))
      (2 * π * I * ω * ((‖y‖ ^ 2 : ℝ) : ℂ) * thetaSeries L ω -
        4 * π ^ 2 * (ω : ℂ) ^ 2 * innerTheta L y ω) 0 := by
  set c : ℝ := π * ω.im / 2
  set C₂ : ℝ := (2 * π * ‖(ω : ℂ)‖ * ‖y‖ ^ 2 +
    (2 * π * ‖(ω : ℂ)‖ * (‖y‖ + ‖y‖ ^ 2)) ^ 2) * Real.exp (π * ω.im * ‖y‖ ^ 2)
  have hs0 : Summable fun x : L ↦
      2 * π * I * ω * (((⟪(x : E), y⟫ : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
        cexp (π * I * (‖(0 : ℝ) • y + (x : E)‖ ^ 2 : ℝ) * ω) := by
    refine Summable.of_norm_bounded
      (summable_one_add_norm_sq_mul_exp L (c := π * ω.im) (mul_pos Real.pi_pos ω.im_pos)
        (2 * π * ‖(ω : ℂ)‖ * ‖y‖)) fun x ↦ ?_
    simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_smul, zero_add]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_exp_pi_mul_I_mul_ofReal_mul, UpperHalfPlane.coe_im,
      show Real.exp (-(π * ‖(x : E)‖ ^ 2) * ω.im) = Real.exp (-(π * ω.im) * ‖(x : E)‖ ^ 2) by
        congr 1; ring]
    have h := abs_inner_le_mul_one_add_sq (x : E) y
    calc 2 * π * ‖(ω : ℂ)‖ * |⟪(x : E), y⟫| * Real.exp (-(π * ω.im) * ‖(x : E)‖ ^ 2)
        ≤ 2 * π * ‖(ω : ℂ)‖ * (‖y‖ * (1 + ‖(x : E)‖ ^ 2)) *
            Real.exp (-(π * ω.im) * ‖(x : E)‖ ^ 2) := by gcongr
      _ = 2 * π * ‖(ω : ℂ)‖ * ‖y‖ * (1 + ‖(x : E)‖ ^ 2) *
            Real.exp (-(π * ω.im) * ‖(x : E)‖ ^ 2) := by ring
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hraw : HasDerivAt
      (fun t : ℝ ↦ ∑' x : L,
        2 * π * I * ω * (((⟪(x : E), y⟫ : ℝ) : ℂ) + (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
          cexp (π * I * (‖t • y + (x : E)‖ ^ 2 : ℝ) * ω))
      (∑' x : L,
        (2 * π * I * ω * ((‖y‖ ^ 2 : ℝ) : ℂ) +
          (2 * π * I * ω * (((⟪(x : E), y⟫ : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))) ^ 2) *
          cexp (π * I * (‖(0 : ℝ) • y + (x : E)‖ ^ 2 : ℝ) * ω)) 0 := by
    refine hasDerivAt_tsum_of_isPreconnected
      (summable_two_add_norm_pow_four_mul_exp L (c := c) (by positivity) C₂)
      isOpen_Ioo isPreconnected_Ioo (fun x s _ ↦ hasDerivAt_deriv_cexp_shifted (x : E) y ω s)
      (fun x s hs ↦ ?_) h0mem hs0 h0mem
    have hs1 : |s| ≤ 1 := abs_le.mpr ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hsq1 : (1 + ‖(x : E)‖ ^ 2) ^ 2 ≤ 2 + 2 * ‖(x : E)‖ ^ 4 := by
      nlinarith [sq_nonneg (1 - ‖(x : E)‖ ^ 2)]
    have h1le : (1 : ℝ) ≤ 2 + 2 * ‖(x : E)‖ ^ 4 := by
      linarith [pow_nonneg (norm_nonneg (x : E)) 4]
    have hA : ‖2 * π * I * ω * ((‖y‖ ^ 2 : ℝ) : ℂ)‖ = 2 * π * ‖(ω : ℂ)‖ * ‖y‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]
    have hB : ‖2 * π * I * ω * (((⟪(x : E), y⟫ : ℝ) : ℂ) + (s : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))‖ ≤
        2 * π * ‖(ω : ℂ)‖ * (‖y‖ + ‖y‖ ^ 2) * (1 + ‖(x : E)‖ ^ 2) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have h := mul_le_mul_of_nonneg_left (norm_inner_add_smul_le hs1 (x : E) y)
        (show 0 ≤ 2 * π * ‖(ω : ℂ)‖ by positivity)
      linarith
    have hpref : ‖2 * π * I * ω * ((‖y‖ ^ 2 : ℝ) : ℂ) +
          (2 * π * I * ω * (((⟪(x : E), y⟫ : ℝ) : ℂ) + (s : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))) ^ 2‖ ≤
        (2 * π * ‖(ω : ℂ)‖ * ‖y‖ ^ 2 + (2 * π * ‖(ω : ℂ)‖ * (‖y‖ + ‖y‖ ^ 2)) ^ 2) *
          (2 + 2 * ‖(x : E)‖ ^ 4) := by
      calc _ ≤ ‖2 * π * I * ω * ((‖y‖ ^ 2 : ℝ) : ℂ)‖ +
              ‖2 * π * I * ω * (((⟪(x : E), y⟫ : ℝ) : ℂ) + (s : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))‖ ^ 2 :=
            (norm_add_le _ _).trans (by rw [norm_pow])
        _ ≤ 2 * π * ‖(ω : ℂ)‖ * ‖y‖ ^ 2 * (2 + 2 * ‖(x : E)‖ ^ 4) +
              (2 * π * ‖(ω : ℂ)‖ * (‖y‖ + ‖y‖ ^ 2)) ^ 2 * (2 + 2 * ‖(x : E)‖ ^ 4) := by
            refine add_le_add (by rw [hA]; exact le_mul_of_one_le_right (by positivity) h1le) ?_
            have hB2 := pow_le_pow_left₀ (norm_nonneg _) hB 2
            rw [mul_pow] at hB2
            exact hB2.trans (mul_le_mul_of_nonneg_left hsq1 (by positivity))
        _ = _ := by ring
    rw [norm_mul]
    calc _ ≤ ((2 * π * ‖(ω : ℂ)‖ * ‖y‖ ^ 2 + (2 * π * ‖(ω : ℂ)‖ * (‖y‖ + ‖y‖ ^ 2)) ^ 2) *
              (2 + 2 * ‖(x : E)‖ ^ 4)) *
              (Real.exp (π * ω.im * ‖y‖ ^ 2) * Real.exp (-c * ‖(x : E)‖ ^ 2)) :=
            mul_le_mul hpref (norm_cexp_shifted_le hs1 (x : E) y ω) (norm_nonneg _) (by positivity)
      _ = C₂ * (2 + 2 * ‖(x : E)‖ ^ 4) * Real.exp (-c * ‖(x : E)‖ ^ 2) := by ring
  convert hraw using 1
  have hsplit : (∑' x : L,
        (2 * π * I * ω * ((‖y‖ ^ 2 : ℝ) : ℂ) +
          (2 * π * I * ω * (((⟪(x : E), y⟫ : ℝ) : ℂ) +
            ((0 : ℝ) : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ))) ^ 2) *
          cexp (π * I * (‖(0 : ℝ) • y + (x : E)‖ ^ 2 : ℝ) * ω)) =
      (∑' x : L, 2 * π * I * ω * ((‖y‖ ^ 2 : ℝ) : ℂ) *
          cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * ω)) -
      (∑' x : L, 4 * π ^ 2 * (ω : ℂ) ^ 2 *
          (((⟪(x : E), y⟫ ^ 2 : ℝ) : ℂ) * cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * ω))) := by
    rw [← ((summable_thetaSeries L ω).mul_left _).tsum_sub
      ((summable_innerTheta L y ω).mul_left _)]
    refine tsum_congr fun x ↦ ?_
    simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_smul, zero_add, Complex.ofReal_pow]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [hsplit, tsum_mul_left, tsum_mul_left, ← thetaSeries_apply, ← innerTheta]

omit [FiniteDimensional ℝ E] in
private theorem norm_cexp_two_pi_I_inner (s : ℝ) (x y : E) :
    ‖cexp (2 * π * I * ((⟪s • y, x⟫ : ℝ) : ℂ))‖ = 1 := by
  have h : 2 * π * I * ((⟪s • y, x⟫ : ℝ) : ℂ) = (((2 * π * ⟪s • y, x⟫ : ℝ) : ℂ)) * I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_fourier_term1 (x y : E) (τ : ℍ) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ cexp (2 * π * I * ((⟪r • y, x⟫ : ℝ) : ℂ)) *
        cexp (π * I * (‖x‖ ^ 2 : ℝ) * τ))
      ((2 * π * I * ((⟪y, x⟫ : ℝ) : ℂ)) *
        cexp (2 * π * I * ((⟪s • y, x⟫ : ℝ) : ℂ)) *
        cexp (π * I * (‖x‖ ^ 2 : ℝ) * τ)) s := by
  have hrew : (fun r : ℝ ↦ cexp (2 * π * I * ((⟪r • y, x⟫ : ℝ) : ℂ)) *
        cexp (π * I * (‖x‖ ^ 2 : ℝ) * τ)) =
      fun r : ℝ ↦ cexp ((2 * π * I * ((⟪y, x⟫ : ℝ) : ℂ)) * (r : ℂ)) *
        cexp (π * I * (‖x‖ ^ 2 : ℝ) * τ) := by
    ext r; rw [real_inner_smul_left]; push_cast; ring_nf
  rw [hrew]
  have hof : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
  convert ((hof.const_mul (2 * π * I * ((⟪y, x⟫ : ℝ) : ℂ))).cexp).mul_const
    (cexp (π * I * (‖x‖ ^ 2 : ℝ) * τ)) using 1
  rw [real_inner_smul_left]; push_cast; ring_nf

private theorem hasDerivAt_fourier_shifted_first (y : E) (τ : ℍ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt
      (fun s : ℝ ↦ ∑' x : L,
        cexp (2 * π * I * ((⟪s • y, (x : E)⟫ : ℝ) : ℂ)) *
          cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ))
      (∑' x : L,
        (2 * π * I * ((⟪y, (x : E)⟫ : ℝ) : ℂ)) *
          cexp (2 * π * I * ((⟪t • y, (x : E)⟫ : ℝ) : ℂ)) *
          cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ)) t := by
  refine hasDerivAt_tsum_of_isPreconnected
    (summable_one_add_norm_sq_mul_exp L (c := π * τ.im) (mul_pos Real.pi_pos τ.im_pos)
      (2 * π * ‖y‖))
    isOpen_Ioo isPreconnected_Ioo (fun x s _ ↦ hasDerivAt_fourier_term1 (x : E) y τ s)
    (fun x s _ ↦ ?_) (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)
    (by simpa using summable_thetaSeries L τ) ht
  rw [norm_mul, norm_mul, norm_cexp_two_pi_I_inner, mul_one, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_pi_mul_I_mul_ofReal_mul,
    UpperHalfPlane.coe_im, show Real.exp (-(π * ‖(x : E)‖ ^ 2) * τ.im) =
      Real.exp (-(π * τ.im) * ‖(x : E)‖ ^ 2) by congr 1; ring]
  have h := abs_inner_le_mul_one_add_sq (x : E) y
  rw [real_inner_comm] at h
  calc 2 * π * |⟪y, (x : E)⟫| * Real.exp (-(π * τ.im) * ‖(x : E)‖ ^ 2)
      ≤ 2 * π * (‖y‖ * (1 + ‖(x : E)‖ ^ 2)) * Real.exp (-(π * τ.im) * ‖(x : E)‖ ^ 2) := by gcongr
    _ = 2 * π * ‖y‖ * (1 + ‖(x : E)‖ ^ 2) * Real.exp (-(π * τ.im) * ‖(x : E)‖ ^ 2) := by ring

private theorem hasDerivAt_fourier_shifted_second (y : E) (τ : ℍ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑' x : L,
        (2 * π * I * ((⟪y, (x : E)⟫ : ℝ) : ℂ)) *
          cexp (2 * π * I * ((⟪t • y, (x : E)⟫ : ℝ) : ℂ)) *
          cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ))
      (-4 * π ^ 2 * innerTheta L y τ) 0 := by
  have hterm2 : ∀ (x : L) (s : ℝ),
      HasDerivAt
        (fun r : ℝ ↦ (2 * π * I * ((⟪y, (x : E)⟫ : ℝ) : ℂ)) *
          cexp (2 * π * I * ((⟪r • y, (x : E)⟫ : ℝ) : ℂ)) *
          cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ))
        ((-4 * π ^ 2 * ((⟪(x : E), y⟫ ^ 2 : ℝ) : ℂ)) *
          cexp (2 * π * I * ((⟪s • y, (x : E)⟫ : ℝ) : ℂ)) *
          cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ)) s := fun x s ↦ by
    have h1 := (hasDerivAt_fourier_term1 (x : E) y τ s).const_mul
      (2 * π * I * ((⟪y, (x : E)⟫ : ℝ) : ℂ))
    rw [show (fun r : ℝ ↦ (2 * π * I * ((⟪y, (x : E)⟫ : ℝ) : ℂ)) *
          (cexp (2 * π * I * ((⟪r • y, (x : E)⟫ : ℝ) : ℂ)) *
            cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ))) =
        fun r : ℝ ↦ (2 * π * I * ((⟪y, (x : E)⟫ : ℝ) : ℂ)) *
          cexp (2 * π * I * ((⟪r • y, (x : E)⟫ : ℝ) : ℂ)) *
          cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ) by ext r; ring] at h1
    convert h1 using 1
    rw [real_inner_comm (x : E) y, Complex.ofReal_pow]
    ring_nf; simp only [Complex.I_sq]; ring
  have hs0 : Summable fun x : L ↦
      (2 * π * I * ((⟪y, (x : E)⟫ : ℝ) : ℂ)) *
        cexp (2 * π * I * ((⟪(0 : ℝ) • y, (x : E)⟫ : ℝ) : ℂ)) *
        cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ) := by
    refine Summable.of_norm_bounded
      (summable_one_add_norm_sq_mul_exp L (c := π * τ.im) (mul_pos Real.pi_pos τ.im_pos)
        (2 * π * ‖y‖)) fun x ↦ ?_
    rw [norm_mul, norm_mul, norm_cexp_two_pi_I_inner, mul_one, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_pi_mul_I_mul_ofReal_mul,
      UpperHalfPlane.coe_im, show Real.exp (-(π * ‖(x : E)‖ ^ 2) * τ.im) =
        Real.exp (-(π * τ.im) * ‖(x : E)‖ ^ 2) by congr 1; ring]
    have h := abs_inner_le_mul_one_add_sq (x : E) y
    rw [real_inner_comm] at h
    calc 2 * π * |⟪y, (x : E)⟫| * Real.exp (-(π * τ.im) * ‖(x : E)‖ ^ 2)
        ≤ 2 * π * (‖y‖ * (1 + ‖(x : E)‖ ^ 2)) * Real.exp (-(π * τ.im) * ‖(x : E)‖ ^ 2) := by gcongr
      _ = 2 * π * ‖y‖ * (1 + ‖(x : E)‖ ^ 2) * Real.exp (-(π * τ.im) * ‖(x : E)‖ ^ 2) := by ring
  have hdom2 : Summable fun x : L ↦
      (4 * π ^ 2 * ‖y‖ ^ 2) * ‖(x : E)‖ ^ 2 * Real.exp (-(π * τ.im) * ‖(x : E)‖ ^ 2) :=
    ((summable_norm_sq_mul_exp_neg L (c := π * τ.im) (mul_pos Real.pi_pos τ.im_pos)).mul_left
      (4 * π ^ 2 * ‖y‖ ^ 2)).congr fun _ ↦ by ring
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hraw : HasDerivAt
      (fun t : ℝ ↦ ∑' x : L,
        (2 * π * I * ((⟪y, (x : E)⟫ : ℝ) : ℂ)) *
          cexp (2 * π * I * ((⟪t • y, (x : E)⟫ : ℝ) : ℂ)) *
          cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ))
      (∑' x : L,
        (-4 * π ^ 2 * ((⟪(x : E), y⟫ ^ 2 : ℝ) : ℂ)) *
          cexp (2 * π * I * ((⟪(0 : ℝ) • y, (x : E)⟫ : ℝ) : ℂ)) *
          cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ)) 0 := by
    refine hasDerivAt_tsum_of_isPreconnected hdom2 isOpen_Ioo isPreconnected_Ioo
      (fun x s _ ↦ hterm2 x s) (fun x s _ ↦ ?_) h0mem hs0 h0mem
    rw [norm_mul, norm_mul, norm_cexp_two_pi_I_inner, mul_one, norm_mul, norm_mul, norm_neg,
      Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      Complex.norm_exp_pi_mul_I_mul_ofReal_mul, UpperHalfPlane.coe_im,
      show Real.exp (-(π * ‖(x : E)‖ ^ 2) * τ.im) =
        Real.exp (-(π * τ.im) * ‖(x : E)‖ ^ 2) by congr 1; ring]
    have hcs : ⟪(x : E), y⟫ ^ 2 ≤ ‖y‖ ^ 2 * ‖(x : E)‖ ^ 2 := by
      rw [mul_comm]; exact inner_sq_le_norm_sq_mul (x : E) y
    calc 4 * π ^ 2 * ⟪(x : E), y⟫ ^ 2 * Real.exp (-(π * τ.im) * ‖(x : E)‖ ^ 2)
        ≤ 4 * π ^ 2 * (‖y‖ ^ 2 * ‖(x : E)‖ ^ 2) * Real.exp (-(π * τ.im) * ‖(x : E)‖ ^ 2) := by
          gcongr
      _ = 4 * π ^ 2 * ‖y‖ ^ 2 * ‖(x : E)‖ ^ 2 * Real.exp (-(π * τ.im) * ‖(x : E)‖ ^ 2) := by ring
  convert hraw using 1
  rw [innerTheta, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by simp [mul_assoc]

private theorem innerTheta_S_smul [IsZLattice ℝ L] (hL : IsEven L) (hU : IsUnimodular L)
    (hr : Module.finrank ℝ E = 24) (y : E) (τ : ℍ) :
    innerTheta L y (ModularGroup.S • τ) =
      (τ : ℂ) ^ 14 * innerTheta L y τ -
        (I / (2 * π)) * ((‖y‖ ^ 2 : ℝ) : ℂ) * (τ : ℂ) ^ 13 * thetaSeries L τ := by
  borelize E
  have hpoisson : ∀ s : ℝ,
      thetaCoset L (s • y) (ModularGroup.S • τ) =
        (τ : ℂ) ^ 12 * ∑' x : L,
          cexp (2 * π * I * ((⟪s • y, (x : E)⟫ : ℝ) : ℂ)) *
            cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ) := by
    intro s
    have h := thetaCoset_S_smul L (k := 12) hr (s • y) τ
    have hI12 : (-I : ℂ) ^ 12 = 1 := by
      rw [show (-I : ℂ) ^ 12 = ((-I : ℂ) ^ 4) ^ 3 by ring,
        (by decide : Even 4).neg_pow, Complex.I_pow_four, one_pow]
    rw [hU.covolume_eq_one, Complex.ofReal_one, inv_one, one_mul, hI12, one_mul] at h
    rw [h]; congr 1
    let e : dual L ≃ L := Equiv.subtypeEquivRight fun z ↦ by rw [hU.dual_eq]
    exact e.tsum_eq fun x ↦
      cexp (2 * π * I * ((⟪s • y, (x : E)⟫ : ℝ) : ℂ)) *
        cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ)
  set F' : ℝ → ℂ := fun t ↦ ∑' x : L,
    2 * π * I * (ModularGroup.S • τ : ℍ) *
      (((⟪(x : E), y⟫ : ℝ) : ℂ) + (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ)) *
      cexp (π * I * (‖t • y + (x : E)‖ ^ 2 : ℝ) * (ModularGroup.S • τ : ℍ))
  set G' : ℝ → ℂ := fun t ↦ ∑' x : L,
    (2 * π * I * ((⟪y, (x : E)⟫ : ℝ) : ℂ)) *
      cexp (2 * π * I * ((⟪t • y, (x : E)⟫ : ℝ) : ℂ)) *
      cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * τ)
  have hF'ev : F' =ᶠ[𝓝 (0 : ℝ)] fun t ↦ (τ : ℂ) ^ 12 * G' t := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1)]
      with t ht
    have h1 := hasDerivAt_thetaCoset_shifted_first L y (ModularGroup.S • τ) ht
    have h2 := (hasDerivAt_fourier_shifted_first L y τ ht).const_mul ((τ : ℂ) ^ 12)
    rw [funext hpoisson] at h1
    exact h1.unique h2
  have h2eq :
      2 * π * I * (ModularGroup.S • τ : ℍ) * ((‖y‖ ^ 2 : ℝ) : ℂ) *
          thetaSeries L (ModularGroup.S • τ) -
        4 * π ^ 2 * ((ModularGroup.S • τ : ℍ) : ℂ) ^ 2 * innerTheta L y (ModularGroup.S • τ) =
      (τ : ℂ) ^ 12 * (-4 * π ^ 2 * innerTheta L y τ) :=
    ((hasDerivAt_thetaCoset_shifted_second L y (ModularGroup.S • τ)).congr_of_eventuallyEq
      hF'ev.symm).unique ((hasDerivAt_fourier_shifted_second L y τ).const_mul ((τ : ℂ) ^ 12))
  have hω_eq : ((ModularGroup.S • τ : ℍ) : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [modular_S_smul]; simp [inv_neg]
  rw [hω_eq, thetaSeries_S_smul_rank24 L hL hU hr] at h2eq
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hτ0, hpi] at h2eq ⊢
  linear_combination -h2eq / 2

private theorem harmonicTheta_slash_S [IsZLattice ℝ L] (hL : IsEven L) (hU : IsUnimodular L)
    (hr : Module.finrank ℝ E = 24) (y : E) :
    harmonicTheta L y ∣[(14 : ℤ)] ModularGroup.S = harmonicTheta L y := by
  ext τ
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S, zpow_neg,
    show (14 : ℤ) = ((14 : ℕ) : ℤ) from rfl, zpow_natCast]
  have hS : harmonicTheta L y (ModularGroup.S • τ) = (τ : ℂ) ^ 14 * harmonicTheta L y τ := by
    simp only [harmonicTheta]
    rw [innerTheta_S_smul L hL hU hr y τ, normTheta_S_smul L hL hU hr τ]
    push_cast; field_simp [hpi]; ring
  rw [hS]
  field_simp [hτ0]

omit [FiniteDimensional ℝ E] [DiscreteTopology L] in
private theorem harmonicTheta_slash_T (hL : IsEven L) (y : E) :
    harmonicTheta L y ∣[(14 : ℤ)] ModularGroup.T = harmonicTheta L y := by
  have hexp : ∀ (x : L) (τ : ℍ),
      cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * (((1 : ℝ) +ᵥ τ : ℍ) : ℂ)) =
        cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ) * (τ : ℂ)) := by
    intro x τ
    obtain ⟨m, hm⟩ := isEven_iff.mp hL (x : E) x.2
    rw [UpperHalfPlane.coe_vadd, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add]
    have h1 : cexp (π * I * (‖(x : E)‖ ^ 2 : ℝ)) = 1 := by
      rw [hm]; push_cast
      rw [show π * I * (2 * (m : ℂ)) = (m : ℂ) * (2 * π * I) by ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [h1, one_mul]
  ext τ
  have hT := TauCeti.ModularForm.slash_T_zpow_apply 14 1 (harmonicTheta L y) τ
  simp only [zpow_one, Int.cast_one] at hT
  rw [hT]
  simp only [harmonicTheta, innerTheta, normTheta]
  congr 1
  · exact tsum_congr fun x ↦ by rw [hexp x τ]
  · congr 1; exact tsum_congr fun x ↦ by rw [hexp x τ]

/-- The harmonic-weighted theta series vanishes identically in rank `24`, because it is a
level-one cusp form of weight `14` and `dim S_{14}(SL(2, ℤ)) = 0`. -/
private theorem harmonicTheta_eq_zero [IsZLattice ℝ L] (hL : IsEven L) (hU : IsUnimodular L)
    (hr : Module.finrank ℝ E = 24) (y : E) (τ : ℍ) :
    harmonicTheta L y τ = 0 := by
  have hS := harmonicTheta_slash_S L hL hU hr y
  have hT := harmonicTheta_slash_T L hL y
  let f : CuspForm 𝒮ℒ 14 :=
    { toFun := harmonicTheta L y
      slash_action_eq' := fun A hA ↦ by
        obtain ⟨A, rfl⟩ := hA
        exact slash_action_generators_SL2Z hS hT A
      holo' := mdifferentiable_harmonicTheta L y
      zero_at_cusps' := fun hc ↦ (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr fun γ _ ↦ by
        rw [slash_action_generators_SL2Z hS hT γ]
        exact isZeroAtImInfty_harmonicTheta L y }
  have : FiniteDimensional ℂ (CuspForm 𝒮ℒ 14) := .of_injective _ CuspForm.toModularFormₗ_injective
  have hdim : Module.finrank ℂ (CuspForm 𝒮ℒ 14) = 0 := by
    have h := CuspForm.dimension_level_one 14 (by decide)
    norm_num [Nat.ModEq] at h
    exact h
  have hsub : Subsingleton (CuspForm 𝒮ℒ 14) := Module.finrank_zero_iff.mp hdim
  have hf0 : f = 0 := Subsingleton.elim f 0
  have hval : harmonicTheta L y τ = (0 : CuspForm 𝒮ℒ 14) τ :=
    congrFun (congrArg DFunLike.coe hf0) τ
  simpa only [FunLike.coe_zero, Pi.zero_apply] using hval

end WeightedTheta

/-! ### Venkov's 2-design identity on `ZLattice` -/

namespace IsEven

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- **Venkov's 2-design identity for rank-24 even unimodular lattices**: on every shell
`L_{2m} = {x ∈ L | ‖x‖² = 2m}` and for every vector `y ∈ E`,
`∑_{x ∈ L_{2m}} ⟪x, y⟫² = (m / 12) ‖y‖² r_L(2m)`. -/
theorem sum_inner_sq_shell_eq_of_finrank_eq_twenty_four (hL : IsEven L) (hU : IsUnimodular L)
    (hr : Module.finrank ℝ E = 24) (m : ℕ) (y : E) :
    ∑ x ∈ (finite_shell L (2 * m : ℝ)).toFinset, ⟪x, y⟫ ^ 2 =
      ((m : ℝ) / 12) * ‖y‖ ^ 2 * (representationNumber L (2 * m) : ℝ) := by
  classical
  let g : L → ℕ := fun v ↦ ⌊‖(v : E)‖ ^ 2 / 2⌋₊
  have hg (v : L) : (1 : ℝ) * ‖(0 : E) + (v : E)‖ ^ 2 = 2 * (g v : ℝ) := by
    obtain ⟨k, hk⟩ := isEven_iff.mp hL (v : E) v.2
    have hk0 : 0 ≤ k := by
      have : (0 : ℝ) ≤ 2 * k := hk ▸ sq_nonneg _
      exact_mod_cast (by linarith : (0 : ℝ) ≤ k)
    lift k to ℕ using hk0
    have hgk : g v = k := by
      simp only [g, hk]; push_cast
      rw [mul_div_cancel_left₀ _ two_ne_zero, Nat.floor_natCast]
    rw [zero_add, one_mul, hgk, hk]; norm_cast
  have hg_norm (v : L) : ‖(v : E)‖ ^ 2 = 2 * (g v : ℝ) := by
    simpa [zero_add, one_mul] using hg v
  have hfib (n : ℕ) : Subtype.val '' (g ⁻¹' {n}) = shell L (2 * n : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff, mem_shell]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v.2, by rw [hg_norm v, hv]⟩
    · rintro ⟨hx, hxn⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      have h2 : (2 : ℝ) * (g ⟨x, hx⟩ : ℝ) = 2 * n := by rw [← hg_norm, hxn]
      exact_mod_cast (mul_right_injective₀ (two_ne_zero : (2 : ℝ) ≠ 0) h2 :)
  let c : ℕ → ℂ := fun n ↦
    ((∑ x ∈ (finite_shell L (2 * n : ℝ)).toFinset, ⟪x, y⟫ ^ 2 : ℝ) : ℂ) -
      (((n : ℝ) / 12 * ‖y‖ ^ 2 * (representationNumber L (2 * n) : ℝ) : ℝ) : ℂ)
  have hhasSum : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ c n • Function.Periodic.qParam 1 τ ^ n) (0 : ℂ) := by
    intro τ
    have hq_term (n : ℕ) (v : g ⁻¹' {n}) :
        cexp (π * I * (‖((v : L) : E)‖ ^ 2 : ℝ) * τ) = Function.Periodic.qParam 1 τ ^ n := by
      have h1 := TauCeti.Periodic.exp_pi_mul_I_mul_eq_qParam_pow (h := 1) (z := (τ : ℂ))
        one_ne_zero (hg v.1)
      simpa [zero_add, Set.mem_singleton_iff.mp v.2] using h1
    have hinner : HasSum
        (fun n : ℕ ↦
          ((∑ x ∈ (finite_shell L (2 * n : ℝ)).toFinset, ⟪x, y⟫ ^ 2 : ℝ) : ℂ) •
            Function.Periodic.qParam 1 τ ^ n)
        (innerTheta L y τ) := by
      rw [innerTheta]
      refine ((summable_innerTheta L y τ).hasSum.tsum_fiberwise g).congr_fun fun n ↦ ?_
      have hfin_pre : (g ⁻¹' {n}).Finite :=
        (finite_shell L (2 * n : ℝ)).preimage
          (Subtype.val_injective.injOn) |>.subset fun v hv ↦ by
            rw [← hfib n]; exact ⟨v, hv, rfl⟩
      rw [tsum_congr (fun v : g ⁻¹' {n} ↦ by rw [hq_term n v]), tsum_mul_right, smul_eq_mul]
      congr 1
      have htsum_eq : (∑' v : g ⁻¹' {n}, ((⟪((v : L) : E), y⟫ ^ 2 : ℝ) : ℂ)) =
          ∑ v ∈ hfin_pre.toFinset, ((⟪(v : E), y⟫ ^ 2 : ℝ) : ℂ) := by
        have := hfin_pre.fintype
        rw [tsum_fintype, ← Finset.sum_coe_sort hfin_pre.toFinset]
        exact Finset.sum_equiv (Equiv.subtypeEquivRight fun v ↦ hfin_pre.mem_toFinset.symm)
          (fun _ ↦ by simp) (fun _ _ ↦ rfl)
      have himg : hfin_pre.toFinset.image Subtype.val = (finite_shell L (2 * n : ℝ)).toFinset := by
        ext x; simp only [Finset.mem_image, Set.Finite.mem_toFinset]; rw [← hfib n]; rfl
      rw [htsum_eq, ← himg, Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
      push_cast; rfl
    have hnorm : HasSum
        (fun n : ℕ ↦
          (((2 * n : ℝ) * (representationNumber L (2 * n) : ℝ) : ℝ) : ℂ) •
            Function.Periodic.qParam 1 τ ^ n)
        (normTheta L τ) := by
      rw [normTheta]
      refine ((summable_normTheta L τ).hasSum.tsum_fiberwise g).congr_fun fun n ↦ ?_
      rw [tsum_congr (fun v : g ⁻¹' {n} ↦ by
        rw [hq_term n v, hg_norm v.1, Set.mem_singleton_iff.mp v.2]),
        tsum_const, representationNumber_def, ← hfib n,
        Set.ncard_image_of_injective _ Subtype.val_injective, Nat.card_coe_set_eq,
        nsmul_eq_mul, smul_eq_mul]
      push_cast; ring
    have hcomb := hinner.sub (hnorm.mul_left (((‖y‖ ^ 2 / 24 : ℝ) : ℂ)))
    rw [← harmonicTheta, harmonicTheta_eq_zero L hL hU hr y τ] at hcomb
    refine hcomb.congr_fun fun n ↦ ?_
    simp only [c, smul_eq_mul]; push_cast; ring
  have hzero_analytic : AnalyticAt ℂ (cuspFunction 1 (fun _ : ℍ ↦ (0 : ℂ))) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_const]
    exact analyticAt_const
  have hcm : c m = (qExpansion 1 (fun _ : ℍ ↦ (0 : ℂ))).coeff m :=
    TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos hzero_analytic hhasSum m
  have hq0 : (qExpansion 1 (fun _ : ℍ ↦ (0 : ℂ))).coeff m = 0 :=
    (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos hzero_analytic
      (c := fun _ ↦ 0) (fun _ ↦ by simp) m).symm
  rw [hq0] at hcm
  exact Complex.ofReal_injective (sub_eq_zero.mp hcm)

/-! ### Explicit shell counts `r_L(6)` and `r_L(8)` for rootless rank-24 lattices -/

private theorem qExpansion_E₄_coeff_zero : (qExpansion 1 ModularForm.E₄).coeff 0 = 1 := by
  rw [TauCeti.ModularForm.qExpansion_E₄_eq, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_mul, map_one,
    TauCeti.constantCoeff_divisorSumSeries, mul_zero, add_zero, map_one]

private theorem qExpansion_E₄_coeff_one : (qExpansion 1 ModularForm.E₄).coeff 1 = 240 := by
  rw [TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero one_ne_zero]
  norm_num [ArithmeticFunction.sigma_apply]

private theorem qExpansion_E₄_coeff_four : (qExpansion 1 ModularForm.E₄).coeff 4 = 17520 := by
  rw [TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero (by decide)]
  have hdiv : (4 : ℕ).divisors = {1, 2, 4} := by decide
  rw [ArithmeticFunction.sigma_apply, hdiv]
  norm_num

private theorem qExpansion_E₆_coeff_zero : (qExpansion 1 ModularForm.E₆).coeff 0 = 1 := by
  rw [TauCeti.ModularForm.qExpansion_E₆_eq, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_mul, map_one,
    TauCeti.constantCoeff_divisorSumSeries, mul_zero, sub_zero, map_one]

private theorem qExpansion_E₆_coeff_one : (qExpansion 1 ModularForm.E₆).coeff 1 = -504 := by
  rw [TauCeti.ModularForm.qExpansion_E₆_eq, PowerSeries.coeff_map, map_sub,
    PowerSeries.coeff_one, ite_eq_right one_ne_zero, zero_sub,
    show (504 : PowerSeries ℤ) = PowerSeries.C 504 from rfl,
    PowerSeries.coeff_C_mul, TauCeti.coeff_divisorSumSeries]
  norm_num [ArithmeticFunction.sigma_apply]

private theorem qExpansion_E₆_coeff_four :
    (qExpansion 1 ModularForm.E₆).coeff 4 = -532728 := by
  rw [TauCeti.ModularForm.qExpansion_E₆_eq, PowerSeries.coeff_map, map_sub,
    PowerSeries.coeff_one, ite_eq_right (by decide : (4 : ℕ) ≠ 0), zero_sub,
    show (504 : PowerSeries ℤ) = PowerSeries.C 504 from rfl,
    PowerSeries.coeff_C_mul, TauCeti.coeff_divisorSumSeries]
  have hdiv : (4 : ℕ).divisors = {1, 2, 4} := by decide
  rw [ArithmeticFunction.sigma_apply, hdiv]
  norm_num

private theorem E₄_sq_qExpansion_coeff (n : ℕ) :
    (qExpansion 1 ModularForm.E₄ ^ 2).coeff n =
      ∑ k ∈ Finset.range (n + 1),
        (qExpansion 1 ModularForm.E₄).coeff k * (qExpansion 1 ModularForm.E₄).coeff (n - k) := by
  rw [sq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (qExpansion 1 ModularForm.E₄).coeff a * (qExpansion 1 ModularForm.E₄).coeff b)]

private theorem E₄_cube_qExpansion_coeff_three :
    (qExpansion 1 ModularForm.E₄ ^ 3).coeff 3 = 16954560 := by
  rw [pow_succ, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (qExpansion 1 ModularForm.E₄ ^ 2).coeff a *
        (qExpansion 1 ModularForm.E₄).coeff b)]
  simp only [E₄_sq_qExpansion_coeff, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_zero, Nat.sub_self, Nat.reduceSub, qExpansion_E₄_coeff_zero, qExpansion_E₄_coeff_one,
    TauCeti.ModularForm.E₄_qExpansion_coeff_two, TauCeti.ModularForm.E₄_qExpansion_coeff_three]
  norm_num

private theorem E₄_cube_qExpansion_coeff_four :
    (qExpansion 1 ModularForm.E₄ ^ 3).coeff 4 = 396974160 := by
  rw [pow_succ, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (qExpansion 1 ModularForm.E₄ ^ 2).coeff a *
        (qExpansion 1 ModularForm.E₄).coeff b)]
  simp only [E₄_sq_qExpansion_coeff, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_zero, Nat.sub_self, Nat.reduceSub, qExpansion_E₄_coeff_zero, qExpansion_E₄_coeff_one,
    TauCeti.ModularForm.E₄_qExpansion_coeff_two, TauCeti.ModularForm.E₄_qExpansion_coeff_three,
    qExpansion_E₄_coeff_four]
  norm_num

private theorem E₆_sq_qExpansion_coeff_four :
    (qExpansion 1 ModularForm.E₆ ^ 2).coeff 4 = 399517776 := by
  rw [sq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (qExpansion 1 ModularForm.E₆).coeff a * (qExpansion 1 ModularForm.E₆).coeff b)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_zero, Nat.sub_self, Nat.reduceSub, qExpansion_E₆_coeff_zero, qExpansion_E₆_coeff_one,
    TauCeti.ModularForm.E₆_qExpansion_coeff_two, TauCeti.ModularForm.E₆_qExpansion_coeff_three,
    qExpansion_E₆_coeff_four]
  norm_num

private theorem discriminant_qExpansion_coeff_four :
    (qExpansion 1 ModularForm.discriminant).coeff 4 = -1472 := by
  rw [TauCeti.ModularForm.qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq, PowerSeries.coeff_smul,
    map_sub, E₄_cube_qExpansion_coeff_four, E₆_sq_qExpansion_coeff_four, smul_eq_mul]
  norm_num

/-- Every rootless even unimodular lattice of rank `24` has `16773120` vectors of squared
norm `6`. -/
theorem representationNumber_six_of_rootless (hL : IsEven L) (hU : IsUnimodular L)
    (hr : Module.finrank ℝ E = 24) (hroot : representationNumber L 2 = 0) :
    representationNumber L 6 = 16773120 := by
  have h := congrArg (PowerSeries.coeff 3)
    (hL.qExpansion_thetaSeries_eq_E₄_cube_add_smul_discriminant hU hr)
  norm_num [hL.qExpansion_thetaSeries_coeff, hroot, PowerSeries.coeff_smul,
    E₄_cube_qExpansion_coeff_three, TauCeti.ModularForm.discriminant_qExpansion_coeff_three] at h
  exact_mod_cast h

/-- Every rootless even unimodular lattice of rank `24` has `398034000` vectors of squared
norm `8`. -/
theorem representationNumber_eight_of_rootless (hL : IsEven L) (hU : IsUnimodular L)
    (hr : Module.finrank ℝ E = 24) (hroot : representationNumber L 2 = 0) :
    representationNumber L 8 = 398034000 := by
  have h := congrArg (PowerSeries.coeff 4)
    (hL.qExpansion_thetaSeries_eq_E₄_cube_add_smul_discriminant hU hr)
  norm_num [hL.qExpansion_thetaSeries_coeff, hroot, PowerSeries.coeff_smul,
    E₄_cube_qExpansion_coeff_four, discriminant_qExpansion_coeff_four] at h
  exact_mod_cast h

end IsEven

end PaperLib.ZLattice

/-! ### Transfer to `TauCeti.IntegralLattice` -/

namespace PaperLib.IntegralLattice

open TauCeti TauCeti.IntegralLattice

universe u

section Rank24

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- **Venkov's 2-design identity on every shell `L_{2m}`** of a positive-definite even unimodular
integral lattice of rank `24`:
`∑_{x ∈ L_{2m}} B(x, y)² = (m / 12) r_L(2m) B(y, y)` for every `y ∈ V`. -/
theorem sum_form_sq_vectorsOfNorm_two_mul_eq (L : IntegralLattice V) (hPos : L.IsPosDef)
    (hEven : L.IsEven) (hUnim : L.IsUnimodular) (hRank : Module.finrank ℤ L = 24)
    (m : ℕ) (y : V) :
    ∑ x ∈ (hPos.finite_vectorsOfNorm (2 * m)).toFinset, (L.form (x : V) y) ^ 2 =
      ((m : ℚ) / 12) * (L.representationNumber (2 * m) : ℚ) * L.form y y := by
  classical
  have hEvenR : ZLattice.IsEven (L.realModel hPos) := (L.isEven_realModel_iff hPos).mpr hEven
  have hUnimR : ZLattice.IsUnimodular (L.realModel hPos) :=
    (L.isUnimodular_realModel_iff hPos).mpr hUnim
  have hRankR : Module.finrank ℝ (L.RealModelSpace hPos) = 24 := by
    rw [RealModelSpace.finrank_eq, hRank]
  have hvenkov := PaperLib.ZLattice.IsEven.sum_inner_sq_shell_eq_of_finrank_eq_twenty_four
    hEvenR hUnimR hRankR m (L.realModelMap hPos y)
  have hqcast : ((2 * m : ℚ) : ℝ) = (2 * m : ℝ) := by push_cast; rfl
  have hshell : ZLattice.shell (L.realModel hPos) (2 * m : ℝ) =
      (fun x : L ↦ L.realModelMap hPos (x : V)) '' L.vectorsOfNorm (2 * m) := by
    rw [← hqcast, L.shell_realModel hPos (2 * m)]
  have hinj : Function.Injective (fun x : L ↦ L.realModelMap hPos (x : V)) :=
    (L.realModelMap_injective hPos).comp Subtype.val_injective
  have hfinset : (ZLattice.finite_shell (L.realModel hPos) (2 * m : ℝ)).toFinset =
      (hPos.finite_vectorsOfNorm (2 * m)).toFinset.image
        (fun x : L ↦ L.realModelMap hPos (x : V)) := by
    ext z
    simp only [Set.Finite.mem_toFinset, Finset.mem_image]
    rw [hshell]; rfl
  rw [hfinset, Finset.sum_image (fun a _ b _ hab ↦ hinj hab)] at hvenkov
  have hrep : ZLattice.representationNumber (L.realModel hPos) (2 * m : ℝ) =
      L.representationNumber (2 * m) := by
    rw [← hqcast, L.representationNumber_realModel hPos (2 * m)]
  have hnorm_y : ‖L.realModelMap hPos y‖ ^ 2 = (L.form y y : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, L.inner_realModelMap hPos y y]
  simp_rw [L.inner_realModelMap hPos] at hvenkov
  rw [hrep, hnorm_y] at hvenkov
  have hreal :
      ((∑ x ∈ (hPos.finite_vectorsOfNorm (2 * m)).toFinset, (L.form (x : V) y) ^ 2 : ℚ) : ℝ) =
      ((((m : ℚ) / 12) * (L.representationNumber (2 * m) : ℚ) * L.form y y : ℚ) : ℝ) := by
    push_cast; linarith
  exact Rat.cast_injective hreal

/-- **Venkov's 2-design identity on the root shell** of a positive-definite even unimodular
integral lattice of rank `24`:
`∑_{x ∈ L₂} B(x, y)² = (r_L(2) / 12) B(y, y)` for every `y ∈ V`. -/
theorem sum_form_sq_vectorsOfNorm_two_eq (L : IntegralLattice V) (hPos : L.IsPosDef)
    (hEven : L.IsEven) (hUnim : L.IsUnimodular) (hRank : Module.finrank ℤ L = 24) (y : V) :
    ∑ x ∈ (hPos.finite_vectorsOfNorm 2).toFinset, (L.form (x : V) y) ^ 2 =
      ((L.representationNumber 2 : ℚ) / 12) * L.form y y := by
  have h := sum_form_sq_vectorsOfNorm_two_mul_eq L hPos hEven hUnim hRank 1 y
  norm_num at h
  linarith

private theorem representationNumber_realModel_rootless (L : IntegralLattice V) (hPos : L.IsPosDef)
    (hRootless : L.vectorsOfNorm 2 = ∅) :
    ZLattice.representationNumber (L.realModel hPos) 2 = 0 := by
  have h2 : ((2 : ℚ) : ℝ) = 2 := by norm_num
  rw [← h2, L.representationNumber_realModel hPos 2, hPos.representationNumber_eq_zero_iff]
  exact hRootless

/-- Every rootless positive-definite even unimodular integral lattice of rank `24` has `196560`
vectors of norm `4`. -/
theorem representationNumber_four_of_rootless_rank24 (L : IntegralLattice V) (hPos : L.IsPosDef)
    (hEven : L.IsEven) (hUnim : L.IsUnimodular) (hRank : Module.finrank ℤ L = 24)
    (hRootless : L.vectorsOfNorm 2 = ∅) :
    L.representationNumber 4 = 196560 := by
  have h4 : ((4 : ℚ) : ℝ) = 4 := by norm_num
  rw [← L.representationNumber_realModel hPos 4, h4]
  exact ((L.isEven_realModel_iff hPos).mpr hEven).representationNumber_four_of_rootless
    ((L.isUnimodular_realModel_iff hPos).mpr hUnim) (by rw [RealModelSpace.finrank_eq, hRank])
    (representationNumber_realModel_rootless L hPos hRootless)

/-- Every rootless positive-definite even unimodular integral lattice of rank `24` has `16773120`
vectors of norm `6`. -/
theorem representationNumber_six_of_rootless_rank24 (L : IntegralLattice V) (hPos : L.IsPosDef)
    (hEven : L.IsEven) (hUnim : L.IsUnimodular) (hRank : Module.finrank ℤ L = 24)
    (hRootless : L.vectorsOfNorm 2 = ∅) :
    L.representationNumber 6 = 16773120 := by
  have h6 : ((6 : ℚ) : ℝ) = 6 := by norm_num
  rw [← L.representationNumber_realModel hPos 6, h6]
  exact PaperLib.ZLattice.IsEven.representationNumber_six_of_rootless
    ((L.isEven_realModel_iff hPos).mpr hEven)
    ((L.isUnimodular_realModel_iff hPos).mpr hUnim) (by rw [RealModelSpace.finrank_eq, hRank])
    (representationNumber_realModel_rootless L hPos hRootless)

/-- Every rootless positive-definite even unimodular integral lattice of rank `24` has `398034000`
vectors of norm `8`. -/
theorem representationNumber_eight_of_rootless_rank24 (L : IntegralLattice V) (hPos : L.IsPosDef)
    (hEven : L.IsEven) (hUnim : L.IsUnimodular) (hRank : Module.finrank ℤ L = 24)
    (hRootless : L.vectorsOfNorm 2 = ∅) :
    L.representationNumber 8 = 398034000 := by
  have h8 : ((8 : ℚ) : ℝ) = 8 := by norm_num
  rw [← L.representationNumber_realModel hPos 8, h8]
  exact PaperLib.ZLattice.IsEven.representationNumber_eight_of_rootless
    ((L.isEven_realModel_iff hPos).mpr hEven)
    ((L.isUnimodular_realModel_iff hPos).mpr hUnim) (by rw [RealModelSpace.finrank_eq, hRank])
    (representationNumber_realModel_rootless L hPos hRootless)

end Rank24

end PaperLib.IntegralLattice
