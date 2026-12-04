/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic Weak Maass Forms, the Shadow Operator `ξ_k`, and Bruinier–Funke Duality

This module develops real-weight (covering both integral and half-integral weights `k : ℝ`)
harmonic weak Maass forms on the upper half-plane, the Bruinier–Funke antiholomorphic shadow
operator `ξ_k`, the weight-`k` hyperbolic Laplacian `Δ_k`, exact incomplete-gamma non-holomorphic
Fourier expansions, and the Bruinier–Funke duality pairing with cusp forms, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Definitions

* `PaperLib.HarmonicMaassLift.partialX`, `PaperLib.HarmonicMaassLift.partialY` — real-coordinate
  partial derivatives `∂/∂x` and `∂/∂y` on `ℍ`.
* `PaperLib.HarmonicMaassLift.wirtingerD`, `PaperLib.HarmonicMaassLift.wirtingerDbar` — Wirtinger
  differential operators `∂/∂τ` and `∂/∂τ̄`.
* `PaperLib.HarmonicMaassLift.xiOp` — Bruinier–Funke antiholomorphic shadow operator
  `ξ_k(f)(x, y) = 2 i y^k conj((∂f/∂τ̄)(x, y))` for arbitrary real weight `k : ℝ`.
* `PaperLib.HarmonicMaassLift.weightLaplacian` — weight-`k` hyperbolic Laplacian
  `Δ_k = -y² (∂_x² + ∂_y²) + i k y (∂_x + i ∂_y)` for arbitrary real weight `k : ℝ`.
* `PaperLib.HarmonicMaassLift.qExp`, `PaperLib.HarmonicMaassLift.upperIncGamma`,
  `PaperLib.HarmonicMaassLift.holoFourierMode`,
  `PaperLib.HarmonicMaassLift.nonHoloFourierMode` — upper incomplete gamma function
  `Γ(s, u) = ∫_{u}^{∞} t^(s - 1) e^(-t) dt` and holomorphic/non-holomorphic Fourier modes.
* `PaperLib.HarmonicMaassLift.harmonicMaassPoly` — finite harmonic weak Maass Fourier expansion
  splitting into holomorphic and non-holomorphic parts.
* `PaperLib.HarmonicMaassLift.IsHarmonicWeakMaassPair` — holomorphic/non-holomorphic splitting
  predicate for a weight-`k` harmonic weak Maass form on `{y > 0}`.
* `PaperLib.HarmonicMaassLift.bfPairing` — Bruinier–Funke principal-part Fourier pairing
  `∑_{n ∈ S} c⁺(n) b(-n)` with weight-`(2 - k)` cusp forms.

## Main Results

* `PaperLib.HarmonicMaassLift.weightLaplacian_eq_neg_xiOp_comp` — exact operator factorization
  `Δ_k f = -ξ_{2 - k}(ξ_k f)` for arbitrary real weight `k : ℝ` on `C²` functions.
* `PaperLib.HarmonicMaassLift.xiOp_eq_zero_of_holo` and
  `PaperLib.HarmonicMaassLift.weightLaplacian_eq_zero_of_holo` — annihilation of holomorphic
  functions by `ξ_k` and `Δ_k`.
* `PaperLib.HarmonicMaassLift.xiOp_rpow_one_sub` and
  `PaperLib.HarmonicMaassLift.weightLaplacian_rpow_one_sub` — canonical non-holomorphic harmonic
  mode `y^(1 - k)` with `ξ_k(y^(1 - k)) = 1 - k` and `Δ_k(y^(1 - k)) = 0`.
* `PaperLib.HarmonicMaassLift.hasDerivAt_upperIncGamma` — exact derivative
  `(d/du) Γ(s, u) = -u^(s - 1) e^(-u)` for all `s : ℝ` and `u > 0`.
* `PaperLib.HarmonicMaassLift.xiOp_nonHoloFourierMode` and
  `PaperLib.HarmonicMaassLift.weightLaplacian_nonHoloFourierMode` — exact Bruinier–Funke shadow
  formula `ξ_k(Γ(1 - k, 4 π |n| y) q^n) = -(4 π |n|)^(1 - k) q^(|n|)` and harmonicity
  `Δ_k = 0` for all real weights `k : ℝ` and `n < 0`.
* `PaperLib.HarmonicMaassLift.xiOp_harmonicMaassPoly` and
  `PaperLib.HarmonicMaassLift.isHarmonicWeakMaassPair_harmonicMaassPoly` — exact `ξ_k`-image and
  harmonic weak Maass splitting of finite real-weight Fourier expansions.
* `PaperLib.HarmonicMaassLift.integral_holoFourierMode_mul` and
  `PaperLib.HarmonicMaassLift.integral_holoPoly_mul_eq_bfPairing` — height-independent horizontal
  Fourier orthogonality realizing `bfPairing`.
* `PaperLib.HarmonicMaassLift.cMinus_eq_zero_of_xiOp_harmonicMaassPoly_zero`,
  `PaperLib.HarmonicMaassLift.bfPairing_eq_zero_of_xi_zero`,
  `PaperLib.HarmonicMaassLift.xi_ne_zero_of_bfPairing_ne_zero`, and
  `PaperLib.HarmonicMaassLift.bfPairing_nondegenerate` — kernel characterization, Borcherds
  obstruction, shadow non-vanishing, and non-degeneracy theorems.

## References

* J. H. Bruinier and J. Funke, *On two geometric theta lifts*, Duke Math. J. **125** (2004),
  no. 1, 45–90.
* K. Bringmann, A. Folsom, K. Ono, and L. Rolen, *Harmonic Maass Forms and Mock Modular Forms:
  Theory and Applications*, AMS Colloquium Publications **64** (2017).
* J. H. Bruinier and T. Yang, *Faltings heights of CM cycles and derivatives of L-functions*,
  Invent. Math. **177** (2009), 631–681.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
-/

open Complex MeasureTheory Filter Topology BigOperators
open scoped ComplexConjugate

namespace PaperLib.HarmonicMaassLift

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ (f t : ℂ)) (f' : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma hasDerivAt_conj_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ conj (f t)) (conj f') x :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hf

private lemma intervalIntegral_sum {ι : Type*} (S : Finset ι)
    (g : ι → ℝ → ℂ) (a b : ℝ) (hint : ∀ i ∈ S, IntervalIntegrable (g i) volume a b) :
    ∫ x in a..b, (∑ i ∈ S, g i x) = ∑ i ∈ S, ∫ x in a..b, g i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun x ↦ ∑ j ∈ insert i s, g j x) = fun x ↦ g i x + ∑ j ∈ s, g j x := by
      ext x; exact Finset.sum_insert hi
    have hs_int : IntervalIntegrable (fun x ↦ ∑ j ∈ s, g j x) volume a b := by
      have : (fun x ↦ ∑ j ∈ s, g j x) = ∑ j ∈ s, g j := by ext x; simp
      rw [this]
      exact IntervalIntegrable.sum s fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)
    rw [hfun, intervalIntegral.integral_add (hint i (Finset.mem_insert_self i s)) hs_int,
      ih fun j hj ↦ hint j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

public section

/-! ### Section 1: Real-Weight Wirtinger Operators, `ξ_k`, and Hyperbolic Laplacian `Δ_k` -/

/-- Horizontal partial derivative `(∂f/∂x)(x, y)` on `ℍ`. -/
@[expose] noncomputable def partialX (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  deriv (fun u : ℝ ↦ f u y) x

/-- Vertical partial derivative `(∂f/∂y)(x, y)` on `ℍ`. -/
@[expose] noncomputable def partialY (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  deriv (fun v : ℝ ↦ f x v) y

/-- Holomorphic Wirtinger operator `(∂f/∂τ)(x, y) = (1/2) (f_x - i f_y)`. -/
@[expose] noncomputable def wirtingerD (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (partialX f x y - Complex.I * partialY f x y)

/-- Antiholomorphic Wirtinger operator `(∂f/∂τ̄)(x, y) = (1/2) (f_x + i f_y)`. -/
@[expose] noncomputable def wirtingerDbar (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (partialX f x y + Complex.I * partialY f x y)

/-- Bruinier–Funke real-weight shadow operator
`ξ_k(f)(x, y) = 2 i y^k conj((∂f/∂τ̄)(x, y))` for arbitrary real (integral or half-integral)
weight `k : ℝ`. -/
@[expose] noncomputable def xiOp (k : ℝ) (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  2 * Complex.I * ((y ^ k : ℝ) : ℂ) * conj (wirtingerDbar f x y)

/-- Weight-`k` hyperbolic Laplacian on `ℍ`:
`Δ_k f = -y² (f_xx + f_yy) + i k y (f_x + i f_y)` for arbitrary real weight `k : ℝ`. -/
@[expose] noncomputable def weightLaplacian (k : ℝ) (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  -((y : ℂ) ^ 2) * (partialX (partialX f) x y + partialY (partialY f) x y) +
    Complex.I * (k : ℂ) * (y : ℂ) * (partialX f x y + Complex.I * partialY f x y)

/-- Explicit formula for `xiOp k f x y`. -/
theorem xiOp_apply (k : ℝ) (f : ℝ → ℝ → ℂ) (x y : ℝ) :
    xiOp k f x y = 2 * Complex.I * ((y ^ k : ℝ) : ℂ) * conj (wirtingerDbar f x y) := rfl

/-- Explicit formula for `weightLaplacian k f x y`. -/
theorem weightLaplacian_apply (k : ℝ) (f : ℝ → ℝ → ℂ) (x y : ℝ) :
    weightLaplacian k f x y =
      -((y : ℂ) ^ 2) * (partialX (partialX f) x y + partialY (partialY f) x y) +
        Complex.I * (k : ℂ) * (y : ℂ) * (partialX f x y + Complex.I * partialY f x y) := rfl

/-- `partialX` of the zero function vanishes. -/
@[simp] theorem partialX_zero (x y : ℝ) : partialX (fun _ _ ↦ 0) x y = 0 := by
  simp [partialX]

/-- `partialY` of the zero function vanishes. -/
@[simp] theorem partialY_zero (x y : ℝ) : partialY (fun _ _ ↦ 0) x y = 0 := by
  simp [partialY]

/-- `wirtingerDbar` of the zero function vanishes. -/
@[simp] theorem wirtingerDbar_zero (x y : ℝ) : wirtingerDbar (fun _ _ ↦ 0) x y = 0 := by
  simp [wirtingerDbar]

/-- `xiOp k` of the zero function vanishes. -/
@[simp] theorem xiOp_zero (k : ℝ) (x y : ℝ) : xiOp k (fun _ _ ↦ 0) x y = 0 := by
  simp [xiOp]

/-- `weightLaplacian k` of the zero function vanishes. -/
@[simp] theorem weightLaplacian_zero (k : ℝ) (x y : ℝ) :
    weightLaplacian k (fun _ _ ↦ 0) x y = 0 := by
  have hx : partialX (fun _ _ ↦ (0 : ℂ)) = fun _ _ ↦ 0 := funext₂ fun _ _ ↦ partialX_zero _ _
  have hy : partialY (fun _ _ ↦ (0 : ℂ)) = fun _ _ ↦ 0 := funext₂ fun _ _ ↦ partialY_zero _ _
  unfold weightLaplacian; rw [hx, hy]; simp

/-- Additivity of `partialX` at `(x, y)`. -/
theorem partialX_add {f g : ℝ → ℝ → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun u ↦ f u y) x) (hg : DifferentiableAt ℝ (fun u ↦ g u y) x) :
    partialX (fun u v ↦ f u v + g u v) x y = partialX f x y + partialX g x y :=
  deriv_fun_add hf hg

/-- Additivity of `partialY` at `(x, y)`. -/
theorem partialY_add {f g : ℝ → ℝ → ℂ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun v ↦ f x v) y) (hg : DifferentiableAt ℝ (fun v ↦ g x v) y) :
    partialY (fun u v ↦ f u v + g u v) x y = partialY f x y + partialY g x y :=
  deriv_fun_add hf hg

/-- Scalar linearity of `partialX`. -/
theorem partialX_const_mul (c : ℂ) (f : ℝ → ℝ → ℂ) (x y : ℝ) :
    partialX (fun u v ↦ c * f u v) x y = c * partialX f x y :=
  deriv_const_mul_field c

/-- Scalar linearity of `partialY`. -/
theorem partialY_const_mul (c : ℂ) (f : ℝ → ℝ → ℂ) (x y : ℝ) :
    partialY (fun u v ↦ c * f u v) x y = c * partialY f x y :=
  deriv_const_mul_field c

/-- Additivity of `wirtingerDbar` at `(x, y)`. -/
theorem wirtingerDbar_add {f g : ℝ → ℝ → ℂ} {x y : ℝ}
    (hfx : DifferentiableAt ℝ (fun u ↦ f u y) x) (hgx : DifferentiableAt ℝ (fun u ↦ g u y) x)
    (hfy : DifferentiableAt ℝ (fun v ↦ f x v) y) (hgy : DifferentiableAt ℝ (fun v ↦ g x v) y) :
    wirtingerDbar (fun u v ↦ f u v + g u v) x y = wirtingerDbar f x y + wirtingerDbar g x y := by
  unfold wirtingerDbar
  rw [partialX_add hfx hgx, partialY_add hfy hgy]; ring

/-- `ℂ`-linearity of `wirtingerDbar`. -/
theorem wirtingerDbar_const_mul (c : ℂ) (f : ℝ → ℝ → ℂ) (x y : ℝ) :
    wirtingerDbar (fun u v ↦ c * f u v) x y = c * wirtingerDbar f x y := by
  unfold wirtingerDbar; rw [partialX_const_mul, partialY_const_mul]; ring

/-- Additivity of `xiOp k` at `(x, y)`. -/
theorem xiOp_add (k : ℝ) {f g : ℝ → ℝ → ℂ} {x y : ℝ}
    (hfx : DifferentiableAt ℝ (fun u ↦ f u y) x) (hgx : DifferentiableAt ℝ (fun u ↦ g u y) x)
    (hfy : DifferentiableAt ℝ (fun v ↦ f x v) y) (hgy : DifferentiableAt ℝ (fun v ↦ g x v) y) :
    xiOp k (fun u v ↦ f u v + g u v) x y = xiOp k f x y + xiOp k g x y := by
  unfold xiOp; rw [wirtingerDbar_add hfx hgx hfy hgy, map_add]; ring

/-- Conjugate-linearity of the antiholomorphic shadow operator `ξ_k`:
`ξ_k(c · f) = conj(c) · ξ_k(f)`. -/
theorem xiOp_const_mul (k : ℝ) (c : ℂ) (f : ℝ → ℝ → ℂ) (x y : ℝ) :
    xiOp k (fun u v ↦ c * f u v) x y = conj c * xiOp k f x y := by
  unfold xiOp; rw [wirtingerDbar_const_mul, map_mul]; ring

/-- `ℂ`-linearity of `weightLaplacian k`. -/
theorem weightLaplacian_const_mul (k : ℝ) (c : ℂ) (f : ℝ → ℝ → ℂ) (x y : ℝ) :
    weightLaplacian k (fun u v ↦ c * f u v) x y = c * weightLaplacian k f x y := by
  unfold weightLaplacian
  have hx : partialX (fun u v ↦ c * f u v) = fun u v ↦ c * partialX f u v :=
    funext₂ fun u v ↦ partialX_const_mul c f u v
  have hy : partialY (fun u v ↦ c * f u v) = fun u v ↦ c * partialY f u v :=
    funext₂ fun u v ↦ partialY_const_mul c f u v
  rw [hx, hy, partialX_const_mul, partialY_const_mul]; ring

/-- Additivity of `weightLaplacian k` on twice-differentiable functions. -/
theorem weightLaplacian_add (k : ℝ) {f g : ℝ → ℝ → ℂ} {x y : ℝ}
    (hfx : ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ (fun t ↦ f t y) u)
    (hgx : ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ (fun t ↦ g t y) u)
    (hfy : ∀ᶠ v in 𝓝 y, DifferentiableAt ℝ (fun t ↦ f x t) v)
    (hgy : ∀ᶠ v in 𝓝 y, DifferentiableAt ℝ (fun t ↦ g x t) v)
    (hfxx : DifferentiableAt ℝ (fun u ↦ partialX f u y) x)
    (hgxx : DifferentiableAt ℝ (fun u ↦ partialX g u y) x)
    (hfyy : DifferentiableAt ℝ (fun v ↦ partialY f x v) y)
    (hgyy : DifferentiableAt ℝ (fun v ↦ partialY g x v) y) :
    weightLaplacian k (fun u v ↦ f u v + g u v) x y =
      weightLaplacian k f x y + weightLaplacian k g x y := by
  have heqx : (fun u ↦ partialX (fun a b ↦ f a b + g a b) u y) =ᶠ[𝓝 x]
      fun u ↦ partialX f u y + partialX g u y :=
    (hfx.and hgx).mono fun u ⟨h1, h2⟩ ↦ partialX_add h1 h2
  have heqy : (fun v ↦ partialY (fun a b ↦ f a b + g a b) x v) =ᶠ[𝓝 y]
      fun v ↦ partialY f x v + partialY g x v :=
    (hfy.and hgy).mono fun v ⟨h1, h2⟩ ↦ partialY_add h1 h2
  unfold weightLaplacian
  rw [partialX_add hfx.self_of_nhds hgx.self_of_nhds,
    partialY_add hfy.self_of_nhds hgy.self_of_nhds]
  change -((y : ℂ) ^ 2) * (deriv (fun u ↦ partialX (fun a b ↦ f a b + g a b) u y) x +
      deriv (fun v ↦ partialY (fun a b ↦ f a b + g a b) x v) y) + _ = _
  rw [heqx.deriv_eq, heqy.deriv_eq, deriv_fun_add hfxx hgxx, deriv_fun_add hfyy hgyy]
  unfold partialX partialY; ring

/-- Cauchy–Riemann annihilation: if `∂f/∂y = i ∂f/∂x`, then `(∂f/∂τ̄)(x, y) = 0`. -/
theorem wirtingerDbar_eq_zero_of_holo {f : ℝ → ℝ → ℂ} {x y : ℝ}
    (hcr : partialY f x y = Complex.I * partialX f x y) :
    wirtingerDbar f x y = 0 := by
  unfold wirtingerDbar
  rw [hcr, ← mul_assoc, Complex.I_mul_I]; ring

/-- Holomorphic annihilation by `ξ_k`: if `∂f/∂y = i ∂f/∂x`, then `ξ_k(f)(x, y) = 0`. -/
theorem xiOp_eq_zero_of_holo (k : ℝ) {f : ℝ → ℝ → ℂ} {x y : ℝ}
    (hcr : partialY f x y = Complex.I * partialX f x y) :
    xiOp k f x y = 0 := by
  unfold xiOp; rw [wirtingerDbar_eq_zero_of_holo hcr, map_zero, mul_zero]

/-- **Exact Operator Factorization `Δ_k = -ξ_{2 - k} ∘ ξ_k`** (Bruinier–Funke 2004 §3):
for every real weight `k : ℝ` (integral or half-integral), every `y > 0`, and any `C²` function
`f` with commuting mixed partials `f_xy = f_yx`,
`weightLaplacian k f x y = -xiOp (2 - k) (xiOp k f) x y`. -/
theorem weightLaplacian_eq_neg_xiOp_comp (k : ℝ) {f : ℝ → ℝ → ℂ} {x y : ℝ} (hy : 0 < y)
    (hfxx : HasDerivAt (fun u ↦ partialX f u y) (partialX (partialX f) x y) x)
    (hfxy : HasDerivAt (fun u ↦ partialY f u y) (partialX (partialY f) x y) x)
    (hfyx : HasDerivAt (fun v ↦ partialX f x v) (partialY (partialX f) x y) y)
    (hfyy : HasDerivAt (fun v ↦ partialY f x v) (partialY (partialY f) x y) y)
    (hmix : partialX (partialY f) x y = partialY (partialX f) x y) :
    weightLaplacian k f x y = -xiOp (2 - k) (xiOp k f) x y := by
  have hdbar_x : HasDerivAt (fun u ↦ wirtingerDbar f u y)
      ((1 / 2 : ℂ) * (partialX (partialX f) x y + Complex.I * partialX (partialY f) x y)) x :=
    (hfxx.fun_add (hfxy.const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  have hdbar_y : HasDerivAt (fun v ↦ wirtingerDbar f x v)
      ((1 / 2 : ℂ) * (partialY (partialX f) x y + Complex.I * partialY (partialY f) x y)) y :=
    (hfyx.fun_add (hfyy.const_mul Complex.I)).const_mul (1 / 2 : ℂ)
  have hconj_x := hasDerivAt_conj_comp hdbar_x
  have hconj_y := hasDerivAt_conj_comp hdbar_y
  have hxi_x : partialX (xiOp k f) x y =
      2 * Complex.I * ((y ^ k : ℝ) : ℂ) *
        conj ((1 / 2 : ℂ) * (partialX (partialX f) x y + Complex.I * partialX (partialY f) x y)) :=
    (hconj_x.const_mul (2 * Complex.I * ((y ^ k : ℝ) : ℂ))).deriv
  have hyk : HasDerivAt (fun v : ℝ ↦ ((v ^ k : ℝ) : ℂ)) (((k * y ^ (k - 1) : ℝ) : ℂ)) y :=
    hasDerivAt_ofReal_comp (Real.hasDerivAt_rpow_const (Or.inl hy.ne'))
  have hxi_y : partialY (xiOp k f) x y =
      2 * Complex.I * (((k * y ^ (k - 1) : ℝ) : ℂ) * conj (wirtingerDbar f x y) +
        ((y ^ k : ℝ) : ℂ) *
          conj ((1 / 2 : ℂ) *
            (partialY (partialX f) x y + Complex.I * partialY (partialY f) x y))) := by
    have hmul := (hyk.fun_mul hconj_y).const_mul (2 * Complex.I)
    have hfn : (fun v ↦ xiOp k f x v) =
        fun v ↦ 2 * Complex.I * (((v ^ k : ℝ) : ℂ) * conj (wirtingerDbar f x v)) := by
      ext v; unfold xiOp; ring
    change deriv (fun v ↦ xiOp k f x v) y = _
    rw [hfn, hmul.deriv]
  have hpow2 : y ^ (2 - k) * y ^ k = y ^ 2 := by
    rw [← Real.rpow_add hy]; norm_num
  have hpow1 : y ^ (2 - k) * y ^ (k - 1) = y := by
    rw [← Real.rpow_add hy]; norm_num
  have hpow2C : ((y ^ (2 - k) : ℝ) : ℂ) * ((y ^ k : ℝ) : ℂ) = (y : ℂ) ^ 2 := by
    rw [← Complex.ofReal_mul, hpow2]; push_cast; rfl
  have hpow1C : ((y ^ (2 - k) : ℝ) : ℂ) * ((y ^ (k - 1) : ℝ) : ℂ) = (y : ℂ) := by
    rw [← Complex.ofReal_mul, hpow1]
  rw [xiOp_apply (2 - k), wirtingerDbar, hxi_x, hxi_y]
  unfold wirtingerDbar weightLaplacian
  simp only [map_mul, map_add, map_neg, map_div₀, map_one, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_conj, Complex.ofReal_mul, neg_neg]
  rw [hmix, ← hpow2C, ← hpow1C]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, Complex.I_sq]; norm_num
  ring_nf
  simp only [Complex.I_sq, hI3, hI4]
  ring

/-- Harmonicity from a holomorphic shadow: if `ξ_k(f)` satisfies the Cauchy–Riemann equation at
`(x, y)` (`y > 0`) and `f` is `C²` with commuting mixed partials, then `Δ_k(f)(x, y) = 0`. -/
theorem weightLaplacian_eq_zero_of_xiOp_holo (k : ℝ) {f : ℝ → ℝ → ℂ} {x y : ℝ} (hy : 0 < y)
    (hfxx : HasDerivAt (fun u ↦ partialX f u y) (partialX (partialX f) x y) x)
    (hfxy : HasDerivAt (fun u ↦ partialY f u y) (partialX (partialY f) x y) x)
    (hfyx : HasDerivAt (fun v ↦ partialX f x v) (partialY (partialX f) x y) y)
    (hfyy : HasDerivAt (fun v ↦ partialY f x v) (partialY (partialY f) x y) y)
    (hmix : partialX (partialY f) x y = partialY (partialX f) x y)
    (hcr : partialY (xiOp k f) x y = Complex.I * partialX (xiOp k f) x y) :
    weightLaplacian k f x y = 0 := by
  rw [weightLaplacian_eq_neg_xiOp_comp k hy hfxx hfxy hfyx hfyy hmix,
    xiOp_eq_zero_of_holo (2 - k) hcr, neg_zero]

/-- Holomorphic harmonicity: every `C²` holomorphic function (`∂f/∂y = i ∂f/∂x` locally) is
annihilated by `weightLaplacian k` for every real weight `k : ℝ`. -/
theorem weightLaplacian_eq_zero_of_holo (k : ℝ) {f : ℝ → ℝ → ℂ} {x y : ℝ} (hy : 0 < y)
    (hfxx : HasDerivAt (fun u ↦ partialX f u y) (partialX (partialX f) x y) x)
    (hfxy : HasDerivAt (fun u ↦ partialY f u y) (partialX (partialY f) x y) x)
    (hfyx : HasDerivAt (fun v ↦ partialX f x v) (partialY (partialX f) x y) y)
    (hfyy : HasDerivAt (fun v ↦ partialY f x v) (partialY (partialY f) x y) y)
    (hmix : partialX (partialY f) x y = partialY (partialX f) x y)
    (hcr_x : ∀ᶠ u in 𝓝 x, partialY f u y = Complex.I * partialX f u y)
    (hcr_y : ∀ᶠ v in 𝓝 y, partialY f x v = Complex.I * partialX f x v) :
    weightLaplacian k f x y = 0 := by
  refine weightLaplacian_eq_zero_of_xiOp_holo k hy hfxx hfxy hfyx hfyy hmix ?_
  have hx0 : (fun u ↦ xiOp k f u y) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    hcr_x.mono fun u hu ↦ xiOp_eq_zero_of_holo k hu
  have hy0 : (fun v ↦ xiOp k f x v) =ᶠ[𝓝 y] fun _ ↦ 0 :=
    hcr_y.mono fun v hv ↦ xiOp_eq_zero_of_holo k hv
  change deriv (fun v ↦ xiOp k f x v) y = Complex.I * deriv (fun u ↦ xiOp k f u y) x
  rw [hx0.deriv_eq, hy0.deriv_eq]; simp

/-- Shadow of the canonical non-holomorphic constant-term mode `y^(1 - k)`:
`ξ_k(y^(1 - k)) = 1 - k` for every real weight `k : ℝ` and `y > 0`. -/
theorem xiOp_rpow_one_sub (k : ℝ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    xiOp k (fun _ v ↦ ((v ^ (1 - k) : ℝ) : ℂ)) x y = ((1 - k : ℝ) : ℂ) := by
  have hx : partialX (fun _ v ↦ ((v ^ (1 - k) : ℝ) : ℂ)) x y = 0 := deriv_const x _
  have hy_d := hasDerivAt_ofReal_comp (Real.hasDerivAt_rpow_const (p := 1 - k) (Or.inl hy.ne'))
  have hy_eq : partialY (fun _ v ↦ ((v ^ (1 - k) : ℝ) : ℂ)) x y =
      ((((1 - k) * y ^ (-k) : ℝ) : ℂ)) := by
    unfold partialY; rw [hy_d.deriv]; congr 3; ring
  have hpow : y ^ k * y ^ (-k) = 1 := by
    rw [← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero]
  have hpowC : ((y ^ k : ℝ) : ℂ) * ((y ^ (-k) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hpow, Complex.ofReal_one]
  unfold xiOp wirtingerDbar
  rw [hx, hy_eq, zero_add]
  simp only [map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination (1 - (k : ℂ)) * hpowC -
    ((y ^ k : ℝ) : ℂ) * ((1 - (k : ℂ)) * ((y ^ (-k) : ℝ) : ℂ)) * Complex.I_sq

/-- Harmonicity of `y^(1 - k)`: `Δ_k(y^(1 - k)) = 0` for every real weight `k : ℝ` and `y > 0`. -/
theorem weightLaplacian_rpow_one_sub (k : ℝ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    weightLaplacian k (fun _ v ↦ ((v ^ (1 - k) : ℝ) : ℂ)) x y = 0 := by
  have hx0 : ∀ u v : ℝ, partialX (fun _ t ↦ ((t ^ (1 - k) : ℝ) : ℂ)) u v = 0 := fun u _ ↦
    deriv_const u _
  have hy_eq : ∀ v ∈ Set.Ioi (0 : ℝ), partialY (fun _ t ↦ ((t ^ (1 - k) : ℝ) : ℂ)) x v =
      ((((1 - k) * v ^ (-k) : ℝ) : ℂ)) := fun v hv ↦ by
    have hd := hasDerivAt_ofReal_comp
      (Real.hasDerivAt_rpow_const (p := 1 - k) (Or.inl (Set.mem_Ioi.mp hv).ne'))
    unfold partialY; rw [hd.deriv]; congr 3; ring
  have hyy : partialY (partialY (fun _ t ↦ ((t ^ (1 - k) : ℝ) : ℂ))) x y =
      ((((1 - k) * (-k) * y ^ (-k - 1) : ℝ) : ℂ)) := by
    have hloc : (fun v ↦ partialY (fun _ t ↦ ((t ^ (1 - k) : ℝ) : ℂ)) x v) =ᶠ[𝓝 y]
        fun v ↦ (((1 - k) * v ^ (-k) : ℝ) : ℂ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) hy_eq
    have hd := hasDerivAt_ofReal_comp
      ((Real.hasDerivAt_rpow_const (p := -k) (Or.inl hy.ne')).const_mul (1 - k))
    change deriv (fun v ↦ partialY (fun _ t ↦ ((t ^ (1 - k) : ℝ) : ℂ)) x v) y = _
    rw [hloc.deriv_eq, hd.deriv]; push_cast; ring
  have hpow : y ^ 2 * y ^ (-k - 1) = y * y ^ (-k) := by
    have h2 : y ^ 2 = y ^ (2 : ℝ) := by norm_cast
    have h1 : y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
    rw [h2, ← Real.rpow_add hy]
    calc y ^ ((2 : ℝ) + (-k - 1)) = y ^ ((1 : ℝ) + -k) := by congr 1; ring
      _ = y ^ (1 : ℝ) * y ^ (-k) := Real.rpow_add hy 1 (-k)
      _ = y * y ^ (-k) := by rw [← h1]
  have hpowC : (y : ℂ) ^ 2 * ((y ^ (-k - 1) : ℝ) : ℂ) = (y : ℂ) * ((y ^ (-k) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, hpow, Complex.ofReal_mul]
  have hxx : partialX (partialX (fun _ t ↦ ((t ^ (1 - k) : ℝ) : ℂ))) x y = 0 := by
    change deriv (fun u ↦ partialX (fun _ t ↦ ((t ^ (1 - k) : ℝ) : ℂ)) u y) x = 0
    simp only [hx0]; exact deriv_const x 0
  unfold weightLaplacian
  rw [hxx, hx0 x y, hy_eq y hy, hyy, zero_add, zero_add]
  push_cast
  linear_combination -((1 - (k : ℂ)) * -(k : ℂ)) * hpowC +
    (k : ℂ) * (y : ℂ) * ((1 - (k : ℂ)) * ((y ^ (-k) : ℝ) : ℂ)) * Complex.I_sq

/-- At weight `k = 1`, the logarithmic mode `log y` satisfies `ξ_1(log y) = 1` and
`Δ_1(log y) = 0` for `y > 0`. -/
theorem xiOp_and_weightLaplacian_log_im (x : ℝ) {y : ℝ} (hy : 0 < y) :
    xiOp 1 (fun _ v ↦ (Real.log v : ℂ)) x y = 1 ∧
      weightLaplacian 1 (fun _ v ↦ (Real.log v : ℂ)) x y = 0 := by
  have hx0 : ∀ u v : ℝ, partialX (fun _ t ↦ (Real.log t : ℂ)) u v = 0 := fun u _ ↦ deriv_const u _
  have hy_eq : ∀ v ∈ Set.Ioi (0 : ℝ), partialY (fun _ t ↦ (Real.log t : ℂ)) x v = ((v⁻¹ : ℝ) : ℂ) :=
    fun v hv ↦ (hasDerivAt_ofReal_comp (Real.hasDerivAt_log (Set.mem_Ioi.mp hv).ne')).deriv
  have hyy : partialY (partialY (fun _ t ↦ (Real.log t : ℂ))) x y = ((-(y ^ 2)⁻¹ : ℝ) : ℂ) := by
    have hloc : (fun v ↦ partialY (fun _ t ↦ (Real.log t : ℂ)) x v) =ᶠ[𝓝 y]
        fun v ↦ ((v⁻¹ : ℝ) : ℂ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) hy_eq
    have hd := hasDerivAt_ofReal_comp (hasDerivAt_inv hy.ne')
    change deriv (fun v ↦ partialY (fun _ t ↦ (Real.log t : ℂ)) x v) y = _
    rw [hloc.deriv_eq, hd.deriv]
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  constructor
  · unfold xiOp wirtingerDbar
    rw [hx0 x y, hy_eq y hy, zero_add, Real.rpow_one]
    simp only [map_mul, map_div₀, map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    rw [Complex.ofReal_inv]
    field_simp [hyC]; linear_combination -Complex.I_sq
  · have hxx : partialX (partialX (fun _ t ↦ (Real.log t : ℂ))) x y = 0 := by
      change deriv (fun u ↦ partialX (fun _ t ↦ (Real.log t : ℂ)) u y) x = 0
      simp only [hx0]; exact deriv_const x 0
    unfold weightLaplacian
    rw [hxx, hx0 x y, hy_eq y hy, hyy, zero_add, zero_add]
    push_cast; field_simp [hyC]; linear_combination Complex.I_sq

/-! ### Section 2: Incomplete-Gamma Non-Holomorphic Fourier Expansion and Exact `ξ_k`-Action -/

/-- Upper-half-plane exponential character `q^n = exp(2 π i n (x + i y))` for real exponent `n`. -/
@[expose] noncomputable def qExp (n x y : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)))

/-- Upper incomplete gamma function `Γ(s, u) = ∫_{u}^{∞} t^(s - 1) e^(-t) dt` for real `s, u`. -/
@[expose] noncomputable def upperIncGamma (s u : ℝ) : ℝ :=
  ∫ t in Set.Ioi u, t ^ (s - 1) * Real.exp (-t)

/-- Explicit integral formula for `upperIncGamma s u`. -/
theorem upperIncGamma_eq_integral (s u : ℝ) :
    upperIncGamma s u = ∫ t in Set.Ioi u, t ^ (s - 1) * Real.exp (-t) := rfl

/-- Holomorphic Fourier mode `q^n` on `ℍ`. -/
@[expose] noncomputable def holoFourierMode (n x y : ℝ) : ℂ :=
  qExp n x y

/-- Canonical Bruinier–Funke non-holomorphic Whittaker/incomplete-gamma Fourier mode
`Γ(1 - k, 4 π |n| y) q^n` for weight `k : ℝ` and negative index `n < 0`. -/
@[expose] noncomputable def nonHoloFourierMode (k n x y : ℝ) : ℂ :=
  (upperIncGamma (1 - k) (4 * Real.pi * (-n) * y) : ℂ) * qExp n x y

/-- Finite real-weight harmonic weak Maass Fourier polynomial splitting into holomorphic and
non-holomorphic parts. -/
@[expose] noncomputable def harmonicMaassPoly (k : ℝ) (S_plus S_minus : Finset ℤ)
    (cPlus cMinus : ℤ → ℂ) (x y : ℝ) : ℂ :=
  (∑ n ∈ S_plus, cPlus n * holoFourierMode (n : ℝ) x y) +
    (∑ n ∈ S_minus, cMinus n * nonHoloFourierMode k (n : ℝ) x y)

/-- Structural predicate for a holomorphic/non-holomorphic harmonic weak Maass splitting
`f = fPlus + fMinus` of real weight `k : ℝ` on `{y > 0}`. -/
@[expose] def IsHarmonicWeakMaassPair (k : ℝ) (f fPlus fMinus : ℝ → ℝ → ℂ) : Prop :=
  (∀ x y : ℝ, 0 < y → f x y = fPlus x y + fMinus x y) ∧
    (∀ x y : ℝ, 0 < y → wirtingerDbar fPlus x y = 0) ∧
    (∀ x y : ℝ, 0 < y → weightLaplacian k f x y = 0)

/-- Integrability of `t ↦ t^(s - 1) e^(-t)` on `(u, ∞)` for every `s : ℝ` and `u > 0`. -/
theorem integrableOn_upperIncGamma_integrand (s : ℝ) {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Set.Ioi u) := by
  have hlim0 : Tendsto (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) atTop (𝓝 0) := by
    have hdiv := (isLittleO_rpow_exp_atTop (s - 1)).tendsto_div_nhds_zero
    exact hdiv.congr fun t ↦ by rw [div_eq_mul_inv, ← Real.exp_neg]
  have hlim : Tendsto (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(1 / 2 : ℝ) * t)) atTop (𝓝 0) := by
    have h1 := hlim0.comp (tendsto_id.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
    have h2 : Tendsto (fun t : ℝ ↦ ((1 / 2 : ℝ) ^ (s - 1))⁻¹ *
        ((1 / 2 * t) ^ (s - 1) * Real.exp (-(1 / 2 * t)))) atTop (𝓝 0) := by
      simpa using h1.const_mul (((1 / 2 : ℝ) ^ (s - 1))⁻¹)
    refine h2.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    have ht0 : 0 ≤ t := by linarith
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hpow_ne : (1 / 2 : ℝ) ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hhalf _).ne'
    dsimp only
    rw [Real.mul_rpow hhalf.le ht0, ← mul_assoc, inv_mul_cancel_left₀ hpow_ne]
    ring_nf
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  set R0 : ℝ := max u R
  have hcont_on : ContinuousOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(1 / 2 : ℝ) * t))
      (Set.Icc u R0) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hu ht.1
    exact ((Real.continuousAt_rpow_const t (s - 1) (Or.inl htpos.ne')).mul
      (by fun_prop)).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_on
  set C : ℝ := max (max M 1) 0
  have hC_ge_M : M ≤ C := le_trans (le_max_left M 1) (le_max_left _ 0)
  have hC_ge_1 : 1 ≤ C := le_trans (le_max_right M 1) (le_max_left _ 0)
  have hexp : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(1 / 2 : ℝ) * t)) (Set.Ioi u) :=
    (integrableOn_exp_mul_Ioi (show -(1 / 2 : ℝ) < 0 by norm_num) u).const_mul C
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t))
      (volume.restrict (Set.Ioi u)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    have htpos : 0 < t := lt_trans hu ht
    exact ((Real.continuousAt_rpow_const t (s - 1) (Or.inl htpos.ne')).mul
      (by fun_prop)).continuousWithinAt
  refine hexp.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  have hexp_split : Real.exp (-t) = Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hbound : ‖t ^ (s - 1) * Real.exp (-(1 / 2 : ℝ) * t)‖ ≤ C := by
    by_cases hle : t ≤ R0
    · exact le_trans (hM t ⟨ht.le, hle⟩) hC_ge_M
    · have htR : R ≤ t := le_trans (le_max_right u R) (le_of_not_ge hle)
      have hdist := hR t htR
      rw [Real.dist_eq, sub_zero] at hdist
      exact le_trans (by simpa [Real.norm_eq_abs] using hdist.le) hC_ge_1
  rw [hexp_split, ← mul_assoc, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le

/-- **Exact Derivative of the Upper Incomplete Gamma Function**:
`(d/du) Γ(s, u) = -u^(s - 1) e^(-u)` for every real `s : ℝ` and `u > 0`. -/
theorem hasDerivAt_upperIncGamma (s : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (upperIncGamma s) (-(u ^ (s - 1) * Real.exp (-u))) u := by
  set a : ℝ := u / 2
  have ha : 0 < a := half_pos hu
  have hau : a < u := half_lt_self hu
  have hint_a : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Set.Ioi a) :=
    integrableOn_upperIncGamma_integrand s ha
  have hloc : upperIncGamma s =ᶠ[𝓝 u]
      fun v : ℝ ↦ upperIncGamma s a - ∫ t in a..v, t ^ (s - 1) * Real.exp (-t) := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds hau) fun v hv ↦ ?_
    have hav : a ≤ v := hv.le
    have hsplit : Set.Ioi a = Set.Ioc a v ∪ Set.Ioi v := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun h ↦ if htv : t ≤ v then Or.inl ⟨h, htv⟩ else Or.inr (lt_of_not_ge htv),
        fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ lt_of_le_of_lt hav h2)⟩
    have hdisj : Disjoint (Set.Ioc a v) (Set.Ioi v) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt.mpr h1.2 h2
    have hIoc : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Set.Ioc a v) :=
      hint_a.mono_set (fun t ht ↦ ht.1)
    have hIoi : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (Set.Ioi v) :=
      hint_a.mono_set (fun t ht ↦ lt_of_le_of_lt hav ht)
    have hadd : upperIncGamma s a =
        (∫ t in a..v, t ^ (s - 1) * Real.exp (-t)) + upperIncGamma s v := by
      unfold upperIncGamma
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hIoc hIoi,
        intervalIntegral.integral_of_le hav]
    linarith
  have hcont_open : ∀ t ∈ Set.Ioi (0 : ℝ),
      ContinuousAt (fun r : ℝ ↦ r ^ (s - 1) * Real.exp (-r)) t := fun t ht ↦
    (Real.continuousAt_rpow_const t (s - 1) (Or.inl (Set.mem_Ioi.mp ht).ne')).mul (by fun_prop)
  have hint_ivl : IntervalIntegrable (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) volume a u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hau.le).mpr (hint_a.mono_set fun t ht ↦ ht.1)
  have hd_ivl := intervalIntegral.integral_hasDerivAt_right hint_ivl
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hcont_open u hu) (hcont_open u hu)
  have hd : HasDerivAt (fun v : ℝ ↦ upperIncGamma s a - ∫ t in a..v, t ^ (s - 1) * Real.exp (-t))
      (-(u ^ (s - 1) * Real.exp (-u))) u := by
    simpa using (hasDerivAt_const u (upperIncGamma s a)).fun_sub hd_ivl
  exact hd.congr_of_eventuallyEq hloc

/-- Positivity of `upperIncGamma s u` for all `s : ℝ` and `u > 0`. -/
theorem upperIncGamma_pos (s : ℝ) {u : ℝ} (hu : 0 < u) : 0 < upperIncGamma s u := by
  have hint := integrableOn_upperIncGamma_integrand s hu
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi u)]
      (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      (mul_pos (Real.rpow_pos_of_pos (lt_trans hu ht) _) (Real.exp_pos _)).le
  rw [upperIncGamma, setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsupp : Function.support (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) ∩ Set.Ioi u =
      Set.Ioi u := by
    ext t; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi, and_iff_right_iff_imp]
    intro ht
    exact (mul_pos (Real.rpow_pos_of_pos (lt_trans hu ht) _) (Real.exp_pos _)).ne'
  rw [hsupp, Real.volume_Ioi]; exact ENNReal.zero_lt_top

/-- Exact horizontal `HasDerivAt` of `qExp n`. -/
theorem hasDerivAt_qExp_x (n x y : ℝ) :
    HasDerivAt (fun u : ℝ ↦ qExp n u y) (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * qExp n x y)
      x := by
  have harg : HasDerivAt
      (fun u : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((u : ℂ) + Complex.I * (y : ℂ)))
      (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) x := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + Complex.I * (y : ℂ)) 1 x := by
      simpa using Complex.ofRealCLM.hasDerivAt.add_const (Complex.I * (y : ℂ))
    simpa using h1.const_mul (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))
  simpa [qExp, mul_comm] using harg.cexp

/-- Exact vertical `HasDerivAt` of `qExp n`. -/
theorem hasDerivAt_qExp_y (n x y : ℝ) :
    HasDerivAt (fun v : ℝ ↦ qExp n x v) (-2 * (Real.pi : ℂ) * (n : ℂ) * qExp n x y) y := by
  have harg : HasDerivAt
      (fun v : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((x : ℂ) + Complex.I * (v : ℂ)))
      (-2 * (Real.pi : ℂ) * (n : ℂ)) y := by
    have h1 : HasDerivAt (fun v : ℝ ↦ (x : ℂ) + Complex.I * (v : ℂ)) Complex.I y := by
      simpa using (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).const_add (x : ℂ)
    have h2 := h1.const_mul (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ))
    convert h2 using 1
    linear_combination -2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I_sq
  simpa [qExp, mul_comm] using harg.cexp

/-- Cauchy–Riemann equation for `holoFourierMode n`: `∂/∂y (q^n) = i ∂/∂x (q^n)`. -/
theorem partialY_holoFourierMode (n x y : ℝ) :
    partialY (holoFourierMode n) x y = Complex.I * partialX (holoFourierMode n) x y := by
  unfold partialY partialX holoFourierMode
  rw [(hasDerivAt_qExp_x n x y).deriv, (hasDerivAt_qExp_y n x y).deriv]
  linear_combination -2 * (Real.pi : ℂ) * (n : ℂ) * qExp n x y * Complex.I_sq

/-- Annihilation of holomorphic Fourier modes by `wirtingerDbar`, `xiOp k`, and
`weightLaplacian k`. -/
theorem holoFourierMode_harmonic (k n x : ℝ) {y : ℝ} (hy : 0 < y) :
    wirtingerDbar (holoFourierMode n) x y = 0 ∧
      xiOp k (holoFourierMode n) x y = 0 ∧
      weightLaplacian k (holoFourierMode n) x y = 0 := by
  have hcr : ∀ u v : ℝ, partialY (holoFourierMode n) u v =
      Complex.I * partialX (holoFourierMode n) u v := fun u v ↦ partialY_holoFourierMode n u v
  refine ⟨wirtingerDbar_eq_zero_of_holo (hcr x y), xiOp_eq_zero_of_holo k (hcr x y), ?_⟩
  have hpx : partialX (holoFourierMode n) =
      fun u v ↦ 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * qExp n u v :=
    funext₂ fun u v ↦ (hasDerivAt_qExp_x n u v).deriv
  have hpy : partialY (holoFourierMode n) =
      fun u v ↦ -2 * (Real.pi : ℂ) * (n : ℂ) * qExp n u v :=
    funext₂ fun u v ↦ (hasDerivAt_qExp_y n u v).deriv
  have hxx : partialX (partialX (holoFourierMode n)) x y =
      (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * qExp n x y) := by
    rw [hpx]; exact ((hasDerivAt_qExp_x n x y).const_mul _).deriv
  have hyy : partialY (partialY (holoFourierMode n)) x y =
      (-2 * (Real.pi : ℂ) * (n : ℂ)) * (-2 * (Real.pi : ℂ) * (n : ℂ) * qExp n x y) := by
    rw [hpy]; exact ((hasDerivAt_qExp_y n x y).const_mul _).deriv
  unfold weightLaplacian
  rw [hxx, hyy, hpx, hpy]
  have _ := hy
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination
    -4 * (Real.pi : ℂ) ^ 2 * (n : ℂ) ^ 2 * (y : ℂ) ^ 2 * qExp n x y * hI2
    + 2 * (Real.pi : ℂ) * (k : ℂ) * (y : ℂ) * (n : ℂ) * qExp n x y * hI2
    - 2 * (Real.pi : ℂ) * (k : ℂ) * (y : ℂ) * (n : ℂ) * qExp n x y * hI2

/-- Exact conjugation law for `qExp`: `conj (qExp n x y) * exp(-4 π (-n) y) = qExp (-n) x y`. -/
theorem conj_qExp_mul_exp (n x y : ℝ) :
    conj (qExp n x y) * Complex.exp (-(4 * (Real.pi : ℂ) * (-n : ℂ) * (y : ℂ))) =
      qExp (-n) x y := by
  unfold qExp
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_add, map_ofNat, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  linear_combination 4 * (Real.pi : ℂ) * (n : ℂ) * (y : ℂ) * Complex.I_sq

private lemma hasDerivAt_upperIncGamma_scale (k : ℝ) {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun v : ℝ ↦ (upperIncGamma (1 - k) (a * v) : ℂ))
      (((-(a * ((a * y) ^ (-k) * Real.exp (-(a * y)))) : ℝ) : ℂ)) y := by
  have h1 : HasDerivAt (fun v : ℝ ↦ a * v) a y := by
    simpa using (hasDerivAt_id y).const_mul a
  have h2 : HasDerivAt (fun v : ℝ ↦ upperIncGamma (1 - k) (a * v))
      (-((a * y) ^ (1 - k - 1) * Real.exp (-(a * y))) * a) y :=
    (hasDerivAt_upperIncGamma (1 - k) (mul_pos ha hy)).comp y h1
  have h3 : HasDerivAt (fun v : ℝ ↦ upperIncGamma (1 - k) (a * v))
      (-(a * ((a * y) ^ (-k) * Real.exp (-(a * y))))) y := by
    convert h2 using 1
    rw [show (1 - k : ℝ) - 1 = -k by ring]; ring
  exact hasDerivAt_ofReal_comp h3

/-- **Exact Bruinier–Funke `ξ_k` Action on Incomplete-Gamma Fourier Modes** (Bruinier–Funke 2004
Lemma 3.1): for every real weight `k : ℝ` (half-integral or integral), `n < 0`, and `y > 0`,
`ξ_k(Γ(1 - k, 4 π |n| y) q^n) = -(4 π |n|)^(1 - k) q^(|n|)`. -/
theorem xiOp_nonHoloFourierMode (k : ℝ) {n : ℝ} (hn : n < 0) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    xiOp k (nonHoloFourierMode k n) x y =
      -(((4 * Real.pi * (-n)) ^ (1 - k) : ℝ) : ℂ) * holoFourierMode (-n) x y := by
  set a : ℝ := 4 * Real.pi * (-n)
  have ha : 0 < a := mul_pos (mul_pos (by norm_num) Real.pi_pos) (neg_pos.mpr hn)
  have hpx : partialX (nonHoloFourierMode k n) x y =
      (upperIncGamma (1 - k) (a * y) : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * qExp n x y) := by
    change deriv (fun u : ℝ ↦ (upperIncGamma (1 - k) (a * y) : ℂ) * qExp n u y) x = _
    exact ((hasDerivAt_qExp_x n x y).const_mul _).deriv
  have hgam_d := hasDerivAt_upperIncGamma_scale k ha hy
  have hpy : partialY (nonHoloFourierMode k n) x y =
      (((-(a * ((a * y) ^ (-k) * Real.exp (-(a * y)))) : ℝ) : ℂ)) * qExp n x y +
        (upperIncGamma (1 - k) (a * y) : ℂ) * (-2 * (Real.pi : ℂ) * (n : ℂ) * qExp n x y) := by
    change deriv (fun v : ℝ ↦ (upperIncGamma (1 - k) (a * v) : ℂ) * qExp n x v) y = _
    exact (hgam_d.fun_mul (hasDerivAt_qExp_y n x y)).deriv
  have hdbar : wirtingerDbar (nonHoloFourierMode k n) x y =
      (1 / 2 : ℂ) * Complex.I *
        (((-(a * ((a * y) ^ (-k) * Real.exp (-(a * y)))) : ℝ) : ℂ)) * qExp n x y := by
    unfold wirtingerDbar
    rw [hpx, hpy]; ring
  have hpow : y ^ k * (a * (a * y) ^ (-k)) = a ^ (1 - k) := by
    rw [Real.mul_rpow ha.le hy.le]
    have h1 : y ^ k * y ^ (-k) = 1 := by rw [← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero]
    have h2 : a * a ^ (-k) = a ^ (1 - k) := by
      calc a * a ^ (-k) = a ^ (1 : ℝ) * a ^ (-k) := by rw [Real.rpow_one]
        _ = a ^ ((1 : ℝ) + -k) := (Real.rpow_add ha 1 (-k)).symm
        _ = a ^ (1 - k) := by rw [sub_eq_add_neg]
    calc y ^ k * (a * (a ^ (-k) * y ^ (-k)))
        = (y ^ k * y ^ (-k)) * (a * a ^ (-k)) := by ring
      _ = a ^ (1 - k) := by rw [h1, one_mul, h2]
  have hpowC : ((y ^ k : ℝ) : ℂ) * ((a * (a * y) ^ (-k) : ℝ) : ℂ) = ((a ^ (1 - k) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hpow]
  have hexpC : ((Real.exp (-(a * y)) : ℝ) : ℂ) =
      Complex.exp (-(4 * (Real.pi : ℂ) * (-n : ℂ) * (y : ℂ))) := by
    rw [Complex.ofReal_exp]; congr 1; dsimp [a]; push_cast; ring
  have hfactor : (((-(a * ((a * y) ^ (-k) * Real.exp (-(a * y)))) : ℝ) : ℂ)) =
      -(((a * (a * y) ^ (-k) : ℝ) : ℂ) *
        Complex.exp (-(4 * (Real.pi : ℂ) * (-n : ℂ) * (y : ℂ)))) := by
    rw [← hexpC, ← Complex.ofReal_mul, ← Complex.ofReal_neg]; congr 1; ring
  unfold xiOp holoFourierMode
  rw [hdbar]
  simp only [map_mul, map_div₀, map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  rw [hfactor]
  have hmul :
      2 * Complex.I * ((y ^ k : ℝ) : ℂ) *
        (1 / 2 * -Complex.I *
          -(((a * (a * y) ^ (-k) : ℝ) : ℂ) *
            Complex.exp (-(4 * (Real.pi : ℂ) * (-n : ℂ) * (y : ℂ)))) *
          conj (qExp n x y)) =
      -(((y ^ k : ℝ) : ℂ) * ((a * (a * y) ^ (-k) : ℝ) : ℂ)) *
        (conj (qExp n x y) * Complex.exp (-(4 * (Real.pi : ℂ) * (-n : ℂ) * (y : ℂ)))) := by
    linear_combination
      ((y ^ k : ℝ) : ℂ) * ((a * (a * y) ^ (-k) : ℝ) : ℂ) *
        Complex.exp (-(4 * (Real.pi : ℂ) * (-n : ℂ) * (y : ℂ))) * conj (qExp n x y) *
        Complex.I_sq
  rw [hmul, hpowC, conj_qExp_mul_exp]

private lemma differentiableAt_nonHoloFourierMode_x (k n x y : ℝ) :
    DifferentiableAt ℝ (fun u ↦ nonHoloFourierMode k n u y) x :=
  ((hasDerivAt_qExp_x n x y).const_mul _).differentiableAt

private lemma differentiableAt_nonHoloFourierMode_y (k : ℝ) {n : ℝ} (hn : n < 0) (x : ℝ) {y : ℝ}
    (hy : 0 < y) :
    DifferentiableAt ℝ (fun v ↦ nonHoloFourierMode k n x v) y := by
  set a : ℝ := 4 * Real.pi * (-n)
  have ha : 0 < a := mul_pos (mul_pos (by norm_num) Real.pi_pos) (neg_pos.mpr hn)
  exact (hasDerivAt_upperIncGamma_scale k ha hy).differentiableAt.mul
    (hasDerivAt_qExp_y n x y).differentiableAt

private lemma differentiableAt_partialX_nonHoloFourierMode (k n x y : ℝ) :
    DifferentiableAt ℝ (fun u ↦ partialX (nonHoloFourierMode k n) u y) x := by
  have heq : (fun u ↦ partialX (nonHoloFourierMode k n) u y) =
      fun u ↦ (upperIncGamma (1 - k) (4 * Real.pi * (-n) * y) : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * qExp n u y) :=
    funext fun u ↦ ((hasDerivAt_qExp_x n u y).const_mul _).deriv
  rw [heq]
  exact (((hasDerivAt_qExp_x n x y).const_mul _).const_mul _).differentiableAt

private lemma differentiableAt_partialY_nonHoloFourierMode (k : ℝ) {n : ℝ} (hn : n < 0) (x : ℝ)
    {y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℝ (fun v ↦ partialY (nonHoloFourierMode k n) x v) y := by
  set a : ℝ := 4 * Real.pi * (-n)
  have ha : 0 < a := mul_pos (mul_pos (by norm_num) Real.pi_pos) (neg_pos.mpr hn)
  have hloc : (fun v ↦ partialY (nonHoloFourierMode k n) x v) =ᶠ[𝓝 y]
      fun v ↦ (((-(a * ((a * v) ^ (-k) * Real.exp (-(a * v)))) : ℝ) : ℂ)) * qExp n x v +
        (upperIncGamma (1 - k) (a * v) : ℂ) * (-2 * (Real.pi : ℂ) * (n : ℂ) * qExp n x v) := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds hy) fun v hv ↦ ?_
    exact ((hasDerivAt_upperIncGamma_scale k ha hv).fun_mul (hasDerivAt_qExp_y n x v)).deriv
  have hcoef : DifferentiableAt ℝ
      (fun v : ℝ ↦ (((-(a * ((a * v) ^ (-k) * Real.exp (-(a * v)))) : ℝ) : ℂ))) y := by
    have hr1 : DifferentiableAt ℝ (fun v : ℝ ↦ (a * v) ^ (-k)) y := by
      have hlin : HasDerivAt (fun v : ℝ ↦ a * v) a y := by
        simpa using (hasDerivAt_id y).const_mul a
      exact ((Real.hasDerivAt_rpow_const (p := -k) (Or.inl (mul_pos ha hy).ne')).comp y
        hlin).differentiableAt
    exact Complex.ofRealCLM.differentiableAt.comp y (((hr1.mul (by fun_prop)).const_mul a).neg)
  exact ((hcoef.mul (hasDerivAt_qExp_y n x y).differentiableAt).add
    ((hasDerivAt_upperIncGamma_scale k ha hy).differentiableAt.mul
      ((hasDerivAt_qExp_y n x y).const_mul _).differentiableAt)).congr_of_eventuallyEq hloc

/-- **Harmonicity of Incomplete-Gamma Fourier Modes**: for every real weight `k : ℝ`
(half-integral or integral), `n < 0`, and `y > 0`, `Δ_k(Γ(1 - k, 4 π |n| y) q^n) = 0`. -/
theorem weightLaplacian_nonHoloFourierMode (k : ℝ) {n : ℝ} (hn : n < 0) (x : ℝ) {y : ℝ}
    (hy : 0 < y) :
    weightLaplacian k (nonHoloFourierMode k n) x y = 0 := by
  set a : ℝ := 4 * Real.pi * (-n)
  have ha : 0 < a := mul_pos (mul_pos (by norm_num) Real.pi_pos) (neg_pos.mpr hn)
  have hpx_eq : ∀ u v : ℝ,
      partialX (nonHoloFourierMode k n) u v =
        (upperIncGamma (1 - k) (a * v) : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * qExp n u v) := fun u v ↦
    ((hasDerivAt_qExp_x n u v).const_mul _).deriv
  have hpy_eq : ∀ u v : ℝ, 0 < v →
      partialY (nonHoloFourierMode k n) u v =
        (((-(a * ((a * v) ^ (-k) * Real.exp (-(a * v)))) : ℝ) : ℂ)) * qExp n u v +
          (upperIncGamma (1 - k) (a * v) : ℂ) * (-2 * (Real.pi : ℂ) * (n : ℂ) * qExp n u v) :=
    fun u v hv ↦
      ((hasDerivAt_upperIncGamma_scale k ha hv).fun_mul (hasDerivAt_qExp_y n u v)).deriv
  have hfxy_d : HasDerivAt (fun u ↦ partialY (nonHoloFourierMode k n) u y)
      ((((-(a * ((a * y) ^ (-k) * Real.exp (-(a * y)))) : ℝ) : ℂ)) *
          (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * qExp n x y) +
        (upperIncGamma (1 - k) (a * y) : ℂ) *
          ((-2 * (Real.pi : ℂ) * (n : ℂ)) *
            (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * qExp n x y))) x := by
    rw [show (fun u ↦ partialY (nonHoloFourierMode k n) u y) =
      fun u ↦ (((-(a * ((a * y) ^ (-k) * Real.exp (-(a * y)))) : ℝ) : ℂ)) * qExp n u y +
        (upperIncGamma (1 - k) (a * y) : ℂ) * (-2 * (Real.pi : ℂ) * (n : ℂ) * qExp n u y) from
      funext fun u ↦ hpy_eq u y hy]
    exact ((hasDerivAt_qExp_x n x y).const_mul _).fun_add
      (((hasDerivAt_qExp_x n x y).const_mul _).const_mul _)
  have hfyx_d : HasDerivAt (fun v ↦ partialX (nonHoloFourierMode k n) x v)
      ((((-(a * ((a * y) ^ (-k) * Real.exp (-(a * y)))) : ℝ) : ℂ)) *
          (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * qExp n x y) +
        (upperIncGamma (1 - k) (a * y) : ℂ) *
          ((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
            (-2 * (Real.pi : ℂ) * (n : ℂ) * qExp n x y))) y := by
    rw [show (fun v ↦ partialX (nonHoloFourierMode k n) x v) =
      fun v ↦ (upperIncGamma (1 - k) (a * v) : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * qExp n x v) from
      funext fun v ↦ hpx_eq x v]
    exact (hasDerivAt_upperIncGamma_scale k ha hy).fun_mul ((hasDerivAt_qExp_y n x y).const_mul _)
  have hmix : partialX (partialY (nonHoloFourierMode k n)) x y =
      partialY (partialX (nonHoloFourierMode k n)) x y := by
    change deriv (fun u ↦ partialY (nonHoloFourierMode k n) u y) x =
      deriv (fun v ↦ partialX (nonHoloFourierMode k n) x v) y
    rw [hfxy_d.deriv, hfyx_d.deriv]; ring
  have hcr_xi : partialY (xiOp k (nonHoloFourierMode k n)) x y =
      Complex.I * partialX (xiOp k (nonHoloFourierMode k n)) x y := by
    have hx_loc : (fun u ↦ xiOp k (nonHoloFourierMode k n) u y) =
        fun u ↦ -(((a ^ (1 - k) : ℝ) : ℂ)) * holoFourierMode (-n) u y :=
      funext fun u ↦ xiOp_nonHoloFourierMode k hn u hy
    have hy_loc : (fun v ↦ xiOp k (nonHoloFourierMode k n) x v) =ᶠ[𝓝 y]
        fun v ↦ -(((a ^ (1 - k) : ℝ) : ℂ)) * holoFourierMode (-n) x v :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) fun v hv ↦ xiOp_nonHoloFourierMode k hn x hv
    change deriv (fun v ↦ xiOp k (nonHoloFourierMode k n) x v) y =
      Complex.I * deriv (fun u ↦ xiOp k (nonHoloFourierMode k n) u y) x
    rw [hx_loc, hy_loc.deriv_eq, deriv_const_mul_field, deriv_const_mul_field]
    have hcr := partialY_holoFourierMode (-n) x y
    unfold partialX partialY at hcr
    rw [hcr]; ring
  exact weightLaplacian_eq_zero_of_xiOp_holo k hy
    (differentiableAt_partialX_nonHoloFourierMode k n x y).hasDerivAt
    hfxy_d.differentiableAt.hasDerivAt
    hfyx_d.differentiableAt.hasDerivAt
    (differentiableAt_partialY_nonHoloFourierMode k hn x hy).hasDerivAt
    hmix hcr_xi

private lemma weightLaplacian_finset_sum_zero {ι : Type*} (k : ℝ) (S : Finset ι)
    (g : ι → ℝ → ℝ → ℂ) {x y : ℝ}
    (hx : ∀ i ∈ S, ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ (fun t ↦ g i t y) u)
    (hy : ∀ i ∈ S, ∀ᶠ v in 𝓝 y, DifferentiableAt ℝ (fun t ↦ g i x t) v)
    (hxx : ∀ i ∈ S, DifferentiableAt ℝ (fun u ↦ partialX (g i) u y) x)
    (hyy : ∀ i ∈ S, DifferentiableAt ℝ (fun v ↦ partialY (g i) x v) y)
    (hlap : ∀ i ∈ S, weightLaplacian k (g i) x y = 0) :
    weightLaplacian k (fun u v ↦ ∑ i ∈ S, g i u v) x y = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfn : (fun u v ↦ ∑ i ∈ insert a s, g i u v) =
        fun u v ↦ g a u v + ∑ i ∈ s, g i u v := by
      ext u v; exact Finset.sum_insert ha
    have hx_s : ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ (fun t ↦ ∑ i ∈ s, g i t y) u := by
      have hall : ∀ᶠ u in 𝓝 x, ∀ i ∈ s, DifferentiableAt ℝ (fun t ↦ g i t y) u :=
        (Filter.eventually_all_finset s).mpr fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
      exact hall.mono fun u hu ↦ DifferentiableAt.fun_sum hu
    have hy_s : ∀ᶠ v in 𝓝 y, DifferentiableAt ℝ (fun t ↦ ∑ i ∈ s, g i x t) v := by
      have hall : ∀ᶠ v in 𝓝 y, ∀ i ∈ s, DifferentiableAt ℝ (fun t ↦ g i x t) v :=
        (Filter.eventually_all_finset s).mpr fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)
      exact hall.mono fun v hv ↦ DifferentiableAt.fun_sum hv
    have hxx_s : DifferentiableAt ℝ
        (fun u ↦ partialX (fun a' b' ↦ ∑ i ∈ s, g i a' b') u y) x := by
      have hall : ∀ᶠ u in 𝓝 x, ∀ i ∈ s, DifferentiableAt ℝ (fun t ↦ g i t y) u :=
        (Filter.eventually_all_finset s).mpr fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
      have hloc : (fun u ↦ partialX (fun a' b' ↦ ∑ i ∈ s, g i a' b') u y) =ᶠ[𝓝 x]
          fun u ↦ ∑ i ∈ s, partialX (g i) u y :=
        hall.mono fun u hu ↦ deriv_fun_sum hu
      exact (DifferentiableAt.fun_sum fun i hi ↦
        hxx i (Finset.mem_insert_of_mem hi)).congr_of_eventuallyEq hloc
    have hyy_s : DifferentiableAt ℝ
        (fun v ↦ partialY (fun a' b' ↦ ∑ i ∈ s, g i a' b') x v) y := by
      have hall : ∀ᶠ v in 𝓝 y, ∀ i ∈ s, DifferentiableAt ℝ (fun t ↦ g i x t) v :=
        (Filter.eventually_all_finset s).mpr fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)
      have hloc : (fun v ↦ partialY (fun a' b' ↦ ∑ i ∈ s, g i a' b') x v) =ᶠ[𝓝 y]
          fun v ↦ ∑ i ∈ s, partialY (g i) x v :=
        hall.mono fun v hv ↦ deriv_fun_sum hv
      exact (DifferentiableAt.fun_sum fun i hi ↦
        hyy i (Finset.mem_insert_of_mem hi)).congr_of_eventuallyEq hloc
    rw [hfn, weightLaplacian_add k (hx a (Finset.mem_insert_self a s)) hx_s
        (hy a (Finset.mem_insert_self a s)) hy_s
        (hxx a (Finset.mem_insert_self a s)) hxx_s
        (hyy a (Finset.mem_insert_self a s)) hyy_s,
      hlap a (Finset.mem_insert_self a s),
      ih (fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hy i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hxx i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hyy i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hlap i (Finset.mem_insert_of_mem hi)),
      add_zero]

/-- **Exact `ξ_k` Image of a Finite Real-Weight Harmonic Weak Maass Expansion**: `ξ_k`
annihilates the entire holomorphic part `S_plus` and maps the non-holomorphic part `S_minus`
(with negative indices) to the conjugate-linear holomorphic cusp polynomial. -/
theorem xiOp_harmonicMaassPoly (k : ℝ) (S_plus S_minus : Finset ℤ)
    (hneg : ∀ n ∈ S_minus, n < 0) (cPlus cMinus : ℤ → ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    xiOp k (harmonicMaassPoly k S_plus S_minus cPlus cMinus) x y =
      ∑ n ∈ S_minus,
        -conj (cMinus n) * (((4 * Real.pi * (-(n : ℝ))) ^ (1 - k) : ℝ) : ℂ) *
          holoFourierMode (-(n : ℝ)) x y := by
  have hplus_x : ∀ (S : Finset ℤ),
      DifferentiableAt ℝ (fun t ↦ ∑ n ∈ S, cPlus n * holoFourierMode (n : ℝ) t y) x := fun S ↦
    DifferentiableAt.fun_sum fun n _ ↦
      ((hasDerivAt_qExp_x (n : ℝ) x y).const_mul _).differentiableAt
  have hplus_y : ∀ (S : Finset ℤ),
      DifferentiableAt ℝ (fun t ↦ ∑ n ∈ S, cPlus n * holoFourierMode (n : ℝ) x t) y := fun S ↦
    DifferentiableAt.fun_sum fun n _ ↦
      ((hasDerivAt_qExp_y (n : ℝ) x y).const_mul _).differentiableAt
  have hminus_x : ∀ (S : Finset ℤ),
      DifferentiableAt ℝ (fun t ↦ ∑ n ∈ S, cMinus n * nonHoloFourierMode k (n : ℝ) t y) x :=
    fun S ↦ DifferentiableAt.fun_sum fun n _ ↦
      (differentiableAt_nonHoloFourierMode_x k (n : ℝ) x y).const_mul _
  have hminus_y : ∀ (S : Finset ℤ), (∀ n ∈ S, n < 0) →
      DifferentiableAt ℝ (fun t ↦ ∑ n ∈ S, cMinus n * nonHoloFourierMode k (n : ℝ) x t) y :=
    fun S hS ↦ DifferentiableAt.fun_sum fun n hn ↦
      (differentiableAt_nonHoloFourierMode_y k (by exact_mod_cast hS n hn) x hy).const_mul _
  have hxi_plus : ∀ S : Finset ℤ,
      xiOp k (fun u v ↦ ∑ n ∈ S, cPlus n * holoFourierMode (n : ℝ) u v) x y = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hfn : (fun u v ↦ ∑ n ∈ insert a s, cPlus n * holoFourierMode (n : ℝ) u v) =
          fun u v ↦ cPlus a * holoFourierMode (a : ℝ) u v +
            ∑ n ∈ s, cPlus n * holoFourierMode (n : ℝ) u v := by
        ext u v; exact Finset.sum_insert ha
      rw [hfn, xiOp_add k ((hasDerivAt_qExp_x (a : ℝ) x y).const_mul _).differentiableAt
          (hplus_x s) ((hasDerivAt_qExp_y (a : ℝ) x y).const_mul _).differentiableAt (hplus_y s),
        xiOp_const_mul, (holoFourierMode_harmonic k (a : ℝ) x hy).2.1, ih]
      ring
  have hxi_minus : ∀ S : Finset ℤ, (∀ n ∈ S, n < 0) →
      xiOp k (fun u v ↦ ∑ n ∈ S, cMinus n * nonHoloFourierMode k (n : ℝ) u v) x y =
        ∑ n ∈ S,
          -conj (cMinus n) * (((4 * Real.pi * (-(n : ℝ))) ^ (1 - k) : ℝ) : ℂ) *
            holoFourierMode (-(n : ℝ)) x y := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hfn : (fun u v ↦ ∑ n ∈ insert a s, cMinus n * nonHoloFourierMode k (n : ℝ) u v) =
          fun u v ↦ cMinus a * nonHoloFourierMode k (a : ℝ) u v +
            ∑ n ∈ s, cMinus n * nonHoloFourierMode k (n : ℝ) u v := by
        ext u v; exact Finset.sum_insert ha
      have ha_neg : (a : ℝ) < 0 := by exact_mod_cast hS a (Finset.mem_insert_self a s)
      have hs_neg : ∀ n ∈ s, n < 0 := fun n hn ↦ hS n (Finset.mem_insert_of_mem hn)
      rw [hfn, xiOp_add k ((differentiableAt_nonHoloFourierMode_x k (a : ℝ) x y).const_mul _)
          (hminus_x s)
          ((differentiableAt_nonHoloFourierMode_y k ha_neg x hy).const_mul _)
          (hminus_y s hs_neg),
        xiOp_const_mul, xiOp_nonHoloFourierMode k ha_neg x hy, ih hs_neg, Finset.sum_insert ha]
      ring
  unfold harmonicMaassPoly
  rw [xiOp_add k (hplus_x S_plus) (hminus_x S_minus) (hplus_y S_plus) (hminus_y S_minus hneg),
    hxi_plus S_plus, zero_add, hxi_minus S_minus hneg]

/-- Realization of `harmonicMaassPoly` as a genuine weight-`k` harmonic weak Maass splitting
(`IsHarmonicWeakMaassPair`) when every non-holomorphic index is negative (`n < 0`). -/
theorem isHarmonicWeakMaassPair_harmonicMaassPoly (k : ℝ) (S_plus S_minus : Finset ℤ)
    (hneg : ∀ n ∈ S_minus, n < 0) (cPlus cMinus : ℤ → ℂ) :
    IsHarmonicWeakMaassPair k
      (harmonicMaassPoly k S_plus S_minus cPlus cMinus)
      (fun x y ↦ ∑ n ∈ S_plus, cPlus n * holoFourierMode (n : ℝ) x y)
      (fun x y ↦ ∑ n ∈ S_minus, cMinus n * nonHoloFourierMode k (n : ℝ) x y) := by
  refine ⟨fun _ _ _ ↦ rfl, fun x y hy ↦ ?_, fun x y hy ↦ ?_⟩
  · have hxi : xiOp k (fun u v ↦ ∑ n ∈ S_plus, cPlus n * holoFourierMode (n : ℝ) u v) x y = 0 := by
      have h := xiOp_harmonicMaassPoly k S_plus ∅ (by simp) cPlus cMinus x hy
      have heq : harmonicMaassPoly k S_plus ∅ cPlus cMinus =
          fun u v ↦ ∑ n ∈ S_plus, cPlus n * holoFourierMode (n : ℝ) u v := by
        ext u v; simp [harmonicMaassPoly]
      rw [heq] at h; simpa using h
    unfold xiOp at hxi
    have hfac : 2 * Complex.I * ((y ^ k : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hy k).ne')
    exact (map_eq_zero _).mp ((mul_eq_zero.mp hxi).resolve_left hfac)
  · have hplus_lap : weightLaplacian k
        (fun u v ↦ ∑ n ∈ S_plus, cPlus n * holoFourierMode (n : ℝ) u v) x y = 0 :=
      weightLaplacian_finset_sum_zero k S_plus
        (fun n u v ↦ cPlus n * holoFourierMode (n : ℝ) u v)
        (fun n _ ↦ Filter.Eventually.of_forall fun u ↦
          ((hasDerivAt_qExp_x (n : ℝ) u y).const_mul _).differentiableAt)
        (fun n _ ↦ Filter.Eventually.of_forall fun v ↦
          ((hasDerivAt_qExp_y (n : ℝ) x v).const_mul _).differentiableAt)
        (fun n _ ↦ by
          have heq : (fun u ↦ partialX (fun a b ↦ cPlus n * holoFourierMode (n : ℝ) a b) u y) =
              fun u ↦ cPlus n * (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * qExp (n : ℝ) u y) :=
            funext fun u ↦ by
              rw [partialX_const_mul]; exact congrArg (cPlus n * ·) (hasDerivAt_qExp_x _ u y).deriv
          rw [heq]; exact (((hasDerivAt_qExp_x _ x y).const_mul _).const_mul _).differentiableAt)
        (fun n _ ↦ by
          have heq : (fun v ↦ partialY (fun a b ↦ cPlus n * holoFourierMode (n : ℝ) a b) x v) =
              fun v ↦ cPlus n * (-2 * (Real.pi : ℂ) * (n : ℂ) * qExp (n : ℝ) x v) :=
            funext fun v ↦ by
              rw [partialY_const_mul]; exact congrArg (cPlus n * ·) (hasDerivAt_qExp_y _ x v).deriv
          rw [heq]; exact (((hasDerivAt_qExp_y _ x y).const_mul _).const_mul _).differentiableAt)
        (fun n _ ↦ by
          rw [weightLaplacian_const_mul, (holoFourierMode_harmonic k (n : ℝ) x hy).2.2, mul_zero])
    have hminus_lap : weightLaplacian k
        (fun u v ↦ ∑ n ∈ S_minus, cMinus n * nonHoloFourierMode k (n : ℝ) u v) x y = 0 :=
      weightLaplacian_finset_sum_zero k S_minus
        (fun n u v ↦ cMinus n * nonHoloFourierMode k (n : ℝ) u v)
        (fun n _ ↦ Filter.Eventually.of_forall fun u ↦
          (differentiableAt_nonHoloFourierMode_x k (n : ℝ) u y).const_mul _)
        (fun n hn ↦ Filter.eventually_of_mem (Ioi_mem_nhds hy) fun v hv ↦
          (differentiableAt_nonHoloFourierMode_y k (by exact_mod_cast hneg n hn) x hv).const_mul _)
        (fun n _ ↦ by
          have heq :
              (fun u ↦ partialX (fun a b ↦ cMinus n * nonHoloFourierMode k (n : ℝ) a b) u y) =
              fun u ↦ cMinus n * partialX (nonHoloFourierMode k (n : ℝ)) u y :=
            funext fun u ↦ partialX_const_mul _ _ u y
          rw [heq]
          exact (differentiableAt_partialX_nonHoloFourierMode k (n : ℝ) x y).const_mul _)
        (fun n hn ↦ by
          have heq :
              (fun v ↦ partialY (fun a b ↦ cMinus n * nonHoloFourierMode k (n : ℝ) a b) x v) =
              fun v ↦ cMinus n * partialY (nonHoloFourierMode k (n : ℝ)) x v :=
            funext fun v ↦ partialY_const_mul _ _ x v
          rw [heq]
          exact (differentiableAt_partialY_nonHoloFourierMode k
            (by exact_mod_cast hneg n hn) x hy).const_mul _)
        (fun n hn ↦ by
          rw [weightLaplacian_const_mul,
            weightLaplacian_nonHoloFourierMode k (by exact_mod_cast hneg n hn) x hy, mul_zero])
    have hxx_p : DifferentiableAt ℝ (fun u ↦ partialX (fun a b ↦
          ∑ n ∈ S_plus, cPlus n * holoFourierMode (n : ℝ) a b) u y) x := by
      have heq : (fun u ↦ partialX (fun a b ↦
            ∑ n ∈ S_plus, cPlus n * holoFourierMode (n : ℝ) a b) u y) =
          fun u ↦ ∑ n ∈ S_plus, cPlus n * (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) *
            qExp (n : ℝ) u y) := by
        ext u
        change deriv (fun t ↦ ∑ n ∈ S_plus, cPlus n * holoFourierMode (n : ℝ) t y) u = _
        rw [deriv_fun_sum (A := fun n t ↦ cPlus n * holoFourierMode (n : ℝ) t y)
            (fun n _ ↦ ((hasDerivAt_qExp_x (n : ℝ) u y).const_mul _).differentiableAt)]
        exact Finset.sum_congr rfl fun n _ ↦ ((hasDerivAt_qExp_x (n : ℝ) u y).const_mul _).deriv
      rw [heq]
      exact DifferentiableAt.fun_sum fun n _ ↦
        (((hasDerivAt_qExp_x (n : ℝ) x y).const_mul _).const_mul _).differentiableAt
    have hyy_p : DifferentiableAt ℝ (fun v ↦ partialY (fun a b ↦
          ∑ n ∈ S_plus, cPlus n * holoFourierMode (n : ℝ) a b) x v) y := by
      have heq : (fun v ↦ partialY (fun a b ↦
            ∑ n ∈ S_plus, cPlus n * holoFourierMode (n : ℝ) a b) x v) =
          fun v ↦ ∑ n ∈ S_plus, cPlus n * (-2 * (Real.pi : ℂ) * (n : ℂ) * qExp (n : ℝ) x v) := by
        ext v
        change deriv (fun t ↦ ∑ n ∈ S_plus, cPlus n * holoFourierMode (n : ℝ) x t) v = _
        rw [deriv_fun_sum (A := fun n t ↦ cPlus n * holoFourierMode (n : ℝ) x t)
            (fun n _ ↦ ((hasDerivAt_qExp_y (n : ℝ) x v).const_mul _).differentiableAt)]
        exact Finset.sum_congr rfl fun n _ ↦ ((hasDerivAt_qExp_y (n : ℝ) x v).const_mul _).deriv
      rw [heq]
      exact DifferentiableAt.fun_sum fun n _ ↦
        (((hasDerivAt_qExp_y (n : ℝ) x y).const_mul _).const_mul _).differentiableAt
    have hxx_m : DifferentiableAt ℝ (fun u ↦ partialX (fun a b ↦
          ∑ n ∈ S_minus, cMinus n * nonHoloFourierMode k (n : ℝ) a b) u y) x := by
      have heq : (fun u ↦ partialX (fun a b ↦
            ∑ n ∈ S_minus, cMinus n * nonHoloFourierMode k (n : ℝ) a b) u y) =
          fun u ↦ ∑ n ∈ S_minus, cMinus n * partialX (nonHoloFourierMode k (n : ℝ)) u y := by
        ext u
        change deriv (fun t ↦ ∑ n ∈ S_minus, cMinus n * nonHoloFourierMode k (n : ℝ) t y) u = _
        rw [deriv_fun_sum (A := fun n t ↦ cMinus n * nonHoloFourierMode k (n : ℝ) t y)
            (fun n _ ↦ (differentiableAt_nonHoloFourierMode_x k (n : ℝ) u y).const_mul _)]
        exact Finset.sum_congr rfl fun n _ ↦ partialX_const_mul _ _ u y
      rw [heq]
      exact DifferentiableAt.fun_sum fun n _ ↦
        (differentiableAt_partialX_nonHoloFourierMode k (n : ℝ) x y).const_mul _
    have hyy_m : DifferentiableAt ℝ (fun v ↦ partialY (fun a b ↦
          ∑ n ∈ S_minus, cMinus n * nonHoloFourierMode k (n : ℝ) a b) x v) y := by
      have hloc : (fun v ↦ partialY (fun a b ↦
            ∑ n ∈ S_minus, cMinus n * nonHoloFourierMode k (n : ℝ) a b) x v) =ᶠ[𝓝 y]
          fun v ↦ ∑ n ∈ S_minus, cMinus n * partialY (nonHoloFourierMode k (n : ℝ)) x v := by
        refine Filter.eventually_of_mem (Ioi_mem_nhds hy) fun v hv ↦ ?_
        change deriv (fun t ↦ ∑ n ∈ S_minus, cMinus n * nonHoloFourierMode k (n : ℝ) x t) v = _
        rw [deriv_fun_sum (A := fun n t ↦ cMinus n * nonHoloFourierMode k (n : ℝ) x t)
            (fun n hn ↦ (differentiableAt_nonHoloFourierMode_y k
              (by exact_mod_cast hneg n hn) x hv).const_mul _)]
        exact Finset.sum_congr rfl fun n _ ↦ partialY_const_mul _ _ x v
      exact (DifferentiableAt.fun_sum fun n hn ↦
        (differentiableAt_partialY_nonHoloFourierMode k
          (by exact_mod_cast hneg n hn) x hy).const_mul _).congr_of_eventuallyEq hloc
    unfold harmonicMaassPoly
    rw [weightLaplacian_add k
        (Filter.Eventually.of_forall fun u ↦
          DifferentiableAt.fun_sum (A := fun n t ↦ cPlus n * holoFourierMode (n : ℝ) t y)
            fun n _ ↦ ((hasDerivAt_qExp_x (n : ℝ) u y).const_mul _).differentiableAt)
        (Filter.Eventually.of_forall fun u ↦
          DifferentiableAt.fun_sum (A := fun n t ↦ cMinus n * nonHoloFourierMode k (n : ℝ) t y)
            fun n _ ↦ (differentiableAt_nonHoloFourierMode_x k (n : ℝ) u y).const_mul _)
        (Filter.Eventually.of_forall fun v ↦
          DifferentiableAt.fun_sum (A := fun n t ↦ cPlus n * holoFourierMode (n : ℝ) x t)
            fun n _ ↦ ((hasDerivAt_qExp_y (n : ℝ) x v).const_mul _).differentiableAt)
        (Filter.eventually_of_mem (Ioi_mem_nhds hy) fun v hv ↦
          DifferentiableAt.fun_sum (A := fun n t ↦ cMinus n * nonHoloFourierMode k (n : ℝ) x t)
            fun n hn ↦ (differentiableAt_nonHoloFourierMode_y k
              (by exact_mod_cast hneg n hn) x hv).const_mul _)
        hxx_p hxx_m hyy_p hyy_m,
      hplus_lap, hminus_lap, add_zero]

/-! ### Section 3: Bruinier–Funke Duality Pairing with Cusp Forms -/

/-- Bruinier–Funke bilinear pairing `{g, f} = ∑_{n ∈ S} c⁺(n) b(-n)` between a weight-`k`
harmonic weak Maass principal part `(S, cPlus)` and a weight-`(2 - k)` cusp form's Fourier
coefficients `b`. -/
@[expose] def bfPairing (S : Finset ℤ) (b cPlus : ℤ → ℂ) : ℂ :=
  ∑ n ∈ S, cPlus n * b (-n)

/-- Explicit finite-sum formula for `bfPairing S b cPlus`. -/
theorem bfPairing_eq_sum (S : Finset ℤ) (b cPlus : ℤ → ℂ) :
    bfPairing S b cPlus = ∑ n ∈ S, cPlus n * b (-n) := rfl

/-- `bfPairing` on the empty support vanishes. -/
@[simp] theorem bfPairing_empty (b cPlus : ℤ → ℂ) : bfPairing ∅ b cPlus = 0 := by
  simp [bfPairing]

/-- Additivity of `bfPairing` in the cusp-form coefficients `b`. -/
theorem bfPairing_add_left (S : Finset ℤ) (b₁ b₂ cPlus : ℤ → ℂ) :
    bfPairing S (fun m ↦ b₁ m + b₂ m) cPlus = bfPairing S b₁ cPlus + bfPairing S b₂ cPlus := by
  unfold bfPairing; simp only [mul_add, Finset.sum_add_distrib]

/-- Additivity of `bfPairing` in the harmonic Maass principal-part coefficients `cPlus`. -/
theorem bfPairing_add_right (S : Finset ℤ) (b c₁ c₂ : ℤ → ℂ) :
    bfPairing S b (fun n ↦ c₁ n + c₂ n) = bfPairing S b c₁ + bfPairing S b c₂ := by
  unfold bfPairing; simp only [add_mul, Finset.sum_add_distrib]

/-- `ℂ`-linearity of `bfPairing` in the cusp-form coefficients `b`. -/
theorem bfPairing_smul_left (S : Finset ℤ) (α : ℂ) (b cPlus : ℤ → ℂ) :
    bfPairing S (fun m ↦ α * b m) cPlus = α * bfPairing S b cPlus := by
  unfold bfPairing; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring

/-- `ℂ`-linearity of `bfPairing` in the principal-part coefficients `cPlus`. -/
theorem bfPairing_smul_right (S : Finset ℤ) (α : ℂ) (b cPlus : ℤ → ℂ) :
    bfPairing S b (fun n ↦ α * cPlus n) = α * bfPairing S b cPlus := by
  unfold bfPairing; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by ring

/-- For a cusp form (`b 0 = 0`), the constant term `n = 0` drops out of `bfPairing`. -/
theorem bfPairing_cusp_erase_zero (S : Finset ℤ) {b : ℤ → ℂ} (hb0 : b 0 = 0) (cPlus : ℤ → ℂ) :
    bfPairing S b cPlus = bfPairing (S.erase 0) b cPlus := by
  unfold bfPairing
  by_cases h0 : (0 : ℤ) ∈ S
  · rw [← Finset.add_sum_erase S _ h0]; simp [hb0]
  · rw [Finset.erase_eq_of_notMem h0]

/-- Horizontal Fourier orthogonality on `[0, 1]`:
`∫_{0}^{1} q^n(x + i y) * q^m(x + i y) dx = if n + m = 0 then 1 else 0` for all `n, m : ℤ` and
every height `y : ℝ`. -/
theorem integral_holoFourierMode_mul (n m : ℤ) (y : ℝ) :
    ∫ x in (0 : ℝ)..1, holoFourierMode (n : ℝ) x y * holoFourierMode (m : ℝ) x y =
      if n + m = 0 then 1 else 0 := by
  have hprod : (fun x : ℝ ↦ holoFourierMode (n : ℝ) x y * holoFourierMode (m : ℝ) x y) =
      fun x : ℝ ↦ qExp ((n + m : ℤ) : ℝ) x y := by
    ext x; unfold holoFourierMode qExp; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hprod]
  by_cases hnm : n + m = 0
  · simp [hnm, qExp]
  · simp only [hnm, ↓reduceIte]
    set k : ℤ := n + m
    have hk : (((k : ℝ) : ℂ)) ≠ 0 := by
      rw [Complex.ofReal_intCast]; exact Int.cast_ne_zero.mpr hnm
    have hc : 2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hk
    let F : ℝ → ℂ := fun x ↦
      (2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) : ℂ)))⁻¹ * qExp (k : ℝ) x y
    have hF_d : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (qExp (k : ℝ) x y) x := fun x _ ↦ by
      have hd := (hasDerivAt_qExp_x (k : ℝ) x y).const_mul
        (2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) : ℂ)))⁻¹
      convert hd using 1; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    have hcont : IntervalIntegrable (fun x : ℝ ↦ qExp (k : ℝ) x y) volume 0 1 :=
      Continuous.intervalIntegrable (by unfold qExp; fun_prop) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d hcont]
    have hper : qExp (k : ℝ) 1 y = qExp (k : ℝ) 0 y := by
      unfold qExp
      have hdiff :
          2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) : ℂ)) * ((1 : ℂ) + Complex.I * (y : ℂ)) =
          2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) : ℂ)) * ((0 : ℂ) + Complex.I * (y : ℂ)) +
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [Complex.ofReal_intCast]; ring
      simp only [Complex.ofReal_one, Complex.ofReal_zero]
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [F, hper]

/-- **Height-Independent Constant-Term Extraction Realizing `bfPairing`**: for finite Fourier
polynomials `f⁺` and `g`, `∫_{0}^{1} f⁺(x + i y) g(x + i y) dx = bfPairing S b cPlus` whenever
`∀ n ∈ S, -n ∈ T`, independently of height `y : ℝ`. -/
theorem integral_holoPoly_mul_eq_bfPairing (S T : Finset ℤ)
    (hcover : ∀ n ∈ S, -n ∈ T) (b cPlus : ℤ → ℂ) (y : ℝ) :
    ∫ x in (0 : ℝ)..1,
        (∑ n ∈ S, cPlus n * holoFourierMode (n : ℝ) x y) *
          (∑ m ∈ T, b m * holoFourierMode (m : ℝ) x y) =
      bfPairing S b cPlus := by
  have hfn : (fun x : ℝ ↦
        (∑ n ∈ S, cPlus n * holoFourierMode (n : ℝ) x y) *
          (∑ m ∈ T, b m * holoFourierMode (m : ℝ) x y)) =
      fun x : ℝ ↦ ∑ n ∈ S, ∑ m ∈ T,
        (cPlus n * b m) * (holoFourierMode (n : ℝ) x y * holoFourierMode (m : ℝ) x y) := by
    ext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hint_term : ∀ n m : ℤ, IntervalIntegrable
      (fun x : ℝ ↦ (cPlus n * b m) *
        (holoFourierMode (n : ℝ) x y * holoFourierMode (m : ℝ) x y)) volume 0 1 := fun n m ↦
    Continuous.intervalIntegrable (by unfold holoFourierMode qExp; fun_prop) 0 1
  have hint_outer : ∀ n ∈ S, IntervalIntegrable
      (fun x : ℝ ↦ ∑ m ∈ T, (cPlus n * b m) *
        (holoFourierMode (n : ℝ) x y * holoFourierMode (m : ℝ) x y)) volume 0 1 := fun n _ ↦ by
    have : (fun x : ℝ ↦ ∑ m ∈ T, (cPlus n * b m) *
        (holoFourierMode (n : ℝ) x y * holoFourierMode (m : ℝ) x y)) =
      ∑ m ∈ T, fun x : ℝ ↦ (cPlus n * b m) *
        (holoFourierMode (n : ℝ) x y * holoFourierMode (m : ℝ) x y) := by ext x; simp
    rw [this]; exact IntervalIntegrable.sum T fun m _ ↦ hint_term n m
  rw [hfn, intervalIntegral_sum S _ 0 1 hint_outer]
  unfold bfPairing
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [intervalIntegral_sum T _ 0 1 fun m _ ↦ hint_term n m]
  have hinner : ∑ m ∈ T, ∫ x in (0 : ℝ)..1,
        (cPlus n * b m) * (holoFourierMode (n : ℝ) x y * holoFourierMode (m : ℝ) x y) =
      ∑ m ∈ T, if n + m = 0 then cPlus n * b m else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_holoFourierMode_mul]
    split_ifs <;> ring
  rw [hinner, Finset.sum_eq_single (-n)]
  · simp
  · intro m _ hmne
    have hne : n + m ≠ 0 := fun h ↦ hmne (by omega)
    simp [hne]
  · intro hnot; exact absurd (hcover n hn) hnot

/-- **Kernel Characterization of `ξ_k` on Finite Harmonic Maass Expansions**: if `ξ_k` vanishes
on `harmonicMaassPoly k S_plus S_minus cPlus cMinus` along a horizontal line `y > 0` (`n < 0` on
`S_minus`), then every non-holomorphic coefficient `cMinus n` (`n ∈ S_minus`) is zero. -/
theorem cMinus_eq_zero_of_xiOp_harmonicMaassPoly_zero (k : ℝ) (S_plus S_minus : Finset ℤ)
    (hneg : ∀ n ∈ S_minus, n < 0) (cPlus cMinus : ℤ → ℂ) {y : ℝ} (hy : 0 < y)
    (hxi : ∀ x : ℝ, xiOp k (harmonicMaassPoly k S_plus S_minus cPlus cMinus) x y = 0) :
    ∀ n ∈ S_minus, cMinus n = 0 := by
  intro n₀ hn₀
  have hzero : ∫ x in (0 : ℝ)..1,
      xiOp k (harmonicMaassPoly k S_plus S_minus cPlus cMinus) x y *
        holoFourierMode (n₀ : ℝ) x y = 0 := by
    simp [hxi]
  have hsub : (fun x : ℝ ↦
      xiOp k (harmonicMaassPoly k S_plus S_minus cPlus cMinus) x y *
        holoFourierMode (n₀ : ℝ) x y) =
      fun x : ℝ ↦ ∑ n ∈ S_minus,
        (-conj (cMinus n) * (((4 * Real.pi * (-(n : ℝ))) ^ (1 - k) : ℝ) : ℂ)) *
          (holoFourierMode (-(n : ℝ)) x y * holoFourierMode (n₀ : ℝ) x y) := by
    ext x
    rw [xiOp_harmonicMaassPoly k S_plus S_minus hneg cPlus cMinus x hy, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsub, intervalIntegral_sum S_minus _ 0 1 (fun n _ ↦
      Continuous.intervalIntegrable (by unfold holoFourierMode qExp; fun_prop) 0 1)] at hzero
  have heval : ∑ n ∈ S_minus, ∫ x in (0 : ℝ)..1,
      (-conj (cMinus n) * (((4 * Real.pi * (-(n : ℝ))) ^ (1 - k) : ℝ) : ℂ)) *
        (holoFourierMode (-(n : ℝ)) x y * holoFourierMode (n₀ : ℝ) x y) =
      -conj (cMinus n₀) * (((4 * Real.pi * (-(n₀ : ℝ))) ^ (1 - k) : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single n₀]
    · rw [intervalIntegral.integral_const_mul]
      have hcast : (-(n₀ : ℝ)) = ((-n₀ : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast, integral_holoFourierMode_mul (-n₀) n₀ y]; simp
    · intro n _ hnne
      rw [intervalIntegral.integral_const_mul]
      have hcast : (-(n : ℝ)) = ((-n : ℤ) : ℝ) := by push_cast; rfl
      have hne : -n + n₀ ≠ 0 := fun h ↦ hnne (by omega)
      rw [hcast, integral_holoFourierMode_mul (-n) n₀ y]; simp [hne]
    · intro hnot; exact absurd hn₀ hnot
  rw [heval] at hzero
  have hpos : 0 < (4 * Real.pi * (-(n₀ : ℝ))) ^ (1 - k) :=
    Real.rpow_pos_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (neg_pos.mpr (by exact_mod_cast hneg n₀ hn₀))) _
  have hfac : (((4 * Real.pi * (-(n₀ : ℝ))) ^ (1 - k) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  have hc0 : -conj (cMinus n₀) = 0 := (mul_eq_zero.mp hzero).resolve_right hfac
  exact (map_eq_zero _).mp (neg_eq_zero.mp hc0)

/-- **Borcherds / Bruinier–Funke Obstruction Theorem**: if the regularized Petersson pairing
`(g, ξ_k(f))_Pet` equals `bfPairing S b cPlus` and `ξ_k(f) = 0` (weakly holomorphic `f`), then
`bfPairing S b cPlus = 0`. -/
theorem bfPairing_eq_zero_of_xi_zero (S : Finset ℤ) (b cPlus : ℤ → ℂ) {petXi : ℂ}
    (hbf : petXi = bfPairing S b cPlus) (hxi0 : petXi = 0) :
    bfPairing S b cPlus = 0 :=
  hbf.symm.trans hxi0

/-- **Shadow Non-Vanishing Criterion**: if `(g, ξ_k(f))_Pet = bfPairing S b cPlus` and
`bfPairing S b cPlus ≠ 0`, then `(g, ξ_k(f))_Pet ≠ 0` (so `ξ_k(f)` is a non-vanishing shadow). -/
theorem xi_ne_zero_of_bfPairing_ne_zero (S : Finset ℤ) (b cPlus : ℤ → ℂ) {petXi : ℂ}
    (hbf : petXi = bfPairing S b cPlus) (hne : bfPairing S b cPlus ≠ 0) :
    petXi ≠ 0 := by
  rwa [hbf]

/-- **Non-Degeneracy of the Bruinier–Funke Principal-Part Pairing**: if `bfPairing S b cPlus = 0`
for every coefficient sequence `b : ℤ → ℂ`, then `cPlus n = 0` for all `n ∈ S`. -/
theorem bfPairing_nondegenerate (S : Finset ℤ) (cPlus : ℤ → ℂ)
    (hzero : ∀ b : ℤ → ℂ, bfPairing S b cPlus = 0) :
    ∀ n ∈ S, cPlus n = 0 := by
  intro n₀ hn₀
  have h := hzero (fun m ↦ if m = -n₀ then 1 else 0)
  unfold bfPairing at h
  rw [Finset.sum_eq_single n₀] at h
  · simpa using h
  · intro n _ hnne
    have : -n ≠ -n₀ := fun hneg ↦ hnne (neg_injective hneg)
    simp [this]
  · intro hnot; exact absurd hn₀ hnot

/-! ### Section 4: Private Closed Non-Vacuity Witness -/

/-- Closed `0`-binder non-vacuity witness verifying:
1. half-integral weight `k = 1/2` shadow identity and harmonicity for
   `nonHoloFourierMode (1/2) (-1)`,
2. integral weight `k = 2` non-holomorphic constant-term mode `y^(-1)` with `ξ_2 = -1`, `Δ_2 = 0`,
3. weight `k = 1` logarithmic mode `log y` with `ξ_1 = 1`, `Δ_1 = 0`, and
4. concrete non-vanishing Bruinier–Funke pairing on `S = {-1, -2}`. -/
private theorem harmonicMaassLift_witness :
    xiOp (1 / 2) (nonHoloFourierMode (1 / 2) (-1)) 0 1 =
        -(((4 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * holoFourierMode 1 0 1 ∧
      weightLaplacian (1 / 2) (nonHoloFourierMode (1 / 2) (-1)) 0 1 = 0 ∧
      xiOp 2 (fun _ v ↦ ((v ^ (1 - 2 : ℝ) : ℝ) : ℂ)) 0 1 = -1 ∧
      weightLaplacian 2 (fun _ v ↦ ((v ^ (1 - 2 : ℝ) : ℝ) : ℂ)) 0 1 = 0 ∧
      xiOp 1 (fun _ v ↦ (Real.log v : ℂ)) 0 1 = 1 ∧
      bfPairing ({-1, -2} : Finset ℤ) (fun m ↦ (m : ℂ)) (fun n ↦ (n : ℂ)) = -5 := by
  have h1 := xiOp_nonHoloFourierMode (1 / 2) (n := -1) (by norm_num) 0 (y := 1) zero_lt_one
  have h1' : xiOp (1 / 2) (nonHoloFourierMode (1 / 2) (-1)) 0 1 =
      -(((4 * Real.pi) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * holoFourierMode 1 0 1 := by
    rw [h1]; norm_num
  have h2 := weightLaplacian_nonHoloFourierMode (1 / 2) (n := -1) (by norm_num) 0
    (y := 1) zero_lt_one
  have h3 : xiOp 2 (fun _ v ↦ ((v ^ (1 - 2 : ℝ) : ℝ) : ℂ)) 0 1 = -1 := by
    rw [xiOp_rpow_one_sub 2 0 (y := 1) zero_lt_one]; norm_num
  have h4 := weightLaplacian_rpow_one_sub 2 0 (y := 1) zero_lt_one
  have h5 := (xiOp_and_weightLaplacian_log_im 0 (y := 1) zero_lt_one).1
  have h6 : bfPairing ({-1, -2} : Finset ℤ) (fun m ↦ (m : ℂ)) (fun n ↦ (n : ℂ)) = -5 := by
    unfold bfPairing
    rw [Finset.sum_pair (by decide)]
    norm_num
  exact ⟨h1', h2, h3, h4, h5, h6⟩

end

end PaperLib.HarmonicMaassLift
