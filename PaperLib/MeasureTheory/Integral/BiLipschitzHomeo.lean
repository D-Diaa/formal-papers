/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Order-Preserving Bi-Lipschitz Homeomorphisms of $\mathbb{R}$

This module develops, under standard Lean axioms, the group
`PaperLib.MeasureTheory.BiLipschitzLineHomeo` of strictly increasing bi-Lipschitz homeomorphisms of
$\mathbb{R}$ onto itself, together with its analytical and measure-theoretic calculus:

1. **Structure and group operations**: `PaperLib.MeasureTheory.BiLipschitzLineHomeo`, function
   coercion, pointwise extensionality (`PaperLib.MeasureTheory.BiLipschitzLineHomeo.ext`), and the
   composition group instance with simp/grind normal-form lemmas `coe_one`, `coe_mul`, `coe_inv`,
   `apply_inv_apply`, and `inv_apply_apply`.
2. **Constructors**: construction from uniform two-sided difference bounds
   (`PaperLib.MeasureTheory.BiLipschitzLineHomeo.ofBounds`), from a homeomorphism with bounded
   displacement from the identity and Lipschitz forward/inverse maps
   (`PaperLib.MeasureTheory.BiLipschitzLineHomeo.ofBoundedDisp`), and from indefinite Lebesgue
   integrals $x_0 + \int_0^x w(t)\,dt$ of measurable speeds $w$ bounded a.e. between $0 < c \le C$
   (`PaperLib.MeasureTheory.BiLipschitzLineHomeo.ofIntegral`,
   `PaperLib.MeasureTheory.BiLipschitzLineHomeo.ae_deriv_ofIntegral`).
3. **Differentiability, null sets, and chain rules**: almost-everywhere differentiability
   (`PaperLib.MeasureTheory.BiLipschitzLineHomeo.ae_differentiableAt`), uniform a.e. positive
   derivative bounds (`PaperLib.MeasureTheory.BiLipschitzLineHomeo.ae_deriv_bounds`,
   `PaperLib.MeasureTheory.BiLipschitzLineHomeo.ae_deriv_pos`), preservation of Lebesgue null sets
   and a.e. predicates (`PaperLib.MeasureTheory.BiLipschitzLineHomeo.volume_image_eq_zero_iff`,
   `PaperLib.MeasureTheory.BiLipschitzLineHomeo.volume_preimage_eq_zero_iff`,
   `PaperLib.MeasureTheory.BiLipschitzLineHomeo.ae_comp_iff`), inverse differentiation
   (`PaperLib.MeasureTheory.BiLipschitzLineHomeo.ae_deriv_inv`,
   `PaperLib.MeasureTheory.BiLipschitzLineHomeo.ae_deriv_inv_comp`), and the a.e. chain rule for
   locally Lipschitz maps and group products
   (`PaperLib.MeasureTheory.BiLipschitzLineHomeo.ae_deriv_comp_of_locallyLipschitz`,
   `PaperLib.MeasureTheory.BiLipschitzLineHomeo.ae_deriv_mul`).
4. **Whole-line change of variables and $L^p$ invariance**: pushforward identities
   (`PaperLib.MeasureTheory.BiLipschitzLineHomeo.map_volume_withDensity_deriv`,
   `PaperLib.MeasureTheory.BiLipschitzLineHomeo.map_volume_eq_withDensity_deriv_inv`),
   extended-valued and Bochner change-of-variables formulas
   (`PaperLib.MeasureTheory.BiLipschitzLineHomeo.lintegral_comp_mul_deriv`,
   `PaperLib.MeasureTheory.BiLipschitzLineHomeo.integral_comp_mul_deriv`,
   `PaperLib.MeasureTheory.BiLipschitzLineHomeo.integral_comp_mul_deriv_real`), and
   $L^p(\mathbb{R})$ invariance for $1 \le p \le \infty$
   (`PaperLib.MeasureTheory.BiLipschitzLineHomeo.memLp_comp_iff`).
5. **Positive and negative witnesses**: `PaperLib.MeasureTheory.BiLipschitzLineHomeo.twoMulAddSin`
   ($x \mapsto 2x + \sin x$) as a concrete member of `BiLipschitzLineHomeo`, and
   `PaperLib.MeasureTheory.BiLipschitzLineHomeo.cubeHomeomorph` ($x \mapsto x^3$) as a strictly
   increasing homeomorphism of $\mathbb{R}$ not in `BiLipschitzLineHomeo`.

## Main definitions

- `PaperLib.MeasureTheory.BiLipschitzLineHomeo`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.ext`.
- `PaperLib.MeasureTheory.BiLipschitzLineHomeo.ofBounds`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.lipschitzWith_ofBounds`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.lipschitzWith_symm_ofBounds`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.ofBoundedDisp`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.ofIntegral`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.ae_deriv_ofIntegral`.
- `PaperLib.MeasureTheory.BiLipschitzLineHomeo.twoMulAddSin`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.cubeHomeomorph`.

## Main results

- `PaperLib.MeasureTheory.BiLipschitzLineHomeo.ae_differentiableAt`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.ae_deriv_bounds`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.ae_deriv_pos`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.volume_image_eq_zero_iff`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.volume_preimage_eq_zero_iff`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.ae_comp_iff`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.ae_deriv_inv`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.ae_deriv_inv_comp`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.ae_deriv_comp_of_locallyLipschitz`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.ae_deriv_mul`.
- `PaperLib.MeasureTheory.BiLipschitzLineHomeo.map_volume_withDensity_deriv`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.map_volume_eq_withDensity_deriv_inv`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.lintegral_comp_mul_deriv`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.integral_comp_mul_deriv`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.integral_comp_mul_deriv_real`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.memLp_comp_iff`.
- `PaperLib.MeasureTheory.BiLipschitzLineHomeo.exists_biLipschitzLineHomeo_two_mul_add_sin`,
  `PaperLib.MeasureTheory.BiLipschitzLineHomeo.not_exists_biLipschitzLineHomeo_cube`, and
  `BiLipschitzLineHomeo.exists_strictMono_homeomorph_not_biLipschitzLineHomeo` (in
  `PaperLib.MeasureTheory`).

## References

- H. Federer, *Geometric Measure Theory*, Springer-Verlag, Berlin–Heidelberg, 1996,
  `doi:10.1007/978-3-642-62010-2`.
- L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised ed.,
  CRC Press, Boca Raton, FL, 2015, `doi:10.1201/b18333`.

## Tags

bi-Lipschitz homeomorphism, Rademacher theorem, change of variables, Lebesgue measure, Lp space
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Structure and group instance -/

/-- Order-preserving bi-Lipschitz homeomorphisms of $\mathbb{R}$ onto itself. -/
structure BiLipschitzLineHomeo where
  /-- Underlying topological homeomorphism $\mathbb{R} \simeq_t \mathbb{R}$. -/
  toHomeomorph : ℝ ≃ₜ ℝ
  /-- Strict monotonicity of the forward map. -/
  strictMono : StrictMono toHomeomorph
  /-- Global Lipschitz continuity of the forward map. -/
  lipschitz_toFun : ∃ C : ℝ≥0, LipschitzWith C toHomeomorph
  /-- Global Lipschitz continuity of the inverse map. -/
  lipschitz_symm : ∃ K : ℝ≥0, LipschitzWith K toHomeomorph.symm

namespace BiLipschitzLineHomeo

instance : EquivLike BiLipschitzLineHomeo ℝ ℝ where
  coe f := f.toHomeomorph
  inv f := f.toHomeomorph.symm
  left_inv f := f.toHomeomorph.left_inv
  right_inv f := f.toHomeomorph.right_inv
  coe_injective' f g h _ := by
    cases f
    cases g
    congr 1
    exact Homeomorph.ext (congrFun h)

/-- Two elements of `BiLipschitzLineHomeo` are equal if and only if they agree pointwise. -/
@[ext]
theorem ext {f g : BiLipschitzLineHomeo} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion of a `BiLipschitzLineHomeo` built from `⟨h, hm, hl, hs⟩` evaluates to `h`. -/
@[simp, grind =]
theorem coe_mk (h : ℝ ≃ₜ ℝ) (hm : StrictMono h)
    (hl : ∃ C : ℝ≥0, LipschitzWith C h) (hs : ∃ K : ℝ≥0, LipschitzWith K h.symm) :
    ((⟨h, hm, hl, hs⟩ : BiLipschitzLineHomeo) : ℝ → ℝ) = h :=
  rfl

/-- Coercion of `f.toHomeomorph` agrees with `f`. -/
@[simp]
theorem coe_toHomeomorph (f : BiLipschitzLineHomeo) : (f.toHomeomorph : ℝ → ℝ) = f :=
  rfl

/-- Every `f : BiLipschitzLineHomeo` is monotone. -/
protected theorem monotone (f : BiLipschitzLineHomeo) : Monotone f :=
  f.strictMono.monotone

/-- Every `f : BiLipschitzLineHomeo` is continuous. -/
@[continuity, fun_prop]
protected theorem continuous (f : BiLipschitzLineHomeo) : Continuous f :=
  f.toHomeomorph.continuous

/-- Every `f : BiLipschitzLineHomeo` is bijective. -/
protected theorem bijective (f : BiLipschitzLineHomeo) : Function.Bijective f :=
  f.toHomeomorph.bijective

/-- Every `f : BiLipschitzLineHomeo` is injective. -/
protected theorem injective (f : BiLipschitzLineHomeo) : Function.Injective f :=
  f.strictMono.injective

/-- Every `f : BiLipschitzLineHomeo` is surjective. -/
protected theorem surjective (f : BiLipschitzLineHomeo) : Function.Surjective f :=
  f.bijective.2

/-- Every `f : BiLipschitzLineHomeo` is Borel measurable. -/
@[fun_prop]
protected theorem measurable (f : BiLipschitzLineHomeo) : Measurable f :=
  f.continuous.measurable

/-- Every `f : BiLipschitzLineHomeo` is a measurable embedding of $\mathbb{R}$. -/
protected theorem measurableEmbedding (f : BiLipschitzLineHomeo) : MeasurableEmbedding f :=
  f.toHomeomorph.measurableEmbedding

/-- Group structure on `BiLipschitzLineHomeo` given by composition, with identity
`Homeomorph.refl ℝ` and inverse `Homeomorph.symm`. -/
instance : Group BiLipschitzLineHomeo where
  one :=
    { toHomeomorph := Homeomorph.refl ℝ
      strictMono := strictMono_id
      lipschitz_toFun := ⟨1, LipschitzWith.id⟩
      lipschitz_symm := ⟨1, LipschitzWith.id⟩ }
  mul f g :=
    { toHomeomorph := g.toHomeomorph.trans f.toHomeomorph
      strictMono := f.strictMono.comp g.strictMono
      lipschitz_toFun := by
        obtain ⟨Cf, hf⟩ := f.lipschitz_toFun
        obtain ⟨Cg, hg⟩ := g.lipschitz_toFun
        exact ⟨Cf * Cg, hf.comp hg⟩
      lipschitz_symm := by
        obtain ⟨Kf, hf⟩ := f.lipschitz_symm
        obtain ⟨Kg, hg⟩ := g.lipschitz_symm
        exact ⟨Kg * Kf, hg.comp hf⟩ }
  inv f :=
    { toHomeomorph := f.toHomeomorph.symm
      strictMono := by
        intro x y hxy
        by_contra hnot
        have hle : y ≤ x :=
          (f.toHomeomorph.apply_symm_apply y).symm.trans_le
            ((f.monotone (not_lt.mp hnot)).trans_eq (f.toHomeomorph.apply_symm_apply x))
        exact not_le_of_gt hxy hle
      lipschitz_toFun := f.lipschitz_symm
      lipschitz_symm := f.lipschitz_toFun }
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel f := ext fun x ↦ f.toHomeomorph.symm_apply_apply x

instance : Inhabited BiLipschitzLineHomeo := ⟨1⟩

/-- The identity element of `BiLipschitzLineHomeo` coerces to `id`. -/
@[simp, grind =]
theorem coe_one : ((1 : BiLipschitzLineHomeo) : ℝ → ℝ) = id :=
  rfl

/-- Multiplication in `BiLipschitzLineHomeo` coerces to function composition. -/
@[simp, grind =]
theorem coe_mul (f g : BiLipschitzLineHomeo) :
    ((f * g : BiLipschitzLineHomeo) : ℝ → ℝ) = f ∘ g :=
  rfl

/-- Inversion in `BiLipschitzLineHomeo` coerces to the inverse homeomorphism. -/
@[simp, grind =]
theorem coe_inv (f : BiLipschitzLineHomeo) :
    ((f⁻¹ : BiLipschitzLineHomeo) : ℝ → ℝ) = f.toHomeomorph.symm :=
  rfl

/-- Left-right cancellation `f (f⁻¹ y) = y` in `BiLipschitzLineHomeo`. -/
@[simp↓, grind =]
theorem apply_inv_apply (f : BiLipschitzLineHomeo) (y : ℝ) : f (f⁻¹ y) = y :=
  f.toHomeomorph.apply_symm_apply y

/-- Right-left cancellation `f⁻¹ (f x) = x` in `BiLipschitzLineHomeo`. -/
@[simp↓, grind =]
theorem inv_apply_apply (f : BiLipschitzLineHomeo) (x : ℝ) : f⁻¹ (f x) = x :=
  f.toHomeomorph.symm_apply_apply x

/-! ### 2. Constructors -/

private lemma strictMono_of_diff_bounds {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlo : ∀ x y, x ≤ y → c * (y - x) ≤ f y - f x) : StrictMono f :=
  fun x y hxy ↦ by
    have h1 := hlo x y hxy.le
    have h2 : 0 < c * (y - x) := mul_pos hc (sub_pos.mpr hxy)
    linarith

private lemma nonneg_upper_of_diff_bounds {f : ℝ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hlo : ∀ x y, x ≤ y → c * (y - x) ≤ f y - f x)
    (hhi : ∀ x y, x ≤ y → f y - f x ≤ C * (y - x)) : 0 ≤ C := by
  linarith [hlo 0 1 zero_le_one, hhi 0 1 zero_le_one]

private lemma lipschitzWith_of_diff_bounds {f : ℝ → ℝ} {C : ℝ} (hsmono : StrictMono f)
    (hC : 0 ≤ C) (hhi : ∀ x y, x ≤ y → f y - f x ≤ C * (y - x)) :
    LipschitzWith ⟨C, hC⟩ f := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]
    exact this y x (le_of_not_ge hxy)
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (f x) (f y), abs_sub_comm x y,
    abs_of_nonneg (sub_nonneg.mpr (hsmono.monotone hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact hhi x y hxy

private lemma surjective_of_diff_bounds {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlo : ∀ x y, x ≤ y → c * (y - x) ≤ f y - f x) (hcont : Continuous f) :
    Function.Surjective f := by
  have htop : Tendsto f atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_const_nhds (x := f 0)).add_atTop (tendsto_id.const_mul_atTop hc))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    dsimp only [id_eq]
    linarith [hlo 0 x hx]
  have hbot : Tendsto f atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_
      ((tendsto_const_nhds (x := f 0)).add_atBot (tendsto_id.const_mul_atBot hc))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    dsimp only [id_eq]
    linarith [hlo x 0 hx]
  exact hcont.surjective htop hbot

private lemma lipschitzWith_symm_of_diff_bounds {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hlo : ∀ x y, x ≤ y → c * (y - x) ≤ f y - f x) (hsmono : StrictMono f)
    (hg : ∀ u, f (g u) = u) :
    LipschitzWith ⟨c⁻¹, by positivity⟩ g := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  wlog huv : u ≤ v generalizing u v
  · rw [dist_comm, dist_comm u v]
    exact this v u (le_of_not_ge huv)
  have hle : g u ≤ g v := by
    rw [← hsmono.le_iff_le, hg u, hg v]
    exact huv
  have hb := hlo (g u) (g v) hle
  rw [hg u, hg v] at hb
  change |g u - g v| ≤ c⁻¹ * |u - v|
  rw [abs_sub_comm (g u) (g v), abs_sub_comm u v,
    abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr huv)]
  exact (le_inv_mul_iff₀ hc).mpr (by linarith)

/-- Construct a `BiLipschitzLineHomeo` from a function $f : \mathbb{R} \to \mathbb{R}$ satisfying
uniform two-sided difference bounds $c (y - x) \le f(y) - f(x) \le C (y - x)$ for $x \le y$ with
$c > 0$. -/
@[expose]
noncomputable def ofBounds {f : ℝ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hlo : ∀ x y, x ≤ y → c * (y - x) ≤ f y - f x)
    (hhi : ∀ x y, x ≤ y → f y - f x ≤ C * (y - x)) : BiLipschitzLineHomeo :=
  let hsmono : StrictMono f := by exact strictMono_of_diff_bounds hc hlo
  let hC : 0 ≤ C := by exact nonneg_upper_of_diff_bounds hc hlo hhi
  let hlip : LipschitzWith ⟨C, hC⟩ f := by exact lipschitzWith_of_diff_bounds hsmono hC hhi
  let hsurj : Function.Surjective f := by
    exact surjective_of_diff_bounds hc hlo hlip.continuous
  let e : ℝ ≃ ℝ := Equiv.ofBijective f ⟨hsmono.injective, hsurj⟩
  let hinv : LipschitzWith ⟨c⁻¹, by positivity⟩ e.symm := by
    exact lipschitzWith_symm_of_diff_bounds hc hlo hsmono e.apply_symm_apply
  { toHomeomorph :=
      { toFun := f
        invFun := e.symm
        left_inv := e.left_inv
        right_inv := e.right_inv
        continuous_toFun := hlip.continuous
        continuous_invFun := hinv.continuous }
    strictMono := hsmono
    lipschitz_toFun := ⟨⟨C, hC⟩, hlip⟩
    lipschitz_symm := ⟨⟨c⁻¹, by positivity⟩, hinv⟩ }

/-- Evaluation formula for `BiLipschitzLineHomeo.ofBounds`. -/
@[simp, grind =]
theorem ofBounds_apply {f : ℝ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hlo : ∀ x y, x ≤ y → c * (y - x) ≤ f y - f x)
    (hhi : ∀ x y, x ≤ y → f y - f x ≤ C * (y - x)) (x : ℝ) :
    ofBounds hc hlo hhi x = f x :=
  rfl

/-- The forward map of `ofBounds hc hlo hhi` is `C.toNNReal`-Lipschitz (where `(C.toNNReal : ℝ) = C`
since `0 < c ≤ C`). -/
theorem lipschitzWith_ofBounds {f : ℝ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hlo : ∀ x y, x ≤ y → c * (y - x) ≤ f y - f x)
    (hhi : ∀ x y, x ≤ y → f y - f x ≤ C * (y - x)) :
    LipschitzWith C.toNNReal (ofBounds hc hlo hhi) := by
  have hC : 0 ≤ C := nonneg_upper_of_diff_bounds hc hlo hhi
  have hlip := lipschitzWith_of_diff_bounds (strictMono_of_diff_bounds hc hlo) hC hhi
  have hcoe : C.toNNReal = ⟨C, hC⟩ := by ext; exact Real.coe_toNNReal C hC
  have hfn : (ofBounds hc hlo hhi : ℝ → ℝ) = f := funext (ofBounds_apply hc hlo hhi)
  rw [hcoe, hfn]
  exact hlip

/-- The inverse map of `ofBounds hc hlo hhi` is `c⁻¹.toNNReal`-Lipschitz. -/
theorem lipschitzWith_symm_ofBounds {f : ℝ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hlo : ∀ x y, x ≤ y → c * (y - x) ≤ f y - f x)
    (hhi : ∀ x y, x ≤ y → f y - f x ≤ C * (y - x)) :
    LipschitzWith c⁻¹.toNNReal ((ofBounds hc hlo hhi)⁻¹ : BiLipschitzLineHomeo) := by
  have hc_inv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hinv := lipschitzWith_symm_of_diff_bounds hc hlo (strictMono_of_diff_bounds hc hlo)
    fun u ↦ (ofBounds hc hlo hhi).apply_inv_apply u
  have hcoe : c⁻¹.toNNReal = ⟨c⁻¹, by positivity⟩ := by ext; exact Real.coe_toNNReal c⁻¹ hc_inv
  rw [hcoe, coe_inv]
  exact hinv

/-- Construct a `BiLipschitzLineHomeo` from a bi-Lipschitz homeomorphism $f : \mathbb{R} \simeq_t
\mathbb{R}$ with bounded displacement from the identity, automatically deriving strict
monotonicity via the intermediate value theorem. -/
@[expose]
def ofBoundedDisp (f : ℝ ≃ₜ ℝ) (hbdd : ∃ M, ∀ x, |f x - x| ≤ M)
    (hlip : ∃ C : ℝ≥0, LipschitzWith C f)
    (hinv : ∃ K : ℝ≥0, LipschitzWith K f.symm) : BiLipschitzLineHomeo where
  toHomeomorph := f
  strictMono := by
    obtain ⟨M, hM⟩ := hbdd
    intro x y hxy
    let a : ℝ := x - (M + 1)
    let b : ℝ := y + (M + 1)
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    have hab : a ≤ b := by linarith
    have hfa : f a ≤ a + M := by linarith [(abs_le.mp (hM a)).2]
    have hfb : b - M ≤ f b := by linarith [(abs_le.mp (hM b)).1]
    have hfab : f a ≤ f b := by linarith
    have hsmono := f.continuous.continuousOn.strictMonoOn_of_injOn_Icc
      hab hfab f.injective.injOn
    exact hsmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hxy
  lipschitz_toFun := hlip
  lipschitz_symm := hinv

/-- Evaluation formula for `BiLipschitzLineHomeo.ofBoundedDisp`. -/
@[simp, grind =]
theorem ofBoundedDisp_apply (f : ℝ ≃ₜ ℝ) (hbdd : ∃ M, ∀ x, |f x - x| ≤ M)
    (hlip : ∃ C : ℝ≥0, LipschitzWith C f)
    (hinv : ∃ K : ℝ≥0, LipschitzWith K f.symm) (x : ℝ) :
    ofBoundedDisp f hbdd hlip hinv x = f x :=
  rfl

private lemma locallyIntegrable_of_ae_bounds {w : ℝ → ℝ} {c C : ℝ}
    (hw_meas : Measurable w) (hw_ae : ∀ᵐ x ∂volume, c ≤ w x ∧ w x ≤ C) :
    LocallyIntegrable w volume := by
  refine locallyIntegrable_iff.mpr fun k hk ↦ ?_
  refine Integrable.mono' (integrableOn_const (C := max |c| |C|) (hs := hk.measure_lt_top.ne))
    hw_meas.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_of_ae hw_ae] with t ⟨ht1, ht2⟩
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le c, le_max_left |c| |C|],
    by linarith [le_abs_self C, le_max_right |c| |C|]⟩

private lemma intervalIntegrable_of_locallyIntegrable {w : ℝ → ℝ}
    (hw_loc : LocallyIntegrable w volume) (a b : ℝ) : IntervalIntegrable w volume a b :=
  intervalIntegrable_iff.mpr ((hw_loc.integrableOn_isCompact isCompact_uIcc).mono_set
    uIoc_subset_uIcc)

private lemma ofIntegral_diff_bounds {w : ℝ → ℝ} {x₀ c C x y : ℝ}
    (hw_meas : Measurable w) (hw_ae : ∀ᵐ t ∂volume, c ≤ w t ∧ w t ≤ C) (hxy : x ≤ y) :
    c * (y - x) ≤ (x₀ + ∫ t in 0..y, w t) - (x₀ + ∫ t in 0..x, w t) ∧
      (x₀ + ∫ t in 0..y, w t) - (x₀ + ∫ t in 0..x, w t) ≤ C * (y - x) := by
  have hw_loc := locallyIntegrable_of_ae_bounds hw_meas hw_ae
  have hint0x := intervalIntegrable_of_locallyIntegrable hw_loc 0 x
  have hintxy := intervalIntegrable_of_locallyIntegrable hw_loc x y
  have hsub : (x₀ + ∫ t in 0..y, w t) - (x₀ + ∫ t in 0..x, w t) = ∫ t in x..y, w t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint0x hintxy]
    ring
  rw [hsub, intervalIntegral.integral_of_le hxy]
  have hconst_lo : Integrable (fun _ ↦ c) (volume.restrict (Ioc x y)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hconst_hi : Integrable (fun _ ↦ C) (volume.restrict (Ioc x y)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hmono_lo := integral_mono_ae hconst_lo hintxy.1
    ((ae_restrict_of_ae hw_ae).mono fun _ h ↦ h.1)
  have hmono_hi := integral_mono_ae hintxy.1 hconst_hi
    ((ae_restrict_of_ae hw_ae).mono fun _ h ↦ h.2)
  refine ⟨?_, ?_⟩
  · simpa [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxy), mul_comm] using hmono_lo
  · simpa [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxy), mul_comm] using hmono_hi

/-- Construct a `BiLipschitzLineHomeo` as the indefinite Lebesgue integral
$f(x) = x_0 + \int_0^x w(t)\,dt$ of a measurable speed $w : \mathbb{R} \to \mathbb{R}$ satisfying
$0 < c \le w(x) \le C$ almost everywhere. -/
@[expose]
noncomputable def ofIntegral {w : ℝ → ℝ} (x₀ : ℝ) {c C : ℝ} (hc : 0 < c)
    (hw_meas : Measurable w)
    (hw_ae : ∀ᵐ x ∂volume, c ≤ w x ∧ w x ≤ C) : BiLipschitzLineHomeo :=
  ofBounds (f := fun x ↦ x₀ + ∫ t in 0..x, w t) (c := c) (C := C) hc
    (fun _ _ hxy ↦ by exact (ofIntegral_diff_bounds hw_meas hw_ae hxy).1)
    (fun _ _ hxy ↦ by exact (ofIntegral_diff_bounds hw_meas hw_ae hxy).2)

/-- Evaluation formula for `BiLipschitzLineHomeo.ofIntegral`. -/
@[simp, grind =]
theorem ofIntegral_apply {w : ℝ → ℝ} (x₀ : ℝ) {c C : ℝ} (hc : 0 < c)
    (hw_meas : Measurable w) (hw_ae : ∀ᵐ x ∂volume, c ≤ w x ∧ w x ≤ C) (x : ℝ) :
    ofIntegral x₀ hc hw_meas hw_ae x = x₀ + ∫ t in 0..x, w t :=
  rfl

/-- Almost everywhere on $\mathbb{R}$, the derivative of `ofIntegral x₀ hc hw_meas hw_ae` equals
$w(x)$. -/
theorem ae_deriv_ofIntegral {w : ℝ → ℝ} (x₀ : ℝ) {c C : ℝ} (hc : 0 < c)
    (hw_meas : Measurable w) (hw_ae : ∀ᵐ x ∂volume, c ≤ w x ∧ w x ≤ C) :
    ∀ᵐ x ∂volume, deriv (ofIntegral x₀ hc hw_meas hw_ae) x = w x := by
  have hw_loc : LocallyIntegrable w volume := locallyIntegrable_of_ae_bounds hw_meas hw_ae
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hw_loc] with x hx
  exact ((hx 0).const_add x₀).deriv

/-! ### 3. Almost-everywhere differentiability, null sets, inverse derivative, and chain rule -/

/-- Every `f : BiLipschitzLineHomeo` is differentiable almost everywhere with respect to
Lebesgue measure. -/
theorem ae_differentiableAt (f : BiLipschitzLineHomeo) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ f x :=
  f.monotone.ae_differentiableAt

/-- Global two-sided linear difference bounds for `f : BiLipschitzLineHomeo`. -/
theorem exists_bounds (f : BiLipschitzLineHomeo) :
    ∃ c C : ℝ, 0 < c ∧ (∀ x y, x ≤ y → c * (y - x) ≤ f y - f x) ∧
      (∀ x y, x ≤ y → f y - f x ≤ C * (y - x)) := by
  obtain ⟨C₀, hlip⟩ := f.lipschitz_toFun
  obtain ⟨K₀, hinv⟩ := f.lipschitz_symm
  let K : ℝ≥0 := max K₀ 1
  have hK_pos : (0 : ℝ) < K := by positivity
  refine ⟨(K : ℝ)⁻¹, C₀, by positivity, fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hinv' : LipschitzWith K f.toHomeomorph.symm := hinv.weaken (le_max_left K₀ 1)
    have hdist := hinv'.dist_le_mul (f y) (f x)
    have hsy : f.toHomeomorph.symm (f y) = y := f.inv_apply_apply y
    have hsx : f.toHomeomorph.symm (f x) = x := f.inv_apply_apply x
    rw [hsy, hsx, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_of_nonneg (sub_nonneg.mpr (f.monotone hxy))] at hdist
    exact (inv_mul_le_iff₀ hK_pos).mpr hdist
  · have hdist := hlip.dist_le_mul y x
    rw [coe_toHomeomorph, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (f.monotone hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
    exact hdist

/-- For every `f : BiLipschitzLineHomeo`, there exist constants $0 < c \le C$ such that
$c \le f'(x) \le C$ almost everywhere. -/
theorem ae_deriv_bounds (f : BiLipschitzLineHomeo) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᵐ x ∂volume, c ≤ deriv f x ∧ deriv f x ≤ C := by
  obtain ⟨c, C, hc, hlo, hhi⟩ := f.exists_bounds
  refine ⟨c, C, hc, ?_⟩
  filter_upwards [f.ae_differentiableAt] with x hx
  have htend : Tendsto (slope f x) (𝓝[>] x) (𝓝 (deriv f x)) :=
    hx.hasDerivAt.tendsto_slope.mono_left (nhdsWithin_mono x fun _ hz ↦ ne_of_gt hz)
  refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_,
    le_of_tendsto_of_tendsto htend tendsto_const_nhds ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hy)]
    exact hlo x y hy.le
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hy)]
    exact hhi x y hy.le

/-- Almost everywhere on $\mathbb{R}$, the derivative of `f : BiLipschitzLineHomeo` is strictly
positive. -/
theorem ae_deriv_pos (f : BiLipschitzLineHomeo) :
    ∀ᵐ x ∂volume, 0 < deriv f x := by
  obtain ⟨c, _, hc, h⟩ := f.ae_deriv_bounds
  exact h.mono fun _ hx ↦ hc.trans_le hx.1

private lemma volume_image_eq_zero_of_lipschitz {g : ℝ → ℝ} (hg : ∃ C : ℝ≥0, LipschitzWith C g)
    {s : Set ℝ} (hs : volume s = 0) : volume (g '' s) = 0 := by
  obtain ⟨C, hC⟩ := hg
  have hle := hC.hausdorffMeasure_image_le zero_le_one s
  rw [hausdorffMeasure_real, hs, mul_zero, nonpos_iff_eq_zero] at hle
  exact hle

/-- A `BiLipschitzLineHomeo` preserves Lebesgue null sets under direct image:
$\mathrm{volume}(f(s)) = 0 \iff \mathrm{volume}(s) = 0$. -/
theorem volume_image_eq_zero_iff (f : BiLipschitzLineHomeo) (s : Set ℝ) :
    volume (f '' s) = 0 ↔ volume s = 0 := by
  refine ⟨fun hfs ↦ ?_, volume_image_eq_zero_of_lipschitz f.lipschitz_toFun⟩
  have hpre : (f⁻¹ : BiLipschitzLineHomeo) '' (f '' s) = s := by
    ext x
    simp only [mem_image]
    exact ⟨fun ⟨y, ⟨z, hzs, hyz⟩, hyx⟩ ↦ by rw [← hyx, ← hyz, f.inv_apply_apply]; exact hzs,
      fun hxs ↦ ⟨f x, ⟨x, hxs, rfl⟩, f.inv_apply_apply x⟩⟩
  rw [← hpre]
  exact volume_image_eq_zero_of_lipschitz f⁻¹.lipschitz_toFun hfs

/-- A `BiLipschitzLineHomeo` preserves Lebesgue null sets under preimage:
$\mathrm{volume}(f^{-1}(s)) = 0 \iff \mathrm{volume}(s) = 0$. -/
theorem volume_preimage_eq_zero_iff (f : BiLipschitzLineHomeo) (s : Set ℝ) :
    volume (f ⁻¹' s) = 0 ↔ volume s = 0 := by
  have hpre : f ⁻¹' s = (f⁻¹ : BiLipschitzLineHomeo) '' s := by
    ext x
    simp only [mem_preimage, mem_image]
    exact ⟨fun hx ↦ ⟨f x, hx, f.inv_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, f.apply_inv_apply]; exact hy⟩
  rw [hpre]
  exact f⁻¹.volume_image_eq_zero_iff s

/-- Almost-everywhere validity is invariant under precomposition by `f : BiLipschitzLineHomeo`. -/
theorem ae_comp_iff (f : BiLipschitzLineHomeo) {P : ℝ → Prop} :
    (∀ᵐ x ∂volume, P (f x)) ↔ (∀ᵐ y ∂volume, P y) := by
  simp only [ae_iff]
  exact f.volume_preimage_eq_zero_iff {y | ¬ P y}

/-- Almost everywhere on $\mathbb{R}$, the derivative of $f^{-1}$ at $y$ equals
$(f'(f^{-1}(y)))^{-1}$. -/
theorem ae_deriv_inv (f : BiLipschitzLineHomeo) :
    ∀ᵐ y ∂volume, deriv (f⁻¹ : BiLipschitzLineHomeo) y = (deriv f (f⁻¹ y))⁻¹ := by
  have hae : ∀ᵐ y ∂volume, DifferentiableAt ℝ f (f⁻¹ y) ∧ 0 < deriv f (f⁻¹ y) :=
    (f⁻¹.ae_comp_iff).mpr (f.ae_differentiableAt.and f.ae_deriv_pos)
  filter_upwards [hae] with y ⟨hdiff, hpos⟩
  exact (hdiff.hasDerivAt.of_local_left_inverse f⁻¹.continuous.continuousAt hpos.ne'
    (Eventually.of_forall f.apply_inv_apply)).deriv

/-- Almost everywhere on $\mathbb{R}$, $(f^{-1})'(f(x)) = (f'(x))^{-1}$. -/
theorem ae_deriv_inv_comp (f : BiLipschitzLineHomeo) :
    ∀ᵐ x ∂volume, deriv (f⁻¹ : BiLipschitzLineHomeo) (f x) = (deriv f x)⁻¹ := by
  filter_upwards [(f.ae_comp_iff).mpr f.ae_deriv_inv] with x hx
  simpa using hx

private lemma ae_differentiableAt_of_locallyLipschitz {g : ℝ → ℝ}
    (hg : LocallyLipschitzOn ⊤ g) : ∀ᵐ y ∂volume, DifferentiableAt ℝ g y := by
  have h_all : ∀ n : ℕ, ∀ᵐ y ∂volume, y ∈ Icc (-(n : ℝ)) n → DifferentiableAt ℝ g y := by
    intro n
    have hg' : LocallyLipschitzOn (Icc (-(n : ℝ)) n) g := hg.mono (subset_univ _)
    obtain ⟨K, hK⟩ := hg'.exists_lipschitzOnWith_of_compact isCompact_Icc
    filter_upwards [hK.ae_differentiableWithinAt_of_mem,
      volume.ae_ne (-(n : ℝ)), volume.ae_ne (n : ℝ)] with y hy hn1 hn2 hy_mem
    have hnhds : Icc (-(n : ℝ)) n ∈ 𝓝 y :=
      Icc_mem_nhds (lt_of_le_of_ne hy_mem.1 (Ne.symm hn1)) (lt_of_le_of_ne hy_mem.2 hn2)
    exact (hy hy_mem).differentiableAt hnhds
  filter_upwards [ae_all_iff.mpr h_all] with y hy
  obtain ⟨n, hn⟩ := exists_nat_ge |y|
  exact hy n (abs_le.mp hn)

/-- Almost-everywhere chain rule for composing any locally Lipschitz map $g : \mathbb{R} \to
\mathbb{R}$ with `f : BiLipschitzLineHomeo`. -/
theorem ae_deriv_comp_of_locallyLipschitz (f : BiLipschitzLineHomeo) {g : ℝ → ℝ}
    (hg : LocallyLipschitzOn ⊤ g) :
    ∀ᵐ x ∂volume, deriv (g ∘ f) x = deriv g (f x) * deriv f x := by
  have hg_ae : ∀ᵐ x ∂volume, DifferentiableAt ℝ g (f x) :=
    (f.ae_comp_iff).mpr (ae_differentiableAt_of_locallyLipschitz hg)
  filter_upwards [f.ae_differentiableAt, hg_ae] with x hfx hgfx
  exact deriv_comp x hgfx hfx

/-- Almost-everywhere chain rule for the group product $f * g$ in `BiLipschitzLineHomeo`. -/
theorem ae_deriv_mul (f g : BiLipschitzLineHomeo) :
    ∀ᵐ x ∂volume, deriv (f * g) x = deriv f (g x) * deriv g x := by
  have hf_ae : ∀ᵐ x ∂volume, DifferentiableAt ℝ f (g x) :=
    (g.ae_comp_iff).mpr f.ae_differentiableAt
  filter_upwards [g.ae_differentiableAt, hf_ae] with x hgx hfgx
  rw [coe_mul]
  exact deriv_comp x hfgx hgx

/-! ### 4. Whole-line change of variables and $L^p$ invariance -/

/-- Pushing Lebesgue measure weighted by `ENNReal.ofReal (deriv f x)` forward along
`f : BiLipschitzLineHomeo` recovers Lebesgue measure on $\mathbb{R}$. -/
theorem map_volume_withDensity_deriv (f : BiLipschitzLineHomeo) :
    Measure.map f (volume.withDensity (fun x ↦ ENNReal.ofReal (deriv f x))) = volume := by
  -- Step 1: Exhaust $\mathbb{R}$ by compact intervals $A_n = [-n, n]$ and $B_n = [f(-n), f(n)]$.
  let w : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (deriv f x)
  let A : ℕ → Set ℝ := fun n ↦ Icc (-(n : ℝ)) n
  let B : ℕ → Set ℝ := fun n ↦ Icc (f (-(n : ℝ))) (f n)
  have hA_mono : Monotone A := fun _ _ hmn ↦
    Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn)
  have hB_mono : Monotone B := fun _ _ hmn ↦
    Icc_subset_Icc (f.monotone (neg_le_neg (Nat.cast_le.mpr hmn)))
      (f.monotone (Nat.cast_le.mpr hmn))
  have hA_union : ⋃ n : ℕ, A n = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn⟩
  have hB_union : ⋃ n : ℕ, B n = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨x, rfl⟩ := f.surjective y
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.mpr ⟨n, f.monotone (abs_le.mp hn).1, f.monotone (abs_le.mp hn).2⟩
  have hpreB (n : ℕ) : f ⁻¹' B n = A n := by
    ext x
    simp only [mem_preimage, mem_Icc, A, B]
    exact and_congr (f.strictMono.le_iff_le) (f.strictMono.le_iff_le)
  -- Step 2: Prove the pushforward identity on each compact interval $A_n$ via AC substitution.
  obtain ⟨C, hlip⟩ := f.lipschitz_toFun
  have hmap_n (n : ℕ) :
      Measure.map f ((volume.withDensity w).restrict (A n)) = volume.restrict (B n) := by
    have hab : -(n : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlip_n : LipschitzOnWith C f (uIcc (-(n : ℝ)) n) := hlip.lipschitzOnWith
    have hac : AbsolutelyContinuousOnInterval f (-(n : ℝ)) n :=
      hlip_n.absolutelyContinuousOnInterval
    rw [restrict_withDensity measurableSet_Icc]
    exact hac.map_withDensity_deriv_of_monotoneOn hab (f.monotone.monotoneOn (A n))
  -- Step 3: Pass to the whole line by monotone convergence of measures from below.
  ext s hs
  rw [Measure.map_apply f.measurable hs]
  have hμ_iUnion :
      (volume.withDensity w) (f ⁻¹' s) = ⨆ n : ℕ, (volume.withDensity w) (f ⁻¹' s ∩ A n) := by
    have hmono : Monotone fun n : ℕ ↦ f ⁻¹' s ∩ A n :=
      fun _ _ hmn ↦ inter_subset_inter_right _ (hA_mono hmn)
    rw [← hmono.measure_iUnion, ← inter_iUnion, hA_union, inter_univ]
  have hvol_iUnion : volume s = ⨆ n : ℕ, volume (s ∩ B n) := by
    have hmono : Monotone fun n : ℕ ↦ s ∩ B n :=
      fun _ _ hmn ↦ inter_subset_inter_right _ (hB_mono hmn)
    rw [← hmono.measure_iUnion, ← inter_iUnion, hB_union, inter_univ]
  rw [hμ_iUnion, hvol_iUnion]
  refine iSup_congr fun n ↦ ?_
  have hsB : MeasurableSet (s ∩ B n) := hs.inter measurableSet_Icc
  have h1 : (volume.withDensity w) (f ⁻¹' s ∩ A n) =
      ((volume.withDensity w).restrict (A n)) (f ⁻¹' (s ∩ B n)) := by
    rw [Measure.restrict_apply (f.measurable hsB), preimage_inter, hpreB n, inter_assoc, inter_self]
  rw [h1, ← Measure.map_apply f.measurable hsB, hmap_n n, Measure.restrict_apply hsB,
    inter_assoc, inter_self]

/-- Pushing Lebesgue measure forward along `f : BiLipschitzLineHomeo` gives Lebesgue measure
weighted by `ENNReal.ofReal (deriv (f⁻¹) y)`. -/
theorem map_volume_eq_withDensity_deriv_inv (f : BiLipschitzLineHomeo) :
    Measure.map f volume =
      volume.withDensity (fun y ↦ ENNReal.ofReal (deriv (f⁻¹ : BiLipschitzLineHomeo) y)) := by
  have h := map_volume_withDensity_deriv f⁻¹
  have hmap := congrArg (Measure.map f) h
  rw [Measure.map_map f.measurable f⁻¹.measurable] at hmap
  have hcomp : ((f : ℝ → ℝ) ∘ (f⁻¹ : BiLipschitzLineHomeo)) = id := funext f.apply_inv_apply
  rw [hcomp, Measure.map_id] at hmap
  exact hmap.symm

/-- Extended-valued Lebesgue change-of-variables formula on $\mathbb{R}$ for
`f : BiLipschitzLineHomeo`, without measurability assumptions on $h : \mathbb{R} \to
\mathbb{R}_{\ge 0}^\infty$. -/
theorem lintegral_comp_mul_deriv (f : BiLipschitzLineHomeo) (h : ℝ → ℝ≥0∞) :
    ∫⁻ x, h (f x) * ENNReal.ofReal (deriv f x) = ∫⁻ y, h y := by
  conv_rhs => rw [← map_volume_withDensity_deriv f]
  rw [f.measurableEmbedding.lintegral_map,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume
      (measurable_deriv f).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  dsimp only [Pi.mul_apply]
  simp_rw [mul_comm (h (f _))]

/-- Bochner integral change-of-variables formula on $\mathbb{R}$ for `f : BiLipschitzLineHomeo`
and an arbitrary normed-space-valued integrand $h : \mathbb{R} \to F$. -/
theorem integral_comp_mul_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : BiLipschitzLineHomeo) (h : ℝ → F) :
    ∫ x, deriv f x • h (f x) = ∫ y, h y := by
  conv_rhs => rw [← map_volume_withDensity_deriv f]
  rw [f.measurableEmbedding.integral_map,
    integral_withDensity_eq_integral_toReal_smul₀
      (measurable_deriv f).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [f.ae_deriv_pos] with x hx
  rw [ENNReal.toReal_ofReal hx.le]

/-- Real-valued scalar multiplication form of the Bochner change-of-variables formula on
$\mathbb{R}$ for `f : BiLipschitzLineHomeo`. -/
theorem integral_comp_mul_deriv_real (f : BiLipschitzLineHomeo) (h : ℝ → ℝ) :
    ∫ x, h (f x) * deriv f x = ∫ y, h y := by
  simpa [smul_eq_mul, mul_comm] using integral_comp_mul_deriv f h

private lemma aestronglyMeasurable_comp_iff (f : BiLipschitzLineHomeo) {h : ℝ → ℝ} :
    AEStronglyMeasurable (h ∘ f) volume ↔ AEStronglyMeasurable h volume := by
  refine ⟨fun hcomp ↦ ?_, fun hh ↦ ?_⟩
  · obtain ⟨g, hg_meas, h_ae⟩ := hcomp
    have h_ae' : (h ∘ f) ∘ (f⁻¹ : BiLipschitzLineHomeo) =ᵐ[volume]
        g ∘ (f⁻¹ : BiLipschitzLineHomeo) := (f⁻¹.ae_comp_iff).mpr h_ae
    have heq : (h ∘ f) ∘ (f⁻¹ : BiLipschitzLineHomeo) = h :=
      funext fun y ↦ congrArg h (f.apply_inv_apply y)
    rw [heq] at h_ae'
    exact ⟨g ∘ (f⁻¹ : BiLipschitzLineHomeo), hg_meas.comp_measurable f⁻¹.measurable, h_ae'⟩
  · obtain ⟨g, hg_meas, h_ae⟩ := hh
    exact ⟨g ∘ f, hg_meas.comp_measurable f.measurable, (f.ae_comp_iff).mpr h_ae⟩

private lemma lintegral_rpow_eNorm_comp_lt_top_iff (f : BiLipschitzLineHomeo) (h : ℝ → ℝ)
    (q : ℝ) :
    (∫⁻ x, ‖h (f x)‖ₑ ^ q < ⊤) ↔ (∫⁻ y, ‖h y‖ₑ ^ q < ⊤) := by
  obtain ⟨c, C, hc, hderiv_ae⟩ := f.ae_deriv_bounds
  rw [← f.lintegral_comp_mul_deriv fun y ↦ ‖h y‖ₑ ^ q]
  have hlo_int : ENNReal.ofReal c * ∫⁻ x, ‖h (f x)‖ₑ ^ q ≤
      ∫⁻ x, ‖h (f x)‖ₑ ^ q * ENNReal.ofReal (deriv f x) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
    refine lintegral_mono_ae (hderiv_ae.mono fun x hx ↦ ?_)
    rw [mul_comm (ENNReal.ofReal c)]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hx.1) bot_le
  have hhi_int : ∫⁻ x, ‖h (f x)‖ₑ ^ q * ENNReal.ofReal (deriv f x) ≤
      ENNReal.ofReal C * ∫⁻ x, ‖h (f x)‖ₑ ^ q := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne]
    refine lintegral_mono_ae (hderiv_ae.mono fun x hx ↦ ?_)
    rw [mul_comm (ENNReal.ofReal C)]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hx.2) bot_le
  refine ⟨fun hfin ↦ hhi_int.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin),
    fun hfin ↦ ?_⟩
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  have hmul_top : ENNReal.ofReal c * ∫⁻ x, ‖h (f x)‖ₑ ^ q = ⊤ := by
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
  exact hfin.ne (top_unique (hmul_top ▸ hlo_int))

/-- Invariance of $L^p(\mathbb{R})$ membership ($1 \le p \le \infty$) under composition with
`f : BiLipschitzLineHomeo`. -/
theorem memLp_comp_iff (f : BiLipschitzLineHomeo) {h : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemLp (h ∘ f) p volume ↔ MemLp h p volume := by
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [memLp_iff, memLp_iff]
  by_cases hmeas : AEStronglyMeasurable h volume
  · have hmeas_comp : AEStronglyMeasurable (h ∘ f) volume :=
      (aestronglyMeasurable_comp_iff f).mpr hmeas
    rcases eq_or_ne p ∞ with rfl | hp_top
    · rw [eLpNorm_exponent_top hmeas_comp, eLpNorm_exponent_top hmeas,
        eLpNormEssSup_eq_essSup_eNorm, eLpNormEssSup_eq_essSup_eNorm,
        essSup_eq_sInf, essSup_eq_sInf]
      have hset : {a : ℝ≥0∞ | volume {x | a < ‖(h ∘ f) x‖ₑ} = 0} =
          {a : ℝ≥0∞ | volume {y | a < ‖h y‖ₑ} = 0} := by
        ext a
        simpa [mem_ofPred_eq] using f.volume_preimage_eq_zero_iff {y | a < ‖h y‖ₑ}
      rw [hset]
    · have hq_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_top hmeas_comp,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_top hmeas]
      have hinv_pos : 0 < 1 / p.toReal := one_div_pos.mpr hq_pos
      rw [ENNReal.rpow_lt_top_iff_of_pos hinv_pos, ENNReal.rpow_lt_top_iff_of_pos hinv_pos]
      exact lintegral_rpow_eNorm_comp_lt_top_iff f h p.toReal
  · have hmeas_comp : ¬ AEStronglyMeasurable (h ∘ f) volume :=
      fun hmc ↦ hmeas ((aestronglyMeasurable_comp_iff f).mp hmc)
    simp [eLpNorm_of_not_aestronglyMeasurable, hmeas, hmeas_comp]

/-! ### 5. Positive and negative witnesses -/

private lemma abs_sin_sub_sin_le {x y : ℝ} (hxy : x ≤ y) :
    |Real.sin y - Real.sin x| ≤ y - x := by
  have hsin : |Real.sin y - Real.sin x| ≤ |y - x| := by
    simpa [Real.dist_eq] using LipschitzWith.dist_le_mul Real.lipschitzWith_sin y x
  rwa [abs_of_nonneg (sub_nonneg.mpr hxy)] at hsin

/-- Concrete bi-Lipschitz line homeomorphism $x \mapsto 2x + \sin x$. -/
@[expose]
noncomputable def twoMulAddSin : BiLipschitzLineHomeo :=
  BiLipschitzLineHomeo.ofBounds (f := fun x ↦ 2 * x + Real.sin x) (c := 1) (C := 3)
    zero_lt_one
    (fun _ _ hxy ↦ by linarith [(abs_le.mp (abs_sin_sub_sin_le hxy)).1])
    (fun _ _ hxy ↦ by linarith [(abs_le.mp (abs_sin_sub_sin_le hxy)).2])

/-- Evaluation formula for `twoMulAddSin`. -/
@[simp, grind =]
theorem twoMulAddSin_apply (x : ℝ) : twoMulAddSin x = 2 * x + Real.sin x :=
  rfl

/-- Concrete positive witness: $x \mapsto 2x + \sin x$ defines an element of
`BiLipschitzLineHomeo`. -/
theorem exists_biLipschitzLineHomeo_two_mul_add_sin :
    ∃ f : BiLipschitzLineHomeo, ∀ x, f x = 2 * x + Real.sin x :=
  ⟨twoMulAddSin, twoMulAddSin_apply⟩

/-- The cubic map $x \mapsto x^3$ as a homeomorphism $\mathbb{R} \simeq_t \mathbb{R}$. -/
@[expose]
noncomputable def cubeHomeomorph : ℝ ≃ₜ ℝ :=
  let hbot : Tendsto (fun x : ℝ ↦ x ^ 3) atBot atBot :=
    (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_neg_atBot_atTop)).congr
      fun x ↦ by dsimp only [Function.comp_apply]; ring
  (StrictMono.orderIsoOfSurjective (fun x : ℝ ↦ x ^ 3) (Odd.strictMono_pow ⟨1, rfl⟩)
    ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 3).surjective
      (tendsto_pow_atTop (by norm_num : 3 ≠ 0)) hbot)).toHomeomorph

/-- Evaluation formula for `cubeHomeomorph`. -/
@[simp, grind =]
theorem cubeHomeomorph_apply (x : ℝ) : cubeHomeomorph x = x ^ 3 :=
  rfl

/-- `cubeHomeomorph` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_cubeHomeomorph : StrictMono cubeHomeomorph :=
  Odd.strictMono_pow ⟨1, rfl⟩

/-- Concrete negative witness: $x \mapsto x^3$ does not belong to `BiLipschitzLineHomeo`. -/
theorem not_exists_biLipschitzLineHomeo_cube :
    ¬ ∃ f : BiLipschitzLineHomeo, ∀ x, f x = x ^ 3 := by
  rintro ⟨f, hf⟩
  obtain ⟨C, hlip⟩ := f.lipschitz_toFun
  obtain ⟨n, hn⟩ := exists_nat_ge ((C : ℝ) + 1)
  have hn1 : (1 : ℝ) ≤ n := by linarith [show (0 : ℝ) ≤ C from C.2]
  have hdist := hlip.dist_le_mul (n : ℝ) 0
  rw [coe_toHomeomorph, hf n, hf 0, Real.dist_eq, Real.dist_eq, zero_pow (by norm_num), sub_zero,
    sub_zero, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hdist
  have hsq : (n : ℝ) ^ 2 ≤ C := by nlinarith
  have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  linarith

/-- Concrete negative witness: `cubeHomeomorph` is a strictly increasing homeomorphism of
$\mathbb{R}$ that does not underlie any `BiLipschitzLineHomeo`. -/
theorem exists_strictMono_homeomorph_not_biLipschitzLineHomeo :
    ∃ h : ℝ ≃ₜ ℝ, StrictMono h ∧ ¬ ∃ f : BiLipschitzLineHomeo, f.toHomeomorph = h := by
  refine ⟨cubeHomeomorph, strictMono_cubeHomeomorph, ?_⟩
  rintro ⟨f, hf⟩
  exact not_exists_biLipschitzLineHomeo_cube ⟨f, fun x ↦ by
    rw [← coe_toHomeomorph, hf, cubeHomeomorph_apply]⟩

end BiLipschitzLineHomeo

end PaperLib.MeasureTheory
