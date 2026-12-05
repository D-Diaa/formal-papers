/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.Geometric.RealField
public import Mathlib.Analysis.Complex.Basic

/-!
# Geometric Complex Field `GeomComplex`

This module constructs the geometric complex field `GeometricCalculus.GeomComplex := GeomReal ×
GeomReal` (`z = e^a ⊕ i_G ⊙ e^b`), equipping it with complete densely normed field, `GeomReal`-
algebra, and `ℝ`-algebra structures, exponential/logarithmic ring, homeomorphic, and isometric
equivalences with `ℂ`, the geometric complex absolute value `GeomComplex.geomAbs`, and concrete
arithmetic witnesses.

## Main declarations

* `GeometricCalculus.GeomComplex`, `GeomComplex.I`, `GeomComplex.ofGeomReal`,
  `GeomComplex.ofComplex`, `GeomComplex.toComplex`, `GeomComplex.expComplexEquiv`,
  `GeomComplex.expComplexHomeo`, `GeomComplex.expComplexIsometry`.
* `GeomComplex.geomAbs`, `GeomComplex.one_le_geomAbs`, `GeomComplex.geomAbs_pos`,
  `GeomComplex.geomAbs_zero`, `GeomComplex.geomAbs_neg`, `GeomComplex.geomAbs_add_le`,
  `GeomComplex.geomAbs_ofComplex`.
* `GeometricCalculus.geomReal_geomComplex_arith_witnesses`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace GeometricCalculus

/-! ### Geometric Complex Field `GeomComplex` -/

/-- A geometric complex number `z = e^a ⊕ i_G ⊙ e^b`, represented as a pair `(re, im)` in
`GeomReal`. -/
@[ext]
structure GeomComplex where
  /-- The geometric real coordinate. -/
  re : GeomReal
  /-- The geometric imaginary coordinate. -/
  im : GeomReal

namespace GeomComplex

/-- The geometric imaginary unit `i_G = (0_G, 1_G) = (1, e)`. -/
def I : GeomComplex := ⟨0, 1⟩

/-- Inclusion of `GeomReal` into `GeomComplex` along the real coordinate. -/
def ofGeomReal (x : GeomReal) : GeomComplex := ⟨x, 0⟩

/-- Exponential transfer map `ℂ → GeomComplex` sending `a + i b` to `(e^a, e^b)`. -/
def ofComplex (z : ℂ) : GeomComplex := ⟨GeomReal.ofReal z.re, GeomReal.ofReal z.im⟩

/-- Logarithmic inverse map `GeomComplex → ℂ` sending `(x, y)` to `log x + i log y`. -/
def toComplex (z : GeomComplex) : ℂ := ⟨z.re.toReal, z.im.toReal⟩

@[simp]
theorem toComplex_ofComplex (z : ℂ) : (ofComplex z).toComplex = z := by
  apply Complex.ext <;> simp [ofComplex, toComplex]

@[simp]
theorem ofComplex_toComplex (z : GeomComplex) : ofComplex z.toComplex = z := by
  ext <;> simp [ofComplex, toComplex]

/-- Injectivity of `GeomComplex.toComplex`. -/
theorem toComplex_injective : Function.Injective toComplex := by
  intro z w h
  simpa using congrArg ofComplex h

/-- Injectivity of `GeomComplex.ofComplex`. -/
theorem ofComplex_injective : Function.Injective ofComplex := by
  intro z w h
  simpa using congrArg toComplex h

/-- Geometric complex zero `(0_G, 0_G)`. -/
instance : Zero GeomComplex := ⟨⟨0, 0⟩⟩

/-- Geometric complex one `(1_G, 0_G)`. -/
instance : One GeomComplex := ⟨⟨1, 0⟩⟩

/-- Componentwise geometric addition on `GeomComplex`. -/
instance : Add GeomComplex := ⟨fun z w ↦ ⟨z.re + w.re, z.im + w.im⟩⟩

/-- Componentwise geometric negation on `GeomComplex`. -/
instance : Neg GeomComplex := ⟨fun z ↦ ⟨-z.re, -z.im⟩⟩

/-- Componentwise geometric subtraction on `GeomComplex`. -/
instance : Sub GeomComplex := ⟨fun z w ↦ ⟨z.re - w.re, z.im - w.im⟩⟩

/-- Geometric complex multiplication transferred from `ℂ`. -/
instance : Mul GeomComplex :=
  ⟨fun z w ↦ ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩

/-- Geometric complex multiplicative inverse transferred from `ℂ`. -/
instance : Inv GeomComplex :=
  ⟨fun z ↦
    let d := z.re * z.re + z.im * z.im
    ⟨z.re / d, -z.im / d⟩⟩

@[simp] theorem re_zero : (0 : GeomComplex).re = 0 := rfl

@[simp] theorem im_zero : (0 : GeomComplex).im = 0 := rfl

@[simp] theorem re_one : (1 : GeomComplex).re = 1 := rfl

@[simp] theorem im_one : (1 : GeomComplex).im = 0 := rfl

@[simp] theorem re_add (z w : GeomComplex) : (z + w).re = z.re + w.re := rfl

@[simp] theorem im_add (z w : GeomComplex) : (z + w).im = z.im + w.im := rfl

@[simp] theorem re_neg (z : GeomComplex) : (-z).re = -z.re := rfl

@[simp] theorem im_neg (z : GeomComplex) : (-z).im = -z.im := rfl

@[simp] theorem re_sub (z w : GeomComplex) : (z - w).re = z.re - w.re := rfl

@[simp] theorem im_sub (z w : GeomComplex) : (z - w).im = z.im - w.im := rfl

@[simp] theorem re_mul (z w : GeomComplex) : (z * w).re = z.re * w.re - z.im * w.im := rfl

@[simp] theorem im_mul (z w : GeomComplex) : (z * w).im = z.re * w.im + z.im * w.re := rfl

@[simp] theorem re_I : I.re = 0 := rfl

@[simp] theorem im_I : I.im = 1 := rfl

@[simp] theorem re_ofGeomReal (x : GeomReal) : (ofGeomReal x).re = x := rfl

@[simp] theorem im_ofGeomReal (x : GeomReal) : (ofGeomReal x).im = 0 := rfl

@[simp] theorem re_ofComplex (z : ℂ) : (ofComplex z).re = GeomReal.ofReal z.re := rfl

@[simp] theorem im_ofComplex (z : ℂ) : (ofComplex z).im = GeomReal.ofReal z.im := rfl

@[simp] theorem toComplex_zero : (0 : GeomComplex).toComplex = 0 := by
  apply Complex.ext <;> simp [toComplex]

@[simp] theorem toComplex_one : (1 : GeomComplex).toComplex = 1 := by
  apply Complex.ext <;> simp [toComplex]

@[simp] theorem toComplex_add (z w : GeomComplex) :
    (z + w).toComplex = z.toComplex + w.toComplex := by apply Complex.ext <;> simp [toComplex]

@[simp] theorem toComplex_neg (z : GeomComplex) : (-z).toComplex = -z.toComplex := by
  apply Complex.ext <;> simp [toComplex]

@[simp] theorem toComplex_sub (z w : GeomComplex) :
    (z - w).toComplex = z.toComplex - w.toComplex := by apply Complex.ext <;> simp [toComplex]

@[simp] theorem toComplex_mul (z w : GeomComplex) :
    (z * w).toComplex = z.toComplex * w.toComplex := by
  apply Complex.ext <;> simp [toComplex, Complex.mul_re, Complex.mul_im]

@[simp]
theorem toComplex_inv (z : GeomComplex) : (z⁻¹).toComplex = (z.toComplex)⁻¹ := by
  apply Complex.ext
  · change (z.re / (z.re * z.re + z.im * z.im)).toReal = (z.toComplex)⁻¹.re
    rw [Complex.inv_re, Complex.normSq_apply]
    simp [toComplex, div_eq_mul_inv]
  · change (-z.im / (z.re * z.re + z.im * z.im)).toReal = (z.toComplex)⁻¹.im
    rw [Complex.inv_im, Complex.normSq_apply]
    simp [toComplex, div_eq_mul_inv, neg_mul]

/-- Field structure on `GeomComplex`, transferred from `ℂ` via `toComplex`. -/
instance : Field GeomComplex where
  add := (· + ·); zero := 0; neg := (- ·); sub := (· - ·); mul := (· * ·); one := 1; inv := (·⁻¹)
  add_assoc _ _ _ := toComplex_injective (by simp [add_assoc])
  zero_add _ := toComplex_injective (by simp)
  add_zero _ := toComplex_injective (by simp)
  neg_add_cancel _ := toComplex_injective (by simp)
  add_comm _ _ := toComplex_injective (by simp [add_comm])
  sub_eq_add_neg _ _ := toComplex_injective (by simp [sub_eq_add_neg])
  mul_assoc _ _ _ := toComplex_injective (by simp [mul_assoc])
  one_mul _ := toComplex_injective (by simp)
  mul_one _ := toComplex_injective (by simp)
  zero_mul _ := toComplex_injective (by simp)
  mul_zero _ := toComplex_injective (by simp)
  left_distrib _ _ _ := toComplex_injective (by simp [mul_add])
  right_distrib _ _ _ := toComplex_injective (by simp [add_mul])
  mul_comm _ _ := toComplex_injective (by simp [mul_comm])
  exists_pair_ne := ⟨0, 1, fun h ↦ by have h0 := congrArg toComplex h; simp at h0⟩
  mul_inv_cancel a ha := toComplex_injective (by
    have ha' : a.toComplex ≠ 0 := fun h ↦ ha (toComplex_injective (by simpa using h))
    simp [mul_inv_cancel₀ ha'])
  inv_zero := toComplex_injective (by simp)
  nsmul := nsmulRec; zsmul := zsmulRec; npow := npowRec; zpow := zpowRec; nnqsmul := _; qsmul := _

@[simp]
theorem toComplex_div (z w : GeomComplex) : (z / w).toComplex = z.toComplex / w.toComplex := by
  rw [div_eq_mul_inv, toComplex_mul, toComplex_inv, div_eq_mul_inv]

/-- Geometric complex norm `‖z‖ = ‖toComplex z‖`. -/
instance : Norm GeomComplex := ⟨fun z ↦ ‖z.toComplex‖⟩

/-- Definitional formula `‖z‖ = ‖z.toComplex‖`. -/
theorem norm_def (z : GeomComplex) : ‖z‖ = ‖z.toComplex‖ := rfl

@[simp] theorem norm_ofComplex (z : ℂ) : ‖ofComplex z‖ = ‖z‖ := by simp [norm_def]

@[simp]
theorem norm_ofGeomReal (x : GeomReal) : ‖ofGeomReal x‖ = ‖x‖ := by
  rw [norm_def, show (ofGeomReal x).toComplex = (x.toReal : ℂ) by
    apply Complex.ext <;> simp [toComplex], Complex.norm_real, Real.norm_eq_abs,
    GeomReal.norm_eq_abs_toReal]

/-- Geometric complex metric induced from `ℂ` via `toComplex`. -/
instance : MetricSpace GeomComplex :=
  MetricSpace.induced toComplex toComplex_injective inferInstance

@[simp]
theorem dist_ofComplex (z w : ℂ) : dist (ofComplex z) (ofComplex w) = dist z w := by
  change dist (ofComplex z).toComplex (ofComplex w).toComplex = dist z w
  simp

/-- Normed field structure on `GeomComplex`. -/
instance : NormedField GeomComplex where
  dist_eq x y := by
    change dist x.toComplex y.toComplex = ‖(-x + y).toComplex‖
    rw [toComplex_add, toComplex_neg, dist_eq_norm, neg_add_eq_sub, norm_sub_rev]
  norm_mul a b := by
    rw [norm_def, toComplex_mul, norm_mul, norm_def, norm_def]

/-- Densely normed field instance on `GeomComplex`. -/
instance : DenselyNormedField GeomComplex where
  lt_norm_lt x y hx hxy :=
    let ⟨z, hz⟩ := DenselyNormedField.lt_norm_lt (α := ℂ) x y hx hxy
    ⟨ofComplex z, by simpa using hz⟩

private theorem toComplex_isometry : Isometry toComplex :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Completeness of `GeomComplex` under the logarithmic metric transferred from `ℂ`. -/
instance : CompleteSpace GeomComplex := by
  have h : IsUniformEmbedding toComplex := toComplex_isometry.isUniformEmbedding
  exact (completeSpace_congr (e := ⟨toComplex, ofComplex, ofComplex_toComplex,
    toComplex_ofComplex⟩) h).mpr inferInstance

/-- Real scalar multiplication on `GeomComplex`. -/
instance : SMul ℝ GeomComplex := ⟨fun r z ↦ ⟨r • z.re, r • z.im⟩⟩

@[simp] theorem re_smul_real (r : ℝ) (z : GeomComplex) : (r • z).re = r • z.re := rfl

@[simp] theorem im_smul_real (r : ℝ) (z : GeomComplex) : (r • z).im = r • z.im := rfl

@[simp]
theorem toComplex_smul_real (r : ℝ) (z : GeomComplex) : (r • z).toComplex = r • z.toComplex := by
  apply Complex.ext <;> simp [toComplex]

/-- `GeomReal`-scalar multiplication on `GeomComplex`. -/
instance : SMul GeomReal GeomComplex := ⟨fun x z ↦ ⟨x * z.re, x * z.im⟩⟩

@[simp] theorem re_smul_geomReal (x : GeomReal) (z : GeomComplex) : (x • z).re = x * z.re := rfl

@[simp] theorem im_smul_geomReal (x : GeomReal) (z : GeomComplex) : (x • z).im = x * z.im := rfl

@[simp]
theorem toComplex_smul_geomReal (x : GeomReal) (z : GeomComplex) :
    (x • z).toComplex = x.toReal • z.toComplex := by
  apply Complex.ext <;> simp [toComplex]

/-- `GeomReal`-algebra structure on `GeomComplex` via `ofGeomReal`. -/
instance : Algebra GeomReal GeomComplex where
  smul := (· • ·)
  algebraMap :=
    { toFun := ofGeomReal
      map_one' := by ext <;> simp
      map_mul' _ _ := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' _ _ := by ext <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := by ext <;> simp

@[simp]
theorem algebraMap_geomReal_apply (x : GeomReal) :
    algebraMap GeomReal GeomComplex x = ofGeomReal x := rfl

/-- `ℝ`-algebra structure on `GeomComplex` via `r ↦ ofGeomReal (GeomReal.ofReal r)`. -/
instance : Algebra ℝ GeomComplex where
  smul := (· • ·)
  algebraMap :=
    { toFun r := ofGeomReal (GeomReal.ofReal r)
      map_one' := by ext <;> simp
      map_mul' _ _ := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' _ _ := by ext <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' r z := toComplex_injective (by
    change (r • z).toComplex = (ofGeomReal (GeomReal.ofReal r) * z).toComplex
    rw [toComplex_smul_real, toComplex_mul,
      show (ofGeomReal (GeomReal.ofReal r)).toComplex = (r : ℂ) by
        apply Complex.ext <;> simp [toComplex],
      Complex.real_smul])

@[simp]
theorem algebraMap_real_apply (r : ℝ) :
    algebraMap ℝ GeomComplex r = ofGeomReal (GeomReal.ofReal r) := rfl

/-- Scalar tower compatibility `ℝ → GeomReal → GeomComplex`. -/
instance : IsScalarTower ℝ GeomReal GeomComplex where
  smul_assoc r x z := by ext <;> simp

/-- Normed `GeomReal`-algebra structure on `GeomComplex`. -/
instance : NormedAlgebra GeomReal GeomComplex where
  norm_smul_le x z := by
    rw [norm_def, toComplex_smul_geomReal, norm_smul, Real.norm_eq_abs,
      ← GeomReal.norm_eq_abs_toReal, norm_def]

/-- Normed `ℝ`-algebra structure on `GeomComplex`. -/
instance : NormedAlgebra ℝ GeomComplex where
  norm_smul_le r z := by rw [norm_def, toComplex_smul_real, norm_smul, norm_def]

/-- Ring isomorphism `ℂ ≃+* GeomComplex` given by `ofComplex` and `toComplex`. -/
def expComplexEquiv : ℂ ≃+* GeomComplex where
  toFun := ofComplex
  invFun := toComplex
  left_inv := toComplex_ofComplex
  right_inv := ofComplex_toComplex
  map_mul' _ _ := toComplex_injective (by simp)
  map_add' _ _ := toComplex_injective (by simp)

@[simp] theorem expComplexEquiv_apply (z : ℂ) : expComplexEquiv z = ofComplex z := rfl

@[simp] theorem expComplexEquiv_symm_apply (z : GeomComplex) :
    expComplexEquiv.symm z = z.toComplex := rfl

/-- Homeomorphism `ℂ ≃ₜ GeomComplex` given by `ofComplex` and `toComplex`. -/
def expComplexHomeo : ℂ ≃ₜ GeomComplex where
  toEquiv := expComplexEquiv.toEquiv
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro z
    rw [Metric.continuousAt_iff]
    exact fun ε hε ↦ ⟨ε, hε, fun {w} h ↦ by simpa [dist_ofComplex] using h⟩
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro z
    rw [Metric.continuousAt_iff]
    exact fun ε hε ↦ ⟨ε, hε, fun {w} h ↦ h⟩

@[simp] theorem expComplexHomeo_apply (z : ℂ) : expComplexHomeo z = ofComplex z := rfl

@[simp] theorem expComplexHomeo_symm_apply (z : GeomComplex) :
    expComplexHomeo.symm z = z.toComplex := rfl

/-- `GeomComplex.ofComplex` is an isometry `ℂ → GeomComplex`. -/
theorem expComplexIsometry : Isometry GeomComplex.ofComplex :=
  Isometry.of_dist_eq dist_ofComplex

/-- Geometric complex absolute value `|z|_G = exp ‖z‖` in `ℝ`. -/
def geomAbs (z : GeomComplex) : ℝ := Real.exp ‖z‖

theorem geomAbs_def (z : GeomComplex) : z.geomAbs = Real.exp ‖z‖ := rfl

/-- Every geometric complex absolute value satisfies `1 ≤ |z|_G`. -/
theorem one_le_geomAbs (z : GeomComplex) : 1 ≤ z.geomAbs := by
  rw [geomAbs_def]
  exact Real.one_le_exp (norm_nonneg z)

/-- Positivity of the geometric complex absolute value `0 < |z|_G`. -/
theorem geomAbs_pos (z : GeomComplex) : 0 < z.geomAbs :=
  zero_lt_one.trans_le (one_le_geomAbs z)

@[simp] theorem geomAbs_zero : (0 : GeomComplex).geomAbs = 1 := by simp [geomAbs_def]

@[simp] theorem geomAbs_neg (z : GeomComplex) : (-z).geomAbs = z.geomAbs := by simp [geomAbs_def]

/-- Geometric triangle inequality `|z ⊕ w|_G ≤ |z|_G * |w|_G` on `GeomComplex`. -/
theorem geomAbs_add_le (z w : GeomComplex) : (z + w).geomAbs ≤ z.geomAbs * w.geomAbs := by
  rw [geomAbs_def, geomAbs_def, geomAbs_def, ← Real.exp_add]
  exact Real.exp_le_exp.2 (norm_add_le z w)

@[simp] theorem geomAbs_ofComplex (z : ℂ) : (ofComplex z).geomAbs = Real.exp ‖z‖ := by
  simp [geomAbs_def]

end GeomComplex

/-- Arithmetic witness in `GeomReal` and `GeomComplex`: `ofReal 2 + ofReal 3 = ofReal 5`,
`ofReal 2 * ofReal 3 = ofReal 6`, and `GeomComplex.I ^ 2 = -1`. -/
theorem geomReal_geomComplex_arith_witnesses :
    (GeomReal.ofReal 2 + GeomReal.ofReal 3).val = Real.exp 5 ∧
      (GeomReal.ofReal 2 * GeomReal.ofReal 3).val = Real.exp 6 ∧
      GeomComplex.I ^ 2 = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_add, GeomReal.val_ofReal]; norm_num
  · rw [← map_mul, GeomReal.val_ofReal]; norm_num
  · apply GeomComplex.toComplex_injective
    apply Complex.ext <;> simp [pow_two, GeomComplex.toComplex]

end GeometricCalculus
