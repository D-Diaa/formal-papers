/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Hom.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Geometric Real Field `GeomReal`

This module develops Grossman–Katz and Türkmen–Başar geometric arithmetic on the geometric real
field `GeometricCalculus.GeomReal` (`{ val : ℝ // 0 < val }` under `x ⊕ y = x * y`,
`x ⊙ y = exp (log x * log y)`), together with its ordered-ring, homeomorphic, and isometric
equivalences with `ℝ`, limit transfer theorems, and the geometric absolute value `GeomReal.geomAbs`.

## Main declarations

* `GeometricCalculus.GeomReal`, `GeomReal.mk`, `GeomReal.val`, `GeomReal.pos`, `GeomReal.ext`,
  `GeomReal.toReal`, `GeomReal.ofReal`, `GeomReal.expOrderRingIso`, `GeomReal.expHomeo`,
  `GeomReal.expIsometry`: the geometric real complete densely normed strictly ordered field and its
  canonical isomorphisms from `ℝ`.
* `GeomReal.tendsto_nhds_iff`, `GeomReal.tendsto_iff`, `GeomReal.le_of_tendsto`,
  `GeomReal.ge_of_tendsto`, `GeomReal.le_of_tendsto_of_tendsto`: filter and order limit transfer.
* `GeomReal.geomAbs`, `GeomReal.geomAbs_eq_exp_norm`, `GeomReal.one_le_geomAbs`,
  `GeomReal.geomAbs_zero`, `GeomReal.geomAbs_neg`, `GeomReal.geomAbs_add_le`,
  `GeomReal.geomAbs_mul`, `GeomReal.geomAbs_mul_eq_rpow`: geometric absolute value properties.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace GeometricCalculus

/-! ### Geometric Real Field `GeomReal` -/

/-- A geometric real number, represented by `{ val : ℝ // 0 < val }`. -/
def GeomReal : Type :=
  { val : ℝ // 0 < val }

namespace GeomReal

/-- Construct a `GeomReal` from a real number and a positivity proof. -/
def mk (val : ℝ) (pos : 0 < val) : GeomReal := ⟨val, pos⟩

/-- The underlying positive real number of a `GeomReal`. -/
def val (x : GeomReal) : ℝ := x.1

/-- Strict positivity of the underlying real value `x.val`. -/
theorem pos (x : GeomReal) : 0 < x.val := x.2

/-- Extensionality for `GeomReal`: equality reduces to equality of underlying positive reals. -/
@[ext] theorem ext {x y : GeomReal} (h : x.val = y.val) : x = y := Subtype.ext h

/-- Injectivity of `GeomReal.val`. -/
theorem val_injective : Function.Injective GeomReal.val := fun _ _ h ↦ GeomReal.ext h

/-- The logarithmic coordinate `log x.val` mapping `GeomReal` back to `ℝ`. -/
def toReal (x : GeomReal) : ℝ := Real.log x.val

theorem toReal_def (x : GeomReal) : x.toReal = Real.log x.val := rfl

/-- Injectivity of the logarithmic coordinate map `GeomReal.toReal`. -/
theorem toReal_injective : Function.Injective toReal := by
  intro x y h; ext; exact Real.log_injOn_pos x.pos y.pos h

/-- Geometric zero `0_G = 1`. -/
instance : Zero GeomReal := ⟨mk 1 zero_lt_one⟩

/-- Geometric one `1_G = exp 1`. -/
instance : One GeomReal := ⟨mk (Real.exp 1) (Real.exp_pos 1)⟩

/-- Geometric addition `x ⊕ y = x * y`. -/
instance : Add GeomReal := ⟨fun x y ↦ mk (x.val * y.val) (mul_pos x.pos y.pos)⟩

/-- Geometric negation `⊖ x = x⁻¹`. -/
instance : Neg GeomReal := ⟨fun x ↦ mk x.val⁻¹ (inv_pos.2 x.pos)⟩

/-- Geometric subtraction `x ⊖ y = x / y`. -/
instance : Sub GeomReal := ⟨fun x y ↦ mk (x.val / y.val) (div_pos x.pos y.pos)⟩

/-- Geometric multiplication `x ⊙ y = exp (log x * log y)`. -/
instance : Mul GeomReal :=
  ⟨fun x y ↦ mk (Real.exp (Real.log x.val * Real.log y.val)) (Real.exp_pos _)⟩

/-- Geometric multiplicative inverse `x⁻¹_G = exp ((log x)⁻¹)`. -/
instance : Inv GeomReal := ⟨fun x ↦ mk (Real.exp (Real.log x.val)⁻¹) (Real.exp_pos _)⟩

@[simp] theorem val_mk (v : ℝ) (hv : 0 < v) : (mk v hv).val = v := rfl

@[simp] theorem val_zero : (0 : GeomReal).val = 1 := rfl

@[simp] theorem val_one : (1 : GeomReal).val = Real.exp 1 := rfl

@[simp] theorem val_add (x y : GeomReal) : (x + y).val = x.val * y.val := rfl

@[simp] theorem val_neg (x : GeomReal) : (-x).val = x.val⁻¹ := rfl

@[simp] theorem val_sub (x y : GeomReal) : (x - y).val = x.val / y.val := rfl

@[simp] theorem val_mul (x y : GeomReal) :
    (x * y).val = Real.exp (Real.log x.val * Real.log y.val) := rfl

@[simp] theorem val_inv (x : GeomReal) : (x⁻¹).val = Real.exp (Real.log x.val)⁻¹ := rfl

@[simp] theorem toReal_zero : (0 : GeomReal).toReal = 0 := by simp [toReal_def]

@[simp] theorem toReal_one : (1 : GeomReal).toReal = 1 := by simp [toReal_def]

@[simp] theorem toReal_add (x y : GeomReal) : (x + y).toReal = x.toReal + y.toReal := by
  simp [toReal_def, Real.log_mul x.pos.ne' y.pos.ne']

@[simp] theorem toReal_neg (x : GeomReal) : (-x).toReal = -x.toReal := by simp [toReal_def]

@[simp] theorem toReal_sub (x y : GeomReal) : (x - y).toReal = x.toReal - y.toReal := by
  simp [toReal_def, Real.log_div x.pos.ne' y.pos.ne']

@[simp] theorem toReal_mul (x y : GeomReal) : (x * y).toReal = x.toReal * y.toReal := by
  simp [toReal_def]

@[simp] theorem toReal_inv (x : GeomReal) : (x⁻¹).toReal = (x.toReal)⁻¹ := by simp [toReal_def]

private lemma val_exp_toReal (x : GeomReal) : Real.exp x.toReal = x.val :=
  Real.exp_log x.pos

/-- Geometric field structure on `GeomReal`, transferred from `ℝ` via `toReal`. -/
instance : Field GeomReal where
  add := (· + ·); zero := 0; neg := (- ·); sub := (· - ·); mul := (· * ·); one := 1; inv := (·⁻¹)
  add_assoc _ _ _ := toReal_injective (by simp [add_assoc])
  zero_add _ := toReal_injective (by simp)
  add_zero _ := toReal_injective (by simp)
  neg_add_cancel _ := toReal_injective (by simp)
  add_comm _ _ := toReal_injective (by simp [add_comm])
  sub_eq_add_neg _ _ := toReal_injective (by simp [sub_eq_add_neg])
  mul_assoc _ _ _ := toReal_injective (by simp [mul_assoc])
  one_mul _ := toReal_injective (by simp)
  mul_one _ := toReal_injective (by simp)
  zero_mul _ := toReal_injective (by simp)
  mul_zero _ := toReal_injective (by simp)
  left_distrib _ _ _ := toReal_injective (by simp [mul_add])
  right_distrib _ _ _ := toReal_injective (by simp [add_mul])
  mul_comm _ _ := toReal_injective (by simp [mul_comm])
  exists_pair_ne := ⟨0, 1, fun h ↦ by have h0 := congrArg toReal h; simp at h0⟩
  mul_inv_cancel a ha := toReal_injective (by
    have ha' : a.toReal ≠ 0 := fun h ↦ ha (toReal_injective (by simpa using h))
    simp [mul_inv_cancel₀ ha'])
  inv_zero := toReal_injective (by simp)
  nsmul := nsmulRec; zsmul := zsmulRec; npow := npowRec; zpow := zpowRec; nnqsmul := _; qsmul := _

@[simp]
theorem toReal_div (x y : GeomReal) : (x / y).toReal = x.toReal / y.toReal := by
  rw [div_eq_mul_inv, toReal_mul, toReal_inv, div_eq_mul_inv]

@[simp]
theorem val_div (x y : GeomReal) :
    (x / y).val = Real.exp (Real.log x.val / Real.log y.val) := by
  rw [div_eq_mul_inv, val_mul, val_inv, Real.log_exp, div_eq_mul_inv]

@[simp]
theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → GeomReal) :
    (∑ k ∈ s, f k).val = ∏ k ∈ s, (f k).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, val_add, ih]

/-- Finite geometric sums add in logarithmic `toReal` coordinates. -/
theorem toReal_sum {ι : Type*} (s : Finset ι) (f : ι → GeomReal) :
    (∑ k ∈ s, f k).toReal = ∑ k ∈ s, (f k).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toReal_add, ih]

/-- Linear order on `GeomReal`, induced by `x ≤ y ↔ x.val ≤ y.val`. -/
instance : LinearOrder GeomReal :=
  LinearOrder.lift' GeomReal.val val_injective

@[simp] theorem val_le_val {x y : GeomReal} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

@[simp] theorem val_lt_val {x y : GeomReal} : x.val < y.val ↔ x < y := Iff.rfl

@[simp]
theorem toReal_le_toReal {x y : GeomReal} : x.toReal ≤ y.toReal ↔ x ≤ y := by
  rw [toReal_def, toReal_def, Real.log_le_log_iff x.pos y.pos, val_le_val]

@[simp]
theorem toReal_lt_toReal {x y : GeomReal} : x.toReal < y.toReal ↔ x < y := by
  rw [toReal_def, toReal_def, Real.log_lt_log_iff x.pos y.pos, val_lt_val]

/-- Strict ordered ring structure on `GeomReal`. -/
instance : IsStrictOrderedRing GeomReal :=
  Function.Injective.isStrictOrderedRing toReal toReal_zero toReal_one toReal_add toReal_mul
    (fun {_ _} ↦ toReal_le_toReal) (fun {_ _} ↦ toReal_lt_toReal)

/-- The canonical ordered-ring embedding `r ↦ ⟨exp r, _⟩` from `ℝ` into `GeomReal`. -/
def ofReal : ℝ →+*o GeomReal where
  toFun r := mk (Real.exp r) (Real.exp_pos r)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [Real.exp_add]
  monotone' _ _ h := Real.exp_le_exp.2 h

@[simp] theorem val_ofReal (r : ℝ) : (ofReal r).val = Real.exp r := rfl

@[simp] theorem toReal_ofReal (r : ℝ) : (ofReal r).toReal = r := by simp [toReal_def]

@[simp] theorem ofReal_toReal (x : GeomReal) : ofReal x.toReal = x := by
  ext; simp [val_exp_toReal]

/-- Injectivity of `GeomReal.ofReal`. -/
theorem ofReal_injective : Function.Injective ofReal :=
  fun _ _ h ↦ by simpa using congrArg toReal h

/-- The ordered-ring isomorphism `ℝ ≃+*o GeomReal` given by `exp` and `log`. -/
def expOrderRingIso : ℝ ≃+*o GeomReal where
  toFun := ofReal
  invFun := toReal
  left_inv := toReal_ofReal
  right_inv := ofReal_toReal
  map_mul' := ofReal.map_mul
  map_add' := ofReal.map_add
  map_le_map_iff' := Real.exp_le_exp

@[simp] theorem expOrderRingIso_apply (r : ℝ) : expOrderRingIso r = ofReal r := rfl

@[simp] theorem expOrderRingIso_symm_apply (x : GeomReal) : expOrderRingIso.symm x = x.toReal := rfl

/-- Geometric real scalar multiplication `(r : ℝ) • x = ⟨x.val ^ r, _⟩`. -/
instance : SMul ℝ GeomReal := ⟨fun r x ↦ mk (x.val ^ r) (Real.rpow_pos_of_pos x.pos r)⟩

@[simp] theorem val_smul (r : ℝ) (x : GeomReal) : (r • x).val = x.val ^ r := rfl

@[simp]
theorem toReal_smul (r : ℝ) (x : GeomReal) : (r • x).toReal = r * x.toReal := by
  simp [toReal_def, Real.log_rpow x.pos]

/-- `ℝ`-algebra structure on `GeomReal` with `algebraMap ℝ GeomReal = GeomReal.ofReal`. -/
instance : Algebra ℝ GeomReal where
  smul := (· • ·)
  algebraMap := ofReal.toRingHom
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := toReal_injective (by simp)

@[simp] theorem algebraMap_apply (r : ℝ) : algebraMap ℝ GeomReal r = ofReal r := rfl

/-- Geometric norm `‖x‖ = |log x.val|` on `GeomReal`. -/
instance : Norm GeomReal := ⟨fun x ↦ |Real.log x.val|⟩

@[simp] theorem norm_def_log (x : GeomReal) : ‖x‖ = |Real.log x.val| := rfl

/-- Express the norm on `GeomReal` as `|x.toReal|`. -/
theorem norm_eq_abs_toReal (x : GeomReal) : ‖x‖ = |x.toReal| := rfl

/-- The geometric norm of `ofReal r` equals `|r|`. -/
theorem norm_ofReal (r : ℝ) : ‖ofReal r‖ = |r| := by simp

/-- Geometric metric `dist x y = |log x.val - log y.val|` on `GeomReal`. -/
instance : MetricSpace GeomReal :=
  MetricSpace.induced toReal toReal_injective inferInstance

/-- Formula `dist x y = |log x.1 - log y.1|` on `GeomReal`. -/
theorem dist_eq_abs_log (x y : GeomReal) : dist x y = |Real.log x.1 - Real.log y.1| := rfl

@[simp]
theorem dist_ofReal (r s : ℝ) : dist (ofReal r) (ofReal s) = dist r s := by
  change dist (ofReal r).toReal (ofReal s).toReal = dist r s
  simp

/-- Normed field structure on `GeomReal` induced by `‖x‖ = |log x.val|`. -/
instance : NormedField GeomReal where
  dist_eq x y := by
    change |Real.log x.val - Real.log y.val| = ‖-x + y‖
    rw [norm_def_log, val_add, val_neg, Real.log_mul (inv_pos.2 x.pos).ne' y.pos.ne',
      Real.log_inv, neg_add_eq_sub, abs_sub_comm]
  norm_mul a b := by
    rw [norm_def_log, norm_def_log, norm_def_log, val_mul, Real.log_exp, abs_mul]

/-- Densely normed field instance on `GeomReal`. -/
instance : DenselyNormedField GeomReal where
  lt_norm_lt x _ hx hxy :=
    let ⟨r, hr⟩ := exists_between hxy
    ⟨ofReal r, by simpa [abs_of_nonneg (hx.trans_lt hr.1).le] using hr⟩

/-- Normed `ℝ`-algebra structure on `GeomReal`. -/
instance : NormedAlgebra ℝ GeomReal where
  norm_smul_le r x := by
    rw [norm_eq_abs_toReal, toReal_smul, abs_mul]
    exact le_rfl

/-- Homeomorphism `ℝ ≃ₜ GeomReal` given by `ofReal` and `toReal`. -/
def expHomeo : ℝ ≃ₜ GeomReal where
  toEquiv := expOrderRingIso.toEquiv
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro r
    rw [Metric.continuousAt_iff]
    exact fun ε hε ↦ ⟨ε, hε, fun {s} h ↦ by simpa [dist_ofReal] using h⟩
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff]
    exact fun ε hε ↦ ⟨ε, hε, fun {y} h ↦ h⟩

@[simp] theorem expHomeo_apply (r : ℝ) : expHomeo r = ofReal r := rfl

@[simp] theorem expHomeo_symm_apply (x : GeomReal) : expHomeo.symm x = x.toReal := rfl

/-- `GeomReal.ofReal` is an isometry `ℝ → GeomReal`. -/
theorem expIsometry : Isometry GeomReal.ofReal :=
  Isometry.of_dist_eq dist_ofReal

private theorem toReal_isometry : Isometry toReal :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Completeness of `GeomReal` under its logarithmic metric. -/
instance : CompleteSpace GeomReal := by
  have h : IsUniformEmbedding expHomeo.symm.toEquiv := toReal_isometry.isUniformEmbedding
  exact (completeSpace_congr h).mpr inferInstance

/-- Convergence in `GeomReal` holds for any filter iff the underlying positive reals converge in
`ℝ`. -/
theorem tendsto_nhds_iff {β : Type*} {F : Filter β} {u : β → GeomReal} {l : GeomReal} :
    Tendsto u F (𝓝 l) ↔ Tendsto (fun n ↦ (u n).val) F (𝓝 l.val) := by
  constructor
  · intro h
    have hlog : Tendsto (fun n ↦ (u n).toReal) F (𝓝 l.toReal) :=
      (expHomeo.symm.continuous.tendsto l).comp h
    have hexp : Tendsto (fun n ↦ Real.exp (u n).toReal) F (𝓝 (Real.exp l.toReal)) :=
      (Real.continuous_exp.continuousAt.tendsto).comp hlog
    simpa only [val_exp_toReal] using hexp
  · intro h
    have hlog : Tendsto (fun n ↦ (u n).toReal) F (𝓝 l.toReal) :=
      ((Real.continuousAt_log l.pos.ne').tendsto).comp h
    have hexp : Tendsto (fun n ↦ expHomeo (u n).toReal) F (𝓝 (expHomeo l.toReal)) :=
      (expHomeo.continuous.tendsto l.toReal).comp hlog
    simpa only [expHomeo_apply, ofReal_toReal] using hexp

/-- Convergence of sequences in `GeomReal` along `atTop` holds iff the underlying positive reals
converge in `ℝ`. -/
theorem tendsto_iff {ι : Type*} [Preorder ι] {u : ι → GeomReal} {l : GeomReal} :
    Tendsto u atTop (𝓝 l) ↔ Tendsto (fun n ↦ (u n).val) atTop (𝓝 l.val) :=
  tendsto_nhds_iff

/-- Order preservation under limits in `GeomReal`: if `f → a` and eventually `f ≤ b`, then
`a ≤ b`. -/
theorem le_of_tendsto {β : Type*} {x : Filter β} [NeBot x] {f : β → GeomReal} {a b : GeomReal}
    (lim : Tendsto f x (𝓝 a)) (h : ∀ᶠ c in x, f c ≤ b) : a ≤ b :=
  val_le_val.1 (_root_.le_of_tendsto (tendsto_nhds_iff.1 lim) (h.mono fun _ hc ↦ val_le_val.2 hc))

/-- Dual order preservation under limits in `GeomReal`: if `f → a` and eventually `b ≤ f`, then
`b ≤ a`. -/
theorem ge_of_tendsto {β : Type*} {x : Filter β} [NeBot x] {f : β → GeomReal} {a b : GeomReal}
    (lim : Tendsto f x (𝓝 a)) (h : ∀ᶠ c in x, b ≤ f c) : b ≤ a :=
  val_le_val.1 (_root_.ge_of_tendsto (tendsto_nhds_iff.1 lim) (h.mono fun _ hc ↦ val_le_val.2 hc))

/-- Two-sequence limit comparison in `GeomReal`. -/
theorem le_of_tendsto_of_tendsto {β : Type*} {x : Filter β} [NeBot x] {f g : β → GeomReal}
    {a b : GeomReal} (hf : Tendsto f x (𝓝 a)) (hg : Tendsto g x (𝓝 b))
    (h : ∀ᶠ c in x, f c ≤ g c) : a ≤ b :=
  val_le_val.1 (_root_.le_of_tendsto_of_tendsto (tendsto_nhds_iff.1 hf) (tendsto_nhds_iff.1 hg)
    (h.mono fun _ hc ↦ val_le_val.2 hc))

/-- Geometric absolute value `|x|_G = max x.val x.val⁻¹` in `ℝ`. -/
def geomAbs (x : GeomReal) : ℝ := max x.val x.val⁻¹

theorem geomAbs_def (x : GeomReal) : x.geomAbs = max x.val x.val⁻¹ := rfl

/-- Identity `|x|_G = exp ‖x‖`. -/
theorem geomAbs_eq_exp_norm (x : GeomReal) : x.geomAbs = Real.exp ‖x‖ := by
  have hexp : Monotone Real.exp := fun _ _ h ↦ Real.exp_le_exp.2 h
  rw [geomAbs_def, norm_def_log, abs_eq_max_neg, hexp.map_max, Real.exp_log x.pos,
    Real.exp_neg, Real.exp_log x.pos]

/-- Every geometric absolute value satisfies `1 ≤ |x|_G`. -/
theorem one_le_geomAbs (x : GeomReal) : 1 ≤ x.geomAbs := by
  rw [geomAbs_eq_exp_norm]
  exact Real.one_le_exp (norm_nonneg x)

/-- Positivity of the geometric absolute value `0 < |x|_G`. -/
theorem geomAbs_pos (x : GeomReal) : 0 < x.geomAbs :=
  zero_lt_one.trans_le (one_le_geomAbs x)

@[simp] theorem geomAbs_zero : (0 : GeomReal).geomAbs = 1 := by simp [geomAbs_def]

@[simp]
theorem geomAbs_neg (x : GeomReal) : (-x).geomAbs = x.geomAbs := by
  simp [geomAbs_eq_exp_norm]

/-- Geometric triangle inequality `|x ⊕ y|_G ≤ |x|_G * |y|_G`. -/
theorem geomAbs_add_le (x y : GeomReal) : (x + y).geomAbs ≤ x.geomAbs * y.geomAbs := by
  rw [geomAbs_eq_exp_norm, geomAbs_eq_exp_norm, geomAbs_eq_exp_norm, ← Real.exp_add]
  exact Real.exp_le_exp.2 (norm_add_le x y)

/-- Multiplicativity formula `|x ⊙ y|_G = exp (log |x|_G * log |y|_G)`. -/
theorem geomAbs_mul (x y : GeomReal) :
    (x * y).geomAbs = Real.exp (Real.log x.geomAbs * Real.log y.geomAbs) := by
  simp [geomAbs_eq_exp_norm, norm_mul]

/-- Power-form multiplicativity formula `|x ⊙ y|_G = |x|_G ^ (log |y|_G)`. -/
theorem geomAbs_mul_eq_rpow (x y : GeomReal) :
    (x * y).geomAbs = x.geomAbs ^ Real.log y.geomAbs := by
  rw [geomAbs_mul, Real.rpow_def_of_pos (geomAbs_pos x)]

@[simp] theorem geomAbs_ofReal (r : ℝ) : (ofReal r).geomAbs = Real.exp |r| := by
  simp [geomAbs_eq_exp_norm]

end GeomReal

end GeometricCalculus
