module

public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Defs.LinearOrder

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity

/-!
# Geometric Real and Complex Fields (`GeometricReal`, `GeometricComplex`)

This module formalizes the geometric (multiplicative) real field $\mathbb{R}(G) = (0, \infty)$
and the geometric complex field $\mathbb{C}(G)$ (the exponential cover of $\mathbb{C} \setminus
\{0\}$ transported from $\mathbb{C}$ via $e_G : \mathbb{C} \xrightarrow{\sim} \mathbb{C}(G)$),
following Grossman–Katz (1972) and Türkmen–Başar (2012).

## Main declarations

* `GeometricCalculus.GeometricReal`: subtype `{x : ℝ // 0 < x}` equipped with its geometric
  ordered field structure (`0_G = 1`, `1_G = e`, `x ⊕ y = x * y`, `x ⊙ y = exp (log x * log y)`),
  field isomorphism `GeometricReal.expRingEquiv : ℝ ≃+* GeometricReal`, and geometric absolute
  value `GeometricReal.gabs`.
* `GeometricCalculus.GeometricComplex`: exponential-cover carrier for $\mathbb{C}(G)$ with
  `ofComplex` ($e_G$) and `toComplex` ($\log_G$), field structure (`Field`, `NormedField`,
  `CompleteSpace`), isomorphism `GeometricComplex.ofComplexRingEquiv : ℂ ≃+* GeometricComplex`,
  geometric modulus `GeometricComplex.gnorm : GeometricComplex → GeometricReal`, and real
  embedding `GeometricComplex.ofGeometricReal : GeometricReal →+* GeometricComplex`.
* `GeometricCalculus.GeometricComplex.one_le_val_gnorm`, `val_gnorm_eq_one_iff`,
  `gnorm_le_one_iff`, `gnorm_neg`, `gnorm_add_le`, `gnorm_mul`, `tendsto_val_gnorm_sub_one_iff`.
-/

@[expose] public section

open Filter Topology

namespace GeometricCalculus

/-! ### Geometric Real Field `ℝ(G)` -/

/-- The geometric real field $\mathbb{R}(G) = (0, \infty)$ equipped with multiplicative addition
$x \oplus y = x y$, geometric multiplication $x \odot y = e^{(\ln x)(\ln y)}$, additive identity
$0_G = 1$, and multiplicative identity $1_G = e$. -/
@[ext]
structure GeometricReal where
  /-- Underlying positive real value. -/
  val : ℝ
  /-- Strict positivity of the underlying real value. -/
  pos : 0 < val

namespace GeometricReal

/-- Coercion from `GeometricReal` to its underlying positive real number. -/
instance : CoeOut GeometricReal ℝ where
  coe x := x.val

theorem val_mk (x : ℝ) (hx : 0 < x) : (⟨x, hx⟩ : GeometricReal).val = x := rfl

/-- Embed an ordinary real number into $\mathbb{R}(G)$ via $t \mapsto e^t$. -/
noncomputable def ofReal (t : ℝ) : GeometricReal :=
  ⟨Real.exp t, Real.exp_pos t⟩

/-- Extract the ordinary real logarithm $\ln x$ of a geometric real number $x \in \mathbb{R}(G)$. -/
noncomputable def toReal (x : GeometricReal) : ℝ :=
  Real.log x.val

/-- Definitional formula for `GeometricReal.ofReal`. -/
theorem ofReal_def (t : ℝ) : ofReal t = ⟨Real.exp t, Real.exp_pos t⟩ := rfl

/-- Definitional formula for `GeometricReal.toReal`. -/
theorem toReal_def (x : GeometricReal) : toReal x = Real.log x.val := rfl

@[simp, grind =]
theorem val_ofReal (t : ℝ) : (ofReal t).val = Real.exp t := rfl

@[simp, grind =]
theorem toReal_ofReal (t : ℝ) : toReal (ofReal t) = t :=
  Real.log_exp t

@[simp, grind =]
theorem ofReal_toReal (x : GeometricReal) : ofReal (toReal x) = x := by
  ext; exact Real.exp_log x.pos

/-- Equiv between `ℝ` and `GeometricReal` given by `exp` and `log`. -/
noncomputable def equivReal : ℝ ≃ GeometricReal where
  toFun := ofReal
  invFun := toReal
  left_inv := toReal_ofReal
  right_inv := ofReal_toReal

@[simp, grind =]
theorem equivReal_apply (t : ℝ) : equivReal t = ofReal t := rfl

@[simp, grind =]
theorem equivReal_symm_apply (x : GeometricReal) : equivReal.symm x = toReal x := rfl

theorem ofReal_injective : Function.Injective ofReal := equivReal.injective

theorem toReal_injective : Function.Injective toReal := equivReal.symm.injective

@[simp]
theorem ofReal_inj {s t : ℝ} : ofReal s = ofReal t ↔ s = t := ofReal_injective.eq_iff

@[simp]
theorem toReal_inj {x y : GeometricReal} : toReal x = toReal y ↔ x = y := toReal_injective.eq_iff

/-- Linear order on `GeometricReal` inherited from `(0, ∞) ⊆ ℝ`. -/
noncomputable instance : LinearOrder GeometricReal :=
  LinearOrder.lift' (fun x : GeometricReal ↦ x.val) (fun _ _ h ↦ GeometricReal.ext h)

@[simp, grind =]
theorem le_iff_val_le {x y : GeometricReal} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

@[simp, grind =]
theorem lt_iff_val_lt {x y : GeometricReal} : x < y ↔ x.val < y.val := Iff.rfl

@[grind =]
theorem ofReal_le_ofReal {s t : ℝ} : ofReal s ≤ ofReal t ↔ s ≤ t := Real.exp_le_exp

@[grind =]
theorem ofReal_lt_ofReal {s t : ℝ} : ofReal s < ofReal t ↔ s < t := Real.exp_lt_exp

@[simp, grind =]
theorem toReal_le_toReal {x y : GeometricReal} : toReal x ≤ toReal y ↔ x ≤ y := by
  rw [← ofReal_le_ofReal, ofReal_toReal, ofReal_toReal]

@[simp, grind =]
theorem toReal_lt_toReal {x y : GeometricReal} : toReal x < toReal y ↔ x < y := by
  rw [← ofReal_lt_ofReal, ofReal_toReal, ofReal_toReal]

/-- Geometric additive identity `0_G = 1`. -/
instance : Zero GeometricReal := ⟨⟨1, zero_lt_one⟩⟩

/-- Geometric multiplicative identity `1_G = e`. -/
noncomputable instance : One GeometricReal := ⟨ofReal 1⟩

/-- Geometric addition `x ⊕ y = x * y`. -/
instance : Add GeometricReal := ⟨fun x y ↦ ⟨x.val * y.val, mul_pos x.pos y.pos⟩⟩

/-- Geometric negation `⊖ x = x⁻¹`. -/
noncomputable instance : Neg GeometricReal := ⟨fun x ↦ ⟨x.val⁻¹, inv_pos.2 x.pos⟩⟩

/-- Geometric multiplication `x ⊙ y = exp (log x * log y)`. -/
noncomputable instance : Mul GeometricReal := ⟨fun x y ↦ ofReal (toReal x * toReal y)⟩

/-- Geometric reciprocal `x⁻¹_G = exp ((log x)⁻¹)`. -/
noncomputable instance : Inv GeometricReal := ⟨fun x ↦ ofReal (toReal x)⁻¹⟩

@[simp, grind =]
theorem val_zero : (0 : GeometricReal).val = 1 := rfl

@[simp, grind =]
theorem val_one : (1 : GeometricReal).val = Real.exp 1 := rfl

@[simp, grind =]
theorem val_add (x y : GeometricReal) : (x + y).val = x.val * y.val := rfl

@[simp, grind =]
theorem val_neg (x : GeometricReal) : (-x).val = x.val⁻¹ := rfl

@[simp, grind =]
theorem val_mul (x y : GeometricReal) :
    (x * y).val = Real.exp (Real.log x.val * Real.log y.val) := rfl

@[simp, grind =]
theorem toReal_zero : toReal 0 = 0 := Real.log_one

@[simp, grind =]
theorem toReal_one : toReal 1 = 1 := Real.log_exp 1

@[simp, grind =]
theorem toReal_add (x y : GeometricReal) : toReal (x + y) = toReal x + toReal y :=
  Real.log_mul x.pos.ne' y.pos.ne'

@[simp, grind =]
theorem toReal_neg (x : GeometricReal) : toReal (-x) = -toReal x :=
  Real.log_inv x.val

@[simp, grind =]
theorem toReal_mul (x y : GeometricReal) : toReal (x * y) = toReal x * toReal y :=
  Real.log_exp _

@[simp, grind =]
theorem toReal_inv (x : GeometricReal) : toReal x⁻¹ = (toReal x)⁻¹ :=
  Real.log_exp _

/-- `GeometricReal` forms a commutative field transported from `ℝ` via `exp`/`log`. -/
noncomputable instance : Field GeometricReal :=
  Field.ofMinimalAxioms GeometricReal
    (fun a b c ↦ toReal_injective (by simp [add_assoc]))
    (fun a ↦ toReal_injective (by simp))
    (fun a ↦ toReal_injective (by simp))
    (fun a b c ↦ toReal_injective (by simp [mul_assoc]))
    (fun a b ↦ toReal_injective (by simp [mul_comm]))
    (fun a ↦ toReal_injective (by simp))
    (fun a ha ↦ toReal_injective <| by
      have ha' : toReal a ≠ 0 := fun h ↦ ha (toReal_injective (by simpa using h))
      simp [mul_inv_cancel₀ ha'])
    (toReal_injective (by simp))
    (fun a b c ↦ toReal_injective (by simp [mul_add]))
    ⟨0, 1, fun h ↦ by have := congrArg toReal h; simp at this⟩

@[simp, grind =]
theorem val_sub (x y : GeometricReal) : (x - y).val = x.val / y.val := by
  rw [sub_eq_add_neg, val_add, val_neg, div_eq_mul_inv]

@[simp, grind =]
theorem toReal_sub (x y : GeometricReal) : toReal (x - y) = toReal x - toReal y := by
  rw [sub_eq_add_neg, toReal_add, toReal_neg, sub_eq_add_neg]

@[simp, grind =]
theorem toReal_div (x y : GeometricReal) : toReal (x / y) = toReal x / toReal y := by
  rw [div_eq_mul_inv, toReal_mul, toReal_inv, div_eq_mul_inv]

@[simp, grind =]
theorem ofReal_zero : ofReal 0 = 0 := by ext; simp

@[simp, grind =]
theorem ofReal_one : ofReal 1 = 1 := rfl

@[simp, grind =]
theorem ofReal_add (s t : ℝ) : ofReal (s + t) = ofReal s + ofReal t := by
  ext; exact Real.exp_add s t

@[simp, grind =]
theorem ofReal_neg (t : ℝ) : ofReal (-t) = -ofReal t := by
  ext; exact Real.exp_neg t

@[simp, grind =]
theorem ofReal_sub (s t : ℝ) : ofReal (s - t) = ofReal s - ofReal t := by
  apply toReal_injective; simp

@[simp, grind =]
theorem ofReal_mul (s t : ℝ) : ofReal (s * t) = ofReal s * ofReal t := by
  apply toReal_injective; simp

@[simp, grind =]
theorem ofReal_inv (t : ℝ) : ofReal t⁻¹ = (ofReal t)⁻¹ := by
  apply toReal_injective; simp

@[simp, grind =]
theorem ofReal_div (s t : ℝ) : ofReal (s / t) = ofReal s / ofReal t := by
  apply toReal_injective; simp

/-- Ring isomorphism `ℝ ≃+* GeometricReal` given by `t ↦ exp t`. -/
noncomputable def expRingEquiv : ℝ ≃+* GeometricReal where
  toFun := ofReal
  invFun := toReal
  left_inv := toReal_ofReal
  right_inv := ofReal_toReal
  map_mul' := ofReal_mul
  map_add' := ofReal_add

@[simp, grind =]
theorem expRingEquiv_apply (t : ℝ) : expRingEquiv t = ofReal t := rfl

@[simp, grind =]
theorem expRingEquiv_symm_apply (x : GeometricReal) : expRingEquiv.symm x = toReal x := rfl

/-- `GeometricReal` is a strictly ordered ring under its geometric field operations and inherited
real order. -/
instance : IsStrictOrderedRing GeometricReal where
  add_le_add_left a b hab c := by
    rw [← toReal_le_toReal] at hab ⊢
    simp [hab]
  le_of_add_le_add_left a b c h := by
    rw [← toReal_le_toReal] at h ⊢
    simp only [toReal_add] at h
    linarith
  mul_lt_mul_of_pos_left a ha b c hbc := by
    rw [← toReal_lt_toReal] at ha hbc ⊢
    simp only [toReal_zero, toReal_mul] at ha ⊢
    exact mul_lt_mul_of_pos_left hbc ha
  mul_lt_mul_of_pos_right a ha b c hbc := by
    rw [← toReal_lt_toReal] at ha hbc ⊢
    simp only [toReal_zero, toReal_mul] at ha ⊢
    exact mul_lt_mul_of_pos_right hbc ha
  zero_le_one := by
    rw [← toReal_le_toReal]
    simp

/-- Geometric absolute value $|x|^G = \max(x, x^{-1}) = \exp(|\ln x|) \in \mathbb{R}(G)$. -/
noncomputable def gabs (x : GeometricReal) : GeometricReal :=
  ofReal |toReal x|

/-- Definitional formula for `GeometricReal.gabs`. -/
theorem gabs_def (x : GeometricReal) : gabs x = ofReal |toReal x| := rfl

@[simp, grind =]
theorem toReal_gabs (x : GeometricReal) : toReal (gabs x) = |toReal x| :=
  toReal_ofReal _

@[simp, grind =]
theorem val_gabs (x : GeometricReal) : (gabs x).val = Real.exp |Real.log x.val| := rfl

theorem gabs_eq_max (x : GeometricReal) : (gabs x).val = max x.val x.val⁻¹ := by
  rw [val_gabs]
  rcases le_total 0 (Real.log x.val) with h | h
  · rw [abs_of_nonneg h, Real.exp_log x.pos, max_eq_left]
    have hx1 : 1 ≤ x.val := by simpa using (Real.le_log_iff_exp_le x.pos).1 h
    calc x.val⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
      _ ≤ x.val := hx1
  · rw [abs_of_nonpos h, Real.exp_neg, Real.exp_log x.pos, max_eq_right]
    have hx1 : x.val ≤ 1 := by simpa using (Real.log_le_iff_le_exp x.pos).1 h
    calc x.val ≤ 1 := hx1
      _ ≤ x.val⁻¹ := (one_le_inv₀ x.pos).2 hx1

theorem one_le_val_gabs (x : GeometricReal) : 1 ≤ (gabs x).val := by
  rw [val_gabs]; exact Real.one_le_exp (abs_nonneg _)

theorem zero_le_gabs (x : GeometricReal) : (0 : GeometricReal) ≤ gabs x :=
  one_le_val_gabs x

@[simp, grind =]
theorem gabs_zero : gabs 0 = 0 := toReal_injective (by simp)

@[simp, grind =]
theorem gabs_one : gabs 1 = 1 := toReal_injective (by simp)

@[simp, grind =]
theorem gabs_neg (x : GeometricReal) : gabs (-x) = gabs x :=
  toReal_injective (by simp)

@[simp, grind =]
theorem gabs_ofReal (t : ℝ) : gabs (ofReal t) = ofReal |t| :=
  toReal_injective (by simp)

theorem gabs_mul (x y : GeometricReal) : gabs (x * y) = gabs x * gabs y :=
  toReal_injective (by simp [abs_mul])

theorem gabs_add_le (x y : GeometricReal) : gabs (x + y) ≤ gabs x + gabs y := by
  rw [← toReal_le_toReal]; simp [abs_add_le]

theorem gabs_eq_zero_iff {x : GeometricReal} : gabs x = 0 ↔ x = 0 := by
  rw [← toReal_inj, toReal_gabs, toReal_zero, abs_eq_zero, ← toReal_zero, toReal_inj]

/-- Normed field structure on `GeometricReal` induced from `ℝ` via `expRingEquiv.symm` (`toReal`),
with `‖x‖ = |log x.val|`, generating the exact geometric metric topology
(`|x ⊖ y|^G → 1 ↔ ‖x - y‖ → 0`). -/
noncomputable instance : NormedField GeometricReal :=
  NormedField.induced GeometricReal ℝ expRingEquiv.symm.toRingHom toReal_injective

@[simp, grind =]
theorem norm_eq_abs_toReal (x : GeometricReal) : ‖x‖ = |toReal x| := rfl

theorem dist_eq_abs_toReal_sub (x y : GeometricReal) : dist x y = |toReal x - toReal y| := rfl

/-- `toReal : GeometricReal → ℝ` is an isometry. -/
theorem isometry_toReal : Isometry toReal :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- `ofReal : ℝ → GeometricReal` is an isometry. -/
theorem isometry_ofReal : Isometry ofReal :=
  Isometry.of_dist_eq fun s t ↦ by simp [dist_eq_abs_toReal_sub, Real.dist_eq]

/-- `GeometricReal` is complete (isometric to `ℝ` via `toReal`). -/
instance : CompleteSpace GeometricReal :=
  (isometry_toReal.isUniformInducing.completeSpace_congr equivReal.symm.surjective).2 inferInstance

/-- `toReal : GeometricReal → ℝ` is continuous. -/
theorem continuous_toReal : Continuous toReal :=
  isometry_toReal.continuous

/-- `ofReal : ℝ → GeometricReal` is continuous. -/
theorem continuous_ofReal : Continuous ofReal :=
  isometry_ofReal.continuous

/-- Geometric convergence of a sequence in `ℝ(G)`: `|x_n ⊖ L|^G → 1` in `ℝ` iff `x_n → L` in
`GeometricReal`. -/
theorem tendsto_val_gabs_sub_one_iff {ι : Type*} {F : Filter ι} {x : ι → GeometricReal}
    {L : GeometricReal} :
    Tendsto (fun i ↦ (gabs (x i - L)).val) F (𝓝 1) ↔ Tendsto x F (𝓝 L) := by
  have heq : ∀ i, (gabs (x i - L)).val = Real.exp (dist (x i) L) := fun i ↦ by
    rw [gabs_def, val_ofReal, toReal_sub, dist_eq_abs_toReal_sub]
  simp_rw [heq]
  constructor
  · intro h
    have hlog : Tendsto (fun i ↦ Real.log (Real.exp (dist (x i) L))) F (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp h
    simp only [Real.log_exp, Real.log_one] at hlog
    exact tendsto_iff_dist_tendsto_zero.2 hlog
  · intro h
    have hdist : Tendsto (fun i ↦ dist (x i) L) F (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 h
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hdist

end GeometricReal

/-! ### Geometric Complex Field `ℂ(G)` -/

/-- The geometric complex field $\mathbb{C}(G)$, realized as the exponential cover of
$\mathbb{C} \setminus \{0\}$ with formal coordinate bijection $e_G : \mathbb{C} \xrightarrow{\sim}
\mathbb{C}(G)$ (`ofComplex`) and inverse $\log_G : \mathbb{C}(G) \xrightarrow{\sim} \mathbb{C}$
(`toComplex`), equipped with the transported complex field operations and geometric modulus
$|x|^G = \exp(\|\log_G x\|) \in \mathbb{R}(G)$. -/
@[ext]
structure GeometricComplex where
  /-- The underlying complex logarithm $\log_G(x) \in \mathbb{C}$. -/
  toComplex : ℂ

namespace GeometricComplex

/-- Map an ordinary complex number $z \in \mathbb{C}$ to $e_G(z) \in \mathbb{C}(G)$. -/
def ofComplex (z : ℂ) : GeometricComplex := ⟨z⟩

/-- Definitional formula for `GeometricComplex.ofComplex`. -/
theorem ofComplex_def (z : ℂ) : ofComplex z = ⟨z⟩ := rfl

@[simp, grind =]
theorem toComplex_ofComplex (z : ℂ) : (ofComplex z).toComplex = z := rfl

@[simp, grind =]
theorem ofComplex_toComplex (x : GeometricComplex) : ofComplex x.toComplex = x := rfl

/-- Bijection `ℂ ≃ GeometricComplex` given by `ofComplex` and `toComplex`. -/
def equivComplex : ℂ ≃ GeometricComplex where
  toFun := ofComplex
  invFun := toComplex
  left_inv := toComplex_ofComplex
  right_inv := ofComplex_toComplex

@[simp, grind =]
theorem equivComplex_apply (z : ℂ) : equivComplex z = ofComplex z := rfl

@[simp, grind =]
theorem equivComplex_symm_apply (x : GeometricComplex) : equivComplex.symm x = x.toComplex := rfl

theorem ofComplex_injective : Function.Injective ofComplex := equivComplex.injective

theorem toComplex_injective : Function.Injective toComplex := equivComplex.symm.injective

@[simp]
theorem ofComplex_inj {z w : ℂ} : ofComplex z = ofComplex w ↔ z = w := ofComplex_injective.eq_iff

@[simp]
theorem toComplex_inj {x y : GeometricComplex} : x.toComplex = y.toComplex ↔ x = y :=
  toComplex_injective.eq_iff

/-- Geometric additive identity `0_G = e_G(0)`. -/
instance : Zero GeometricComplex := ⟨ofComplex 0⟩

/-- Geometric multiplicative identity `1_G = e_G(1)`. -/
instance : One GeometricComplex := ⟨ofComplex 1⟩

/-- Geometric addition `x ⊕ y = e_G(log_G x + log_G y)`. -/
instance : Add GeometricComplex := ⟨fun x y ↦ ofComplex (x.toComplex + y.toComplex)⟩

/-- Geometric negation `⊖ x = e_G(-log_G x)`. -/
instance : Neg GeometricComplex := ⟨fun x ↦ ofComplex (-x.toComplex)⟩

/-- Geometric multiplication `x ⊙ y = e_G(log_G x * log_G y)`. -/
instance : Mul GeometricComplex := ⟨fun x y ↦ ofComplex (x.toComplex * y.toComplex)⟩

/-- Geometric reciprocal `x⁻¹_G = e_G((log_G x)⁻¹)`. -/
noncomputable instance : Inv GeometricComplex := ⟨fun x ↦ ofComplex x.toComplex⁻¹⟩

@[simp, grind =] theorem toComplex_zero : (0 : GeometricComplex).toComplex = 0 := rfl

@[simp, grind =] theorem toComplex_one : (1 : GeometricComplex).toComplex = 1 := rfl

@[simp, grind =]
theorem toComplex_add (x y : GeometricComplex) : (x + y).toComplex = x.toComplex + y.toComplex :=
  rfl

@[simp, grind =]
theorem toComplex_neg (x : GeometricComplex) : (-x).toComplex = -x.toComplex := rfl

@[simp, grind =]
theorem toComplex_mul (x y : GeometricComplex) : (x * y).toComplex = x.toComplex * y.toComplex :=
  rfl

@[simp, grind =]
theorem toComplex_inv (x : GeometricComplex) : x⁻¹.toComplex = x.toComplex⁻¹ := rfl

/-- `GeometricComplex` forms a commutative field isomorphic to `ℂ`. -/
noncomputable instance : Field GeometricComplex :=
  Field.ofMinimalAxioms GeometricComplex
    (fun a b c ↦ toComplex_injective (add_assoc _ _ _))
    (fun a ↦ toComplex_injective (zero_add _))
    (fun a ↦ toComplex_injective (neg_add_cancel _))
    (fun a b c ↦ toComplex_injective (mul_assoc _ _ _))
    (fun a b ↦ toComplex_injective (mul_comm _ _))
    (fun a ↦ toComplex_injective (one_mul _))
    (fun a ha ↦ toComplex_injective <| by
      have ha' : a.toComplex ≠ 0 := fun h ↦ ha (toComplex_injective h)
      exact mul_inv_cancel₀ ha')
    (toComplex_injective inv_zero)
    (fun a b c ↦ toComplex_injective (mul_add _ _ _))
    ⟨0, 1, fun h ↦ zero_ne_one (congrArg toComplex h)⟩

@[simp, grind =]
theorem toComplex_sub (x y : GeometricComplex) : (x - y).toComplex = x.toComplex - y.toComplex := by
  rw [sub_eq_add_neg, toComplex_add, toComplex_neg, sub_eq_add_neg]

@[simp, grind =]
theorem toComplex_div (x y : GeometricComplex) : (x / y).toComplex = x.toComplex / y.toComplex := by
  rw [div_eq_mul_inv, toComplex_mul, toComplex_inv, div_eq_mul_inv]

@[simp, grind =] theorem ofComplex_zero : ofComplex 0 = 0 := rfl

@[simp, grind =] theorem ofComplex_one : ofComplex 1 = 1 := rfl

@[simp, grind =]
theorem ofComplex_add (z w : ℂ) : ofComplex (z + w) = ofComplex z + ofComplex w := rfl

@[simp, grind =]
theorem ofComplex_neg (z : ℂ) : ofComplex (-z) = -ofComplex z := rfl

@[simp, grind =]
theorem ofComplex_sub (z w : ℂ) : ofComplex (z - w) = ofComplex z - ofComplex w :=
  toComplex_injective (by simp)

@[simp, grind =]
theorem ofComplex_mul (z w : ℂ) : ofComplex (z * w) = ofComplex z * ofComplex w := rfl

@[simp, grind =]
theorem ofComplex_inv (z : ℂ) : ofComplex z⁻¹ = (ofComplex z)⁻¹ := rfl

@[simp, grind =]
theorem ofComplex_div (z w : ℂ) : ofComplex (z / w) = ofComplex z / ofComplex w :=
  toComplex_injective (by simp)

/-- Ring isomorphism `ℂ ≃+* GeometricComplex` given by `ofComplex` ($e_G$). -/
def ofComplexRingEquiv : ℂ ≃+* GeometricComplex where
  toFun := ofComplex
  invFun := toComplex
  left_inv := toComplex_ofComplex
  right_inv := ofComplex_toComplex
  map_mul' := ofComplex_mul
  map_add' := ofComplex_add

@[simp, grind =]
theorem ofComplexRingEquiv_apply (z : ℂ) : ofComplexRingEquiv z = ofComplex z := rfl

@[simp, grind =]
theorem ofComplexRingEquiv_symm_apply (x : GeometricComplex) :
    ofComplexRingEquiv.symm x = x.toComplex := rfl

@[simp, grind =]
theorem toComplex_natCast (n : ℕ) : (n : GeometricComplex).toComplex = (n : ℂ) :=
  map_natCast ofComplexRingEquiv.symm.toRingHom n

@[simp, grind =]
theorem toComplex_intCast (z : ℤ) : (z : GeometricComplex).toComplex = (z : ℂ) :=
  map_intCast ofComplexRingEquiv.symm.toRingHom z

@[simp, grind =]
theorem toComplex_pow (x : GeometricComplex) (n : ℕ) : (x ^ n).toComplex = x.toComplex ^ n :=
  map_pow ofComplexRingEquiv.symm.toRingHom x n

/-- Canonical embedding of the geometric real field `ℝ(G)` into `ℂ(G)`. -/
noncomputable def ofGeometricReal : GeometricReal →+* GeometricComplex where
  toFun r := ofComplex (GeometricReal.toReal r)
  map_one' := by simp
  map_mul' x y := by simp
  map_zero' := by simp
  map_add' x y := by simp

@[simp, grind =]
theorem toComplex_ofGeometricReal (r : GeometricReal) :
    (ofGeometricReal r).toComplex = (GeometricReal.toReal r : ℂ) := rfl

/-- Geometric modulus $|x|^G = \exp(\|\log_G x\|) \in \mathbb{R}(G)$. -/
noncomputable def gnorm (x : GeometricComplex) : GeometricReal :=
  GeometricReal.ofReal ‖x.toComplex‖

/-- Definitional formula for `GeometricComplex.gnorm`. -/
theorem gnorm_def (x : GeometricComplex) : gnorm x = GeometricReal.ofReal ‖x.toComplex‖ := rfl

@[simp, grind =]
theorem toReal_gnorm (x : GeometricComplex) : GeometricReal.toReal (gnorm x) = ‖x.toComplex‖ :=
  GeometricReal.toReal_ofReal _

@[simp, grind =]
theorem val_gnorm (x : GeometricComplex) : (gnorm x).val = Real.exp ‖x.toComplex‖ := rfl

/-- Lower bound `1 ≤ (gnorm x).val` in `ℝ`. -/
theorem one_le_val_gnorm (x : GeometricComplex) : 1 ≤ (gnorm x).val :=
  Real.one_le_exp (norm_nonneg _)

theorem gnorm_ge_zero (x : GeometricComplex) : (0 : GeometricReal) ≤ gnorm x :=
  one_le_val_gnorm x

@[simp, grind =]
theorem gnorm_zero : gnorm 0 = 0 := GeometricReal.toReal_injective (by simp)

@[simp, grind =]
theorem gnorm_one : gnorm 1 = 1 := GeometricReal.toReal_injective (by simp)

@[simp, grind =]
theorem gnorm_neg (x : GeometricComplex) : gnorm (-x) = gnorm x :=
  GeometricReal.toReal_injective (by simp)

theorem gnorm_eq_zero_iff {x : GeometricComplex} : gnorm x = 0 ↔ x = 0 := by
  rw [← GeometricReal.toReal_inj, toReal_gnorm, GeometricReal.toReal_zero, norm_eq_zero,
    ← toComplex_zero, toComplex_inj]

/-- Definiteness of `gnorm`: `(gnorm x).val = 1` iff `x = 0`. -/
theorem val_gnorm_eq_one_iff {x : GeometricComplex} : (gnorm x).val = 1 ↔ x = 0 := by
  rw [← gnorm_eq_zero_iff]
  exact ⟨fun h ↦ GeometricReal.ext h, fun h ↦ congrArg GeometricReal.val h⟩

/-- Unit-ball equivalence: `gnorm x ≤ 1` in `GeometricReal` iff `‖x.toComplex‖ ≤ 1` in `ℂ`. -/
theorem gnorm_le_one_iff {x : GeometricComplex} : gnorm x ≤ 1 ↔ ‖x.toComplex‖ ≤ 1 := by
  rw [← GeometricReal.toReal_le_toReal, toReal_gnorm, GeometricReal.toReal_one]

/-- Real unit-ball equivalence: `(gnorm x).val ≤ Real.exp 1` iff `‖x.toComplex‖ ≤ 1`. -/
theorem val_gnorm_le_exp_one_iff {x : GeometricComplex} :
    (gnorm x).val ≤ Real.exp 1 ↔ ‖x.toComplex‖ ≤ 1 := by
  rw [val_gnorm, Real.exp_le_exp]

/-- Triangle inequality for `gnorm` in `ℝ(G)`. -/
theorem gnorm_add_le (x y : GeometricComplex) : gnorm (x + y) ≤ gnorm x + gnorm y := by
  rw [← GeometricReal.toReal_le_toReal]
  simp only [toReal_gnorm, toComplex_add, GeometricReal.toReal_add]
  exact norm_add_le _ _

theorem gnorm_sub_le (x y : GeometricComplex) : gnorm (x - y) ≤ gnorm x + gnorm y := by
  simpa [sub_eq_add_neg, gnorm_neg] using gnorm_add_le x (-y)

/-- Multiplicativity of `gnorm` under geometric multiplication `⊙`. -/
theorem gnorm_mul (x y : GeometricComplex) : gnorm (x * y) = gnorm x * gnorm y :=
  GeometricReal.toReal_injective (by simp)

theorem gnorm_ofGeometricReal (r : GeometricReal) :
    gnorm (ofGeometricReal r) = GeometricReal.gabs r :=
  GeometricReal.toReal_injective (by simp)

theorem gnorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → GeometricComplex) :
    gnorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, gnorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (gnorm_add_le _ _).trans (add_le_add_right ih _)

/-- Normed field structure on `GeometricComplex` induced from `ℂ` via `ofComplexRingEquiv.symm`
(`toComplex`), with `‖x‖ = ‖x.toComplex‖`, so that `gnorm x = GeometricReal.ofReal ‖x‖` and
`|x ⊖ y|^G → 1 ↔ dist x y → 0`. -/
noncomputable instance : NormedField GeometricComplex :=
  NormedField.induced GeometricComplex ℂ ofComplexRingEquiv.symm.toRingHom toComplex_injective

@[simp, grind =]
theorem norm_eq_norm_toComplex (x : GeometricComplex) : ‖x‖ = ‖x.toComplex‖ := rfl

theorem dist_eq_dist_toComplex (x y : GeometricComplex) : dist x y = dist x.toComplex y.toComplex :=
  rfl

/-- `toComplex : GeometricComplex → ℂ` is an isometry. -/
theorem isometry_toComplex : Isometry GeometricComplex.toComplex :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- `ofComplex : ℂ → GeometricComplex` is an isometry. -/
theorem isometry_ofComplex : Isometry ofComplex :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- `GeometricComplex` is complete (isometric to `ℂ` via `toComplex`). -/
instance : CompleteSpace GeometricComplex :=
  (isometry_toComplex.isUniformInducing.completeSpace_congr equivComplex.symm.surjective).2
    inferInstance

/-- `toComplex : GeometricComplex → ℂ` is continuous. -/
theorem continuous_toComplex : Continuous toComplex :=
  isometry_toComplex.continuous

/-- `ofComplex : ℂ → GeometricComplex` is continuous. -/
theorem continuous_ofComplex : Continuous ofComplex :=
  isometry_ofComplex.continuous

/-- Geometric limit equivalence: $|x_i \ominus L|^G \to 1$ in $\mathbb{R}$ if and only if
$x_i \to L$ in `GeometricComplex` (equivalently `x_i.toComplex → L.toComplex` in `ℂ`). -/
theorem tendsto_val_gnorm_sub_one_iff {ι : Type*} {F : Filter ι} {x : ι → GeometricComplex}
    {L : GeometricComplex} :
    Tendsto (fun i ↦ (gnorm (x i - L)).val) F (𝓝 1) ↔ Tendsto x F (𝓝 L) := by
  constructor
  · intro h
    have hlog : Tendsto (fun i ↦ Real.log (gnorm (x i - L)).val) F (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp h
    simp only [val_gnorm, Real.log_exp, Real.log_one] at hlog
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hlog ε hε] with i hi
    rw [dist_eq_norm, norm_eq_norm_toComplex]
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hi
  · intro h
    have hdist : Tendsto (fun i ↦ dist (x i) L) F (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 h
    have hexp := (Real.continuous_exp.tendsto 0).comp hdist
    simpa [Function.comp_def, val_gnorm, dist_eq_norm, norm_eq_norm_toComplex, Real.exp_zero]
      using hexp

/-- Continuity equivalence: `x i → L` in `GeometricComplex` iff `(x i).toComplex → L.toComplex`. -/
theorem tendsto_iff_toComplex {ι : Type*} {F : Filter ι} {x : ι → GeometricComplex}
    {L : GeometricComplex} :
    Tendsto x F (𝓝 L) ↔ Tendsto (fun i ↦ (x i).toComplex) F (𝓝 L.toComplex) := by
  constructor
  · intro h
    exact (continuous_toComplex.tendsto L).comp h
  · intro h
    have hcomp := (continuous_ofComplex.tendsto L.toComplex).comp h
    simpa [Function.comp_def] using hcomp

end GeometricComplex

end GeometricCalculus
