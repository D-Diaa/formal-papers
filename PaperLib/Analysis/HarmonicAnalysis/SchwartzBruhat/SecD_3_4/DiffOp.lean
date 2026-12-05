module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.PontryaginDual

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# One-Parameter Subgroups, Quasi-Characters, Smooth Functions, and Invariant Differential Operators

Foundational harmonic analysis infrastructure for one-parameter subgroups, quasi-characters,
smooth functions, and translation-invariant differential operators on commutative topological
groups: exponential classification of continuous homomorphisms from `(ℝ, +)` into `(ℝ_{>0}, *)`
and `(ℂ, *)`; continuous one-parameter subgroups `OneParamSubgroup G` as a real vector space;
quasi-characters `QuasiChar G := G →ₜ* ℂˣ`, `PontryaginDual.toQuasiChar`, and `charSlope`;
smooth functions `SmoothFun G`, directional derivatives `SmoothFun.dirDeriv` (Leibniz rule,
translation invariance, Schwarz symmetry, linearity in the one-parameter subgroup), and
`SmoothFun.invOp`; and the commutative `ℂ`-subalgebra `invariantDiffOpAlgebra G`, its character
symbol `symbol D c = (D c)(1)`, and its formal adjoint `formalAdjoint D = ι ∘ D ∘ ι`.

## Main declarations

* `SchwartzBruhat.eq_exp_log_one_mul_of_continuous_hom_real_pos`,
  `SchwartzBruhat.existsUnique_exp_eq_of_continuous_hom_real_pos`,
  `SchwartzBruhat.existsUnique_cexp_eq_of_continuous_hom_complex`,
  `SchwartzBruhat.hasDerivAt_of_continuous_hom_complex`.
* `SchwartzBruhat.OneParamSubgroup`, `SchwartzBruhat.QuasiChar`,
  `SchwartzBruhat.QuasiChar.eval`, `SchwartzBruhat.PontryaginDual.toQuasiChar`,
  `SchwartzBruhat.charSlope`, `SchwartzBruhat.quasiChar_oneParam_eq_cexp`,
  `SchwartzBruhat.hasDerivAt_quasiChar_oneParam`.
* `SchwartzBruhat.rawDirDeriv`, `SchwartzBruhat.iteratedDirDeriv`, `SchwartzBruhat.IsSmooth`,
  `SchwartzBruhat.SmoothFun`, `SchwartzBruhat.SmoothFun.translate`,
  `SchwartzBruhat.SmoothFun.dirDeriv`, `SchwartzBruhat.SmoothFun.dirDeriv_comm`,
  `SchwartzBruhat.SmoothFun.invOp`, `SchwartzBruhat.QuasiChar.toSmoothFun`.
* `SchwartzBruhat.invariantDiffOpAlgebra`, `SchwartzBruhat.dirDerivOp`,
  `SchwartzBruhat.invariantDiffOp_mul_comm`, `SchwartzBruhat.symbol`,
  `SchwartzBruhat.apply_quasiChar`, `SchwartzBruhat.symbolAlgHom`,
  `SchwartzBruhat.formalAdjoint`.

## Source correspondence

* Reusable harmonic analysis infrastructure for one-parameter subgroups, quasi-characters,
  smooth functions, invariant differential operators, symbols, and formal adjoints on
  commutative topological groups.
-/

@[expose] public section

namespace SchwartzBruhat

open scoped ContDiff Topology

/-! ### Exponential classification of continuous homomorphisms from `(ℝ, +)` -/

section ContinuousHomExp

/-- A continuous homomorphism from `(ℝ, +)` to `(ℝ_{>0}, *)` is `x ↦ exp (log (f 1) * x)`. -/
theorem eq_exp_log_one_mul_of_continuous_hom_real_pos {f : ℝ → ℝ} (hf : Continuous f)
    (hmul : ∀ x y : ℝ, f (x + y) = f x * f y) (hpos : ∀ x : ℝ, 0 < f x) :
    ∀ x : ℝ, f x = Real.exp (Real.log (f 1) * x) := by
  let g : ℝ →+ ℝ :=
    { toFun := fun x ↦ Real.log (f x)
      map_zero' := by
        have h0 : f 0 = 1 :=
          mul_left_cancel₀ (hpos 0).ne' (by simpa [add_zero] using (hmul 0 0).symm)
        simp [h0]
      map_add' := fun x y ↦ by rw [hmul, Real.log_mul (hpos x).ne' (hpos y).ne'] }
  intro x
  have hlog : Real.log (f x) = Real.log (f 1) * x := by
    simpa [g, smul_eq_mul, mul_comm] using map_real_smul g (hf.log fun y ↦ (hpos y).ne') x 1
  rw [← hlog, Real.exp_log (hpos x)]

/-- Every continuous homomorphism from `(ℝ, +)` to `(ℝ_{>0}, *)` is uniquely of the form
`x ↦ exp (r * x)` for a real scalar `r`. -/
theorem existsUnique_exp_eq_of_continuous_hom_real_pos {f : ℝ → ℝ} (hf : Continuous f)
    (hmul : ∀ x y : ℝ, f (x + y) = f x * f y) (hpos : ∀ x : ℝ, 0 < f x) :
    ∃! r : ℝ, ∀ x : ℝ, f x = Real.exp (r * x) :=
  ⟨Real.log (f 1), eq_exp_log_one_mul_of_continuous_hom_real_pos hf hmul hpos, fun r hr ↦ by
    have h1 := hr 1; rw [mul_one] at h1; rw [h1, Real.log_exp]⟩

private lemma hasDerivAt_cexp_mul_ofReal (lam : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)))
      (lam * Complex.exp (lam * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ lam * (t : ℂ)) lam x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul lam
  simpa [mul_comm] using hlin.cexp

private lemma complex_hom_hasDerivAt {f : ℝ → ℂ} (hf : Continuous f) (h0 : f 0 = 1)
    (hmul : ∀ x y : ℝ, f (x + y) = f x * f y) :
    ∃ lam : ℂ, ∀ t : ℝ, HasDerivAt f (lam * f t) t := by
  have hcont0 : Filter.Tendsto (fun u : ℝ ↦ ‖f u - 1‖) (𝓝 0) (𝓝 0) := by
    simpa using ((h0 ▸ hf.continuousAt : Filter.Tendsto f (𝓝 0) (𝓝 (1 : ℂ))).sub
      (tendsto_const_nhds (x := (1 : ℂ)))).norm
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hcont0 (1 / 2) (by norm_num)
  set a : ℝ := δ / 2; have ha_pos : 0 < a := half_pos hδ_pos
  set c : ℂ := ∫ u in (0 : ℝ)..a, f u
  have hsub_bound : ‖c - (a : ℂ)‖ ≤ a / 2 := by
    have hsub : c - (a : ℂ) = ∫ u in (0 : ℝ)..a, (f u - 1) := by
      rw [intervalIntegral.integral_sub (hf.intervalIntegrable 0 a) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    rw [hsub]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := a)
      (f := fun u : ℝ ↦ f u - 1) (C := (1 / 2 : ℝ)) fun u hu ↦ by
        rw [Set.uIoc_of_le ha_pos.le] at hu
        have hlt := hδ (show dist u 0 < δ by
          rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
          exact lt_of_le_of_lt hu.2 (by dsimp [a]; linarith))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt; exact hlt.le
    rw [sub_zero, abs_of_pos ha_pos] at hnorm; linarith
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    rw [hc0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha_pos] at hsub_bound; linarith
  have hshift : ∀ t : ℝ, c * f t = ∫ u in t..(t + a), f u := fun t ↦ by
    have hmul_int : ∫ u in (0 : ℝ)..a, f (t + u) = c * f t := by
      rw [show (fun u : ℝ ↦ f (t + u)) = fun u : ℝ ↦ f u * f t from
        funext fun u ↦ by rw [hmul, mul_comm], intervalIntegral.integral_mul_const]
    have hcomp := intervalIntegral.integral_comp_add_left f t (a := (0 : ℝ)) (b := a)
    rw [add_zero] at hcomp; rw [← hmul_int, hcomp]
  refine ⟨c⁻¹ * (f a - 1), fun t ↦ ?_⟩
  have h1 := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    (hf.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)) hf.continuousAt
  have h2 := (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 (t + a))
    (hf.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 (t + a)))
    hf.continuousAt).comp_add_const t a
  have hmul_deriv : HasDerivAt (fun x : ℝ ↦ c * f x) (f (t + a) - f t) t := by
    rw [show (fun x : ℝ ↦ c * f x) =
        fun x : ℝ ↦ (∫ u in (0 : ℝ)..(x + a), f u) - ∫ u in (0 : ℝ)..x, f u from
      funext fun x ↦ (hshift x).trans <| eq_sub_of_add_eq' <|
        intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable 0 x) (hf.intervalIntegrable x (x + a))]
    exact h2.sub h1
  have hf_deriv := hmul_deriv.const_mul c⁻¹
  rw [show (fun x : ℝ ↦ c⁻¹ * (c * f x)) = f from
    funext fun x ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]] at hf_deriv
  convert hf_deriv using 1; rw [hmul, mul_comm (f t) (f a)]; ring

/-- Every continuous homomorphism from `(ℝ, +)` to `(ℂ, *)` with `f 0 = 1` is uniquely of the form
`x ↦ exp (lam * x)` for a complex scalar `lam`. -/
theorem existsUnique_cexp_eq_of_continuous_hom_complex {f : ℝ → ℂ} (hf : Continuous f)
    (h0 : f 0 = 1) (hmul : ∀ x y : ℝ, f (x + y) = f x * f y) :
    ∃! lam : ℂ, ∀ x : ℝ, f x = Complex.exp (lam * (x : ℂ)) := by
  obtain ⟨lam, hderiv⟩ := complex_hom_hasDerivAt hf h0 hmul
  have hfun : ∀ x : ℝ, f x = Complex.exp (lam * (x : ℂ)) := fun x ↦ by
    let g : ℝ → ℂ := fun y ↦ f y * Complex.exp ((-lam) * (y : ℂ))
    have hg_deriv : ∀ y : ℝ, HasDerivAt g 0 y := fun y ↦ by
      convert (hderiv y).mul (hasDerivAt_cexp_mul_ofReal (-lam) y) using 1; ring
    have hx := is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
      (fun t ↦ (hg_deriv t).deriv) x 0
    simp only [g, h0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hx
    calc f x = f x * Complex.exp ((-lam) * (x : ℂ)) * Complex.exp (lam * (x : ℂ)) := by
          rw [mul_assoc, ← Complex.exp_add, ← add_mul, neg_add_cancel, zero_mul,
            Complex.exp_zero, mul_one]
      _ = Complex.exp (lam * (x : ℂ)) := by rw [hx, one_mul]
  refine ⟨lam, hfun, fun mu hmu ↦ ?_⟩
  have hderiv_mu : HasDerivAt f mu 0 := by
    rw [show f = fun x : ℝ ↦ Complex.exp (mu * (x : ℂ)) from funext hmu]
    simpa using hasDerivAt_cexp_mul_ofReal mu 0
  exact hderiv_mu.unique (by simpa [h0] using hderiv 0)

/-- A continuous homomorphism from `(ℝ, +)` to `(ℂ, *)` with `f 0 = 1` is everywhere
differentiable with `f'(t) = f'(0) * f(t)` and `f(t) = exp (f'(0) * t)`. -/
theorem hasDerivAt_of_continuous_hom_complex {f : ℝ → ℂ} (hf : Continuous f) (h0 : f 0 = 1)
    (hmul : ∀ x y : ℝ, f (x + y) = f x * f y) :
    (∀ t : ℝ, HasDerivAt f (deriv f 0 * f t) t) ∧
      (∀ t : ℝ, f t = Complex.exp (deriv f 0 * (t : ℂ))) := by
  obtain ⟨lam, hfun, _⟩ := existsUnique_cexp_eq_of_continuous_hom_complex hf h0 hmul
  have hderiv : ∀ t : ℝ, HasDerivAt f (lam * f t) t := fun t ↦ by
    rw [show f = fun x : ℝ ↦ Complex.exp (lam * (x : ℂ)) from funext hfun]
    exact hasDerivAt_cexp_mul_ofReal lam t
  rw [show deriv f 0 = lam by simpa [h0] using (hderiv 0).deriv]
  exact ⟨hderiv, hfun⟩

end ContinuousHomExp

/-! ### Continuous one-parameter subgroups -/

section OneParamSubgroup

/-- A continuous one-parameter subgroup of a topological monoid `G`, packaged as a continuous
monoid homomorphism `Multiplicative ℝ →ₜ* G`. -/
@[ext]
structure OneParamSubgroup (G : Type*) [Monoid G] [TopologicalSpace G] where
  /-- The underlying continuous monoid homomorphism from `Multiplicative ℝ` to `G`. -/
  toHom : Multiplicative ℝ →ₜ* G

namespace OneParamSubgroup

section Monoid
variable {G : Type*} [Monoid G] [TopologicalSpace G]

instance : FunLike (OneParamSubgroup G) ℝ G where
  coe b t := b.toHom (Multiplicative.ofAdd t)
  coe_injective _ _ h := OneParamSubgroup.ext <|
    ContinuousMonoidHom.ext fun x ↦ congrFun h (Multiplicative.toAdd x)

@[simp] theorem toHom_apply (b : OneParamSubgroup G) (t : ℝ) :
    b.toHom (Multiplicative.ofAdd t) = b t := rfl

@[simp] theorem map_zero (b : OneParamSubgroup G) : b 0 = 1 := b.toHom.map_one

@[simp] theorem map_add (b : OneParamSubgroup G) (s t : ℝ) : b (s + t) = b s * b t :=
  b.toHom.map_mul (Multiplicative.ofAdd s) (Multiplicative.ofAdd t)

@[simp, fun_prop] theorem continuous (b : OneParamSubgroup G) : Continuous b := b.toHom.continuous

end Monoid

section Group
variable {G : Type*} [Group G] [TopologicalSpace G]

@[simp] theorem map_neg (b : OneParamSubgroup G) (t : ℝ) : b (-t) = (b t)⁻¹ :=
  b.toHom.map_inv (Multiplicative.ofAdd t)

end Group

section CommGroup
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

instance : Zero (OneParamSubgroup G) := ⟨⟨1⟩⟩

instance : Add (OneParamSubgroup G) := ⟨fun b₁ b₂ ↦ ⟨b₁.toHom * b₂.toHom⟩⟩

instance : Neg (OneParamSubgroup G) := ⟨fun b ↦ ⟨b.toHom⁻¹⟩⟩

instance : Sub (OneParamSubgroup G) := ⟨fun b₁ b₂ ↦ ⟨b₁.toHom / b₂.toHom⟩⟩

instance : SMul ℝ (OneParamSubgroup G) :=
  ⟨fun r b ↦
    ⟨{ toFun := fun x ↦ b.toHom (Multiplicative.ofAdd (r * Multiplicative.toAdd x))
       map_one' := by simp
       map_mul' := fun x y ↦ by
         change b (r * (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
           b (r * Multiplicative.toAdd x) * b (r * Multiplicative.toAdd y)
         rw [mul_add, b.map_add]
       continuous_toFun := b.continuous.comp (continuous_const.mul continuous_id) }⟩⟩

omit [IsTopologicalGroup G] in
@[simp] theorem zero_apply (t : ℝ) : (0 : OneParamSubgroup G) t = 1 := rfl

@[simp] theorem add_apply (b₁ b₂ : OneParamSubgroup G) (t : ℝ) : (b₁ + b₂) t = b₁ t * b₂ t := rfl

@[simp] theorem neg_apply (b : OneParamSubgroup G) (t : ℝ) : (-b) t = (b t)⁻¹ := rfl

@[simp] theorem sub_apply (b₁ b₂ : OneParamSubgroup G) (t : ℝ) : (b₁ - b₂) t = b₁ t / b₂ t := rfl

omit [IsTopologicalGroup G] in
@[simp] theorem smul_apply (r : ℝ) (b : OneParamSubgroup G) (t : ℝ) : (r • b) t = b (r * t) := rfl

instance : AddCommGroup (OneParamSubgroup G) where
  add_assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ mul_assoc _ _ _
  zero_add _ := DFunLike.ext _ _ fun _ ↦ one_mul _
  add_zero _ := DFunLike.ext _ _ fun _ ↦ mul_one _
  add_comm _ _ := DFunLike.ext _ _ fun _ ↦ mul_comm _ _
  neg_add_cancel _ := DFunLike.ext _ _ fun _ ↦ inv_mul_cancel _
  sub_eq_add_neg _ _ := DFunLike.ext _ _ fun _ ↦ div_eq_mul_inv _ _
  nsmul := nsmulRec; zsmul := zsmulRec

instance : Module ℝ (OneParamSubgroup G) where
  one_smul _ := DFunLike.ext _ _ fun _ ↦ by simp
  mul_smul _ _ b := DFunLike.ext _ _ fun _ ↦ by simp only [smul_apply]; exact congrArg b (by ring)
  smul_zero _ := DFunLike.ext _ _ fun _ ↦ by simp
  smul_add _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp
  add_smul _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp [add_mul]
  zero_smul _ := DFunLike.ext _ _ fun _ ↦ by simp

end CommGroup

end OneParamSubgroup

end OneParamSubgroup

/-! ### Quasi-characters and infinitesimal slopes -/

section QuasiChar

/-- A quasi-character on a topological monoid `G` is a continuous monoid homomorphism into `ℂˣ`. -/
abbrev QuasiChar (G : Type*) [Monoid G] [TopologicalSpace G] := G →ₜ* ℂˣ

namespace QuasiChar

section Monoid
variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- Evaluate a quasi-character as a complex number. -/
def eval (c : QuasiChar G) (g : G) : ℂ := (c g : ℂ)

theorem eval_def (c : QuasiChar G) (g : G) : c.eval g = (c g : ℂ) := rfl

@[simp] theorem eval_one (c : QuasiChar G) : c.eval 1 = 1 := by simp [eval]

@[simp] theorem eval_mul (c : QuasiChar G) (g₁ g₂ : G) :
    c.eval (g₁ * g₂) = c.eval g₁ * c.eval g₂ := by simp [eval]

@[simp] theorem eval_ne_zero (c : QuasiChar G) (g : G) : c.eval g ≠ 0 := Units.ne_zero (c g)

@[simp, fun_prop] theorem continuous_eval (c : QuasiChar G) : Continuous c.eval :=
  Units.continuous_val.comp c.continuous

@[simp] theorem eval_one_quasiChar (g : G) : (1 : QuasiChar G).eval g = 1 := rfl

@[simp] theorem eval_mul_quasiChar (c₁ c₂ : QuasiChar G) (g : G) :
    (c₁ * c₂).eval g = c₁.eval g * c₂.eval g := rfl

@[simp] theorem eval_inv_quasiChar (c : QuasiChar G) (g : G) : c⁻¹.eval g = (c.eval g)⁻¹ :=
  Units.val_inv_eq_inv_val (c g)

end Monoid

section Group
variable {G : Type*} [Group G] [TopologicalSpace G]

@[simp] theorem eval_inv (c : QuasiChar G) (g : G) : c.eval g⁻¹ = (c.eval g)⁻¹ := by
  rw [eval, map_inv, Units.val_inv_eq_inv_val, ← eval]

end Group

end QuasiChar

/-- Continuous monoid homomorphism embedding the unit circle `Circle` into `ℂˣ`. -/
noncomputable def circleToUnitsCont : Circle →ₜ* ℂˣ where
  toFun := Circle.toUnits
  map_one' := Circle.toUnits.map_one
  map_mul' := Circle.toUnits.map_mul
  continuous_toFun := Units.continuous_iff.2
    ⟨continuous_subtype_val, by
      have h : (fun x : Circle ↦ ((Circle.toUnits x)⁻¹ : ℂˣ).val) =
          fun x : Circle ↦ (x⁻¹ : Circle).val := funext fun x ↦ by
        rw [← map_inv, Circle.toUnits_apply]; rfl
      rw [h]; exact continuous_subtype_val.comp continuous_inv⟩

/-- Canonical embedding of unitary characters (`PontryaginDual G`) into `QuasiChar G`. -/
noncomputable def PontryaginDual.toQuasiChar {G : Type*} [Monoid G] [TopologicalSpace G] :
    _root_.PontryaginDual G →ₜ* QuasiChar G where
  toFun χ := circleToUnitsCont.comp χ
  map_one' := ContinuousMonoidHom.ext fun _ ↦ map_one circleToUnitsCont
  map_mul' χ₁ χ₂ := ContinuousMonoidHom.ext fun g ↦ map_mul circleToUnitsCont (χ₁ g) (χ₂ g)
  continuous_toFun := circleToUnitsCont.continuous_comp_right

@[simp] theorem PontryaginDual.eval_toQuasiChar {G : Type*} [Monoid G] [TopologicalSpace G]
    (χ : _root_.PontryaginDual G) (g : G) : (PontryaginDual.toQuasiChar χ).eval g = (χ g : ℂ) := rfl

/-- The infinitesimal slope of a quasi-character `c` along a one-parameter subgroup `b`,
defined as the derivative of `t ↦ c.eval (b t)` at `t = 0`. -/
noncomputable def charSlope {G : Type*} [Monoid G] [TopologicalSpace G]
    (b : OneParamSubgroup G) (c : QuasiChar G) : ℂ :=
  deriv (fun t : ℝ ↦ c.eval (b t)) 0

/-- Along any one-parameter subgroup `b`, a quasi-character `c` satisfies
`d/dt c(b(t)) = charSlope b c * c(b(t))`. -/
theorem hasDerivAt_quasiChar_oneParam {G : Type*} [Monoid G] [TopologicalSpace G]
    (b : OneParamSubgroup G) (c : QuasiChar G) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c.eval (b u)) (charSlope b c * c.eval (b t)) t :=
  (hasDerivAt_of_continuous_hom_complex (c.continuous_eval.comp b.continuous)
    (by simp) (fun _ _ ↦ by simp)).1 t

/-- Along any one-parameter subgroup `b`, `c(b(t)) = exp (charSlope b c * t)`. -/
theorem quasiChar_oneParam_eq_cexp {G : Type*} [Monoid G] [TopologicalSpace G]
    (b : OneParamSubgroup G) (c : QuasiChar G) (t : ℝ) :
    c.eval (b t) = Complex.exp (charSlope b c * (t : ℂ)) :=
  (hasDerivAt_of_continuous_hom_complex (c.continuous_eval.comp b.continuous)
    (by simp) (fun _ _ ↦ by simp)).2 t

@[simp] theorem charSlope_one_quasiChar {G : Type*} [Monoid G] [TopologicalSpace G]
    (b : OneParamSubgroup G) : charSlope b (1 : QuasiChar G) = 0 := by simp [charSlope]

@[simp] theorem charSlope_mul_quasiChar {G : Type*} [Monoid G] [TopologicalSpace G]
    (b : OneParamSubgroup G) (c₁ c₂ : QuasiChar G) :
    charSlope b (c₁ * c₂) = charSlope b c₁ + charSlope b c₂ := by
  have hmul := (hasDerivAt_quasiChar_oneParam b c₁ 0).mul (hasDerivAt_quasiChar_oneParam b c₂ 0)
  change deriv ((fun u : ℝ ↦ c₁.eval (b u)) * (fun u : ℝ ↦ c₂.eval (b u))) 0 = _
  rw [hmul.deriv]; simp

@[simp] theorem charSlope_inv_quasiChar {G : Type*} [Monoid G] [TopologicalSpace G]
    (b : OneParamSubgroup G) (c : QuasiChar G) : charSlope b c⁻¹ = -charSlope b c := by
  have h := charSlope_mul_quasiChar b c⁻¹ c
  rw [inv_mul_cancel, charSlope_one_quasiChar] at h; exact eq_neg_of_add_eq_zero_left h.symm

section CommGroup
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
@[simp] theorem charSlope_zero_oneParam (c : QuasiChar G) :
    charSlope (0 : OneParamSubgroup G) c = 0 := by simp [charSlope]

@[simp] theorem charSlope_add_oneParam (b₁ b₂ : OneParamSubgroup G) (c : QuasiChar G) :
    charSlope (b₁ + b₂) c = charSlope b₁ c + charSlope b₂ c := by
  have hmul := (hasDerivAt_quasiChar_oneParam b₁ c 0).mul (hasDerivAt_quasiChar_oneParam b₂ c 0)
  rw [charSlope, show (fun u : ℝ ↦ c.eval ((b₁ + b₂) u)) =
    (fun u : ℝ ↦ c.eval (b₁ u)) * (fun u : ℝ ↦ c.eval (b₂ u)) from funext fun _ ↦ by simp,
    hmul.deriv]
  simp

omit [IsTopologicalGroup G] in
@[simp] theorem charSlope_smul_oneParam (r : ℝ) (b : OneParamSubgroup G) (c : QuasiChar G) :
    charSlope (r • b) c = (r : ℂ) * charSlope b c := by
  have hcomp := (hasDerivAt_quasiChar_oneParam b c (r * 0)).scomp 0
    (show HasDerivAt (fun t : ℝ ↦ r * t) r 0 by simpa using (hasDerivAt_id (0 : ℝ)).const_mul r)
  change deriv ((fun u : ℝ ↦ c.eval (b u)) ∘ fun t : ℝ ↦ r * t) 0 = _
  rw [hcomp.deriv]; simp [Complex.real_smul]

@[simp] theorem charSlope_neg_oneParam (b : OneParamSubgroup G) (c : QuasiChar G) :
    charSlope (-b) c = -charSlope b c := by
  rw [show -b = (-1 : ℝ) • b from (neg_one_smul ℝ b).symm, charSlope_smul_oneParam]; simp

end CommGroup

end QuasiChar

/-! ### Smooth functions, directional derivatives, and inversion -/

section SmoothFunctions

/-- Raw directional derivative of `f : G → ℂ` along a one-parameter subgroup `b` at `g ∈ G`. -/
noncomputable def rawDirDeriv {G : Type*} [CommGroup G] [TopologicalSpace G]
    (b : OneParamSubgroup G) (f : G → ℂ) (g : G) : ℂ :=
  deriv (fun t : ℝ ↦ f (g * b t)) 0

/-- Iterated directional derivative along a list of one-parameter subgroups, applying the head
element last: `iteratedDirDeriv (b :: bs) f = rawDirDeriv b (iteratedDirDeriv bs f)`. -/
noncomputable def iteratedDirDeriv {G : Type*} [CommGroup G] [TopologicalSpace G] :
    List (OneParamSubgroup G) → (G → ℂ) → (G → ℂ)
  | [], f => f
  | b :: bs, f => rawDirDeriv b (iteratedDirDeriv bs f)

@[simp] theorem iteratedDirDeriv_nil {G : Type*} [CommGroup G] [TopologicalSpace G] (f : G → ℂ) :
    iteratedDirDeriv ([] : List (OneParamSubgroup G)) f = f := rfl

@[simp] theorem iteratedDirDeriv_cons {G : Type*} [CommGroup G] [TopologicalSpace G]
    (b : OneParamSubgroup G) (bs : List (OneParamSubgroup G)) (f : G → ℂ) :
    iteratedDirDeriv (b :: bs) f = rawDirDeriv b (iteratedDirDeriv bs f) := rfl

theorem iteratedDirDeriv_append {G : Type*} [CommGroup G] [TopologicalSpace G]
    (bs₁ bs₂ : List (OneParamSubgroup G)) (f : G → ℂ) :
    iteratedDirDeriv (bs₁ ++ bs₂) f = iteratedDirDeriv bs₁ (iteratedDirDeriv bs₂ f) := by
  induction bs₁ with | nil => rfl | cons b bs₁ ih => simp [ih]

/-- Smoothness of `f : G → ℂ` on a commutative topological group: every iterated directional
derivative along one-parameter subgroups is continuous, and the pullback along every finite tuple
of one-parameter subgroups is `C^∞`. -/
def IsSmooth {G : Type*} [CommGroup G] [TopologicalSpace G] (f : G → ℂ) : Prop :=
  (∀ bs : List (OneParamSubgroup G), Continuous (iteratedDirDeriv bs f)) ∧
    (∀ (k : ℕ) (b : Fin k → OneParamSubgroup G) (g : G),
      ContDiff ℝ ∞ (fun t : Fin k → ℝ ↦ f (g * ∏ i, b i (t i))))

section RawHelpers
variable {G : Type*} [CommGroup G] [TopologicalSpace G]

private abbrev FinSmooth (f : G → ℂ) : Prop :=
  ∀ (k : ℕ) (b : Fin k → OneParamSubgroup G) (g : G),
    ContDiff ℝ ∞ (fun t : Fin k → ℝ ↦ f (g * ∏ i, b i (t i)))

private lemma finSmooth_along {f : G → ℂ} (hf : FinSmooth f) (b : OneParamSubgroup G) (g : G) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ f (g * b t)) := by
  have hcomp := (hf 1 (fun _ ↦ b) g).comp (contDiff_pi.2 fun _ : Fin 1 ↦ contDiff_id)
  have heq : ((fun t : Fin 1 → ℝ ↦ f (g * ∏ i : Fin 1, b (t i))) ∘
      fun x : ℝ ↦ fun _ : Fin 1 ↦ id x) = fun t : ℝ ↦ f (g * b t) := funext fun _ ↦ by simp
  rwa [heq] at hcomp

private lemma finSmooth_rawDirDeriv {f : G → ℂ} (hf : FinSmooth f) (b₀ : OneParamSubgroup G) :
    FinSmooth (rawDirDeriv b₀ f) := fun k b g ↦ by
  let Φ : (Fin k → ℝ) → ℝ → ℂ := fun t s ↦ f ((g * ∏ i, b i (t i)) * b₀ s)
  let consMap : (Fin k → ℝ) × ℝ → Fin (k + 1) → ℝ := fun p ↦ Fin.cons (α := fun _ ↦ ℝ) p.2 p.1
  have hcons : ContDiff ℝ ∞ consMap := contDiff_pi.2 fun j ↦ Fin.cases
    (by simpa [consMap] using contDiff_snd)
    (fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i).contDiff.comp
      contDiff_fst) j
  have hΦ : ContDiff ℝ ∞ (Function.uncurry Φ) := by
    let b' : Fin (k + 1) → OneParamSubgroup G := Fin.cons b₀ b
    have hcomp := (hf (k + 1) b' g).comp hcons
    have heq : ((fun t : Fin (k + 1) → ℝ ↦ f (g * ∏ j, b' j (t j))) ∘ consMap) =
        Function.uncurry Φ := funext fun p ↦ by
      simp only [Function.comp_apply, Function.uncurry, consMap, b', Φ, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      congr 1; rw [mul_assoc, mul_comm (b₀ p.2)]
    rwa [heq] at hcomp
  exact (hΦ.fderiv contDiff_const (by simp)).clm_apply contDiff_const

private lemma finSmooth_iter {f : G → ℂ} (hf : FinSmooth f) (bs : List (OneParamSubgroup G)) :
    FinSmooth (iteratedDirDeriv bs f) := by
  induction bs with | nil => exact hf | cons b bs ih => exact finSmooth_rawDirDeriv ih b

/-- Additivity of `rawDirDeriv` on functions smooth along finite tuples of one-parameter
subgroups. -/
theorem rawDirDeriv_add {f₁ f₂ : G → ℂ}
    (hf₁ : ∀ (k : ℕ) (b : Fin k → OneParamSubgroup G) (g : G),
      ContDiff ℝ ∞ (fun t : Fin k → ℝ ↦ f₁ (g * ∏ i, b i (t i))))
    (hf₂ : ∀ (k : ℕ) (b : Fin k → OneParamSubgroup G) (g : G),
      ContDiff ℝ ∞ (fun t : Fin k → ℝ ↦ f₂ (g * ∏ i, b i (t i))))
    (b : OneParamSubgroup G) : rawDirDeriv b (f₁ + f₂) = rawDirDeriv b f₁ + rawDirDeriv b f₂ :=
  funext fun g ↦ deriv_add ((finSmooth_along hf₁ b g).differentiable (by simp) 0)
    ((finSmooth_along hf₂ b g).differentiable (by simp) 0)

/-- Scalar linearity of `rawDirDeriv` on functions smooth along finite tuples of one-parameter
subgroups. -/
theorem rawDirDeriv_smul (z : ℂ) {f : G → ℂ}
    (hf : ∀ (k : ℕ) (b : Fin k → OneParamSubgroup G) (g : G),
      ContDiff ℝ ∞ (fun t : Fin k → ℝ ↦ f (g * ∏ i, b i (t i))))
    (b : OneParamSubgroup G) : rawDirDeriv b (z • f) = z • rawDirDeriv b f :=
  funext fun g ↦ deriv_const_mul z ((finSmooth_along hf b g).differentiable (by simp) 0)

private lemma rawDirDeriv_mul {f₁ f₂ : G → ℂ} (hf₁ : FinSmooth f₁) (hf₂ : FinSmooth f₂)
    (b : OneParamSubgroup G) :
    rawDirDeriv b (f₁ * f₂) = rawDirDeriv b f₁ * f₂ + f₁ * rawDirDeriv b f₂ := funext fun g ↦ by
  have h1 := ((finSmooth_along hf₁ b g).differentiable (by simp) 0).hasDerivAt
  have h2 := ((finSmooth_along hf₂ b g).differentiable (by simp) 0).hasDerivAt
  change deriv ((fun t : ℝ ↦ f₁ (g * b t)) * (fun t : ℝ ↦ f₂ (g * b t))) 0 = _
  rw [(h1.mul h2).deriv]; simp [rawDirDeriv, mul_comm]

private lemma iteratedDirDeriv_add {f₁ f₂ : G → ℂ} (hf₁ : FinSmooth f₁) (hf₂ : FinSmooth f₂)
    (bs : List (OneParamSubgroup G)) :
    iteratedDirDeriv bs (f₁ + f₂) = iteratedDirDeriv bs f₁ + iteratedDirDeriv bs f₂ := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [iteratedDirDeriv_cons, ih]
    exact rawDirDeriv_add (finSmooth_iter hf₁ bs) (finSmooth_iter hf₂ bs) b

private lemma iteratedDirDeriv_neg (bs : List (OneParamSubgroup G)) (f : G → ℂ) :
    iteratedDirDeriv bs (-f) = -iteratedDirDeriv bs f := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [iteratedDirDeriv_cons, ih]
    exact funext fun _ ↦ deriv.neg

private lemma iteratedDirDeriv_smul (z : ℂ) {f : G → ℂ} (hf : FinSmooth f)
    (bs : List (OneParamSubgroup G)) :
    iteratedDirDeriv bs (z • f) = z • iteratedDirDeriv bs f := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [iteratedDirDeriv_cons, ih]
    exact rawDirDeriv_smul z (finSmooth_iter hf bs) b

private lemma rawDirDeriv_translate (b : OneParamSubgroup G) (h : G) (f : G → ℂ) :
    rawDirDeriv b (fun g ↦ f (h * g)) = fun g ↦ rawDirDeriv b f (h * g) :=
  funext fun _ ↦ by simp [rawDirDeriv, mul_assoc]

private lemma iteratedDirDeriv_const_of_ne_nil (z : ℂ) (b : OneParamSubgroup G)
    (bs : List (OneParamSubgroup G)) :
    iteratedDirDeriv (b :: bs) (fun _ : G ↦ z) = fun _ : G ↦ 0 := by
  induction bs generalizing b with
  | nil => exact funext fun _ ↦ by simp [rawDirDeriv]
  | cons b' bs ih => rw [iteratedDirDeriv_cons, ih b']; exact funext fun _ ↦ by simp [rawDirDeriv]

/-- Constant functions are smooth on `G`. -/
theorem isSmooth_const (z : ℂ) : IsSmooth (fun _ : G ↦ z) :=
  ⟨fun bs ↦ match bs with
    | [] => continuous_const
    | b :: bs => by rw [iteratedDirDeriv_const_of_ne_nil]; exact continuous_const,
   fun _ _ _ ↦ contDiff_const⟩

/-- Directional derivatives preserve smoothness. -/
theorem isSmooth_rawDirDeriv {f : G → ℂ} (hf : IsSmooth f) (b : OneParamSubgroup G) :
    IsSmooth (rawDirDeriv b f) :=
  ⟨fun bs ↦ by simpa [iteratedDirDeriv_append] using hf.1 (bs ++ [b]),
    finSmooth_rawDirDeriv hf.2 b⟩

/-- Pointwise sum of smooth functions is smooth. -/
theorem isSmooth_add {f₁ f₂ : G → ℂ} (hf₁ : IsSmooth f₁) (hf₂ : IsSmooth f₂) :
    IsSmooth (f₁ + f₂) :=
  ⟨fun bs ↦ by rw [iteratedDirDeriv_add hf₁.2 hf₂.2 bs]; exact (hf₁.1 bs).add (hf₂.1 bs),
    fun k b g ↦ (hf₁.2 k b g).add (hf₂.2 k b g)⟩

/-- Pointwise negation of a smooth function is smooth. -/
theorem isSmooth_neg {f : G → ℂ} (hf : IsSmooth f) : IsSmooth (-f) :=
  ⟨fun bs ↦ by rw [iteratedDirDeriv_neg]; exact (hf.1 bs).neg, fun k b g ↦ (hf.2 k b g).neg⟩

/-- Pointwise scalar multiple of a smooth function is smooth. -/
theorem isSmooth_smul (z : ℂ) {f : G → ℂ} (hf : IsSmooth f) : IsSmooth (z • f) :=
  ⟨fun bs ↦ by rw [iteratedDirDeriv_smul z hf.2 bs]; exact continuous_const.mul (hf.1 bs),
    fun k b g ↦ contDiff_const.mul (hf.2 k b g)⟩

/-- Pointwise product of smooth functions is smooth. -/
theorem isSmooth_mul {f₁ f₂ : G → ℂ} (hf₁ : IsSmooth f₁) (hf₂ : IsSmooth f₂) :
    IsSmooth (f₁ * f₂) := by
  refine ⟨fun bs ↦ ?_, fun k b g ↦ (hf₁.2 k b g).mul (hf₂.2 k b g)⟩
  induction bs using List.reverseRecOn generalizing f₁ f₂ with
  | nil => exact (hf₁.1 []).mul (hf₂.1 [])
  | append_singleton bs b ih =>
    rw [iteratedDirDeriv_append, iteratedDirDeriv_cons, iteratedDirDeriv_nil,
      rawDirDeriv_mul hf₁.2 hf₂.2 b,
      iteratedDirDeriv_add
        (fun k b' g ↦ (finSmooth_rawDirDeriv hf₁.2 b k b' g).mul (hf₂.2 k b' g))
        (fun k b' g ↦ (hf₁.2 k b' g).mul (finSmooth_rawDirDeriv hf₂.2 b k b' g)) bs]
    exact (ih (isSmooth_rawDirDeriv hf₁ b) hf₂).add (ih hf₁ (isSmooth_rawDirDeriv hf₂ b))

/-- Left translation preserves smoothness. -/
theorem isSmooth_translate [IsTopologicalGroup G] (h : G) {f : G → ℂ} (hf : IsSmooth f) :
    IsSmooth (fun g ↦ f (h * g)) := by
  have hiter : ∀ bs : List (OneParamSubgroup G),
      iteratedDirDeriv bs (fun g ↦ f (h * g)) = fun g ↦ iteratedDirDeriv bs f (h * g) := by
    intro bs; induction bs with | nil => rfl | cons b bs ih => simp [ih, rawDirDeriv_translate]
  exact ⟨fun bs ↦ by rw [hiter]; exact (hf.1 bs).comp (continuous_const.mul continuous_id),
    fun k b g ↦ by simpa [mul_assoc] using hf.2 k b (h * g)⟩

private lemma rawDirDeriv_inv [IsTopologicalGroup G] (b : OneParamSubgroup G) (f : G → ℂ) :
    rawDirDeriv b (fun g ↦ f g⁻¹) = fun g ↦ rawDirDeriv (-b) f g⁻¹ :=
  funext fun _ ↦ by simp only [rawDirDeriv, OneParamSubgroup.neg_apply, mul_inv]

/-- Inversion preserves smoothness. -/
theorem isSmooth_inv [IsTopologicalGroup G] {f : G → ℂ} (hf : IsSmooth f) :
    IsSmooth (fun g ↦ f g⁻¹) := by
  have hiter : ∀ bs : List (OneParamSubgroup G),
      iteratedDirDeriv bs (fun g ↦ f g⁻¹) = fun g ↦ iteratedDirDeriv (bs.map Neg.neg) f g⁻¹ := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [iteratedDirDeriv_cons, List.map_cons, ih]; exact rawDirDeriv_inv b _
  refine ⟨fun bs ↦ by rw [hiter]; exact (hf.1 (bs.map Neg.neg)).comp continuous_inv,
    fun k b g ↦ ?_⟩
  have heq : (fun t : Fin k → ℝ ↦ f (g⁻¹ * ∏ i, (-b i) (t i))) =
      fun t : Fin k → ℝ ↦ f (g * ∏ i, b i (t i))⁻¹ := funext fun t ↦ by
    simp [Finset.prod_inv_distrib, mul_comm]
  rw [← heq]; exact hf.2 k (fun i ↦ -b i) g⁻¹

end RawHelpers

/-- Smooth complex-valued functions on a commutative topological group `G`. -/
@[ext]
structure SmoothFun (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] where
  /-- The underlying function `G → ℂ`. -/
  toFun : G → ℂ
  /-- Proof that the function is smooth along all one-parameter subgroups. -/
  isSmooth' : IsSmooth toFun

namespace SmoothFun

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

instance : FunLike (SmoothFun G) G ℂ where
  coe f := f.toFun; coe_injective _ _ h := SmoothFun.ext h

instance : ContinuousMapClass (SmoothFun G) G ℂ where
  map_continuous f := f.isSmooth'.1 []

/-- Every smooth function on `G` is continuous. -/
@[fun_prop] theorem continuous (f : SmoothFun G) : Continuous f := f.isSmooth'.1 []

instance : Zero (SmoothFun G) := ⟨⟨0, isSmooth_const 0⟩⟩

instance : One (SmoothFun G) := ⟨⟨1, isSmooth_const 1⟩⟩

instance : Add (SmoothFun G) :=
  ⟨fun f₁ f₂ ↦ ⟨f₁.toFun + f₂.toFun, isSmooth_add f₁.isSmooth' f₂.isSmooth'⟩⟩

instance : Neg (SmoothFun G) := ⟨fun f ↦ ⟨-f.toFun, isSmooth_neg f.isSmooth'⟩⟩

instance : Sub (SmoothFun G) :=
  ⟨fun f₁ f₂ ↦ ⟨f₁.toFun - f₂.toFun, by
    rw [sub_eq_add_neg]; exact isSmooth_add f₁.isSmooth' (isSmooth_neg f₂.isSmooth')⟩⟩

instance : Mul (SmoothFun G) :=
  ⟨fun f₁ f₂ ↦ ⟨f₁.toFun * f₂.toFun, isSmooth_mul f₁.isSmooth' f₂.isSmooth'⟩⟩

instance : SMul ℂ (SmoothFun G) := ⟨fun z f ↦ ⟨z • f.toFun, isSmooth_smul z f.isSmooth'⟩⟩

instance : NatCast (SmoothFun G) := ⟨fun n ↦ ⟨fun _ ↦ n, isSmooth_const n⟩⟩

instance : IntCast (SmoothFun G) := ⟨fun n ↦ ⟨fun _ ↦ n, isSmooth_const n⟩⟩

@[simp] theorem zero_apply (g : G) : (0 : SmoothFun G) g = 0 := rfl

@[simp] theorem one_apply (g : G) : (1 : SmoothFun G) g = 1 := rfl

@[simp] theorem add_apply (f₁ f₂ : SmoothFun G) (g : G) : (f₁ + f₂) g = f₁ g + f₂ g := rfl

@[simp] theorem neg_apply (f : SmoothFun G) (g : G) : (-f) g = -f g := rfl

@[simp] theorem sub_apply (f₁ f₂ : SmoothFun G) (g : G) : (f₁ - f₂) g = f₁ g - f₂ g := rfl

@[simp] theorem mul_apply (f₁ f₂ : SmoothFun G) (g : G) : (f₁ * f₂) g = f₁ g * f₂ g := rfl

@[simp] theorem smul_apply (z : ℂ) (f : SmoothFun G) (g : G) : (z • f) g = z * f g := rfl

instance : CommRing (SmoothFun G) where
  add_assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ add_assoc _ _ _
  zero_add _ := DFunLike.ext _ _ fun _ ↦ zero_add _
  add_zero _ := DFunLike.ext _ _ fun _ ↦ add_zero _
  add_comm _ _ := DFunLike.ext _ _ fun _ ↦ add_comm _ _
  neg_add_cancel _ := DFunLike.ext _ _ fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := DFunLike.ext _ _ fun _ ↦ sub_eq_add_neg _ _
  mul_assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ mul_assoc _ _ _
  one_mul _ := DFunLike.ext _ _ fun _ ↦ one_mul _
  mul_one _ := DFunLike.ext _ _ fun _ ↦ mul_one _
  mul_comm _ _ := DFunLike.ext _ _ fun _ ↦ mul_comm _ _
  left_distrib _ _ _ := DFunLike.ext _ _ fun _ ↦ left_distrib _ _ _
  right_distrib _ _ _ := DFunLike.ext _ _ fun _ ↦ right_distrib _ _ _
  zero_mul _ := DFunLike.ext _ _ fun _ ↦ zero_mul _
  mul_zero _ := DFunLike.ext _ _ fun _ ↦ mul_zero _
  nsmul := nsmulRec; zsmul := zsmulRec; npow := npowRec
  natCast_zero := DFunLike.ext _ _ fun _ ↦ Nat.cast_zero
  natCast_succ n := DFunLike.ext _ _ fun _ ↦ Nat.cast_succ n
  intCast_ofNat n := DFunLike.ext _ _ fun _ ↦ Int.cast_natCast n
  intCast_negSucc n := DFunLike.ext _ _ fun _ ↦ Int.cast_negSucc n

instance : Algebra ℂ (SmoothFun G) where
  algebraMap :=
    { toFun := fun z ↦ ⟨fun _ ↦ z, isSmooth_const z⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  commutes' _ f := mul_comm _ f
  smul_def' _ _ := DFunLike.ext _ _ fun _ ↦ rfl

@[simp] theorem algebraMap_apply (z : ℂ) (g : G) : algebraMap ℂ (SmoothFun G) z g = z := rfl

/-- Left translation operator `(translate h f) g = f (h * g)` on `SmoothFun G`. -/
def translate (h : G) : SmoothFun G →ₗ[ℂ] SmoothFun G where
  toFun f := ⟨fun g ↦ f (h * g), isSmooth_translate h f.isSmooth'⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem translate_apply (h : G) (f : SmoothFun G) (g : G) :
    translate h f g = f (h * g) := rfl

/-- Directional derivative operator along a one-parameter subgroup `b` on `SmoothFun G`. -/
noncomputable def dirDeriv (b : OneParamSubgroup G) : SmoothFun G →ₗ[ℂ] SmoothFun G where
  toFun f := ⟨rawDirDeriv b f, isSmooth_rawDirDeriv f.isSmooth' b⟩
  map_add' f₁ f₂ := SmoothFun.ext (rawDirDeriv_add f₁.isSmooth'.2 f₂.isSmooth'.2 b)
  map_smul' z f := SmoothFun.ext (rawDirDeriv_smul z f.isSmooth'.2 b)

@[simp] theorem dirDeriv_apply (b : OneParamSubgroup G) (f : SmoothFun G) (g : G) :
    dirDeriv b f g = rawDirDeriv b f g := rfl

/-- Along any one-parameter subgroup `b`, `u ↦ f (g * b u)` has derivative `dirDeriv b f (g * b t)`
at every `t : ℝ`. -/
theorem hasDerivAt_along_oneParam (b : OneParamSubgroup G) (f : SmoothFun G) (g : G) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ f (g * b u)) (dirDeriv b f (g * b t)) t := by
  have hdiff : HasDerivAt (fun u : ℝ ↦ f (g * b u)) (deriv (fun u : ℝ ↦ f (g * b u)) t) t :=
    ((finSmooth_along f.isSmooth'.2 b g).differentiable (by simp) t).hasDerivAt
  have hshift := (show HasDerivAt (fun u : ℝ ↦ f (g * b u))
    (deriv (fun u : ℝ ↦ f (g * b u)) t) (t + 0) by simpa [add_zero] using hdiff).comp_const_add t 0
  rw [show (fun s : ℝ ↦ f (g * b (t + s))) = fun s : ℝ ↦ f ((g * b t) * b s) from
    funext fun s ↦ by rw [b.map_add, mul_assoc]] at hshift
  rwa [show deriv (fun u : ℝ ↦ f (g * b u)) t = dirDeriv b f (g * b t) by
    simpa [dirDeriv_apply, rawDirDeriv] using hshift.deriv.symm] at hdiff

theorem dirDeriv_translate (b : OneParamSubgroup G) (h : G) (f : SmoothFun G) (g : G) :
    dirDeriv b (f.translate h) g = dirDeriv b f (h * g) :=
  congrFun (rawDirDeriv_translate b h f) g

theorem dirDeriv_mul (b : OneParamSubgroup G) (f₁ f₂ : SmoothFun G) :
    dirDeriv b (f₁ * f₂) = dirDeriv b f₁ * f₂ + f₁ * dirDeriv b f₂ :=
  SmoothFun.ext (rawDirDeriv_mul f₁.isSmooth'.2 f₂.isSmooth'.2 b)

private lemma contDiff_twoParam (b₁ b₂ : OneParamSubgroup G) (f : SmoothFun G) (g : G) :
    ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ f (g * (b₁ (u 0) * b₂ (u 1)))) := by
  have h : ContDiff ℝ ∞ (fun t : Fin 2 → ℝ ↦ f (g * ∏ i : Fin 2, ![b₁, b₂] i (t i))) :=
    f.isSmooth'.2 2 ![b₁, b₂] g
  rwa [show (fun t : Fin 2 → ℝ ↦ f (g * ∏ i : Fin 2, ![b₁, b₂] i (t i))) =
      fun u : Fin 2 → ℝ ↦ f (g * (b₁ (u 0) * b₂ (u 1))) from
    funext fun _ ↦ by simp [Fin.prod_univ_two]] at h

private lemma fderiv_twoParam_single (b₁ b₂ : OneParamSubgroup G) (f : SmoothFun G) (g : G)
    (t : Fin 2 → ℝ) (i : Fin 2) :
    fderiv ℝ (fun u : Fin 2 → ℝ ↦ f (g * (b₁ (u 0) * b₂ (u 1)))) t (Pi.single i 1) =
      dirDeriv (![b₁, b₂] i) f (g * (b₁ (t 0) * b₂ (t 1))) := by
  let F : (Fin 2 → ℝ) → ℂ := fun u ↦ f (g * (b₁ (u 0) * b₂ (u 1)))
  have hγ : HasDerivAt (fun s : ℝ ↦ t + s • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add t
  have hF_t : HasFDerivAt F (fderiv ℝ F t) (t + (0 : ℝ) • Pi.single i (1 : ℝ)) := by
    simpa using ((contDiff_twoParam b₁ b₂ f g).differentiable (by simp) t).hasFDerivAt
  have hcomp := hF_t.comp_hasDerivAt 0 hγ
  have heq : (F ∘ fun s : ℝ ↦ t + s • Pi.single i 1) =
      fun s : ℝ ↦ f ((g * (b₁ (t 0) * b₂ (t 1))) * (![b₁, b₂] i) s) := funext fun s ↦ by
    fin_cases i
    · simp [F, mul_left_comm, mul_comm]
    · simp [F, mul_assoc]
  rw [heq] at hcomp; exact hcomp.deriv.symm

/-- Schwarz symmetry: directional derivatives along one-parameter subgroups commute. -/
theorem dirDeriv_comm (b₁ b₂ : OneParamSubgroup G) (f : SmoothFun G) :
    dirDeriv b₁ (dirDeriv b₂ f) = dirDeriv b₂ (dirDeriv b₁ f) := by
  refine DFunLike.ext _ _ fun g ↦ ?_
  let F : (Fin 2 → ℝ) → ℂ := fun u ↦ f (g * (b₁ (u 0) * b₂ (u 1)))
  have hF : ContDiff ℝ ∞ F := contDiff_twoParam b₁ b₂ f g
  have hDF : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) 0) 0 :=
    ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) 0).hasFDerivAt
  have hstep : ∀ (i j : Fin 2), i ≠ j →
      fderiv ℝ (fderiv ℝ F) 0 (Pi.single i 1) (Pi.single j 1) =
        dirDeriv (![b₁, b₂] i) (dirDeriv (![b₁, b₂] j) f) g := fun i j hij ↦ by
    let ei : Fin 2 → ℝ := Pi.single i 1; let ej : Fin 2 → ℝ := Pi.single j 1
    have heval := (ContinuousLinearMap.apply ℝ ℂ ej).hasFDerivAt.comp (0 : Fin 2 → ℝ) hDF
    have hγ : HasDerivAt (fun r : ℝ ↦ r • ei) ei 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ei
    have hcomp :=
      (show HasFDerivAt _ _ ((0 : ℝ) • ei) by simpa [zero_smul] using heval).comp_hasDerivAt 0 hγ
    have heq : ((⇑(ContinuousLinearMap.apply ℝ ℂ ej) ∘ fderiv ℝ F) ∘ fun r : ℝ ↦ r • ei) =
        fun r : ℝ ↦ dirDeriv (![b₁, b₂] j) f (g * (![b₁, b₂] i) r) := funext fun r ↦ by
      change fderiv ℝ F (r • ei) ej = _
      rw [fderiv_twoParam_single b₁ b₂ f g (r • ei) j]
      fin_cases i <;> fin_cases j <;> simp_all [ei]
    rw [heq] at hcomp; simpa [dirDeriv_apply, rawDirDeriv] using hcomp.deriv.symm
  have h12 : fderiv ℝ (fderiv ℝ F) 0 (Pi.single 0 1) (Pi.single 1 1) =
      dirDeriv b₁ (dirDeriv b₂ f) g := by simpa using hstep 0 1 (by decide)
  have h21 : fderiv ℝ (fderiv ℝ F) 0 (Pi.single 1 1) (Pi.single 0 1) =
      dirDeriv b₂ (dirDeriv b₁ f) g := by simpa using hstep 1 0 (by decide)
  have hSymm := ((hF.contDiffAt (x := (0 : Fin 2 → ℝ))).isSymmSndFDerivAt (by simp)).eq
    (Pi.single 0 1) (Pi.single 1 1)
  rw [← h12, hSymm, h21]

@[simp] theorem dirDeriv_zero_oneParam (f : SmoothFun G) :
    dirDeriv (0 : OneParamSubgroup G) f = 0 :=
  DFunLike.ext _ _ fun _ ↦ by simp [dirDeriv_apply, rawDirDeriv]

@[simp] theorem dirDeriv_add_oneParam (b₁ b₂ : OneParamSubgroup G) (f : SmoothFun G) :
    dirDeriv (b₁ + b₂) f = dirDeriv b₁ f + dirDeriv b₂ f := DFunLike.ext _ _ fun g ↦ by
  let F : (Fin 2 → ℝ) → ℂ := fun u ↦ f (g * (b₁ (u 0) * b₂ (u 1)))
  let e : Fin 2 → ℝ := Pi.single 0 1 + Pi.single 1 1
  have hγ : HasDerivAt (fun r : ℝ ↦ r • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
  have hF0 : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • e) := by
    simpa [zero_smul] using ((contDiff_twoParam b₁ b₂ f g).differentiable (by simp) 0).hasFDerivAt
  have hcomp := hF0.comp_hasDerivAt 0 hγ
  rw [show (F ∘ fun r : ℝ ↦ r • e) = fun r : ℝ ↦ f (g * (b₁ + b₂) r) from
    funext fun _ ↦ by simp [F, e]] at hcomp
  have h1 := fderiv_twoParam_single b₁ b₂ f g 0 0
  have h2 := fderiv_twoParam_single b₁ b₂ f g 0 1
  simp only [Pi.zero_apply, OneParamSubgroup.map_zero, mul_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2
  change deriv (fun r : ℝ ↦ f (g * (b₁ + b₂) r)) 0 = dirDeriv b₁ f g + dirDeriv b₂ f g
  rw [hcomp.deriv]; simp only [e, map_add]; exact congrArg₂ (· + ·) h1 h2

@[simp] theorem dirDeriv_smul_oneParam (r : ℝ) (b : OneParamSubgroup G) (f : SmoothFun G) :
    dirDeriv (r • b) f = (r : ℂ) • dirDeriv b f := DFunLike.ext _ _ fun g ↦ by
  have hcomp := (hasDerivAt_along_oneParam b f g (r * 0)).scomp 0
    (show HasDerivAt (fun t : ℝ ↦ r * t) r 0 by simpa using (hasDerivAt_id (0 : ℝ)).const_mul r)
  change deriv ((fun u : ℝ ↦ f (g * b u)) ∘ fun t : ℝ ↦ r * t) 0 = (r : ℂ) * dirDeriv b f g
  rw [hcomp.deriv]; simp [Complex.real_smul]

@[simp] theorem dirDeriv_neg_oneParam (b : OneParamSubgroup G) (f : SmoothFun G) :
    dirDeriv (-b) f = -dirDeriv b f := by
  rw [show -b = (-1 : ℝ) • b from (neg_one_smul ℝ b).symm, dirDeriv_smul_oneParam]; simp

/-- Inversion operator `(invOp f) g = f g⁻¹` on `SmoothFun G`. -/
def invOp : SmoothFun G →ₗ[ℂ] SmoothFun G where
  toFun f := ⟨fun g ↦ f g⁻¹, isSmooth_inv f.isSmooth'⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem invOp_apply (f : SmoothFun G) (g : G) : invOp f g = f g⁻¹ := rfl

@[simp] theorem invOp_invOp (f : SmoothFun G) : invOp (invOp f) = f :=
  DFunLike.ext _ _ fun _ ↦ by simp

@[simp] theorem invOp_comp_invOp :
    (invOp (G := G)).comp invOp = LinearMap.id (R := ℂ) (M := SmoothFun G) := by ext f g; simp

@[simp] theorem invOp_dirDeriv_invOp (b : OneParamSubgroup G) :
    (invOp (G := G)).comp ((dirDeriv b).comp invOp) = -dirDeriv b := by
  ext f g
  change rawDirDeriv b (fun x ↦ f x⁻¹) g⁻¹ = -dirDeriv b f g
  rw [rawDirDeriv_inv]; dsimp only; rw [inv_inv]
  change dirDeriv (-b) f g = -dirDeriv b f g
  rw [dirDeriv_neg_oneParam]; rfl

end SmoothFun

section QuasiCharSmooth
variable {G : Type*} [CommGroup G] [TopologicalSpace G]

private lemma rawDirDeriv_quasiChar_eval (b : OneParamSubgroup G) (c : QuasiChar G) :
    rawDirDeriv b c.eval = charSlope b c • c.eval := funext fun g ↦ by
  have h := (hasDerivAt_quasiChar_oneParam b c 0).const_mul (c.eval g)
  rw [rawDirDeriv, show (fun t : ℝ ↦ c.eval (g * b t)) = fun t : ℝ ↦ c.eval g * c.eval (b t) from
    funext fun t ↦ c.eval_mul g (b t), h.deriv]
  simp [mul_comm]

private lemma finSmooth_quasiChar_eval (c : QuasiChar G) : FinSmooth c.eval := fun k b g ↦ by
  have heq : (fun t : Fin k → ℝ ↦ c.eval (g * ∏ i, b i (t i))) =
      fun t : Fin k → ℝ ↦
        c.eval g * ∏ i : Fin k, Complex.exp (charSlope (b i) c * (t i : ℂ)) := funext fun t ↦ by
    rw [c.eval_mul]; congr 1
    rw [show c.eval (∏ i : Fin k, b i (t i)) = ∏ i : Fin k, c.eval (b i (t i)) by
      simp only [QuasiChar.eval, map_prod, Units.coe_prod]]
    exact Finset.prod_congr rfl fun i _ ↦ quasiChar_oneParam_eq_cexp (b i) c (t i)
  rw [heq]
  exact contDiff_const.mul <| contDiff_prod fun i _ ↦
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i).contDiff)).cexp

/-- Every quasi-character is smooth on `G`. -/
theorem isSmooth_quasiChar_eval (c : QuasiChar G) : IsSmooth c.eval := by
  have hiter : ∀ bs : List (OneParamSubgroup G),
      iteratedDirDeriv bs c.eval = (bs.map (fun b ↦ charSlope b c)).prod • c.eval := fun bs ↦ by
    induction bs with
    | nil => exact funext fun _ ↦ by simp
    | cons b bs ih =>
      rw [iteratedDirDeriv_cons, ih, List.map_cons, List.prod_cons,
        rawDirDeriv_smul _ (finSmooth_quasiChar_eval c) b, rawDirDeriv_quasiChar_eval,
        smul_smul, mul_comm]
  exact ⟨fun bs ↦ by rw [hiter]; exact continuous_const.mul c.continuous_eval,
    finSmooth_quasiChar_eval c⟩

/-- View a quasi-character `c : QuasiChar G` as a smooth function on `G`. -/
def QuasiChar.toSmoothFun [IsTopologicalGroup G] (c : QuasiChar G) : SmoothFun G :=
  ⟨c.eval, isSmooth_quasiChar_eval c⟩

@[simp] theorem QuasiChar.toSmoothFun_apply [IsTopologicalGroup G] (c : QuasiChar G) (g : G) :
    c.toSmoothFun g = c.eval g := rfl

@[simp] theorem QuasiChar.dirDeriv_toSmoothFun [IsTopologicalGroup G] (b : OneParamSubgroup G)
    (c : QuasiChar G) : SmoothFun.dirDeriv b c.toSmoothFun = charSlope b c • c.toSmoothFun :=
  SmoothFun.ext (rawDirDeriv_quasiChar_eval b c)

end QuasiCharSmooth

end SmoothFunctions

/-! ### Invariant differential operators, symbols, and formal adjoint -/

section InvariantDiffOp

/-- The `ℂ`-subalgebra of `End_ℂ(SmoothFun G)` generated by all directional derivatives along
one-parameter subgroups of `G`. -/
noncomputable def invariantDiffOpAlgebra (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Subalgebra ℂ (SmoothFun G →ₗ[ℂ] SmoothFun G) :=
  Algebra.adjoin ℂ (Set.range (SmoothFun.dirDeriv (G := G)))

section DiffOpAPI
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A directional derivative viewed as an element of `invariantDiffOpAlgebra G`. -/
noncomputable def dirDerivOp (b : OneParamSubgroup G) : invariantDiffOpAlgebra G :=
  ⟨SmoothFun.dirDeriv b, Algebra.subset_adjoin ⟨b, rfl⟩⟩

@[simp] theorem coe_dirDerivOp (b : OneParamSubgroup G) :
    (dirDerivOp b : SmoothFun G →ₗ[ℂ] SmoothFun G) = SmoothFun.dirDeriv b := rfl

/-- The algebra of invariant differential operators on a commutative topological group is
commutative. -/
theorem invariantDiffOp_mul_comm (D₁ D₂ : invariantDiffOpAlgebra G) : D₁ * D₂ = D₂ * D₁ := by
  rcases D₁ with ⟨D₁, h₁⟩; rcases D₂ with ⟨D₂, h₂⟩
  apply Subtype.ext; change D₁ * D₂ = D₂ * D₁
  induction h₁, h₂ using Algebra.adjoin_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨b₁, rfl⟩ := hx; obtain ⟨b₂, rfl⟩ := hy
    exact LinearMap.ext fun f ↦ SmoothFun.dirDeriv_comm b₁ b₂ f
  | algebraMap_both r s => rw [← map_mul, mul_comm r s, map_mul]
  | algebraMap_left r y _ => exact Algebra.commutes r y
  | algebraMap_right r x _ => exact (Algebra.commutes r x).symm
  | add_left x₁ x₂ y _ _ _ h₁ h₂ => rw [add_mul, mul_add, h₁, h₂]
  | add_right x y₁ y₂ _ _ _ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
  | mul_left x₁ x₂ y _ _ _ h₁ h₂ => rw [mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc]
  | mul_right x y₁ y₂ _ _ _ h₁ h₂ => rw [← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]

/-- The symbol `p_D(c) = (D c)(1)` of an invariant differential operator `D` at a quasi-character
`c`. -/
def symbol (D : invariantDiffOpAlgebra G) (c : QuasiChar G) : ℂ := D.1 c.toSmoothFun 1

/-- Every quasi-character `c` is an eigenfunction of every invariant differential operator `D`,
with eigenvalue `symbol D c`. -/
theorem apply_quasiChar (D : invariantDiffOpAlgebra G) (c : QuasiChar G) :
    D.1 c.toSmoothFun = symbol D c • c.toSmoothFun := by
  have heig : ∀ (x : SmoothFun G →ₗ[ℂ] SmoothFun G), x ∈ invariantDiffOpAlgebra G →
      ∃ z : ℂ, x c.toSmoothFun = z • c.toSmoothFun := fun x hx ↦ by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨b, rfl⟩ := hx; exact ⟨charSlope b c, c.dirDeriv_toSmoothFun b⟩
    | algebraMap r => exact ⟨r, DFunLike.ext _ _ fun _ ↦ by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨z₁, hz₁⟩ := hx; obtain ⟨z₂, hz₂⟩ := hy
      exact ⟨z₁ + z₂, by simp [add_smul, hz₁, hz₂]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨z₁, hz₁⟩ := hx; obtain ⟨z₂, hz₂⟩ := hy
      refine ⟨z₁ * z₂, ?_⟩; change x (y c.toSmoothFun) = (z₁ * z₂) • c.toSmoothFun
      rw [hz₂, map_smul, hz₁, smul_smul, mul_comm]
  obtain ⟨z, hz⟩ := heig D.1 D.2
  rwa [show symbol D c = z by rw [symbol, hz]; simp]

@[simp] theorem symbol_dirDerivOp (b : OneParamSubgroup G) (c : QuasiChar G) :
    symbol (dirDerivOp b) c = charSlope b c := by simp [symbol, dirDerivOp]

@[simp] theorem symbol_one (c : QuasiChar G) :
    symbol (1 : invariantDiffOpAlgebra G) c = 1 := by simp [symbol]

@[simp] theorem symbol_algebraMap (z : ℂ) (c : QuasiChar G) :
    symbol (algebraMap ℂ (invariantDiffOpAlgebra G) z) c = z := by simp [symbol]

@[simp] theorem symbol_add (D₁ D₂ : invariantDiffOpAlgebra G) (c : QuasiChar G) :
    symbol (D₁ + D₂) c = symbol D₁ c + symbol D₂ c := by simp [symbol]

@[simp] theorem symbol_mul (D₁ D₂ : invariantDiffOpAlgebra G) (c : QuasiChar G) :
    symbol (D₁ * D₂) c = symbol D₁ c * symbol D₂ c := by
  change D₁.1 (D₂.1 c.toSmoothFun) 1 = symbol D₁ c * symbol D₂ c
  rw [apply_quasiChar D₂ c, map_smul, apply_quasiChar D₁ c]; simp [mul_comm]

@[simp] theorem symbol_smul (z : ℂ) (D : invariantDiffOpAlgebra G) (c : QuasiChar G) :
    symbol (z • D) c = z * symbol D c := by simp [symbol]

@[simp] theorem symbol_pow (D : invariantDiffOpAlgebra G) (n : ℕ) (c : QuasiChar G) :
    symbol (D ^ n) c = (symbol D c) ^ n := by
  induction n with | zero => simp | succ n ih => simp [pow_succ, ih]

/-- Symbol evaluation at a fixed quasi-character `c` as a `ℂ`-algebra homomorphism. -/
def symbolAlgHom (c : QuasiChar G) : invariantDiffOpAlgebra G →ₐ[ℂ] ℂ where
  toFun D := symbol D c
  map_one' := symbol_one c; map_mul' D₁ D₂ := symbol_mul D₁ D₂ c
  map_zero' := by simp [symbol]
  map_add' D₁ D₂ := symbol_add D₁ D₂ c; commutes' z := symbol_algebraMap z c

@[simp] theorem symbolAlgHom_apply (c : QuasiChar G) (D : invariantDiffOpAlgebra G) :
    symbolAlgHom c D = symbol D c := rfl

/-- Conjugation by `SmoothFun.invOp` preserves `invariantDiffOpAlgebra G`. -/
theorem conjInvOp_mem_invariantDiffOpAlgebra (D : invariantDiffOpAlgebra G) :
    (SmoothFun.invOp (G := G)).comp (D.1.comp SmoothFun.invOp) ∈ invariantDiffOpAlgebra G := by
  rcases D with ⟨D, hD⟩; dsimp only
  induction hD using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx; rw [SmoothFun.invOp_dirDeriv_invOp b]
    exact Subalgebra.neg_mem _ (Algebra.subset_adjoin ⟨b, rfl⟩)
  | algebraMap r =>
    rw [show (SmoothFun.invOp (G := G)).comp
        ((algebraMap ℂ (SmoothFun G →ₗ[ℂ] SmoothFun G) r).comp SmoothFun.invOp) =
        algebraMap ℂ (SmoothFun G →ₗ[ℂ] SmoothFun G) r by ext f g; simp]
    exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy =>
    rw [show (SmoothFun.invOp (G := G)).comp ((x + y).comp SmoothFun.invOp) =
        (SmoothFun.invOp (G := G)).comp (x.comp SmoothFun.invOp) +
          (SmoothFun.invOp (G := G)).comp (y.comp SmoothFun.invOp) by ext f g; simp]
    exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    rw [show (SmoothFun.invOp (G := G)).comp ((x * y).comp SmoothFun.invOp) =
        (SmoothFun.invOp (G := G)).comp (x.comp SmoothFun.invOp) *
          (SmoothFun.invOp (G := G)).comp (y.comp SmoothFun.invOp) by ext f g; simp]
    exact Subalgebra.mul_mem _ hx hy

/-- The formal adjoint `D^* = ι ∘ D ∘ ι` of an invariant differential operator `D`, obtained by
conjugating by the inversion operator `SmoothFun.invOp`. -/
def formalAdjoint (D : invariantDiffOpAlgebra G) : invariantDiffOpAlgebra G :=
  ⟨(SmoothFun.invOp (G := G)).comp (D.1.comp SmoothFun.invOp),
    conjInvOp_mem_invariantDiffOpAlgebra D⟩

theorem formalAdjoint_apply_eq (D : invariantDiffOpAlgebra G) :
    (formalAdjoint D).1 = (SmoothFun.invOp (G := G)).comp (D.1.comp SmoothFun.invOp) := rfl

@[simp] theorem formalAdjoint_dirDerivOp (b : OneParamSubgroup G) :
    formalAdjoint (dirDerivOp b) = -dirDerivOp b :=
  Subtype.ext (SmoothFun.invOp_dirDeriv_invOp b)

@[simp] theorem formalAdjoint_one : formalAdjoint (1 : invariantDiffOpAlgebra G) = 1 :=
  Subtype.ext <| by ext f g; simp [formalAdjoint]

@[simp] theorem formalAdjoint_algebraMap (z : ℂ) :
    formalAdjoint (algebraMap ℂ (invariantDiffOpAlgebra G) z) =
      algebraMap ℂ (invariantDiffOpAlgebra G) z :=
  Subtype.ext <| by ext f g; simp [formalAdjoint]

@[simp] theorem formalAdjoint_add (D₁ D₂ : invariantDiffOpAlgebra G) :
    formalAdjoint (D₁ + D₂) = formalAdjoint D₁ + formalAdjoint D₂ :=
  Subtype.ext <| by ext f g; simp [formalAdjoint]

@[simp] theorem formalAdjoint_mul (D₁ D₂ : invariantDiffOpAlgebra G) :
    formalAdjoint (D₁ * D₂) = formalAdjoint D₁ * formalAdjoint D₂ :=
  Subtype.ext <| by ext f g; simp [formalAdjoint]

@[simp] theorem formalAdjoint_smul (z : ℂ) (D : invariantDiffOpAlgebra G) :
    formalAdjoint (z • D) = z • formalAdjoint D :=
  Subtype.ext <| by ext f g; simp [formalAdjoint]

@[simp] theorem formalAdjoint_formalAdjoint (D : invariantDiffOpAlgebra G) :
    formalAdjoint (formalAdjoint D) = D :=
  Subtype.ext <| by ext f g; simp [formalAdjoint]

end DiffOpAPI

end InvariantDiffOp

end SchwartzBruhat
