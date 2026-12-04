module

public import PaperLib.Analysis.MellinTransform.Plancherel
public import Mathlib.MeasureTheory.Group.Measure

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Transport Group Structures on $(0, \infty)$ and Haar Measure

Given an increasing $C^2$ diffeomorphism $\rho : \mathbb{R} \to (0, \infty)$, conjugating addition
on $\mathbb{R}$ produces the transport operation
$$a \odot_\rho b \coloneqq \rho\bigl(\rho^{-1}(a) + \rho^{-1}(b)\bigr), \qquad
a^{-1_\rho} \coloneqq \rho\bigl(-\rho^{-1}(a)\bigr),$$
making `(0, ∞)` (bundled as `PaperLib.MeasureTheory.TransportGroup ρ`) into a locally compact
abelian topological group isomorphic to $(\mathbb{R}, +)$ with Haar measure
$d\mu_\rho(x) = (\rho^{-1})'(x)\,dx$ (`PaperLib.MeasureTheory.transportHaarMeasure ρ`).

When $\rho(t) = e^t$ (`PaperLib.MeasureTheory.TransportOrderIso.exp`), $\odot_\rho$ is usual
positive real multiplication and `transportHaarMeasure TransportOrderIso.exp` coincides identically
with `MeasureTheory.mellinMeasure 0` (`dt / t`).

## Main declarations

- `PaperLib.MeasureTheory.TransportOrderIso`: bundled increasing $C^2$ diffeomorphism
  $\mathbb{R} \to (0, \infty)$ together with its $C^2$ inverse on $(0, \infty)$.
- `PaperLib.MeasureTheory.TransportOrderIso.exp`: the exponential diffeomorphism $t \mapsto e^t$.
- `PaperLib.MeasureTheory.TransportOrderIso.op`, `PaperLib.MeasureTheory.TransportOrderIso.idPt`,
  `PaperLib.MeasureTheory.TransportOrderIso.invOp`: pointwise transport group operations on
  `(0, ∞)`.
- `PaperLib.MeasureTheory.TransportGroup`: the positive half-line `(0, ∞)` equipped with the locally
  compact abelian topological group structure induced by `ρ`.
- `PaperLib.MeasureTheory.transportHaarMeasure`,
  `PaperLib.MeasureTheory.transportGroupHaarMeasure`: the transport Haar measure
  $d\mu_\rho = (\rho^{-1})'\,dx$ on `(0, ∞)` (viewed on `ℝ` and on `TransportGroup ρ`), with
  `Measure.IsHaarMeasure`, `MeasurePreserving` pullbacks/pushforwards, and change-of-variables
  formulas.
- `PaperLib.MeasureTheory.transportHaarMeasure_exp_eq_mellinMeasure_zero`: exact identification
  with `MeasureTheory.mellinMeasure 0` at $\rho = \exp$.
-/

public section

open Filter MeasureTheory Set Real
open scoped Topology ENNReal

namespace PaperLib.MeasureTheory

/-- An increasing $C^2$ diffeomorphism $\rho : \mathbb{R} \to (0, \infty)$ together with its $C^2$
inverse $\rho^{-1}$ on $(0, \infty)$. Values of `invFun` outside `(0, ∞)` are unconstrained. -/
@[ext]
structure TransportOrderIso where
  /-- Forward diffeomorphism $\mathbb{R} \to (0, \infty)$. -/
  toFun : ℝ → ℝ
  /-- Inverse map defined smoothly on $(0, \infty)$. -/
  invFun : ℝ → ℝ
  /-- Left-inverse property $\rho^{-1}(\rho(t)) = t$ for all $t \in \mathbb{R}$. -/
  left_inv' : ∀ t : ℝ, invFun (toFun t) = t
  /-- Right-inverse property $\rho(\rho^{-1}(x)) = x$ for all $x > 0$. -/
  right_inv' : ∀ x : ℝ, 0 < x → toFun (invFun x) = x
  /-- Positivity $\rho(t) > 0$ for all $t \in \mathbb{R}$. -/
  toFun_pos' : ∀ t : ℝ, 0 < toFun t
  /-- Strict monotonicity of $\rho$ on $\mathbb{R}$. -/
  strictMono_toFun' : StrictMono toFun
  /-- Regularity $\rho \in C^2(\mathbb{R})$. -/
  contDiff_toFun' : ContDiff ℝ 2 toFun
  /-- Regularity $\rho^{-1} \in C^2(0, \infty)$. -/
  contDiffOn_invFun' : ContDiffOn ℝ 2 invFun (Set.Ioi 0)
  /-- Strictly positive derivative $\rho'(t) > 0$ for all $t \in \mathbb{R}$. -/
  deriv_toFun_pos' : ∀ t : ℝ, 0 < deriv toFun t

namespace TransportOrderIso

section BasicAPI

variable (ρ : TransportOrderIso)

@[simp, grind =]
theorem left_inv (t : ℝ) : ρ.invFun (ρ.toFun t) = t := ρ.left_inv' t

@[simp, grind =]
theorem right_inv {x : ℝ} (hx : 0 < x) : ρ.toFun (ρ.invFun x) = x := ρ.right_inv' x hx

/-- For every `t : ℝ`, `ρ.toFun t` is strictly positive. -/
@[simp]
theorem toFun_pos (t : ℝ) : 0 < ρ.toFun t := ρ.toFun_pos' t

/-- For every `t : ℝ`, `ρ.toFun t` is nonzero. -/
theorem toFun_ne_zero (t : ℝ) : ρ.toFun t ≠ 0 := (ρ.toFun_pos t).ne'

/-- Every `t : ℝ` maps into `Set.Ioi 0`. -/
theorem mem_Ioi_toFun (t : ℝ) : ρ.toFun t ∈ Set.Ioi (0 : ℝ) := ρ.toFun_pos t

/-- `ρ.toFun` is strictly increasing on `ℝ`. -/
theorem strictMono_toFun : StrictMono ρ.toFun := ρ.strictMono_toFun'

/-- `ρ.toFun` is injective on `ℝ`. -/
theorem injective_toFun : Function.Injective ρ.toFun := ρ.strictMono_toFun.injective

/-- `ρ.invFun` is injective on `(0, ∞)`. -/
theorem injOn_invFun : Set.InjOn ρ.invFun (Set.Ioi 0) := fun x hx y hy hxy ↦ by
  calc
    x = ρ.toFun (ρ.invFun x) := (ρ.right_inv hx).symm
    _ = ρ.toFun (ρ.invFun y) := congrArg ρ.toFun hxy
    _ = y := ρ.right_inv hy

/-- `ρ.invFun` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_invFun : StrictMonoOn ρ.invFun (Set.Ioi 0) := by
  intro x hx y hy hxy
  by_contra hle
  have hle' : ρ.invFun y ≤ ρ.invFun x := le_of_not_gt hle
  have hto := ρ.strictMono_toFun.monotone hle'
  rw [ρ.right_inv hx, ρ.right_inv hy] at hto
  exact not_lt_of_ge hto hxy

/-- The range of `ρ.toFun` is exactly `(0, ∞)`. -/
@[simp]
theorem range_toFun : Set.range ρ.toFun = Set.Ioi 0 := by
  ext x
  exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ ρ.toFun_pos t, fun hx ↦ ⟨ρ.invFun x, ρ.right_inv hx⟩⟩

private lemma image_toFun_univ : ρ.toFun '' Set.univ = Set.Ioi 0 := by
  rw [Set.image_univ, ρ.range_toFun]

/-- The image of `(0, ∞)` under `ρ.invFun` is all of `ℝ`. -/
theorem image_invFun_Ioi : ρ.invFun '' Set.Ioi 0 = Set.univ := by
  ext t
  exact ⟨fun _ ↦ Set.mem_univ t, fun _ ↦ ⟨ρ.toFun t, ρ.toFun_pos t, ρ.left_inv t⟩⟩

/-- `ρ.toFun` is $C^2$ on `ℝ`. -/
theorem contDiff_toFun : ContDiff ℝ 2 ρ.toFun := ρ.contDiff_toFun'

/-- `ρ.invFun` is $C^2$ on `(0, ∞)`. -/
theorem contDiffOn_invFun : ContDiffOn ℝ 2 ρ.invFun (Set.Ioi 0) := ρ.contDiffOn_invFun'

/-- `ρ.toFun` is continuous on `ℝ`. -/
theorem continuous_toFun : Continuous ρ.toFun := ρ.contDiff_toFun.continuous

/-- `ρ.invFun` is continuous at every positive point `x > 0`. -/
theorem continuousAt_invFun {x : ℝ} (hx : 0 < x) : ContinuousAt ρ.invFun x :=
  (ρ.contDiffOn_invFun.continuousOn x hx).continuousAt (isOpen_Ioi.mem_nhds hx)

/-- `ρ.invFun` is continuous on `(0, ∞)`. -/
theorem continuousOn_invFun : ContinuousOn ρ.invFun (Set.Ioi 0) :=
  ρ.contDiffOn_invFun.continuousOn

/-- `ρ.toFun` is differentiable on `ℝ`. -/
theorem differentiable_toFun : Differentiable ℝ ρ.toFun :=
  ρ.contDiff_toFun.differentiable (by decide)

/-- `ρ.invFun` is differentiable at every positive point `x > 0`. -/
theorem differentiableAt_invFun {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ ρ.invFun x :=
  ((ρ.contDiffOn_invFun.differentiableOn (by decide)) x hx).differentiableAt
    (isOpen_Ioi.mem_nhds hx)

/-- `ρ.invFun` is differentiable on `(0, ∞)`. -/
theorem differentiableOn_invFun : DifferentiableOn ℝ ρ.invFun (Set.Ioi 0) :=
  ρ.contDiffOn_invFun.differentiableOn (by decide)

/-- `ρ.toFun` is Borel measurable on `ℝ`. -/
theorem measurable_toFun : Measurable ρ.toFun := ρ.continuous_toFun.measurable

/-- Restricting `ρ.invFun` by indicator to `(0, ∞)` is unconditionally Borel measurable. -/
theorem measurable_indicator_invFun : Measurable ((Set.Ioi 0).indicator ρ.invFun) := by
  classical
  simpa only [← Set.piecewise_eq_indicator] using
    ρ.continuousOn_invFun.measurable_piecewise continuous_zero.continuousOn measurableSet_Ioi

/-- At every `t : ℝ`, `deriv ρ.toFun t > 0`. -/
theorem deriv_toFun_pos (t : ℝ) : 0 < deriv ρ.toFun t := ρ.deriv_toFun_pos' t

/-- At every `t : ℝ`, `deriv ρ.toFun t ≠ 0`. -/
theorem deriv_toFun_ne_zero (t : ℝ) : deriv ρ.toFun t ≠ 0 := (ρ.deriv_toFun_pos t).ne'

/-- `ρ.toFun` has derivative `deriv ρ.toFun t` at every `t : ℝ`. -/
theorem hasDerivAt_toFun (t : ℝ) : HasDerivAt ρ.toFun (deriv ρ.toFun t) t :=
  (ρ.differentiable_toFun t).hasDerivAt

/-- Chain rule identity `deriv ρ.invFun (ρ.toFun t) * deriv ρ.toFun t = 1` for all `t : ℝ`. -/
theorem deriv_invFun_mul_deriv_toFun (t : ℝ) :
    deriv ρ.invFun (ρ.toFun t) * deriv ρ.toFun t = 1 := by
  have hcomp : HasDerivAt (fun u : ℝ ↦ ρ.invFun (ρ.toFun u))
      (deriv ρ.invFun (ρ.toFun t) * deriv ρ.toFun t) t :=
    (ρ.differentiableAt_invFun (ρ.toFun_pos t)).hasDerivAt.comp t (ρ.hasDerivAt_toFun t)
  have hid : (fun u : ℝ ↦ ρ.invFun (ρ.toFun u)) = id := funext ρ.left_inv
  rw [hid] at hcomp
  exact hcomp.unique (hasDerivAt_id t)

/-- Chain rule identity `deriv ρ.invFun x * deriv ρ.toFun (ρ.invFun x) = 1` for `x > 0`. -/
theorem deriv_invFun_mul_deriv_toFun_invFun {x : ℝ} (hx : 0 < x) :
    deriv ρ.invFun x * deriv ρ.toFun (ρ.invFun x) = 1 := by
  have h := ρ.deriv_invFun_mul_deriv_toFun (ρ.invFun x)
  rwa [ρ.right_inv hx] at h

/-- Inverse derivative formula `deriv ρ.invFun x = (deriv ρ.toFun (ρ.invFun x))⁻¹` for `x > 0`. -/
theorem deriv_invFun_eq_inv {x : ℝ} (hx : 0 < x) :
    deriv ρ.invFun x = (deriv ρ.toFun (ρ.invFun x))⁻¹ :=
  eq_inv_of_mul_eq_one_left (ρ.deriv_invFun_mul_deriv_toFun_invFun hx)

private lemma inv_deriv_invFun_toFun (t : ℝ) :
    (deriv ρ.invFun (ρ.toFun t))⁻¹ = deriv ρ.toFun t := by
  rw [ρ.deriv_invFun_eq_inv (ρ.toFun_pos t), ρ.left_inv, inv_inv]

/-- `ρ.invFun` has strictly positive derivative at every `x > 0`. -/
theorem deriv_invFun_pos {x : ℝ} (hx : 0 < x) : 0 < deriv ρ.invFun x := by
  rw [ρ.deriv_invFun_eq_inv hx]
  exact inv_pos.2 (ρ.deriv_toFun_pos _)

/-- `deriv ρ.invFun x ≠ 0` for every `x > 0`. -/
theorem deriv_invFun_ne_zero {x : ℝ} (hx : 0 < x) : deriv ρ.invFun x ≠ 0 :=
  (ρ.deriv_invFun_pos hx).ne'

/-- At every `x > 0`, `ρ.invFun` has derivative `deriv ρ.invFun x`. -/
theorem hasDerivAt_invFun {x : ℝ} (hx : 0 < x) : HasDerivAt ρ.invFun (deriv ρ.invFun x) x :=
  (ρ.differentiableAt_invFun hx).hasDerivAt

/-- Since `ρ.invFun` is $C^2$ on `(0, ∞)`, its first derivative `deriv ρ.invFun` is $C^1$ on
`(0, ∞)`. -/
theorem contDiffOn_deriv_invFun : ContDiffOn ℝ 1 (deriv ρ.invFun) (Set.Ioi 0) :=
  ρ.contDiffOn_invFun.deriv_of_isOpen isOpen_Ioi (by norm_num)

/-- `deriv ρ.invFun` is continuous on `(0, ∞)`. -/
theorem continuousOn_deriv_invFun : ContinuousOn (deriv ρ.invFun) (Set.Ioi 0) :=
  ρ.contDiffOn_deriv_invFun.continuousOn

/-- `deriv ρ.invFun` is differentiable on `(0, ∞)`. -/
theorem differentiableOn_deriv_invFun : DifferentiableOn ℝ (deriv ρ.invFun) (Set.Ioi 0) :=
  ρ.contDiffOn_deriv_invFun.differentiableOn (by decide)

/-- The bundled order isomorphism `ℝ ≃o Set.Ioi (0 : ℝ)` induced by `ρ`. -/
@[expose] noncomputable def orderIso : ℝ ≃o Set.Ioi (0 : ℝ) where
  toFun t := ⟨ρ.toFun t, ρ.toFun_pos t⟩
  invFun x := ρ.invFun x.1
  left_inv t := ρ.left_inv t
  right_inv x := Subtype.ext (ρ.right_inv x.2)
  map_rel_iff' := ρ.strictMono_toFun.le_iff_le

@[simp]
theorem orderIso_apply (t : ℝ) : (ρ.orderIso t : ℝ) = ρ.toFun t := rfl

@[simp]
theorem orderIso_symm_apply (x : Set.Ioi (0 : ℝ)) : ρ.orderIso.symm x = ρ.invFun x.1 := rfl

/-- The bundled homeomorphism `ℝ ≃ₜ Set.Ioi (0 : ℝ)` induced by `ρ`. -/
@[expose] noncomputable def homeomorph : ℝ ≃ₜ Set.Ioi (0 : ℝ) where
  toEquiv := ρ.orderIso.toEquiv
  continuous_toFun := ρ.continuous_toFun.subtype_mk _
  continuous_invFun := continuousOn_iff_continuous_domRestrict.1 ρ.continuousOn_invFun

@[simp]
theorem homeomorph_apply (t : ℝ) : (ρ.homeomorph t : ℝ) = ρ.toFun t := rfl

@[simp]
theorem homeomorph_symm_apply (x : Set.Ioi (0 : ℝ)) :
    ρ.homeomorph.symm x = ρ.invFun x.1 := rfl

/-! ### Pointwise transport group operations on `(0, ∞)` -/

/-- The transport group multiplication $a \odot_\rho b = \rho(\rho^{-1}(a) + \rho^{-1}(b))$. -/
@[expose] noncomputable def op (a b : ℝ) : ℝ := ρ.toFun (ρ.invFun a + ρ.invFun b)

/-- Definitional unfolding of `PaperLib.MeasureTheory.TransportOrderIso.op`. -/
theorem op_def (a b : ℝ) : ρ.op a b = ρ.toFun (ρ.invFun a + ρ.invFun b) := rfl

/-- The identity element $1_\rho = \rho(0)$ of the transport operation $\odot_\rho$. -/
@[expose] noncomputable def idPt : ℝ := ρ.toFun 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.TransportOrderIso.idPt`. -/
theorem idPt_def : ρ.idPt = ρ.toFun 0 := rfl

/-- The transport inverse $a^{-1_\rho} = \rho(-\rho^{-1}(a))$. -/
@[expose] noncomputable def invOp (a : ℝ) : ℝ := ρ.toFun (-ρ.invFun a)

/-- Definitional unfolding of `PaperLib.MeasureTheory.TransportOrderIso.invOp`. -/
theorem invOp_def (a : ℝ) : ρ.invOp a = ρ.toFun (-ρ.invFun a) := rfl

@[simp]
theorem op_pos (a b : ℝ) : 0 < ρ.op a b := ρ.toFun_pos _

@[simp]
theorem idPt_pos : 0 < ρ.idPt := ρ.toFun_pos 0

@[simp]
theorem invOp_pos (a : ℝ) : 0 < ρ.invOp a := ρ.toFun_pos _

@[simp]
theorem invFun_op (a b : ℝ) : ρ.invFun (ρ.op a b) = ρ.invFun a + ρ.invFun b := ρ.left_inv _

@[simp]
theorem invFun_idPt : ρ.invFun ρ.idPt = 0 := ρ.left_inv 0

@[simp]
theorem invFun_invOp (a : ℝ) : ρ.invFun (ρ.invOp a) = -ρ.invFun a := ρ.left_inv _

@[simp]
theorem op_toFun (t₁ t₂ : ℝ) : ρ.op (ρ.toFun t₁) (ρ.toFun t₂) = ρ.toFun (t₁ + t₂) := by
  simp [op_def]

@[simp]
theorem invOp_toFun (t : ℝ) : ρ.invOp (ρ.toFun t) = ρ.toFun (-t) := by
  simp [invOp_def]

/-- Commutativity $a \odot_\rho b = b \odot_\rho a$. -/
theorem op_comm (a b : ℝ) : ρ.op a b = ρ.op b a := by
  rw [op_def, add_comm, ← op_def]

/-- Associativity $(a \odot_\rho b) \odot_\rho c = a \odot_\rho (b \odot_\rho c)$. -/
theorem op_assoc (a b c : ℝ) : ρ.op (ρ.op a b) c = ρ.op a (ρ.op b c) := by
  simp only [op_def, left_inv, add_assoc]

@[simp]
theorem op_idPt {a : ℝ} (ha : 0 < a) : ρ.op a ρ.idPt = a := by
  simp [op_def, idPt_def, ρ.right_inv ha]

@[simp]
theorem idPt_op {a : ℝ} (ha : 0 < a) : ρ.op ρ.idPt a = a := by
  rw [op_comm, ρ.op_idPt ha]

@[simp]
theorem op_invOp (a : ℝ) : ρ.op a (ρ.invOp a) = ρ.idPt := by
  simp [op_def, idPt_def, invOp_def]

@[simp]
theorem invOp_op (a : ℝ) : ρ.op (ρ.invOp a) a = ρ.idPt := by
  rw [op_comm, op_invOp]

@[simp]
theorem invOp_invOp {a : ℝ} (ha : 0 < a) : ρ.invOp (ρ.invOp a) = a := by
  simp [invOp_def, ρ.right_inv ha]

/-- Applying `ρ.op` to `ρ.toFun t` and its transport inverse yields `ρ.idPt`. -/
theorem op_invOp_toFun (t : ℝ) : ρ.op (ρ.toFun t) (ρ.invOp (ρ.toFun t)) = ρ.idPt :=
  ρ.op_invOp _

/-- Cancellation identity `ρ.invFun (ρ.op a (ρ.invOp b)) = ρ.invFun a - ρ.invFun b`. -/
theorem invFun_op_invOp (a b : ℝ) : ρ.invFun (ρ.op a (ρ.invOp b)) = ρ.invFun a - ρ.invFun b := by
  simp [sub_eq_add_neg]

end BasicAPI

section ExpExample

/-- The exponential diffeomorphism $\rho(t) = e^t$, $\rho^{-1}(x) = \log x$. -/
@[expose] noncomputable def exp : TransportOrderIso where
  toFun := Real.exp
  invFun := Real.log
  left_inv' := Real.log_exp
  right_inv' _ hx := Real.exp_log hx
  toFun_pos' := Real.exp_pos
  strictMono_toFun' := Real.exp_strictMono
  contDiff_toFun' := Real.contDiff_exp.of_le le_top
  contDiffOn_invFun' := Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx
  deriv_toFun_pos' t := by rw [Real.deriv_exp]; exact Real.exp_pos t

/-- Function equality `exp.toFun = Real.exp`. -/
theorem exp_toFun_eq : exp.toFun = Real.exp := rfl

/-- Function equality `exp.invFun = Real.log`. -/
theorem exp_invFun_eq : exp.invFun = Real.log := rfl

@[simp]
theorem exp_toFun (t : ℝ) : exp.toFun t = Real.exp t := rfl

@[simp]
theorem exp_invFun (x : ℝ) : exp.invFun x = Real.log x := rfl

@[simp]
theorem exp_op {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : exp.op a b = a * b := by
  rw [op_def, exp_toFun, exp_invFun, exp_invFun, Real.exp_add, Real.exp_log ha, Real.exp_log hb]

@[simp]
theorem exp_idPt : exp.idPt = 1 := by
  rw [idPt_def, exp_toFun, Real.exp_zero]

@[simp]
theorem exp_invOp {a : ℝ} (ha : 0 < a) : exp.invOp a = a⁻¹ := by
  rw [invOp_def, exp_toFun, exp_invFun, Real.exp_neg, Real.exp_log ha]

end ExpExample

end TransportOrderIso

/-! ### The locally compact topological group `(ℝ⁺, ⊙_ρ)` -/

/-- Elements of the positive half-line `(0, ∞)` equipped with the locally compact abelian
topological group structure induced by `ρ : TransportOrderIso`. -/
@[ext]
structure TransportGroup (ρ : TransportOrderIso) where
  /-- Underlying positive real point in `(0, ∞)`. -/
  toPos : Set.Ioi (0 : ℝ)

namespace TransportGroup

variable {ρ : TransportOrderIso}

/-- Real coordinate projection of `TransportGroup ρ`. -/
@[expose] def toReal (x : TransportGroup ρ) : ℝ := x.toPos.1

@[ext]
theorem ext_toReal {x y : TransportGroup ρ} (h : x.toReal = y.toReal) : x = y :=
  TransportGroup.ext (Subtype.ext h)

/-- Positivity of the underlying real coordinate. -/
theorem toReal_pos (x : TransportGroup ρ) : 0 < x.toReal := x.toPos.2

/-- Pointwise transport group structure $\odot_\rho$ on `TransportGroup ρ`. -/
noncomputable instance instCommGroup : CommGroup (TransportGroup ρ) where
  mul a b := ⟨⟨ρ.op a.toReal b.toReal, ρ.op_pos _ _⟩⟩
  mul_assoc a b c := ext_toReal (ρ.op_assoc a.toReal b.toReal c.toReal)
  one := ⟨⟨ρ.idPt, ρ.idPt_pos⟩⟩
  one_mul a := ext_toReal (ρ.idPt_op a.toReal_pos)
  mul_one a := ext_toReal (ρ.op_idPt a.toReal_pos)
  inv a := ⟨⟨ρ.invOp a.toReal, ρ.invOp_pos _⟩⟩
  inv_mul_cancel a := ext_toReal (ρ.invOp_op a.toReal)
  mul_comm a b := ext_toReal (ρ.op_comm a.toReal b.toReal)

@[simp]
theorem toReal_mul (a b : TransportGroup ρ) : (a * b).toReal = ρ.op a.toReal b.toReal := rfl

@[simp]
theorem toReal_one : (1 : TransportGroup ρ).toReal = ρ.idPt := rfl

@[simp]
theorem toReal_inv (a : TransportGroup ρ) : (a⁻¹).toReal = ρ.invOp a.toReal := rfl

/-- Induced subtype topology from `(0, ∞)` on `TransportGroup ρ`. -/
instance instTopologicalSpace : TopologicalSpace (TransportGroup ρ) :=
  TopologicalSpace.induced TransportGroup.toPos inferInstance

/-- Canonical homeomorphism `TransportGroup ρ ≃ₜ Set.Ioi (0 : ℝ)`. -/
@[expose] def toPosHomeomorph (ρ : TransportOrderIso) : TransportGroup ρ ≃ₜ Set.Ioi (0 : ℝ) where
  toFun := TransportGroup.toPos
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

/-- Canonical homeomorphism `ℝ ≃ₜ TransportGroup ρ`. -/
@[expose] noncomputable def homeomorphReal (ρ : TransportOrderIso) : ℝ ≃ₜ TransportGroup ρ :=
  ρ.homeomorph.trans (toPosHomeomorph ρ).symm

@[simp]
theorem homeomorphReal_toReal (t : ℝ) : (homeomorphReal ρ t).toReal = ρ.toFun t := rfl

@[simp]
theorem homeomorphReal_symm_apply (x : TransportGroup ρ) :
    (homeomorphReal ρ).symm x = ρ.invFun x.toReal := rfl

/-- `homeomorphReal ρ` converts real addition to transport group multiplication. -/
theorem homeomorphReal_add (t₁ t₂ : ℝ) :
    homeomorphReal ρ (t₁ + t₂) = homeomorphReal ρ t₁ * homeomorphReal ρ t₂ := by
  ext
  simp [TransportOrderIso.op_def]

/-- `homeomorphReal ρ` sends `0` to the transport identity `1`. -/
theorem homeomorphReal_zero : homeomorphReal ρ 0 = 1 := by
  ext
  simp [TransportOrderIso.idPt_def]

/-- `homeomorphReal ρ` converts real negation to transport group inversion. -/
theorem homeomorphReal_neg (t : ℝ) : homeomorphReal ρ (-t) = (homeomorphReal ρ t)⁻¹ := by
  ext
  simp [TransportOrderIso.invOp_def]

/-- Hausdorff separation instance for `TransportGroup ρ`. -/
instance instT2Space : T2Space (TransportGroup ρ) :=
  (toPosHomeomorph ρ).isEmbedding.t2Space

/-- Second-countable topology instance for `TransportGroup ρ`. -/
instance instSecondCountableTopology : SecondCountableTopology (TransportGroup ρ) :=
  (toPosHomeomorph ρ).isEmbedding.secondCountableTopology

/-- Local compactness instance for `TransportGroup ρ`. -/
instance instLocallyCompactSpace : LocallyCompactSpace (TransportGroup ρ) :=
  (homeomorphReal ρ).symm.isOpenEmbedding.locallyCompactSpace

/-- Sigma-compactness instance for `TransportGroup ρ`. -/
instance instSigmaCompactSpace : SigmaCompactSpace (TransportGroup ρ) :=
  (homeomorphReal ρ).symm.isClosedEmbedding.sigmaCompactSpace

/-- Topological group structure on `TransportGroup ρ`. -/
instance instIsTopologicalGroup : IsTopologicalGroup (TransportGroup ρ) where
  continuous_mul := by
    have hmul : (fun p : TransportGroup ρ × TransportGroup ρ ↦ p.1 * p.2) =
        fun p ↦ homeomorphReal ρ ((homeomorphReal ρ).symm p.1 + (homeomorphReal ρ).symm p.2) := by
      ext p
      simp [TransportOrderIso.op_def]
    rw [hmul]
    fun_prop
  continuous_inv := by
    have hinv : (fun x : TransportGroup ρ ↦ x⁻¹) =
        fun x ↦ homeomorphReal ρ (-(homeomorphReal ρ).symm x) := by
      ext x
      simp [TransportOrderIso.invOp_def]
    rw [hinv]
    fun_prop

/-- Borel measurable space on `TransportGroup ρ`. -/
instance instMeasurableSpace : MeasurableSpace (TransportGroup ρ) :=
  borel (TransportGroup ρ)

/-- Borel measurability instance for `TransportGroup ρ`. -/
instance instBorelSpace : BorelSpace (TransportGroup ρ) := ⟨rfl⟩

end TransportGroup

/-! ### Haar measure $d\mu_\rho = (\rho^{-1})'(x)\,dx$ on $(0, \infty)$ -/

section HaarMeasure

/-- Transport Haar measure $d\mu_\rho(x) = (\rho^{-1})'(x)\,dx|_{(0, \infty)}$ supported on `(0, ∞)`
viewed as a Borel measure on `ℝ`. -/
noncomputable def transportHaarMeasure (ρ : TransportOrderIso) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity (fun x : ℝ ↦ ENNReal.ofReal (deriv ρ.invFun x))

/-- Definitional unfolding of `PaperLib.MeasureTheory.transportHaarMeasure`. -/
theorem transportHaarMeasure_def (ρ : TransportOrderIso) :
    transportHaarMeasure ρ =
      (volume.restrict (Set.Ioi 0)).withDensity (fun x : ℝ ↦ ENNReal.ofReal (deriv ρ.invFun x)) :=
  by rfl

/-- Evaluation of `transportHaarMeasure ρ` on a measurable set `s ⊆ ℝ`. -/
theorem transportHaarMeasure_apply (ρ : TransportOrderIso) {s : Set ℝ} (hs : MeasurableSet s) :
    transportHaarMeasure ρ s = ∫⁻ x in s ∩ Set.Ioi 0, ENNReal.ofReal (deriv ρ.invFun x) := by
  rw [transportHaarMeasure_def, withDensity_apply _ hs, Measure.restrict_restrict hs]

/-- The nonpositive half-line `(-∞, 0]` has zero `transportHaarMeasure ρ` mass. -/
@[simp]
theorem transportHaarMeasure_Iic_zero (ρ : TransportOrderIso) :
    transportHaarMeasure ρ (Set.Iic 0) = 0 := by
  rw [transportHaarMeasure_apply ρ measurableSet_Iic,
    show Set.Iic (0 : ℝ) ∩ Set.Ioi 0 = ∅ from
      Set.eq_empty_of_forall_notMem fun _ hx ↦ not_lt_of_ge hx.1 hx.2,
    Measure.restrict_empty, lintegral_zero_measure]

/-- The negative open half-line `(-∞, 0)` has zero `transportHaarMeasure ρ` mass. -/
@[simp]
theorem transportHaarMeasure_Iio_zero (ρ : TransportOrderIso) :
    transportHaarMeasure ρ (Set.Iio 0) = 0 := by
  rw [transportHaarMeasure_apply ρ measurableSet_Iio,
    show Set.Iio (0 : ℝ) ∩ Set.Ioi 0 = ∅ from
      Set.eq_empty_of_forall_notMem fun _ hx ↦ not_lt_of_gt hx.2 hx.1,
    Measure.restrict_empty, lintegral_zero_measure]

/-- Sigma-finiteness of `transportHaarMeasure ρ`. -/
instance instSigmaFiniteTransportHaarMeasure (ρ : TransportOrderIso) :
    SigmaFinite (transportHaarMeasure ρ) := by
  rw [transportHaarMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

private lemma ae_deriv_invFun_pos (ρ : TransportOrderIso) :
    ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < deriv ρ.invFun x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact ρ.deriv_invFun_pos hx

/-- `transportHaarMeasure ρ` and `volume.restrict (Set.Ioi 0)` have identical null sets. -/
theorem ae_transportHaarMeasure_iff (ρ : TransportOrderIso) {p : ℝ → Prop} :
    (∀ᵐ x ∂transportHaarMeasure ρ, p x) ↔ ∀ᵐ x ∂volume.restrict (Set.Ioi 0), p x := by
  have hm : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (deriv ρ.invFun x))
      (volume.restrict (Set.Ioi 0)) :=
    (ρ.continuousOn_deriv_invFun.aemeasurable measurableSet_Ioi).ennreal_ofReal
  rw [transportHaarMeasure_def, ae_withDensity_iff' hm]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hx _ ↦ hx⟩
  filter_upwards [h, ae_deriv_invFun_pos ρ] with _ hx hpos
  exact hx (ENNReal.ofReal_pos.2 hpos).ne'

/-- `transportHaarMeasure ρ` and `volume.restrict (Set.Ioi 0)` are mutually absolutely
continuous. -/
theorem ae_restrict_Ioi_of_ae_transportHaarMeasure {ρ : TransportOrderIso} {p : ℝ → Prop}
    (h : ∀ᵐ x ∂transportHaarMeasure ρ, p x) :
    ∀ᵐ x ∂volume.restrict (Set.Ioi 0), p x :=
  (ae_transportHaarMeasure_iff ρ).1 h

/-- Pushing forward Lebesgue measure on `ℝ` along `ρ.toFun` yields `transportHaarMeasure ρ`. -/
theorem measurePreserving_toFun (ρ : TransportOrderIso) :
    MeasurePreserving ρ.toFun volume (transportHaarMeasure ρ) := by
  refine ⟨ρ.measurable_toFun, ?_⟩
  let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (deriv ρ.invFun x)
  have hderiv : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt ρ.toFun (deriv ρ.toFun t) Set.univ t :=
    fun t _ ↦ (ρ.hasDerivAt_toFun t).hasDerivWithinAt
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (f := f)
    MeasurableSet.univ hderiv ρ.injective_toFun.injOn
  have hw : (fun t : ℝ ↦ ENNReal.ofReal |deriv ρ.toFun t| * f (ρ.toFun t)) = 1 := by
    ext t
    dsimp only [f, Pi.one_apply]
    rw [abs_of_pos (ρ.deriv_toFun_pos t),
      ← ENNReal.ofReal_mul (ρ.deriv_toFun_pos t).le, mul_comm,
      ρ.deriv_invFun_mul_deriv_toFun t, ENNReal.ofReal_one]
  rw [Measure.restrict_univ, hw, withDensity_one, ρ.image_toFun_univ,
    ← transportHaarMeasure_def] at hcov
  exact hcov

/-- Pushing forward `transportHaarMeasure ρ` along `(Set.Ioi 0).indicator ρ.invFun` yields
Lebesgue measure on `ℝ`. -/
theorem measurePreserving_indicator_invFun (ρ : TransportOrderIso) :
    MeasurePreserving ((Set.Ioi 0).indicator ρ.invFun) (transportHaarMeasure ρ) volume := by
  refine ⟨ρ.measurable_indicator_invFun, ?_⟩
  let φ := (Set.Ioi (0 : ℝ)).indicator ρ.invFun
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (deriv ρ.invFun x) (Set.Ioi 0) x := fun x hx ↦
    ((ρ.hasDerivAt_invFun hx).hasDerivWithinAt).congr
      (fun y hy ↦ Set.indicator_of_mem hy _) (Set.indicator_of_mem hx _)
  have hinj : Set.InjOn φ (Set.Ioi 0) :=
    ρ.injOn_invFun.congr fun x hx ↦ (Set.indicator_of_mem hx _).symm
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (f := 1)
    measurableSet_Ioi hderiv hinj
  have himg : φ '' Set.Ioi 0 = Set.univ := by
    rw [← ρ.image_invFun_Ioi]
    exact Set.image_congr fun x hx ↦ Set.indicator_of_mem hx _
  have hw : (fun x : ℝ ↦ ENNReal.ofReal |deriv ρ.invFun x| * (1 : ℝ → ℝ≥0∞) (φ x)) =ᵐ[
      volume.restrict (Set.Ioi 0)] fun x ↦ ENNReal.ofReal (deriv ρ.invFun x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [Pi.one_apply, mul_one, abs_of_pos (ρ.deriv_invFun_pos hx)]
  rw [withDensity_congr_ae hw, himg, Measure.restrict_univ, withDensity_one,
    ← transportHaarMeasure_def] at hcov
  exact hcov

/-- When `ρ.invFun` is globally Borel measurable on `ℝ`, it is directly measure-preserving from
`(ℝ, transportHaarMeasure ρ)` to `(ℝ, volume)`. -/
theorem measurePreserving_invFun (ρ : TransportOrderIso) (hmeas : Measurable ρ.invFun) :
    MeasurePreserving ρ.invFun (transportHaarMeasure ρ) volume := by
  refine ⟨hmeas, ?_⟩
  have hae : (Set.Ioi (0 : ℝ)).indicator ρ.invFun =ᵐ[transportHaarMeasure ρ] ρ.invFun := by
    refine (ae_transportHaarMeasure_iff ρ).2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact Set.indicator_of_mem hx _
  rw [← Measure.map_congr hae]
  exact (measurePreserving_indicator_invFun ρ).map_eq

/-- Change of variables from `transportHaarMeasure ρ` to Lebesgue measure on `ℝ`:
`∫ x, f x ∂(transportHaarMeasure ρ) = ∫ t, f (ρ.toFun t)`. -/
theorem integral_transportHaar_eq_integral_toFun {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ρ : TransportOrderIso) (f : ℝ → F) :
    (∫ x, f x ∂transportHaarMeasure ρ) = ∫ t, f (ρ.toFun t) := by
  have hemb : MeasurableEmbedding ρ.toFun :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comp
      ρ.homeomorph.measurableEmbedding
  rw [← (measurePreserving_toFun ρ).integral_comp hemb f]

/-- Bochner integral over `(0, ∞)` against `(ρ⁻¹)'(x) dx` equals `transportHaarMeasure ρ` integral
and pulls back to `∫ t, f (ρ.toFun t)`. -/
theorem integral_Ioi_deriv_invFun_smul_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ρ : TransportOrderIso) (f : ℝ → F) :
    (∫ x in Set.Ioi 0, deriv ρ.invFun x • f x) = ∫ t, f (ρ.toFun t) := by
  rw [← integral_transportHaar_eq_integral_toFun ρ f, transportHaarMeasure_def]
  have hm : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (deriv ρ.invFun x))
      (volume.restrict (Set.Ioi 0)) :=
    (ρ.continuousOn_deriv_invFun.aemeasurable measurableSet_Ioi).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [ENNReal.toReal_ofReal (ρ.deriv_invFun_pos hx).le]

/-- Translation invariance under the transport group operation $x \mapsto x \odot_\rho a$. -/
theorem integral_transportHaar_comp_op {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ρ : TransportOrderIso) (f : ℝ → F) (a : ℝ) :
    (∫ x, f (ρ.op x a) ∂transportHaarMeasure ρ) = ∫ x, f x ∂transportHaarMeasure ρ := by
  rw [integral_transportHaar_eq_integral_toFun, integral_transportHaar_eq_integral_toFun]
  have hfn : (fun t : ℝ ↦ f (ρ.op (ρ.toFun t) a)) = fun t : ℝ ↦ f (ρ.toFun (t + ρ.invFun a)) := by
    ext t
    rw [TransportOrderIso.op_def, ρ.left_inv]
  rw [hfn]
  exact integral_add_right_eq_self (fun t ↦ f (ρ.toFun t)) (ρ.invFun a)

/-- Inversion invariance under $x \mapsto x^{-1_\rho}$. -/
theorem integral_transportHaar_comp_invOp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ρ : TransportOrderIso) (f : ℝ → F) :
    (∫ x, f (ρ.invOp x) ∂transportHaarMeasure ρ) = ∫ x, f x ∂transportHaarMeasure ρ := by
  rw [integral_transportHaar_eq_integral_toFun, integral_transportHaar_eq_integral_toFun]
  simp only [TransportOrderIso.invOp_toFun]
  exact integral_neg_eq_self (fun t ↦ f (ρ.toFun t)) volume

/-- When $\rho(t) = e^t$, `transportHaarMeasure TransportOrderIso.exp` coincides with
`MeasureTheory.mellinMeasure 0`. -/
theorem transportHaarMeasure_exp_eq_mellinMeasure_zero :
    transportHaarMeasure TransportOrderIso.exp = mellinMeasure 0 := by
  rw [transportHaarMeasure_def, mellinMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [TransportOrderIso.exp_invFun_eq, Real.deriv_log]
  simp [Real.rpow_neg_one]

/-- Haar measure on the topological group `TransportGroup ρ`, defined as the pushforward of
Lebesgue measure along `TransportGroup.homeomorphReal ρ`. -/
noncomputable def transportGroupHaarMeasure (ρ : TransportOrderIso) : Measure (TransportGroup ρ) :=
  (volume : Measure ℝ).map (TransportGroup.homeomorphReal ρ)

/-- Definitional unfolding of `PaperLib.MeasureTheory.transportGroupHaarMeasure`. -/
theorem transportGroupHaarMeasure_def (ρ : TransportOrderIso) :
    transportGroupHaarMeasure ρ = (volume : Measure ℝ).map (TransportGroup.homeomorphReal ρ) :=
  by rfl

/-- `transportGroupHaarMeasure ρ` is a genuine Haar measure on `TransportGroup ρ`. -/
instance instIsHaarMeasureTransportGroupHaarMeasure (ρ : TransportOrderIso) :
    (transportGroupHaarMeasure ρ).IsHaarMeasure where
  map_mul_left_eq_self a := by
    let h := TransportGroup.homeomorphReal ρ
    let c : ℝ := h.symm a
    have hcomp : ((fun x : TransportGroup ρ ↦ a * x) ∘ h) = h ∘ fun t : ℝ ↦ c + t := by
      ext t
      have ha : h c = a := h.apply_symm_apply a
      rw [Function.comp_apply, Function.comp_apply, ← ha,
        ← TransportGroup.homeomorphReal_add]
    have hm1 : Measurable (fun x : TransportGroup ρ ↦ a * x) :=
      (continuous_const.mul continuous_id : Continuous fun x ↦ a * x).measurable
    have hm2 : Measurable (fun t : ℝ ↦ c + t) :=
      (continuous_const.add continuous_id : Continuous fun t ↦ c + t).measurable
    rw [transportGroupHaarMeasure_def, Measure.map_map hm1 h.continuous.measurable,
      hcomp, ← Measure.map_map h.continuous.measurable hm2, map_add_left_eq_self]
  lt_top_of_isCompact K hK := by
    let h := TransportGroup.homeomorphReal ρ
    rw [transportGroupHaarMeasure_def,
      Measure.map_apply h.continuous.measurable hK.measurableSet]
    exact (h.isClosedEmbedding.isCompact_preimage hK).measure_lt_top
  open_pos :=
    ((TransportGroup.homeomorphReal ρ).continuous.isOpenPosMeasure_map
      (TransportGroup.homeomorphReal ρ).surjective).open_pos

/-- Pushing forward `transportGroupHaarMeasure ρ` to `ℝ` via `TransportGroup.toReal` recovers
`transportHaarMeasure ρ`. -/
theorem measurePreserving_toReal_transportGroupHaarMeasure (ρ : TransportOrderIso) :
    MeasurePreserving (TransportGroup.toReal (ρ := ρ))
      (transportGroupHaarMeasure ρ) (transportHaarMeasure ρ) := by
  have htoReal : Measurable (TransportGroup.toReal (ρ := ρ)) :=
    (continuous_subtype_val.comp (TransportGroup.toPosHomeomorph ρ).continuous).measurable
  refine ⟨htoReal, ?_⟩
  let h := TransportGroup.homeomorphReal ρ
  have hcomp : TransportGroup.toReal (ρ := ρ) ∘ h = ρ.toFun := rfl
  rw [transportGroupHaarMeasure_def, Measure.map_map htoReal h.continuous.measurable, hcomp,
    (measurePreserving_toFun ρ).map_eq]

end HaarMeasure

end PaperLib.MeasureTheory
