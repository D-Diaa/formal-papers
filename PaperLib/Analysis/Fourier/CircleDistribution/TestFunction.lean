module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Smooth Test Functions and Real-Order Hölder Spaces on the Circle

This module develops the Fréchet algebra `AddCircle.SmoothMap T 𝕜` of smooth periodic test
functions $C^\infty(\mathbb{T}_T, \mathbb{K})$ on the additive circle `AddCircle T` (`T > 0`,
`[RCLike 𝕜]`), smooth iterated differentiation, periodic integration by parts with respect to
the normalized Haar probability measure `AddCircle.haarAddCircle`, rapid Fourier coefficient
decay and Fréchet convergence of symmetric Fourier partial sums, and the real-order Hölder spaces
`AddCircle.IsCircleHolder T s` ($C^s(\mathbb{T}_T, \mathbb{K})$, $s \ge 0$) with sharp
$\lvert n \rvert^{-s}$ Fourier coefficient decay under standard Lean axioms.

## Main declarations

* `AddCircle.haarAddCircle_one`: normalized Haar measure on `UnitAddCircle` coincides with
  `volume`.
* `AddCircle.SmoothMap`: smooth periodic maps `AddCircle T → 𝕜` whose real lift is $C^\infty$,
  with `AddCircle.SmoothMap.ofPeriodic`, `AddCircle.SmoothMap.const`, commutative `𝕜`-algebra and
  `StarRing` instances, and real/complex bridges `AddCircle.SmoothMap.ofReal`,
  `AddCircle.SmoothMap.re`, and `AddCircle.SmoothMap.im`.
* `AddCircle.SmoothMap.deriv`, `AddCircle.SmoothMap.iteratedDeriv`: smooth differentiation on
  `AddCircle.SmoothMap T 𝕜` with linearity and the iterated Leibniz rule.
* `AddCircle.smoothSeminorm`, `AddCircle.withSeminorms_smoothSeminorm`: countable $C^k$ supremum
  seminorm family inducing a complete first-countable locally convex Hausdorff topology (Fréchet
  space) on `AddCircle.SmoothMap T 𝕜`, with continuous linear operators
  `AddCircle.SmoothMap.derivCLM`, `AddCircle.SmoothMap.iteratedDerivCLM`, and
  `AddCircle.SmoothMap.mulLeftCLM`.
* `AddCircle.integral_deriv_mul_eq_neg`, `AddCircle.integral_iteratedDeriv_mul`: periodic
  integration by parts on `AddCircle T` with respect to `AddCircle.haarAddCircle`.
* `AddCircle.SmoothMap.fourierChar`, `AddCircle.SmoothMap.cosChar`,
  `AddCircle.SmoothMap.sinChar`, `AddCircle.SmoothMap.partialSum`,
  `AddCircle.SmoothMap.realPartialSum`: smooth trigonometric characters, Fourier derivative and
  rapid-decay identities, and seminorm convergence `AddCircle.SmoothMap.tendsto_partialSum` and
  `AddCircle.SmoothMap.tendsto_realPartialSum`.
* `AddCircle.circleHolderSeminorm`, `AddCircle.IsCircleHolder`, `AddCircle.circleHolderNorm`,
  `AddCircle.SmoothMap.isCircleHolder`, `AddCircle.circleHolderDecayConst`,
  `AddCircle.IsCircleHolder.rpow_mul_norm_fourierCoeff_le`,
  `AddCircle.IsCircleHolder.rpow_mul_norm_fourierCoeff_ofReal_le`: real-order $C^s(\mathbb{T}_T)$
  Hölder spaces and sharp $\lvert n \rvert^{-s}$ Fourier coefficient decay.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal

namespace AddCircle

/-! ### Unit-period Haar measure and periodic calculus helpers -/

/-- On `UnitAddCircle = AddCircle (1 : ℝ)`, the normalized Haar probability measure
`haarAddCircle` coincides with the standard quotient Lebesgue measure `volume`. -/
theorem haarAddCircle_one : (haarAddCircle : Measure UnitAddCircle) = volume := by
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  simpa using (volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm

private theorem periodic_coe_comp {T : ℝ} {α : Type*} (f : AddCircle T → α) :
    Periodic (fun x : ℝ ↦ f (x : AddCircle T)) T := fun x ↦ by
  dsimp only; rw [AddCircle.coe_add_period]

private theorem periodic_iteratedDeriv {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] {F : ℝ → 𝕜}
    (hper : Periodic F T) (k : ℕ) : Periodic (_root_.iteratedDeriv k F) T := fun x ↦ by
  have hshift := congr_fun (_root_.iteratedDeriv_comp_add_const (n := k) (f := F) (s := T)) x
  simpa [hper.funext] using hshift.symm

private theorem bddAbove_range_norm_of_periodic {T : ℝ} (hT : 0 < T) {𝕜 : Type*} [RCLike 𝕜]
    {F : ℝ → 𝕜} (hper : Periodic F T) (hcont : Continuous F) :
    BddAbove (range fun x : ℝ ↦ ‖F x‖) := by
  have _ : Fact (0 < T) := ⟨hT⟩
  have hcomp : hper.lift ∘ QuotientAddGroup.mk = F := funext hper.lift_coe
  have hl : Continuous (fun z : AddCircle T ↦ ‖hper.lift z‖) :=
    ((QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr (by rwa [hcomp])).norm
  refine (isCompact_range hl).bddAbove.mono ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨(x : AddCircle T), by simp [Function.Periodic.lift_coe]⟩

private theorem norm_fourier_apply {T : ℝ} (m : ℤ) (z : AddCircle T) : ‖fourier m z‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

private theorem norm_two_pi_I_mul_div {T : ℝ} (hT : 0 < T) (n : ℤ) :
    ‖(2 * Real.pi * Complex.I * n / T : ℂ)‖ = 2 * Real.pi * |(n : ℝ)| / T := by
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
    Complex.norm_real, Real.norm_of_nonneg hT.le]

/-! ### Space of smooth periodic test functions -/

/-- The space $C^\infty(\mathbb{T}_T, \mathbb{K})$ of smooth periodic test functions on
`AddCircle T` with values in `𝕜`, defined as maps `AddCircle T → 𝕜` whose lift along the
quotient map `ℝ → AddCircle T` is $C^\infty$ on `ℝ`. -/
structure SmoothMap (T : ℝ) (𝕜 : Type*) [RCLike 𝕜] where
  /-- The underlying function on `AddCircle T`. -/
  toFun : AddCircle T → 𝕜
  /-- Smoothness of the periodic lift `x ↦ toFun x` on `ℝ`. -/
  contDiff_lift' : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ toFun (x : AddCircle T))

namespace SmoothMap

section Basic

variable {T : ℝ} {𝕜 : Type*} [RCLike 𝕜]

/-- Function coercion on `AddCircle.SmoothMap T 𝕜`. -/
instance instFunLike : FunLike (SmoothMap T 𝕜) (AddCircle T) 𝕜 where
  coe φ := φ.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr
@[ext] theorem ext {φ ψ : SmoothMap T 𝕜} (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext φ ψ h

/-- Two smooth maps on `AddCircle T` are equal if they agree on all real representatives. -/
theorem ext_coe {φ ψ : SmoothMap T 𝕜} (h : ∀ x : ℝ, φ (x : AddCircle T) = ψ (x : AddCircle T)) :
    φ = ψ := by ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z; exact h x
@[simp] theorem coe_mk (f : AddCircle T → 𝕜) (hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ f x)) :
    ⇑(mk f hf) = f := by rfl
@[simp] theorem mk_apply (f : AddCircle T → 𝕜) (hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ f x))
    (x : AddCircle T) : mk f hf x = f x := by rfl

/-- The lift `x ↦ φ x` of `φ : SmoothMap T 𝕜` to `ℝ` is $C^\infty$. -/
theorem contDiff_lift (φ : SmoothMap T 𝕜) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ φ (x : AddCircle T)) := φ.contDiff_lift'
/-- The lift `x ↦ φ x` of `φ : SmoothMap T 𝕜` to `ℝ` is `T`-periodic. -/
theorem periodic_lift (φ : SmoothMap T 𝕜) : Periodic (fun x : ℝ ↦ φ (x : AddCircle T)) T :=
  periodic_coe_comp φ
/-- Every smooth map on `AddCircle T` is continuous. -/
theorem continuous (φ : SmoothMap T 𝕜) : Continuous φ :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr φ.contDiff_lift.continuous
/-- Continuous-map-class instance on `AddCircle.SmoothMap T 𝕜`. -/
instance instContinuousMapClass : ContinuousMapClass (SmoothMap T 𝕜) (AddCircle T) 𝕜 where
  map_continuous φ := φ.continuous

/-- View `φ : SmoothMap T 𝕜` as a bundled continuous map `C(AddCircle T, 𝕜)`. -/
def toContinuousMap (φ : SmoothMap T 𝕜) : C(AddCircle T, 𝕜) := ⟨φ, φ.continuous⟩
@[simp] theorem coe_toContinuousMap (φ : SmoothMap T 𝕜) : ⇑φ.toContinuousMap = ⇑φ := by rfl
@[simp] theorem toContinuousMap_apply (φ : SmoothMap T 𝕜) (x : AddCircle T) :
    φ.toContinuousMap x = φ x := by rfl

/-- For `T > 0`, every smooth map on `AddCircle T` lies in $L^p(\mathbb{T}_T, \mu_T)$. -/
theorem memLp [Fact (0 < T)] (φ : SmoothMap T 𝕜) (p : ℝ≥0∞) : MemLp φ p haarAddCircle :=
  φ.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
/-- For `T > 0`, every smooth map on `AddCircle T` is integrable with respect to `haarAddCircle`. -/
theorem integrable [Fact (0 < T)] (φ : SmoothMap T 𝕜) : Integrable φ haarAddCircle :=
  φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)

/-- Construct a smooth map on `AddCircle T` from a `T`-periodic $C^\infty$ function on `ℝ`. -/
def ofPeriodic (F : ℝ → 𝕜) (hper : Periodic F T) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    SmoothMap T 𝕜 where
  toFun := hper.lift
  contDiff_lift' := by simpa [Function.Periodic.lift_coe] using hF
@[simp] theorem ofPeriodic_coe (F : ℝ → 𝕜) (hper : Periodic F T) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (x : ℝ) : ofPeriodic F hper hF (x : AddCircle T) = F x := hper.lift_coe x

/-- The constant smooth map on `AddCircle T` with value `c : 𝕜`. -/
def const (T : ℝ) (c : 𝕜) : SmoothMap T 𝕜 := ⟨fun _ ↦ c, contDiff_const⟩
@[simp] theorem coe_const (c : 𝕜) : ⇑(const T c) = Function.const (AddCircle T) c := by rfl
@[simp] theorem const_apply (c : 𝕜) (x : AddCircle T) : const T c x = c := by rfl

/-! ### Algebraic structure -/

/-- Pointwise zero on `SmoothMap T 𝕜`. -/
instance instZero : Zero (SmoothMap T 𝕜) := ⟨⟨0, contDiff_const⟩⟩
/-- Default inhabitant `0` on `SmoothMap T 𝕜`. -/
instance instInhabited : Inhabited (SmoothMap T 𝕜) := ⟨0⟩
/-- Evaluation of `0` on `SmoothMap T 𝕜` is pointwise zero. -/
instance instIsZeroApply : IsZeroApply (SmoothMap T 𝕜) where
/-- Pointwise identity `1` on `SmoothMap T 𝕜`. -/
instance instOne : One (SmoothMap T 𝕜) := ⟨⟨1, contDiff_const⟩⟩
@[simp] theorem coe_one : ⇑(1 : SmoothMap T 𝕜) = 1 := by rfl
@[simp] theorem one_apply (x : AddCircle T) : (1 : SmoothMap T 𝕜) x = 1 := by rfl
/-- Pointwise addition on `SmoothMap T 𝕜`. -/
instance instAdd : Add (SmoothMap T 𝕜) := ⟨fun φ ψ ↦ ⟨φ + ψ, φ.contDiff_lift.add ψ.contDiff_lift⟩⟩
/-- Evaluation of `+` on `SmoothMap T 𝕜` is pointwise addition. -/
instance instIsAddApply : IsAddApply (SmoothMap T 𝕜) where
/-- Pointwise negation on `SmoothMap T 𝕜`. -/
instance instNeg : Neg (SmoothMap T 𝕜) := ⟨fun φ ↦ ⟨-φ, φ.contDiff_lift.neg⟩⟩
/-- Evaluation of `-` on `SmoothMap T 𝕜` is pointwise negation. -/
instance instIsNegApply : IsNegApply (SmoothMap T 𝕜) where
/-- Pointwise subtraction on `SmoothMap T 𝕜`. -/
instance instSub : Sub (SmoothMap T 𝕜) := ⟨fun φ ψ ↦ ⟨φ - ψ, φ.contDiff_lift.sub ψ.contDiff_lift⟩⟩
/-- Evaluation of `-` on `SmoothMap T 𝕜` is pointwise subtraction. -/
instance instIsSubApply : IsSubApply (SmoothMap T 𝕜) where
/-- Pointwise multiplication on `SmoothMap T 𝕜`. -/
instance instMul : Mul (SmoothMap T 𝕜) := ⟨fun φ ψ ↦ ⟨φ * ψ, φ.contDiff_lift.mul ψ.contDiff_lift⟩⟩
@[simp] theorem coe_mul (φ ψ : SmoothMap T 𝕜) : ⇑(φ * ψ) = ⇑φ * ⇑ψ := by rfl
@[simp] theorem mul_apply (φ ψ : SmoothMap T 𝕜) (x : AddCircle T) : (φ * ψ) x = φ x * ψ x := by rfl
/-- Pointwise natural-number powers on `SmoothMap T 𝕜`. -/
instance instPow : Pow (SmoothMap T 𝕜) ℕ := ⟨fun φ n ↦ ⟨⇑φ ^ n, φ.contDiff_lift.pow n⟩⟩
@[simp] theorem pow_apply (φ : SmoothMap T 𝕜) (n : ℕ) (x : AddCircle T) :
    (φ ^ n) x = φ x ^ n := by rfl
/-- Natural-number coercion on `SmoothMap T 𝕜`. -/
instance instNatCast : NatCast (SmoothMap T 𝕜) := ⟨fun n ↦ ⟨(n : AddCircle T → 𝕜), contDiff_const⟩⟩
@[simp] theorem natCast_apply (n : ℕ) (x : AddCircle T) : (n : SmoothMap T 𝕜) x = (n : 𝕜) := by rfl
/-- Integer coercion on `SmoothMap T 𝕜`. -/
instance instIntCast : IntCast (SmoothMap T 𝕜) := ⟨fun n ↦ ⟨(n : AddCircle T → 𝕜), contDiff_const⟩⟩
@[simp] theorem intCast_apply (n : ℤ) (x : AddCircle T) : (n : SmoothMap T 𝕜) x = (n : 𝕜) := by rfl
/-- Pointwise scalar multiplication on `SmoothMap T 𝕜` (covering `ℕ`, `ℤ`, `ℝ`, and `𝕜`). -/
instance instSMul {R : Type*} [DistribSMul R 𝕜] [SMulCommClass ℝ R 𝕜]
    [ContinuousConstSMul R 𝕜] : SMul R (SmoothMap T 𝕜) :=
  ⟨fun c φ ↦ ⟨c • ⇑φ, φ.contDiff_lift.const_smul c⟩⟩
/-- Evaluation of `•` on `SmoothMap T 𝕜` is pointwise scalar multiplication. -/
instance instIsSMulApply {R : Type*} [DistribSMul R 𝕜] [SMulCommClass ℝ R 𝕜]
    [ContinuousConstSMul R 𝕜] : IsSMulApply R (SmoothMap T 𝕜) where
/-- Additive commutative group structure on `SmoothMap T 𝕜`. -/
instance instAddCommGroup : AddCommGroup (SmoothMap T 𝕜) := fast_instance% FunLike.addCommGroup
/-- Commutative ring structure on `SmoothMap T 𝕜`. -/
instance instCommRing : CommRing (SmoothMap T 𝕜) :=
  DFunLike.coe_injective.commRing _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
/-- Module structure on `SmoothMap T 𝕜`. -/
instance instModule {R : Type*} [Semiring R] [Module R 𝕜] [SMulCommClass ℝ R 𝕜]
    [ContinuousConstSMul R 𝕜] : Module R (SmoothMap T 𝕜) := fast_instance% FunLike.module
/-- Scalar tower compatibility on `SmoothMap T 𝕜`. -/
instance instIsScalarTower {R S : Type*} [SMul R S] [DistribSMul R 𝕜] [SMulCommClass ℝ R 𝕜]
    [ContinuousConstSMul R 𝕜] [DistribSMul S 𝕜] [SMulCommClass ℝ S 𝕜]
    [ContinuousConstSMul S 𝕜] [IsScalarTower R S 𝕜] : IsScalarTower R S (SmoothMap T 𝕜) :=
  FunLike.isScalarTower
/-- Commuting scalar actions on `SmoothMap T 𝕜`. -/
instance instSMulCommClass {R S : Type*} [DistribSMul R 𝕜] [SMulCommClass ℝ R 𝕜]
    [ContinuousConstSMul R 𝕜] [DistribSMul S 𝕜] [SMulCommClass ℝ S 𝕜]
    [ContinuousConstSMul S 𝕜] [SMulCommClass R S 𝕜] : SMulCommClass R S (SmoothMap T 𝕜) :=
  FunLike.smulCommClass
/-- Commutative `R`-algebra structure on `SmoothMap T 𝕜` (covering `R = ℝ` and `R = 𝕜`). -/
instance instAlgebra {R : Type*} [CommSemiring R] [Algebra R 𝕜] [SMulCommClass ℝ R 𝕜]
    [ContinuousConstSMul R 𝕜] : Algebra R (SmoothMap T 𝕜) :=
  Algebra.ofModule (fun c φ ψ ↦ ext fun x ↦ smul_mul_assoc c (φ x) (ψ x))
    (fun c φ ψ ↦ ext fun x ↦ mul_smul_comm c (φ x) (ψ x))
@[simp] theorem algebraMap_apply {R : Type*} [CommSemiring R] [Algebra R 𝕜] [SMulCommClass ℝ R 𝕜]
    [ContinuousConstSMul R 𝕜] (r : R) (x : AddCircle T) :
    algebraMap R (SmoothMap T 𝕜) r x = algebraMap R 𝕜 r := by simp [Algebra.algebraMap_eq_smul_one]
/-- Pointwise conjugation on `SmoothMap T 𝕜`. -/
instance instStar : Star (SmoothMap T 𝕜) :=
  ⟨fun φ ↦ ⟨star ⇑φ, (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).contDiff.comp φ.contDiff_lift⟩⟩
@[simp] theorem star_apply (φ : SmoothMap T 𝕜) (x : AddCircle T) :
    (star φ) x = star (φ x) := by rfl
/-- Star-ring structure on `SmoothMap T 𝕜` via pointwise conjugation. -/
instance instStarRing : StarRing (SmoothMap T 𝕜) where
  star_involutive φ := ext fun x ↦ star_star (φ x)
  star_mul φ ψ := ext fun x ↦ by simp [star_mul]
  star_add φ ψ := ext fun x ↦ by simp [star_add]
end Basic

/-! ### Real and complex bridges -/

section RealComplex
variable {T : ℝ}

/-- Embed a real-valued smooth map `φ : SmoothMap T ℝ` into `SmoothMap T ℂ`. -/
def ofReal (φ : SmoothMap T ℝ) : SmoothMap T ℂ :=
  ⟨fun x ↦ (φ x : ℂ), Complex.ofRealCLM.contDiff.comp φ.contDiff_lift⟩
@[simp] theorem ofReal_apply (φ : SmoothMap T ℝ) (x : AddCircle T) :
    φ.ofReal x = (φ x : ℂ) := by rfl
theorem coe_ofReal (φ : SmoothMap T ℝ) : ⇑φ.ofReal = fun x ↦ (φ x : ℂ) := by rfl
/-- Real part of a complex-valued smooth map `φ : SmoothMap T ℂ`. -/
def re (φ : SmoothMap T ℂ) : SmoothMap T ℝ :=
  ⟨fun x ↦ (φ x).re, Complex.reCLM.contDiff.comp φ.contDiff_lift⟩
@[simp] theorem re_apply (φ : SmoothMap T ℂ) (x : AddCircle T) : φ.re x = (φ x).re := by rfl
/-- Imaginary part of a complex-valued smooth map `φ : SmoothMap T ℂ`. -/
def im (φ : SmoothMap T ℂ) : SmoothMap T ℝ :=
  ⟨fun x ↦ (φ x).im, Complex.imCLM.contDiff.comp φ.contDiff_lift⟩
@[simp] theorem im_apply (φ : SmoothMap T ℂ) (x : AddCircle T) : φ.im x = (φ x).im := by rfl
@[simp] theorem re_ofReal (φ : SmoothMap T ℝ) : φ.ofReal.re = φ := by ext x; simp
@[simp] theorem im_ofReal (φ : SmoothMap T ℝ) : φ.ofReal.im = 0 := by ext x; simp
/-- Every complex smooth test function decomposes as `φ.re.ofReal + I • φ.im.ofReal = φ`. -/
theorem ofReal_re_add_I_im (φ : SmoothMap T ℂ) :
    φ.re.ofReal + Complex.I • φ.im.ofReal = φ := by ext x; simp [mul_comm Complex.I]
end RealComplex

/-! ### Smooth derivatives and iterated derivatives -/

section Derivatives

variable {T : ℝ} {𝕜 : Type*} [RCLike 𝕜]

private theorem contDiff_top_iteratedDeriv_lift (k : ℕ) (φ : SmoothMap T 𝕜) :
    ContDiff ℝ (⊤ : ℕ∞) (_root_.iteratedDeriv k fun x : ℝ ↦ φ (x : AddCircle T)) :=
  contDiff_of_differentiable_iteratedDeriv fun m _ ↦ by
    rw [_root_.iteratedDeriv_eq_iterate, _root_.iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply, ← _root_.iteratedDeriv_eq_iterate]
    exact φ.contDiff_lift.differentiable_iteratedDeriv (m + k)
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))

/-- The smooth derivative `∂φ : SmoothMap T 𝕜` of `φ : SmoothMap T 𝕜`, characterized by
`∂φ (x : AddCircle T) = deriv (y ↦ φ y) x`. -/
def deriv (φ : SmoothMap T 𝕜) : SmoothMap T 𝕜 :=
  ofPeriodic (_root_.deriv fun x : ℝ ↦ φ (x : AddCircle T))
    (by simpa only [_root_.iteratedDeriv_one] using periodic_iteratedDeriv φ.periodic_lift 1)
    (by simpa only [_root_.iteratedDeriv_one] using contDiff_top_iteratedDeriv_lift 1 φ)

@[simp] theorem deriv_coe (φ : SmoothMap T 𝕜) (x : ℝ) :
    φ.deriv (x : AddCircle T) = _root_.deriv (fun y : ℝ ↦ φ (y : AddCircle T)) x :=
  ofPeriodic_coe (_root_.deriv fun x : ℝ ↦ φ (x : AddCircle T)) _ _ x

/-- The `k`-th smooth derivative `∂^k φ : SmoothMap T 𝕜` of `φ : SmoothMap T 𝕜`, characterized on
lifts by `_root_.iteratedDeriv k`. -/
def iteratedDeriv (k : ℕ) (φ : SmoothMap T 𝕜) : SmoothMap T 𝕜 :=
  ofPeriodic (_root_.iteratedDeriv k fun x : ℝ ↦ φ (x : AddCircle T))
    (periodic_iteratedDeriv φ.periodic_lift k) (contDiff_top_iteratedDeriv_lift k φ)

@[simp] theorem iteratedDeriv_coe (k : ℕ) (φ : SmoothMap T 𝕜) (x : ℝ) :
    φ.iteratedDeriv k (x : AddCircle T) =
      _root_.iteratedDeriv k (fun y : ℝ ↦ φ (y : AddCircle T)) x :=
  ofPeriodic_coe (_root_.iteratedDeriv k fun x : ℝ ↦ φ (x : AddCircle T)) _ _ x

@[simp] theorem iteratedDeriv_zero (φ : SmoothMap T 𝕜) : φ.iteratedDeriv 0 = φ :=
  ext_coe fun _ ↦ by simp
theorem iteratedDeriv_one (φ : SmoothMap T 𝕜) : φ.iteratedDeriv 1 = φ.deriv :=
  ext_coe fun _ ↦ by simp [_root_.iteratedDeriv_one]
theorem iteratedDeriv_succ (k : ℕ) (φ : SmoothMap T 𝕜) :
    φ.iteratedDeriv (k + 1) = (φ.iteratedDeriv k).deriv :=
  ext_coe fun _ ↦ by simp [_root_.iteratedDeriv_succ]
theorem iteratedDeriv_succ' (k : ℕ) (φ : SmoothMap T 𝕜) :
    φ.iteratedDeriv (k + 1) = φ.deriv.iteratedDeriv k :=
  ext_coe fun _ ↦ by simp [_root_.iteratedDeriv_succ']
theorem iteratedDeriv_iteratedDeriv (j k : ℕ) (φ : SmoothMap T 𝕜) :
    (φ.iteratedDeriv k).iteratedDeriv j = φ.iteratedDeriv (j + k) :=
  ext_coe fun _ ↦ by simp [_root_.iteratedDeriv_eq_iterate, Function.iterate_add_apply]

@[simp] theorem deriv_zero : (0 : SmoothMap T 𝕜).deriv = 0 := ext_coe fun _ ↦ by simp
@[simp] theorem deriv_const (c : 𝕜) : (const T c).deriv = 0 := ext_coe fun _ ↦ by simp
theorem deriv_neg (φ : SmoothMap T 𝕜) : (-φ).deriv = -φ.deriv := ext_coe fun _ ↦ by simp
theorem deriv_smul (c : 𝕜) (φ : SmoothMap T 𝕜) : (c • φ).deriv = c • φ.deriv :=
  ext_coe fun _ ↦ by simp

theorem deriv_add (φ ψ : SmoothMap T 𝕜) : (φ + ψ).deriv = φ.deriv + ψ.deriv :=
  ext_coe fun x ↦ by
    rw [deriv_coe, add_apply, deriv_coe, deriv_coe]
    exact _root_.deriv_add (φ.contDiff_lift.differentiable (by decide) x)
      (ψ.contDiff_lift.differentiable (by decide) x)

theorem deriv_sub (φ ψ : SmoothMap T 𝕜) : (φ - ψ).deriv = φ.deriv - ψ.deriv :=
  ext_coe fun x ↦ by
    rw [deriv_coe, sub_apply, deriv_coe, deriv_coe]
    exact _root_.deriv_sub (φ.contDiff_lift.differentiable (by decide) x)
      (ψ.contDiff_lift.differentiable (by decide) x)

/-- Product rule for smooth test functions on `AddCircle T`. -/
theorem deriv_mul (ψ φ : SmoothMap T 𝕜) : (ψ * φ).deriv = ψ.deriv * φ + ψ * φ.deriv :=
  ext_coe fun x ↦ by
    rw [deriv_coe, add_apply, mul_apply, mul_apply, deriv_coe, deriv_coe]
    exact _root_.deriv_mul (ψ.contDiff_lift.differentiable (by decide) x)
      (φ.contDiff_lift.differentiable (by decide) x)

@[simp] theorem iteratedDeriv_map_zero (k : ℕ) : (0 : SmoothMap T 𝕜).iteratedDeriv k = 0 :=
  ext_coe fun _ ↦ by simp
theorem iteratedDeriv_neg (k : ℕ) (φ : SmoothMap T 𝕜) :
    (-φ).iteratedDeriv k = -φ.iteratedDeriv k := ext_coe fun _ ↦ by simp
theorem iteratedDeriv_smul (k : ℕ) (c : 𝕜) (φ : SmoothMap T 𝕜) :
    (c • φ).iteratedDeriv k = c • φ.iteratedDeriv k := ext_coe fun _ ↦ by simp

theorem iteratedDeriv_add (k : ℕ) (φ ψ : SmoothMap T 𝕜) :
    (φ + ψ).iteratedDeriv k = φ.iteratedDeriv k + ψ.iteratedDeriv k :=
  ext_coe fun x ↦ by
    have hle : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    rw [iteratedDeriv_coe, add_apply, iteratedDeriv_coe, iteratedDeriv_coe]
    exact _root_.iteratedDeriv_add ((φ.contDiff_lift.of_le hle).contDiffAt (x := x))
      ((ψ.contDiff_lift.of_le hle).contDiffAt (x := x))

theorem iteratedDeriv_sub (k : ℕ) (φ ψ : SmoothMap T 𝕜) :
    (φ - ψ).iteratedDeriv k = φ.iteratedDeriv k - ψ.iteratedDeriv k :=
  ext_coe fun x ↦ by
    have hle : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
    rw [iteratedDeriv_coe, sub_apply, iteratedDeriv_coe, iteratedDeriv_coe]
    exact _root_.iteratedDeriv_sub ((φ.contDiff_lift.of_le hle).contDiffAt (x := x))
      ((ψ.contDiff_lift.of_le hle).contDiffAt (x := x))

theorem iteratedDeriv_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → SmoothMap T 𝕜) :
    (∑ i ∈ s, f i).iteratedDeriv k = ∑ i ∈ s, (f i).iteratedDeriv k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, iteratedDeriv_add, ih]

/-- Iterated Leibniz rule on `SmoothMap T 𝕜`. -/
theorem iteratedDeriv_mul (k : ℕ) (ψ φ : SmoothMap T 𝕜) :
    (ψ * φ).iteratedDeriv k =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : 𝕜) • (ψ.iteratedDeriv (k - j) * φ.iteratedDeriv j) := by
  refine ext_coe fun x ↦ ?_
  have hle : ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hleib := _root_.iteratedDeriv_mul (x := x)
    ((φ.contDiff_lift.of_le hle).contDiffAt (x := x))
    ((ψ.contDiff_lift.of_le hle).contDiffAt (x := x))
  have hmul : (fun y : ℝ ↦ (ψ * φ) (y : AddCircle T)) =
      ((fun y : ℝ ↦ φ (y : AddCircle T)) * fun y : ℝ ↦ ψ (y : AddCircle T)) := by
    ext y; exact mul_comm (ψ y) (φ y)
  rw [iteratedDeriv_coe, hmul, hleib, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_apply, mul_apply, iteratedDeriv_coe, smul_eq_mul]; ring

theorem iteratedDeriv_ofReal (k : ℕ) (φ : SmoothMap T ℝ) :
    φ.ofReal.iteratedDeriv k = (φ.iteratedDeriv k).ofReal := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ext_coe fun x ↦ ?_
    rw [iteratedDeriv_succ, ih, deriv_coe, ofReal_apply, iteratedDeriv_succ, deriv_coe]
    have hd := ((φ.iteratedDeriv k).contDiff_lift.differentiable (by decide) x).hasDerivAt
    exact hd.ofReal_comp.deriv

theorem iteratedDeriv_re (k : ℕ) (φ : SmoothMap T ℂ) :
    φ.re.iteratedDeriv k = (φ.iteratedDeriv k).re := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ext_coe fun x ↦ ?_
    rw [iteratedDeriv_succ, ih, deriv_coe, re_apply, iteratedDeriv_succ, deriv_coe]
    have hd := ((φ.iteratedDeriv k).contDiff_lift.differentiable (by decide) x).hasDerivAt
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd).deriv

theorem iteratedDeriv_im (k : ℕ) (φ : SmoothMap T ℂ) :
    φ.im.iteratedDeriv k = (φ.iteratedDeriv k).im := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ext_coe fun x ↦ ?_
    rw [iteratedDeriv_succ, ih, deriv_coe, im_apply, iteratedDeriv_succ, deriv_coe]
    have hd := ((φ.iteratedDeriv k).contDiff_lift.differentiable (by decide) x).hasDerivAt
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd).deriv

end Derivatives
end SmoothMap

/-! ### Seminorms and locally convex Fréchet space structure -/

section Frechet

private def smoothLiftBCF (T : ℝ) (𝕜 : Type*) [RCLike 𝕜] [hT : Fact (0 < T)]
    (k : ℕ) (φ : SmoothMap T 𝕜) : ℝ →ᵇ 𝕜 :=
  have hcont : Continuous (_root_.iteratedDeriv k fun y : ℝ ↦ φ (y : AddCircle T)) :=
    φ.contDiff_lift.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)
  BoundedContinuousFunction.ofNormedAddCommGroup
    (_root_.iteratedDeriv k fun y : ℝ ↦ φ (y : AddCircle T)) hcont
    (sSup (range fun x : ℝ ↦ ‖_root_.iteratedDeriv k (fun y : ℝ ↦ φ (y : AddCircle T)) x‖))
    (fun x ↦ le_csSup
      (bddAbove_range_norm_of_periodic hT.out (periodic_iteratedDeriv φ.periodic_lift k) hcont)
      ⟨x, rfl⟩)

private theorem norm_smoothLiftBCF {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [hT : Fact (0 < T)]
    (k : ℕ) (φ : SmoothMap T 𝕜) :
    ‖smoothLiftBCF T 𝕜 k φ‖ =
      sSup (range fun x : ℝ ↦ ‖_root_.iteratedDeriv k (fun y : ℝ ↦ φ (y : AddCircle T)) x‖) := by
  have hcont : Continuous (_root_.iteratedDeriv k fun y : ℝ ↦ φ (y : AddCircle T)) :=
    φ.contDiff_lift.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top)
  have hbdd := bddAbove_range_norm_of_periodic hT.out (periodic_iteratedDeriv φ.periodic_lift k)
    hcont
  refine le_antisymm ((BoundedContinuousFunction.norm_le
      (le_trans (norm_nonneg (_root_.iteratedDeriv k (fun y : ℝ ↦ φ y) 0))
        (le_csSup hbdd ⟨0, rfl⟩))).mpr fun x ↦ by
          simpa [smoothLiftBCF] using le_csSup hbdd ⟨x, rfl⟩)
    (csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_)
  rintro _ ⟨x, rfl⟩
  simpa [smoothLiftBCF] using BoundedContinuousFunction.norm_coe_le_norm (smoothLiftBCF T 𝕜 k φ) x

private def smoothLiftBCFLM (T : ℝ) (𝕜 : Type*) [RCLike 𝕜] [Fact (0 < T)]
    (k : ℕ) : SmoothMap T 𝕜 →ₗ[𝕜] (ℝ →ᵇ 𝕜) where
  toFun := smoothLiftBCF T 𝕜 k
  map_add' φ ψ := by
    ext x; simpa [smoothLiftBCF] using congr_arg (· (x : AddCircle T)) (φ.iteratedDeriv_add k ψ)
  map_smul' c φ := by ext x; simp [smoothLiftBCF]

/-- The countable family of $C^k$ supremum seminorms
$p_k(\varphi) = \sup_{x \in \mathbb{R}} \lVert \varphi^{(k)}(x) \rVert$ on `SmoothMap T 𝕜`. -/
def smoothSeminorm (T : ℝ) (𝕜 : Type*) [RCLike 𝕜] [Fact (0 < T)] :
    SeminormFamily 𝕜 (SmoothMap T 𝕜) ℕ :=
  fun k ↦ (normSeminorm 𝕜 (ℝ →ᵇ 𝕜)).comp (smoothLiftBCFLM T 𝕜 k)

theorem smoothSeminorm_apply {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)] (k : ℕ)
    (φ : SmoothMap T 𝕜) :
    smoothSeminorm T 𝕜 k φ =
      sSup (range fun x : ℝ ↦ ‖_root_.iteratedDeriv k (fun y : ℝ ↦ φ (y : AddCircle T)) x‖) :=
  norm_smoothLiftBCF k φ

/-- Pointwise bound on the `k`-th derivative of `φ` by `smoothSeminorm T 𝕜 k φ`. -/
theorem norm_iteratedDeriv_le_smoothSeminorm {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]
    (k : ℕ) (φ : SmoothMap T 𝕜) (x : ℝ) :
    ‖_root_.iteratedDeriv k (fun y : ℝ ↦ φ (y : AddCircle T)) x‖ ≤ smoothSeminorm T 𝕜 k φ := by
  simpa [smoothSeminorm, smoothLiftBCFLM, smoothLiftBCF] using
    BoundedContinuousFunction.norm_coe_le_norm (smoothLiftBCF T 𝕜 k φ) x

/-- Pointwise bound on `φ x` (`x : AddCircle T`) by `smoothSeminorm T 𝕜 0 φ`. -/
theorem norm_apply_le_smoothSeminorm_zero {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]
    (φ : SmoothMap T 𝕜) (x : AddCircle T) : ‖φ x‖ ≤ smoothSeminorm T 𝕜 0 φ := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  simpa using norm_iteratedDeriv_le_smoothSeminorm 0 φ y

/-- Characterization of `smoothSeminorm T 𝕜 k φ ≤ C` for `C ≥ 0`. -/
theorem smoothSeminorm_le_iff {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)] {k : ℕ}
    {φ : SmoothMap T 𝕜} {C : ℝ} (hC : 0 ≤ C) :
    smoothSeminorm T 𝕜 k φ ≤ C ↔
      ∀ x : ℝ, ‖_root_.iteratedDeriv k (fun y : ℝ ↦ φ (y : AddCircle T)) x‖ ≤ C := by
  simpa [smoothSeminorm, smoothLiftBCFLM, smoothLiftBCF] using
    BoundedContinuousFunction.norm_le (f := smoothLiftBCF T 𝕜 k φ) hC

/-- The `0`-th smooth seminorm coincides with the supremum norm on `C(AddCircle T, 𝕜)`. -/
theorem smoothSeminorm_zero_eq_norm_toContinuousMap {T : ℝ} {𝕜 : Type*} [RCLike 𝕜]
    [Fact (0 < T)] (φ : SmoothMap T 𝕜) :
    smoothSeminorm T 𝕜 0 φ = ‖φ.toContinuousMap‖ :=
  le_antisymm
    ((smoothSeminorm_le_iff (norm_nonneg _)).mpr fun x ↦
      ContinuousMap.norm_coe_le_norm φ.toContinuousMap (x : AddCircle T))
    ((ContinuousMap.norm_le _ (apply_nonneg (smoothSeminorm T 𝕜 0) φ)).mpr
      (norm_apply_le_smoothSeminorm_zero φ))

/-- Shift identity $p_j(\partial^k \varphi) = p_{j+k}(\varphi)$ for `smoothSeminorm`. -/
@[simp] theorem smoothSeminorm_iteratedDeriv {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]
    (j k : ℕ) (φ : SmoothMap T 𝕜) :
    smoothSeminorm T 𝕜 j (φ.iteratedDeriv k) = smoothSeminorm T 𝕜 (j + k) φ := by
  simp [smoothSeminorm_apply, _root_.iteratedDeriv_eq_iterate, Function.iterate_add_apply]

@[simp] theorem smoothSeminorm_deriv {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)] (j : ℕ)
    (φ : SmoothMap T 𝕜) :
    smoothSeminorm T 𝕜 j φ.deriv = smoothSeminorm T 𝕜 (j + 1) φ := by
  rw [← SmoothMap.iteratedDeriv_one, smoothSeminorm_iteratedDeriv]

/-- Iterated Leibniz estimate for `smoothSeminorm`:
$p_k(\psi \varphi) \le \sum_{j=0}^k \binom{k}{j} p_{k-j}(\psi) p_j(\varphi)$. -/
theorem smoothSeminorm_mul_le {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)] (k : ℕ)
    (ψ φ : SmoothMap T 𝕜) :
    smoothSeminorm T 𝕜 k (ψ * φ) ≤
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * smoothSeminorm T 𝕜 (k - j) ψ * smoothSeminorm T 𝕜 j φ := by
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * smoothSeminorm T 𝕜 (k - j) ψ * smoothSeminorm T 𝕜 j φ :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)) (apply_nonneg _ _)
  have h0k : smoothSeminorm T 𝕜 k (ψ * φ) = smoothSeminorm T 𝕜 0 ((ψ * φ).iteratedDeriv k) := by
    rw [smoothSeminorm_iteratedDeriv, zero_add]
  rw [h0k, smoothSeminorm_le_iff hnonneg]
  intro x
  rw [_root_.iteratedDeriv_zero, SmoothMap.iteratedDeriv_mul]
  simp only [sum_apply, smul_apply, SmoothMap.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, norm_mul, RCLike.norm_natCast, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) (apply_nonneg _ _))
    (Nat.cast_nonneg _)
  · simpa [SmoothMap.iteratedDeriv_coe] using
      norm_apply_le_smoothSeminorm_zero (ψ.iteratedDeriv (k - j)) (x : AddCircle T)
  · simpa [SmoothMap.iteratedDeriv_coe] using
      norm_apply_le_smoothSeminorm_zero (φ.iteratedDeriv j) (x : AddCircle T)

@[simp] theorem smoothSeminorm_ofReal {T : ℝ} [Fact (0 < T)] (k : ℕ) (φ : SmoothMap T ℝ) :
    smoothSeminorm T ℂ k φ.ofReal = smoothSeminorm T ℝ k φ := by
  rw [show smoothSeminorm T ℂ k φ.ofReal = smoothSeminorm T ℂ 0 (φ.ofReal.iteratedDeriv k) by
      rw [smoothSeminorm_iteratedDeriv, zero_add],
    show smoothSeminorm T ℝ k φ = smoothSeminorm T ℝ 0 (φ.iteratedDeriv k) by
      rw [smoothSeminorm_iteratedDeriv, zero_add],
    SmoothMap.iteratedDeriv_ofReal]
  simp [smoothSeminorm_apply]

theorem smoothSeminorm_re_le {T : ℝ} [Fact (0 < T)] (k : ℕ) (φ : SmoothMap T ℂ) :
    smoothSeminorm T ℝ k φ.re ≤ smoothSeminorm T ℂ k φ :=
  (smoothSeminorm_le_iff (apply_nonneg _ _)).mpr fun x ↦ by
    rw [← SmoothMap.iteratedDeriv_coe, SmoothMap.iteratedDeriv_re]
    exact (Complex.abs_re_le_norm _).trans
      (by simpa [SmoothMap.iteratedDeriv_coe] using norm_iteratedDeriv_le_smoothSeminorm k φ x)

theorem smoothSeminorm_im_le {T : ℝ} [Fact (0 < T)] (k : ℕ) (φ : SmoothMap T ℂ) :
    smoothSeminorm T ℝ k φ.im ≤ smoothSeminorm T ℂ k φ :=
  (smoothSeminorm_le_iff (apply_nonneg _ _)).mpr fun x ↦ by
    rw [← SmoothMap.iteratedDeriv_coe, SmoothMap.iteratedDeriv_im]
    exact (Complex.abs_im_le_norm _).trans
      (by simpa [SmoothMap.iteratedDeriv_coe] using norm_iteratedDeriv_le_smoothSeminorm k φ x)

/-- Locally convex Fréchet topology on `SmoothMap T 𝕜`, induced by `smoothSeminorm T 𝕜`. -/
instance SmoothMap.instTopologicalSpace {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)] :
    TopologicalSpace (SmoothMap T 𝕜) :=
  (smoothSeminorm T 𝕜).moduleFilterBasis.topology

/-- The topology on `SmoothMap T 𝕜` is generated by the seminorm family `smoothSeminorm T 𝕜`. -/
theorem withSeminorms_smoothSeminorm (T : ℝ) (𝕜 : Type*) [RCLike 𝕜] [Fact (0 < T)] :
    WithSeminorms (smoothSeminorm T 𝕜) := ⟨rfl⟩

namespace SmoothMap
section TopologyInstances

variable {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]

/-- Topological additive group structure on `SmoothMap T 𝕜`. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SmoothMap T 𝕜) :=
  (AddCircle.withSeminorms_smoothSeminorm T 𝕜).isTopologicalAddGroup
/-- Canonical uniform space structure on `SmoothMap T 𝕜`. -/
instance instUniformSpace : UniformSpace (SmoothMap T 𝕜) :=
  IsTopologicalAddGroup.rightUniformSpace (SmoothMap T 𝕜)
/-- Uniform additive group structure on `SmoothMap T 𝕜`. -/
instance instIsUniformAddGroup : IsUniformAddGroup (SmoothMap T 𝕜) :=
  isUniformAddGroup_of_addCommGroup
/-- Continuity of `𝕜`-scalar multiplication on `SmoothMap T 𝕜`. -/
instance instContinuousSMul : ContinuousSMul 𝕜 (SmoothMap T 𝕜) :=
  (AddCircle.withSeminorms_smoothSeminorm T 𝕜).continuousSMul

/-- Continuity of `ℝ`-scalar multiplication on `SmoothMap T 𝕜`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (SmoothMap T 𝕜) := ⟨by
  have hfun : (fun p : ℝ × SmoothMap T 𝕜 ↦ p.1 • p.2) =
      fun p : ℝ × SmoothMap T 𝕜 ↦ (p.1 • (1 : 𝕜)) • p.2 := by ext p x; simp
  rw [hfun]
  exact continuous_smul.comp ((continuous_fst.smul continuous_const).prodMk continuous_snd)⟩

/-- Locally convex `ℝ`-vector space structure on `SmoothMap T 𝕜`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (SmoothMap T 𝕜) :=
  (AddCircle.withSeminorms_smoothSeminorm T 𝕜).toLocallyConvexSpace
/-- First-countability of `SmoothMap T 𝕜`. -/
instance instFirstCountableTopology : FirstCountableTopology (SmoothMap T 𝕜) :=
  (AddCircle.withSeminorms_smoothSeminorm T 𝕜).firstCountableTopology

/-- `T₁` separation on `SmoothMap T 𝕜`. -/
instance instT1Space : T1Space (SmoothMap T 𝕜) := by
  refine (AddCircle.withSeminorms_smoothSeminorm T 𝕜).T1_of_separating fun φ hφ ↦ ⟨0, ?_⟩
  have hex : ∃ x : AddCircle T, φ x ≠ 0 := by by_contra! hall; exact hφ (ext hall)
  obtain ⟨x, hx⟩ := hex
  exact ((norm_pos_iff.mpr hx).trans_le (norm_apply_le_smoothSeminorm_zero φ x)).ne'

/-- Hausdorff (`T₂`) separation on `SmoothMap T 𝕜`. -/
instance instT2Space : T2Space (SmoothMap T 𝕜) := inferInstance

/-- Convergence in `SmoothMap T 𝕜` is equivalent to convergence to `0` in every seminorm
`smoothSeminorm T 𝕜 k`. -/
theorem tendsto_iff_tendsto_smoothSeminorm {ι : Type*} {l : Filter ι}
    {u : ι → SmoothMap T 𝕜} {φ : SmoothMap T 𝕜} :
    Tendsto u l (𝓝 φ) ↔
      ∀ k : ℕ, Tendsto (fun i ↦ smoothSeminorm T 𝕜 k (u i - φ)) l (𝓝 0) := by
  rw [(AddCircle.withSeminorms_smoothSeminorm T 𝕜).tendsto_nhds]
  refine forall_congr' fun k ↦ ?_
  rw [Metric.tendsto_nhds]
  refine forall_congr' fun ε ↦ forall_congr' fun _ ↦
    eventually_congr (Eventually.of_forall fun i ↦ ?_)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (apply_nonneg _ _)]

/-- Fréchet completeness of `SmoothMap T 𝕜` (`T > 0`). -/
instance instCompleteSpace : CompleteSpace (SmoothMap T 𝕜) := by
  have _ : (uniformity (SmoothMap T 𝕜)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy : ∀ k : ℕ, CauchySeq (fun m ↦ smoothLiftBCF T 𝕜 k (u m)) := fun k ↦ by
    let L : SmoothMap T 𝕜 →L[𝕜] (ℝ →ᵇ 𝕜) :=
      { toLinearMap := smoothLiftBCFLM T 𝕜 k
        cont := WithSeminorms.continuous_of_isBounded (AddCircle.withSeminorms_smoothSeminorm T 𝕜)
          (norm_withSeminorms 𝕜 (ℝ →ᵇ 𝕜)) (smoothLiftBCFLM T 𝕜 k)
          fun _ ↦ ⟨{k}, 1, fun φ ↦ by simp [smoothSeminorm]⟩ }
    exact L.uniformContinuous.comp_cauchySeq hu
  choose g hg using fun k ↦ cauchySeq_tendsto_of_complete (hcauchy k)
  have hunif : ∀ k : ℕ, TendstoUniformly
      (fun m x ↦ _root_.iteratedDeriv k (fun y : ℝ ↦ u m (y : AddCircle T)) x)
      (fun x ↦ (g k : ℝ →ᵇ 𝕜) x) atTop := fun k ↦ by
    simpa [smoothLiftBCF] using BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hg k)
  have hpt : ∀ k x, Tendsto
      (fun m ↦ _root_.iteratedDeriv k (fun y : ℝ ↦ u m (y : AddCircle T)) x) atTop
      (𝓝 ((g k : ℝ →ᵇ 𝕜) x)) := fun k x ↦ (hunif k).tendsto_at x
  have hper0 : Periodic (fun x ↦ (g 0 : ℝ →ᵇ 𝕜) x) T := fun x ↦ by
    refine tendsto_nhds_unique (hpt 0 (x + T)) ?_
    have hshift : (fun m ↦ _root_.iteratedDeriv 0 (fun y : ℝ ↦ u m (y : AddCircle T)) (x + T)) =
        fun m ↦ _root_.iteratedDeriv 0 (fun y : ℝ ↦ u m (y : AddCircle T)) x := by
      ext m; exact periodic_coe_comp (u m) x
    rw [hshift]; exact hpt 0 x
  have hhasDeriv : ∀ k x, HasDerivAt (fun y ↦ (g k : ℝ →ᵇ 𝕜) y) ((g (k + 1) : ℝ →ᵇ 𝕜) x) x :=
    fun k x ↦ hasDerivAt_of_tendstoUniformly (hunif (k + 1))
      (Eventually.of_forall fun m y ↦ by
        rw [_root_.iteratedDeriv_succ]
        exact ((u m).contDiff_lift.differentiable_iteratedDeriv k
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)) y).hasDerivAt)
      (hpt k) x
  have hiter : ∀ k : ℕ, _root_.iteratedDeriv k (fun y ↦ (g 0 : ℝ →ᵇ 𝕜) y) =
      fun y ↦ (g k : ℝ →ᵇ 𝕜) y := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => ext x; rw [_root_.iteratedDeriv_succ, ih, (hhasDeriv k x).deriv]
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (g 0 : ℝ →ᵇ 𝕜) y) :=
    contDiff_of_differentiable_iteratedDeriv fun k _ ↦ by
      rw [hiter k]; exact fun x ↦ (hhasDeriv k x).differentiableAt
  let φ : SmoothMap T 𝕜 := ofPeriodic (fun y ↦ (g 0 : ℝ →ᵇ 𝕜) y) hper0 hsmooth
  refine ⟨φ, tendsto_iff_tendsto_smoothSeminorm.mpr fun k ↦ ?_⟩
  have hBCF_eq : smoothLiftBCF T 𝕜 k φ = g k := by
    ext x
    have hcoe : (fun y : ℝ ↦ φ (y : AddCircle T)) = fun y ↦ (g 0 : ℝ →ᵇ 𝕜) y :=
      funext (ofPeriodic_coe _ hper0 hsmooth)
    simp [smoothLiftBCF, hcoe, hiter k]
  have hnorm : ∀ m, smoothSeminorm T 𝕜 k (u m - φ) = ‖smoothLiftBCF T 𝕜 k (u m) - g k‖ := fun m ↦ by
    rw [← hBCF_eq]; change ‖smoothLiftBCFLM T 𝕜 k (u m - φ)‖ = _; rw [map_sub]; rfl
  simpa [hnorm] using tendsto_iff_norm_sub_tendsto_zero.mp (hg k)

/-! ### Continuous linear operators -/

/-- Differentiation `∂` as a continuous `𝕜`-linear operator on `SmoothMap T 𝕜`. -/
def derivCLM : SmoothMap T 𝕜 →L[𝕜] SmoothMap T 𝕜 :=
  let L : SmoothMap T 𝕜 →ₗ[𝕜] SmoothMap T 𝕜 :=
    { toFun := deriv, map_add' := deriv_add, map_smul' := deriv_smul }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded (AddCircle.withSeminorms_smoothSeminorm T 𝕜)
      (AddCircle.withSeminorms_smoothSeminorm T 𝕜) L
      (Seminorm.IsBounded.of_real fun j ↦ ⟨{j + 1}, 1, fun φ ↦ by simp [L, smoothSeminorm_deriv]⟩) }
@[simp] theorem derivCLM_apply (φ : SmoothMap T 𝕜) : derivCLM φ = φ.deriv := by rfl

/-- Iterated differentiation `∂^k` as a continuous `𝕜`-linear operator on `SmoothMap T 𝕜`. -/
def iteratedDerivCLM (k : ℕ) : SmoothMap T 𝕜 →L[𝕜] SmoothMap T 𝕜 :=
  let L : SmoothMap T 𝕜 →ₗ[𝕜] SmoothMap T 𝕜 :=
    { toFun := iteratedDeriv k, map_add' := iteratedDeriv_add k, map_smul' := iteratedDeriv_smul k }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded (AddCircle.withSeminorms_smoothSeminorm T 𝕜)
      (AddCircle.withSeminorms_smoothSeminorm T 𝕜) L
      (Seminorm.IsBounded.of_real fun j ↦ ⟨{j + k}, 1, fun φ ↦ by
        simp [L, smoothSeminorm_iteratedDeriv]⟩) }
@[simp] theorem iteratedDerivCLM_apply (k : ℕ) (φ : SmoothMap T 𝕜) :
    iteratedDerivCLM k φ = φ.iteratedDeriv k := by rfl

/-- Pointwise multiplication by a fixed smooth map `ψ : SmoothMap T 𝕜` as a continuous `𝕜`-linear
operator on `SmoothMap T 𝕜`. -/
def mulLeftCLM (ψ : SmoothMap T 𝕜) : SmoothMap T 𝕜 →L[𝕜] SmoothMap T 𝕜 :=
  let L : SmoothMap T 𝕜 →ₗ[𝕜] SmoothMap T 𝕜 :=
    { toFun := (ψ * ·), map_add' := mul_add ψ, map_smul' := fun c φ ↦ mul_smul_comm c ψ φ }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded (AddCircle.withSeminorms_smoothSeminorm T 𝕜)
      (AddCircle.withSeminorms_smoothSeminorm T 𝕜) L
      (Seminorm.IsBounded.of_real fun k ↦ ⟨Finset.range (k + 1),
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * smoothSeminorm T 𝕜 (k - j) ψ,
        fun φ ↦ (smoothSeminorm_mul_le k ψ φ).trans <| by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            (Seminorm.le_def.mp (Finset.le_sup (f := smoothSeminorm T 𝕜) hj) φ)
            (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))⟩) }
@[simp] theorem mulLeftCLM_apply (ψ φ : SmoothMap T 𝕜) : mulLeftCLM ψ φ = ψ * φ := by rfl

end TopologyInstances
end SmoothMap
end Frechet

/-! ### Periodic integration by parts and Fourier series -/

section FourierAndIBP

/-- The integral of a smooth derivative over `AddCircle T` with respect to `haarAddCircle`
vanishes by periodicity. -/
theorem integral_deriv_eq_zero {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]
    (φ : SmoothMap T 𝕜) : ∫ x, φ.deriv x ∂haarAddCircle = 0 := by
  rw [integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage T 0 φ.deriv, zero_add]
  simp_rw [φ.deriv_coe]
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun x _ ↦ φ.contDiff_lift.differentiable (by decide) x)
    ((φ.contDiff_lift.continuous_deriv (by decide)).intervalIntegrable 0 T)]
  have hper := φ.periodic_lift 0; rw [zero_add] at hper; simp [hper]

/-- Periodic integration by parts on `AddCircle T`:
$\int_{\mathbb{T}_T} (\partial \psi) \varphi \, d\mu_T =
  -\int_{\mathbb{T}_T} \psi (\partial \varphi) \, d\mu_T$. -/
theorem integral_deriv_mul_eq_neg {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]
    (ψ φ : SmoothMap T 𝕜) :
    ∫ x, ψ.deriv x * φ x ∂haarAddCircle = -∫ x, ψ x * φ.deriv x ∂haarAddCircle := by
  have h0 := integral_deriv_eq_zero (ψ * φ)
  have hrew : (fun x ↦ (ψ * φ).deriv x) = fun x ↦ (ψ.deriv * φ) x + (ψ * φ.deriv) x := by
    ext x; simp [SmoothMap.deriv_mul]
  rw [hrew, integral_add (ψ.deriv * φ).integrable (ψ * φ.deriv).integrable] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- Iterated periodic integration by parts on `AddCircle T`:
$\int_{\mathbb{T}_T} (\partial^k \psi) \varphi \, d\mu_T =
  (-1)^k \int_{\mathbb{T}_T} \psi (\partial^k \varphi) \, d\mu_T$. -/
theorem integral_iteratedDeriv_mul {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]
    (k : ℕ) (ψ φ : SmoothMap T 𝕜) :
    ∫ x, ψ.iteratedDeriv k x * φ x ∂haarAddCircle =
      (-1 : 𝕜) ^ k * ∫ x, ψ x * φ.iteratedDeriv k x ∂haarAddCircle := by
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
    rw [SmoothMap.iteratedDeriv_succ, integral_deriv_mul_eq_neg, ih φ.deriv,
      ← SmoothMap.iteratedDeriv_succ', pow_succ]; ring

namespace SmoothMap

/-- Smooth complex Fourier character $e_n(x) = e^{2\pi i n x / T}$ on `AddCircle T`. -/
def fourierChar (T : ℝ) (n : ℤ) : SmoothMap T ℂ where
  toFun x := fourier n x
  contDiff_lift' := by
    have hfun : (fun x : ℝ ↦ fourier n (x : AddCircle T)) =
        fun x : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * n / T) * (x : ℂ)) := by
      ext x; rw [fourier_coe_apply]; ring_nf
    rw [hfun]; exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

@[simp] theorem coe_fourierChar (T : ℝ) (n : ℤ) : ⇑(fourierChar T n) = ⇑(fourier n) := by rfl
@[simp] theorem fourierChar_apply (T : ℝ) (n : ℤ) (x : AddCircle T) :
    fourierChar T n x = fourier n x := by rfl

/-- Smooth real cosine character $c_n(x) = \cos(2\pi n x / T)$ on `AddCircle T`. -/
def cosChar (T : ℝ) (n : ℤ) : SmoothMap T ℝ :=
  ofPeriodic (fun x : ℝ ↦ Real.cos (2 * Real.pi * n * x / T))
    (fun x ↦ by
      dsimp only; rcases eq_or_ne T 0 with rfl | hT; · simp
      rw [show 2 * Real.pi * (n : ℝ) * (x + T) / T = 2 * Real.pi * n * x / T + n * (2 * Real.pi) by
        field_simp [hT], Real.cos_add_int_mul_two_pi])
    (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const T))
@[simp] theorem cosChar_coe (T : ℝ) (n : ℤ) (x : ℝ) :
    cosChar T n (x : AddCircle T) = Real.cos (2 * Real.pi * n * x / T) := ofPeriodic_coe _ _ _ x

/-- Smooth real sine character $s_n(x) = \sin(2\pi n x / T)$ on `AddCircle T`. -/
def sinChar (T : ℝ) (n : ℤ) : SmoothMap T ℝ :=
  ofPeriodic (fun x : ℝ ↦ Real.sin (2 * Real.pi * n * x / T))
    (fun x ↦ by
      dsimp only; rcases eq_or_ne T 0 with rfl | hT; · simp
      rw [show 2 * Real.pi * (n : ℝ) * (x + T) / T = 2 * Real.pi * n * x / T + n * (2 * Real.pi) by
        field_simp [hT], Real.sin_add_int_mul_two_pi])
    (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const T))
@[simp] theorem sinChar_coe (T : ℝ) (n : ℤ) (x : ℝ) :
    sinChar T n (x : AddCircle T) = Real.sin (2 * Real.pi * n * x / T) := ofPeriodic_coe _ _ _ x

/-- Euler's formula $c_n + i s_n = e_n$ in `SmoothMap T ℂ`. -/
theorem ofReal_cosChar_add_I_sinChar (T : ℝ) (n : ℤ) :
    (cosChar T n).ofReal + Complex.I • (sinChar T n).ofReal = fourierChar T n := by
  refine ext_coe fun x ↦ ?_
  simp only [add_apply, smul_apply, ofReal_apply, cosChar_coe, sinChar_coe, fourierChar_apply,
    fourier_coe_apply, smul_eq_mul]
  rw [show 2 * ↑Real.pi * Complex.I * ↑n * ↑x / ↑T =
      ((2 * Real.pi * n * x / T : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, mul_comm Complex.I]; norm_cast

/-- Conjugate Euler formula $c_n - i s_n = e_{-n}$ in `SmoothMap T ℂ`. -/
theorem ofReal_cosChar_sub_I_sinChar (T : ℝ) (n : ℤ) :
    (cosChar T n).ofReal - Complex.I • (sinChar T n).ofReal = fourierChar T (-n) := by
  refine ext_coe fun x ↦ ?_
  simp only [sub_apply, smul_apply, ofReal_apply, cosChar_coe, sinChar_coe, fourierChar_apply,
    fourier_coe_apply, smul_eq_mul]
  rw [show 2 * ↑Real.pi * Complex.I * ↑(-n) * ↑x / ↑T =
      ((-((2 * Real.pi * n * x / T : ℝ))) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]; push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring

@[simp] theorem deriv_fourierChar (T : ℝ) (n : ℤ) :
    (fourierChar T n).deriv = (2 * Real.pi * Complex.I * n / T) • fourierChar T n :=
  ext_coe fun x ↦ by rw [deriv_coe]; simpa [smul_eq_mul] using (hasDerivAt_fourier T n x).deriv

@[simp] theorem iteratedDeriv_fourierChar (T : ℝ) (n : ℤ) (k : ℕ) :
    (fourierChar T n).iteratedDeriv k =
      ((2 * Real.pi * Complex.I * n / T) ^ k) • fourierChar T n := by
  induction k with
  | zero => simp [one_smul]
  | succ k ih => rw [iteratedDeriv_succ, ih, deriv_smul, deriv_fourierChar, smul_smul, pow_succ]

end SmoothMap

/-- Exact $C^k$ supremum seminorm of the complex Fourier character `SmoothMap.fourierChar T n`. -/
@[simp] theorem smoothSeminorm_fourierChar {T : ℝ} [hT : Fact (0 < T)] (k : ℕ) (n : ℤ) :
    smoothSeminorm T ℂ k (SmoothMap.fourierChar T n) = (2 * Real.pi * |(n : ℝ)| / T) ^ k := by
  rw [show smoothSeminorm T ℂ k (SmoothMap.fourierChar T n) =
      smoothSeminorm T ℂ 0 ((SmoothMap.fourierChar T n).iteratedDeriv k) by
        rw [smoothSeminorm_iteratedDeriv, zero_add],
    SmoothMap.iteratedDeriv_fourierChar, map_smul_eq_mul, norm_pow,
    norm_two_pi_I_mul_div hT.out n, smoothSeminorm_zero_eq_norm_toContinuousMap,
    show ‖(SmoothMap.fourierChar T n).toContinuousMap‖ = 1 from fourier_norm n, mul_one]

/-- Bound on the $C^k$ seminorm of `SmoothMap.cosChar T n`. -/
theorem smoothSeminorm_cosChar_le {T : ℝ} [Fact (0 < T)] (k : ℕ) (n : ℤ) :
    smoothSeminorm T ℝ k (SmoothMap.cosChar T n) ≤ (2 * Real.pi * |(n : ℝ)| / T) ^ k := by
  have hre : (SmoothMap.fourierChar T n).re = SmoothMap.cosChar T n := by
    rw [← SmoothMap.ofReal_cosChar_add_I_sinChar]; ext x; simp
  rw [← hre, ← smoothSeminorm_fourierChar (T := T) k n]
  exact smoothSeminorm_re_le k (SmoothMap.fourierChar T n)

/-- Bound on the $C^k$ seminorm of `SmoothMap.sinChar T n`. -/
theorem smoothSeminorm_sinChar_le {T : ℝ} [Fact (0 < T)] (k : ℕ) (n : ℤ) :
    smoothSeminorm T ℝ k (SmoothMap.sinChar T n) ≤ (2 * Real.pi * |(n : ℝ)| / T) ^ k := by
  have him : (SmoothMap.fourierChar T n).im = SmoothMap.sinChar T n := by
    rw [← SmoothMap.ofReal_cosChar_add_I_sinChar]; ext x; simp
  rw [← him, ← smoothSeminorm_fourierChar (T := T) k n]
  exact smoothSeminorm_im_le k (SmoothMap.fourierChar T n)

namespace SmoothMap
section FourierSeries

variable {T : ℝ} [hT : Fact (0 < T)]

/-- Fourier coefficient identity for the first derivative of `φ : SmoothMap T ℂ`. -/
theorem fourierCoeff_deriv (φ : SmoothMap T ℂ) (n : ℤ) :
    fourierCoeff (⇑φ.deriv) n = (2 * Real.pi * Complex.I * n / T) * fourierCoeff (⇑φ) n := by
  have hibp := integral_deriv_mul_eq_neg φ (fourierChar T (-n))
  simp only [fourierCoeff, smul_eq_mul, mul_comm (fourier (-n) _)]
  rw [show (∫ x, φ.deriv x * fourier (-n) x ∂haarAddCircle) =
      ∫ x, φ.deriv x * fourierChar T (-n) x ∂haarAddCircle from rfl, hibp, deriv_fourierChar]
  have hneg : (2 * ↑Real.pi * Complex.I * ↑(-n) / ↑T : ℂ) =
      -(2 * ↑Real.pi * Complex.I * ↑n / ↑T) := by push_cast; ring
  simp only [smul_apply, fourierChar_apply, smul_eq_mul, hneg]
  rw [show (∫ x, φ x * (-(2 * ↑Real.pi * Complex.I * ↑n / ↑T) * fourier (-n) x) ∂haarAddCircle) =
      -(2 * ↑Real.pi * Complex.I * ↑n / ↑T) * ∫ x, φ x * fourier (-n) x ∂haarAddCircle by
    rw [← MeasureTheory.integral_const_mul]; congr 1; ext x; ring]; ring

/-- Fourier coefficient identity for the `k`-th derivative of `φ : SmoothMap T ℂ`:
$\widehat{\partial^k \varphi}(n) = (2\pi i n / T)^k \widehat{\varphi}(n)$. -/
theorem fourierCoeff_iteratedDeriv (k : ℕ) (φ : SmoothMap T ℂ) (n : ℤ) :
    fourierCoeff (⇑(φ.iteratedDeriv k)) n =
      (2 * Real.pi * Complex.I * n / T) ^ k * fourierCoeff (⇑φ) n := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ, fourierCoeff_deriv, ih, pow_succ']; ring

/-- Real counterpart of `fourierCoeff_iteratedDeriv` via `SmoothMap.ofReal`. -/
theorem fourierCoeff_ofReal_iteratedDeriv (k : ℕ) (φ : SmoothMap T ℝ) (n : ℤ) :
    fourierCoeff (⇑(φ.iteratedDeriv k).ofReal) n =
      (2 * Real.pi * Complex.I * n / T) ^ k * fourierCoeff (⇑φ.ofReal) n := by
  rw [← iteratedDeriv_ofReal, fourierCoeff_iteratedDeriv]

/-- Rapid Fourier coefficient decay for `φ : SmoothMap T ℂ`:
$(2\pi \lvert n \rvert / T)^k \lVert \widehat{\varphi}(n) \rVert \le p_k(\varphi)$. -/
theorem pow_mul_norm_fourierCoeff_le (k : ℕ) (φ : SmoothMap T ℂ) (n : ℤ) :
    (2 * Real.pi * |(n : ℝ)| / T) ^ k * ‖fourierCoeff (⇑φ) n‖ ≤ smoothSeminorm T ℂ k φ := by
  calc
    (2 * Real.pi * |(n : ℝ)| / T) ^ k * ‖fourierCoeff (⇑φ) n‖
        = ‖fourierCoeff (⇑(φ.iteratedDeriv k)) n‖ := by
          rw [fourierCoeff_iteratedDeriv, norm_mul, norm_pow, norm_two_pi_I_mul_div hT.out n]
    _ ≤ ∫ x, ‖fourier (-n) x • φ.iteratedDeriv k x‖ ∂haarAddCircle :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _ : AddCircle T, smoothSeminorm T ℂ 0 (φ.iteratedDeriv k) ∂haarAddCircle :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun x ↦ by
              dsimp only; rw [norm_smul, norm_fourier_apply, one_mul]
              exact norm_apply_le_smoothSeminorm_zero (φ.iteratedDeriv k) x)
    _ = smoothSeminorm T ℂ k φ := by simp [smoothSeminorm_iteratedDeriv]

/-- Rapid Fourier coefficient decay for real-valued `φ : SmoothMap T ℝ`. -/
theorem pow_mul_norm_fourierCoeff_ofReal_le (k : ℕ) (φ : SmoothMap T ℝ) (n : ℤ) :
    (2 * Real.pi * |(n : ℝ)| / T) ^ k * ‖fourierCoeff (⇑φ.ofReal) n‖ ≤ smoothSeminorm T ℝ k φ := by
  simpa [smoothSeminorm_ofReal] using pow_mul_norm_fourierCoeff_le k φ.ofReal n

/-- The Fourier coefficients of any `φ : SmoothMap T ℂ` form an absolutely summable family on
`ℤ`. -/
theorem summable_fourierCoeff (φ : SmoothMap T ℂ) : Summable (fourierCoeff (⇑φ)) := by
  refine Summable.of_norm ?_
  have hdom : Summable (fun n : ℤ ↦
      (if n = 0 then ‖fourierCoeff (⇑φ) 0‖ else 0) +
        smoothSeminorm T ℂ 2 φ * (T / (2 * Real.pi)) ^ 2 * (1 / (n : ℝ) ^ 2)) :=
    (summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) (fun n hn ↦ by
      simp only [Finset.mem_singleton] at hn; simp [hn])).add
      ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left _)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte, zero_add]
    have hnpos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    have hfac : (0 : ℝ) < (2 * Real.pi * |(n : ℝ)| / T) ^ 2 := by have := hT.out; positivity
    refine ((le_div_iff₀' hfac).mpr (pow_mul_norm_fourierCoeff_le 2 φ n)).trans (le_of_eq ?_)
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hTne : T ≠ 0 := hT.out.ne'
    field_simp; rw [sq_abs (n : ℝ)]

/-- The `N`-th symmetric Fourier partial sum
$(S_N \varphi)(x) = \sum_{\lvert n \rvert \le N} \widehat{\varphi}(n) e_n(x)$ in
`SmoothMap T ℂ`. -/
def partialSum (N : ℕ) (φ : SmoothMap T ℂ) : SmoothMap T ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, fourierCoeff (⇑φ) n • fourierChar T n
theorem partialSum_def (N : ℕ) (φ : SmoothMap T ℂ) :
    φ.partialSum N = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, fourierCoeff (⇑φ) n • fourierChar T n := by rfl
@[simp] theorem partialSum_apply (N : ℕ) (φ : SmoothMap T ℂ) (x : AddCircle T) :
    φ.partialSum N x = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, fourierCoeff (⇑φ) n * fourier n x := by
  simp [partialSum_def, smul_eq_mul]

/-- Iterated differentiation commutes with symmetric Fourier partial sums. -/
theorem iteratedDeriv_partialSum (k N : ℕ) (φ : SmoothMap T ℂ) :
    (φ.partialSum N).iteratedDeriv k = (φ.iteratedDeriv k).partialSum N := by
  rw [partialSum_def, partialSum_def, iteratedDeriv_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iteratedDeriv_smul, iteratedDeriv_fourierChar, fourierCoeff_iteratedDeriv, smul_smul,
    mul_comm]

private theorem tendsto_finset_Icc_neg_atTop :
    Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) N) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro s
  by_cases hs : s.Nonempty
  · refine ⟨s.sup' hs Int.natAbs, fun N hN k hk ↦ Finset.mem_Icc.mpr ?_⟩
    have hle : (k.natAbs : ℤ) ≤ (N : ℤ) :=
      Int.ofNat_le.mpr ((Finset.le_sup' Int.natAbs hk).trans hN)
    omega
  · exact ⟨0, fun N _ k hk ↦ (hs ⟨k, hk⟩).elim⟩

/-- For every `φ : SmoothMap T ℂ`, the symmetric Fourier partial sums `φ.partialSum N` converge
to `φ` in the Fréchet topology of `SmoothMap T ℂ`. -/
theorem tendsto_partialSum (φ : SmoothMap T ℂ) :
    Tendsto (fun N : ℕ ↦ φ.partialSum N) atTop (𝓝 φ) := by
  rw [tendsto_iff_tendsto_smoothSeminorm]; intro k
  let ψ : SmoothMap T ℂ := φ.iteratedDeriv k
  have hsum : HasSum (fun n : ℤ ↦ fourierCoeff (⇑ψ) n • fourier (T := T) n) ψ.toContinuousMap :=
    hasSum_fourier_series_of_summable (summable_fourierCoeff ψ)
  have hlimC := hsum.comp tendsto_finset_Icc_neg_atTop
  have heq : ∀ N : ℕ, smoothSeminorm T ℂ k (φ.partialSum N - φ) =
      ‖(∑ n ∈ Finset.Icc (-(N : ℤ)) N, fourierCoeff (⇑ψ) n • fourier (T := T) n) -
        ψ.toContinuousMap‖ := fun N ↦ by
    rw [show smoothSeminorm T ℂ k (φ.partialSum N - φ) =
        smoothSeminorm T ℂ 0 ((φ.partialSum N - φ).iteratedDeriv k) by
      rw [smoothSeminorm_iteratedDeriv, zero_add], iteratedDeriv_sub, iteratedDeriv_partialSum,
      smoothSeminorm_zero_eq_norm_toContinuousMap]
    congr 1; ext x; simp [ψ, smul_eq_mul]
  simpa [heq] using tendsto_iff_norm_sub_tendsto_zero.mp hlimC

/-- Conjugation symmetry $\widehat{\varphi}(-n) = \overline{\widehat{\varphi}(n)}$ for real-valued
smooth functions `φ : SmoothMap T ℝ`. -/
theorem star_fourierCoeff_ofReal (φ : SmoothMap T ℝ) (n : ℤ) :
    star (fourierCoeff (⇑φ.ofReal) n) = fourierCoeff (⇑φ.ofReal) (-n) := by
  simp only [fourierCoeff, RCLike.star_def, smul_eq_mul, ofReal_apply]
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, fourier_neg, neg_neg, RingHomCompTriple.comp_apply,
    RingHom.id_apply]

/-- The `N`-th real symmetric Fourier partial sum of `φ : SmoothMap T ℝ`, taking values in
`SmoothMap T ℝ`. -/
def realPartialSum (N : ℕ) (φ : SmoothMap T ℝ) : SmoothMap T ℝ := (φ.ofReal.partialSum N).re
theorem realPartialSum_def (N : ℕ) (φ : SmoothMap T ℝ) :
    φ.realPartialSum N = (φ.ofReal.partialSum N).re := by rfl

/-- Embedding `φ.realPartialSum N` into `SmoothMap T ℂ` recovers the complex symmetric partial sum
`φ.ofReal.partialSum N`. -/
@[simp] theorem ofReal_realPartialSum (N : ℕ) (φ : SmoothMap T ℝ) :
    (φ.realPartialSum N).ofReal = φ.ofReal.partialSum N := by
  have him : (φ.ofReal.partialSum N).im = 0 := by
    ext x; simp only [im_apply, zero_apply]
    refine Complex.conj_eq_iff_im.mp ?_
    simp only [partialSum_apply, map_sum, map_mul]
    have hterm : ∀ n : ℤ, (starRingEnd ℂ) (fourierCoeff (⇑φ.ofReal) n) *
        (starRingEnd ℂ) (fourier n x) = fourierCoeff (⇑φ.ofReal) (-n) * fourier (-n) x := fun n ↦ by
      rw [← RCLike.star_def, star_fourierCoeff_ofReal, fourier_neg, RCLike.star_def]
    simp_rw [hterm]
    exact Finset.sum_equiv (Equiv.neg ℤ)
      (fun n ↦ by simp only [Finset.mem_Icc, Equiv.neg_apply]; omega) (fun _ _ ↦ rfl)
  simpa [realPartialSum_def, him, show (0 : SmoothMap T ℝ).ofReal = 0 by ext x; simp] using
    ofReal_re_add_I_im (φ.ofReal.partialSum N)

/-- Explicit cosine-sine trigonometric expansion of `φ.realPartialSum N`. -/
theorem realPartialSum_eq_cosChar_sinChar (N : ℕ) (φ : SmoothMap T ℝ) :
    φ.realPartialSum N =
      const T (fourierCoeff (⇑φ.ofReal) 0).re +
        ∑ m ∈ Finset.Icc 1 N,
          ((2 * (fourierCoeff (⇑φ.ofReal) (m : ℤ)).re) • cosChar T m -
            (2 * (fourierCoeff (⇑φ.ofReal) (m : ℤ)).im) • sinChar T m) := by
  induction N with
  | zero => ext x; simp [realPartialSum_def]
  | succ N ih =>
    have hIccZ : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn1 : ((N + 1 : ℕ) : ℤ) ∉ insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hn2 : -((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) N := by simp only [Finset.mem_Icc]; omega
    have hIccN : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm1 : N + 1 ∉ Finset.Icc 1 N := by simp only [Finset.mem_Icc]; omega
    have hstep : φ.realPartialSum (N + 1) = φ.realPartialSum N +
        ((2 * (fourierCoeff (⇑φ.ofReal) ((N + 1 : ℕ) : ℤ)).re) • cosChar T ((N + 1 : ℕ) : ℤ) -
          (2 * (fourierCoeff (⇑φ.ofReal) ((N + 1 : ℕ) : ℤ)).im) • sinChar T ((N + 1 : ℕ) : ℤ)) := by
      refine ext_coe fun x ↦ ?_
      simp only [realPartialSum_def, re_apply, partialSum_apply, hIccZ, Finset.sum_insert hn1,
        Finset.sum_insert hn2, add_apply, sub_apply, smul_apply, cosChar_coe, sinChar_coe,
        smul_eq_mul, Complex.add_re]
      set m : ℤ := ((N + 1 : ℕ) : ℤ)
      have hf_pos : fourier m (x : AddCircle T) =
          (Real.cos (2 * Real.pi * m * x / T) : ℂ) +
            Complex.I * (Real.sin (2 * Real.pi * m * x / T) : ℂ) := by
        simpa [smul_eq_mul] using
          (congr_arg (· (x : AddCircle T)) (ofReal_cosChar_add_I_sinChar T m)).symm
      have hf_neg : fourier (-m) (x : AddCircle T) =
          (Real.cos (2 * Real.pi * m * x / T) : ℂ) -
            Complex.I * (Real.sin (2 * Real.pi * m * x / T) : ℂ) := by
        simpa [smul_eq_mul] using
          (congr_arg (· (x : AddCircle T)) (ofReal_cosChar_sub_I_sinChar T m)).symm
      rw [← star_fourierCoeff_ofReal φ m, RCLike.star_def, hf_pos, hf_neg]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.conj_re, Complex.conj_im]; ring
    rw [hstep, ih, hIccN, Finset.sum_insert hm1]; abel

/-- For every `φ : SmoothMap T ℝ`, the real symmetric Fourier partial sums `φ.realPartialSum N`
converge to `φ` in the Fréchet topology of `SmoothMap T ℝ`. -/
theorem tendsto_realPartialSum (φ : SmoothMap T ℝ) :
    Tendsto (fun N : ℕ ↦ φ.realPartialSum N) atTop (𝓝 φ) := by
  rw [tendsto_iff_tendsto_smoothSeminorm]; intro k
  refine squeeze_zero (fun _ ↦ apply_nonneg _ _) (fun N ↦ ?_)
    ((tendsto_iff_tendsto_smoothSeminorm.mp (tendsto_partialSum φ.ofReal)) k)
  rw [show φ.realPartialSum N - φ = (φ.ofReal.partialSum N - φ.ofReal).re by
    ext x; simp [realPartialSum_def]]
  exact smoothSeminorm_re_le k (φ.ofReal.partialSum N - φ.ofReal)

end FourierSeries
end SmoothMap
end FourierAndIBP

/-! ### Real-order $C^s(\mathbb{T}_T)$ Hölder spaces and sharp Fourier decay -/

section CircleHolder

/-- Global $\theta$-Hölder difference-quotient seminorm
$[G]_{C^\theta} = \sup_{x \neq y} \lVert G(x) - G(y) \rVert / \lvert x - y \rvert^\theta$
on `ℝ → 𝕜`. -/
def circleHolderSeminorm {𝕜 : Type*} [RCLike 𝕜] (θ : ℝ) (G : ℝ → 𝕜) : ℝ :=
  sSup { r : ℝ | ∃ x y : ℝ, x ≠ y ∧ r = ‖G x - G y‖ / |x - y| ^ θ }

theorem circleHolderSeminorm_def {𝕜 : Type*} [RCLike 𝕜] (θ : ℝ) (G : ℝ → 𝕜) :
    circleHolderSeminorm θ G =
      sSup { r : ℝ | ∃ x y : ℝ, x ≠ y ∧ r = ‖G x - G y‖ / |x - y| ^ θ } := by rfl

/-- Membership predicate for the real-order Hölder space $C^s(\mathbb{T}_T, \mathbb{K})$
($s \ge 0$): the periodic lift of `f : AddCircle T → 𝕜` lies in
$C^{\lfloor s \rfloor}(\mathbb{R}, \mathbb{K})$, and when $s \neq \lfloor s \rfloor$ its
$\lfloor s \rfloor$-th derivative satisfies a global $(s - \lfloor s \rfloor)$-Hölder bound. -/
def IsCircleHolder (T : ℝ) {𝕜 : Type*} [RCLike 𝕜] (s : ℝ) (f : AddCircle T → 𝕜) : Prop :=
  0 ≤ s ∧ ContDiff ℝ (⌊s⌋₊ : ℕ) (fun x : ℝ ↦ f (x : AddCircle T)) ∧
    (s = (⌊s⌋₊ : ℝ) ∨ ∃ C ≥ 0, ∀ x y : ℝ,
      ‖_root_.iteratedDeriv ⌊s⌋₊ (fun z : ℝ ↦ f (z : AddCircle T)) x -
        _root_.iteratedDeriv ⌊s⌋₊ (fun z : ℝ ↦ f (z : AddCircle T)) y‖ ≤ C * |x - y| ^ (s - ⌊s⌋₊))

theorem isCircleHolder_def (T : ℝ) {𝕜 : Type*} [RCLike 𝕜] (s : ℝ) (f : AddCircle T → 𝕜) :
    IsCircleHolder T s f =
      (0 ≤ s ∧ ContDiff ℝ (⌊s⌋₊ : ℕ) (fun x : ℝ ↦ f (x : AddCircle T)) ∧
        (s = (⌊s⌋₊ : ℝ) ∨ ∃ C ≥ 0, ∀ x y : ℝ,
          ‖_root_.iteratedDeriv ⌊s⌋₊ (fun z : ℝ ↦ f (z : AddCircle T)) x -
            _root_.iteratedDeriv ⌊s⌋₊ (fun z : ℝ ↦ f (z : AddCircle T)) y‖ ≤
              C * |x - y| ^ (s - ⌊s⌋₊))) := by rfl

@[simp] theorem isCircleHolder_iff {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] {s : ℝ} {f : AddCircle T → 𝕜} :
    IsCircleHolder T s f ↔
      0 ≤ s ∧ ContDiff ℝ (⌊s⌋₊ : ℕ) (fun x : ℝ ↦ f (x : AddCircle T)) ∧
        (s = (⌊s⌋₊ : ℝ) ∨ ∃ C ≥ 0, ∀ x y : ℝ,
          ‖_root_.iteratedDeriv ⌊s⌋₊ (fun z : ℝ ↦ f (z : AddCircle T)) x -
            _root_.iteratedDeriv ⌊s⌋₊ (fun z : ℝ ↦ f (z : AddCircle T)) y‖ ≤
              C * |x - y| ^ (s - ⌊s⌋₊)) := by rw [isCircleHolder_def]

/-- The $C^s(\mathbb{T}_T)$ Hölder norm combining the $C^k$ supremum norms for
$0 \le k \le \lfloor s \rfloor$ with the $(s - \lfloor s \rfloor)$-Hölder seminorm of the top
derivative when $s \neq \lfloor s \rfloor$. -/
def circleHolderNorm (T : ℝ) {𝕜 : Type*} [RCLike 𝕜] (s : ℝ) (f : AddCircle T → 𝕜) : ℝ :=
  (∑ k ∈ Finset.range (⌊s⌋₊ + 1),
      sSup (range fun x : ℝ ↦ ‖_root_.iteratedDeriv k (fun y : ℝ ↦ f (y : AddCircle T)) x‖)) +
    if s = (⌊s⌋₊ : ℝ) then 0
    else circleHolderSeminorm (s - ⌊s⌋₊) (_root_.iteratedDeriv ⌊s⌋₊ fun y : ℝ ↦ f (y : AddCircle T))

theorem circleHolderNorm_def (T : ℝ) {𝕜 : Type*} [RCLike 𝕜] (s : ℝ) (f : AddCircle T → 𝕜) :
    circleHolderNorm T s f =
      (∑ k ∈ Finset.range (⌊s⌋₊ + 1),
          sSup (range fun x : ℝ ↦ ‖_root_.iteratedDeriv k (fun y : ℝ ↦ f (y : AddCircle T)) x‖)) +
        if s = (⌊s⌋₊ : ℝ) then 0
        else circleHolderSeminorm (s - ⌊s⌋₊)
          (_root_.iteratedDeriv ⌊s⌋₊ fun y : ℝ ↦ f (y : AddCircle T)) := by rfl

/-- Every smooth test function `φ : SmoothMap T 𝕜` (`T > 0`) belongs to
$C^s(\mathbb{T}_T, \mathbb{K})$ for every real order $s \ge 0$. -/
theorem SmoothMap.isCircleHolder {T : ℝ} {𝕜 : Type*} [RCLike 𝕜] [Fact (0 < T)]
    (φ : SmoothMap T 𝕜) {s : ℝ} (hs : 0 ≤ s) : IsCircleHolder T s φ := by
  rw [isCircleHolder_iff]
  refine ⟨hs, φ.contDiff_lift.of_le (WithTop.coe_le_coe.mpr le_top), ?_⟩
  by_cases hint : s = (⌊s⌋₊ : ℝ)
  · exact Or.inl hint
  · right
    have hθpos : 0 < s - (⌊s⌋₊ : ℝ) := sub_pos.mpr ((Nat.floor_le hs).lt_of_ne' hint)
    have hθle : s - (⌊s⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one s]
    let C : ℝ := max (smoothSeminorm T 𝕜 (⌊s⌋₊ + 1) φ) (2 * smoothSeminorm T 𝕜 ⌊s⌋₊ φ)
    have hC0 : 0 ≤ C := le_max_of_le_left (apply_nonneg _ _)
    refine ⟨C, hC0, fun x y ↦ ?_⟩
    set G := _root_.iteratedDeriv ⌊s⌋₊ (fun z : ℝ ↦ φ (z : AddCircle T))
    by_cases hxy : x = y
    · subst hxy; simp [Real.zero_rpow hθpos.ne']
    · have hdist : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
      rcases le_or_gt |x - y| 1 with hle1 | hgt1
      · have hdiff : Differentiable ℝ G := φ.contDiff_lift.differentiable_iteratedDeriv ⌊s⌋₊
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _))
        have hdbound : ∀ z : ℝ, ‖_root_.deriv G z‖ ≤ C := fun z ↦ by
          rw [← _root_.iteratedDeriv_succ]
          exact (norm_iteratedDeriv_le_smoothSeminorm (⌊s⌋₊ + 1) φ z).trans (le_max_left _ _)
        have hmvt : ‖G x - G y‖ ≤ C * ‖x - y‖ := by
          simpa using Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hdiff z)
            (fun z _ ↦ hdbound z) convex_univ (mem_univ y) (mem_univ x)
        rw [Real.norm_eq_abs] at hmvt
        refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ hC0)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hdist hle1 hθle
      · have htri : ‖G x - G y‖ ≤ C :=
          (norm_sub_le _ _).trans <|
            (add_le_add (norm_iteratedDeriv_le_smoothSeminorm ⌊s⌋₊ φ x)
              (norm_iteratedDeriv_le_smoothSeminorm ⌊s⌋₊ φ y)).trans <| by
                rw [← two_mul]; exact le_max_right _ _
        calc
          ‖G x - G y‖ ≤ C * 1 := by rw [mul_one]; exact htri
          _ ≤ C * |x - y| ^ (s - ⌊s⌋₊) :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow hgt1.le hθpos.le) hC0

/-- Sharp constant $C_{s, T}$ governing Fourier coefficient decay on $C^s(\mathbb{T}_T)$:
$(T / (2\pi))^{\lfloor s \rfloor}$ when $s = \lfloor s \rfloor$, and
$\frac{1}{2} (T / (2\pi))^{\lfloor s \rfloor} (T / 2)^{s - \lfloor s \rfloor}$ when
$s \neq \lfloor s \rfloor$. -/
def circleHolderDecayConst (T s : ℝ) : ℝ :=
  if s = (⌊s⌋₊ : ℝ) then (T / (2 * Real.pi)) ^ ⌊s⌋₊
  else (1 / 2) * (T / (2 * Real.pi)) ^ ⌊s⌋₊ * (T / 2) ^ (s - ⌊s⌋₊)
theorem circleHolderDecayConst_def (T s : ℝ) :
    circleHolderDecayConst T s =
      if s = (⌊s⌋₊ : ℝ) then (T / (2 * Real.pi)) ^ ⌊s⌋₊
      else (1 / 2) * (T / (2 * Real.pi)) ^ ⌊s⌋₊ * (T / 2) ^ (s - ⌊s⌋₊) := by rfl

private theorem deriv_complex_ofReal_comp (g : ℝ → ℝ) :
    _root_.deriv (fun x : ℝ ↦ Complex.ofReal (g x)) =
      fun x : ℝ ↦ Complex.ofReal (_root_.deriv g x) := by
  ext x; by_cases hg : DifferentiableAt ℝ g x
  · exact hg.hasDerivAt.ofReal_comp.deriv
  · have hgC : ¬ DifferentiableAt ℝ (fun y : ℝ ↦ Complex.ofReal (g y)) x := fun h ↦ by
      have hcomp : (⇑Complex.reCLM ∘ fun y : ℝ ↦ Complex.ofReal (g y)) = g := by ext y; simp
      exact hg (hcomp ▸ Complex.reCLM.differentiableAt.comp x h)
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hgC,
      Complex.ofReal_zero]

private theorem iteratedDeriv_complex_ofReal_comp (k : ℕ) (g : ℝ → ℝ) :
    _root_.iteratedDeriv k (fun x : ℝ ↦ Complex.ofReal (g x)) =
      fun x : ℝ ↦ Complex.ofReal (_root_.iteratedDeriv k g x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [_root_.iteratedDeriv_succ, _root_.iteratedDeriv_succ, ih, deriv_complex_ofReal_comp]

@[simp] theorem circleHolderSeminorm_complex_ofReal (θ : ℝ) (G : ℝ → ℝ) :
    circleHolderSeminorm θ (fun x : ℝ ↦ (G x : ℂ)) = circleHolderSeminorm θ G := by
  simp only [circleHolderSeminorm_def, ← Complex.ofReal_sub, Complex.norm_real]

@[simp] theorem circleHolderNorm_complex_ofReal (T s : ℝ) (f : AddCircle T → ℝ) :
    circleHolderNorm T s (fun x : AddCircle T ↦ (f x : ℂ)) = circleHolderNorm T s f := by
  simp only [circleHolderNorm_def, iteratedDeriv_complex_ofReal_comp, Complex.norm_real,
    circleHolderSeminorm_complex_ofReal]

/-- Embedding a real-valued function on `AddCircle T` into `ℂ` preserves `IsCircleHolder`. -/
theorem isCircleHolder_complex_ofReal_iff {T s : ℝ} {f : AddCircle T → ℝ} :
    IsCircleHolder T s (fun x : AddCircle T ↦ (f x : ℂ)) ↔ IsCircleHolder T s f := by
  simp only [isCircleHolder_iff, iteratedDeriv_complex_ofReal_comp, ← Complex.ofReal_sub,
    Complex.norm_real]
  refine and_congr_right fun _ ↦ and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcomp : (⇑Complex.reCLM ∘ fun x : ℝ ↦ (f (x : AddCircle T) : ℂ)) =
        fun x : ℝ ↦ f (x : AddCircle T) := by ext x; simp
    exact hcomp ▸ Complex.reCLM.contDiff.comp h
  · exact Complex.ofRealCLM.contDiff.comp h

private theorem fourierCoeff_periodic_deriv {T : ℝ} [hT : Fact (0 < T)] {g : ℝ → ℂ}
    (hper : Periodic g T) (hg : ContDiff ℝ (1 : ℕ) g) (n : ℤ) :
    fourierCoeff (periodic_iteratedDeriv hper 1).lift n =
      (2 * Real.pi * Complex.I * n / T) * fourierCoeff hper.lift n := by
  rw [fourierCoeff_eq_intervalIntegral _ n 0, fourierCoeff_eq_intervalIntegral _ n 0, zero_add]
  have hcoe1 : ∀ x : ℝ, (periodic_iteratedDeriv hper 1).lift (x : AddCircle T) =
      _root_.deriv g x := fun x ↦ by simp [_root_.iteratedDeriv_one]
  simp_rw [hcoe1, hper.lift_coe, smul_eq_mul]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := T) (u := g) (u' := _root_.deriv g)
    (v := fun x : ℝ ↦ fourier (-n) (x : AddCircle T))
    (v' := fun x : ℝ ↦ -2 * Real.pi * Complex.I * n / T * fourier (-n) (x : AddCircle T))
    (fun x _ ↦ (hg.differentiable (by decide) x).hasDerivAt)
    (fun x _ ↦ hasDerivAt_fourier_neg T n x)
    ((hg.continuous_deriv (by decide)).intervalIntegrable 0 T)
    ((((fourier (-n)).continuous.comp continuous_quotient_mk').const_mul _).intervalIntegrable 0 T)
  rw [show g T = g 0 by simpa using hper 0,
    show (T : AddCircle T) = ((0 : ℝ) : AddCircle T) by simp, sub_self, zero_sub] at hibp
  have hrewL : (∫ x in (0 : ℝ)..T, fourier (-n) (x : AddCircle T) * _root_.deriv g x) =
      ∫ x in (0 : ℝ)..T, _root_.deriv g x * fourier (-n) (x : AddCircle T) :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hrewR : (∫ x in (0 : ℝ)..T,
      g x * (-2 * ↑Real.pi * Complex.I * ↑n / ↑T * fourier (-n) (x : AddCircle T))) =
      (-2 * ↑Real.pi * Complex.I * ↑n / ↑T) *
        ∫ x in (0 : ℝ)..T, fourier (-n) (x : AddCircle T) * g x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hrewR] at hibp
  have hibp' : (∫ x in (0 : ℝ)..T, fourier (-n) (x : AddCircle T) * _root_.deriv g x) =
      (2 * ↑Real.pi * Complex.I * ↑n / ↑T) *
        ∫ x in (0 : ℝ)..T, fourier (-n) (x : AddCircle T) * g x := by
    rw [hrewL]; linear_combination hibp
  rw [hibp', Complex.real_smul, Complex.real_smul]; push_cast; ring

private theorem fourierCoeff_periodic_iteratedDeriv {T : ℝ} [Fact (0 < T)] {F : ℝ → ℂ}
    (hper : Periodic F T) (m : ℕ) (hF : ContDiff ℝ (m : ℕ) F) (n : ℤ) :
    fourierCoeff (periodic_iteratedDeriv hper m).lift n =
      (2 * Real.pi * Complex.I * n / T) ^ m * fourierCoeff hper.lift n := by
  induction m with
  | zero =>
    rw [show (periodic_iteratedDeriv hper 0).lift = hper.lift by
      ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z; rfl, pow_zero, one_mul]
  | succ m ih =>
    obtain ⟨hFm, hF1⟩ := contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hF
    rw [← show (periodic_iteratedDeriv (periodic_iteratedDeriv hper m) 1).lift =
        (periodic_iteratedDeriv hper (m + 1)).lift by
      ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      simp [Function.Periodic.lift_coe, _root_.iteratedDeriv_succ],
      fourierCoeff_periodic_deriv (periodic_iteratedDeriv hper m) hF1 n, ih hFm, pow_succ']; ring

/-- Sharp Fourier coefficient decay for complex-valued functions in $C^s(\mathbb{T}_T, \mathbb{C})$
($s \ge 0$, $n \neq 0$):
$\lvert n \rvert^s \lVert \widehat{f}(n) \rVert \le
  C_{s, T} \lVert f \rVert_{C^s(\mathbb{T}_T)}$. -/
theorem IsCircleHolder.rpow_mul_norm_fourierCoeff_le {T : ℝ} [hT : Fact (0 < T)] {s : ℝ}
    {f : AddCircle T → ℂ} (hf : IsCircleHolder T s f) {n : ℤ} (hn : n ≠ 0) :
    |(n : ℝ)| ^ s * ‖fourierCoeff f n‖ ≤ circleHolderDecayConst T s * circleHolderNorm T s f := by
  obtain ⟨hs, hcd, hhold⟩ := isCircleHolder_iff.mp hf
  set F : ℝ → ℂ := fun x ↦ f (x : AddCircle T)
  have hper : Periodic F T := periodic_coe_comp f
  have hflift : hper.lift = f := by
    ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z; exact hper.lift_coe x
  set m : ℕ := ⌊s⌋₊
  set G : ℝ → ℂ := _root_.iteratedDeriv m F
  set g : AddCircle T → ℂ := (periodic_iteratedDeriv hper m).lift
  have hGcont : Continuous G := hcd.continuous_iteratedDeriv m le_rfl
  have hgcont : Continuous g := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr <| by
    rwa [show g ∘ QuotientAddGroup.mk = G from funext (periodic_iteratedDeriv hper m).lift_coe]
  have hibp := fourierCoeff_periodic_iteratedDeriv hper m hcd n; rw [hflift] at hibp
  have hnpos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hm_eq : |(n : ℝ)| ^ m * ‖fourierCoeff f n‖ =
      (T / (2 * Real.pi)) ^ m * ‖fourierCoeff g n‖ := by
    have hnorm := congr_arg norm hibp
    rw [norm_mul, norm_pow, norm_two_pi_I_mul_div hT.out n,
      show (2 * Real.pi * |(n : ℝ)| / T) ^ m = (2 * Real.pi / T) ^ m * |(n : ℝ)| ^ m by
        rw [← mul_pow]; congr 1; ring] at hnorm
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hTne : T ≠ 0 := hT.out.ne'
    have h2 : (T / (2 * Real.pi)) ^ m * ((2 * Real.pi / T) ^ m *
        (|(n : ℝ)| ^ m * ‖fourierCoeff f n‖)) = |(n : ℝ)| ^ m * ‖fourierCoeff f n‖ := by
      rw [← mul_assoc, ← mul_pow, show T / (2 * Real.pi) * (2 * Real.pi / T) = 1 by field_simp,
        one_pow, one_mul]
    rw [← h2, ← mul_assoc _ (|(n : ℝ)| ^ m), hnorm]
  have hsum_nonneg : ∀ k ∈ Finset.range (m + 1),
      0 ≤ sSup (range fun x : ℝ ↦ ‖_root_.iteratedDeriv k F x‖) := fun k hk ↦
    le_trans (norm_nonneg (_root_.iteratedDeriv k F 0))
      (le_csSup (bddAbove_range_norm_of_periodic hT.out (periodic_iteratedDeriv hper k)
        (hcd.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))))) ⟨0, rfl⟩)
  by_cases hint : s = (m : ℝ)
  · rw [circleHolderDecayConst_def, circleHolderNorm_def]
    simp only [m] at hint ⊢
    rw [ite_eq_left_iff.mpr fun h ↦ (h hint).elim, ite_eq_left_iff.mpr fun h ↦ (h hint).elim,
      add_zero]
    conv_lhs => rw [hint, Real.rpow_natCast]
    rw [hm_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by have := hT.out; positivity)
    have hbddG := bddAbove_range_norm_of_periodic hT.out (periodic_iteratedDeriv hper ⌊s⌋₊) hGcont
    have hg_le : ‖fourierCoeff g n‖ ≤ sSup (range fun x : ℝ ↦ ‖G x‖) := by
      calc
        ‖fourierCoeff g n‖ ≤ ∫ x, ‖fourier (-n) x • g x‖ ∂haarAddCircle :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ _ : AddCircle T, sSup (range fun x : ℝ ↦ ‖G x‖) ∂haarAddCircle :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun z ↦ by
              obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
              dsimp only; rw [norm_smul, norm_fourier_apply, one_mul]
              simpa [g, G, Function.Periodic.lift_coe] using le_csSup hbddG ⟨x, rfl⟩)
        _ = sSup (range fun x : ℝ ↦ ‖G x‖) := by simp
    exact hg_le.trans (Finset.single_le_sum hsum_nonneg (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  · rcases hhold with hcontra | ⟨C, _, hC⟩
    · exact (hint hcontra).elim
    set θ : ℝ := s - (m : ℝ)
    have hbddH : BddAbove { r : ℝ | ∃ x y : ℝ, x ≠ y ∧ r = ‖G x - G y‖ / |x - y| ^ θ } := by
      refine ⟨C, ?_⟩; rintro _ ⟨x, y, hxy, rfl⟩
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) θ)).mpr (hC x y)
    have hquot_le : ∀ x y : ℝ, x ≠ y →
        ‖G x - G y‖ ≤ circleHolderSeminorm θ G * |x - y| ^ θ := fun x y hxy ↦
      (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) θ)).mp
        (le_csSup hbddH ⟨x, y, hxy, rfl⟩)
    set δ : ℝ := T / 2 / (n : ℝ)
    have hδne : δ ≠ 0 :=
      div_ne_zero (div_ne_zero hT.out.ne' two_ne_zero) (Int.cast_ne_zero.mpr hn)
    have hshift : fourierCoeff g n =
        (1 / 2 : ℂ) * ∫ z, fourier (-n) z • (g z - g (z + (δ : AddCircle T))) ∂haarAddCircle := by
      have htrans := MeasureTheory.integral_add_right_eq_self (μ := haarAddCircle)
        (fun z : AddCircle T ↦ fourier (-n) z • g z) (δ : AddCircle T)
      have hchar : ∀ z : AddCircle T, fourier (-n) (z + (δ : AddCircle T)) = -fourier (-n) z :=
        fun z ↦ by rw [fourier_neg, fourier_neg, fourier_add_half_inv_index hn hT.out z, map_neg]
      have htrans' : (∫ z, fourier (-n) z • g (z + (δ : AddCircle T)) ∂haarAddCircle) =
          -fourierCoeff g n := by
        have hstep : (∫ z, fourier (-n) (z + (δ : AddCircle T)) • g (z + (δ : AddCircle T))
            ∂haarAddCircle) =
            -∫ z, fourier (-n) z • g (z + (δ : AddCircle T)) ∂haarAddCircle := by
          simp_rw [hchar, neg_smul, integral_neg]
        dsimp only [fourierCoeff]; linear_combination hstep - htrans
      have hint1 : Integrable (fun z ↦ fourier (-n) z • g z) haarAddCircle :=
        (hgcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)).fourier_smul
          (-n)
      have hint2 : Integrable (fun z ↦ fourier (-n) z • g (z + (δ : AddCircle T))) haarAddCircle :=
        ((hgcont.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).fourier_smul (-n)
      have hsub : (∫ z, fourier (-n) z • (g z - g (z + (δ : AddCircle T))) ∂haarAddCircle) =
          2 * fourierCoeff g n := by
        simp_rw [smul_sub]; rw [integral_sub hint1 hint2, htrans']; dsimp only [fourierCoeff]; ring
      rw [hsub]; ring
    have hg_bound : ‖fourierCoeff g n‖ ≤
        (1 / 2) * circleHolderSeminorm θ G * (T / 2) ^ θ * (|(n : ℝ)| ^ θ)⁻¹ := by
      rw [hshift, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have habsδ : |δ| ^ θ = (T / 2) ^ θ * (|(n : ℝ)| ^ θ)⁻¹ := by
        rw [show |δ| = (T / 2) / |(n : ℝ)| by
            simp only [δ, abs_div, abs_of_pos hT.out, abs_of_pos (zero_lt_two' ℝ)],
          Real.div_rpow (by have := hT.out; positivity) hnpos.le, div_eq_mul_inv]
      calc
        (1 / 2) * ‖∫ z, fourier (-n) z • (g z - g (z + (δ : AddCircle T))) ∂haarAddCircle‖
            ≤ (1 / 2) * ∫ z, ‖fourier (-n) z • (g z - g (z + (δ : AddCircle T)))‖ ∂haarAddCircle :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        _ ≤ (1 / 2) * ∫ _ : AddCircle T, circleHolderSeminorm θ G * |δ| ^ θ ∂haarAddCircle := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Eventually.of_forall fun z ↦ ?_)) (by positivity)
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
          dsimp only [g]; rw [norm_smul, norm_fourier_apply, one_mul, ← QuotientAddGroup.mk_add,
            (periodic_iteratedDeriv hper m).lift_coe x,
            (periodic_iteratedDeriv hper m).lift_coe (x + δ)]
          simpa [show |x - (x + δ)| = |δ| by rw [sub_add_cancel_left, abs_neg]] using
            hquot_le x (x + δ) (fun h ↦ hδne (by linarith))
        _ = (1 / 2) * circleHolderSeminorm θ G * (T / 2) ^ θ * (|(n : ℝ)| ^ θ)⁻¹ := by
          simp [habsδ]; ring
    have hs_split : |(n : ℝ)| ^ s = |(n : ℝ)| ^ θ * |(n : ℝ)| ^ m := by
      rw [show s = θ + (m : ℝ) by simp [θ], Real.rpow_add hnpos, Real.rpow_natCast]
    have hsemi_le : circleHolderSeminorm θ G ≤ circleHolderNorm T s f := by
      rw [circleHolderNorm_def, ite_eq_right_iff.mpr fun h ↦ (hint h).elim]
      linarith [Finset.sum_nonneg hsum_nonneg]
    rw [circleHolderDecayConst_def, ite_eq_right_iff.mpr fun h ↦ (hint h).elim, hs_split,
      mul_assoc, hm_eq]
    have hpos_theta : 0 < |(n : ℝ)| ^ θ := Real.rpow_pos_of_pos hnpos θ
    calc
      |(n : ℝ)| ^ θ * ((T / (2 * Real.pi)) ^ m * ‖fourierCoeff g n‖)
          ≤ |(n : ℝ)| ^ θ * ((T / (2 * Real.pi)) ^ m *
              ((1 / 2) * circleHolderSeminorm θ G * (T / 2) ^ θ * (|(n : ℝ)| ^ θ)⁻¹)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hg_bound (by have := hT.out; positivity)) hpos_theta.le
      _ = (1 / 2) * (T / (2 * Real.pi)) ^ m * (T / 2) ^ θ * circleHolderSeminorm θ G := by
            have hne : |(n : ℝ)| ^ θ ≠ 0 := hpos_theta.ne'; field_simp [hne]
      _ ≤ (1 / 2) * (T / (2 * Real.pi)) ^ m * (T / 2) ^ θ * circleHolderNorm T s f :=
            mul_le_mul_of_nonneg_left hsemi_le (by have := hT.out; positivity)

/-- Sharp Fourier coefficient decay for real-valued functions in $C^s(\mathbb{T}_T, \mathbb{R})$
($s \ge 0$, $n \neq 0$). -/
theorem IsCircleHolder.rpow_mul_norm_fourierCoeff_ofReal_le {T : ℝ} [Fact (0 < T)] {s : ℝ}
    {f : AddCircle T → ℝ} (hf : IsCircleHolder T s f) {n : ℤ} (hn : n ≠ 0) :
    |(n : ℝ)| ^ s * ‖fourierCoeff (fun x ↦ (f x : ℂ)) n‖ ≤
      circleHolderDecayConst T s * circleHolderNorm T s f := by
  simpa [circleHolderNorm_complex_ofReal] using
    (isCircleHolder_complex_ofReal_iff.mpr hf).rpow_mul_norm_fourierCoeff_le hn

end CircleHolder
end AddCircle
end
