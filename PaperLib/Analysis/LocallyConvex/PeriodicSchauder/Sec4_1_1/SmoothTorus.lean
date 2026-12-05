/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.GrothendieckPietsch
public import PaperLib.Analysis.LocallyConvex.KoetheSpace
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Calculus.PeriodicDeriv

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Logic.Equiv.Nat

/-!
# Smooth Functions on the 1-Dimensional Torus $C^\infty(\mathbb{T})$

This module formalizes the space `UnitAddCircle.SmoothFun` of smooth complex-valued functions on
the 1-dimensional real torus `UnitAddCircle = AddCircle (1 : ℝ)` equipped with its normalized
volume-1 Haar measure `AddCircle.haarAddCircle (T := 1)` and its Fréchet topology of uniform
convergence of all derivatives.

Via Fourier coefficients indexed by `Equiv.intEquivNat : ℤ ≃ ℕ`, we construct an explicit
continuous linear equivalence `UnitAddCircle.SmoothFun.fourierCoeffEquiv` onto the rapidly
decreasing $\ell^1$-Köthe sequence space
`KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix`, establishing completeness,
the Fréchet property, nuclearity, unconditional absolute Fourier series convergence in every
continuous seminorm, and the dense continuous embedding into $L^2(\mathbb{T})$.

## Main declarations

- `UnitAddCircle.SmoothFun`: smooth complex-valued functions on `UnitAddCircle`.
- `UnitAddCircle.SmoothFun.derivSeminorm`, `UnitAddCircle.SmoothFun.ckSeminorm`:
  uniform $j$-th derivative and $C^k$ seminorms generating the Fréchet topology
  (`UnitAddCircle.SmoothFun.withSeminorms_ckSeminorm`,
  `UnitAddCircle.SmoothFun.monotone_ckSeminorm`).
- `UnitAddCircle.SmoothFun.expMode`, `UnitAddCircle.SmoothFun.fourierCoeffCLM`:
  Fourier modes $e_m(x) = e^{2\pi i m x}$ and continuous Fourier coefficient functionals
  $a_m(f) = \widehat{f}(m)$, with biorthogonality
  (`UnitAddCircle.SmoothFun.fourierCoeffCLM_expMode`) and rapid decay
  (`UnitAddCircle.SmoothFun.pow_mul_norm_fourierCoeff_le`).
- `UnitAddCircle.SmoothFun.fourierCoeffEquiv`: topological isomorphism
  $C^\infty(\mathbb{T}) \simeq_L s(\mathbb{N})$.
- `UnitAddCircle.SmoothFun.instCompleteSpace`, `UnitAddCircle.SmoothFun.isFrechetSpace`,
  `UnitAddCircle.SmoothFun.isNuclearSpace`: Fréchet completeness and nuclearity of
  $C^\infty(\mathbb{T})$.
- `UnitAddCircle.SmoothFun.summable_norm_fourierCoeff_mul_ckSeminorm`,
  `UnitAddCircle.SmoothFun.summable_norm_fourierCoeff_mul_seminorm`,
  `UnitAddCircle.SmoothFun.hasSum_fourierSeries`: unconditional absolute Fourier expansion in the
  smooth Fréchet topology.
- `UnitAddCircle.SmoothFun.toL2CLM`, `UnitAddCircle.SmoothFun.toL2CLM_expMode`,
  `UnitAddCircle.SmoothFun.injective_toL2CLM`, `UnitAddCircle.SmoothFun.denseRange_toL2CLM`:
  dense continuous embedding $C^\infty(\mathbb{T}) \hookrightarrow L^2(\mathbb{T})$ sending
  `expMode m` to `AddCircle.fourierBasis (T := 1) m`.
- `UnitAddCircle.SmoothFun.instNontrivial`, `UnitAddCircle.SmoothFun.ckSeminorm_expMode_zero`:
  non-vacuity witnesses.

## Source correspondence

- Standard nuclear Fréchet torus model for Section 4.1.1 (smooth periodic functions on
  $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ and their Fourier isomorphism with $s(\mathbb{N})$).
-/

@[expose] public section

open AddCircle Complex Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal NNReal Real

namespace UnitAddCircle

/-- The space `C^∞(𝕋)` of smooth complex-valued functions on the 1-dimensional real torus
`UnitAddCircle = AddCircle (1 : ℝ)`, i.e. functions whose lift `ℝ → ℂ` is `C^∞`. -/
@[ext]
structure SmoothFun where
  /-- The underlying function on `UnitAddCircle`. -/
  toFun : UnitAddCircle → ℂ
  /-- The lift `x ↦ toFun (x : UnitAddCircle)` to `ℝ` is `C^∞`. -/
  smooth' : ContDiff ℝ ∞ (fun x : ℝ ↦ toFun (x : UnitAddCircle))

namespace SmoothFun

/-! ### Algebraic structure, continuity, and integrability -/

section Algebra

/-- Coercion from `SmoothFun` to functions `UnitAddCircle → ℂ`. -/
instance instCoeFun : CoeFun SmoothFun (fun _ ↦ UnitAddCircle → ℂ) := ⟨SmoothFun.toFun⟩

@[simp] theorem coe_mk (f : UnitAddCircle → ℂ)
    (hf : ContDiff ℝ ∞ (fun x : ℝ ↦ f (x : UnitAddCircle))) : ⇑(SmoothFun.mk f hf) = f := rfl

theorem ext_of_forall {f g : SmoothFun} (h : ∀ x : UnitAddCircle, f x = g x) : f = g :=
  SmoothFun.ext (funext h)

/-- The lift of a smooth function on `UnitAddCircle` to `ℝ` is `C^∞`. -/
theorem smooth (f : SmoothFun) : ContDiff ℝ ∞ (fun x : ℝ ↦ f (x : UnitAddCircle)) := f.smooth'

/-- The lift of a smooth function on `UnitAddCircle` is `1`-periodic. -/
theorem periodic_lift (f : SmoothFun) :
    Function.Periodic (fun x : ℝ ↦ f (x : UnitAddCircle)) 1 := fun _ ↦ by
  simp only [AddCircle.coe_add_period]

/-- The `j`-th derivative of the lift of a smooth function is `1`-periodic. -/
theorem periodic_iteratedDeriv (f : SmoothFun) (j : ℕ) :
    Function.Periodic (iteratedDeriv j (fun x : ℝ ↦ f (x : UnitAddCircle))) 1 :=
  (periodic_lift f).iteratedDeriv j

/-- Zero smooth function on `UnitAddCircle`. -/
instance instZero : Zero SmoothFun where zero := ⟨0, contDiff_const⟩

/-- Inhabited instance for `SmoothFun`. -/
instance instInhabited : Inhabited SmoothFun := ⟨0⟩

@[simp] theorem coe_zero : ((0 : SmoothFun) : UnitAddCircle → ℂ) = 0 := rfl

/-- Pointwise addition of smooth functions on `UnitAddCircle`. -/
instance instAdd : Add SmoothFun where add f g := ⟨f.toFun + g.toFun, f.smooth'.add g.smooth'⟩

@[simp] theorem coe_add (f g : SmoothFun) : ((f + g : SmoothFun) : UnitAddCircle → ℂ) = f + g := rfl

/-- Pointwise negation of smooth functions on `UnitAddCircle`. -/
instance instNeg : Neg SmoothFun where neg f := ⟨-f.toFun, f.smooth'.neg⟩

@[simp] theorem coe_neg (f : SmoothFun) : ((-f : SmoothFun) : UnitAddCircle → ℂ) = -f := rfl

/-- Pointwise subtraction of smooth functions on `UnitAddCircle`. -/
instance instSub : Sub SmoothFun where sub f g := ⟨f.toFun - g.toFun, f.smooth'.sub g.smooth'⟩

@[simp] theorem coe_sub (f g : SmoothFun) : ((f - g : SmoothFun) : UnitAddCircle → ℂ) = f - g := rfl

/-- Pointwise scalar multiplication of smooth functions on `UnitAddCircle`. -/
noncomputable instance instSMul {R : Type*} [SMul R ℂ] [IsScalarTower R ℂ ℂ] :
    SMul R SmoothFun where
  smul r f :=
    ⟨fun x ↦ r • f x, by
      have h : (fun x : ℝ ↦ r • f (x : UnitAddCircle)) =
          fun x : ℝ ↦ (r • (1 : ℂ)) • f (x : UnitAddCircle) := by
        ext x; rw [smul_assoc, one_smul]
      rw [h]; exact f.smooth'.const_smul (r • (1 : ℂ))⟩

@[simp] theorem coe_smul {R : Type*} [SMul R ℂ] [IsScalarTower R ℂ ℂ]
    (r : R) (f : SmoothFun) :
    ((r • f : SmoothFun) : UnitAddCircle → ℂ) = r • (f : UnitAddCircle → ℂ) := rfl

/-- Additive commutative group structure on `SmoothFun`. -/
noncomputable instance instAddCommGroup : AddCommGroup SmoothFun :=
  Function.Injective.addCommGroup (fun f : SmoothFun ↦ (f : UnitAddCircle → ℂ))
    (fun _ _ h ↦ SmoothFun.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → SmoothFun) :
    ((∑ i ∈ s, f i : SmoothFun) : UnitAddCircle → ℂ) = ∑ i ∈ s, (f i : UnitAddCircle → ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coe_zero]
  | insert i s his ih => simp [his, coe_add, ih]

/-- Module structure on `SmoothFun` over any `R` acting compatibly on `ℂ` (in particular `ℂ` and
`ℝ`). -/
noncomputable instance instModule {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    Module R SmoothFun :=
  Function.Injective.module R
    { toFun := fun f : SmoothFun ↦ (f : UnitAddCircle → ℂ), map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ SmoothFun.ext h) (fun _ _ ↦ rfl)

/-- Compatibility of scalar actions on `SmoothFun` (in particular `IsScalarTower ℝ ℂ SmoothFun`). -/
instance instIsScalarTower {R₁ R₂ : Type*} [SMul R₁ R₂]
    [SMul R₁ ℂ] [SMul R₂ ℂ] [IsScalarTower R₁ ℂ ℂ] [IsScalarTower R₂ ℂ ℂ]
    [IsScalarTower R₁ R₂ ℂ] : IsScalarTower R₁ R₂ SmoothFun where
  smul_assoc r₁ r₂ f := ext_of_forall fun x ↦ smul_assoc r₁ r₂ (f x)

/-- Every smooth function on `UnitAddCircle` is continuous. -/
@[fun_prop] protected theorem continuous (f : SmoothFun) : Continuous f :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr f.smooth'.continuous

/-- View a smooth function on `UnitAddCircle` as a bundled continuous map `C(UnitAddCircle, ℂ)`. -/
def toContinuousMap (f : SmoothFun) : C(UnitAddCircle, ℂ) := ⟨f, f.continuous⟩

@[simp] theorem toContinuousMap_apply (f : SmoothFun) (x : UnitAddCircle) :
    f.toContinuousMap x = f x := rfl

/-- Every smooth function on `UnitAddCircle` is integrable with respect to normalized Haar
measure `haarAddCircle (T := 1)`. -/
protected theorem integrable (f : SmoothFun) :
    MeasureTheory.Integrable f (haarAddCircle (T := 1)) :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

end Algebra

/-! ### Smooth $C^k$ seminorms and Fréchet topology -/

section SeminormsAndTopology

private lemma exists_mem_Icc_periodic_eq {α : Type*} {g : ℝ → α} (hg : Function.Periodic g 1)
    (x : ℝ) : ∃ y ∈ Set.Icc (0 : ℝ) 1, g y = g x := by
  refine ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩
  have hx : x = Int.fract x + (⌊x⌋ : ℝ) * 1 := by rw [mul_one, Int.fract_add_floor]
  conv_rhs => rw [hx]
  exact (hg.int_mul ⌊x⌋ (Int.fract x)).symm

private lemma bddAbove_range_norm_iteratedDeriv (f : SmoothFun) (j : ℕ) :
    BddAbove (Set.range fun x : ℝ ↦ ‖iteratedDeriv j (fun t : ℝ ↦ f (t : UnitAddCircle)) x‖) := by
  have hcont : Continuous (fun x : ℝ ↦ ‖iteratedDeriv j (fun t : ℝ ↦ f (t : UnitAddCircle)) x‖) :=
    continuous_norm.comp (f.smooth'.continuous_iteratedDeriv j (by simp))
  obtain ⟨M, hM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.image hcont |>.bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hyIcc, hy_eq⟩ := exists_mem_Icc_periodic_eq (f.periodic_iteratedDeriv j) x
  have hle : ‖iteratedDeriv j (fun t : ℝ ↦ f (t : UnitAddCircle)) y‖ ≤ M := hM ⟨y, hyIcc, rfl⟩
  rwa [hy_eq] at hle

/-- The `j`-th uniform derivative seminorm on `SmoothFun`, given by
`sup_{x ∈ ℝ} ‖iteratedDeriv j (fun t ↦ f (t : UnitAddCircle)) x‖`. -/
noncomputable def derivSeminorm (j : ℕ) : Seminorm ℂ SmoothFun where
  toFun f := sSup (Set.range fun x : ℝ ↦ ‖iteratedDeriv j (fun t : ℝ ↦ f (t : UnitAddCircle)) x‖)
  map_zero' := by
    have h0 : (fun x : ℝ ↦ ‖iteratedDeriv j (fun t : ℝ ↦ (0 : SmoothFun) (t : UnitAddCircle)) x‖) =
        fun _ ↦ (0 : ℝ) := by ext x; simp [coe_zero]
    rw [h0, Set.range_const, csSup_singleton]
  add_le' f g := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩; dsimp only
    have hlift : (fun t : ℝ ↦ (f + g) (t : UnitAddCircle)) =
        (fun t : ℝ ↦ f (t : UnitAddCircle)) + (fun t : ℝ ↦ g (t : UnitAddCircle)) := rfl
    rw [hlift, iteratedDeriv_add (f.smooth'.contDiffAt.of_le (mod_cast le_top))
      (g.smooth'.contDiffAt.of_le (mod_cast le_top))]
    exact (norm_add_le _ _).trans <| add_le_add
      (le_csSup (bddAbove_range_norm_iteratedDeriv f j) ⟨x, rfl⟩)
      (le_csSup (bddAbove_range_norm_iteratedDeriv g j) ⟨x, rfl⟩)
  neg' f := by
    congr 1; ext r; simp only [Set.mem_range]
    have hlift : (fun t : ℝ ↦ (-f) (t : UnitAddCircle)) =
        -(fun t : ℝ ↦ f (t : UnitAddCircle)) := rfl
    constructor <;> rintro ⟨x, rfl⟩ <;> exact ⟨x, by rw [hlift, iteratedDeriv_neg, norm_neg]⟩
  smul' c f := by
    have hlift : (fun t : ℝ ↦ (c • f) (t : UnitAddCircle)) =
        c • (fun t : ℝ ↦ f (t : UnitAddCircle)) := rfl
    have hrange : (Set.range fun x : ℝ ↦ ‖iteratedDeriv j (fun t : ℝ ↦ (c • f) (t : UnitAddCircle))
        x‖) = (fun r : ℝ ↦ ‖c‖ * r) ''
        Set.range (fun x : ℝ ↦ ‖iteratedDeriv j (fun t : ℝ ↦ f (t : UnitAddCircle)) x‖) := by
      ext r; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
      constructor <;> rintro ⟨x, rfl⟩ <;>
        exact ⟨x, by rw [hlift, iteratedDeriv_const_smul_field, norm_smul]⟩
    rw [hrange]; exact Real.sSup_smul_of_nonneg (norm_nonneg c) _

theorem norm_iteratedDeriv_le_derivSeminorm (j : ℕ) (f : SmoothFun) (x : ℝ) :
    ‖iteratedDeriv j (fun t : ℝ ↦ f (t : UnitAddCircle)) x‖ ≤ derivSeminorm j f :=
  le_csSup (bddAbove_range_norm_iteratedDeriv f j) ⟨x, rfl⟩

theorem derivSeminorm_le_iff (j : ℕ) (f : SmoothFun) {M : ℝ} :
    derivSeminorm j f ≤ M ↔
      ∀ x : ℝ, ‖iteratedDeriv j (fun t : ℝ ↦ f (t : UnitAddCircle)) x‖ ≤ M :=
  ⟨fun h x ↦ (norm_iteratedDeriv_le_derivSeminorm j f x).trans h,
   fun h ↦ csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)⟩

theorem norm_apply_le_derivSeminorm_zero (f : SmoothFun) (z : UnitAddCircle) :
    ‖f z‖ ≤ derivSeminorm 0 f := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  simpa only [iteratedDeriv_zero] using norm_iteratedDeriv_le_derivSeminorm 0 f x

/-- The `C^k` seminorm on `SmoothFun`, given by `max_{0 ≤ j ≤ k} derivSeminorm j`. -/
noncomputable def ckSeminorm (k : ℕ) : Seminorm ℂ SmoothFun :=
  (Finset.range (k + 1)).sup derivSeminorm

/-- The `C^k` seminorm family on `SmoothFun` is monotone increasing in `k`. -/
theorem monotone_ckSeminorm : Monotone ckSeminorm := fun _ _ hkm ↦
  Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hkm 1))

theorem derivSeminorm_le_ckSeminorm {j k : ℕ} (hjk : j ≤ k) (f : SmoothFun) :
    derivSeminorm j f ≤ ckSeminorm k f :=
  (Finset.le_sup (f := derivSeminorm) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))) f

theorem ckSeminorm_le_iff (k : ℕ) (f : SmoothFun) {M : ℝ} (hM : 0 ≤ M) :
    ckSeminorm k f ≤ M ↔ ∀ j ≤ k, derivSeminorm j f ≤ M :=
  ⟨fun h _ hj ↦ (derivSeminorm_le_ckSeminorm hj f).trans h,
   fun h ↦ Seminorm.finset_sup_apply_le hM fun j hj ↦
     h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩

theorem norm_apply_le_ckSeminorm_zero (f : SmoothFun) (z : UnitAddCircle) :
    ‖f z‖ ≤ ckSeminorm 0 f :=
  (norm_apply_le_derivSeminorm_zero f z).trans (derivSeminorm_le_ckSeminorm le_rfl f)

/-- Uniform structure on `SmoothFun` generated by the smooth `C^k` seminorm family `ckSeminorm`. -/
noncomputable instance instUniformSpace : UniformSpace SmoothFun :=
  ⨅ k : ℕ, (ckSeminorm k).toSeminormedAddCommGroup.toUniformSpace

/-- `SmoothFun` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup SmoothFun :=
  isUniformAddGroup_iInf fun _ ↦ inferInstance

/-- The topology of `SmoothFun` is generated by the `C^k` seminorm family `ckSeminorm`. -/
theorem withSeminorms_ckSeminorm : WithSeminorms ckSeminorm :=
  (SeminormFamily.withSeminorms_iff_uniformSpace_eq_iInf ckSeminorm).mpr rfl

/-- Scalar multiplication by `ℂ` is continuous on `SmoothFun`. -/
instance instContinuousSMul : ContinuousSMul ℂ SmoothFun :=
  withSeminorms_ckSeminorm.continuousSMul

/-- Scalar multiplication by `ℝ` is continuous on `SmoothFun`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ SmoothFun :=
  IsScalarTower.continuousSMul ℂ

/-- `SmoothFun` is a locally convex space over `ℝ`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ SmoothFun :=
  withSeminorms_ckSeminorm.toLocallyConvexSpace

/-- `SmoothFun` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space SmoothFun := by
  have : T1Space SmoothFun := withSeminorms_ckSeminorm.T1_of_separating fun f hf ↦ by
    by_contra h; push Not at h
    refine hf (ext_of_forall fun z ↦ ?_)
    have h0 : ‖f z‖ ≤ 0 := (norm_apply_le_ckSeminorm_zero f z).trans (h 0).le
    exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
  infer_instance

end SeminormsAndTopology

/-! ### Exponential modes and continuous Fourier functionals -/

section ModesAndCoefficients

private lemma norm_two_pi_I_mul_int (m : ℤ) :
    ‖(2 * Real.pi * Complex.I * (m : ℂ))‖ = 2 * Real.pi * |(m : ℝ)| := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]

/-- The lift `x ↦ fourier m (x : UnitAddCircle)` to `ℝ` is `C^∞`. -/
theorem contDiff_fourier_lift (m : ℤ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ fourier (T := 1) m (x : UnitAddCircle)) := by
  have heq : (fun x : ℝ ↦ fourier (T := 1) m (x : UnitAddCircle)) =
      fun x : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * m) * (x : ℂ)) := by
    ext x; rw [fourier_coe_apply]; simp only [Complex.ofReal_one, div_one]
  rw [heq]; exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- The `m`-th Fourier exponential mode `e_m(x) = e^{2π i m x}` as an element of `SmoothFun`. -/
noncomputable def expMode (m : ℤ) : SmoothFun := ⟨fourier (T := 1) m, contDiff_fourier_lift m⟩

@[simp] theorem expMode_apply (m : ℤ) (x : UnitAddCircle) :
    expMode m x = fourier (T := 1) m x := rfl

theorem expMode_coe_apply (m : ℤ) (x : ℝ) :
    expMode m (x : UnitAddCircle) = Complex.exp (2 * Real.pi * Complex.I * m * x) := by
  rw [expMode_apply, fourier_coe_apply]; simp only [Complex.ofReal_one, div_one]

/-- Exact formula for the `j`-th derivative of the lift of `expMode m`. -/
theorem iteratedDeriv_expMode (j : ℕ) (m : ℤ) (x : ℝ) :
    iteratedDeriv j (fun t : ℝ ↦ expMode m (t : UnitAddCircle)) x =
      (2 * Real.pi * Complex.I * m) ^ j * expMode m (x : UnitAddCircle) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun t : ℝ ↦ expMode m (t : UnitAddCircle)) =
        fun t : ℝ ↦ (2 * Real.pi * Complex.I * m) ^ j * expMode m (t : UnitAddCircle) :=
      funext ih
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ ↦ expMode m (t : UnitAddCircle))
        ((2 * Real.pi * Complex.I * m) * expMode m (x : UnitAddCircle)) x := by
      simpa only [expMode_apply, Complex.ofReal_one, div_one] using
        hasDerivAt_fourier (1 : ℝ) m x
    rw [(hd.const_mul ((2 * Real.pi * Complex.I * m) ^ j)).deriv]; ring

/-- Exact `j`-th derivative seminorm of the Fourier mode `expMode m`:
`derivSeminorm j (expMode m) = (2 * π * |m|) ^ j`. -/
theorem derivSeminorm_expMode (j : ℕ) (m : ℤ) :
    derivSeminorm j (expMode m) = (2 * Real.pi * |(m : ℝ)|) ^ j := by
  have hnorm : ∀ x : ℝ, ‖iteratedDeriv j (fun t : ℝ ↦ expMode m (t : UnitAddCircle)) x‖ =
      (2 * Real.pi * |(m : ℝ)|) ^ j := fun x ↦ by
    rw [iteratedDeriv_expMode, norm_mul, norm_pow, expMode_apply, fourier_apply, Circle.norm_coe,
      mul_one, norm_two_pi_I_mul_int]
  change sSup (Set.range fun x : ℝ ↦
    ‖iteratedDeriv j (fun t : ℝ ↦ expMode m (t : UnitAddCircle)) x‖) = _
  simp_rw [hnorm]; rw [Set.range_const, csSup_singleton]

/-- Exact `C^k` seminorm of the constant mode `expMode 0`. -/
theorem ckSeminorm_expMode_zero (k : ℕ) : ckSeminorm k (expMode 0) = 1 :=
  le_antisymm
    ((ckSeminorm_le_iff k (expMode 0) zero_le_one).mpr fun j _ ↦ by
      rw [derivSeminorm_expMode]; cases j <;> simp)
    (by simpa only [derivSeminorm_expMode, pow_zero] using
      derivSeminorm_le_ckSeminorm (Nat.zero_le k) (expMode 0))

/-- Upper bound for `ckSeminorm k (expMode m)`. -/
theorem ckSeminorm_expMode_le (k : ℕ) (m : ℤ) :
    ckSeminorm k (expMode m) ≤ (1 + 2 * Real.pi * |(m : ℝ)|) ^ k :=
  (ckSeminorm_le_iff _ _ (by positivity)).mpr fun j hj ↦ by
    rw [derivSeminorm_expMode]
    exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) j).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hj)

private theorem norm_fourierCoeff_le_ckSeminorm_zero (m : ℤ) (f : SmoothFun) :
    ‖fourierCoeff (T := 1) (f : UnitAddCircle → ℂ) m‖ ≤ ckSeminorm 0 f := by
  rw [fourierCoeff]
  have hbound : ∀ t : UnitAddCircle, ‖fourier (T := 1) (-m) t • f t‖ ≤ ckSeminorm 0 f := fun t ↦ by
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    exact norm_apply_le_ckSeminorm_zero f t
  simpa using MeasureTheory.norm_integral_le_of_norm_le_const (μ := haarAddCircle (T := 1))
    (Filter.Eventually.of_forall hbound)

/-- The `m`-th Fourier coefficient functional `f ↦ fourierCoeff f m` as a continuous linear
functional in `StrongDual ℂ SmoothFun`. -/
noncomputable def fourierCoeffCLM (m : ℤ) : StrongDual ℂ SmoothFun :=
  let φ : SmoothFun →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ fourierCoeff (T := 1) (f : UnitAddCircle → ℂ) m
      map_add' := fun f g ↦ congrFun (fourierCoeff.add f.integrable g.integrable) m
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, smul_eq_mul]
        exact fourierCoeff.const_smul (T := 1) (f : UnitAddCircle → ℂ) c m }
  { __ := φ
    cont := withSeminorms_ckSeminorm.continuous_normedSpace_rng ℂ φ
      ⟨{0}, 1, fun f ↦ by
        simp only [Finset.sup_singleton, one_smul]
        exact norm_fourierCoeff_le_ckSeminorm_zero m f⟩ }

@[simp] theorem fourierCoeffCLM_apply (m : ℤ) (f : SmoothFun) :
    fourierCoeffCLM m f = fourierCoeff (T := 1) (f : UnitAddCircle → ℂ) m := rfl

theorem norm_fourierCoeffCLM_le (m : ℤ) (f : SmoothFun) :
    ‖fourierCoeffCLM m f‖ ≤ ckSeminorm 0 f := norm_fourierCoeff_le_ckSeminorm_zero m f

/-- Biorthogonality of the Fourier coefficient functionals and exponential modes. -/
theorem fourierCoeffCLM_expMode (m n : ℤ) :
    fourierCoeffCLM m (expMode n) = if m = n then 1 else 0 := by
  rw [fourierCoeffCLM_apply]; change fourierCoeff (T := 1) (fourier (T := 1) n) m = _
  rw [fourierCoeff_fourier]; simp [Pi.single_apply]

/-- Differentiation shifts a smooth function to another smooth function on `UnitAddCircle`. -/
noncomputable def derivFun (f : SmoothFun) : SmoothFun where
  toFun := Function.Periodic.lift (Function.Periodic.deriv (periodic_lift f))
  smooth' := by
    have hlift : (fun x : ℝ ↦
        Function.Periodic.lift (Function.Periodic.deriv (periodic_lift f)) (x : UnitAddCircle)) =
        deriv (fun x : ℝ ↦ f (x : UnitAddCircle)) :=
      funext fun x ↦ Function.Periodic.lift_coe (Function.Periodic.deriv (periodic_lift f)) x
    rw [hlift]; exact (contDiff_infty_iff_deriv.mp f.smooth').2

private theorem derivFun_coe_apply (f : SmoothFun) (x : ℝ) :
    derivFun f (x : UnitAddCircle) = deriv (fun t : ℝ ↦ f (t : UnitAddCircle)) x :=
  Function.Periodic.lift_coe (Function.Periodic.deriv (periodic_lift f)) x

private theorem iteratedDeriv_derivFun (f : SmoothFun) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun t : ℝ ↦ derivFun f (t : UnitAddCircle)) x =
      iteratedDeriv (j + 1) (fun t : ℝ ↦ f (t : UnitAddCircle)) x := by
  have hfun : (fun t : ℝ ↦ derivFun f (t : UnitAddCircle)) =
      deriv (fun t : ℝ ↦ f (t : UnitAddCircle)) := funext (derivFun_coe_apply f)
  rw [hfun, iteratedDeriv_succ']

private theorem fourierCoeffCLM_derivFun (f : SmoothFun) (m : ℤ) :
    fourierCoeffCLM m (derivFun f) = (2 * Real.pi * Complex.I * m) * fourierCoeffCLM m f := by
  have hcont_deriv : Continuous (deriv (fun x : ℝ ↦ f (x : UnitAddCircle))) :=
    (contDiff_infty_iff_deriv.mp f.smooth').2.continuous
  have hf_int : fourierCoeffCLM m f =
      ∫ x in (0 : ℝ)..1, fourier (T := 1) (-m) (x : UnitAddCircle) * f (x : UnitAddCircle) := by
    rw [fourierCoeffCLM_apply, fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [zero_add, one_div_one, one_smul, smul_eq_mul]
  have hdf_int : fourierCoeffCLM m (derivFun f) =
      ∫ x in (0 : ℝ)..1, fourier (T := 1) (-m) (x : UnitAddCircle) *
        deriv (fun t : ℝ ↦ f (t : UnitAddCircle)) x := by
    rw [fourierCoeffCLM_apply, fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [zero_add, one_div_one, one_smul, smul_eq_mul, derivFun_coe_apply]
  rw [hf_int, hdf_int]
  have hu : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ fourier (T := 1) (-m) (t : UnitAddCircle))
      ((-2 * Real.pi * Complex.I * m) * fourier (T := 1) (-m) (x : UnitAddCircle)) x := fun x ↦ by
    simpa only [Complex.ofReal_one, div_one] using hasDerivAt_fourier_neg (1 : ℝ) m x
  have hv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ f (t : UnitAddCircle))
      (deriv (fun t : ℝ ↦ f (t : UnitAddCircle)) x) x := fun x ↦
    (f.smooth'.differentiable (by simp) x).hasDerivAt
  have hu' : IntervalIntegrable
      (fun x : ℝ ↦ (-2 * Real.pi * Complex.I * m) * fourier (T := 1) (-m) (x : UnitAddCircle))
      volume 0 1 :=
    (continuous_const.mul ((fourier (T := 1) (-m)).continuous.comp
      (AddCircle.continuous_mk' 1))).intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ ↦ fourier (T := 1) (-m) (t : UnitAddCircle))
    (v := fun t : ℝ ↦ f (t : UnitAddCircle))
    (u' := fun t : ℝ ↦ (-2 * Real.pi * Complex.I * m) * fourier (T := 1) (-m) (t : UnitAddCircle))
    (v' := deriv (fun t : ℝ ↦ f (t : UnitAddCircle)))
    (fun x _ ↦ hu x) (fun x _ ↦ hv x) hu' (hcont_deriv.intervalIntegrable 0 1)
  have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by simp
  rw [hibp, h10, sub_self, zero_sub]
  have hmul_int : (∫ x in (0 : ℝ)..1,
      ((-2 * Real.pi * Complex.I * m) * fourier (T := 1) (-m) (x : UnitAddCircle)) *
        f (x : UnitAddCircle)) =
      (-2 * Real.pi * Complex.I * m) *
        ∫ x in (0 : ℝ)..1, fourier (T := 1) (-m) (x : UnitAddCircle) * f (x : UnitAddCircle) := by
    have heq : (fun x : ℝ ↦
        ((-2 * Real.pi * Complex.I * (m : ℂ)) * fourier (T := 1) (-m) (x : UnitAddCircle)) *
          f (x : UnitAddCircle)) =
        fun x : ℝ ↦ (-2 * Real.pi * Complex.I * (m : ℂ)) *
          (fourier (T := 1) (-m) (x : UnitAddCircle) * f (x : UnitAddCircle)) := by ext x; ring
    rw [heq]; exact intervalIntegral.integral_const_mul (-2 * Real.pi * Complex.I * (m : ℂ)) _
  rw [hmul_int]; ring

/-- **Rapid decay of Fourier coefficients**: for every `j : ℕ`, `f : SmoothFun`, and `m : ℤ`,
`(2 * π * |m|) ^ j * ‖fourierCoeffCLM m f‖ ≤ derivSeminorm j f`. -/
theorem pow_mul_norm_fourierCoeff_le (j : ℕ) (f : SmoothFun) (m : ℤ) :
    (2 * Real.pi * |(m : ℝ)|) ^ j * ‖fourierCoeffCLM m f‖ ≤ derivSeminorm j f := by
  induction j generalizing f with
  | zero =>
    rw [pow_zero, one_mul, fourierCoeffCLM_apply, fourierCoeff]
    have hbound : ∀ t : UnitAddCircle, ‖fourier (T := 1) (-m) t • f t‖ ≤ derivSeminorm 0 f :=
      fun t ↦ by
        rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
        exact norm_apply_le_derivSeminorm_zero f t
    simpa using MeasureTheory.norm_integral_le_of_norm_le_const (μ := haarAddCircle (T := 1))
      (Filter.Eventually.of_forall hbound)
  | succ j ih =>
    have hstep := ih (derivFun f)
    have hderiv_sem : derivSeminorm j (derivFun f) = derivSeminorm (j + 1) f :=
      le_antisymm
        ((derivSeminorm_le_iff _ _).mpr fun x ↦ by
          rw [iteratedDeriv_derivFun]; exact norm_iteratedDeriv_le_derivSeminorm (j + 1) f x)
        ((derivSeminorm_le_iff _ _).mpr fun x ↦ by
          rw [← iteratedDeriv_derivFun]; exact norm_iteratedDeriv_le_derivSeminorm j (derivFun f) x)
    rw [hderiv_sem, fourierCoeffCLM_derivFun, norm_mul, norm_two_pi_I_mul_int] at hstep
    calc (2 * Real.pi * |(m : ℝ)|) ^ (j + 1) * ‖fourierCoeffCLM m f‖
        = (2 * Real.pi * |(m : ℝ)|) ^ j * (2 * Real.pi * |(m : ℝ)| * ‖fourierCoeffCLM m f‖) := by
          ring
      _ ≤ derivSeminorm (j + 1) f := hstep

/-- Polynomial decay bound in terms of `(1 + |m|) ^ k` and `ckSeminorm k f`. -/
theorem one_add_abs_pow_mul_norm_fourierCoeff_le (k : ℕ) (f : SmoothFun) (m : ℤ) :
    (1 + |(m : ℝ)|) ^ k * ‖fourierCoeffCLM m f‖ ≤ 2 ^ (k + 1) * ckSeminorm k f := by
  have h0 : ‖fourierCoeffCLM m f‖ ≤ ckSeminorm k f :=
    (norm_fourierCoeffCLM_le m f).trans (monotone_ckSeminorm (Nat.zero_le k) f)
  have hk : |(m : ℝ)| ^ k * ‖fourierCoeffCLM m f‖ ≤ ckSeminorm k f := by
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    calc |(m : ℝ)| ^ k * ‖fourierCoeffCLM m f‖
        ≤ (2 * Real.pi * |(m : ℝ)|) ^ k * ‖fourierCoeffCLM m f‖ := by
          gcongr; nlinarith [abs_nonneg (m : ℝ)]
      _ ≤ derivSeminorm k f := pow_mul_norm_fourierCoeff_le k f m
      _ ≤ ckSeminorm k f := derivSeminorm_le_ckSeminorm le_rfl f
  have hpow : (1 + |(m : ℝ)|) ^ k ≤ 2 ^ k * (1 + |(m : ℝ)| ^ k) :=
    (add_pow_le zero_le_one (abs_nonneg _) k).trans <| by
      rw [one_pow]; gcongr; exacts [one_le_two, Nat.sub_le k 1]
  calc (1 + |(m : ℝ)|) ^ k * ‖fourierCoeffCLM m f‖
      ≤ 2 ^ k * (1 + |(m : ℝ)| ^ k) * ‖fourierCoeffCLM m f‖ := by gcongr
    _ = 2 ^ k * (‖fourierCoeffCLM m f‖ + |(m : ℝ)| ^ k * ‖fourierCoeffCLM m f‖) := by ring
    _ ≤ 2 ^ k * (ckSeminorm k f + ckSeminorm k f) := by gcongr
    _ = 2 ^ (k + 1) * ckSeminorm k f := by ring

end ModesAndCoefficients

/-! ### Topological isomorphism with the rapidly decreasing Köthe space $s(\mathbb{N})$ -/

section KoetheIsomorphism

private lemma intEquivNat_apply_natAbs (m : ℤ) :
    m.natAbs ≤ Equiv.intEquivNat m ∧ Equiv.intEquivNat m + 1 ≤ 2 * (1 + m.natAbs) := by
  cases m with
  | ofNat k =>
    have h : Equiv.intEquivNat (Int.ofNat k) = 2 * k := rfl
    rw [h]; simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]; omega
  | negSucc k =>
    have h : Equiv.intEquivNat (Int.negSucc k) = 2 * k + 1 := rfl
    rw [h]; simp only [Int.natAbs_negSucc]; omega

private lemma abs_intEquivNat_symm_le (n : ℕ) :
    |((Equiv.intEquivNat.symm n : ℤ) : ℝ)| ≤ n := by
  have hnat : (Equiv.intEquivNat.symm n).natAbs ≤ n := by
    have h := (intEquivNat_apply_natAbs (Equiv.intEquivNat.symm n)).1
    rwa [Equiv.apply_symm_apply] at h
  have hreal : ((Equiv.intEquivNat.symm n).natAbs : ℝ) ≤ n := by exact_mod_cast hnat
  rwa [Nat.cast_natAbs, Int.cast_abs] at hreal

private lemma nat_add_one_le_intEquivNat_symm (n : ℕ) :
    (n : ℝ) + 1 ≤ 2 * (1 + |((Equiv.intEquivNat.symm n : ℤ) : ℝ)|) := by
  have hnat : n + 1 ≤ 2 * (1 + (Equiv.intEquivNat.symm n).natAbs) := by
    have h := (intEquivNat_apply_natAbs (Equiv.intEquivNat.symm n)).2
    rwa [Equiv.apply_symm_apply] at h
  have hreal : ((n + 1 : ℕ) : ℝ) ≤ ((2 * (1 + (Equiv.intEquivNat.symm n).natAbs) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hreal; rwa [Nat.cast_natAbs, Int.cast_abs] at hreal

private lemma summable_inv_nat_add_one_sq : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
  have h1 := Real.summable_one_div_nat_pow.mpr (show 1 < 2 by norm_num)
  rw [← summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1] at h1
  simpa only [Nat.cast_add, Nat.cast_one] using h1

private lemma rapid_bound_of_ckSeminorm (k : ℕ) (f : SmoothFun) (n : ℕ) :
    rapidlyDecreasingMatrix n k * ‖fourierCoeffCLM (Equiv.intEquivNat.symm n) f‖ ≤
      (4 ^ (k + 2) * 2 * (1 / ((n : ℝ) + 1) ^ 2)) * ckSeminorm (k + 2) f := by
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  have hpow : ((n : ℝ) + 1) ^ (k + 2) ≤
      2 ^ (k + 2) * (1 + |((Equiv.intEquivNat.symm n : ℤ) : ℝ)|) ^ (k + 2) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (nat_add_one_le_intEquivNat_symm n) _
  have hdec := one_add_abs_pow_mul_norm_fourierCoeff_le (k + 2) f (Equiv.intEquivNat.symm n)
  have hmul : ((n : ℝ) + 1) ^ (k + 2) * ‖fourierCoeffCLM (Equiv.intEquivNat.symm n) f‖ ≤
      4 ^ (k + 2) * 2 * ckSeminorm (k + 2) f := by
    calc ((n : ℝ) + 1) ^ (k + 2) * ‖fourierCoeffCLM (Equiv.intEquivNat.symm n) f‖
        ≤ (2 ^ (k + 2) * (1 + |((Equiv.intEquivNat.symm n : ℤ) : ℝ)|) ^ (k + 2)) *
            ‖fourierCoeffCLM (Equiv.intEquivNat.symm n) f‖ := by gcongr
      _ = 2 ^ (k + 2) * ((1 + |((Equiv.intEquivNat.symm n : ℤ) : ℝ)|) ^ (k + 2) *
            ‖fourierCoeffCLM (Equiv.intEquivNat.symm n) f‖) := by ring
      _ ≤ 2 ^ (k + 2) * (2 ^ (k + 2 + 1) * ckSeminorm (k + 2) f) := by gcongr
      _ = 4 ^ (k + 2) * 2 * ckSeminorm (k + 2) f := by
          have h4 : (4 : ℝ) ^ (k + 2) = 2 ^ (k + 2) * 2 ^ (k + 2) := by rw [← mul_pow]; norm_num
          rw [h4, pow_succ]; ring
  rw [rapidlyDecreasingMatrix_apply]
  have hsplit : ((n : ℝ) + 1) ^ k = ((n : ℝ) + 1) ^ (k + 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
    rw [pow_add]; field_simp [hpos.ne']
  calc ((n : ℝ) + 1) ^ k * ‖fourierCoeffCLM (Equiv.intEquivNat.symm n) f‖
      = (((n : ℝ) + 1) ^ (k + 2) * ‖fourierCoeffCLM (Equiv.intEquivNat.symm n) f‖) *
          (1 / ((n : ℝ) + 1) ^ 2) := by rw [hsplit]; ring
    _ ≤ (4 ^ (k + 2) * 2 * ckSeminorm (k + 2) f) * (1 / ((n : ℝ) + 1) ^ 2) := by gcongr
    _ = (4 ^ (k + 2) * 2 * (1 / ((n : ℝ) + 1) ^ 2)) * ckSeminorm (k + 2) f := by ring

/-- Weighted Fourier coefficients of a smooth function lie in `ℓ¹(ℕ, ℂ)` for every polynomial
weight `(n + 1)^k`. -/
theorem memLp_one_rapid_of_smoothFun (f : SmoothFun) (k : ℕ) :
    Memℓp (fun n : ℕ ↦
      (rapidlyDecreasingMatrix n k : ℂ) * fourierCoeffCLM (Equiv.intEquivNat.symm n) f) 1 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one]
  refine (summable_inv_nat_add_one_sq.mul_left
    (4 ^ (k + 2) * 2 * ckSeminorm (k + 2) f)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (isPositiveKoetheMatrix_rapidlyDecreasingMatrix.pos n k)]
  linarith [rapid_bound_of_ckSeminorm k f n]

private lemma koetheSeminorm_toRapidSeq_le (k : ℕ) (f : SmoothFun)
    (x : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix)
    (hx : ∀ n : ℕ, x n = fourierCoeffCLM (Equiv.intEquivNat.symm n) f) :
    KoetheSpace.seminorm ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix k x ≤
      (4 ^ (k + 2) * 2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) * ckSeminorm (k + 2) f := by
  let y : lp (fun _ : ℕ ↦ ℂ) 1 :=
    KoetheSpace.weightMapLM ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix k x
  change ‖y‖ ≤ _
  have hsum_y : HasSum (fun n : ℕ ↦ ‖y n‖) ‖y‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      lp.hasSum_norm (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) y
  have hrhs_sum : Summable (fun n : ℕ ↦
      (4 ^ (k + 2) * 2 * (1 / ((n : ℝ) + 1) ^ 2)) * ckSeminorm (k + 2) f) :=
    (summable_inv_nat_add_one_sq.mul_left (4 ^ (k + 2) * 2)).mul_right _
  have hle : ∑' n : ℕ, ‖y n‖ ≤
      ∑' n : ℕ, (4 ^ (k + 2) * 2 * (1 / ((n : ℝ) + 1) ^ 2)) * ckSeminorm (k + 2) f := by
    refine hsum_y.summable.tsum_le_tsum (fun n ↦ ?_) hrhs_sum
    have hcoord : y n = (rapidlyDecreasingMatrix n k : ℂ) *
        fourierCoeffCLM (Equiv.intEquivNat.symm n) f :=
      (KoetheSpace.weightMapLM_apply_coord ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
        rapidlyDecreasingMatrix k x n).trans
        (congrArg ((rapidlyDecreasingMatrix n k : ℂ) * ·) (hx n))
    rw [hcoord, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (isPositiveKoetheMatrix_rapidlyDecreasingMatrix.pos n k)]
    exact rapid_bound_of_ckSeminorm k f n
  rw [← hsum_y.tsum_eq]; exact hle.trans_eq (by rw [tsum_mul_right, tsum_mul_left])

private lemma norm_rapidSeq_mul_pow_le
    (c : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) (j n : ℕ) :
    ‖c n‖ * (2 * Real.pi * |((Equiv.intEquivNat.symm n : ℤ) : ℝ)|) ^ j ≤
      (2 * Real.pi) ^ j *
        ‖KoetheSpace.weightMap ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix j c n‖ := by
  have hcoord : KoetheSpace.weightMap ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix j c n =
      (rapidlyDecreasingMatrix n j : ℂ) * c n :=
    KoetheSpace.weightMap_apply_coord ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix j c n
  rw [hcoord, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (isPositiveKoetheMatrix_rapidlyDecreasingMatrix.pos n j),
    rapidlyDecreasingMatrix_apply, mul_pow]
  have habs : |((Equiv.intEquivNat.symm n : ℤ) : ℝ)| ≤ (n : ℝ) + 1 :=
    (abs_intEquivNat_symm_le n).trans (le_add_of_nonneg_right zero_le_one)
  have hpow : |((Equiv.intEquivNat.symm n : ℤ) : ℝ)| ^ j ≤ ((n : ℝ) + 1) ^ j :=
    pow_le_pow_left₀ (abs_nonneg _) habs j
  calc ‖c n‖ * ((2 * Real.pi) ^ j * |((Equiv.intEquivNat.symm n : ℤ) : ℝ)| ^ j)
      = (2 * Real.pi) ^ j * (|((Equiv.intEquivNat.symm n : ℤ) : ℝ)| ^ j * ‖c n‖) := by ring
    _ ≤ (2 * Real.pi) ^ j * (((n : ℝ) + 1) ^ j * ‖c n‖) := by gcongr

private lemma summable_norm_rapidSeq_mul_pow
    (c : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) (j : ℕ) :
    Summable (fun n : ℕ ↦ ‖c n‖ * (2 * Real.pi * |((Equiv.intEquivNat.symm n : ℤ) : ℝ)|) ^ j) := by
  let y := KoetheSpace.weightMap ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix j c
  have hsum_y : Summable (fun n : ℕ ↦ ‖y n‖) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      (lp.hasSum_norm (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) y).summable
  exact (hsum_y.mul_left ((2 * Real.pi) ^ j)).of_nonneg_of_le (fun _ ↦ by positivity)
    (norm_rapidSeq_mul_pow_le c j)

private lemma summable_norm_rapidSeq
    (c : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) :
    Summable (fun n : ℕ ↦ ‖c n‖) := by
  simpa only [pow_zero, mul_one] using summable_norm_rapidSeq_mul_pow c 0

private lemma norm_iteratedFDeriv_smul_fourier (a : ℂ) (m : ℤ) (k : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (fun t : ℝ ↦ a • fourier (T := 1) m (t : UnitAddCircle)) x‖ =
      ‖a‖ * (2 * Real.pi * |(m : ℝ)|) ^ k := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_fun_const_smul_field, norm_smul]
  have heq : iteratedDeriv k (fun t : ℝ ↦ fourier (T := 1) m (t : UnitAddCircle)) x =
      (2 * Real.pi * Complex.I * m) ^ k * fourier (T := 1) m (x : UnitAddCircle) :=
    iteratedDeriv_expMode k m x
  rw [heq, norm_mul, norm_pow, fourier_apply, Circle.norm_coe, mul_one, norm_two_pi_I_mul_int]

/-- A Fourier series with coefficients in the rapidly decreasing Köthe space `s(ℕ)` defines a
`C^∞` function on `ℝ`. -/
theorem contDiff_ofRapidSeq
    (c : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ ∑' n : ℕ, c n • fourier (T := 1) (Equiv.intEquivNat.symm n)
      (x : UnitAddCircle)) :=
  contDiff_tsum (N := (⊤ : ℕ∞))
    (f := fun (n : ℕ) (x : ℝ) ↦ c n • fourier (T := 1) (Equiv.intEquivNat.symm n)
      (x : UnitAddCircle))
    (v := fun k n ↦ ‖c n‖ * (2 * Real.pi * |((Equiv.intEquivNat.symm n : ℤ) : ℝ)|) ^ k)
    (fun n ↦ (contDiff_fourier_lift (Equiv.intEquivNat.symm n)).const_smul (c n))
    (fun k _ ↦ summable_norm_rapidSeq_mul_pow c k)
    (fun k n x _ ↦ (norm_iteratedFDeriv_smul_fourier (c n) (Equiv.intEquivNat.symm n) k x).le)

private lemma derivSeminorm_ofRapidSeq_le (j : ℕ)
    (c : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) (g : SmoothFun)
    (hg : ∀ z : UnitAddCircle,
      g z = ∑' n : ℕ, c n • fourier (T := 1) (Equiv.intEquivNat.symm n) z) :
    derivSeminorm j g ≤
      (2 * Real.pi) ^ j *
        KoetheSpace.seminorm ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix j c := by
  let y : lp (fun _ : ℕ ↦ ℂ) 1 :=
    KoetheSpace.weightMap ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix j c
  have hsum_y : HasSum (fun n : ℕ ↦ ‖y n‖) ‖y‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      lp.hasSum_norm (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) y
  rw [derivSeminorm_le_iff]; intro x
  have hlift : (fun t : ℝ ↦ g (t : UnitAddCircle)) =
      fun t : ℝ ↦ ∑' n : ℕ, c n • fourier (T := 1) (Equiv.intEquivNat.symm n)
        (t : UnitAddCircle) := funext fun t ↦ hg (t : UnitAddCircle)
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, hlift]
  rw [iteratedFDeriv_tsum_apply (𝕜 := ℝ) (N := (⊤ : ℕ∞))
    (f := fun (n : ℕ) (t : ℝ) ↦ c n • fourier (T := 1) (Equiv.intEquivNat.symm n)
      (t : UnitAddCircle))
    (v := fun k n ↦ ‖c n‖ * (2 * Real.pi * |((Equiv.intEquivNat.symm n : ℤ) : ℝ)|) ^ k)
    (fun n ↦ (contDiff_fourier_lift (Equiv.intEquivNat.symm n)).const_smul (c n))
    (fun k _ ↦ summable_norm_rapidSeq_mul_pow c k)
    (fun k n t _ ↦ (norm_iteratedFDeriv_smul_fourier (c n) (Equiv.intEquivNat.symm n) k t).le)
    (k := j) le_top x]
  refine tsum_of_norm_bounded (hsum_y.mul_left ((2 * Real.pi) ^ j)) fun n ↦ ?_
  rw [norm_iteratedFDeriv_smul_fourier]
  exact norm_rapidSeq_mul_pow_le c j n

private lemma ckSeminorm_ofRapidSeq_le (k : ℕ)
    (c : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) (g : SmoothFun)
    (hg : ∀ z : UnitAddCircle,
      g z = ∑' n : ℕ, c n • fourier (T := 1) (Equiv.intEquivNat.symm n) z) :
    ckSeminorm k g ≤
      (2 * Real.pi) ^ k *
        KoetheSpace.seminorm ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix k c := by
  rw [ckSeminorm_le_iff _ _ (by positivity)]; intro j hj
  refine (derivSeminorm_ofRapidSeq_le j c g hg).trans ?_
  refine mul_le_mul (pow_le_pow_right₀ (by linarith [Real.two_le_pi]) hj)
    (KoetheSpace.monotone_seminorm ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
      isKoetheMatrix_rapidlyDecreasingMatrix hj c)
    (apply_nonneg _ _) (by positivity)

/-- Topological linear isomorphism `C^∞(𝕋) ≃L[ℂ] s(ℕ)` sending a smooth function `f` on
`UnitAddCircle` to its Fourier coefficient sequence indexed by `Equiv.intEquivNat.symm : ℕ ≃ ℤ`. -/
noncomputable def fourierCoeffEquiv :
    SmoothFun ≃L[ℂ] KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix :=
  let toLM : SmoothFun →ₗ[ℂ] KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix :=
    { toFun := fun f ↦
        { toFun := fun n ↦ fourierCoeffCLM (Equiv.intEquivNat.symm n) f
          mem' := fun k ↦ ⟨⟨_, memLp_one_rapid_of_smoothFun f k⟩, fun _ ↦ rfl⟩ }
      map_add' := fun f g ↦ KoetheSpace.ext_of_forall fun n ↦
        (fourierCoeffCLM (Equiv.intEquivNat.symm n)).map_add f g
      map_smul' := fun c f ↦ KoetheSpace.ext_of_forall fun n ↦
        (fourierCoeffCLM (Equiv.intEquivNat.symm n)).map_smul c f }
  let ofLM : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix →ₗ[ℂ] SmoothFun :=
    { toFun := fun c ↦
        ⟨fun z ↦ ∑' n : ℕ, c n • fourier (T := 1) (Equiv.intEquivNat.symm n) z,
          contDiff_ofRapidSeq c⟩
      map_add' := fun c d ↦ ext_of_forall fun z ↦ by
        have hc : Summable (fun n : ℕ ↦ c n • fourier (T := 1) (Equiv.intEquivNat.symm n) z) :=
          Summable.of_norm <| by
            simpa only [norm_smul, fourier_apply, Circle.norm_coe, mul_one] using
              summable_norm_rapidSeq c
        have hd : Summable (fun n : ℕ ↦ d n • fourier (T := 1) (Equiv.intEquivNat.symm n) z) :=
          Summable.of_norm <| by
            simpa only [norm_smul, fourier_apply, Circle.norm_coe, mul_one] using
              summable_norm_rapidSeq d
        change (∑' n : ℕ, (c + d) n • fourier (T := 1) (Equiv.intEquivNat.symm n) z) =
          (∑' n : ℕ, c n • fourier (T := 1) (Equiv.intEquivNat.symm n) z) +
          (∑' n : ℕ, d n • fourier (T := 1) (Equiv.intEquivNat.symm n) z)
        simp_rw [KoetheSpace.coe_add, add_smul]; exact hc.tsum_add hd
      map_smul' := fun a c ↦ ext_of_forall fun z ↦ by
        change (∑' n : ℕ, (a • c) n • fourier (T := 1) (Equiv.intEquivNat.symm n) z) =
          a • ∑' n : ℕ, c n • fourier (T := 1) (Equiv.intEquivNat.symm n) z
        simp_rw [KoetheSpace.coe_smul, smul_assoc]; exact tsum_const_smul'' a }
  let fwd : SmoothFun →L[ℂ] KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix :=
    { __ := toLM
      cont := withSeminorms_ckSeminorm.continuous_of_isBounded
        (KoetheSpace.withSeminorms ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) toLM fun k ↦
          let C : ℝ≥0 := ⟨4 ^ (k + 2) * 2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2,
            mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)⟩
          ⟨{k + 2}, C, fun f ↦ by
            simp only [Finset.sup_singleton, smul_apply, NNReal.smul_def, smul_eq_mul]
            exact koetheSeminorm_toRapidSeq_le k f (toLM f) (fun _ ↦ rfl)⟩ }
  let inv : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix →L[ℂ] SmoothFun :=
    { __ := ofLM
      cont := (KoetheSpace.withSeminorms ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
        rapidlyDecreasingMatrix).continuous_of_isBounded withSeminorms_ckSeminorm ofLM fun k ↦
          let C : ℝ≥0 := ⟨(2 * Real.pi) ^ k, by positivity⟩
          ⟨{k}, C, fun c ↦ by
            simp only [Finset.sup_singleton, smul_apply, NNReal.smul_def, smul_eq_mul]
            exact ckSeminorm_ofRapidSeq_le k c (ofLM c) (fun _ ↦ rfl)⟩ }
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun f ↦ by
      have hsum_int : Summable (fourierCoeff (T := 1) (f.toContinuousMap : UnitAddCircle → ℂ)) :=
        Summable.of_norm <| (Equiv.intEquivNat.symm.summable_iff (f := fun m : ℤ ↦
          ‖fourierCoeff (T := 1) (f.toContinuousMap : UnitAddCircle → ℂ) m‖)).mp
          (summable_norm_rapidSeq (toLM f))
      refine ext_of_forall fun z ↦ ?_
      exact ((Equiv.intEquivNat.symm.hasSum_iff).mpr
        (has_pointwise_sum_fourier_series_of_summable hsum_int z)).tsum_eq)
    (fun c ↦ KoetheSpace.ext_of_forall fun n ↦ by
      let d : ℤ → ℂ := fun m ↦ c (Equiv.intEquivNat m)
      have hd_norm : Summable (fun m : ℤ ↦ ‖d m‖) :=
        (Equiv.intEquivNat.summable_iff).mpr (summable_norm_rapidSeq c)
      have hfun : (ofLM c : UnitAddCircle → ℂ) =
          fun z ↦ ∑' m : ℤ, fourier (T := 1) m z • d m := by
        ext z
        change (∑' k : ℕ, c k • fourier (T := 1) (Equiv.intEquivNat.symm k) z) = _
        rw [← Equiv.tsum_eq Equiv.intEquivNat.symm (fun m : ℤ ↦ fourier (T := 1) m z • d m)]
        exact tsum_congr fun k ↦ by simp only [d, Equiv.apply_symm_apply, smul_eq_mul, mul_comm]
      change fourierCoeff (T := 1) (ofLM c : UnitAddCircle → ℂ) (Equiv.intEquivNat.symm n) = c n
      rw [hfun, fourierCoeff_tsum_fourier_smul hd_norm]; simp only [d, Equiv.apply_symm_apply])

@[simp] theorem fourierCoeffEquiv_apply (f : SmoothFun) (n : ℕ) :
    fourierCoeffEquiv f n = fourierCoeffCLM (Equiv.intEquivNat.symm n) f := rfl

@[simp] theorem fourierCoeffEquiv_symm_apply
    (c : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) (z : UnitAddCircle) :
    fourierCoeffEquiv.symm c z =
      ∑' n : ℕ, c n • fourier (T := 1) (Equiv.intEquivNat.symm n) z := rfl

/-- `SmoothFun` is complete in its smooth Fréchet uniformity. -/
instance instCompleteSpace : CompleteSpace SmoothFun := by
  have hcomplete :
      CompleteSpace (KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) :=
    KoetheSpace.completeSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) isKoetheMatrix_rapidlyDecreasingMatrix
  let e : SmoothFun ≃ᵤ KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix :=
    { toEquiv := fourierCoeffEquiv.toEquiv
      uniformContinuous_toFun := uniformContinuous_of_continuousAt_zero
        fourierCoeffEquiv.toAddMonoidHom fourierCoeffEquiv.continuous.continuousAt
      uniformContinuous_invFun := uniformContinuous_of_continuousAt_zero
        fourierCoeffEquiv.symm.toAddMonoidHom fourierCoeffEquiv.symm.continuous.continuousAt }
  exact e.completeSpace_iff.mpr hcomplete

/-- `SmoothFun` is a Fréchet space over `ℂ`. -/
theorem isFrechetSpace : IsFrechetSpace ℂ SmoothFun :=
  IsFrechetSpace.of_withSeminorms withSeminorms_ckSeminorm

/-- `SmoothFun` is a nuclear locally convex space over `ℂ`. -/
theorem isNuclearSpace : IsNuclearSpace ℂ SmoothFun :=
  have : IsNuclearSpace ℂ (KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix) :=
    (KoetheSpace.isNuclearSpace_rapidlyDecreasing ℂ (lp (fun _ : ℕ ↦ ℂ) 1)).2.1
  IsNuclearSpace.of_continuousLinearEquiv fourierCoeffEquiv

end KoetheIsomorphism

/-! ### Absolute unconditional Fourier expansion in $C^\infty(\mathbb{T})$ -/

section FourierExpansion

/-- For every `k : ℕ` and `f : SmoothFun`, the weighted series
`∑ m : ℤ, ‖fourierCoeffCLM m f‖ * ckSeminorm k (expMode m)` converges absolutely. -/
theorem summable_norm_fourierCoeff_mul_ckSeminorm (k : ℕ) (f : SmoothFun) :
    Summable (fun m : ℤ ↦ ‖fourierCoeffCLM m f‖ * ckSeminorm k (expMode m)) := by
  rw [← Equiv.intEquivNat.symm.summable_iff]
  have hdom : Summable (fun n : ℕ ↦
      2 ^ k * ‖fourierCoeffCLM (Equiv.intEquivNat.symm n) f‖ +
        2 ^ k * (‖fourierCoeffCLM (Equiv.intEquivNat.symm n) f‖ *
          (2 * Real.pi * |((Equiv.intEquivNat.symm n : ℤ) : ℝ)|) ^ k)) :=
    ((summable_norm_rapidSeq (fourierCoeffEquiv f)).mul_left (2 ^ k)).add
      ((summable_norm_rapidSeq_mul_pow (fourierCoeffEquiv f) k).mul_left (2 ^ k))
  refine hdom.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg _ _)) fun n ↦ ?_
  have hck := ckSeminorm_expMode_le k (Equiv.intEquivNat.symm n)
  have hpow : (1 + 2 * Real.pi * |((Equiv.intEquivNat.symm n : ℤ) : ℝ)|) ^ k ≤
      2 ^ k * (1 + (2 * Real.pi * |((Equiv.intEquivNat.symm n : ℤ) : ℝ)|) ^ k) :=
    (add_pow_le zero_le_one (by positivity) k).trans <| by
      rw [one_pow]; gcongr; exacts [one_le_two, Nat.sub_le k 1]
  calc ‖fourierCoeffCLM (Equiv.intEquivNat.symm n) f‖ *
          ckSeminorm k (expMode (Equiv.intEquivNat.symm n))
      ≤ ‖fourierCoeffCLM (Equiv.intEquivNat.symm n) f‖ *
          (1 + 2 * Real.pi * |((Equiv.intEquivNat.symm n : ℤ) : ℝ)|) ^ k := by gcongr
    _ ≤ ‖fourierCoeffCLM (Equiv.intEquivNat.symm n) f‖ *
          (2 ^ k * (1 + (2 * Real.pi * |((Equiv.intEquivNat.symm n : ℤ) : ℝ)|) ^ k)) := by gcongr
    _ = 2 ^ k * ‖fourierCoeffCLM (Equiv.intEquivNat.symm n) f‖ +
          2 ^ k * (‖fourierCoeffCLM (Equiv.intEquivNat.symm n) f‖ *
            (2 * Real.pi * |((Equiv.intEquivNat.symm n : ℤ) : ℝ)|) ^ k) := by ring

/-- For every continuous seminorm `p` on `SmoothFun` and every `f : SmoothFun`,
`∑ m : ℤ, ‖fourierCoeffCLM m f‖ * p (expMode m)` converges absolutely. -/
theorem summable_norm_fourierCoeff_mul_seminorm {p : Seminorm ℂ SmoothFun} (hp : Continuous p)
    (f : SmoothFun) :
    Summable (fun m : ℤ ↦ ‖fourierCoeffCLM m f‖ * p (expMode m)) := by
  obtain ⟨s, C, -, hp_le⟩ := Seminorm.bound_of_continuous withSeminorms_ckSeminorm p hp
  let k : ℕ := s.sup id
  have hpk : ∀ g : SmoothFun, p g ≤ (C : ℝ) * ckSeminorm k g := fun g ↦
    (hp_le g).trans <| mul_le_mul_of_nonneg_left
      (Finset.sup_le (fun j hj ↦ monotone_ckSeminorm (Finset.le_sup (f := id) hj)) g) C.coe_nonneg
  refine ((summable_norm_fourierCoeff_mul_ckSeminorm k f).mul_left (C : ℝ)).of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg _ _)) fun m ↦ ?_
  calc ‖fourierCoeffCLM m f‖ * p (expMode m)
      ≤ ‖fourierCoeffCLM m f‖ * ((C : ℝ) * ckSeminorm k (expMode m)) :=
        mul_le_mul_of_nonneg_left (hpk (expMode m)) (norm_nonneg _)
    _ = (C : ℝ) * (‖fourierCoeffCLM m f‖ * ckSeminorm k (expMode m)) := by ring

/-- Every smooth function `f : SmoothFun` equals the unconditional sum of its Fourier series
`∑ m : ℤ, fourierCoeffCLM m f • expMode m` in the smooth Fréchet topology of `SmoothFun`. -/
theorem hasSum_fourierSeries (f : SmoothFun) :
    HasSum (fun m : ℤ ↦ fourierCoeffCLM m f • expMode m) f := by
  have hnat : HasSum (fun n : ℕ ↦
      fourierCoeffCLM (Equiv.intEquivNat.symm n) f • expMode (Equiv.intEquivNat.symm n)) f := by
    let c : KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix := fourierCoeffEquiv f
    have hkoethe : HasSum (fun n : ℕ ↦ c n •
        KoetheSpace.single ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix n) c := by
      rw [HasSum, (KoetheSpace.withSeminorms ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
        rapidlyDecreasingMatrix).tendsto_nhds _ c]
      intro k ε hε
      let y : lp (fun _ : ℕ ↦ ℂ) 1 :=
        KoetheSpace.weightMap ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix k c
      have hconv : Tendsto (fun s : Finset ℕ ↦
          ‖∑ n ∈ s, lp.single (E := fun _ : ℕ ↦ ℂ) 1 n (y n) - y‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp (lp.hasSum_single (by simp) y)
      refine (hconv.eventually (Iio_mem_nhds hε)).mono fun s hs ↦ ?_
      have heq : ‖∑ n ∈ s, lp.single (E := fun _ : ℕ ↦ ℂ) 1 n (y n) - y‖ =
          KoetheSpace.seminorm ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix k
            ((∑ n ∈ s, c n • KoetheSpace.single ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
              rapidlyDecreasingMatrix n) - c) := by
        change ‖∑ n ∈ s, lp.single (E := fun _ : ℕ ↦ ℂ) 1 n (y n) - y‖ =
          ‖KoetheSpace.weightMap ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix k
            ((∑ n ∈ s, c n • KoetheSpace.single ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
              rapidlyDecreasingMatrix n) - c)‖
        congr 1; rw [map_sub, map_sum]; congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [map_smul, KoetheSpace.weightMap_single]
        have hsingle :
            IsSolidBanachSequenceSpace.single ℂ (lp (fun _ : ℕ ↦ ℂ) 1) n =
              lp.single (E := fun _ : ℕ ↦ ℂ) 1 n (1 : ℂ) :=
          IsSolidBanachSequenceSpace.ext (𝕜 := ℂ) _ _ fun m ↦ by
            by_cases hm : m = n
            · subst hm; rw [IsSolidBanachSequenceSpace.single_apply_self]
              exact (lp.single_apply_self (E := fun _ : ℕ ↦ ℂ) 1 m (1 : ℂ)).symm
            · rw [IsSolidBanachSequenceSpace.single_apply_ne hm]
              exact (lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 1 n (1 : ℂ) hm).symm
        rw [hsingle]; refine lp.ext (funext fun m ↦ ?_)
        have hy : y n = (rapidlyDecreasingMatrix n k : ℂ) * c n :=
          KoetheSpace.weightMap_apply_coord ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
            rapidlyDecreasingMatrix k c n
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single, Pi.single_apply]
        split_ifs <;> simp [hy, mul_comm]
      rwa [← heq]
    have hmap := fourierCoeffEquiv.symm.continuous.continuousAt.tendsto.comp hkoethe
    have hsymm_single : ∀ n : ℕ,
        fourierCoeffEquiv.symm (KoetheSpace.single ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
          rapidlyDecreasingMatrix n) = expMode (Equiv.intEquivNat.symm n) := fun n ↦ by
      refine ext_of_forall fun z ↦ ?_
      rw [fourierCoeffEquiv_symm_apply, expMode_apply]
      have hterm : (fun k : ℕ ↦ KoetheSpace.single ℂ (lp (fun _ : ℕ ↦ ℂ) 1)
          rapidlyDecreasingMatrix n k • fourier (T := 1) (Equiv.intEquivNat.symm k) z) =
          fun k : ℕ ↦ if k = n then fourier (T := 1) (Equiv.intEquivNat.symm n) z else 0 := by
        ext k
        classical
        rw [KoetheSpace.single_apply]
        split_ifs with hk
        · subst hk; simp
        · simp
      rw [hterm, tsum_ite_eq]
    rw [fourierCoeffEquiv.symm_apply_apply f] at hmap
    refine hmap.congr fun s ↦ ?_
    simp only [Function.comp_apply, map_sum, map_smul, hsymm_single, c, fourierCoeffEquiv_apply]
  exact (Equiv.intEquivNat.symm.hasSum_iff).mp hnat

end FourierExpansion

/-! ### Dense continuous embedding $C^\infty(\mathbb{T}) \hookrightarrow L^2(\mathbb{T})$ -/

section L2Embedding

/-- Canonical continuous inclusion `C^∞(𝕋) →L[ℂ] C(𝕋, ℂ)` with respect to the uniform norm. -/
noncomputable def toContinuousMapCLM : SmoothFun →L[ℂ] C(UnitAddCircle, ℂ) :=
  let φ : SmoothFun →ₗ[ℂ] C(UnitAddCircle, ℂ) :=
    { toFun := toContinuousMap, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { __ := φ
    cont := withSeminorms_ckSeminorm.continuous_normedSpace_rng C(UnitAddCircle, ℂ) φ
      ⟨{0}, 1, fun f ↦ by
        simp only [Finset.sup_singleton, one_smul]
        change ‖f.toContinuousMap‖ ≤ ckSeminorm 0 f
        exact (ContinuousMap.norm_le _ (apply_nonneg _ _)).mpr (norm_apply_le_ckSeminorm_zero f)⟩ }

/-- Canonical continuous linear embedding `C^∞(𝕋) →L[ℂ] L²(𝕋)` with respect to the normalized
volume-1 Haar measure `haarAddCircle (T := 1)`. -/
noncomputable def toL2CLM : SmoothFun →L[ℂ] MeasureTheory.Lp ℂ 2 (haarAddCircle (T := 1)) :=
  (ContinuousMap.toLp (E := ℂ) 2 (haarAddCircle (T := 1)) ℂ).comp toContinuousMapCLM

/-- `toL2CLM` sends the `m`-th exponential mode `expMode m` to the `m`-th element of the
orthonormal Fourier basis `fourierBasis (T := 1) m` of `L²(𝕋)`. -/
theorem toL2CLM_expMode (m : ℤ) : toL2CLM (expMode m) = fourierBasis (T := 1) m := by
  rw [coe_fourierBasis]
  have hcm : (expMode m).toContinuousMap = fourier (T := 1) m := by ext z; rfl
  change ContinuousMap.toLp (E := ℂ) 2 (haarAddCircle (T := 1)) ℂ (expMode m).toContinuousMap =
    fourierLp (T := 1) 2 m
  rw [hcm]

/-- The embedding `toL2CLM : C^∞(𝕋) →L[ℂ] L²(𝕋)` is injective. -/
theorem injective_toL2CLM : Function.Injective toL2CLM := fun _ _ hfg ↦
  ext_of_forall fun z ↦ DFunLike.congr_fun
    (ContinuousMap.toLp_injective (haarAddCircle (T := 1)) (p := 2) (𝕜 := ℂ) hfg) z

/-- The image of `C^∞(𝕋)` under `toL2CLM` is dense in `L²(𝕋)`. -/
theorem denseRange_toL2CLM : DenseRange toL2CLM := by
  have hspan_le : Submodule.span ℂ (Set.range (fourierLp (T := 1) 2)) ≤
      LinearMap.range toL2CLM.toLinearMap := Submodule.span_le.mpr <| by
    rintro _ ⟨m, rfl⟩
    refine ⟨expMode m, ?_⟩
    change toL2CLM (expMode m) = fourierLp (T := 1) 2 m
    simpa only [coe_fourierBasis] using toL2CLM_expMode m
  have hcl : (LinearMap.range toL2CLM.toLinearMap).topologicalClosure = ⊤ :=
    top_unique <| (span_fourierLp_closure_eq_top (T := 1) (p := 2) (by simp)).symm.le.trans
      (Submodule.topologicalClosure_mono hspan_le)
  intro x; rw [show x ∈ closure (Set.range toL2CLM) ↔
    x ∈ (LinearMap.range toL2CLM.toLinearMap).topologicalClosure from Iff.rfl, hcl]; trivial

end L2Embedding

/-! ### Non-vacuity witness -/

/-- `SmoothFun` is nontrivial, witnessed by the constant mode `expMode 0 ≠ 0`. -/
instance instNontrivial : Nontrivial SmoothFun :=
  ⟨⟨expMode 0, 0, fun h ↦ by
    have h0 := congrArg (fun f : SmoothFun ↦ f 0) h; simp [expMode_apply] at h0⟩⟩

end SmoothFun

end UnitAddCircle
