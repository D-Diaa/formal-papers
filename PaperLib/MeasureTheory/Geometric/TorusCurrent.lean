module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Fourier.Torus.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Torus
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Smooth Currents on the Unit Torus

Smooth real `k`-currents on the unit `n`-torus `UnitAddTorus (Fin n) = (ℝ / ℤ)^n` built on
`TauCeti.SmoothForm` and the derivative seminorm predicate `TauCeti.UnitAddTorus.DerivBound`.

## Main declarations

- `MeasureTheory.TorusCurrent`
- `MeasureTheory.TorusCurrent.torusModel`, `MeasureTheory.TorusCurrent.TorusForm`
- `MeasureTheory.TorusCurrent.formComponent`, `MeasureTheory.TorusCurrent.formComponentℂ`,
  `MeasureTheory.TorusCurrent.formComponentℂ_mem_smoothFunctions`,
  `MeasureTheory.TorusCurrent.FormDerivBound`, `MeasureTheory.TorusCurrent.exists_formDerivBound`
- `MeasureTheory.TorusCurrent.ofSmoothFn`, `MeasureTheory.TorusCurrent.coordForm`,
  `MeasureTheory.TorusCurrent.basisForm`, `MeasureTheory.TorusCurrent.topCoordForm`,
  `MeasureTheory.TorusCurrent.smulForm`
- `MeasureTheory.TorusCurrent.extDeriv`, `MeasureTheory.TorusCurrent.extDeriv_extDeriv`
- `MeasureTheory.TorusCurrent.topComponent`, `MeasureTheory.TorusCurrent.torusIntegral`,
  `MeasureTheory.TorusCurrent.torusIntegral_mextDerivₗ`
- `MeasureTheory.TorusCurrent.formCurrent`, `MeasureTheory.TorusCurrent.formCurrent_injective`,
  `MeasureTheory.TorusCurrent.extDeriv_formCurrent`
- `MeasureTheory.TorusCurrent.pushforward`, `MeasureTheory.TorusCurrent.matrixMap`,
  `MeasureTheory.TorusCurrent.matrixPushforward`, `MeasureTheory.TorusCurrent.scalarPushforward`,
  `MeasureTheory.TorusCurrent.traceFixed`
- `MeasureTheory.TorusCurrent.diracCurrent`, `MeasureTheory.TorusCurrent.fnCurrent`,
  `MeasureTheory.TorusCurrent.formFnCurrent`, `MeasureTheory.TorusCurrent.horizLineCurrent`,
  `MeasureTheory.TorusCurrent.vertLineCurrent`
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff Matrix

namespace MeasureTheory

namespace TorusCurrent

/-! ### Torus model and smooth differential forms -/

/-- The smooth manifold model `ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)` for the unit
`n`-torus `UnitAddTorus (Fin n)`. -/
abbrev torusModel (n : ℕ) : ModelWithCorners ℝ (Fin n → ℝ) (ModelPi fun _ : Fin n ↦ ℝ) :=
  ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)

/-- Smooth real `k`-forms on the unit `n`-torus `UnitAddTorus (Fin n)`. -/
abbrev TorusForm (n k : ℕ) : Type _ :=
  TauCeti.SmoothForm (torusModel n) (UnitAddTorus (Fin n)) ℝ k

private def toTorus {n : ℕ} (x : Fin n → ℝ) : UnitAddTorus (Fin n) :=
  fun i ↦ (x i : UnitAddCircle)

private theorem contMDiff_toTorus {n : ℕ} :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) (torusModel n) ∞ (toTorus (n := n)) :=
  contMDiff_pi_iff.2 fun i ↦
    (AddCircle.contMDiff_coe 1 ∞).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contMDiff

private theorem mfderiv_toTorus {n : ℕ} (x : Fin n → ℝ) :
    mfderiv 𝓘(ℝ, Fin n → ℝ) (torusModel n) toTorus x =
      ContinuousLinearMap.id ℝ (Fin n → ℝ) :=
  (AddCircle.hasMFDerivAt_coe_pi 1 x).mfderiv

private theorem mpullback_toTorus_apply {n k : ℕ} (φ : TorusForm n k) (x : Fin n → ℝ)
    (v : Fin k → Fin n → ℝ) :
    (TauCeti.SmoothForm.mpullback (toTorus (n := n)) contMDiff_toTorus φ).1 x v =
      φ.1 (toTorus x) v := by
  have h := TauCeti.SmoothForm.mpullback_apply (toTorus (n := n)) contMDiff_toTorus φ x v
  rw [mfderiv_toTorus] at h
  exact h

/-- The real component function of a smooth `k`-form `φ` along the coordinate multi-index `σ`. -/
def formComponent {n k : ℕ} (φ : TorusForm n k) (σ : Fin k → Fin n) :
    UnitAddTorus (Fin n) → ℝ :=
  fun x ↦ φ.1 x (fun i ↦ Pi.single (σ i) 1)

@[simp] theorem formComponent_apply {n k : ℕ} (φ : TorusForm n k) (σ : Fin k → Fin n)
    (x : UnitAddTorus (Fin n)) :
    formComponent φ σ x = φ.1 x (fun i ↦ Pi.single (σ i) 1) := (rfl)

@[simp] theorem formComponent_zero {n k : ℕ} (σ : Fin k → Fin n) :
    formComponent (0 : TorusForm n k) σ = 0 := (rfl)

@[simp] theorem formComponent_add {n k : ℕ} (φ ψ : TorusForm n k) (σ : Fin k → Fin n) :
    formComponent (φ + ψ) σ = formComponent φ σ + formComponent ψ σ := (rfl)

@[simp] theorem formComponent_neg {n k : ℕ} (φ : TorusForm n k) (σ : Fin k → Fin n) :
    formComponent (-φ) σ = -formComponent φ σ := (rfl)

@[simp] theorem formComponent_sub {n k : ℕ} (φ ψ : TorusForm n k) (σ : Fin k → Fin n) :
    formComponent (φ - ψ) σ = formComponent φ σ - formComponent ψ σ := (rfl)

@[simp] theorem formComponent_smul {n k : ℕ} (c : ℝ) (φ : TorusForm n k) (σ : Fin k → Fin n) :
    formComponent (c • φ) σ = c • formComponent φ σ := (rfl)

/-- The complexified component function of a smooth `k`-form `φ` along `σ`. -/
def formComponentℂ {n k : ℕ} (φ : TorusForm n k) (σ : Fin k → Fin n) :
    UnitAddTorus (Fin n) → ℂ :=
  fun x ↦ (formComponent φ σ x : ℂ)

@[simp] theorem formComponentℂ_apply {n k : ℕ} (φ : TorusForm n k) (σ : Fin k → Fin n)
    (x : UnitAddTorus (Fin n)) :
    formComponentℂ φ σ x = (formComponent φ σ x : ℂ) := (rfl)

@[simp] theorem formComponentℂ_zero {n k : ℕ} (σ : Fin k → Fin n) :
    formComponentℂ (0 : TorusForm n k) σ = 0 := by
  ext x; simp only [formComponentℂ_apply, formComponent_zero, Pi.zero_apply, Complex.ofReal_zero]

@[simp] theorem formComponentℂ_add {n k : ℕ} (φ ψ : TorusForm n k) (σ : Fin k → Fin n) :
    formComponentℂ (φ + ψ) σ = formComponentℂ φ σ + formComponentℂ ψ σ := by
  ext x; simp only [formComponentℂ_apply, formComponent_add, Pi.add_apply, Complex.ofReal_add]

@[simp] theorem formComponentℂ_neg {n k : ℕ} (φ : TorusForm n k) (σ : Fin k → Fin n) :
    formComponentℂ (-φ) σ = -formComponentℂ φ σ := by
  ext x; simp only [formComponentℂ_apply, formComponent_neg, Pi.neg_apply, Complex.ofReal_neg]

@[simp] theorem formComponentℂ_smul {n k : ℕ} (c : ℝ) (φ : TorusForm n k) (σ : Fin k → Fin n) :
    formComponentℂ (c • φ) σ = (c : ℂ) • formComponentℂ φ σ := by
  ext x
  simp only [formComponentℂ_apply, formComponent_smul, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]

/-- The lift of every component function of a smooth form on the unit torus is `C^∞`. -/
theorem contDiff_formComponent_lift {n k : ℕ} (φ : TorusForm n k) (σ : Fin k → Fin n) :
    ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ formComponent φ σ (fun i ↦ (x i : UnitAddCircle))) := by
  have hpb : ContDiff ℝ ∞
      (fun x : Fin n → ℝ ↦
        (TauCeti.SmoothForm.mpullback (toTorus (n := n)) contMDiff_toTorus φ).1 x) :=
    TauCeti.isSmoothForm_modelSpace_iff.1
      (TauCeti.SmoothForm.mpullback (toTorus (n := n)) contMDiff_toTorus φ).isSmoothForm
  let ev : ((Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousAlternatingMap.apply ℝ (Fin n → ℝ) ℝ (fun i ↦ Pi.single (σ i) 1)
  have heq : (fun x : Fin n → ℝ ↦ formComponent φ σ (fun i ↦ (x i : UnitAddCircle))) =
      ev ∘ fun x ↦ (TauCeti.SmoothForm.mpullback (toTorus (n := n)) contMDiff_toTorus φ).1 x :=
    funext fun x ↦ (mpullback_toTorus_apply φ x _).symm
  rw [heq]
  exact ev.contDiff.comp hpb

/-- Every complexified coordinate component of a smooth torus form belongs to
`TauCeti.UnitAddTorus.smoothFunctions (Fin n)`. -/
theorem formComponentℂ_mem_smoothFunctions {n k : ℕ} (φ : TorusForm n k) (σ : Fin k → Fin n) :
    formComponentℂ φ σ ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin n) := by
  rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
  exact Complex.ofRealCLM.contDiff.comp (contDiff_formComponent_lift φ σ)

/-- A real function on `UnitAddTorus (Fin n)` is smooth as a manifold map if and only if its
lift to `Fin n → ℝ` is `C^∞`. -/
theorem contMDiff_iff_contDiff_lift {n : ℕ} {f : UnitAddTorus (Fin n) → ℝ} :
    ContMDiff (torusModel n) 𝓘(ℝ) ∞ f ↔
      ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ f (fun i ↦ (x i : UnitAddCircle))) := by
  constructor
  · intro hf; exact contMDiff_iff_contDiff.1 (hf.comp contMDiff_toTorus)
  · intro hf x
    have hev : (f ∘ (extChartAt (torusModel n) x).symm) =ᶠ[𝓝 (extChartAt (torusModel n) x x)]
        (fun z : Fin n → ℝ ↦ f (fun i ↦ (z i : UnitAddCircle))) := by
      filter_upwards [extChartAt_target_mem_nhds (I := torusModel n) x] with z hz
      rw [TauCeti.extChartAt_pi] at hz ⊢
      have hsymm : (PartialEquiv.pi fun i ↦ extChartAt 𝓘(ℝ) (x i)).symm z =
          fun i ↦ (z i : UnitAddCircle) := by
        rw [PartialEquiv.pi_symm_apply]
        exact funext fun i ↦ AddCircle.extChartAt_symm_apply (x i) (hz i (mem_univ i))
      rw [Function.comp_apply, hsymm]
    rw [contMDiffAt_iff]
    refine ⟨(TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff.2
      hf.continuous).continuousAt, ?_⟩
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp]
    exact (hf.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Every coordinate component of a smooth form is a smooth manifold function on the torus. -/
theorem contMDiff_formComponent {n k : ℕ} (φ : TorusForm n k) (σ : Fin k → Fin n) :
    ContMDiff (torusModel n) 𝓘(ℝ) ∞ (formComponent φ σ) :=
  contMDiff_iff_contDiff_lift.2 (contDiff_formComponent_lift φ σ)

/-- Every coordinate component of a smooth form is continuous on the torus. -/
theorem continuous_formComponent {n k : ℕ} (φ : TorusForm n k) (σ : Fin k → Fin n) :
    Continuous (formComponent φ σ) :=
  (contMDiff_formComponent φ σ).continuous

/-! ### Constructors for smooth forms on the unit torus -/

/-- The smooth `0`-form on `UnitAddTorus (Fin n)` associated with a smooth real function. -/
def ofSmoothFn {n : ℕ} (f : UnitAddTorus (Fin n) → ℝ)
    (hf : ContMDiff (torusModel n) 𝓘(ℝ) ∞ f) : TorusForm n 0 :=
  TauCeti.SmoothForm.ofFunction (⟨f, hf⟩ : C^∞⟮torusModel n, UnitAddTorus (Fin n); 𝓘(ℝ), ℝ⟯)

@[simp]
theorem ofSmoothFn_apply {n : ℕ} (f : UnitAddTorus (Fin n) → ℝ)
    (hf : ContMDiff (torusModel n) 𝓘(ℝ) ∞ f) (x : UnitAddTorus (Fin n))
    (v : Fin 0 → TangentSpace (torusModel n) x) :
    (ofSmoothFn f hf).1 x v = f x := by
  have h := TauCeti.SmoothForm.coe_ofFunction
    (⟨f, hf⟩ : C^∞⟮torusModel n, UnitAddTorus (Fin n); 𝓘(ℝ), ℝ⟯)
  simpa [ofSmoothFn, TauCeti.RoughForm.ofFunction_apply] using
    congrFun (congrArg DFunLike.coe (congrFun h x)) v

/-- The `i`-th coordinate `1`-form `dz_i` on `UnitAddTorus (Fin n)`. -/
def coordForm {n : ℕ} (i : Fin n) : TorusForm n 1 :=
  TauCeti.torusTimeForm (fun _ : Fin n ↦ (1 : ℝ)) i

@[simp]
theorem coordForm_apply {n : ℕ} (i : Fin n) (x : UnitAddTorus (Fin n))
    (v : Fin 1 → TangentSpace (torusModel n) x) :
    (coordForm i).1 x v = v 0 i :=
  TauCeti.torusTimeForm_apply (fun _ : Fin n ↦ (1 : ℝ)) i x v

@[simp]
theorem coordForm_apply_single {n : ℕ} (i j : Fin n) (x : UnitAddTorus (Fin n)) :
    (coordForm i).1 x (fun _ ↦ (Pi.single j 1 : Fin n → ℝ)) = if i = j then 1 else 0 := by
  have h := coordForm_apply i x (fun _ ↦ (Pi.single j 1 : Fin n → ℝ))
  simpa [Pi.single_apply] using h

@[simp]
theorem mextDerivₗ_coordForm {n : ℕ} (i : Fin n) :
    TauCeti.mextDerivₗ (torusModel n) 1 (coordForm i) = 0 :=
  (TauCeti.SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1
    (TauCeti.isClosed_torusTimeForm (fun _ : Fin n ↦ (1 : ℝ)) i)

/-- The coordinate basis `k`-form `dz_{σ 0} ∧ ⋯ ∧ dz_{σ (k - 1)}` on `UnitAddTorus (Fin n)`. -/
def basisForm {n k : ℕ} (σ : Fin k → Fin n) : TorusForm n k :=
  TauCeti.SmoothForm.wedgeFamily (fun i ↦ coordForm (σ i))

@[simp]
theorem basisForm_apply {n k : ℕ} (σ : Fin k → Fin n) (x : UnitAddTorus (Fin n))
    (v : Fin k → TangentSpace (torusModel n) x) :
    (basisForm σ).1 x v = (Matrix.of fun i j ↦ v j (σ i)).det := by
  rw [basisForm, TauCeti.SmoothForm.wedgeFamily_apply]
  simp only [coordForm_apply, Matrix.cons_val_fin_one]

/-- The top coordinate volume form `dz_0 ∧ ⋯ ∧ dz_{n - 1}` on `UnitAddTorus (Fin n)`. -/
def topCoordForm (n : ℕ) : TorusForm n n :=
  TauCeti.torusVolumeForm (fun _ : Fin n ↦ (1 : ℝ))

@[simp]
theorem topCoordForm_apply (n : ℕ) (x : UnitAddTorus (Fin n))
    (v : Fin n → TangentSpace (torusModel n) x) :
    (topCoordForm n).1 x v = (Matrix.of fun i j ↦ v j i).det :=
  TauCeti.torusVolumeForm_apply (fun _ : Fin n ↦ (1 : ℝ)) x v

@[simp]
theorem topCoordForm_apply_single (n : ℕ) (x : UnitAddTorus (Fin n)) :
    (topCoordForm n).1 x (fun i ↦ (Pi.single i 1 : Fin n → ℝ)) = 1 := by
  have h := topCoordForm_apply n x (fun i ↦ (Pi.single i 1 : Fin n → ℝ))
  have hM : (Matrix.of fun i j : Fin n ↦ (Pi.single j (1 : ℝ) : Fin n → ℝ) i) = 1 := by
    ext i j; simp [Matrix.one_apply, Pi.single_apply]
  rw [h, hM, Matrix.det_one]

@[simp]
theorem mextDerivₗ_topCoordForm (n : ℕ) :
    TauCeti.mextDerivₗ (torusModel n) n (topCoordForm n) = 0 :=
  TauCeti.SmoothForm.eq_zero_of_finrank_lt (by simp) _

/-- Pointwise multiplication of a smooth torus form by a smooth real function. -/
def smulForm {n k : ℕ} (f : UnitAddTorus (Fin n) → ℝ)
    (hf : ContMDiff (torusModel n) 𝓘(ℝ) ∞ f) (φ : TorusForm n k) : TorusForm n k :=
  TauCeti.SmoothForm.funSMulₗ (⟨f, hf⟩ : C^∞⟮torusModel n, UnitAddTorus (Fin n); 𝓘(ℝ), ℝ⟯) φ

@[simp]
theorem smulForm_apply {n k : ℕ} (f : UnitAddTorus (Fin n) → ℝ)
    (hf : ContMDiff (torusModel n) 𝓘(ℝ) ∞ f) (φ : TorusForm n k)
    (x : UnitAddTorus (Fin n)) (v : Fin k → TangentSpace (torusModel n) x) :
    (smulForm f hf φ).1 x v = f x * φ.1 x v := by
  have h := TauCeti.SmoothForm.coe_funSMulₗ
    (⟨f, hf⟩ : C^∞⟮torusModel n, UnitAddTorus (Fin n); 𝓘(ℝ), ℝ⟯) φ
  simpa [smulForm] using congrFun (congrArg DFunLike.coe (congrFun h x)) v

/-! ### Derivative bounds on smooth torus forms -/

/-- `FormDerivBound N M φ` holds when every complexified coordinate component of `φ` has all
partial derivatives of order at most `N` bounded in norm by `M`. -/
def FormDerivBound {n k : ℕ} (N : ℕ) (M : ℝ) (φ : TorusForm n k) : Prop :=
  ∀ σ : Fin k → Fin n, TauCeti.UnitAddTorus.DerivBound N M (formComponentℂ φ σ)

theorem formDerivBound_iff {n k : ℕ} {N : ℕ} {M : ℝ} {φ : TorusForm n k} :
    FormDerivBound N M φ ↔
      ∀ σ : Fin k → Fin n, TauCeti.UnitAddTorus.DerivBound N M (formComponentℂ φ σ) := Iff.rfl

theorem formDerivBound_zero {n k : ℕ} (N : ℕ) : FormDerivBound N 0 (0 : TorusForm n k) :=
  fun σ ↦ by rw [formComponentℂ_zero]; exact TauCeti.UnitAddTorus.derivBound_zero N

theorem FormDerivBound.mono {n k : ℕ} {N : ℕ} {M M' : ℝ} {φ : TorusForm n k}
    (h : FormDerivBound N M φ) (hM : M ≤ M') : FormDerivBound N M' φ :=
  fun σ ↦ (h σ).mono hM

theorem FormDerivBound.of_le {n k : ℕ} {N N' : ℕ} {M : ℝ} {φ : TorusForm n k}
    (h : FormDerivBound N M φ) (hN : N' ≤ N) : FormDerivBound N' M φ :=
  fun σ ↦ (h σ).of_le hN

theorem FormDerivBound.neg {n k : ℕ} {N : ℕ} {M : ℝ} {φ : TorusForm n k}
    (h : FormDerivBound N M φ) : FormDerivBound N M (-φ) :=
  fun σ ↦ by rw [formComponentℂ_neg]; exact (h σ).neg

theorem FormDerivBound.add {n k : ℕ} {N : ℕ} {M₁ M₂ : ℝ} {φ ψ : TorusForm n k}
    (h₁ : FormDerivBound N M₁ φ) (h₂ : FormDerivBound N M₂ ψ) :
    FormDerivBound N (M₁ + M₂) (φ + ψ) := fun σ ↦ by
  rw [formComponentℂ_add]
  exact (h₁ σ).add
    ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 (formComponentℂ_mem_smoothFunctions φ σ)).of_le
      (by simp))
    ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 (formComponentℂ_mem_smoothFunctions ψ σ)).of_le
      (by simp)) (h₂ σ)

theorem FormDerivBound.smul {n k : ℕ} {N : ℕ} {M : ℝ} {φ : TorusForm n k}
    (h : FormDerivBound N M φ) (c : ℝ) : FormDerivBound N (|c| * M) (c • φ) := fun σ ↦ by
  rw [formComponentℂ_smul]
  simpa [Complex.norm_real] using (h σ).const_smul
    ((TauCeti.UnitAddTorus.mem_smoothFunctions.1
      (formComponentℂ_mem_smoothFunctions φ σ)).of_le (by simp)) (c : ℂ)

/-- Every smooth torus form satisfies a `C^N` derivative bound for every order `N`. -/
theorem exists_formDerivBound {n k : ℕ} (φ : TorusForm n k) (N : ℕ) :
    ∃ M, 0 ≤ M ∧ FormDerivBound N M φ := by
  choose M hM using fun σ : Fin k → Fin n ↦
    TauCeti.UnitAddTorus.exists_derivBound (formComponentℂ_mem_smoothFunctions φ σ) N
  refine ⟨∑ σ : Fin k → Fin n, |M σ|,
    Finset.sum_nonneg fun σ _ ↦ abs_nonneg (M σ), fun σ ↦ (hM σ).mono ?_⟩
  exact (le_abs_self _).trans
    (Finset.single_le_sum (fun τ _ ↦ abs_nonneg (M τ)) (Finset.mem_univ σ))

private theorem abs_formComponent_le {n k : ℕ} {M : ℝ} {φ : TorusForm n k}
    (hφ : FormDerivBound 0 M φ) (σ : Fin k → Fin n) (x : UnitAddTorus (Fin n)) :
    |formComponent φ σ x| ≤ M := by
  obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe x
  have h0 := (hφ σ).norm_iteratedFDeriv_le (le_refl 0) y
  rw [norm_iteratedFDeriv_zero, formComponentℂ_apply, Complex.norm_real, Real.norm_eq_abs] at h0
  exact h0

private theorem formDerivBound_cast {n p q N : ℕ} {M : ℝ} (h : p = q) {φ : TorusForm n p}
    (hφ : FormDerivBound N M φ) :
    FormDerivBound N M (LinearEquiv.cast (R := ℝ) (M := fun r ↦ TorusForm n r) h φ) := by
  subst h; exact hφ

/-! ### Exterior derivative formula on components and derivative bounds -/

private theorem formComponentℂ_mextDerivₗ_eq_sum_lineDeriv {n m : ℕ} (φ : TorusForm n m)
    (σ : Fin (m + 1) → Fin n) :
    formComponentℂ (TauCeti.mextDerivₗ (torusModel n) m φ) σ =
      ∑ i : Fin (m + 1), ((-1 : ℝ) ^ i.val : ℂ) •
        UnitAddTorus.lineDeriv (formComponentℂ φ (i.removeNth σ)) (Pi.single (σ i) 1) := by
  ext z
  obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  let ψ := TauCeti.SmoothForm.mpullback (toTorus (n := n)) contMDiff_toTorus φ
  let ψ₀ : (Fin n → ℝ) → (Fin n → ℝ) [⋀^Fin m]→L[ℝ] ℝ := ψ.1
  have hψcd : ContDiff ℝ ∞ ψ₀ := TauCeti.isSmoothForm_modelSpace_iff.1 ψ.isSmoothForm
  have hpb := TauCeti.SmoothForm.mextDerivₗ_mpullback (toTorus (n := n)) contMDiff_toTorus m φ
  have hlhs : formComponent (TauCeti.mextDerivₗ (torusModel n) m φ) σ (toTorus x) =
      extDeriv ψ₀ x (fun i ↦ Pi.single (σ i) 1) := by
    rw [formComponent_apply, ← mpullback_toTorus_apply, ← hpb, TauCeti.mextDerivₗ_apply,
      TauCeti.mextDeriv_eq_extDeriv]; rfl
  change (formComponent (TauCeti.mextDerivₗ (torusModel n) m φ) σ (toTorus x) : ℂ) = _
  rw [hlhs, extDeriv_apply (hψcd.differentiable (by simp) x), Complex.ofReal_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrem : (fun y : Fin n → ℝ ↦ ψ₀ y (i.removeNth (fun j ↦ (Pi.single (σ j) 1 : Fin n → ℝ)))) =
      fun y : Fin n → ℝ ↦ formComponent φ (i.removeNth σ) (toTorus y) :=
    funext fun y ↦ mpullback_toTorus_apply φ y _
  have hdiff : DifferentiableAt ℝ
      (fun y : Fin n → ℝ ↦ formComponent φ (i.removeNth σ) (toTorus y)) x :=
    (contDiff_formComponent_lift φ (i.removeNth σ)).differentiable (by simp) x
  have hdiffℂ : DifferentiableAt ℝ
      (fun y : Fin n → ℝ ↦ formComponentℂ φ (i.removeNth σ) (toTorus y)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hdiff
  have hfderiv :
      fderiv ℝ (fun y : Fin n → ℝ ↦
        formComponentℂ φ (i.removeNth σ) (fun r ↦ (y r : UnitAddCircle))) x =
      Complex.ofRealCLM.comp
        (fderiv ℝ (fun y : Fin n → ℝ ↦ formComponent φ (i.removeNth σ) (toTorus y)) x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
  rw [hrem, zsmul_eq_mul, Complex.ofReal_mul, UnitAddTorus.lineDeriv_coe x _ hdiffℂ, hfderiv,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  simp

/-- The exterior derivative maps `C^{N + 1}`-bounded `m`-forms to `C^N`-bounded `(m + 1)`-forms. -/
theorem formDerivBound_mextDerivₗ {n m N : ℕ} {M : ℝ} {φ : TorusForm n m}
    (hφ : FormDerivBound (N + 1) M φ) :
    FormDerivBound N (((m + 1 : ℕ) : ℝ) * M) (TauCeti.mextDerivₗ (torusModel n) m φ) := by
  intro σ; rw [TauCeti.UnitAddTorus.derivBound_iff]; intro j hj x
  rw [formComponentℂ_mextDerivₗ_eq_sum_lineDeriv]
  have hcd : ∀ i : Fin (m + 1), ContDiff ℝ ∞
      (fun y : Fin n → ℝ ↦ formComponentℂ φ (i.removeNth σ) (toTorus y)) := fun i ↦
    TauCeti.UnitAddTorus.mem_smoothFunctions.1 (formComponentℂ_mem_smoothFunctions φ _)
  have hfun : (fun y : Fin n → ℝ ↦ (∑ i : Fin (m + 1), ((-1 : ℝ) ^ i.val : ℂ) •
        UnitAddTorus.lineDeriv (formComponentℂ φ (i.removeNth σ)) (Pi.single (σ i) 1))
        (fun r ↦ (y r : UnitAddCircle))) =
      fun y : Fin n → ℝ ↦ ∑ i : Fin (m + 1), ((-1 : ℝ) ^ i.val : ℂ) •
        fderiv ℝ (fun z ↦ formComponentℂ φ (i.removeNth σ) (toTorus z)) y (Pi.single (σ i) 1) := by
    funext y; simp only [Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [UnitAddTorus.lineDeriv_coe y _ ((hcd i).differentiable (by simp) y)]; rfl
  have hterm_cd : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))), ContDiff ℝ j
      (fun y : Fin n → ℝ ↦ ((-1 : ℝ) ^ i.val : ℂ) •
        fderiv ℝ (fun z ↦ formComponentℂ φ (i.removeNth σ) (toTorus z)) y (Pi.single (σ i) 1)) :=
    fun i _ ↦ (((contDiff_infty_iff_fderiv.1 (hcd i)).2.clm_apply contDiff_const).const_smul
      _).of_le (by simp)
  rw [hfun, iteratedFDeriv_sum hterm_cd, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (m + 1), M := Finset.sum_le_sum fun i _ ↦ by
        have hfd : ContDiffAt ℝ j (fun y : Fin n → ℝ ↦
            fderiv ℝ (fun z ↦ formComponentℂ φ (i.removeNth σ) (toTorus z)) y
              (Pi.single (σ i) 1)) x :=
          (((contDiff_infty_iff_fderiv.1 (hcd i)).2.clm_apply contDiff_const).of_le
            (by simp)).contDiffAt
        change ‖iteratedFDeriv ℝ j ((((-1 : ℝ) ^ i.val : ℂ) • fun y : Fin n → ℝ ↦
          fderiv ℝ (fun z ↦ formComponentℂ φ (i.removeNth σ) (toTorus z)) y
            (Pi.single (σ i) 1))) x‖ ≤ M
        rw [iteratedFDeriv_const_smul_apply hfd, norm_smul, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_neg, abs_one, one_pow, one_mul]
        have hle := (hcd i).norm_iteratedFDeriv_fderiv_apply_le (i := j) (by simp)
          (Pi.single (σ i) (1 : ℝ)) x
        rw [show ‖(Pi.single (σ i) (1 : ℝ) : Fin n → ℝ)‖ = 1 by simp [Pi.norm_single],
          mul_one] at hle
        exact hle.trans ((hφ (i.removeNth σ)).norm_iteratedFDeriv_le (Nat.add_le_add_right hj 1) x)
    _ = ((m + 1 : ℕ) : ℝ) * M := by simp

end TorusCurrent

/-! ### Smooth currents on the unit torus -/

/-- A real smooth `k`-current on the unit `n`-torus `UnitAddTorus (Fin n)`: an `ℝ`-linear
functional on smooth `(n - k)`-forms continuous with respect to some `C^N` derivative seminorm. -/
structure TorusCurrent (n k : ℕ) where
  /-- The underlying `ℝ`-linear functional on smooth `(n - k)`-forms. -/
  toLinearMap : TorusCurrent.TorusForm n (n - k) →ₗ[ℝ] ℝ
  /-- Continuity with respect to a `C^N` derivative bound on coordinate components. -/
  exists_bound : ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (φ : TorusCurrent.TorusForm n (n - k)) (M : ℝ),
      TorusCurrent.FormDerivBound N M φ → |toLinearMap φ| ≤ C * M

namespace TorusCurrent

instance instFunLike (n k : ℕ) : FunLike (TorusCurrent n k) (TorusForm n (n - k)) ℝ where
  coe c := c.toLinearMap
  coe_injective c₁ c₂ h := by
    cases c₁; cases c₂; congr; exact LinearMap.ext (congrFun h)

instance instLinearMapClass (n k : ℕ) :
    LinearMapClass (TorusCurrent n k) ℝ (TorusForm n (n - k)) ℝ where
  map_add c := c.toLinearMap.map_add
  map_smulₛₗ c := c.toLinearMap.map_smul

@[ext]
theorem ext {n k : ℕ} {c₁ c₂ : TorusCurrent n k} (h : ∀ φ, c₁ φ = c₂ φ) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ h

@[simp] theorem toLinearMap_apply {n k : ℕ} (c : TorusCurrent n k) (φ : TorusForm n (n - k)) :
    c.toLinearMap φ = c φ := (rfl)

instance instZero (n k : ℕ) : Zero (TorusCurrent n k) where
  zero := ⟨0, ⟨0, 0, le_rfl, fun _ _ _ ↦ by simp⟩⟩

instance instAdd (n k : ℕ) : Add (TorusCurrent n k) where
  add c₁ c₂ :=
    { toLinearMap := c₁.toLinearMap + c₂.toLinearMap
      exists_bound := by
        rcases c₁.exists_bound with ⟨N₁, C₁, hC₁, h₁⟩
        rcases c₂.exists_bound with ⟨N₂, C₂, hC₂, h₂⟩
        refine ⟨max N₁ N₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun φ M hφ ↦ ?_⟩
        calc
          |(c₁.toLinearMap + c₂.toLinearMap) φ|
            ≤ |c₁.toLinearMap φ| + |c₂.toLinearMap φ| := abs_add_le _ _
          _ ≤ C₁ * M + C₂ * M := add_le_add (h₁ φ M (hφ.of_le (le_max_left _ _)))
              (h₂ φ M (hφ.of_le (le_max_right _ _)))
          _ = (C₁ + C₂) * M := by ring }

instance instNeg (n k : ℕ) : Neg (TorusCurrent n k) where
  neg c :=
    { toLinearMap := -c.toLinearMap
      exists_bound := by
        rcases c.exists_bound with ⟨N, C, hC, h⟩
        exact ⟨N, C, hC, fun φ M hφ ↦ by simpa [abs_neg] using h φ M hφ⟩ }

instance instSub (n k : ℕ) : Sub (TorusCurrent n k) where
  sub c₁ c₂ := c₁ + -c₂

instance instSMul (n k : ℕ) : SMul ℝ (TorusCurrent n k) where
  smul r c :=
    { toLinearMap := r • c.toLinearMap
      exists_bound := by
        rcases c.exists_bound with ⟨N, C, hC, h⟩
        refine ⟨N, |r| * C, mul_nonneg (abs_nonneg r) hC, fun φ M hφ ↦ ?_⟩
        calc
          |(r • c.toLinearMap) φ| = |r| * |c.toLinearMap φ| := abs_mul r _
          _ ≤ |r| * (C * M) := mul_le_mul_of_nonneg_left (h φ M hφ) (abs_nonneg r)
          _ = |r| * C * M := (mul_assoc _ _ _).symm }

@[simp] theorem zero_apply {n k : ℕ} (φ : TorusForm n (n - k)) :
    (0 : TorusCurrent n k) φ = 0 := (rfl)

@[simp] theorem add_apply {n k : ℕ} (c₁ c₂ : TorusCurrent n k) (φ : TorusForm n (n - k)) :
    (c₁ + c₂) φ = c₁ φ + c₂ φ := (rfl)

@[simp] theorem neg_apply {n k : ℕ} (c : TorusCurrent n k) (φ : TorusForm n (n - k)) :
    (-c) φ = -(c φ) := (rfl)

@[simp] theorem sub_apply {n k : ℕ} (c₁ c₂ : TorusCurrent n k) (φ : TorusForm n (n - k)) :
    (c₁ - c₂) φ = c₁ φ - c₂ φ := sub_eq_add_neg _ _

@[simp] theorem smul_apply {n k : ℕ} (r : ℝ) (c : TorusCurrent n k) (φ : TorusForm n (n - k)) :
    (r • c) φ = r * c φ := (rfl)

instance instAddCommGroup (n k : ℕ) : AddCommGroup (TorusCurrent n k) where
  add_assoc a b c := ext fun φ ↦ add_assoc (a φ) (b φ) (c φ)
  zero_add a := ext fun φ ↦ zero_add (a φ)
  add_zero a := ext fun φ ↦ add_zero (a φ)
  add_comm a b := ext fun φ ↦ add_comm (a φ) (b φ)
  neg_add_cancel a := ext fun φ ↦ neg_add_cancel (a φ)
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule (n k : ℕ) : Module ℝ (TorusCurrent n k) where
  one_smul a := ext fun φ ↦ one_mul (a φ)
  mul_smul r s a := ext fun φ ↦ mul_assoc r s (a φ)
  smul_zero r := ext fun _ ↦ mul_zero r
  smul_add r a b := ext fun φ ↦ mul_add r (a φ) (b φ)
  add_smul r s a := ext fun φ ↦ add_mul r s (a φ)
  zero_smul a := ext fun φ ↦ zero_mul (a φ)

/-! ### Exterior derivative of currents -/

private def extDerivAux (n k : ℕ) (hk : k < n) (c : TorusCurrent n k) : TorusCurrent n (k + 1) where
  toLinearMap :=
    ((-1 : ℝ) ^ k) • (c.toLinearMap.comp
      ((LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (by omega)).toLinearMap.comp
        (TauCeti.mextDerivₗ (torusModel n) (n - (k + 1)))))
  exists_bound := by
    rcases c.exists_bound with ⟨N, C, hC, hc⟩
    refine ⟨N + 1, C * ((n - (k + 1) + 1 : ℕ) : ℝ), by positivity, fun η M hη ↦ ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hbd := formDerivBound_cast (show n - (k + 1) + 1 = n - k by omega)
      (formDerivBound_mextDerivₗ hη)
    calc
      |c.toLinearMap _| ≤ C * (((n - (k + 1) + 1 : ℕ) : ℝ) * M) := hc _ _ hbd
      _ = C * ((n - (k + 1) + 1 : ℕ) : ℝ) * M := (mul_assoc _ _ _).symm

private theorem extDerivAux_apply (n k : ℕ) (hk : k < n) (c : TorusCurrent n k)
    (η : TorusForm n (n - (k + 1))) :
    extDerivAux n k hk c η =
      (-1 : ℝ) ^ k * c (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (by omega)
        (TauCeti.mextDerivₗ (torusModel n) (n - (k + 1)) η)) := (rfl)

/-- The exterior derivative `d : TorusCurrent n k →ₗ[ℝ] TorusCurrent n (k + 1)` of currents on
the unit `n`-torus, given for `k < n` by `(d c)(η) = (-1)^k c(d η)` and `0` for `n ≤ k`. -/
def extDeriv (n k : ℕ) : TorusCurrent n k →ₗ[ℝ] TorusCurrent n (k + 1) where
  toFun c := if hk : k < n then extDerivAux n k hk c else 0
  map_add' c₁ c₂ := by
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte]; ext η; simp [extDerivAux_apply, mul_add]
    · simp [hk]
  map_smul' r c := by
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte, RingHom.id_apply]; ext η; simp [extDerivAux_apply]; ring
    · simp [hk]

theorem extDeriv_apply {n k : ℕ} (hk : k < n) (c : TorusCurrent n k)
    (η : TorusForm n (n - (k + 1))) :
    extDeriv n k c η =
      (-1 : ℝ) ^ k * c (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (by omega)
        (TauCeti.mextDerivₗ (torusModel n) (n - (k + 1)) η)) := by
  simp only [extDeriv, LinearMap.coe_mk, AddHom.coe_mk, hk, ↓reduceDIte, extDerivAux_apply]

theorem extDeriv_of_ge {n k : ℕ} (hk : n ≤ k) (c : TorusCurrent n k) :
    extDeriv n k c = 0 := by
  simp [extDeriv, not_lt.2 hk]

/-- The exterior derivative of currents satisfies `d ∘ d = 0`. -/
theorem extDeriv_extDeriv (n k : ℕ) (c : TorusCurrent n k) :
    extDeriv n (k + 1) (extDeriv n k c) = 0 := by
  by_cases hk : k + 1 < n
  · ext η
    rw [extDeriv_apply hk, extDeriv_apply (Nat.lt_of_succ_lt hk), zero_apply]
    have hcast := TauCeti.SmoothForm.mextDerivₗ_cast (I := torusModel n)
      (M := UnitAddTorus (Fin n)) (F := ℝ) (show n - (k + 1 + 1) + 1 = n - (k + 1) by omega)
      (TauCeti.mextDerivₗ (torusModel n) (n - (k + 1 + 1)) η)
    have hd2 := LinearMap.congr_fun
      (TauCeti.mextDerivₗ_comp_mextDerivₗ (I := torusModel n) (M := UnitAddTorus (Fin n))
        (F := ℝ) (n - (k + 1 + 1))) η
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hd2
    rw [hcast, hd2, map_zero, map_zero, map_zero, mul_zero, mul_zero]
  · rw [extDeriv_of_ge (not_lt.1 hk)]

/-! ### Integration of top forms and Stokes' theorem on the torus -/

/-- The top coordinate component `φ(e_0, ..., e_{n - 1})` of a smooth `n`-form on `𝕋^n`. -/
def topComponent {n : ℕ} (φ : TorusForm n n) : UnitAddTorus (Fin n) → ℝ :=
  formComponent φ id

@[simp] theorem topComponent_apply {n : ℕ} (φ : TorusForm n n) (x : UnitAddTorus (Fin n)) :
    topComponent φ x = formComponent φ id x := (rfl)

/-- The integral of a smooth top form on `UnitAddTorus (Fin n)` with respect to the Haar
probability measure `volume`. -/
def torusIntegral {n : ℕ} (φ : TorusForm n n) : ℝ :=
  ∫ x, topComponent φ x

theorem torusIntegral_def {n : ℕ} (φ : TorusForm n n) :
    torusIntegral φ = ∫ x, topComponent φ x := (rfl)

@[simp] theorem torusIntegral_zero {n : ℕ} : torusIntegral (0 : TorusForm n n) = 0 := by
  rw [torusIntegral, topComponent, formComponent_zero]; simp

@[simp] theorem torusIntegral_add {n : ℕ} (φ ψ : TorusForm n n) :
    torusIntegral (φ + ψ) = torusIntegral φ + torusIntegral ψ := by
  have hi : ∀ θ : TorusForm n n, Integrable (topComponent θ) := fun θ ↦
    (continuous_formComponent θ id).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [torusIntegral, topComponent, formComponent_add]
  exact integral_add (hi φ) (hi ψ)

@[simp] theorem torusIntegral_smul {n : ℕ} (r : ℝ) (φ : TorusForm n n) :
    torusIntegral (r • φ) = r * torusIntegral φ := by
  rw [torusIntegral, topComponent, formComponent_smul]
  exact integral_const_mul r (topComponent φ)

/-- **Stokes' theorem on the closed unit torus**: the integral of every exact top form vanishes. -/
theorem torusIntegral_mextDerivₗ {n : ℕ} (hn : 1 ≤ n) (η : TorusForm n (n - 1)) :
    torusIntegral (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (by omega)
      (TauCeti.mextDerivₗ (torusModel n) (n - 1) η)) = 0 := by
  have hcast_eq :
      (fun x ↦ (topComponent (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (by omega)
        (TauCeti.mextDerivₗ (torusModel n) (n - 1) η)) x : ℂ)) =
      formComponentℂ (TauCeti.mextDerivₗ (torusModel n) (n - 1) η) (Fin.cast (by omega)) := by
    funext x; simp only [topComponent_apply, formComponentℂ_apply, formComponent_apply, id_eq]
    exact congrArg Complex.ofReal <| TauCeti.SmoothForm.cast_apply (I := torusModel n)
      (M := UnitAddTorus (Fin n)) (F := ℝ) (show n - 1 + 1 = n by omega) _ x
      (fun i ↦ (Pi.single i 1 : Fin n → ℝ))
  have hintℂ : ∫ x, formComponentℂ (TauCeti.mextDerivₗ (torusModel n) (n - 1) η)
      (Fin.cast (by omega)) x = 0 := by
    rw [formComponentℂ_mextDerivₗ_eq_sum_lineDeriv]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hint_sum : ∀ s : Finset (Fin (n - 1 + 1)),
        Integrable (fun x ↦ ∑ i ∈ s, ((-1 : ℝ) ^ i.val : ℂ) *
          UnitAddTorus.lineDeriv (formComponentℂ η (i.removeNth (Fin.cast (by omega))))
            (Pi.single (Fin.cast (by omega) i) 1) x) ∧
        ∫ x, (∑ i ∈ s, ((-1 : ℝ) ^ i.val : ℂ) *
          UnitAddTorus.lineDeriv (formComponentℂ η (i.removeNth (Fin.cast (by omega))))
            (Pi.single (Fin.cast (by omega) i) 1) x) =
        ∑ i ∈ s, ∫ x, ((-1 : ℝ) ^ i.val : ℂ) *
          UnitAddTorus.lineDeriv (formComponentℂ η (i.removeNth (Fin.cast (by omega))))
            (Pi.single (Fin.cast (by omega) i) 1) x := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => exact ⟨by simp, by simp⟩
      | cons a s _ ih =>
        have ha := (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
          (UnitAddTorus.lineDeriv_mem_smoothFunctions
            (formComponentℂ_mem_smoothFunctions η (a.removeNth (Fin.cast (by omega))))
            (Pi.single (Fin.cast (by omega) a) 1))).const_mul ((-1 : ℝ) ^ a.val : ℂ)
        simp only [Finset.sum_cons]
        exact ⟨ha.add ih.1, by rw [integral_add ha ih.1, ih.2]⟩
    rw [(hint_sum Finset.univ).2]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul]
    have hmf := UnitAddTorus.mFourierCoeff_lineDeriv
      (formComponentℂ_mem_smoothFunctions η (i.removeNth (Fin.cast (by omega))))
      (Pi.single (Fin.cast (by omega) i) 1) 0
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] at hmf
    have h0 : ∫ x, UnitAddTorus.lineDeriv
        (formComponentℂ η (i.removeNth (Fin.cast (by omega))))
        (Pi.single (Fin.cast (by omega) i) 1) x = 0 := by
      simpa [UnitAddTorus.mFourier_zero] using hmf
    rw [h0, mul_zero]
  have hre : (∫ x, (topComponent (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (by omega)
      (TauCeti.mextDerivₗ (torusModel n) (n - 1) η)) x : ℂ)).re = 0 := by
    rw [show (fun x ↦ (topComponent _ x : ℂ)) = _ from hcast_eq, hintℂ, Complex.zero_re]
  rw [show (∫ x, (topComponent (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (by omega)
      (TauCeti.mextDerivₗ (torusModel n) (n - 1) η)) x : ℂ)) =
      ((torusIntegral (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (by omega)
        (TauCeti.mextDerivₗ (torusModel n) (n - 1) η)) : ℝ) : ℂ) from integral_ofReal,
    Complex.ofReal_re] at hre
  exact hre

/-! ### Currents associated with smooth forms -/

private theorem sign_mul_self_real {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
  exact_mod_cast (show (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h])

private theorem abs_sign_real {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    |(Equiv.Perm.sign σ : ℝ)| = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private theorem abs_topComponent_wedge_le {n k : ℕ} (hk : k ≤ n) {Mη Mα : ℝ}
    {η : TorusForm n (n - k)} {α : TorusForm n k}
    (hη : FormDerivBound 0 Mη η) (hα : FormDerivBound 0 Mα α) (x : UnitAddTorus (Fin n)) :
    |topComponent (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (by omega)
      (TauCeti.SmoothForm.wedge η α)) x| ≤ (n.factorial : ℝ) * Mα * Mη := by
  have hMη : 0 ≤ Mη := by
    by_cases hn : n = 0
    · subst hn; have hk0 := Nat.eq_zero_of_le_zero hk; subst hk0
      exact (abs_nonneg _).trans (abs_formComponent_le hη (fun i ↦ Fin.elim0 i) x)
    · exact (abs_nonneg _).trans (abs_formComponent_le hη (fun _ ↦ ⟨0, Nat.pos_of_ne_zero hn⟩) x)
  have hc := TauCeti.SmoothForm.cast_apply (I := torusModel n) (M := UnitAddTorus (Fin n)) (F := ℝ)
    (show n - k + k = n by omega) (TauCeti.SmoothForm.wedge η α) x
    (fun i ↦ (Pi.single i 1 : Fin n → ℝ))
  change |(LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (show n - k + k = n by omega)
    (TauCeti.SmoothForm.wedge η α)).1 x (fun i ↦ (Pi.single i 1 : Fin n → ℝ))| ≤ _
  rw [hc, TauCeti.SmoothForm.wedge_apply, smul_eq_mul, abs_mul]
  have hinv : |(((n - k).factorial : ℝ) * (k.factorial : ℝ))⁻¹| ≤ 1 := by
    have h1 : (1 : ℝ) ≤ ((n - k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n - k)
    have h2 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (by nlinarith)
  have hsum :
      |∑ σ : Equiv.Perm (Fin (n - k + k)), Equiv.Perm.sign σ •
          (η.1 x (fun i ↦ ((fun r ↦ (Pi.single r 1 : Fin n → ℝ)) ∘ Fin.cast (by omega))
              (σ (Fin.castAdd k i))) *
           α.1 x (fun j ↦ ((fun r ↦ (Pi.single r 1 : Fin n → ℝ)) ∘ Fin.cast (by omega))
              (σ (Fin.natAdd (n - k) j))))| ≤ (n.factorial : ℝ) * (Mη * Mα) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _σ : Equiv.Perm (Fin (n - k + k)), (Mη * Mα) := Finset.sum_le_sum fun σ _ ↦ by
        rw [Units.smul_def, zsmul_eq_mul, abs_mul, abs_sign_real, one_mul, abs_mul]
        exact mul_le_mul (abs_formComponent_le hη _ x) (abs_formComponent_le hα _ x)
          (abs_nonneg _) hMη
      _ = (n.factorial : ℝ) * (Mη * Mα) := by
        simp [Fintype.card_perm, show n - k + k = n by omega]
  exact (mul_le_mul hinv hsum (abs_nonneg _) zero_le_one).trans_eq (by ring)

private def formCurrentAux (n k : ℕ) (hk : k ≤ n) (α : TorusForm n k) : TorusCurrent n k where
  toLinearMap :=
    { toFun := fun η ↦ torusIntegral
        (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (by omega)
          (TauCeti.SmoothForm.wedge η α))
      map_add' := fun _ _ ↦ by simp only [map_add, LinearMap.add_apply, torusIntegral_add]
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, torusIntegral_smul,
          smul_eq_mul] }
  exists_bound := by
    obtain ⟨Mα, hMα, hα⟩ := exists_formDerivBound α 0
    refine ⟨0, (n.factorial : ℝ) * Mα, by positivity, fun η M hη ↦ ?_⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, torusIntegral]
    have hprob : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin n))) := by
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
    calc
      |∫ x, topComponent _ x| ≤ ∫ x, |topComponent _ x| := abs_integral_le_integral_abs
      _ ≤ ∫ _x : UnitAddTorus (Fin n), (n.factorial : ℝ) * Mα * M :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
            (ae_of_all _ fun x ↦ abs_topComponent_wedge_le hk hη hα x)
      _ = (n.factorial : ℝ) * Mα * M := by simp

/-- The `k`-current associated with a smooth `k`-form `α` on `UnitAddTorus (Fin n)`:
`(formCurrent n k α)(η) = ∫_{𝕋^n} η ∧ α` for `k ≤ n` and `0` for `n < k`. -/
def formCurrent (n k : ℕ) : TorusForm n k →ₗ[ℝ] TorusCurrent n k where
  toFun α := if hk : k ≤ n then formCurrentAux n k hk α else 0
  map_add' α₁ α₂ := by
    by_cases hk : k ≤ n
    · simp only [hk, ↓reduceDIte]; ext η
      change torusIntegral _ = torusIntegral _ + torusIntegral _
      simp only [map_add, torusIntegral_add]
    · simp [hk]
  map_smul' r α := by
    by_cases hk : k ≤ n
    · simp only [hk, ↓reduceDIte, RingHom.id_apply]; ext η
      change torusIntegral _ = r * torusIntegral _
      simp only [map_smul, torusIntegral_smul]
    · simp [hk]

theorem formCurrent_apply {n k : ℕ} (hk : k ≤ n) (α : TorusForm n k) (η : TorusForm n (n - k)) :
    formCurrent n k α η =
      torusIntegral (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (by omega)
        (TauCeti.SmoothForm.wedge η α)) := by
  simp only [formCurrent, LinearMap.coe_mk, AddHom.coe_mk, hk, ↓reduceDIte]; rfl

theorem formCurrent_of_gt {n k : ℕ} (hk : n < k) (α : TorusForm n k) :
    formCurrent n k α = 0 := by
  simp [formCurrent, not_le.2 hk]

private theorem wedge_basisForm_eval {n k : ℕ} (hk : k ≤ n) (σ : Fin k → Fin n)
    (hσ : Function.Injective σ) (α : TorusForm n k) :
    ∃ (τ : Fin (n - k) → Fin n) (s : ℤ), |s| = 1 ∧
      ∀ x : UnitAddTorus (Fin n),
        topComponent (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (by omega)
          (TauCeti.SmoothForm.wedge (basisForm τ) α)) x =
          (s : ℝ) * formComponent α σ x := by
  let S : Finset (Fin n) := Finset.univ.image σ
  have hcard : Fintype.card {a : Fin n // a ∈ Sᶜ} = n - k := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ hσ,
      Finset.card_univ, Fintype.card_fin]
  let e : Fin (n - k) ≃ {a : Fin n // a ∈ Sᶜ} := (Fintype.equivFinOfCardEq hcard).symm
  let τ : Fin (n - k) → Fin n := fun i ↦ (e i).1
  have hτ_inj : Function.Injective τ := Subtype.val_injective.comp e.injective
  have hdisj : ∀ i j, τ i ≠ σ j := fun i j h ↦ by
    have hm := Finset.mem_compl.1 (e i).2
    rw [show (e i).1 = σ j from h] at hm
    exact hm (Finset.mem_image_of_mem σ (Finset.mem_univ j))
  have hnk : n - k + k = n := by omega
  let app : Fin (n - k + k) → Fin n := fun r ↦ (finSumFinEquiv.symm r).elim τ σ
  have happ_inj : Function.Injective app := fun r₁ r₂ h ↦ finSumFinEquiv.symm.injective <| by
    rcases hr₁ : finSumFinEquiv.symm r₁ with i₁ | j₁ <;>
    rcases hr₂ : finSumFinEquiv.symm r₂ with i₂ | j₂ <;> simp only [app, hr₁, hr₂, Sum.elim] at h
    · exact congrArg Sum.inl (hτ_inj h)
    · exact (hdisj i₁ j₂ h).elim
    · exact (hdisj i₂ j₁ h.symm).elim
    · exact congrArg Sum.inr (hσ h)
  let π : Equiv.Perm (Fin (n - k + k)) := Equiv.ofBijective (fun r ↦ Fin.cast hnk.symm (app r))
    (Finite.injective_iff_bijective.1 ((Fin.cast_injective hnk.symm).comp happ_inj))
  refine ⟨τ, Equiv.Perm.sign π, by rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;>
    simp [h], fun x ↦ ?_⟩
  let v₀ : Fin (n - k + k) → TangentSpace (torusModel n) x := fun r ↦ Pi.single (Fin.cast hnk r) 1
  have hc := TauCeti.SmoothForm.cast_apply (I := torusModel n) (M := UnitAddTorus (Fin n)) (F := ℝ)
    hnk (TauCeti.SmoothForm.wedge (basisForm τ) α) x (fun i ↦ (Pi.single i 1 : Fin n → ℝ))
  have hlhs : (TauCeti.SmoothForm.wedge (basisForm τ) α).1 x v₀ =
      (Equiv.Perm.sign π : ℝ) * (TauCeti.SmoothForm.wedge (basisForm τ) α).1 x (v₀ ∘ π) := by
    have hperm : (TauCeti.SmoothForm.wedge (basisForm τ) α).1 x (v₀ ∘ π) =
        Equiv.Perm.sign π • (TauCeti.SmoothForm.wedge (basisForm τ) α).1 x v₀ :=
      ((TauCeti.SmoothForm.wedge (basisForm τ) α).1 x).map_perm v₀ π
    rw [hperm, Units.smul_def, zsmul_eq_mul, ← mul_assoc, sign_mul_self_real, one_mul]
  change (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) hnk
    (TauCeti.SmoothForm.wedge (basisForm τ) α)).1 x (fun i ↦ (Pi.single i 1 : Fin n → ℝ)) = _
  rw [hc]; change (TauCeti.SmoothForm.wedge (basisForm τ) α).1 x v₀ = _
  rw [hlhs]; congr 1
  rw [TauCeti.SmoothForm.wedge_apply, smul_eq_mul]
  have hvp : ∀ r, v₀ (π r) = Pi.single (app r) 1 := fun r ↦ by simp only [v₀, π]; rfl
  let emb : Equiv.Perm (Fin (n - k)) × Equiv.Perm (Fin k) → Equiv.Perm (Fin (n - k + k)) :=
    fun p ↦ finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p.1 p.2)
  have hemb_inl : ∀ (p : Equiv.Perm (Fin (n - k)) × Equiv.Perm (Fin k)) (b : Fin (n - k)),
      finSumFinEquiv.symm (emb p (Fin.castAdd k b)) = Sum.inl (p.1 b) := fun p b ↦ by
    simp [emb, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
  have hemb_inr : ∀ (p : Equiv.Perm (Fin (n - k)) × Equiv.Perm (Fin k)) (j : Fin k),
      finSumFinEquiv.symm (emb p (Fin.natAdd (n - k) j)) = Sum.inr (p.2 j) := fun p j ↦ by
    simp [emb, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
  have hemb_inj : Function.Injective emb := fun p₁ p₂ h ↦ Prod.ext
    (Equiv.ext fun b ↦ Sum.inl_injective <| by rw [← hemb_inl p₁, ← hemb_inl p₂, h])
    (Equiv.ext fun j ↦ Sum.inr_injective <| by rw [← hemb_inr p₁, ← hemb_inr p₂, h])
  have hsum_eq :
      (∑ ρ : Equiv.Perm (Fin (n - k + k)), Equiv.Perm.sign ρ •
          ((basisForm τ).1 x (fun i ↦ (v₀ ∘ π) (ρ (Fin.castAdd k i))) *
           α.1 x (fun j ↦ (v₀ ∘ π) (ρ (Fin.natAdd (n - k) j))))) =
      ∑ p : Equiv.Perm (Fin (n - k)) × Equiv.Perm (Fin k), Equiv.Perm.sign (emb p) •
          ((basisForm τ).1 x (fun i ↦ (v₀ ∘ π) (emb p (Fin.castAdd k i))) *
           α.1 x (fun j ↦ (v₀ ∘ π) (emb p (Fin.natAdd (n - k) j)))) := by
    rw [← Finset.sum_image (f := fun ρ ↦ Equiv.Perm.sign ρ •
          ((basisForm τ).1 x (fun i ↦ (v₀ ∘ π) (ρ (Fin.castAdd k i))) *
           α.1 x (fun j ↦ (v₀ ∘ π) (ρ (Fin.natAdd (n - k) j)))))
      (g := emb) (fun _ _ _ _ h ↦ hemb_inj h)]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun ρ _ hnotmem ↦ ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hnotmem
    have hbad : ∃ b : Fin (n - k), ∃ j : Fin k,
        finSumFinEquiv.symm (ρ (Fin.castAdd k b)) = Sum.inr j := by
      by_contra hall; push Not at hall
      have hl : ∀ b, ∃ a, finSumFinEquiv.symm (ρ (Fin.castAdd k b)) = Sum.inl a := fun b ↦ by
        rcases h : finSumFinEquiv.symm (ρ (Fin.castAdd k b)) with a | j
        · exact ⟨a, rfl⟩
        · exact (hall b j h).elim
      choose f₁ hf₁ using hl
      let ρ₁ : Equiv.Perm (Fin (n - k)) := Equiv.ofBijective f₁
        (Finite.injective_iff_bijective.1 fun b₁ b₂ hb ↦ Fin.castAdd_injective (n - k) k <|
          ρ.injective <| finSumFinEquiv.symm.injective (by rw [hf₁, hf₁, hb]))
      have hr : ∀ j, ∃ l, finSumFinEquiv.symm (ρ (Fin.natAdd (n - k) j)) = Sum.inr l := fun j ↦ by
        rcases h : finSumFinEquiv.symm (ρ (Fin.natAdd (n - k) j)) with a | l
        · obtain ⟨b, hb⟩ := ρ₁.surjective a
          have hfin := congrArg Fin.val <| ρ.injective <| finSumFinEquiv.symm.injective
            (h.trans (by rw [hf₁ b]; exact congrArg Sum.inl hb.symm))
          have hb_lt := b.isLt; simp only [Fin.val_natAdd, Fin.val_castAdd] at hfin; omega
        · exact ⟨l, rfl⟩
      choose f₂ hf₂ using hr
      let ρ₂ : Equiv.Perm (Fin k) := Equiv.ofBijective f₂
        (Finite.injective_iff_bijective.1 fun j₁ j₂ hj ↦ Fin.natAdd_injective k (n - k) <|
          ρ.injective <| finSumFinEquiv.symm.injective (by rw [hf₂, hf₂, hj]))
      refine hnotmem (ρ₁, ρ₂) (Equiv.ext fun r ↦ finSumFinEquiv.symm.injective ?_)
      rcases hr' : finSumFinEquiv.symm r with b | j
      · have hr'' : r = Fin.castAdd k b := by
          simpa [finSumFinEquiv_apply_left] using finSumFinEquiv.symm_apply_eq.1 hr'
        rw [hr'', hemb_inl, hf₁]; rfl
      · have hr'' : r = Fin.natAdd (n - k) j := by
          simpa [finSumFinEquiv_apply_right] using finSumFinEquiv.symm_apply_eq.1 hr'
        rw [hr'', hemb_inr, hf₂]; rfl
    rcases hbad with ⟨b, j, hbj⟩
    have hzero : (basisForm τ).1 x (fun i ↦ (v₀ ∘ π) (ρ (Fin.castAdd k i))) = 0 := by
      rw [basisForm_apply τ x (fun i ↦ ((v₀ ∘ π) (ρ (Fin.castAdd k i)) : Fin n → ℝ))]
      refine Matrix.det_eq_zero_of_column_eq_zero b fun a ↦ ?_
      simp only [Matrix.of_apply, Function.comp_apply, hvp, Pi.single_apply]
      exact ite_eq_right fun heq ↦ False.elim (hdisj a j (heq.trans (by simp [app, hbj])))
    rw [hzero, zero_mul, smul_zero]
  rw [hsum_eq]
  have hterm : ∀ p : Equiv.Perm (Fin (n - k)) × Equiv.Perm (Fin k),
      Equiv.Perm.sign (emb p) •
        ((basisForm τ).1 x (fun i ↦ (v₀ ∘ π) (emb p (Fin.castAdd k i))) *
         α.1 x (fun j ↦ (v₀ ∘ π) (emb p (Fin.natAdd (n - k) j)))) =
      formComponent α σ x := fun ⟨ρ₁, ρ₂⟩ ↦ by
    have hsign : (Equiv.Perm.sign (emb (ρ₁, ρ₂)) : ℝ) =
        (Equiv.Perm.sign ρ₁ : ℝ) * (Equiv.Perm.sign ρ₂ : ℝ) := by
      simp [emb, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
    have hleft : (basisForm τ).1 x (fun i ↦ (v₀ ∘ π) (emb (ρ₁, ρ₂) (Fin.castAdd k i))) =
        (Equiv.Perm.sign ρ₁ : ℝ) := by
      rw [basisForm_apply τ x (fun i ↦ ((v₀ ∘ π) (emb (ρ₁, ρ₂) (Fin.castAdd k i)) : Fin n → ℝ))]
      have hM : (Matrix.of fun a b ↦ (v₀ ∘ π) (emb (ρ₁, ρ₂) (Fin.castAdd k b)) (τ a)) =
          (1 : Matrix (Fin (n - k)) (Fin (n - k)) ℝ).submatrix id ρ₁ := by
        ext a b
        have happ : app (emb (ρ₁, ρ₂) (Fin.castAdd k b)) = τ (ρ₁ b) := by
          simp [app, hemb_inl]
        simp [Matrix.of_apply, Function.comp_apply, hvp, happ, Matrix.submatrix_apply,
          Matrix.one_apply, Pi.single_apply, hτ_inj.eq_iff]
      rw [hM, Matrix.det_permute', Matrix.det_one, mul_one]
    have hright : α.1 x (fun j ↦ (v₀ ∘ π) (emb (ρ₁, ρ₂) (Fin.natAdd (n - k) j))) =
        (Equiv.Perm.sign ρ₂ : ℝ) * formComponent α σ x := by
      have harg : (fun j ↦ (v₀ ∘ π) (emb (ρ₁, ρ₂) (Fin.natAdd (n - k) j))) =
          (fun j ↦ (Pi.single (σ j) 1 : TangentSpace (torusModel n) x)) ∘ ρ₂ := funext fun j ↦ by
        simp only [Function.comp_apply, hvp]
        have happ : app (emb (ρ₁, ρ₂) (Fin.natAdd (n - k) j)) = σ (ρ₂ j) := by
          simp [app, hemb_inr]
        rw [happ]
      have hperm : α.1 x ((fun j ↦ (Pi.single (σ j) 1 : TangentSpace (torusModel n) x)) ∘ ρ₂) =
          Equiv.Perm.sign ρ₂ •
            α.1 x (fun j ↦ (Pi.single (σ j) 1 : TangentSpace (torusModel n) x)) :=
        (α.1 x).map_perm _ ρ₂
      exact (congrArg (α.1 x) harg).trans (hperm.trans (by rw [Units.smul_def, zsmul_eq_mul]; rfl))
    rw [Units.smul_def, zsmul_eq_mul, hsign, hleft, hright]
    calc
      _ = ((Equiv.Perm.sign ρ₁ : ℝ) * (Equiv.Perm.sign ρ₁ : ℝ)) *
          ((Equiv.Perm.sign ρ₂ : ℝ) * (Equiv.Perm.sign ρ₂ : ℝ)) * formComponent α σ x := by ring
      _ = formComponent α σ x := by rw [sign_mul_self_real, sign_mul_self_real, one_mul, one_mul]
  rw [Finset.sum_congr rfl fun p _ ↦ hterm p, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- The embedding `formCurrent n k : TorusForm n k →ₗ[ℝ] TorusCurrent n k` is injective for
every `k ≤ n`. -/
theorem formCurrent_injective {n k : ℕ} (hk : k ≤ n) :
    Function.Injective (formCurrent n k) := by
  rw [injective_iff_map_eq_zero]; intro α hα
  have hcomp : ∀ σ : Fin k → Fin n, ∀ x, formComponent α σ x = 0 := fun σ ↦ by
    by_cases hσ : Function.Injective σ
    · obtain ⟨τ, s, hs, heval⟩ := wedge_basisForm_eval hk σ hσ α
      let η : TorusForm n (n - k) :=
        smulForm (formComponent α σ) (contMDiff_formComponent α σ) (basisForm τ)
      have h0 : formCurrent n k α η = 0 := by rw [hα, zero_apply]
      rw [formCurrent_apply hk, torusIntegral] at h0
      have htop : ∀ x, topComponent
          (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (by omega)
            (TauCeti.SmoothForm.wedge η α)) x = (s : ℝ) * (formComponent α σ x) ^ 2 := fun x ↦ by
        have hw : (TauCeti.SmoothForm.wedge η α).1 x =
            formComponent α σ x • (TauCeti.SmoothForm.wedge (basisForm τ) α).1 x := by
          ext v; simp only [TauCeti.SmoothForm.wedge_apply, ContinuousAlternatingMap.smul_apply,
            smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [smulForm_apply, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]; ring
        have hc₁ := TauCeti.SmoothForm.cast_apply (I := torusModel n) (M := UnitAddTorus (Fin n))
          (F := ℝ) (show n - k + k = n by omega) (TauCeti.SmoothForm.wedge η α) x
          (fun i ↦ (Pi.single i 1 : Fin n → ℝ))
        have hc₂ := TauCeti.SmoothForm.cast_apply (I := torusModel n) (M := UnitAddTorus (Fin n))
          (F := ℝ) (show n - k + k = n by omega) (TauCeti.SmoothForm.wedge (basisForm τ) α) x
          (fun i ↦ (Pi.single i 1 : Fin n → ℝ))
        have h1 : topComponent
            (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (by omega)
              (TauCeti.SmoothForm.wedge η α)) x =
            formComponent α σ x * topComponent
              (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (by omega)
                (TauCeti.SmoothForm.wedge (basisForm τ) α)) x := by
          change (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q)
            (show n - k + k = n by omega) (TauCeti.SmoothForm.wedge η α)).1 x
              (fun i ↦ (Pi.single i 1 : Fin n → ℝ)) =
            formComponent α σ x * (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q)
              (show n - k + k = n by omega) (TauCeti.SmoothForm.wedge (basisForm τ) α)).1 x
                (fun i ↦ (Pi.single i 1 : Fin n → ℝ))
          rw [hc₁, hc₂, hw, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        rw [h1, heval x]; ring
      simp_rw [htop, integral_const_mul] at h0
      have hs0 : (s : ℝ) ≠ 0 := fun hz ↦ by simp [Int.cast_eq_zero.1 hz] at hs
      have hcont : Continuous fun x ↦ (formComponent α σ x) ^ 2 :=
        (continuous_formComponent α σ).pow 2
      have hae : (fun x ↦ (formComponent α σ x) ^ 2) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _)
          (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))).1
          ((mul_eq_zero.1 h0).resolve_left hs0)
      exact fun x ↦ sq_eq_zero_iff.1
        (congrFun ((hcont.ae_eq_iff_eq volume continuous_const).1 hae) x)
    · intro x; unfold Function.Injective at hσ; push Not at hσ
      rcases hσ with ⟨i, j, hij, hne⟩
      let A : (Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ := α.1 x
      exact A.map_eq_zero_of_eq (fun r ↦ Pi.single (σ r) 1)
        (congrArg (fun a ↦ (Pi.single a (1 : ℝ) : Fin n → ℝ)) hij) hne
  refine TauCeti.SmoothBundleForm.ext fun x v ↦ ?_
  let v' : Fin k → Fin n → ℝ := v
  have hv : v' = fun i ↦ ∑ j : Fin n, v' i j • (Pi.single j (1 : ℝ) : Fin n → ℝ) :=
    funext fun i ↦ funext fun r ↦ by simp [Pi.single_apply]
  let A : (Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ := α.1 x
  change A.toMultilinearMap v' = 0
  rw [hv, A.toMultilinearMap.map_sum_finset]
  exact Finset.sum_eq_zero fun σ _ ↦ by
    rw [MultilinearMap.map_smul_univ, show A.toMultilinearMap (fun i ↦ Pi.single (σ i) 1) = 0
      from hcomp σ x, smul_zero]

private theorem cast_wedge_cast_left {n p₁ p₂ q r : ℕ} (hp : p₁ = p₂) (hr : p₂ + q = r)
    (α : TorusForm n p₁) (β : TorusForm n q) :
    LinearEquiv.cast (R := ℝ) (M := fun m ↦ TorusForm n m) hr
      (TauCeti.SmoothForm.wedge
        (LinearEquiv.cast (R := ℝ) (M := fun m ↦ TorusForm n m) hp α) β) =
    LinearEquiv.cast (R := ℝ) (M := fun m ↦ TorusForm n m) (hp ▸ hr)
      (TauCeti.SmoothForm.wedge α β) := by
  subst hp; rfl

/-- **Stokes' theorem for currents**: for `k < n`, the exterior derivative of the current
associated with a smooth `k`-form `α` is `(-1)^n` times the current of `d α`. -/
theorem extDeriv_formCurrent {n k : ℕ} (hk : k < n) (α : TorusForm n k) :
    extDeriv n k (formCurrent n k α) =
      (-1 : ℝ) ^ n • formCurrent n (k + 1) (TauCeti.mextDerivₗ (torusModel n) k α) := by
  ext η
  rw [extDeriv_apply hk, formCurrent_apply (Nat.le_of_lt hk), smul_apply, formCurrent_apply hk]
  have h1 : n - (k + 1) + k = n - 1 := by omega
  have h2 : n - (k + 1) + 1 = n - k := by omega
  have h3 : n - k + k = n := by omega
  have hstokes := torusIntegral_mextDerivₗ (n := n) (by omega)
    (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) h1
      (TauCeti.SmoothForm.wedge η α))
  rw [TauCeti.SmoothForm.mextDerivₗ_cast (I := torusModel n) (M := UnitAddTorus (Fin n)) (F := ℝ)
      h1, TauCeti.SmoothForm.cast_cast, TauCeti.SmoothForm.mextDerivₗ_wedge, map_add, map_smul,
    TauCeti.SmoothForm.cast_cast, TauCeti.SmoothForm.cast_cast, torusIntegral_add,
    torusIntegral_smul] at hstokes
  rw [cast_wedge_cast_left h2 h3]
  have hpow : (-1 : ℝ) ^ k * -((-1 : ℝ) ^ (n - (k + 1))) = (-1 : ℝ) ^ n := by
    rw [show -((-1 : ℝ) ^ (n - (k + 1))) = (-1 : ℝ) ^ (n - (k + 1) + 1) by rw [pow_succ]; ring,
      ← pow_add]
    congr 1; omega
  have hrel :
      torusIntegral (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (h2 ▸ h3)
        (TauCeti.SmoothForm.wedge (TauCeti.mextDerivₗ (torusModel n) (n - (k + 1)) η) α)) =
      -((-1 : ℝ) ^ (n - (k + 1)) *
        torusIntegral (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (by omega)
          (TauCeti.SmoothForm.wedge η (TauCeti.mextDerivₗ (torusModel n) k α)))) := by linarith
  rw [hrel]; linear_combination hpow *
    torusIntegral (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (by omega)
      (TauCeti.SmoothForm.wedge η (TauCeti.mextDerivₗ (torusModel n) k α)))

/-! ### Pushforward by smooth maps, integer matrices, and trace-fixed currents -/

/-- The pushforward `f_* : TorusCurrent n k →ₗ[ℝ] TorusCurrent n k` along a smooth self-map `f`
of `UnitAddTorus (Fin n)` whose pullback satisfies `C^N` derivative bounds. -/
def pushforward {n k : ℕ}
    (f : UnitAddTorus (Fin n) → UnitAddTorus (Fin n))
    (hf : ContMDiff (torusModel n) (torusModel n) ∞ f)
    (hbd : ∀ N, ∃ N' C, 0 ≤ C ∧
      ∀ (φ : TorusForm n (n - k)) (M : ℝ), FormDerivBound N' M φ →
        FormDerivBound N (C * M) (TauCeti.SmoothForm.mpullback f hf φ)) :
    TorusCurrent n k →ₗ[ℝ] TorusCurrent n k where
  toFun c :=
    { toLinearMap := c.toLinearMap.comp (TauCeti.SmoothForm.mpullback f hf)
      exists_bound := by
        rcases c.exists_bound with ⟨N, C, hC, hc⟩
        rcases hbd N with ⟨N', C', hC', hpb⟩
        refine ⟨N', C * C', mul_nonneg hC hC', fun φ M hφ ↦ ?_⟩
        exact (hc _ _ (hpb φ M hφ)).trans_eq (mul_assoc _ _ _).symm }
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl

@[simp]
theorem pushforward_apply {n k : ℕ}
    (f : UnitAddTorus (Fin n) → UnitAddTorus (Fin n))
    (hf : ContMDiff (torusModel n) (torusModel n) ∞ f)
    (hbd : ∀ N, ∃ N' C, 0 ≤ C ∧
      ∀ (φ : TorusForm n (n - k)) (M : ℝ), FormDerivBound N' M φ →
        FormDerivBound N (C * M) (TauCeti.SmoothForm.mpullback f hf φ))
    (c : TorusCurrent n k) (η : TorusForm n (n - k)) :
    pushforward f hf hbd c η = c (TauCeti.SmoothForm.mpullback f hf η) := (rfl)

/-- The endomorphism of `UnitAddTorus (Fin n)` induced by an integer matrix `A`. -/
def matrixMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    UnitAddTorus (Fin n) → UnitAddTorus (Fin n) :=
  fun x i ↦ ∑ j, A i j • x j

@[simp] theorem matrixMap_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (x : UnitAddTorus (Fin n)) (i : Fin n) :
    matrixMap A x i = ∑ j, A i j • x j := (rfl)

@[simp] theorem matrixMap_one {n : ℕ} :
    matrixMap (1 : Matrix (Fin n) (Fin n) ℤ) = id := by
  funext x i; simp [matrixMap, Matrix.one_apply, ite_smul]

theorem matrixMap_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (x : UnitAddTorus (Fin n)) :
    matrixMap (A * B) x = matrixMap A (matrixMap B x) := by
  funext i
  simp only [matrixMap_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

@[simp] theorem matrixMap_zero_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    matrixMap A 0 = 0 := by
  funext i; simp [matrixMap]

private theorem matrixMap_coe {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (t : Fin n → ℝ) :
    matrixMap A (toTorus t) = toTorus (A.map ((↑) : ℤ → ℝ) *ᵥ t) := by
  funext i
  simp only [matrixMap_apply, toTorus, Matrix.mulVec, dotProduct, Matrix.map_apply,
    ← zsmul_eq_mul, QuotientAddGroup.mk_sum, AddCircle.coe_zsmul]

/-- Every integer matrix induces a smooth self-map of `UnitAddTorus (Fin n)`. -/
theorem contMDiff_matrixMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    ContMDiff (torusModel n) (torusModel n) ∞ (matrixMap A) :=
  contMDiff_pi_iff.2 fun _ ↦
    ContMDiff.sum fun _ _ ↦ (TauCeti.contMDiff_zsmul (I := 𝓘(ℝ)) _).comp contMDiff_apply

private theorem hasMFDerivAt_matrixMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (x : UnitAddTorus (Fin n)) :
    HasMFDerivAt (torusModel n) (torusModel n) (matrixMap A) x
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (A.map ((↑) : ℤ → ℝ)))) := by
  set L := LinearMap.toContinuousLinearMap (Matrix.toLin' (A.map ((↑) : ℤ → ℝ)))
  obtain ⟨t, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe x
  have hcomp : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) (torusModel n) (matrixMap A ∘ toTorus) t L := by
    rw [show matrixMap A ∘ toTorus = toTorus ∘ L from funext (matrixMap_coe A)]
    exact ((AddCircle.hasMFDerivAt_coe_pi 1 (L t)).comp t L.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.id_comp L)
  have hd : MDifferentiableAt (torusModel n) (torusModel n) (matrixMap A) (toTorus t) :=
    (contMDiff_matrixMap A).mdifferentiable (by simp) _
  have h := mfderiv_comp t hd (AddCircle.hasMFDerivAt_coe_pi 1 t).mdifferentiableAt
  rw [hcomp.mfderiv, mfderiv_toTorus] at h
  have h' : mfderiv (torusModel n) (torusModel n) (matrixMap A) (toTorus t) = L := by
    change mfderiv (torusModel n) (torusModel n) (matrixMap A) (toTorus t) ∘L
      ContinuousLinearMap.id ℝ (Fin n → ℝ) = L
    exact h.symm
  exact hd.hasMFDerivAt.congr_mfderiv h'

private theorem mfderiv_matrixMap_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (x : UnitAddTorus (Fin n)) (v : Fin n → ℝ) :
    mfderiv (torusModel n) (torusModel n) (matrixMap A) x v = A.map ((↑) : ℤ → ℝ) *ᵥ v := by
  rw [(hasMFDerivAt_matrixMap A x).mfderiv]; exact Matrix.toLin'_apply _ v

private theorem formDerivBound_mpullback_matrixMap {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (N : ℕ) :
    ∃ N' C, 0 ≤ C ∧
      ∀ (φ : TorusForm n m) (M : ℝ), FormDerivBound N' M φ →
        FormDerivBound N (C * M)
          (TauCeti.SmoothForm.mpullback (matrixMap A) (contMDiff_matrixMap A) φ) := by
  set L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (A.map ((↑) : ℤ → ℝ)))
  set B : ℝ := ∑ r : Fin n, ∑ s : Fin n, |(A r s : ℝ)|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨N, ((n : ℝ) * B) ^ m * (1 + ‖L‖) ^ N, by positivity, fun φ M hφ σ ↦ ?_⟩
  rw [TauCeti.UnitAddTorus.derivBound_iff]
  intro j hj x
  have hcomp :
      (fun y : Fin n → ℝ ↦
        formComponentℂ (TauCeti.SmoothForm.mpullback (matrixMap A) (contMDiff_matrixMap A) φ) σ
          (fun r ↦ (y r : UnitAddCircle))) =
      fun y : Fin n → ℝ ↦ ∑ τ : Fin m → Fin n,
        ((∏ i : Fin m, (A (τ i) (σ i) : ℝ)) : ℂ) • formComponentℂ φ τ (toTorus (L y)) := by
    funext y
    have hreal : formComponent
        (TauCeti.SmoothForm.mpullback (matrixMap A) (contMDiff_matrixMap A) φ) σ (toTorus y) =
        ∑ τ : Fin m → Fin n, (∏ i : Fin m, (A (τ i) (σ i) : ℝ)) *
          formComponent φ τ (toTorus (L y)) := by
      have hmp := TauCeti.SmoothForm.mpullback_apply (matrixMap A) (contMDiff_matrixMap A) φ
        (toTorus y) (fun i ↦ (Pi.single (σ i) 1 : Fin n → ℝ))
      have hvec : (fun i ↦ mfderiv (torusModel n) (torusModel n) (matrixMap A) (toTorus y)
          (Pi.single (σ i) 1)) =
          fun i ↦ ∑ r : Fin n, (A r (σ i) : ℝ) • (Pi.single r (1 : ℝ) : Fin n → ℝ) := by
        funext i
        rw [mfderiv_matrixMap_apply]
        funext r
        simp [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply]
      change (TauCeti.SmoothForm.mpullback (matrixMap A) (contMDiff_matrixMap A) φ).1 (toTorus y)
        (fun i ↦ (Pi.single (σ i) 1 : Fin n → ℝ)) = _
      rw [hmp, hvec, matrixMap_coe]
      let Φ : (Fin n → ℝ) [⋀^Fin m]→L[ℝ] ℝ := φ.1 (toTorus (L y))
      change Φ.toMultilinearMap _ = _
      rw [Φ.toMultilinearMap.map_sum_finset]
      exact Finset.sum_congr rfl fun τ _ ↦ by rw [MultilinearMap.map_smul_univ, smul_eq_mul]; rfl
    change (formComponent (TauCeti.SmoothForm.mpullback (matrixMap A) (contMDiff_matrixMap A) φ)
      σ (toTorus y) : ℂ) = _
    rw [hreal, Complex.ofReal_sum]
    simp only [Complex.ofReal_mul, Complex.ofReal_prod, formComponentℂ_apply, smul_eq_mul]
  have hcd : ∀ τ : Fin m → Fin n, ContDiff ℝ ∞
      (fun y : Fin n → ℝ ↦ formComponentℂ φ τ (toTorus y)) := fun τ ↦
    TauCeti.UnitAddTorus.mem_smoothFunctions.1 (formComponentℂ_mem_smoothFunctions φ τ)
  have hterm_cd : ∀ τ ∈ (Finset.univ : Finset (Fin m → Fin n)), ContDiff ℝ j
      (fun y : Fin n → ℝ ↦ ((∏ i : Fin m, (A (τ i) (σ i) : ℝ)) : ℂ) •
        formComponentℂ φ τ (toTorus (L y))) := fun τ _ ↦
    (((hcd τ).comp L.contDiff).const_smul _).of_le (by simp)
  rw [hcomp, iteratedFDeriv_sum hterm_cd, Finset.sum_apply]
  have hM : 0 ≤ M := (hφ σ).nonneg
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _τ : Fin m → Fin n, B ^ m * ((1 + ‖L‖) ^ N * M) := Finset.sum_le_sum fun τ _ ↦ by
        change ‖iteratedFDeriv ℝ j (((∏ i : Fin m, (A (τ i) (σ i) : ℝ)) : ℂ) •
          ((fun y : Fin n → ℝ ↦ formComponentℂ φ τ (toTorus y)) ∘ L)) x‖ ≤ _
        rw [iteratedFDeriv_const_smul_apply (((hcd τ).comp L.contDiff).of_le (by simp)).contDiffAt,
          norm_smul, norm_prod]
        simp_rw [Complex.norm_real, Real.norm_eq_abs]
        have hprod : ∏ i : Fin m, |(A (τ i) (σ i) : ℝ)| ≤ B ^ m := by
          calc
            _ ≤ ∏ _i : Fin m, B := by
              gcongr with i _
              exact (Finset.single_le_sum (fun s _ ↦ abs_nonneg (A (τ i) s : ℝ))
                (Finset.mem_univ (σ i))).trans
                (Finset.single_le_sum
                  (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ abs_nonneg (A r s : ℝ))
                  (Finset.mem_univ (τ i)))
            _ = B ^ m := by simp
        have hpow : ‖L‖ ^ j ≤ (1 + ‖L‖) ^ N :=
          (pow_le_pow_left₀ (norm_nonneg L) (le_add_of_nonneg_left zero_le_one) j).trans
            (pow_le_pow_right₀ (by linarith [norm_nonneg L]) hj)
        have hder : ‖iteratedFDeriv ℝ j ((fun y ↦ formComponentℂ φ τ (toTorus y)) ∘ L) x‖ ≤
            (1 + ‖L‖) ^ N * M :=
          (L.norm_iteratedFDeriv_comp_right_le (hcd τ) x (i := j) (by simp)).trans <|
            (mul_le_mul ((hφ τ).norm_iteratedFDeriv_le hj (L x)) hpow (by positivity) hM).trans_eq
              (mul_comm _ _)
        exact mul_le_mul hprod hder (norm_nonneg _) (by positivity)
    _ = ((n : ℝ) * B) ^ m * (1 + ‖L‖) ^ N * M := by simp [mul_pow]; ring

/-- Pushforward of a `k`-current on `UnitAddTorus (Fin n)` by an integer matrix `A`. -/
def matrixPushforward {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    TorusCurrent n k →ₗ[ℝ] TorusCurrent n k :=
  pushforward (matrixMap A) (contMDiff_matrixMap A) (formDerivBound_mpullback_matrixMap A)

@[simp]
theorem matrixPushforward_apply {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (c : TorusCurrent n k)
    (η : TorusForm n (n - k)) :
    matrixPushforward A c η =
      c (TauCeti.SmoothForm.mpullback (matrixMap A) (contMDiff_matrixMap A) η) := (rfl)

@[simp]
theorem matrixPushforward_one {n k : ℕ} (c : TorusCurrent n k) :
    matrixPushforward (1 : Matrix (Fin n) (Fin n) ℤ) c = c := by
  ext η; rw [matrixPushforward_apply]; congr 1
  have h1 : TauCeti.SmoothForm.mpullback (matrixMap (1 : Matrix (Fin n) (Fin n) ℤ))
      (contMDiff_matrixMap 1) η = TauCeti.SmoothForm.mpullback id contMDiff_id η :=
    TauCeti.SmoothBundleForm.ext fun _ _ ↦ by simp [matrixMap_one]
  rw [h1, TauCeti.SmoothForm.mpullback_id, LinearMap.id_apply]

theorem matrixPushforward_mul {n k : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (c : TorusCurrent n k) :
    matrixPushforward (A * B) c = matrixPushforward A (matrixPushforward B c) := by
  ext η
  rw [matrixPushforward_apply, matrixPushforward_apply, matrixPushforward_apply]; congr 1
  have hfun : matrixMap (A * B) = matrixMap A ∘ matrixMap B := funext (matrixMap_mul A B)
  have hcomp :
      TauCeti.SmoothForm.mpullback (matrixMap (A * B)) (contMDiff_matrixMap (A * B)) η =
      TauCeti.SmoothForm.mpullback (matrixMap A ∘ matrixMap B)
        ((contMDiff_matrixMap A).comp (contMDiff_matrixMap B)) η :=
    TauCeti.SmoothBundleForm.ext fun x v ↦ by simp only [TauCeti.SmoothForm.mpullback_apply, hfun]
  rw [hcomp, ← TauCeti.SmoothForm.mpullback_mpullback (I := torusModel n) (I' := torusModel n)
    (I'' := torusModel n)]

/-- Naturality of the exterior derivative under pushforward by an integer matrix. -/
theorem extDeriv_matrixPushforward {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (c : TorusCurrent n k) :
    extDeriv n k (matrixPushforward A c) = matrixPushforward A (extDeriv n k c) := by
  by_cases hk : k < n
  · ext η
    rw [extDeriv_apply hk, matrixPushforward_apply, matrixPushforward_apply, extDeriv_apply hk,
      TauCeti.SmoothForm.mpullback_cast, ← TauCeti.SmoothForm.mextDerivₗ_mpullback]
  · rw [extDeriv_of_ge (not_lt.1 hk), extDeriv_of_ge (not_lt.1 hk), map_zero]

/-- Pushforward of a `k`-current on `UnitAddTorus (Fin n)` by scalar multiplication `x ↦ a • x`. -/
def scalarPushforward {n k : ℕ} (a : ℕ) : TorusCurrent n k →ₗ[ℝ] TorusCurrent n k :=
  matrixPushforward ((a : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))

/-- Definitional unfolding of `scalarPushforward` as `matrixPushforward` by `a • 1`. -/
theorem scalarPushforward_def {n k : ℕ} (a : ℕ) :
    scalarPushforward (n := n) (k := k) a =
      matrixPushforward ((a : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) := (rfl)

@[simp] theorem scalarPushforward_one {n k : ℕ} (c : TorusCurrent n k) :
    scalarPushforward 1 c = c := by simp [scalarPushforward]

theorem scalarPushforward_mul {n k : ℕ} (a b : ℕ) (c : TorusCurrent n k) :
    scalarPushforward (a * b) c = scalarPushforward a (scalarPushforward b c) := by
  simp only [scalarPushforward, ← matrixPushforward_mul]
  congr 1; simp [mul_smul]

theorem extDeriv_scalarPushforward {n k : ℕ} (a : ℕ) (c : TorusCurrent n k) :
    extDeriv n k (scalarPushforward a c) = scalarPushforward a (extDeriv n k c) :=
  extDeriv_matrixPushforward _ c

/-- The submodule of `k`-currents on `UnitAddTorus (Fin n)` fixed by `scalarPushforward a` for
all positive integers `a`. -/
def traceFixed (n k : ℕ) : Submodule ℝ (TorusCurrent n k) where
  carrier := {c | ∀ a : ℕ, 0 < a → scalarPushforward a c = c}
  add_mem' hc₁ hc₂ a ha := by rw [map_add, hc₁ a ha, hc₂ a ha]
  zero_mem' _ _ := map_zero _
  smul_mem' _ _ hc a ha := by rw [map_smul, hc a ha]

@[simp] theorem mem_traceFixed {n k : ℕ} {c : TorusCurrent n k} :
    c ∈ traceFixed n k ↔ ∀ a : ℕ, 0 < a → scalarPushforward a c = c := Iff.rfl

/-- The exterior derivative preserves the submodule `traceFixed`. -/
theorem extDeriv_mem_traceFixed {n k : ℕ} {c : TorusCurrent n k} (hc : c ∈ traceFixed n k) :
    extDeriv n k c ∈ traceFixed n (k + 1) := fun a ha ↦ by
  rw [← extDeriv_scalarPushforward, hc a ha]

/-! ### Integration currents: Dirac, function, form-function, and line currents -/

private def ofIntegralPairing {X : Type*} [TopologicalSpace X] [MeasureSpace X] [BorelSpace X]
    {n k : ℕ} (f : X → ℝ) (hf : Integrable f)
    (L : TorusForm n (n - k) →ₗ[ℝ] (X → ℝ)) (hcont : ∀ η, Continuous (L η))
    (C : ℝ) (hC : 0 ≤ C)
    (hbd : ∀ (η : TorusForm n (n - k)) (M : ℝ), FormDerivBound 0 M η → ∀ x, |L η x| ≤ C * M) :
    TorusCurrent n k where
  toLinearMap :=
    { toFun := fun η ↦ ∫ x, f x * L η x
      map_add' := fun η₁ η₂ ↦ by
        simp only [map_add, Pi.add_apply, mul_add]
        have hi : ∀ η, Integrable (fun x ↦ f x * L η x) := fun η ↦ by
          obtain ⟨M, _, hM⟩ := exists_formDerivBound η 0
          simpa [mul_comm] using hf.bdd_mul (hcont η).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hbd η M hM x)
        exact integral_add (hi η₁) (hi η₂)
      map_smul' := fun r η ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm (f _), integral_const_mul] }
  exists_bound := by
    refine ⟨0, (∫ x, |f x|) * C, mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hC,
      fun η M hη ↦ ?_⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    calc
      |∫ x, f x * L η x| ≤ ∫ x, |f x * L η x| := abs_integral_le_integral_abs
      _ ≤ ∫ x, |f x| * (C * M) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (hf.norm.mul_const _)
            (ae_of_all _ fun x ↦ by
              dsimp only; rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hbd η M hη x) (abs_nonneg _))
      _ = (∫ x, |f x|) * C * M := by rw [integral_mul_const, mul_assoc]

/-- The Dirac `n`-current `δ_{x₀}` on `UnitAddTorus (Fin n)` evaluating a `0`-form at `x₀`. -/
def diracCurrent (n : ℕ) (x₀ : UnitAddTorus (Fin n)) : TorusCurrent n n where
  toLinearMap :=
    { toFun := fun η ↦ η.1 x₀ 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exists_bound := by
    refine ⟨0, 1, zero_le_one, fun η M hη ↦ ?_⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
    let σ : Fin (n - n) → Fin n := fun i ↦ (Nat.sub_self n ▸ i).elim0
    have h0 : (0 : Fin (n - n) → TangentSpace (torusModel n) x₀) = fun i ↦ Pi.single (σ i) 1 :=
      funext fun i ↦ (Nat.not_lt_zero i.1 (Nat.sub_self n ▸ i.2)).elim
    rw [h0]; exact abs_formComponent_le hη σ x₀

@[simp] theorem diracCurrent_apply (n : ℕ) (x₀ : UnitAddTorus (Fin n)) (η : TorusForm n (n - n)) :
    diracCurrent n x₀ η = η.1 x₀ 0 := (rfl)

theorem matrixPushforward_diracCurrent (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (x₀ : UnitAddTorus (Fin n)) :
    matrixPushforward A (diracCurrent n x₀) = diracCurrent n (matrixMap A x₀) := by
  ext η
  simp only [matrixPushforward_apply, diracCurrent_apply, TauCeti.SmoothForm.mpullback_apply]
  congr 1; funext _; exact map_zero _

/-- The Dirac current at the origin `0 ∈ UnitAddTorus (Fin n)` is trace-fixed. -/
theorem diracCurrent_zero_mem_traceFixed (n : ℕ) :
    diracCurrent n 0 ∈ traceFixed n n := fun _ _ ↦ by
  rw [scalarPushforward, matrixPushforward_diracCurrent, matrixMap_zero_apply]

/-- The `0`-current on `UnitAddTorus (Fin n)` given by integration against an integrable
function `f`. -/
def fnCurrent (n : ℕ) (f : UnitAddTorus (Fin n) → ℝ) (hf : Integrable f) : TorusCurrent n 0 :=
  ofIntegralPairing f hf
    { toFun := fun η ↦ topComponent η
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun η ↦ continuous_formComponent η id) 1 zero_le_one
    (fun η _ hη x ↦ by simpa [topComponent] using abs_formComponent_le hη id x)

theorem fnCurrent_apply (n : ℕ) (f : UnitAddTorus (Fin n) → ℝ) (hf : Integrable f)
    (η : TorusForm n n) :
    fnCurrent n f hf η = ∫ x, f x * topComponent η x := (rfl)

/-- For a smooth real function `f`, `fnCurrent n f` agrees with `formCurrent n 0 (ofSmoothFn f)`. -/
theorem fnCurrent_eq_formCurrent {n : ℕ} (f : UnitAddTorus (Fin n) → ℝ)
    (hf : ContMDiff (torusModel n) 𝓘(ℝ) ∞ f) :
    fnCurrent n f (hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) =
      formCurrent n 0 (ofSmoothFn f hf) := by
  ext η
  rw [fnCurrent_apply, formCurrent_apply (Nat.zero_le n), torusIntegral]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hc := TauCeti.SmoothForm.cast_apply (I := torusModel n) (M := UnitAddTorus (Fin n)) (F := ℝ)
    (show n - 0 + 0 = n by omega) (TauCeti.SmoothForm.wedge η (ofSmoothFn f hf)) x
    (fun i ↦ (Pi.single i 1 : TangentSpace (torusModel n) x))
  have hw := TauCeti.SmoothForm.wedge_apply_zero_right η (ofSmoothFn f hf) x
    (fun i ↦ (Pi.single i 1 : TangentSpace (torusModel n) x))
  change f x * η.1 x (fun i ↦ (Pi.single i 1 : TangentSpace (torusModel n) x)) =
    (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (show n - 0 + 0 = n by omega)
      (TauCeti.SmoothForm.wedge η (ofSmoothFn f hf))).1 x
        (fun i ↦ (Pi.single i 1 : TangentSpace (torusModel n) x))
  rw [hc]
  exact (hw.trans (by rw [ofSmoothFn_apply, mul_comm])).symm

private def formFnCurrentAux (n k : ℕ) (hk : k ≤ n) (f : UnitAddTorus (Fin n) → ℝ)
    (hf : Integrable f) (α : TorusForm n k) : TorusCurrent n k :=
  ofIntegralPairing f hf
    { toFun := fun η ↦ topComponent (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q)
        (by omega) (TauCeti.SmoothForm.wedge η α))
      map_add' := fun _ _ ↦ by
        simp only [map_add, LinearMap.add_apply, topComponent, formComponent_add]
      map_smul' := fun _ _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, topComponent,
          formComponent_smul] }
    (fun _ ↦ continuous_formComponent _ id)
    ((n.factorial : ℝ) * (exists_formDerivBound α 0).choose)
    (mul_nonneg (Nat.cast_nonneg _) (exists_formDerivBound α 0).choose_spec.1)
    (fun _ _ hη x ↦ abs_topComponent_wedge_le hk hη (exists_formDerivBound α 0).choose_spec.2 x)

/-- The `k`-current on `UnitAddTorus (Fin n)` given by integrating `f · (η ∧ α)` against the Haar
measure for an integrable function `f` and smooth `k`-form `α` (`0` if `n < k`). -/
def formFnCurrent (n k : ℕ) (f : UnitAddTorus (Fin n) → ℝ) (hf : Integrable f)
    (α : TorusForm n k) : TorusCurrent n k :=
  if hk : k ≤ n then formFnCurrentAux n k hk f hf α else 0

theorem formFnCurrent_apply {n k : ℕ} (hk : k ≤ n) (f : UnitAddTorus (Fin n) → ℝ)
    (hf : Integrable f) (α : TorusForm n k) (η : TorusForm n (n - k)) :
    formFnCurrent n k f hf α η =
      ∫ x, f x * topComponent (LinearEquiv.cast (R := ℝ) (M := fun q ↦ TorusForm n q) (by omega)
        (TauCeti.SmoothForm.wedge η α)) x := by
  simp only [formFnCurrent, hk, ↓reduceDIte]; rfl

/-- Integration `1`-current along the horizontal circle `z₂ = 0` on `𝕋²` with integrable
weight `f`. -/
def horizLineCurrent (f : UnitAddCircle → ℝ) (hf : Integrable f) : TorusCurrent 2 1 :=
  ofIntegralPairing f hf
    { toFun := fun η z₁ ↦ formComponent η (fun _ ↦ 0) ![z₁, 0]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun η ↦ (continuous_formComponent η (fun _ ↦ 0)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const]))
    1 zero_le_one (fun η _ hη z₁ ↦ by simpa using abs_formComponent_le hη (fun _ ↦ 0) ![z₁, 0])

@[simp] theorem horizLineCurrent_apply (f : UnitAddCircle → ℝ) (hf : Integrable f)
    (η : TorusForm 2 1) :
    horizLineCurrent f hf η = ∫ z₁ : UnitAddCircle, f z₁ * formComponent η (fun _ ↦ 0) ![z₁, 0] :=
  (rfl)

/-- Integration `1`-current along the vertical circle `z₁ = 0` on `𝕋²` with integrable
weight `f`. -/
def vertLineCurrent (f : UnitAddCircle → ℝ) (hf : Integrable f) : TorusCurrent 2 1 :=
  ofIntegralPairing f hf
    { toFun := fun η z₂ ↦ formComponent η (fun _ ↦ 1) ![0, z₂]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun η ↦ (continuous_formComponent η (fun _ ↦ 1)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]))
    1 zero_le_one (fun η _ hη z₂ ↦ by simpa using abs_formComponent_le hη (fun _ ↦ 1) ![0, z₂])

@[simp] theorem vertLineCurrent_apply (f : UnitAddCircle → ℝ) (hf : Integrable f)
    (η : TorusForm 2 1) :
    vertLineCurrent f hf η = ∫ z₂ : UnitAddCircle, f z₂ * formComponent η (fun _ ↦ 1) ![0, z₂] :=
  (rfl)

end TorusCurrent

end MeasureTheory

end
