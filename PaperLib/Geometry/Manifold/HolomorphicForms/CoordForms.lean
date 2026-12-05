module

public import PaperLib.Geometry.Manifold.HolomorphicForms.Basic

import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Geometry.Manifold.DeRham.NormedSpace

/-!
# Coordinate Forms and Logarithmic Differentials on `ℂⁿ`

Coordinate `p`-forms `dZ_I` (`ComplexManifold.coordDiffAlt`, `ComplexManifold.coordDiffForm`),
global coordinate expansion and holomorphy criterion on `ℂⁿ`
(`TauCeti.SmoothForm.eq_sum_smul_coordDiffForm`, `TauCeti.SmoothForm.isHolomorphic_iff_coordCoeff`,
`ComplexManifold.holomorphicFormOfCoords`), the algebraic complex torus
`ComplexManifold.complexTorus n = (ℂ*)ⁿ`, logarithmic coordinate `p`-differentials
`ComplexManifold.logCoordForm`, and logarithmic presentation of holomorphic `p`-forms on `(ℂ*)ⁿ`,
proved under standard Lean axioms.

## Main declarations

- `ComplexManifold.{coordDiffAlt,coordDiffAlt_def,coordDiffAlt_apply,coordDiffAlt_apply_basis}`,
  `ComplexManifold.{sum_smul_coordDiffAlt_apply_basis,coordDiffAlt_isOfType}`,
  `ComplexManifold.{coordDiffForm,coordDiffForm_def,coordDiffForm_apply,
  coordDiffForm_isHolomorphic}`.
- `TauCeti.SmoothForm.{eq_sum_smul_coordDiffForm,isHolomorphic_iff_coordCoeff}`,
  `ComplexManifold.{isSmoothForm_sum_coordDiffAlt,holomorphicFormOfCoords,
  holomorphicFormOfCoords_apply}`.
- `ComplexManifold.{complexTorus,complexTorus_def,mem_complexTorus,isOpen_complexTorus}`,
  `ComplexManifold.{logCoordForm,logCoordForm_def,logCoordForm_apply}`,
  `TauCeti.SmoothForm.IsHolomorphic.eq_sum_logCoordForm_on_complexTorus`.
-/

public section

noncomputable section

open Complex Topology TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Finset Manifold Matrix TauCeti.ComplexManifold

namespace ComplexManifold

private def evalFormCLM (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {p : ℕ} (v : Fin p → E) :
    (E [⋀^Fin p]→L[ℝ] F) →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := (· v)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (∏ i : Fin p, ‖v i‖) fun α ↦ (α.le_opNorm v).trans (le_of_eq (mul_comm _ _))

/-- Constant coordinate alternating `p`-form `dZ_I` on `ℂⁿ = (Fin n → ℂ)`. -/
def coordDiffAlt (n : ℕ) {p : ℕ} (I : Fin p ↪o Fin n) : (Fin n → ℂ) [⋀^Fin p]→L[ℝ] ℂ :=
  (ContinuousAlternatingMap.basisForm (Pi.basisFun ℂ (Fin n)) I).restrictScalars ℝ

theorem coordDiffAlt_def (n : ℕ) {p : ℕ} (I : Fin p ↪o Fin n) : coordDiffAlt n I =
    (ContinuousAlternatingMap.basisForm (Pi.basisFun ℂ (Fin n)) I).restrictScalars ℝ := by rfl

@[grind =] theorem coordDiffAlt_apply (n : ℕ) {p : ℕ} (I : Fin p ↪o Fin n)
    (v : Fin p → (Fin n → ℂ)) :
    coordDiffAlt n I v = (Matrix.of fun i j : Fin p ↦ v j (I i)).det := by
  rw [coordDiffAlt_def, ContinuousAlternatingMap.coe_restrictScalars,
    ContinuousAlternatingMap.basisForm_apply]; rfl

@[simp] theorem coordDiffAlt_apply_basis (n : ℕ) {p : ℕ} (I J : Fin p ↪o Fin n) :
    coordDiffAlt n I (fun j ↦ Pi.single (J j) (1 : ℂ)) = if I = J then 1 else 0 := by
  rw [coordDiffAlt_def, ContinuousAlternatingMap.coe_restrictScalars]
  simpa using ContinuousAlternatingMap.basisForm_apply_basisTuple (Pi.basisFun ℂ (Fin n)) I J

/-- Evaluating a linear combination of coordinate alternating `p`-forms on a coordinate basis
tuple extracts the corresponding coefficient. -/
theorem sum_smul_coordDiffAlt_apply_basis (n : ℕ) {p : ℕ}
    (c : (Fin p ↪o Fin n) → ℂ) (J : Fin p ↪o Fin n) :
    (∑ I : Fin p ↪o Fin n, c I • coordDiffAlt n I) (fun j ↦ Pi.single (J j) (1 : ℂ)) =
      c J := by
  simp [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]

/-- Every constant coordinate `p`-form `dZ_I` has pointwise bidegree `(p, 0)`. -/
theorem coordDiffAlt_isOfType (n : ℕ) {p : ℕ} (I : Fin p ↪o Fin n) :
    (coordDiffAlt n I).IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin n → ℂ)) p 0 :=
  ContinuousAlternatingMap.restrictScalars_isOfType _

/-- Global smooth coordinate `p`-form `dZ_I` on `Fin n → ℂ`. -/
def coordDiffForm (n : ℕ) {p : ℕ} (I : Fin p ↪o Fin n) :
    SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ p :=
  ⟨fun _ ↦ coordDiffAlt n I, (isSmoothForm_modelSpace_iff.mpr contDiff_const).mem_smoothBundleForms⟩

theorem coordDiffForm_def (n : ℕ) {p : ℕ} (I : Fin p ↪o Fin n) :
    (coordDiffForm n I).1 = fun _ ↦ coordDiffAlt n I := by rfl

@[grind =] theorem coordDiffForm_apply (n : ℕ) {p : ℕ} (I : Fin p ↪o Fin n) (z : Fin n → ℂ)
    (v : Fin p → (Fin n → ℂ)) :
    (coordDiffForm n I).1 z v = (Matrix.of fun i j : Fin p ↦ v j (I i)).det := by
  rw [coordDiffForm_def]; exact coordDiffAlt_apply n I v

private lemma roughForm_inChartAt_normedSpace {n p : ℕ}
    (η : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ p) (z : Fin n → ℂ) :
    RoughForm.inChartAt (I := 𝓘(ℝ, Fin n → ℂ)) η.1 z = η.1 := by funext w; ext v; simp

/-- Every constant coordinate `p`-form `dZ_I` on `ℂⁿ` is holomorphic. -/
theorem coordDiffForm_isHolomorphic (n : ℕ) {p : ℕ} (I : Fin p ↪o Fin n) :
    (coordDiffForm n I).IsHolomorphic := by
  have htype : (coordDiffForm n I).IsOfType (ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) p 0 :=
    SmoothForm.isOfType_iff_forall.2 ⟨rfl, fun _ ↦ by
      rw [toEndomorphism_ofComplexManifold]; exact coordDiffAlt_isOfType n I⟩
  refine (SmoothForm.isHolomorphic_def _).2 ⟨htype, Subtype.ext <| funext fun z ↦ ?_⟩
  simp only [Submodule.coe_zero, Pi.zero_apply]
  rw [htype.delBar_apply_eq_zero_iff_inChartAt z, roughForm_inChartAt_normedSpace]
  exact differentiableAt_const (𝕜 := ℂ) (coordDiffAlt n I)

end ComplexManifold

open ComplexManifold

namespace TauCeti.SmoothForm

/-- Coordinate expansion of any `(p, 0)` smooth form on `ℂⁿ`. -/
theorem eq_sum_smul_coordDiffForm {n p : ℕ}
    {η : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ p}
    (hη : η.IsOfType (ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) p 0) (z : Fin n → ℂ) :
    η.1 z = ∑ I : Fin p ↪o Fin n,
      η.1 z (fun j ↦ Pi.single (I j) (1 : ℂ)) • coordDiffAlt n I := by
  have hz := hη.apply z; rw [toEndomorphism_ofComplexManifold] at hz
  have hexp := ContinuousAlternatingMap.eq_sum_basisForm_restrictScalars (Pi.basisFun ℂ (Fin n)) hz
  change (η.1 z : (Fin n → ℂ) [⋀^Fin p]→L[ℝ] ℂ) = _
  conv_lhs => rw [hexp]
  refine Finset.sum_congr rfl fun I _ ↦ ?_; simp only [Pi.basisFun_apply, coordDiffAlt_def]; rfl

/-- A smooth `p`-form on `ℂⁿ` is holomorphic iff it has bidegree `(p, 0)` and every coordinate
coefficient `z ↦ η.1 z (fun j ↦ Pi.single (I j) 1)` is entire. -/
theorem isHolomorphic_iff_coordCoeff {n p : ℕ}
    (η : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ p) :
    η.IsHolomorphic ↔
      η.IsOfType (ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) p 0 ∧
        ∀ I : Fin p ↪o Fin n,
          Differentiable ℂ (fun z ↦ η.1 z (fun j ↦ Pi.single (I j) (1 : ℂ))) := by
  constructor
  · intro hη; refine ⟨hη.isOfType, fun I z ↦ ?_⟩
    have hdz := (hη.isOfType.delBar_apply_eq_zero_iff_inChartAt z).1
      (by rw [hη.delBar_eq_zero]; rfl)
    rw [roughForm_inChartAt_normedSpace] at hdz
    exact (evalFormCLM (Fin n → ℂ) ℂ (fun j ↦ Pi.single (I j) (1 : ℂ))).differentiableAt.comp z hdz
  · intro ⟨htype, hdiff⟩
    refine (SmoothForm.isHolomorphic_def _).2 ⟨htype, Subtype.ext <| funext fun z ↦ ?_⟩
    simp only [Submodule.coe_zero, Pi.zero_apply]
    rw [htype.delBar_apply_eq_zero_iff_inChartAt z, roughForm_inChartAt_normedSpace,
      show (η.1 : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin p]→L[ℝ] ℂ) = fun w ↦
          ∑ I : Fin p ↪o Fin n, η.1 w (fun j ↦ Pi.single (I j) (1 : ℂ)) • coordDiffAlt n I
        from funext fun w ↦ eq_sum_smul_coordDiffForm htype w]
    exact DifferentiableAt.fun_sum (fun I _ ↦ (hdiff I z).smul_const (coordDiffAlt n I))

end TauCeti.SmoothForm

namespace ComplexManifold

/-- A linear combination of `coordDiffAlt` with entire coefficients is smooth on `ℂⁿ`. -/
theorem isSmoothForm_sum_coordDiffAlt {n p : ℕ} (g : (Fin p ↪o Fin n) → (Fin n → ℂ) → ℂ)
    (hg : ∀ I, Differentiable ℂ (g I)) :
    IsSmoothForm 𝓘(ℝ, Fin n → ℂ) ∞ (fun z ↦ ∑ I : Fin p ↪o Fin n, g I z • coordDiffAlt n I) :=
  isSmoothForm_modelSpace_iff.mpr <| ContDiff.sum fun I _ ↦
    ((Differentiable.contDiff_of_finiteDimensional (hg I) (n := ∞)).restrict_scalars ℝ).smul
      contDiff_const

/-- Build a global holomorphic `p`-form on `ℂⁿ` from entire coordinate coefficient functions. -/
def holomorphicFormOfCoords {n p : ℕ} (g : (Fin p ↪o Fin n) → (Fin n → ℂ) → ℂ)
    (hg : ∀ I, Differentiable ℂ (g I)) : HolomorphicForm (Fin n → ℂ) (Fin n → ℂ) ℂ p :=
  let φ : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ p :=
    ⟨fun z ↦ ∑ I : Fin p ↪o Fin n, g I z • coordDiffAlt n I,
      (isSmoothForm_sum_coordDiffAlt g hg).mem_smoothBundleForms⟩
  ⟨φ, by
    rw [mem_holomorphicForm, SmoothForm.isHolomorphic_iff_coordCoeff]
    refine ⟨SmoothForm.isOfType_iff_forall.2 ⟨rfl, fun z ↦ ?_⟩, fun I ↦ ?_⟩
    · rw [toEndomorphism_ofComplexManifold]
      change (∑ J : Fin p ↪o Fin n, g J z • coordDiffAlt n J).IsOfType
        (Complex.I • ContinuousLinearMap.id ℝ (Fin n → ℂ)) p 0
      rw [ContinuousAlternatingMap.isOfType_iff]; refine ⟨rfl, ?_⟩
      simp only [map_sum, map_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun J _ ↦ by
        rw [(coordDiffAlt_isOfType n J).alternatingDerivation_eq, smul_comm]
    · rw [show (fun z ↦ φ.1 z (fun j ↦ Pi.single (I j) (1 : ℂ))) = g I from funext fun z ↦ by
        exact sum_smul_coordDiffAlt_apply_basis n (fun J ↦ g J z) I]
      exact hg I⟩

@[simp, grind =] theorem holomorphicFormOfCoords_apply {n p : ℕ}
    (g : (Fin p ↪o Fin n) → (Fin n → ℂ) → ℂ) (hg : ∀ I, Differentiable ℂ (g I)) (z : Fin n → ℂ) :
    (holomorphicFormOfCoords g hg).1.1 z =
      ∑ I : Fin p ↪o Fin n, g I z • coordDiffAlt n I := by rfl

/-- The algebraic complex torus `(ℂ*)ⁿ` inside `ℂⁿ = (Fin n → ℂ)`. -/
def complexTorus (n : ℕ) : Set (Fin n → ℂ) := {z | ∀ j : Fin n, z j ≠ 0}

theorem complexTorus_def (n : ℕ) : complexTorus n = {z | ∀ j : Fin n, z j ≠ 0} := by rfl

@[simp, grind =] theorem mem_complexTorus {n : ℕ} {z : Fin n → ℂ} :
    z ∈ complexTorus n ↔ ∀ j : Fin n, z j ≠ 0 := by rfl

/-- The complex torus `(ℂ*)ⁿ` is open in `ℂⁿ`. -/
theorem isOpen_complexTorus (n : ℕ) : IsOpen (complexTorus n) := by
  rw [show complexTorus n = ⋂ j : Fin n, {z : Fin n → ℂ | z j ≠ 0} from by ext z; simp]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_ne.preimage (continuous_apply j)

/-- Elementary logarithmic coordinate `p`-differential `dZ_I / Z_I` at `z : Fin n → ℂ`. -/
def logCoordForm (n : ℕ) {p : ℕ} (I : Fin p ↪o Fin n) (z : Fin n → ℂ) :
    (Fin n → ℂ) [⋀^Fin p]→L[ℝ] ℂ := (∏ k : Fin p, z (I k))⁻¹ • coordDiffAlt n I

theorem logCoordForm_def (n : ℕ) {p : ℕ} (I : Fin p ↪o Fin n) (z : Fin n → ℂ) :
    logCoordForm n I z = (∏ k : Fin p, z (I k))⁻¹ • coordDiffAlt n I := by rfl

@[grind =] theorem logCoordForm_apply (n : ℕ) {p : ℕ} (I : Fin p ↪o Fin n) (z : Fin n → ℂ)
    (v : Fin p → (Fin n → ℂ)) :
    logCoordForm n I z v =
      (∏ k : Fin p, z (I k))⁻¹ * (Matrix.of fun i j : Fin p ↦ v j (I i)).det := by
  simp [logCoordForm_def, coordDiffAlt_apply]

end ComplexManifold

namespace TauCeti.SmoothForm

/-- Logarithmic presentation of any holomorphic `p`-form `η` on `ℂⁿ` over `(ℂ*)ⁿ`. -/
theorem IsHolomorphic.eq_sum_logCoordForm_on_complexTorus {n p : ℕ}
    {η : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ p} (hη : η.IsHolomorphic) :
    let f : (Fin p ↪o Fin n) → (Fin n → ℂ) → ℂ :=
      fun I z ↦ (∏ k : Fin p, z (I k)) * η.1 z (fun j ↦ Pi.single (I j) (1 : ℂ))
    (∀ I, Differentiable ℂ (f I)) ∧ (∀ I z (k : Fin p), z (I k) = 0 → f I z = 0) ∧
      (∀ z ∈ complexTorus n, η.1 z = ∑ I : Fin p ↪o Fin n, f I z • logCoordForm n I z) := by
  intro f; have hcoeff := (isHolomorphic_iff_coordCoeff η).1 hη
  refine ⟨fun I ↦ (by fun_prop : Differentiable ℂ fun z : Fin n → ℂ ↦ ∏ k : Fin p, z (I k)).mul
      (hcoeff.2 I),
    fun I z k hk ↦ by dsimp only [f]; rw [Finset.prod_eq_zero (Finset.mem_univ k) hk, zero_mul],
    fun z hz ↦ ?_⟩
  rw [eq_sum_smul_coordDiffForm hη.isOfType z]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hprod_ne : (∏ k : Fin p, z (I k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ ↦ (mem_complexTorus.1 hz) (I k)
  rw [logCoordForm_def, smul_smul]; dsimp only [f]; congr 1; field_simp [hprod_ne]

end TauCeti.SmoothForm
