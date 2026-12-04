/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.HermitianForm
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerAlgebra
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom

import PaperLib.Geometry.ComplexGeometricAnalysis.DDbarStokes
import PaperLib.Geometry.Symplectic.Cohomology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis

/-!
# The Real $dd^c$ Operator on Forms, Stokes Symmetry without Closedness, and Gauduchon Drift

Analytic and differential-geometric infrastructure for the linear Gauduchon operator
$f \mapsto \frac{1}{2} d d^c(f \Theta)$ and its formal $L^2$-adjoint on Hermitian manifolds
under standard Lean axioms:

1. **Real $dd^c$-wedge and Gauduchon rescaling**: `HermitianManifold.realDDcWedge`,
   `HermitianManifold.realDDcWedge_ofFunction_one`, `HermitianManifold.funSMulₗ_wedgePow`,
   `HermitianManifold.isGauduchon_iff_realDDcWedge_eq_zero`, `HermitianManifold.smoothRootReal`,
   and `HermitianManifold.isGauduchon_funSMulₗ_smoothRootReal_iff`.
2. **Stokes symmetry without $d\Theta = 0$**:
   `HermitianManifold.funSMul_realDDcWedge_sub_mem_exactForms` and
   `HermitianManifold.integralTopForm_funSMul_realDDcWedge_eq` for `(m, m)`-forms `Θ`
   (specialized to `σ^m`).
3. **Gauduchon torsion drift**: `HermitianManifold.gauduchonDrift`,
   `HermitianManifold.contMDiff_gauduchonDrift`, and
   `HermitianManifold.topFormRatio_realIDelDelBar_wedge_eq` (`m! * ((1/2) Δ φ + dφ(drift))`).
4. **Top-form pairing non-degeneracy**:
   `HermitianManifold.eq_zero_of_forall_integralTopForm_funSMul_eq_zero` and
   `HermitianManifold.realDDcWedge_wedgePow_eq_zero_iff_forall_integral`.
-/

public section
noncomputable section

open Bundle CovariantDerivative FiberBundle Finset MeasureTheory Module Set TauCeti
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold Topology
open scoped TauCeti.ComplexManifold

open SmoothAlmostComplexStructure

namespace HermitianManifold

/-! ### 1. The Real $dd^c$-Wedge Operator and Gauduchon Conformal Rescaling -/

section RealDDcWedge

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The real second-order differential operator
`(f, Θ) ↦ (1/2) d (Re (d^c ((f • Θ)_ℂ)))` on real smooth `k`-forms `Θ` and smooth real
functions `f`. Its complexification equals `i ∂ ∂̄ ((f • Θ)_ℂ)`. -/
def realDDcWedge {k : ℕ} (Θ : SmoothForm 𝓘(ℝ, E) M ℝ k)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : SmoothForm 𝓘(ℝ, E) M ℝ (k + 2) :=
  (2⁻¹ : ℝ) • mextDerivₗ 𝓘(ℝ, E) (k + 1)
    (SmoothForm.mapCoeff Complex.reCLM
      ((ofComplexManifold E M).dC
        (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.funSMulₗ f Θ))))

variable {E}

/-- Definitional formula for `HermitianManifold.realDDcWedge`. -/
theorem realDDcWedge_def {k : ℕ} (Θ : SmoothForm 𝓘(ℝ, E) M ℝ k)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    realDDcWedge E Θ f = (2⁻¹ : ℝ) • mextDerivₗ 𝓘(ℝ, E) (k + 1)
      (SmoothForm.mapCoeff Complex.reCLM ((ofComplexManifold E M).dC
        (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.funSMulₗ f Θ)))) := by rw [realDDcWedge]

/-- `realDDcWedge` vanishes when its form argument is zero. -/
@[simp] theorem realDDcWedge_zero_left {k : ℕ} (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    realDDcWedge E (0 : SmoothForm 𝓘(ℝ, E) M ℝ k) f = 0 := by simp [realDDcWedge]

/-- `realDDcWedge` vanishes when its scalar function argument is zero. -/
@[simp] theorem realDDcWedge_zero_right {k : ℕ} (Θ : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    realDDcWedge E Θ (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = 0 := by
  rw [realDDcWedge_def, show SmoothForm.funSMulₗ (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) Θ = 0 by
    ext x v; simp [SmoothForm.coe_funSMulₗ]]; simp

/-- Additivity of `realDDcWedge` in its form argument. -/
theorem realDDcWedge_add_left {k : ℕ} (Θ₁ Θ₂ : SmoothForm 𝓘(ℝ, E) M ℝ k)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    realDDcWedge E (Θ₁ + Θ₂) f = realDDcWedge E Θ₁ f + realDDcWedge E Θ₂ f := by
  simp only [realDDcWedge_def, map_add, smul_add]

/-- Real scalar homogeneity of `realDDcWedge` in its form argument. -/
theorem realDDcWedge_smul_left {k : ℕ} (c : ℝ) (Θ : SmoothForm 𝓘(ℝ, E) M ℝ k)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    realDDcWedge E (c • Θ) f = c • realDDcWedge E Θ f := by
  simp only [realDDcWedge_def, map_smul, LinearMap.map_smul_of_tower]; rw [smul_comm]

/-- Additivity of `realDDcWedge` in its scalar function argument. -/
theorem realDDcWedge_add_right {k : ℕ} (Θ : SmoothForm 𝓘(ℝ, E) M ℝ k)
    (f g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    realDDcWedge E Θ (f + g) = realDDcWedge E Θ f + realDDcWedge E Θ g := by
  rw [realDDcWedge_def, show SmoothForm.funSMulₗ (f + g) Θ = SmoothForm.funSMulₗ f Θ +
    SmoothForm.funSMulₗ g Θ by ext x v; simp [SmoothForm.coe_funSMulₗ, add_smul]]
  simp only [realDDcWedge_def, map_add, smul_add]

/-- Real scalar homogeneity of `realDDcWedge` in its scalar function argument. -/
theorem realDDcWedge_smul_right {k : ℕ} (Θ : SmoothForm 𝓘(ℝ, E) M ℝ k) (c : ℝ)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    realDDcWedge E Θ (c • f) = c • realDDcWedge E Θ f := by
  rw [realDDcWedge_def, show SmoothForm.funSMulₗ (c • f) Θ = c • SmoothForm.funSMulₗ f Θ by
    ext x v; simp [SmoothForm.coe_funSMulₗ, mul_smul]]
  simp only [realDDcWedge_def, map_smul, LinearMap.map_smul_of_tower]; rw [smul_comm]

/-- On the constant unit `0`-form, `realDDcWedge` recovers `TauCeti.realIDelDelBar`. -/
@[simp] theorem realDDcWedge_ofFunction_one (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    realDDcWedge E (SmoothForm.ofFunction (1 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)) f =
      realIDelDelBar E f := by
  rw [realDDcWedge_def, show SmoothForm.funSMulₗ f
    (SmoothForm.ofFunction (1 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)) = SmoothForm.ofFunction f by
      ext x v; simp [SmoothForm.coe_funSMulₗ, SmoothForm.coe_ofFunction],
    realIDelDelBar_def, realHalfDC_def, SmoothForm.mextDerivₗ_smul]

private lemma mapCoeff_ofReal_mapCoeff_re_dC {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.mapCoeff Complex.reCLM
      ((ofComplexManifold E M).dC (SmoothForm.mapCoeff Complex.ofRealCLM α))) =
      (ofComplexManifold E M).dC (SmoothForm.mapCoeff Complex.ofRealCLM α) := by
  let αC := SmoothForm.mapCoeff Complex.ofRealCLM α
  have hconj : SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) αC = αC := by ext x v; simp [αC]
  have hdC_conj : SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      ((ofComplexManifold E M).dC αC) = (ofComplexManifold E M).dC αC := by
    rw [mapCoeff_conj_dC, hconj]
  ext x v; have hpt := congrArg (fun η : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1) ↦ η.1 x v) hdC_conj
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply] at hpt ⊢; exact Complex.conj_eq_iff_re.mp hpt

/-- Complexification of `realDDcWedge E Θ f` as `(1/2) d d^c ((f • Θ)_ℂ)`. -/
theorem mapCoeff_ofReal_realDDcWedge_eq_half_d_dC {k : ℕ} (Θ : SmoothForm 𝓘(ℝ, E) M ℝ k)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mapCoeff Complex.ofRealCLM (realDDcWedge E Θ f) =
      (2⁻¹ : ℝ) • mextDerivₗ 𝓘(ℝ, E) (k + 1) ((ofComplexManifold E M).dC
        (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.funSMulₗ f Θ))) := by
  rw [realDDcWedge_def, map_smul, ← SmoothForm.mextDerivₗ_mapCoeff, mapCoeff_ofReal_mapCoeff_re_dC]

/-- **Complexification bridge**: `ι_ℂ (realDDcWedge E Θ f) = i ∂ ∂̄ ((f • Θ)_ℂ)`. -/
theorem mapCoeff_ofReal_realDDcWedge {k : ℕ} (Θ : SmoothForm 𝓘(ℝ, E) M ℝ k)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mapCoeff Complex.ofRealCLM (realDDcWedge E Θ f) =
      Complex.I • (ofComplexManifold E M).del ((ofComplexManifold E M).delBar
        (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.funSMulₗ f Θ))) := by
  rw [mapCoeff_ofReal_realDDcWedge_eq_half_d_dC, mextDerivₗ_dC_ofComplexManifold, ← smul_assoc]
  congr 1; rw [Complex.real_smul]; push_cast; ring

private lemma mapCoeff_ofReal_injective {k : ℕ} :
    Function.Injective (SmoothForm.mapCoeff Complex.ofRealCLM :
      SmoothForm 𝓘(ℝ, E) M ℝ k → SmoothForm 𝓘(ℝ, E) M ℂ k) := fun α β h ↦ by
  ext x v; simpa only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
    Complex.ofReal_inj] using congrArg (fun η : SmoothForm 𝓘(ℝ, E) M ℂ k ↦ η.1 x v) h

/-- Wedge powers pull out smooth scalar factors raised to the power: `(f • φ)^m = f^m • φ^m`. -/
theorem funSMulₗ_wedgePow {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I 1 M'] {k : ℕ} (f : C^∞⟮I, M'; 𝓘(ℝ, ℝ), ℝ⟯)
    (φ : SmoothForm I M' ℝ k) (m : ℕ) :
    (SmoothForm.funSMulₗ f φ).wedgePow m = SmoothForm.funSMulₗ (f ^ m) (φ.wedgePow m) := by
  ext x v; simp only [SmoothForm.wedgePow_apply, SmoothForm.coe_funSMulₗ,
    ContinuousAlternatingMap.wedgePow_smul, ContMDiffMap.coe_pow, Pi.pow_apply]

private lemma isHermitian_funSMul_of_pos {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    {f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hf_pos : ∀ x, 0 < f x) :
    SmoothTwoForm.IsHermitian E (SmoothForm.funSMulₗ f σ) :=
  SmoothTwoForm.isHermitian_iff.mpr ⟨SmoothTwoForm.invariant_iff.mpr fun x u v ↦ by
      have h := SmoothTwoForm.invariant_iff.mp (SmoothTwoForm.isRealOneOne_iff.mp hσ.isRealOneOne)
        x u v
      simpa [SmoothBundleForm.eval₂_apply, SmoothForm.coe_funSMulₗ] using congrArg (f x * ·) h,
    SmoothTwoForm.tames_iff.mpr fun x v hv ↦ by
      simpa [SmoothBundleForm.eval₂_apply, SmoothForm.coe_funSMulₗ] using
        mul_pos (hf_pos x) (SmoothTwoForm.tames_iff.mp hσ.tames x v hv)⟩

/-- Multiplying a smooth `2`-form by an everywhere strictly positive smooth function preserves
and reflects the Hermitian property. -/
theorem isHermitian_funSMulₗ_iff_of_pos {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    {f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hf_pos : ∀ x, 0 < f x) :
    SmoothTwoForm.IsHermitian E (SmoothForm.funSMulₗ f σ) ↔ σ.IsHermitian E := by
  refine ⟨fun h ↦ ?_, fun h ↦ isHermitian_funSMul_of_pos h hf_pos⟩
  let finv : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ (f x)⁻¹, f.contMDiff.inv₀ fun x ↦ (hf_pos x).ne'⟩
  have hcancel : SmoothForm.funSMulₗ finv (SmoothForm.funSMulₗ f σ) = σ := by
    ext x v; simp only [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [show finv x = (f x)⁻¹ from rfl, ← mul_assoc, inv_mul_cancel₀ (hf_pos x).ne', one_mul]
  rw [← hcancel]; exact isHermitian_funSMul_of_pos h fun x ↦ inv_pos.mpr (hf_pos x)

/-- Characterization of `IsGauduchon` for a conformally rescaled form `f • σ` in terms of
`realDDcWedge E (σ.wedgePow m) (f ^ m)` in complex dimension `m + 1` (including `m = 0`). -/
theorem isGauduchon_iff_realDDcWedge_eq_zero {m : ℕ} (hdim : Module.finrank ℂ E = m + 1)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hf_pos : ∀ x, 0 < f x) :
    SmoothTwoForm.IsGauduchon E hdim (SmoothForm.funSMulₗ f σ) ↔
      σ.IsHermitian E ∧ realDDcWedge E (σ.wedgePow m) (f ^ m) = 0 := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℂ E)
  rw [SmoothTwoForm.isGauduchon_iff, isHermitian_funSMulₗ_iff_of_pos hf_pos]
  refine and_congr_right fun _ ↦ ?_; rw [show (m + 1) - 1 = m from rfl, funSMulₗ_wedgePow]
  exact ⟨fun h0 ↦ mapCoeff_ofReal_injective
      (by rw [mapCoeff_ofReal_realDDcWedge_eq_half_d_dC, h0, smul_zero, map_zero]),
    fun h0 ↦ (smul_eq_zero.mp ((mapCoeff_ofReal_realDDcWedge_eq_half_d_dC _ _).symm.trans
      (by rw [h0, map_zero]))).resolve_left (by norm_num)⟩

/-- Characterization of `σ.IsGauduchon E hdim` in terms of `realDDcWedge E (σ.wedgePow m) 1`. -/
theorem isGauduchon_self_iff_realDDcWedge_eq_zero {m : ℕ} (hdim : Module.finrank ℂ E = m + 1)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} :
    σ.IsGauduchon E hdim ↔
      σ.IsHermitian E ∧ realDDcWedge E (σ.wedgePow m) (1 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = 0 := by
  have h1 : SmoothForm.funSMulₗ 1 σ = σ := by ext x v; simp [SmoothForm.coe_funSMulₗ]
  simpa only [h1, one_pow] using isGauduchon_iff_realDDcWedge_eq_zero hdim (σ := σ)
    (f := (1 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)) (fun _ ↦ zero_lt_one)

/-- In complex dimension `1` (`m = 0`), every positive conformal rescaling `f • σ` of a
Hermitian `2`-form `σ` is Gauduchon. -/
theorem isGauduchon_funSMulₗ_iff_of_finrank_eq_one (hdim : Module.finrank ℂ E = 1)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hf_pos : ∀ x, 0 < f x) :
    SmoothTwoForm.IsGauduchon E hdim (SmoothForm.funSMulₗ f σ) ↔ σ.IsHermitian E := by
  rw [isGauduchon_iff_realDDcWedge_eq_zero hdim hf_pos, pow_zero]
  have h0 : σ.wedgePow 0 = SmoothForm.ofFunction (1 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) := by
    ext x v; simp [SmoothForm.wedgePow_apply, SmoothForm.coe_ofFunction]
  rw [h0, realDDcWedge_ofFunction_one, show (1 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) =
    ContMDiffMap.const 1 from rfl, realIDelDelBar_const]; simp

section SmoothRootReal

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']

/-- Smooth `m`-th root `x ↦ exp(m⁻¹ * log (g x))` of an everywhere positive smooth real
function `g`. -/
def smoothRootReal (g : C^∞⟮I, M'; 𝓘(ℝ, ℝ), ℝ⟯) (hg_pos : ∀ x, 0 < g x) (m : ℕ) :
    C^∞⟮I, M'; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x ↦ Real.exp ((m : ℝ)⁻¹ * Real.log (g x)), by
    have hlog : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ Real.log (g x)) := fun x ↦
      ((Real.contDiffOn_log.contDiffAt
        (isOpen_compl_singleton.mem_nhds (hg_pos x).ne')).contMDiffAt).comp x (g.contMDiff x)
    exact Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hlog)⟩

/-- Definitional formula for `HermitianManifold.smoothRootReal`. -/
theorem smoothRootReal_def (g : C^∞⟮I, M'; 𝓘(ℝ, ℝ), ℝ⟯) (hg_pos : ∀ x, 0 < g x) (m : ℕ) :
    (smoothRootReal g hg_pos m : M' → ℝ) = fun x ↦ Real.exp ((m : ℝ)⁻¹ * Real.log (g x)) := by
  rw [smoothRootReal]; rfl

/-- Pointwise evaluation of `HermitianManifold.smoothRootReal`. -/
@[simp, grind =] theorem smoothRootReal_apply (g : C^∞⟮I, M'; 𝓘(ℝ, ℝ), ℝ⟯)
    (hg_pos : ∀ x, 0 < g x) (m : ℕ) (x : M') :
    smoothRootReal g hg_pos m x = Real.exp ((m : ℝ)⁻¹ * Real.log (g x)) := by
  rw [smoothRootReal]; rfl

/-- Strict positivity of `HermitianManifold.smoothRootReal` at every point. -/
theorem smoothRootReal_pos (g : C^∞⟮I, M'; 𝓘(ℝ, ℝ), ℝ⟯) (hg_pos : ∀ x, 0 < g x) (m : ℕ) (x : M') :
    0 < smoothRootReal g hg_pos m x := Real.exp_pos _

/-- Raising `smoothRootReal g hg_pos m` to the `m`-th power recovers `g` whenever `1 ≤ m`. -/
@[simp] theorem smoothRootReal_pow (g : C^∞⟮I, M'; 𝓘(ℝ, ℝ), ℝ⟯) (hg_pos : ∀ x, 0 < g x) {m : ℕ}
    (hm : 1 ≤ m) : smoothRootReal g hg_pos m ^ m = g := by
  ext x; simp only [ContMDiffMap.coe_pow, Pi.pow_apply, smoothRootReal_apply, ← Real.exp_nat_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul,
    Real.exp_log (hg_pos x)]

end SmoothRootReal

/-- In complex dimension `m + 1` with `1 ≤ m`, rescaling `σ` by `g ^ (1/m)` produces a
Gauduchon form if and only if `σ` is Hermitian and `realDDcWedge E (σ.wedgePow m) g = 0`. -/
theorem isGauduchon_funSMulₗ_smoothRootReal_iff {m : ℕ} (hdim : Module.finrank ℂ E = m + 1)
    (hm : 1 ≤ m) {σ : SmoothTwoForm 𝓘(ℝ, E) M} {g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hg_pos : ∀ x, 0 < g x) :
    SmoothTwoForm.IsGauduchon E hdim (SmoothForm.funSMulₗ (smoothRootReal g hg_pos m) σ) ↔
      σ.IsHermitian E ∧ realDDcWedge E (σ.wedgePow m) g = 0 := by
  rw [isGauduchon_iff_realDDcWedge_eq_zero hdim (smoothRootReal_pos g hg_pos m),
    smoothRootReal_pow g hg_pos hm]

end RealDDcWedge

/-! ### 2. Boundaryless Integration by Parts for `realDDcWedge` without `dΘ = 0` -/

section StokesNoClosed

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The complexification of `σ^m` has pure bidegree `(m, m)` for every `J_M`-invariant smooth
real `2`-form `σ`. -/
theorem isOfType_wedgePow_of_invariant {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.Invariant (ofComplexManifold E M)) (m : ℕ) : (SmoothForm.mapCoeff Complex.ofRealCLM
      (σ.wedgePow m)).IsOfType (ofComplexManifold E M) m m := by
  rw [← SmoothTwoForm.wedgeProd_const σ m]; exact SmoothTwoForm.wedgeProd_isOfType fun _ ↦ hσ

/-- The complexification of `σ^m` has pure bidegree `(m, m)` for every smooth Hermitian
`2`-form `σ`. -/
theorem isOfType_wedgePow_of_isHermitian {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (m : ℕ) :
    (SmoothForm.mapCoeff Complex.ofRealCLM (σ.wedgePow m)).IsOfType (ofComplexManifold E M) m m :=
  isOfType_wedgePow_of_invariant (SmoothTwoForm.isRealOneOne_iff.mp hσ.isRealOneOne) m

section SmoothFormHelpers

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']

private lemma funSMulₗ_sub [IsManifold I 1 M'] {a : ℕ} (f : C^∞⟮I, M'; 𝓘(ℝ, ℝ), ℝ⟯)
    (α β : SmoothForm I M' ℝ a) :
    SmoothForm.funSMulₗ f (α - β) = SmoothForm.funSMulₗ f α - SmoothForm.funSMulₗ f β := by
  ext x v; simp [SmoothForm.coe_funSMulₗ]

private lemma mextDerivₗ_funSMulₗ [IsManifold I 2 M'] {l : ℕ} (h : C^∞⟮I, M'; 𝓘(ℝ, ℝ), ℝ⟯)
    (ξ : SmoothForm I M' ℝ l) : mextDerivₗ I l (SmoothForm.funSMulₗ h ξ) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm I M' ℝ) (by omega : 0 + 1 + l = l + 1)
        (SmoothForm.wedge (mextDerivₗ I 0 (SmoothForm.ofFunction h)) ξ) +
      SmoothForm.funSMulₗ h (mextDerivₗ I l ξ) := by
  ext x v; rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    mextDerivₗ_apply, SmoothForm.cast_apply, SmoothForm.coe_wedge, SmoothForm.coe_funSMulₗ,
    mextDerivₗ_apply, SmoothForm.coe_funSMulₗ, mextDerivₗ_apply]
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  change mextDeriv (fun y ↦ h y • ξ.1 y) x v = _
  rw [TauCeti.mextDeriv_fun_smul (h.contMDiff.mdifferentiable (by simp) x)
    (ξ.mdifferentiableAt x) v, SmoothForm.coe_ofFunction]

private lemma mextDerivₗ_cast [IsManifold I 2 M'] {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {a b : ℕ} (h : a = b) (φ : SmoothForm I M' F' a) :
    mextDerivₗ I b (LinearEquiv.cast (R := ℝ) (M := SmoothForm I M' F') h φ) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm I M' F') (congrArg (· + 1) h)
        (mextDerivₗ I a φ) := by subst h; rfl

private lemma funSMulₗ_cast [IsManifold I 1 M'] {a b : ℕ} (h : a = b)
    (f : C^∞⟮I, M'; 𝓘(ℝ, ℝ), ℝ⟯) (φ : SmoothForm I M' ℝ a) :
    SmoothForm.funSMulₗ f (LinearEquiv.cast (R := ℝ) (M := SmoothForm I M' ℝ) h φ) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm I M' ℝ) h (SmoothForm.funSMulₗ f φ) := by
  subst h; rfl

end SmoothFormHelpers

private abbrev mulC : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ

private lemma mapCoeff_ofReal_wedge {k l : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℝ k)
    (β : SmoothForm 𝓘(ℝ, E) M ℝ l) : SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.wedge α β) =
      SmoothForm.wedgeWith mulC (SmoothForm.mapCoeff Complex.ofRealCLM α)
        (SmoothForm.mapCoeff Complex.ofRealCLM β) := by
  rw [SmoothForm.wedge_def, SmoothForm.mapCoeff_wedgeWith_mapCoeff,
    SmoothForm.mapCoeff_wedgeWith_eq_postcomp]
  rw [show (ContinuousLinearMap.postcomp ℝ Complex.ofRealCLM).comp (ContinuousLinearMap.mul ℝ ℝ) =
    mulC.bilinearComp Complex.ofRealCLM Complex.ofRealCLM by ext; simp]

private lemma dC_cast {k l : ℕ} (h : k = l) (φ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (ofComplexManifold E M).dC (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) h φ) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) (congrArg (· + 1) h)
        ((ofComplexManifold E M).dC φ) := by subst h; rfl

private lemma mapCoeff_ofReal_funSMul {k : ℕ} (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (Θ : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.funSMulₗ f Θ) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) (by omega : 0 + k = k)
        (SmoothForm.wedgeWith mulC (SmoothForm.mapCoeff Complex.ofRealCLM
          (SmoothForm.ofFunction f)) (SmoothForm.mapCoeff Complex.ofRealCLM Θ)) := by
  have hfw : SmoothForm.funSMulₗ f Θ = LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
      (by omega : 0 + k = k) (SmoothForm.wedge (SmoothForm.ofFunction f) Θ) := by
    ext x v; rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      SmoothForm.cast_apply, SmoothForm.coe_wedge, RoughForm.wedge_def, SmoothForm.coe_ofFunction,
      RoughForm.wedgeWith_flip, RoughForm.wedgeWith_apply_zero_right]
    simp only [RoughForm.ofFunction_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', zero_mul, pow_zero, one_smul]; congr 1
  rw [hfw, SmoothForm.mapCoeff_cast, mapCoeff_ofReal_wedge]

private lemma pairedWedge_sub_left' {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {a b : ℕ} (μ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (hμ : Continuous (Function.uncurry fun x y ↦ μ x y))
    (α₁ α₂ : V [⋀^Fin a]→L[ℝ] ℂ) (β : V [⋀^Fin b]→L[ℝ] ℂ) :
    ContinuousAlternatingMap.pairedWedge μ hμ (α₁ - α₂) β =
      ContinuousAlternatingMap.pairedWedge μ hμ α₁ β -
        ContinuousAlternatingMap.pairedWedge μ hμ α₂ β := by
  rw [sub_eq_add_neg, ContinuousAlternatingMap.pairedWedge_add_left, ← neg_one_smul ℝ α₂,
    ContinuousAlternatingMap.pairedWedge_smul_left, neg_one_smul, sub_eq_add_neg]

private lemma pairedWedge_sub_right' {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {a b : ℕ} (μ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) (hμ : Continuous (Function.uncurry fun x y ↦ μ x y))
    (α : V [⋀^Fin a]→L[ℝ] ℂ) (β₁ β₂ : V [⋀^Fin b]→L[ℝ] ℂ) :
    ContinuousAlternatingMap.pairedWedge μ hμ α (β₁ - β₂) =
      ContinuousAlternatingMap.pairedWedge μ hμ α β₁ -
        ContinuousAlternatingMap.pairedWedge μ hμ α β₂ := by
  rw [sub_eq_add_neg, ContinuousAlternatingMap.pairedWedge_add_right, ← neg_one_smul ℝ β₂,
    ContinuousAlternatingMap.pairedWedge_smul_right, neg_one_smul, sub_eq_add_neg]

private lemma dC_wedgeWith_zero_left {k : ℕ} (f : SmoothForm 𝓘(ℝ, E) M ℂ 0)
    (Θ : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    (ofComplexManifold E M).dC (SmoothForm.wedgeWith mulC f Θ) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) (by omega : 1 + k = 0 + k + 1)
        (SmoothForm.wedgeWith mulC ((ofComplexManifold E M).dC f) Θ) +
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) (by omega : 0 + (k + 1) = 0 + k + 1)
        (SmoothForm.wedgeWith mulC f ((ofComplexManifold E M).dC Θ)) := by
  let J := ofComplexManifold E M
  have hμ₁ : ∀ (c : ℂ) a b, mulC (c • a) b = c • mulC a b := fun _ _ _ ↦ by simp [mulC, mul_assoc]
  have hμ₂ : ∀ (c : ℂ) a b, mulC a (c • b) = c • mulC a b := fun _ _ _ ↦ by
    simp [mulC, mul_left_comm]
  have hdel := J.del_wedgeWith hμ₁ hμ₂ f Θ; have hdelBar := J.delBar_wedgeWith hμ₁ hμ₂ f Θ
  simp only [pow_zero, one_smul] at hdel hdelBar; ext x w
  rw [dC_apply, SmoothForm.smul_toRoughForm, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply,
    hdelBar, hdel, SmoothForm.add_toRoughForm, SmoothForm.add_toRoughForm,
    SmoothForm.add_toRoughForm, Pi.add_apply, Pi.add_apply, Pi.add_apply]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.add_apply, SmoothForm.cast_apply, SmoothForm.coe_wedgeWith,
    RoughForm.wedgeWith_apply']
  rw [dC_apply, dC_apply, SmoothForm.smul_toRoughForm, SmoothForm.smul_toRoughForm,
    Submodule.coe_sub, Submodule.coe_sub, Pi.smul_apply, Pi.smul_apply, Pi.sub_apply, Pi.sub_apply,
    ContinuousAlternatingMap.pairedWedge_smul_left_of_map_smul _ _ (hμ₁ Complex.I),
    ContinuousAlternatingMap.pairedWedge_smul_right_of_map_smul _ _ (hμ₂ Complex.I),
    pairedWedge_sub_left', pairedWedge_sub_right', ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.sub_apply]
  have hcast : w ∘ Fin.cast (by omega : 0 + 1 + k = 0 + k + 1) =
      w ∘ Fin.cast (by omega : 1 + k = 0 + k + 1) := rfl
  rw [hcast]; simp only [smul_eq_mul]; ring

private lemma du_wedge_halfDC_sub_complexify (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∃ (α₂₀ α₀₂ : SmoothForm 𝓘(ℝ, E) M ℂ 2),
      α₂₀.IsOfType (ofComplexManifold E M) 2 0 ∧ α₀₂.IsOfType (ofComplexManifold E M) 0 2 ∧
      SmoothForm.mapCoeff Complex.ofRealCLM
        (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E v) -
          SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction v)) (realHalfDC E u)) =
        α₂₀ + α₀₂ := by
  let J := ofComplexManifold E M
  have hμ₁ : ∀ (c : ℂ) a b, mulC (c • a) b = c • mulC a b := fun _ _ _ ↦ by simp [mulC, mul_assoc]
  have hμ₂ : ∀ (c : ℂ) a b, mulC a (c • b) = c • mulC a b := fun _ _ _ ↦ by
    simp [mulC, mul_left_comm]
  let fu := SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction u)
  let fv := SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction v)
  have hd (s : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : SmoothForm.mapCoeff Complex.ofRealCLM
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction s)) =
      J.del (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction s)) +
        J.delBar (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction s)) := by
    rw [← SmoothForm.mextDerivₗ_mapCoeff, ← J.del_add_delBar_eq_mextDerivₗ]
  have hdC (s : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : SmoothForm.mapCoeff Complex.ofRealCLM
      (realHalfDC E s) = (-(2 : ℂ)⁻¹ * Complex.I) • J.del (SmoothForm.mapCoeff Complex.ofRealCLM
        (SmoothForm.ofFunction s)) + ((2 : ℂ)⁻¹ * Complex.I) • J.delBar (SmoothForm.mapCoeff
          Complex.ofRealCLM (SmoothForm.ofFunction s)) := by
    rw [mapCoeff_ofReal_realHalfDC, dC_apply]; ext x w
    simp only [SmoothForm.smul_toRoughForm, Submodule.coe_sub, Submodule.coe_add, Pi.smul_apply,
      Pi.sub_apply, Pi.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, Complex.real_smul,
      smul_eq_mul]; push_cast; ring
  have hcomm_11 (η ξ : SmoothForm 𝓘(ℝ, E) M ℂ 1) :
      SmoothForm.wedgeWith mulC ξ η = -SmoothForm.wedgeWith mulC η ξ := by
    ext x w; have hw := SmoothForm.wedgeWith_comm mulC (fun a b ↦ mul_comm a b) ξ η x w
    rw [show w ∘ Fin.cast (Nat.add_comm 1 1) = w from funext fun i ↦ by fin_cases i <;> rfl,
      pow_one, neg_one_smul] at hw; simpa using hw
  refine ⟨(-Complex.I) • SmoothForm.wedgeWith mulC (J.del fu) (J.del fv),
    Complex.I • SmoothForm.wedgeWith mulC (J.delBar fu) (J.delBar fv),
    (((SmoothForm.isOfType_zero_zero fu J).del).wedgeWith hμ₁ hμ₂
      ((SmoothForm.isOfType_zero_zero fv J).del)).smul _,
    (((SmoothForm.isOfType_zero_zero fu J).delBar).wedgeWith hμ₁ hμ₂
      ((SmoothForm.isOfType_zero_zero fv J).delBar)).smul _, ?_⟩
  rw [map_sub, mapCoeff_ofReal_wedge, mapCoeff_ofReal_wedge, hd u, hd v, hdC u, hdC v]
  simp only [map_add, LinearMap.add_apply, SmoothForm.wedgeWith_bilinearRestrictScalars_smul_right]
  change (((-(2 : ℂ)⁻¹ * Complex.I) • SmoothForm.wedgeWith mulC (J.del fu) (J.del fv) +
        (-(2 : ℂ)⁻¹ * Complex.I) • SmoothForm.wedgeWith mulC (J.delBar fu) (J.del fv)) +
        (((2 : ℂ)⁻¹ * Complex.I) • SmoothForm.wedgeWith mulC (J.del fu) (J.delBar fv) +
          ((2 : ℂ)⁻¹ * Complex.I) • SmoothForm.wedgeWith mulC (J.delBar fu) (J.delBar fv))) -
      (((-(2 : ℂ)⁻¹ * Complex.I) • SmoothForm.wedgeWith mulC (J.del fv) (J.del fu) +
        (-(2 : ℂ)⁻¹ * Complex.I) • SmoothForm.wedgeWith mulC (J.delBar fv) (J.del fu)) +
        (((2 : ℂ)⁻¹ * Complex.I) • SmoothForm.wedgeWith mulC (J.del fv) (J.delBar fu) +
          ((2 : ℂ)⁻¹ * Complex.I) • SmoothForm.wedgeWith mulC (J.delBar fv) (J.delBar fu))) = _
  rw [hcomm_11 (J.del fu) (J.del fv), hcomm_11 (J.del fu) (J.delBar fv),
    hcomm_11 (J.delBar fu) (J.del fv), hcomm_11 (J.delBar fu) (J.delBar fv)]
  ext x w; simp only [Submodule.coe_sub, Submodule.coe_add, SmoothForm.smul_toRoughForm,
    SmoothForm.neg_toRoughForm, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, smul_eq_mul]; ring

private lemma du_wedge_dC_sub_wedge_eq_zero [FiniteDimensional ℂ E] {m : ℕ}
    (hm : Module.finrank ℂ E = m + 1) (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    {Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m)}
    (hΘ_type : (SmoothForm.mapCoeff Complex.ofRealCLM Θ).IsOfType (ofComplexManifold E M) m m) :
    SmoothForm.wedgeWith mulC (SmoothForm.wedgeWith mulC
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction u)))
        ((ofComplexManifold E M).dC
          (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction v))))
        (SmoothForm.mapCoeff Complex.ofRealCLM Θ) -
      SmoothForm.wedgeWith mulC (SmoothForm.wedgeWith mulC
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction v)))
        ((ofComplexManifold E M).dC
          (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction u))))
        (SmoothForm.mapCoeff Complex.ofRealCLM Θ) = 0 := by
  obtain ⟨α₂₀, α₀₂, h₂₀, h₀₂, hdiff⟩ := du_wedge_halfDC_sub_complexify u v
  have hμ₁ : ∀ (c : ℂ) a b, mulC (c • a) b = c • mulC a b := fun _ _ _ ↦ by simp [mulC, mul_assoc]
  have hμ₂ : ∀ (c : ℂ) a b, mulC a (c • b) = c • mulC a b := fun _ _ _ ↦ by
    simp [mulC, mul_left_comm]
  have hz : SmoothForm.wedgeWith mulC (α₂₀ + α₀₂) (SmoothForm.mapCoeff Complex.ofRealCLM Θ) =
      0 := by rw [LinearMap.map_add₂,
    (h₂₀.wedgeWith hμ₁ hμ₂ hΘ_type).eq_zero_of_finrank_lt_left (by omega),
    (h₀₂.wedgeWith hμ₁ hμ₂ hΘ_type).eq_zero_of_finrank_lt_right (by omega), add_zero]
  rw [← hdiff, map_sub, mapCoeff_ofReal_wedge, mapCoeff_ofReal_wedge, mapCoeff_ofReal_realHalfDC,
    mapCoeff_ofReal_realHalfDC, ← SmoothForm.mextDerivₗ_mapCoeff, ← SmoothForm.mextDerivₗ_mapCoeff,
    LinearMap.map_sub₂] at hz
  simp only [LinearMap.map_smul, LinearMap.smul_apply] at hz; rw [← smul_sub] at hz
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num : (2⁻¹ : ℝ) ≠ 0)

private lemma dg_wedge_dC_theta_add_eq_zero [FiniteDimensional ℂ E] {m : ℕ}
    (hm : Module.finrank ℂ E = m + 1) (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    {Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m)}
    (hΘ_type : (SmoothForm.mapCoeff Complex.ofRealCLM Θ).IsOfType (ofComplexManifold E M) m m) :
    SmoothForm.wedgeWith mulC
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction g)))
        ((ofComplexManifold E M).dC (SmoothForm.mapCoeff Complex.ofRealCLM Θ)) +
      SmoothForm.wedgeWith mulC ((ofComplexManifold E M).dC
          (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction g)))
        (mextDerivₗ 𝓘(ℝ, E) (2 * m) (SmoothForm.mapCoeff Complex.ofRealCLM Θ)) = 0 := by
  let J := ofComplexManifold E M
  let gC := SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction g)
  let ΘC := SmoothForm.mapCoeff Complex.ofRealCLM Θ
  have hμ₁ : ∀ (c : ℂ) a b, mulC (c • a) b = c • mulC a b := fun _ _ _ ↦ by simp [mulC, mul_assoc]
  have hμ₂ : ∀ (c : ℂ) a b, mulC a (c • b) = c • mulC a b := fun _ _ _ ↦ by
    simp [mulC, mul_left_comm]
  have hg_type : gC.IsOfType J 0 0 := SmoothForm.isOfType_zero_zero gC J
  have hz20 : SmoothForm.wedgeWith mulC (J.del gC) (J.del ΘC) = 0 :=
    (hg_type.del.wedgeWith hμ₁ hμ₂ hΘ_type.del).eq_zero_of_finrank_lt_left (by omega)
  have hz02 : SmoothForm.wedgeWith mulC (J.delBar gC) (J.delBar ΘC) = 0 :=
    (hg_type.delBar.wedgeWith hμ₁ hμ₂ hΘ_type.delBar).eq_zero_of_finrank_lt_right (by omega)
  ext x w; change (SmoothForm.wedgeWith mulC (mextDerivₗ 𝓘(ℝ, E) 0 gC) (J.dC ΘC) +
    SmoothForm.wedgeWith mulC (J.dC gC) (mextDerivₗ 𝓘(ℝ, E) (2 * m) ΘC)).1 x w = 0
  rw [mextDerivₗ_eq_del_add_delBar_ofComplexManifold gC,
    mextDerivₗ_eq_del_add_delBar_ofComplexManifold ΘC, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply',
    SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply', dC_apply, dC_apply,
    SmoothForm.smul_toRoughForm, SmoothForm.smul_toRoughForm, Submodule.coe_sub,
    Submodule.coe_sub, Pi.smul_apply, Pi.smul_apply, Pi.sub_apply, Pi.sub_apply]
  change (ContinuousAlternatingMap.pairedWedge mulC mulC.continuous₂
        ((J.del gC).1 x + (J.delBar gC).1 x) (Complex.I • ((J.delBar ΘC).1 x - (J.del ΘC).1 x)) +
      ContinuousAlternatingMap.pairedWedge mulC mulC.continuous₂ (Complex.I • ((J.delBar gC).1 x -
        (J.del gC).1 x)) ((J.del ΘC).1 x + (J.delBar ΘC).1 x)) w = 0
  rw [ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.pairedWedge_smul_right_of_map_smul _ _ (hμ₂ Complex.I),
    ContinuousAlternatingMap.pairedWedge_smul_left_of_map_smul _ _ (hμ₁ Complex.I),
    ContinuousAlternatingMap.pairedWedge_add_left, ContinuousAlternatingMap.pairedWedge_add_right,
    pairedWedge_sub_right', pairedWedge_sub_right', pairedWedge_sub_left', pairedWedge_sub_left']
  have h20' : ContinuousAlternatingMap.pairedWedge mulC mulC.continuous₂ ((J.del gC).1 x)
      ((J.del ΘC).1 x) w = 0 := by
    simpa [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply']
      using congrArg (fun ξ : SmoothForm 𝓘(ℝ, E) M ℂ _ ↦ ξ.1 x w) hz20
  have h02' : ContinuousAlternatingMap.pairedWedge mulC mulC.continuous₂ ((J.delBar gC).1 x)
      ((J.delBar ΘC).1 x) w = 0 := by
    simpa [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply']
      using congrArg (fun ξ : SmoothForm 𝓘(ℝ, E) M ℂ _ ↦ ξ.1 x w) hz02
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply, h20', h02', smul_eq_mul]; ring

private lemma mapCoeff_ofReal_funSMulₗ {k : ℕ} (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ k) : SmoothForm.mapCoeff Complex.ofRealCLM
      (SmoothForm.funSMulₗ f α) = SmoothForm.funSMulₗ f (SmoothForm.mapCoeff Complex.ofRealCLM α) :=
  by ext x v; simp [SmoothForm.coe_funSMulₗ]

private lemma cast_wedgeWith_ofReal_ofFunction_left {k : ℕ}
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (α : SmoothForm 𝓘(ℝ, E) M ℂ k) :
    LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) (Nat.zero_add k)
      (SmoothForm.wedgeWith mulC (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction f))
        α) = SmoothForm.funSMulₗ f α := by
  ext x v; rw [SmoothForm.cast_apply, SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply,
    SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply',
    ContinuousAlternatingMap.pairedWedge_apply_zero_left]
  rw [show (v ∘ Fin.cast (Nat.zero_add k)) ∘ Fin.cast (Nat.zero_add k).symm = v from rfl]
  simp [SmoothForm.coe_ofFunction, Complex.real_smul]

private lemma wedgeWith_cast_right_apply {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup F₃]
    [NormedSpace ℝ F₃] (μ : F₁ →L[ℝ] F₂ →L[ℝ] F₃) {a b b' : ℕ} (hb : b = b')
    (α : SmoothForm 𝓘(ℝ, E) M F₁ a) (β : SmoothForm 𝓘(ℝ, E) M F₂ b) (x : M)
    (v : Fin (a + b') → TangentSpace 𝓘(ℝ, E) x) :
    (SmoothForm.wedgeWith μ α
      (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M F₂) hb β)).1 x v =
      (SmoothForm.wedgeWith μ α β).1 x (v ∘ Fin.cast (congrArg (a + ·) hb)) := by subst hb; rfl

private lemma wedgeWith_assoc_right_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : F →L[ℝ] F →L[ℝ] F) (hμ : ∀ a b c, μ (μ a b) c = μ a (μ b c))
    {k l m : ℕ} (φ : SmoothForm 𝓘(ℝ, E) M F k) (ψ : SmoothForm 𝓘(ℝ, E) M F l)
    (χ : SmoothForm 𝓘(ℝ, E) M F m) (x : M) (v : Fin (k + (l + m)) → TangentSpace 𝓘(ℝ, E) x) :
    (SmoothForm.wedgeWith μ φ (SmoothForm.wedgeWith μ ψ χ)).1 x v =
      (SmoothForm.wedgeWith μ (SmoothForm.wedgeWith μ φ ψ) χ).1 x
        (v ∘ Fin.cast (Nat.add_assoc k l m)) :=
  (SmoothForm.wedgeWith_assoc_apply μ μ μ μ hμ φ ψ χ x (v ∘ Fin.cast (Nat.add_assoc k l m))).symm

private lemma dC_mapCoeff_ofReal_funSMul {k : ℕ} (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (Θ : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    (ofComplexManifold E M).dC (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.funSMulₗ f Θ)) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℂ) (by omega : 1 + k = k + 1)
        (SmoothForm.wedgeWith mulC ((ofComplexManifold E M).dC
          (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction f)))
          (SmoothForm.mapCoeff Complex.ofRealCLM Θ)) +
      SmoothForm.funSMulₗ f
        ((ofComplexManifold E M).dC (SmoothForm.mapCoeff Complex.ofRealCLM Θ)) := by
  rw [mapCoeff_ofReal_funSMul, dC_cast, dC_wedgeWith_zero_left, map_add, SmoothForm.cast_cast,
    SmoothForm.cast_cast]
  exact congrArg (_ + ·) (cast_wedgeWith_ofReal_ofFunction_left f _)

private lemma funSMul_realDDcWedge_term1_eval {m : ℕ}
    (f g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m)) (x : M)
    (v : Fin (2 * (m + 1)) → TangentSpace 𝓘(ℝ, E) x) :
    (SmoothForm.mapCoeff Complex.ofRealCLM (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
      (by omega : 0 + 1 + (2 * m + 1) = 2 * (m + 1))
      (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction g)) ((2⁻¹ : ℝ) •
        SmoothForm.mapCoeff Complex.reCLM ((ofComplexManifold E M).dC (SmoothForm.mapCoeff
          Complex.ofRealCLM (SmoothForm.funSMulₗ f Θ))))))).1 x v =
      ((2⁻¹ : ℝ) : ℂ) * (SmoothForm.wedgeWith mulC (SmoothForm.wedgeWith mulC
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction g)))
          ((ofComplexManifold E M).dC (SmoothForm.mapCoeff Complex.ofRealCLM
            (SmoothForm.ofFunction f)))) (SmoothForm.mapCoeff Complex.ofRealCLM Θ)).1 x
          (v ∘ Fin.cast (by omega : 0 + 1 + 1 + 2 * m = 2 * (m + 1))) +
        ((2⁻¹ : ℝ) : ℂ) * (f x : ℂ) * (SmoothForm.wedgeWith mulC (mextDerivₗ 𝓘(ℝ, E) 0
          (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction g)))
          ((ofComplexManifold E M).dC (SmoothForm.mapCoeff Complex.ofRealCLM Θ))).1 x
          (v ∘ Fin.cast (by omega : 0 + 1 + (2 * m + 1) = 2 * (m + 1))) := by
  let dg := mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction g))
  let dΘ := (ofComplexManifold E M).dC (SmoothForm.mapCoeff Complex.ofRealCLM Θ)
  rw [SmoothForm.mapCoeff_cast, SmoothForm.cast_apply, mapCoeff_ofReal_wedge,
    ← SmoothForm.mextDerivₗ_mapCoeff, map_smul, mapCoeff_ofReal_mapCoeff_re_dC,
    dC_mapCoeff_ofReal_funSMul, LinearMap.map_smul, LinearMap.map_add, SmoothForm.smul_toRoughForm,
    SmoothForm.add_toRoughForm, Pi.smul_apply, Pi.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, wedgeWith_cast_right_apply,
    wedgeWith_assoc_right_apply _ (fun a b c ↦ by simp [mulC, mul_assoc])]
  have h2 : (SmoothForm.wedgeWith mulC dg (SmoothForm.funSMulₗ f dΘ)).1 x
      (v ∘ Fin.cast (by omega : 0 + 1 + (2 * m + 1) = 2 * (m + 1))) = (f x : ℂ) *
      (SmoothForm.wedgeWith mulC dg dΘ).1 x
        (v ∘ Fin.cast (by omega : 0 + 1 + (2 * m + 1) = 2 * (m + 1))) := by
    rw [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply', SmoothForm.coe_funSMulₗ,
      ContinuousAlternatingMap.pairedWedge_smul_right, ContinuousAlternatingMap.smul_apply,
      ← RoughForm.wedgeWith_apply', ← SmoothForm.coe_wedgeWith, Complex.real_smul]
  have hcast : ((v ∘ Fin.cast (by omega : 0 + 1 + (2 * m + 1) = 2 * (m + 1))) ∘
      Fin.cast (congrArg ((0 + 1) + ·) (by omega : 1 + 2 * m = 2 * m + 1))) ∘
      Fin.cast (Nat.add_assoc (0 + 1) 1 (2 * m)) =
      v ∘ Fin.cast (by omega : 0 + 1 + 1 + 2 * m = 2 * (m + 1)) := rfl
  rw [h2, hcast, Complex.real_smul]; ring

private lemma funSMul_realDDcWedge_term2_eval {m : ℕ}
    (f g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m)) (x : M)
    (v : Fin (2 * (m + 1)) → TangentSpace 𝓘(ℝ, E) x) :
    (SmoothForm.mapCoeff Complex.ofRealCLM (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
      (by omega : 0 + 1 + (2 * m + 1) = 2 * (m + 1)) (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0
        (SmoothForm.ofFunction f)) (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 1 + 2 * m = 2 * m + 1) (SmoothForm.wedge (realHalfDC E g) Θ))))).1 x v =
      ((2⁻¹ : ℝ) : ℂ) * (SmoothForm.wedgeWith mulC (SmoothForm.wedgeWith mulC
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction f)))
          ((ofComplexManifold E M).dC (SmoothForm.mapCoeff Complex.ofRealCLM
            (SmoothForm.ofFunction g)))) (SmoothForm.mapCoeff Complex.ofRealCLM Θ)).1 x
          (v ∘ Fin.cast (by omega : 0 + 1 + 1 + 2 * m = 2 * (m + 1))) := by
  rw [SmoothForm.mapCoeff_cast, SmoothForm.cast_apply, mapCoeff_ofReal_wedge,
    ← SmoothForm.mextDerivₗ_mapCoeff, SmoothForm.mapCoeff_cast, mapCoeff_ofReal_wedge,
    mapCoeff_ofReal_realHalfDC, LinearMap.map_smul₂, map_smul, LinearMap.map_smul,
    SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    wedgeWith_cast_right_apply,
    wedgeWith_assoc_right_apply _ (fun a b c ↦ by simp [mulC, mul_assoc]), Complex.real_smul]; rfl

private lemma funSMul_realDDcWedge_term3_eval {m : ℕ}
    (f g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m)) (x : M)
    (v : Fin (2 * (m + 1)) → TangentSpace 𝓘(ℝ, E) x) :
    (SmoothForm.mapCoeff Complex.ofRealCLM (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
      (by omega : 1 + (2 * m + 1) = 2 * (m + 1)) (SmoothForm.funSMulₗ f
        (SmoothForm.wedge (realHalfDC E g) (mextDerivₗ 𝓘(ℝ, E) (2 * m) Θ))))).1 x v =
      ((2⁻¹ : ℝ) : ℂ) * (f x : ℂ) * (SmoothForm.wedgeWith mulC ((ofComplexManifold E M).dC
          (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction g)))
        (mextDerivₗ 𝓘(ℝ, E) (2 * m) (SmoothForm.mapCoeff Complex.ofRealCLM Θ))).1 x
        (v ∘ Fin.cast (by omega : 0 + 1 + (2 * m + 1) = 2 * (m + 1))) := by
  rw [SmoothForm.mapCoeff_cast, SmoothForm.cast_apply, mapCoeff_ofReal_funSMulₗ,
    SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, mapCoeff_ofReal_wedge,
    mapCoeff_ofReal_realHalfDC, ← SmoothForm.mextDerivₗ_mapCoeff, LinearMap.map_smul₂,
    SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    Complex.real_smul, Complex.real_smul]
  rw [show v ∘ Fin.cast (by omega : 1 + (2 * m + 1) = 2 * (m + 1)) =
    v ∘ Fin.cast (by omega : 0 + 1 + (2 * m + 1) = 2 * (m + 1)) from rfl]; ring

private lemma funSMul_realDDcWedge_rem_eq_zero [FiniteDimensional ℂ E] {m : ℕ}
    (hdim : Module.finrank ℂ E = m + 1) (f g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    {Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m)}
    (hΘ_type : (SmoothForm.mapCoeff Complex.ofRealCLM Θ).IsOfType (ofComplexManifold E M) m m) :
    LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 0 + 1 + (2 * m + 1) = 2 * (m + 1))
        (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction g))
          ((2⁻¹ : ℝ) • SmoothForm.mapCoeff Complex.reCLM ((ofComplexManifold E M).dC
            (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.funSMulₗ f Θ))))) -
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 0 + 1 + (2 * m + 1) = 2 * (m + 1))
        (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f))
          (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 1 + 2 * m = 2 * m + 1) (SmoothForm.wedge (realHalfDC E g) Θ))) +
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 1 + (2 * m + 1) = 2 * (m + 1)) (SmoothForm.funSMulₗ f
          (SmoothForm.wedge (realHalfDC E g) (mextDerivₗ 𝓘(ℝ, E) (2 * m) Θ))) = 0 := by
  let J := ofComplexManifold E M
  let fC := SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction f)
  let gC := SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction g)
  let ΘC := SmoothForm.mapCoeff Complex.ofRealCLM Θ
  let c1 : 0 + 1 + 1 + 2 * m = 2 * (m + 1) := by omega
  let c2 : 0 + 1 + (2 * m + 1) = 2 * (m + 1) := by omega
  apply mapCoeff_ofReal_injective; ext x v
  rw [map_zero, map_add, map_sub, SmoothForm.add_toRoughForm, Submodule.coe_sub, Pi.add_apply,
    Pi.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ZeroMemClass.coe_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
    funSMul_realDDcWedge_term1_eval, funSMul_realDDcWedge_term2_eval,
    funSMul_realDDcWedge_term3_eval]
  have hdu_pt := congrArg (fun ξ : SmoothForm 𝓘(ℝ, E) M ℂ (0 + 1 + 1 + 2 * m) ↦
    ξ.1 x (v ∘ Fin.cast c1)) (du_wedge_dC_sub_wedge_eq_zero hdim g f hΘ_type)
  have hd_pt := congrArg (fun ξ : SmoothForm 𝓘(ℝ, E) M ℂ (0 + 1 + (2 * m + 1)) ↦
    ξ.1 x (v ∘ Fin.cast c2)) (dg_wedge_dC_theta_add_eq_zero hdim g hΘ_type)
  change _ - _ = (0 : ℂ) at hdu_pt; change _ + _ = (0 : ℂ) at hd_pt
  linear_combination ((2⁻¹ : ℝ) : ℂ) * hdu_pt + ((2⁻¹ : ℝ) : ℂ) * (f x : ℂ) * hd_pt

/-- **Form-level exactness identity without `dΘ = 0`**: on a complex manifold of dimension
`m + 1`, for any real `(2m)`-form `Θ` of bidegree `(m, m)` and smooth real functions `f, g`,
`g • realDDcWedge E Θ f - f • (realIDelDelBar E g ∧ Θ)` is `d`-exact. -/
theorem funSMul_realDDcWedge_sub_mem_exactForms [FiniteDimensional ℂ E] {m : ℕ}
    (hdim : Module.finrank ℂ E = m + 1) (f g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    {Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m)}
    (hΘ_type : (SmoothForm.mapCoeff Complex.ofRealCLM Θ).IsOfType (ofComplexManifold E M) m m) :
    SmoothForm.funSMulₗ g (realDDcWedge E Θ f) -
        LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * m = 2 * (m + 1))
          (SmoothForm.funSMulₗ f (SmoothForm.wedge (realIDelDelBar E g) Θ)) ∈
      exactForms 𝓘(ℝ, E) M (2 * (m + 1)) := by
  let ηf : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m + 1) := (2⁻¹ : ℝ) • SmoothForm.mapCoeff Complex.reCLM
    ((ofComplexManifold E M).dC (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.funSMulₗ f Θ)))
  let βg : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m + 1) := LinearEquiv.cast (R := ℝ)
    (M := SmoothForm 𝓘(ℝ, E) M ℝ) (by omega : 1 + 2 * m = 2 * m + 1)
    (SmoothForm.wedge (realHalfDC E g) Θ)
  let α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m + 1) := SmoothForm.funSMulₗ g ηf - SmoothForm.funSMulₗ f βg
  have hd_ηf : mextDerivₗ 𝓘(ℝ, E) (2 * m + 1) ηf = realDDcWedge E Θ f := by
    rw [realDDcWedge_def, SmoothForm.mextDerivₗ_smul]
  have hd_βg : mextDerivₗ 𝓘(ℝ, E) (2 * m + 1) βg = LinearEquiv.cast (R := ℝ)
      (M := SmoothForm 𝓘(ℝ, E) M ℝ) (by omega : 2 + 2 * m = 2 * (m + 1))
      (SmoothForm.wedge (realIDelDelBar E g) Θ) - LinearEquiv.cast (R := ℝ)
      (M := SmoothForm 𝓘(ℝ, E) M ℝ) (by omega : 1 + (2 * m + 1) = 2 * (m + 1))
      (SmoothForm.wedge (realHalfDC E g) (mextDerivₗ 𝓘(ℝ, E) (2 * m) Θ)) := by
    dsimp only [βg]; rw [mextDerivₗ_cast, SmoothForm.mextDerivₗ_wedge]
    simp only [pow_one, neg_smul, one_smul, map_add, map_neg, SmoothForm.cast_cast]
    rw [realIDelDelBar_def, sub_eq_add_neg]
  have hd_α : mextDerivₗ 𝓘(ℝ, E) (2 * m + 1) α = SmoothForm.funSMulₗ g (realDDcWedge E Θ f) -
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) (by omega : 2 + 2 * m = 2 * (m + 1))
        (SmoothForm.funSMulₗ f (SmoothForm.wedge (realIDelDelBar E g) Θ)) := by
    rw [← add_zero (SmoothForm.funSMulₗ g (realDDcWedge E Θ f) - _),
      ← funSMul_realDDcWedge_rem_eq_zero hdim f g hΘ_type]; dsimp only [α]
    rw [map_sub, mextDerivₗ_funSMulₗ, mextDerivₗ_funSMulₗ, hd_ηf, hd_βg, funSMulₗ_sub,
      funSMulₗ_cast, funSMulₗ_cast]
    ext x v; simp only [Submodule.coe_add, Submodule.coe_sub, Pi.add_apply, Pi.sub_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply]; ring
  rw [← hd_α]; exact cast_mem_exactForms (by omega : 2 * m + 1 + 1 = 2 * (m + 1)) (by
    rw [exactForms_succ (I := 𝓘(ℝ, E)) (M := M) (2 * m + 1), LinearMap.mem_range]; exact ⟨α, rfl⟩)

/-- **Boundaryless Stokes symmetry for `realDDcWedge` without `dΘ = 0`**:
on a compact Hausdorff complex manifold of dimension `m + 1`, for any smooth real `(2m)`-form `Θ`
of pure bidegree `(m, m)` (not assumed closed) and any `f, g ∈ C^∞(M, ℝ)`,
`∫_M g • realDDcWedge E Θ f = ∫_M f • (realIDelDelBar E g ∧ Θ)`. -/
theorem integralTopForm_funSMul_realDDcWedge_eq [FiniteDimensional ℂ E]
    [CompactSpace M] [T2Space M] {m : ℕ} (hdim : Module.finrank ℂ E = m + 1)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * (m + 1))))
    (f g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m)}
    (hΘ_type : (SmoothForm.mapCoeff Complex.ofRealCLM Θ).IsOfType (ofComplexManifold E M) m m) :
    integralTopForm o (SmoothForm.funSMulₗ g (realDDcWedge E Θ f)).1 =
      integralTopForm o (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * m = 2 * (m + 1))
        (SmoothForm.funSMulₗ f (SmoothForm.wedge (realIDelDelBar E g) Θ))).1 := by
  have hint0 := integralTopForm_eq_zero_of_mem_exactForms (by omega : 1 ≤ 2 * (m + 1)) o
    (funSMul_realDDcWedge_sub_mem_exactForms hdim f g hΘ_type)
  set A := SmoothForm.funSMulₗ g (realDDcWedge E Θ f)
  set B := LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
    (by omega : 2 + 2 * m = 2 * (m + 1))
    (SmoothForm.funSMulₗ f (SmoothForm.wedge (realIDelDelBar E g) Θ))
  rw [show (SmoothForm.funSMulₗ g (realDDcWedge E Θ f)).1 = B.1 + (A - B).1 by
      rw [Submodule.coe_sub, add_sub_cancel],
    integralTopForm_add_of_compactSpace o (B.isSmoothForm.of_le bot_le)
      ((A - B).isSmoothForm.of_le bot_le), hint0, add_zero]

/-- Specialization of `integralTopForm_funSMul_realDDcWedge_eq` to `Θ = σ^m` for a smooth
Hermitian `2`-form `σ`. -/
theorem integralTopForm_funSMul_realDDcWedge_wedgePow_eq [FiniteDimensional ℂ E]
    [CompactSpace M] [T2Space M] {m : ℕ} (hdim : Module.finrank ℂ E = m + 1)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * (m + 1))))
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (f g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    integralTopForm o (SmoothForm.funSMulₗ g (realDDcWedge E (σ.wedgePow m) f)).1 =
      integralTopForm o (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * m = 2 * (m + 1))
        (SmoothForm.funSMulₗ f (SmoothForm.wedge (realIDelDelBar E g) (σ.wedgePow m)))).1 :=
  integralTopForm_funSMul_realDDcWedge_eq hdim o f g (isOfType_wedgePow_of_isHermitian hσ m)

end StokesNoClosed

/-! ### 3. Canonical Gauduchon Torsion Drift and Top-Form Ratio Identity -/

section GauduchonDrift

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The canonical smooth Gauduchon torsion drift vector field on `(M, σ)` associated to a smooth
Hermitian `2`-form `σ`, defined by
`V_σ(x) = -(1/2) ∑_k (∇_{e_k} J_M)(J_M e_k)`
for any `g_σ`-orthonormal basis `{e_k}` of `T_x M`, where `∇` is the Levi-Civita connection of
`g_σ(u, v) = σ(u, J_M v)`. -/
def gauduchonDrift {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (x : M) :
    TangentSpace 𝓘(ℝ, E) x :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M; let J := ofComplexManifold E M
  let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
  (-(2⁻¹ : ℝ)) • ∑ i, (cov.hom cov J.toEndomorphism x (b i)) (J x (b i))

/-- Definitional formula for `HermitianManifold.gauduchonDrift`. -/
theorem gauduchonDrift_def {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (x : M) :
    gauduchonDrift hσ x =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
        ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
        Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
      let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
      let _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
        VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
      let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M; let J := ofComplexManifold E M
      let b := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
      (-(2⁻¹ : ℝ)) • ∑ i, (cov.hom cov J.toEndomorphism x (b i)) (J x (b i))) := by
  rw [gauduchonDrift]

private def torsionDriftBilin [RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)]
    (x : M) (w : TangentSpace 𝓘(ℝ, E) x) : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E) x) :=
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M; let J := ofComplexManifold E M
  LinearMap.mk₂ ℝ (fun u v ↦ inner ℝ ((cov.hom cov J.toEndomorphism x u) (J x v)) w)
    (fun _ _ _ ↦ by simp only [map_add, _root_.add_apply, inner_add_left])
    (fun _ _ _ ↦ by simp only [map_smul, _root_.smul_apply, real_inner_smul_left, smul_eq_mul])
    (fun u v₁ v₂ ↦ by
      change inner ℝ ((cov.hom cov J.toEndomorphism x u) (J.toEndomorphism x (v₁ + v₂))) w = _
      simp only [map_add, inner_add_left])
    (fun r u v ↦ by
      change inner ℝ ((cov.hom cov J.toEndomorphism x u) (J.toEndomorphism x (r • v))) w = _
      simp only [map_smul, real_inner_smul_left, smul_eq_mul])

/-- Basis independence of `gauduchonDrift`: for any `g_σ`-orthonormal basis `b` of `T_x M`,
`gauduchonDrift hσ x = -(1/2) • ∑ i, (∇_{b i} J_M)(J_M (b i))`. -/
theorem gauduchonDrift_eq_sum_orthonormal {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (x : M) {ι : Type*} [Fintype ι]
    (b : let _ : RiemannianBundle _ := ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    let _ : RiemannianBundle _ := ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M; let J := ofComplexManifold E M
    gauduchonDrift hσ x =
      (-(2⁻¹ : ℝ)) • ∑ i, (cov.hom cov J.toEndomorphism x (b i)) (J x (b i)) := by
  dsimp only
  let _ : RiemannianBundle _ := ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) x
  rw [gauduchonDrift_def]; refine congrArg ((-(2⁻¹ : ℝ)) • ·) (ext_inner_right ℝ fun w ↦ ?_)
  simp only [sum_inner]; exact (bilinFormTrace_eq_sum (torsionDriftBilin x w)
    (stdOrthonormalBasis ℝ _)).symm.trans (bilinFormTrace_eq_sum (torsionDriftBilin x w) b)

private lemma gauduchonDrift_eq_sum_inv_gram {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (x₀ : M) {y : M} (hy : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet) :
    let _ : RiemannianBundle _ := ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M; let J := ofComplexManifold E M
    gauduchonDrift hσ y = (-(2⁻¹ : ℝ)) • ∑ i, ∑ j,
        Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) x₀ y i j •
          (cov.hom cov J.toEndomorphism y
              (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) x₀ i y))
            (J y (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) x₀ j y)) := by
  dsimp only
  let _ : RiemannianBundle _ := ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) y) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace 𝓘(ℝ, E)) y
  rw [gauduchonDrift_def]; refine congrArg ((-(2⁻¹ : ℝ)) • ·) (ext_inner_right ℝ fun w ↦ ?_)
  let by_ := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).basisAt (Module.finBasis ℝ E) hy
  have hby (i : Fin (Module.finrank ℝ E)) :
      by_ i = Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) x₀ i y := by
    rw [TauCeti.Manifold.basisAt_apply, Riemannian.Tensor.chartLocalFrame_eq_symmL]
  have hgram : Matrix.gram ℝ by_ = Riemannian.Tensor.chartGramMatrix (I := 𝓘(ℝ, E)) x₀ y := by
    ext i j; simp [Matrix.gram_apply, Riemannian.Tensor.chartGramMatrix_apply, hby]
  have hsum := (bilinFormTrace_eq_sum (torsionDriftBilin y w) (stdOrthonormalBasis ℝ _)).symm.trans
    (bilinFormTrace_eq_sum_inv_gram (torsionDriftBilin y w) by_)
  rw [hgram] at hsum; simp only [sum_inner] at hsum ⊢
  refine hsum.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [torsionDriftBilin, LinearMap.mk₂_apply, hby,
    ← Riemannian.Tensor.chartInvGramMatrix_def, ← real_inner_smul_left]

/-- The Gauduchon torsion drift `gauduchonDrift hσ` is a `C^∞` vector field on `M`. -/
theorem contMDiff_gauduchonDrift {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (gauduchonDrift hσ)) := by
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun z : M ↦ TangentSpace 𝓘(ℝ, E) z) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M; let J := ofComplexManifold E M
  intro x₀
  set U : Set M := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet
  have hU_open : IsOpen U := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).open_baseSet
  have hx₀U : x₀ ∈ U := by simp [U]
  have hnhds : U ∈ 𝓝 x₀ := hU_open.mem_nhds hx₀U
  let frame := Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, E)) x₀
  let invG := Riemannian.Tensor.chartInvGramMatrix (I := 𝓘(ℝ, E)) x₀
  have hframe (i) := Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := 𝓘(ℝ, E)) (n := ∞) x₀ i
  have hJframe (j) := J.toEndomorphism.contMDiff.contMDiffOn.clm_bundle_apply (hframe j)
  have hJJframe (j) := J.toEndomorphism.contMDiff.contMDiffOn.clm_bundle_apply (hJframe j)
  have hcov_J (j) := CovariantDerivative.contMDiffOn_leviCivitaConnection (n := ∞) (m := ∞) (k := ∞)
    hU_open (by simp) (by simp) ((hJframe j).of_le (by simp))
  have hcov_JJ (j) := CovariantDerivative.contMDiffOn_leviCivitaConnection (n := ∞) (m := ∞)
    (k := ∞) hU_open (by simp) (by simp) ((hJJframe j).of_le (by simp))
  have hterm (i j : Fin (Module.finrank ℝ E)) : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E y (invG y i j •
        (cov (fun z ↦ J z (J z (frame j z))) y (frame i y) -
          J y (cov (fun z ↦ J z (frame j z)) y (frame i y))))) x₀ :=
    ((Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := 𝓘(ℝ, E)) (n := ∞)
      x₀ i j).contMDiffAt hnhds).smul_section
      (((hcov_JJ j).clm_bundle_apply (hframe i)).contMDiffAt hnhds |>.sub_section
        ((J.toEndomorphism.contMDiff.contMDiffOn.clm_bundle_apply
          ((hcov_J j).clm_bundle_apply (hframe i))).contMDiffAt hnhds))
  have hsum : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun y ↦ TotalSpace.mk' E y ((-(2⁻¹ : ℝ)) •
      ∑ i, ∑ j, invG y i j • (cov (fun z ↦ J z (J z (frame j z))) y (frame i y) -
        J y (cov (fun z ↦ J z (frame j z)) y (frame i y))))) x₀ :=
    contMDiffAt_const.smul_section (ContMDiffAt.sum_section fun i _ ↦
      ContMDiffAt.sum_section fun j _ ↦ hterm i j)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with y hy
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := y) (by simp)
  have hJFy (j : Fin (Module.finrank ℝ E)) : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (fun z ↦ TotalSpace.mk' E z (J z (frame j z))) y :=
    ((hJframe j).contMDiffAt (hU_open.mem_nhds hy)).mdifferentiableAt (by simp)
  congr 1; rw [gauduchonDrift_eq_sum_inv_gram hσ x₀ hy]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [frame, invG]; rw [cov.hom_apply cov hJm (hJFy j) (frame i y)]

private lemma hom_J_apply_J
    (cov : CovariantDerivative 𝓘(ℝ, E) E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    cov.hom cov (ofComplexManifold E M).toEndomorphism x u (ofComplexManifold E M x v) =
      -ofComplexManifold E M x (cov.hom cov (ofComplexManifold E M).toEndomorphism x u v) := by
  let J := ofComplexManifold E M; let V := FiberBundle.extend E v
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hV := FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E v
  have hJJV : (fun y ↦ J.toEndomorphism y (J y (V y))) = (fun _ : M ↦ (-1 : ℝ)) • V := by
    ext y; simp [J.apply_apply y (V y)]
  have h1 := cov.hom_apply cov hJm (J.mdifferentiableAt_apply hV) u
  have h2 := cov.hom_apply cov hJm hV u
  have hneg : cov (fun y ↦ J.toEndomorphism y (J y (V y))) x u = -cov V x u := by
    have hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun _ : M ↦ (-1 : ℝ)) x :=
      (contMDiffAt_const (c := (-1 : ℝ))).mdifferentiableAt (n := ∞) (by simp)
    rw [hJJV, cov.isCovariantDerivativeOnUniv.leibniz hV hc]; dsimp only [V]; simp [mvfderiv_const]
  have hJJ : J.toEndomorphism x (J.toEndomorphism x (cov V x u)) = -cov V x u :=
    J.apply_apply x (cov V x u)
  dsimp only [J, V] at h1 h2 hneg hJJ ⊢; simp only [FiberBundle.extend_apply_self] at h1 h2
  change _ = -(J.toEndomorphism x _); rw [h1, h2, hneg, map_sub, hJJ]; abel

private lemma apply_hom_J_apply
    (cov : CovariantDerivative 𝓘(ℝ, E) E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    ofComplexManifold E M x (cov.hom cov (ofComplexManifold E M).toEndomorphism x u v) =
      -cov.hom cov (ofComplexManifold E M).toEndomorphism x u (ofComplexManifold E M x v) := by
  rw [hom_J_apply_J cov x u v, _root_.neg_neg]

private lemma inner_hom_J_left [RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)]
    {cov : CovariantDerivative 𝓘(ℝ, E) E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
    (hcov : cov.IsMetricCompatible (M := M) (V := TangentSpace 𝓘(ℝ, E)))
    (hJ_left : ∀ y (a b : TangentSpace 𝓘(ℝ, E) y),
      ⟪ofComplexManifold E M y a, b⟫_ℝ = -⟪a, ofComplexManifold E M y b⟫_ℝ)
    (x : M) (u v w : TangentSpace 𝓘(ℝ, E) x) :
    ⟪cov.hom cov (ofComplexManifold E M).toEndomorphism x u v, w⟫_ℝ =
      -⟪v, cov.hom cov (ofComplexManifold E M).toEndomorphism x u w⟫_ℝ := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E; let J := ofComplexManifold E M
  let U := FiberBundle.extend E u; let V := FiberBundle.extend E v; let W := FiberBundle.extend E w
  have hV := FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E v
  have hW := FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E w
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have h1 := hcov.mvfderiv_inner_eq U (J.mdifferentiableAt_apply hV) hW
  have h2 := hcov.mvfderiv_inner_eq U hV (J.mdifferentiableAt_apply hW)
  have hd : mvfderiv 𝓘(ℝ, E) (fun y ↦ ⟪J y (V y), W y⟫_ℝ) x (U x) =
      -mvfderiv 𝓘(ℝ, E) (fun y ↦ ⟪V y, J y (W y)⟫_ℝ) x (U x) := by
    rw [show (fun y ↦ ⟪J y (V y), W y⟫_ℝ) = -fun y ↦ ⟪V y, J y (W y)⟫_ℝ from
      funext fun y ↦ hJ_left y (V y) (W y), mvfderiv_neg, FunLike.coe_neg, Pi.neg_apply]
  have hhV := cov.hom_apply cov hJm hV (U x); have hhW := cov.hom_apply cov hJm hW (U x)
  have hs1 := hJ_left x (cov V x (U x)) (W x); have hs2 := hJ_left x (V x) (cov W x (U x))
  rw [← FiberBundle.extend_apply_self E u, ← FiberBundle.extend_apply_self E v,
    ← FiberBundle.extend_apply_self E w, hhV, hhW, inner_sub_left, inner_sub_right]
  change _ = _ at hs1 hs2; dsimp only [J] at h1 h2 hd hhV hhW hs1 hs2 ⊢; linarith

private lemma mextDeriv_hermitian_eq [RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)]
    {cov : CovariantDerivative 𝓘(ℝ, E) E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
    (hcov : cov.IsLeviCivitaConnection 𝓘(ℝ, E))
    (hJ_ortho : ∀ y (a b : TangentSpace 𝓘(ℝ, E) y),
      ⟪ofComplexManifold E M y a, ofComplexManifold E M y b⟫_ℝ = ⟪a, b⟫_ℝ)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ_eq : ∀ y (a b : TangentSpace 𝓘(ℝ, E) y), σ.eval₂ y a b = ⟪ofComplexManifold E M y a, b⟫_ℝ)
    (x : M) (u v w : TangentSpace 𝓘(ℝ, E) x) :
    mextDeriv σ.1 x ![u, v, w] =
      ⟪cov.hom cov (ofComplexManifold E M).toEndomorphism x u v, w⟫_ℝ +
        ⟪cov.hom cov (ofComplexManifold E M).toEndomorphism x v w, u⟫_ℝ +
        ⟪cov.hom cov (ofComplexManifold E M).toEndomorphism x w u, v⟫_ℝ := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let J := ofComplexManifold E M
  let U := FiberBundle.extend E u; let V := FiberBundle.extend E v; let W := FiberBundle.extend E w
  have hU := FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E u
  have hV := FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E v
  have hW := FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E w
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hJ_left (y) (a b : TangentSpace 𝓘(ℝ, E) y) : ⟪J y a, b⟫_ℝ = -⟪a, J y b⟫_ℝ := by
    have h := hJ_ortho y a (J y b); rw [J.apply_apply, inner_neg_right] at h; linarith
  have hd := SmoothForm.mextDeriv_apply_two (φ := σ) hU hV hW
  have he (A B : Π y : M, TangentSpace 𝓘(ℝ, E) y) :
      (fun y ↦ σ.1 y ![A y, B y]) = fun y ↦ ⟪J y (A y), B y⟫_ℝ :=
    funext fun y ↦ (SmoothBundleForm.eval₂_apply σ y (A y) (B y)).symm.trans (hσ_eq y (A y) (B y))
  rw [he, he, he, ← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply,
    ← SmoothBundleForm.eval₂_apply, hσ_eq, hσ_eq, hσ_eq] at hd
  have hm1 := hcov.isMetricCompatible.mvfderiv_inner_eq U (J.mdifferentiableAt_apply hV) hW
  have hm2 := hcov.isMetricCompatible.mvfderiv_inner_eq V (J.mdifferentiableAt_apply hU) hW
  have hm3 := hcov.isMetricCompatible.mvfderiv_inner_eq W (J.mdifferentiableAt_apply hU) hV
  rw [← cov.torsion_eq_zero_iff.mp hcov.torsion hU hV, ← cov.torsion_eq_zero_iff.mp hcov.torsion
    hU hW, ← cov.torsion_eq_zero_iff.mp hcov.torsion hV hW] at hd
  have hric := real_inner_comm (W x) (cov.hom cov J.toEndomorphism x (V x) (U x))
  have hhUV := cov.hom_apply cov hJm hV (U x); have hhVU := cov.hom_apply cov hJm hU (V x)
  have hhWU := cov.hom_apply cov hJm hU (W x)
  have hih := inner_hom_J_left hcov.isMetricCompatible hJ_left x (V x) (W x) (U x)
  dsimp only [U, V, W, J] at hd hm1 hm2 hm3 hric hhUV hhVU hhWU hih
  rw [← FiberBundle.extend_apply_self E u, ← FiberBundle.extend_apply_self E v,
    ← FiberBundle.extend_apply_self E w, hd, hm1, hm2, hm3, hih, ← hric, hhUV, hhVU, hhWU]
  have hJw (a : TangentSpace 𝓘(ℝ, E) x) :
      ofComplexManifold E M x a = (ofComplexManifold E M).toEndomorphism x a := rfl
  simp only [hJw, map_sub, inner_sub_left]
  have hc1 := hJ_left x (cov V x (U x)) (W x); have hc2 := hJ_left x (cov U x (V x)) (W x)
  have hc3 := hJ_left x (cov U x (W x)) (V x); have hc4 := hJ_left x (cov W x (U x)) (V x)
  have hc5 := hJ_left x (cov W x (V x)) (U x); have hc6 := hJ_left x (cov V x (W x)) (U x)
  have hr1 := real_inner_comm (cov V x (U x)) (J.toEndomorphism x (W x))
  have hr2 := real_inner_comm (cov U x (V x)) (J.toEndomorphism x (W x))
  have hr3 := real_inner_comm (cov U x (W x)) (J.toEndomorphism x (V x))
  have hr4 := real_inner_comm (cov W x (U x)) (J.toEndomorphism x (V x))
  have hr5 := real_inner_comm (cov W x (V x)) (J.toEndomorphism x (U x))
  have hr6 := real_inner_comm (cov V x (W x)) (J.toEndomorphism x (U x))
  dsimp only [U, V, W, J] at hc1 hc2 hc3 hc4 hc5 hc6 hr1 hr2 hr3 hr4 hr5 hr6
  simp only [hJw] at hc1 hc2 hc3 hc4 hc5 hc6; linarith

private lemma leviCivita_hom_eq_zero_of_isKahler {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.isHermitian.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.isHermitian.toContMDiffRiemannianMetric
    let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M
    cov.hom cov (ofComplexManifold E M).toEndomorphism x u v = 0 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.isHermitian.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.isHermitian.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M; let J := ofComplexManifold E M
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)
  have hinv := SmoothTwoForm.invariant_iff.mp
    (SmoothTwoForm.isRealOneOne_iff.mp hσ.isHermitian.isRealOneOne)
  have hJ_ortho (y) (a b : TangentSpace 𝓘(ℝ, E) y) : ⟪J y a, J y b⟫_ℝ = ⟪a, b⟫_ℝ := by
    change hσ.isHermitian.toContMDiffRiemannianMetric.inner y _ _ =
      hσ.isHermitian.toContMDiffRiemannianMetric.inner y a b
    simp only [SmoothTwoForm.IsHermitian.toContMDiffRiemannianMetric_inner]; exact hinv y a _
  have hJ_left (y) (a b : TangentSpace 𝓘(ℝ, E) y) : ⟪J y a, b⟫_ℝ = -⟪a, J y b⟫_ℝ := by
    have h := hJ_ortho y a (J y b); rw [J.apply_apply, inner_neg_right] at h; linarith
  have hσ_eq (y) (a b : TangentSpace 𝓘(ℝ, E) y) : σ.eval₂ y a b = ⟪J y a, b⟫_ℝ := by
    rw [← hinv y a b]; exact (hσ.isHermitian.toContMDiffRiemannianMetric_inner y (J y a) b).symm
  refine ext_inner_right ℝ fun w ↦ ?_; let H := cov.hom cov J.toEndomorphism x
  have hd1 := mextDeriv_hermitian_eq hLC hJ_ortho hσ_eq x u v w
  have hd2 := mextDeriv_hermitian_eq hLC hJ_ortho hσ_eq x u (J x v) (J x w)
  have hcl : mextDeriv σ.1 = 0 := (SmoothForm.isClosed_def σ).mp hσ.isClosed
  rw [hcl] at hd1 hd2
  have hN0 : H (J x v) w - H (J x w) v + J x (H w v - H v w) = 0 := by
    let V := FiberBundle.extend E v; let W := FiberBundle.extend E w
    have hV := FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E v
    have hW := FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E w
    have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
    have hN := J.nijenhuis_apply hV hW
    rw [show J.nijenhuis x (V x) (W x) = 0 from by rw [nijenhuis_ofComplexManifold]; rfl,
      ← cov.torsion_eq_zero_iff.mp hLC.torsion (J.mdifferentiableAt_apply hV)
        (J.mdifferentiableAt_apply hW), ← cov.torsion_eq_zero_iff.mp hLC.torsion hV hW,
      ← cov.torsion_eq_zero_iff.mp hLC.torsion (J.mdifferentiableAt_apply hV) hW,
      ← cov.torsion_eq_zero_iff.mp hLC.torsion hV (J.mdifferentiableAt_apply hW)] at hN
    have hh1 := cov.hom_apply cov hJm hW (J x v); have hh2 := cov.hom_apply cov hJm hV (J x w)
    have hh3 := cov.hom_apply cov hJm hV w; have hh4 := cov.hom_apply cov hJm hW v
    have hJw (a : TangentSpace 𝓘(ℝ, E) x) : J x a = J.toEndomorphism x a := rfl
    simp only [FiberBundle.extend_apply_self, hJw] at hN hh1 hh2 hh3 hh4 ⊢
    change cov.hom cov J.toEndomorphism x _ _ - cov.hom cov J.toEndomorphism x _ _ +
      J.toEndomorphism x (cov.hom cov J.toEndomorphism x _ _ -
        cov.hom cov J.toEndomorphism x _ _) = 0
    rw [hh1, hh2, hh3, hh4]
    have hms (a b : TangentSpace 𝓘(ℝ, E) x) : J.toEndomorphism x (a - b) =
      J.toEndomorphism x a - J.toEndomorphism x b := (J.toEndomorphism x).map_sub a b
    simp only [hms, J.apply_apply] at hN ⊢; exact Eq.trans (by abel) hN.symm
  have hJN : ⟪-H (J x v) (J x w) + H (J x w) (J x v) - H w v + H v w, u⟫_ℝ = 0 := by
    have hJN0 := congrArg (fun z ↦ ⟪J x z, u⟫_ℝ) hN0
    have hJadd (a b : TangentSpace 𝓘(ℝ, E) x) : J x (a + b) = J x a + J x b :=
      (J.toEndomorphism x).map_add a b
    have hJsub (a b : TangentSpace 𝓘(ℝ, E) x) : J x (a - b) = J x a - J x b :=
      (J.toEndomorphism x).map_sub a b
    have heq : J x (H (J x v) w - H (J x w) v + J x (H w v - H v w)) =
        -H (J x v) (J x w) + H (J x w) (J x v) - H w v + H v w := by
      rw [hJadd, J.apply_apply, hJsub, apply_hom_J_apply, apply_hom_J_apply]; abel
    rw [heq] at hJN0
    simpa only [show J x 0 = 0 from (J.toEndomorphism x).map_zero, inner_zero_left] using hJN0
  have hs1 : ⟪H u (J x v), J x w⟫_ℝ = -⟪H u v, w⟫_ℝ := by
    rw [hom_J_apply_J cov x u v, inner_neg_left, hJ_ortho]
  have hs2 : ⟪H (J x w) u, J x v⟫_ℝ = -⟪H (J x w) (J x v), u⟫_ℝ := by
    rw [inner_hom_J_left hLC.isMetricCompatible hJ_left x (J x w) u (J x v), real_inner_comm]
  have hs3 : ⟪H w u, v⟫_ℝ = -⟪H w v, u⟫_ℝ := by
    rw [inner_hom_J_left hLC.isMetricCompatible hJ_left x w u v, real_inner_comm]
  simp only [Pi.zero_apply, ContinuousAlternatingMap.coe_zero] at hd1 hd2
  change _ = ⟪H u v, w⟫_ℝ + ⟪H v w, u⟫_ℝ + ⟪H w u, v⟫_ℝ at hd1
  change _ = ⟪H u (J x v), J x w⟫_ℝ + ⟪H (J x v) (J x w), u⟫_ℝ + ⟪H (J x w) u, J x v⟫_ℝ at hd2
  rw [hs3] at hd1; rw [hs1, hs2] at hd2
  simp only [inner_add_left, inner_sub_left, inner_neg_left, inner_zero_left] at hJN ⊢
  dsimp only [H, cov, J] at hd1 hd2 hJN ⊢; linarith

/-- On any Kähler manifold, `gauduchonDrift` vanishes identically (`∇ J = 0`). -/
theorem gauduchonDrift_eq_zero_of_isKahler {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    gauduchonDrift hσ.isHermitian = 0 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.isHermitian.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.isHermitian.toContMDiffRiemannianMetric
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  funext x; rw [gauduchonDrift_def]; change (-(2⁻¹ : ℝ)) • ∑ i, _ = 0
  rw [Finset.sum_eq_zero fun i _ ↦ leviCivita_hom_eq_zero_of_isKahler hσ x _ _, smul_zero]

/-- **Hermitian `i∂∂̄`-Hessian-torsion formula**: for any smooth Hermitian `2`-form `σ` and
smooth real function `φ`,
`(i∂∂̄ φ)(u, J_M v) = (1/2) (Hess_g φ(u, v) + Hess_g φ(J_M u, J_M v))
  + (1/2) dφ_x(-(∇_u J_M)(J_M v) + (∇_{J_M v} J_M) u)`. -/
theorem realIDelDelBar_eval₂_J_hermitian {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
    let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M
    let J := ofComplexManifold E M
    (realIDelDelBar E φ).eval₂ x u (J x v) =
      (2⁻¹ : ℝ) * (TauCeti.Manifold.hessian 𝓘(ℝ, E) φ x u v +
        TauCeti.Manifold.hessian 𝓘(ℝ, E) φ x (J x u) (J x v)) +
      (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ x
        (-(cov.hom cov J.toEndomorphism x u) (J x v) +
          (cov.hom cov J.toEndomorphism x (J x v)) u) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  dsimp only; let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M
  let J := ofComplexManifold E M; let H := cov.hom cov J.toEndomorphism x
  let U := FiberBundle.extend E u; let V := FiberBundle.extend E v
  have hUx : U x = u := FiberBundle.extend_apply_self E u
  have hVx : V x = v := FiberBundle.extend_apply_self E v
  have hU := FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E u
  have hV := FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, E) E v
  let JU : Π y : M, TangentSpace 𝓘(ℝ, E) y := fun y ↦ J y (U y)
  let JV : Π y : M, TangentSpace 𝓘(ℝ, E) y := fun y ↦ J y (V y)
  have hJmd := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hJU := hJmd.clm_bundle_apply hU; have hJV := hJmd.clm_bundle_apply hV
  have hφ2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x := (φ.contMDiff.of_le (by simp)).contMDiffAt
  have h_ext : (realIDelDelBar E φ).eval₂ x (U x) (JV x) =
      mvfderiv 𝓘(ℝ, E) (fun y ↦ (realHalfDC E φ).1 y ![JV y]) x (U x) -
        mvfderiv 𝓘(ℝ, E) (fun y ↦ (realHalfDC E φ).1 y ![U y]) x (JV x) -
        (realHalfDC E φ).1 x ![VectorField.mlieBracket 𝓘(ℝ, E) U JV x] := by
    rw [SmoothBundleForm.eval₂_apply, coe_realIDelDelBar]
    exact SmoothForm.mextDeriv_apply_one hU hJV
  have h1_fun : (fun y ↦ (realHalfDC E φ).1 y ![JV y]) =
      (2⁻¹ : ℝ) • fun y ↦ mvfderiv 𝓘(ℝ, E) φ y (V y) := by
    funext y; rw [realHalfDC_apply, Pi.smul_apply, smul_eq_mul]
    change -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ y (J y (J y (V y))) = _
    rw [J.apply_apply, map_neg]; ring
  have h2_fun : (fun y ↦ (realHalfDC E φ).1 y ![U y]) =
      (-(2⁻¹ : ℝ)) • fun y ↦ mvfderiv 𝓘(ℝ, E) φ y (JU y) := by
    funext y; rw [realHalfDC_apply, Pi.smul_apply, smul_eq_mul]
  have htors := cov.torsion_apply hU hJV; rw [torsion_leviCivitaConnection_eq_zero 𝓘(ℝ, E)] at htors
  have hbrack : VectorField.mlieBracket 𝓘(ℝ, E) U JV x = cov JV x (U x) - cov U x (JV x) :=
    (sub_eq_zero.mp (by dsimp only [U, V, JU, JV] at htors ⊢; simpa using htors.symm)).symm
  have hhom1 : J x (cov JV x (U x)) = -(H (U x) (J x (V x))) - cov V x (U x) := by
    rw [eq_add_of_sub_eq (cov.hom_apply cov hJmd hV (U x)).symm]
    change J.toEndomorphism x _ = _; rw [map_add]
    change J x (H (U x) (V x)) + J x (J x (cov V x (U x))) = _
    rw [apply_hom_J_apply cov x (U x) (V x), J.apply_apply]; abel
  have hhom2 : -J x (cov U x (JV x)) = H (JV x) (U x) - cov JU x (JV x) := by
    rw [eq_add_of_sub_eq (cov.hom_apply cov hJmd hU (JV x)).symm]; abel
  have hJbrack : J x (VectorField.mlieBracket 𝓘(ℝ, E) U JV x) =
      -(cov V x (U x)) - cov JU x (JV x) + (-(H (U x) (J x (V x))) + H (JV x) (U x)) := by
    rw [hbrack]; change J.toEndomorphism x _ = _; rw [map_sub, sub_eq_add_neg]
    change J x (cov JV x (U x)) + -J x (cov U x (JV x)) = _; rw [hhom1, hhom2]; abel
  have h3 : (realHalfDC E φ).1 x ![VectorField.mlieBracket 𝓘(ℝ, E) U JV x] = (2⁻¹ : ℝ) *
      (mvfderiv 𝓘(ℝ, E) φ x (cov V x (U x)) + mvfderiv 𝓘(ℝ, E) φ x (cov JU x (JV x))) -
      (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ x (-(H (U x) (J x (V x))) + H (JV x) (U x)) := by
    rw [realHalfDC_apply, hJbrack]; simp only [map_add, map_sub, map_neg]; ring
  rw [h1_fun, h2_fun, mvfderiv_const_smul_field, mvfderiv_const_smul_field, smul_apply, smul_apply,
    h3] at h_ext
  have hH1 := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub x hφ2 U V hV
  have hH2 := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub x hφ2 JV JU hJU
  have hH2_symm := TauCeti.Manifold.hessian_symm x hφ2 (J x u) (J x v)
  have hJVx : JV x = J x v := congrArg (J x) hVx; have hJUx : JU x = J x u := congrArg (J x) hUx
  rw [hUx, hVx] at hH1; rw [hJVx, hJUx] at hH2; rw [hUx, hVx, hJVx] at h_ext
  rw [h_ext, hH1, hH2_symm, hH2]; dsimp only [H, cov]; simp only [smul_eq_mul]; ring

private lemma adapted_orthonormalBasis_of_isHermitian {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsHermitian E) {m : ℕ} (hm : Module.finrank ℂ E = m + 1) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    ∃ b : OrthonormalBasis (Fin (m + 1) × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x),
      (∀ i, b (i, 1) = ofComplexManifold E M x (b (i, 0))) ∧
      IsDiagTwoForm b.toBasis (σ.1 x) (fun _ ↦ 1) ∧
      (b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm (m + 1) 2)))).toBasis.orientation =
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hm))).orientationAt
          x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E; let J := ofComplexManifold E M
  have hnR : Module.finrank ℝ E = 2 * (m + 1) :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hm)
  have hinner (u v : TangentSpace 𝓘(ℝ, E) x) : inner ℝ u v = σ.eval₂ x u (J x v) :=
    hσ.toContMDiffRiemannianMetric_inner x u v
  have hJ_iso (u v : TangentSpace 𝓘(ℝ, E) x) : inner ℝ (J x u) (J x v) = inner ℝ u v := by
    rw [hinner, hinner]; exact SmoothTwoForm.invariant_iff.mp
      (SmoothTwoForm.isRealOneOne_iff.mp hσ.isRealOneOne) x u (J x v)
  have hJ_norm (v : TangentSpace 𝓘(ℝ, E) x) : ‖(J.almostComplexStructureAt x) v‖ = ‖v‖ := by
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    have hsq : ‖J x v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hJ_iso]
    nlinarith [norm_nonneg (J x v), norm_nonneg v]
  obtain ⟨b0, hbJ⟩ :=
    (J.almostComplexStructureAt x).exists_adapted_orthonormalBasis hJ_norm (m + 1) hnR
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hbJ
  let eIdx : Fin (m + 1) × Fin 2 ≃ Fin (2 * (m + 1)) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm (m + 1) 2))
  let b := b0.reindex eIdx.symm
  have heIdx0 (k : Fin (m + 1)) : eIdx (k, 0) = ⟨2 * k.val, by omega⟩ := by ext; simp [eIdx]
  have heIdx1 (k : Fin (m + 1)) : eIdx (k, 1) = ⟨2 * k.val + 1, by omega⟩ := by
    ext; simp [eIdx]; omega
  have hb_pair (k : Fin (m + 1)) : b (k, 1) = J x (b (k, 0)) := by
    simp only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    change b0 (eIdx (k, 1)) = J x (b0 (eIdx (k, 0))); rw [heIdx1, heIdx0]; exact hbJ k
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have hσ00 (i j : Fin (m + 1)) : σ.1 x ![b (i, 0), b (j, 0)] = 0 := by
    have hJ : -(J x (b (j, 1))) = b (j, 0) := by rw [hb_pair, J.apply_apply, _root_.neg_neg]
    have h1 : σ.1 x ![b (i, 0), b (j, 0)] = -σ.1 x ![b (i, 0), J x (b (j, 1))] := by
      rw [← SmoothBundleForm.eval₂_apply, ← SmoothBundleForm.eval₂_apply, ← hJ]
      exact SmoothBundleForm.eval₂_neg_right σ x _ _
    rw [h1, ← SmoothBundleForm.eval₂_apply, ← hinner, horth (i, 0) (j, 1)]; simp
  have hσdiag : IsDiagTwoForm b.toBasis (σ.1 x) (fun _ ↦ 1) := by
    refine ⟨hσ00, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simp only [OrthonormalBasis.coe_toBasis]; rw [hb_pair i, hb_pair j,
        ← SmoothBundleForm.eval₂_apply, SmoothTwoForm.invariant_iff.mp
          (SmoothTwoForm.isRealOneOne_iff.mp hσ.isRealOneOne) x (b (i, 0)) (b (j, 0)),
        SmoothBundleForm.eval₂_apply]; exact hσ00 i j
    · simp only [OrthonormalBasis.coe_toBasis]
      rw [hb_pair j, ← SmoothBundleForm.eval₂_apply, ← hinner, horth (i, 0) (j, 0)]; simp
  have hcoe : (b0.toBasis : Fin (2 * (m + 1)) → TangentSpace 𝓘(ℝ, E) x) = interleave b := by
    funext r; simp only [OrthonormalBasis.coe_toBasis, interleave_apply, b,
      OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    exact congrArg b0 (eIdx.apply_symm_apply r).symm
  have hor : (b.reindex eIdx).toBasis.orientation = ((complexManifoldOrientation E M).reindex
      (finCongr (congrArg (2 * ·) hm))).orientationAt x := by
    rw [show (b.reindex eIdx).toBasis = b0.toBasis by ext r; simp [b],
      ← hσ.tames.volumeOrientation_eq_complexManifoldOrientation hm,
      hσ.isNondegenerate.orientation_eq_orientationAt_volumeOrientation_iff hnR b0.toBasis, hcoe,
      SmoothTwoForm.volumeForm_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      wedgePow_apply_interleave_of_isDiag b hσdiag]
    simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  exact ⟨b, hb_pair, hσdiag, hor⟩

/-- **Top-form ratio identity for `i∂∂̄ φ ∧ σ^m` on a Hermitian manifold**:
for any smooth Hermitian `2`-form `σ` on a complex `(m + 1)`-manifold and `φ ∈ C^∞(M, ℝ)`,
`topFormRatio o (realIDelDelBar E φ ∧ σ^m) x = m! * ((1/2) * Δ_g φ x + dφ_x(gauduchonDrift hσ x))`.
-/
theorem topFormRatio_realIDelDelBar_wedge_eq {m : ℕ} (hm : Module.finrank ℂ E = m + 1)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
    topFormRatio ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hm)))
        (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + 2 * m = 2 * (m + 1))
          (SmoothForm.wedge (realIDelDelBar E φ) (σ.wedgePow m))).1 x =
      (m.factorial : ℝ) *
        ((2⁻¹ : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) φ x +
          mvfderiv 𝓘(ℝ, E) φ x (gauduchonDrift hσ x)) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  dsimp only; let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M
  let J := ofComplexManifold E M
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hm))
  obtain ⟨b, hbJ, hσdiag, hor⟩ := adapted_orthonormalBasis_of_isHermitian hσ hm x
  set bInt := b.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm (m + 1) 2)))
  have hcoe : (bInt : Fin (2 * (m + 1)) → TangentSpace 𝓘(ℝ, E) x) = interleave b := by
    funext r; simp only [bInt, OrthonormalBasis.coe_reindex, Function.comp_apply,
      Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, interleave_apply]
  rw [topFormRatio_eq_apply_of_orthonormal o _ x bInt hor, hcoe, SmoothForm.cast_apply,
    SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    SmoothForm.wedgePow_apply, ← OrthonormalBasis.coe_toBasis,
    pairedWedge_wedgePow_apply_interleave_of_isDiag b.toBasis ((realIDelDelBar E φ).1 x) hσdiag]
  simp only [Finset.prod_const_one, mul_one, OrthonormalBasis.coe_toBasis]; congr 1
  have hterm (i : Fin (m + 1)) : (realIDelDelBar E φ).1 x ![b (i, 0), b (i, 1)] =
      (2⁻¹ : ℝ) * ∑ a : Fin 2, TauCeti.Manifold.hessian 𝓘(ℝ, E) φ x (b (i, a)) (b (i, a)) +
        mvfderiv 𝓘(ℝ, E) φ x (-(2⁻¹ : ℝ) • ∑ a : Fin 2,
          (cov.hom cov J.toEndomorphism x (b (i, a))) (J x (b (i, a)))) := by
    rw [← SmoothBundleForm.eval₂_apply, hbJ i,
      realIDelDelBar_eval₂_J_hermitian hσ φ x (b (i, 0)) (b (i, 0)), Fin.sum_univ_two,
      Fin.sum_univ_two, ← hbJ i]
    have hJe : J x (b (i, 1)) = -b (i, 0) := by rw [hbJ i, J.apply_apply]
    have hsub : (cov.hom cov J.toEndomorphism x (b (i, 1))) (b (i, 0)) =
        -((cov.hom cov J.toEndomorphism x (b (i, 1))) (J x (b (i, 1)))) := by
      have hb0 : b (i, 0) = -(J x (b (i, 1))) := by rw [hJe, _root_.neg_neg]
      conv_lhs => rw [hb0]; exact map_neg _ _
    dsimp only [cov]; rw [hsub]; simp only [map_smul, map_add, map_neg, smul_eq_mul]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, ← Finset.smul_sum]; congr 1
  · rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) φ x b, Fintype.sum_prod_type]
  · rw [gauduchonDrift_eq_sum_orthonormal hσ x b, Fintype.sum_prod_type]

end GauduchonDrift

/-! ### 4. Top-Form Pairing Non-Degeneracy via Chart Bump Functions -/

section PairingNonDegeneracy

/-- **Top-form pairing non-degeneracy**: on any `σ`-compact Hausdorff finite-dimensional smooth
manifold without boundary with `k ≠ 0`, a smooth `k`-form `η` whose pairing `∫_M φ • η` vanishes
for every `φ ∈ C^∞(M, ℝ)` is identically zero. -/
theorem eq_zero_of_forall_integralTopForm_funSMul_eq_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
    {k : ℕ} [NeZero k] (o : Manifold.Orientation I M (Fin k)) (η : SmoothForm I M ℝ k)
    (hint : ∀ φ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯, integralTopForm o (SmoothForm.funSMulₗ φ η).1 = 0) :
    η = 0 := by
  have : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp); by_contra hne
  obtain ⟨g₀⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := (0 : ℕ∞)) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g₀
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := (0 : ℕ∞))
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : M, topFormRatio o η.1 x₀ ≠ 0 := by
    by_contra hzero; push Not at hzero; apply hne; ext x v
    rw [eq_topFormRatio_smul_riemannianVolumeForm o η.1 x, hzero x, zero_smul]; rfl
  let sgn : ℝ := if 0 < topFormRatio o η.1 x₀ then 1 else -1
  have hpos_x₀ : 0 < sgn * topFormRatio o η.1 x₀ := by
    dsimp [sgn]; split_ifs with h <;> [simpa using h; linarith [lt_of_le_of_ne (not_lt.mp h) hx₀]]
  have hcont : Continuous (fun x ↦ sgn * topFormRatio o η.1 x) :=
    continuous_const.mul (continuous_topFormRatio o (η.isSmoothForm.of_le bot_le))
  obtain ⟨ρ, hρ_ball, hρ_sub⟩ := exists_contDiffBump_extChartAt_subset (I := I)
    (isOpen_Ioi.preimage hcont) hpos_x₀
  let w : E → ℝ := fun y ↦ sgn * ρ y
  have htsupp_ball : tsupport w ⊆ Metric.closedBall (extChartAt I x₀ x₀) ρ.rOut :=
    closure_minimal (fun y hy ↦ Metric.ball_subset_closedBall (ρ.support_eq ▸
      Function.mem_support.mpr fun h0 ↦ hy (show sgn * ρ y = 0 by rw [h0, mul_zero])))
      Metric.isClosed_closedBall
  obtain ⟨u, hu_smooth, hu_comp, hu_supp, hu_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (n := ∞) (c := x₀)
      (contDiff_const.mul (ρ.contDiff : ContDiff ℝ ∞ ρ)) ρ.hasCompactSupport.mul_left
      (htsupp_ball.trans hρ_ball)
  let φ : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨u, hu_smooth⟩
  have hφ_supp : tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ) (SmoothForm.funSMulₗ φ η).1 ⊆ tsupport u :=
    closure_minimal (fun x hx ↦ not_not.mp fun hnu ↦ hx <| by
      rw [SmoothForm.coe_funSMulₗ]; change u x • η.1 x = 0
      rw [image_eq_zero_of_notMem_tsupport hnu, zero_smul]) (isClosed_tsupport u)
  have hφ_comp : IsCompact (_root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ)
      (SmoothForm.funSMulₗ φ η).1) :=
    hu_comp.isCompact.of_isClosed_subset (isClosed_tsupport _) hφ_supp
  have hnn : ∀ x (c : Module.Basis (Fin k) ℝ (TangentSpace I x)),
      c.orientation = o.orientationAt x → 0 ≤ (SmoothForm.funSMulₗ φ η).1 x c := fun x c hc ↦ by
    rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      eq_topFormRatio_smul_riemannianVolumeForm o η.1 x, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, ← mul_assoc]
    refine mul_nonneg ?_ (by
      let _ := o.fact_finrank_tangentSpace x; rw [riemannianVolumeForm_apply,
        (o.orientationAt x).volumeForm_apply_eq_sqrt_det_gram c hc]; exact Real.sqrt_nonneg _)
    by_cases hxu : x ∈ tsupport u
    · obtain ⟨y, hy, rfl⟩ := hu_supp hxu
      have hy_ball : y ∈ Metric.closedBall (extChartAt I x₀ x₀) ρ.rOut := htsupp_ball hy
      change u ((extChartAt I x₀).symm y) * topFormRatio o η.1 ((extChartAt I x₀).symm y) ≥ 0
      rw [hu_eq y (hρ_ball hy_ball), mul_comm sgn (ρ y), mul_assoc]
      exact mul_nonneg (ρ.nonneg' y) (le_of_lt (hρ_sub (Set.mem_image_of_mem _ hy_ball)))
    · rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport hxu, zero_mul]
  let _ := o.fact_finrank_tangentSpace x₀; have : Nonempty (Fin k) := ⟨0⟩
  let b₀ : OrthonormalBasis (Fin k) ℝ (TangentSpace I x₀) := (stdOrthonormalBasis ℝ
    (TangentSpace I x₀)).reindex (finCongr (o.fact_finrank_tangentSpace x₀).out)
  let c₀ := b₀.adjustToOrientation (o.orientationAt x₀)
  have hc₀ := b₀.orientation_adjustToOrientation (o.orientationAt x₀)
  have hpos_val : 0 < (SmoothForm.funSMulₗ φ η).1 x₀ c₀.toBasis := by
    rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      eq_topFormRatio_smul_riemannianVolumeForm o η.1 x₀, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, OrthonormalBasis.coe_toBasis,
      riemannianVolumeForm_apply_orthonormal o x₀ c₀ hc₀, mul_one]
    have hx₀_eq : φ x₀ = sgn := by
      have heq := hu_eq (extChartAt I x₀ x₀)
        ((extChartAt I x₀).map_source (mem_extChartAt_source x₀))
      rw [(extChartAt I x₀).left_inv (mem_extChartAt_source x₀)] at heq; change u x₀ = sgn
      rw [heq, ρ.one_of_mem_closedBall (Metric.mem_closedBall_self ρ.rIn_pos.le), mul_one]
    rw [hx₀_eq]; exact hpos_x₀
  exact (integralTopForm_pos o ((SmoothForm.funSMulₗ φ η).isSmoothForm.of_le bot_le) hφ_comp
    hnn ⟨x₀, c₀.toBasis, hc₀, hpos_val⟩).ne' (hint φ)

/-- Weak-adjoint characterization of `realDDcWedge E (σ.wedgePow m) f = 0` on a compact
Hausdorff complex `(m + 1)`-manifold: `realDDcWedge E (σ.wedgePow m) f = 0` if and only if `f`
is orthogonal to `i ∂ ∂̄ g ∧ σ^m` for every smooth real test function `g`. -/
theorem realDDcWedge_wedgePow_eq_zero_iff_forall_integral {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M] {m : ℕ}
    (hdim : Module.finrank ℂ E = m + 1) (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * (m + 1))))
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsHermitian E) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    realDDcWedge E (σ.wedgePow m) f = 0 ↔
      ∀ g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯, integralTopForm o (LinearEquiv.cast (R := ℝ)
        (M := SmoothForm 𝓘(ℝ, E) M ℝ) (by omega : 2 + 2 * m = 2 * (m + 1))
        (SmoothForm.funSMulₗ f (SmoothForm.wedge (realIDelDelBar E g) (σ.wedgePow m)))).1 = 0 := by
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have _ : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.of_le (m := ∞) (n := ∞) le_rfl
  have : NeZero (2 * (m + 1)) := ⟨by omega⟩
  refine ⟨fun hf g ↦ ?_, fun hpair ↦ eq_zero_of_forall_integralTopForm_funSMul_eq_zero o _ fun g ↦
    (integralTopForm_funSMul_realDDcWedge_wedgePow_eq hdim o hσ f g).trans (hpair g)⟩
  rw [← integralTopForm_funSMul_realDDcWedge_wedgePow_eq hdim o hσ f g, hf, map_zero,
    ZeroMemClass.coe_zero, integralTopForm_zero]

end PairingNonDegeneracy

end HermitianManifold
