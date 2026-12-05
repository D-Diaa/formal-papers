/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Order.Filter.Germ.Basic
public import TauCeti.Geometry.Contact.Standard
public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Manifold.Riemannian.SL2Tilde.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.IsLUB
import TauCeti.Geometry.Manifold.DeRham.Algebra
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
import TauCeti.Geometry.Manifold.DifferentialForm.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Proportional
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Assoc
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.Distribution
import TauCeti.Geometry.Manifold.Instances.AddCircle.Cover
import TauCeti.Geometry.Manifold.Orientation.Basic
import TauCeti.Geometry.Manifold.Orientation.TopForm
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic

/-!
# Codimension-One Foliations, Godbillon–Vey Invariant, Reeb Stability, and Thurston Stability

Differential-form, cohomological, and germinal-holonomy theory of transversely orientable
codimension-one foliations under standard Lean axioms: Frobenius integrability, Godbillon–Vey
exactness/naturality, Roussarie's `SL(2, ℝ)` coframe on `TauCeti.SL2Tilde`, and germinal holonomy
(`DiffGermAtZero`, Reeb/Thurston `C¹` stability, linear-holonomy criterion, suspension witness).
-/
public section
noncomputable section
open Bundle Filter Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology
namespace LowDimTopology.ContactFoliationJSJ
open SmoothForm (wedge funSMulₗ ofFunction mpullback)
/-! ### 1. Nonsingular Integrable `1`-Forms and the Frobenius Theorem -/
private theorem fin1_eq {α : Type*} (v : Fin 1 → α) : v = ![v 0] :=
  funext fun i ↦ by fin_cases i; rfl

private theorem fin2_eq {α : Type*} (v : Fin 2 → α) : v = ![v 0, v 1] :=
  funext fun i ↦ by fin_cases i <;> rfl

private theorem fin3_eq {α : Type*} (v : Fin 3 → α) : v = ![v 0, v 1, v 2] :=
  funext fun i ↦ by fin_cases i <;> rfl
section IntegrableOneForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- A smooth real `1`-form `ω` on `M` is **nonsingular integrable** if it vanishes nowhere and
satisfies `ω ∧ dω = 0`. -/
def IsIntegrableOneForm (θ : SmoothForm I M ℝ 1) : Prop :=
  (∀ x : M, θ.1 x ≠ 0) ∧ wedge θ (mextDerivₗ I 1 θ) = 0

/-- Definitional unfolding of `IsIntegrableOneForm`. -/
theorem isIntegrableOneForm_def (θ : SmoothForm I M ℝ 1) :
    IsIntegrableOneForm θ = ((∀ x : M, θ.1 x ≠ 0) ∧ wedge θ (mextDerivₗ I 1 θ) = 0) := by
  rw [IsIntegrableOneForm]

/-- Characterization of `IsIntegrableOneForm`. -/
@[simp] theorem isIntegrableOneForm_iff (θ : SmoothForm I M ℝ 1) :
    IsIntegrableOneForm θ ↔ (∀ x : M, θ.1 x ≠ 0) ∧ wedge θ (mextDerivₗ I 1 θ) = 0 := Iff.rfl

private theorem cast_smoothForm_apply {a b : ℕ} (h : a = b) (γ : SmoothForm I M ℝ a)
    (x : M) (v : Fin b → TangentSpace I x) :
    (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h γ).1 x v =
      γ.1 x (v ∘ Fin.cast h) := by subst h; rfl

private theorem cast_smoothForm_self {k : ℕ} (h : k = k) (γ : SmoothForm I M ℝ k) :
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) h γ = γ :=
  Subtype.ext (by ext x v; rfl)

private theorem smoothForm_wedge_self_one (φ : SmoothForm I M ℝ 1) : wedge φ φ = 0 :=
  SmoothBundleForm.ext_eval₂ fun x v w ↦ by
    rw [SmoothForm.eval₂_wedge_one_one]; simp [SmoothBundleForm.eval₂_apply]; ring

private theorem smoothForm_wedge_one_comm (α β : SmoothForm I M ℝ 1) : wedge α β = -wedge β α :=
  SmoothBundleForm.ext_eval₂ fun x v w ↦ by
    rw [SmoothForm.eval₂_wedge_one_one, SmoothBundleForm.eval₂_neg,
      SmoothForm.eval₂_wedge_one_one]; ring

private theorem smoothForm_wedge_funSMul_left {k l : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (γ : SmoothForm I M ℝ k) (δ : SmoothForm I M ℝ l) :
    wedge (funSMulₗ f γ) δ = funSMulₗ f (wedge γ δ) := Subtype.ext <| by
  ext x v; simp only [SmoothForm.wedge_apply, SmoothForm.coe_funSMulₗ,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp only [Units.smul_def, zsmul_eq_mul]; ring

private theorem smoothForm_wedge_funSMul_right {k l : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (γ : SmoothForm I M ℝ k) (δ : SmoothForm I M ℝ l) :
    wedge γ (funSMulₗ f δ) = funSMulₗ f (wedge γ δ) := Subtype.ext <| by
  ext x v; simp only [SmoothForm.wedge_apply, SmoothForm.coe_funSMulₗ,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp only [Units.smul_def, zsmul_eq_mul]; ring

private theorem mextDerivₗ_funSMul_one {l : ℕ} (f : C^∞⟮I, M; ℝ⟯) (θ : SmoothForm I M ℝ l) :
    mextDerivₗ I l (funSMulₗ f θ) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (show 0 + 1 + l = l + 1 by omega) (wedge (mextDerivₗ I 0 (ofFunction f)) θ) +
      funSMulₗ f (mextDerivₗ I l θ) := Subtype.ext <| by
  ext x v; rw [mextDerivₗ_apply, SmoothForm.coe_funSMulₗ]
  simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    cast_smoothForm_apply, SmoothForm.coe_wedge, SmoothForm.coe_funSMulₗ, mextDerivₗ_apply,
    SmoothForm.coe_ofFunction, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  exact mextDeriv_fun_smul (f := f) (φ := θ.1)
    (f.contMDiff.mdifferentiable (by simp) x) (θ.mdifferentiableAt x) v

private theorem mextDerivₗ_funSMul_one' (f : C^∞⟮I, M; ℝ⟯) (θ : SmoothForm I M ℝ 1) :
    mextDerivₗ I 1 (funSMulₗ f θ) = wedge (mextDerivₗ I 0 (ofFunction f)) θ +
      funSMulₗ f (mextDerivₗ I 1 θ) := by
  simpa only [cast_smoothForm_self] using mextDerivₗ_funSMul_one f θ

private theorem wedge_one_two_apply {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J 1 N] (θ : SmoothForm J N ℝ 1) (β : SmoothForm J N ℝ 2) (x : N)
    (u₀ u₁ u₂ : TangentSpace J x) :
    (wedge θ β).1 x ![u₀, u₁, u₂] = θ.1 x ![u₀] * β.1 x ![u₁, u₂] -
      θ.1 x ![u₁] * β.1 x ![u₀, u₂] + θ.1 x ![u₂] * β.1 x ![u₀, u₁] := by
  open ContinuousAlternatingMap in
  rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply']
  have hcur := curryLeftTopological_pairedWedge (k := 0) (l := 1) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (θ.1 x) (β.1 x) u₀ ![u₁, u₂]
  rw [curryLeftTopological_apply_apply, show Matrix.vecCons u₀ ![u₁, u₂] = ![u₀, u₁, u₂] from
    funext fun i ↦ by fin_cases i <;> rfl] at hcur
  rw [hcur, pairedWedge_apply_zero_left, pairedWedge_apply_one_one]
  simp only [ContinuousLinearMap.mul_apply', smul_eq_mul]
  have ha0 : ((θ.1 x).curryLeftTopological u₀) 0 = θ.1 x ![u₀] := by
    rw [curryLeftTopological_apply_apply]; congr 1; funext i; fin_cases i; rfl
  have hβ : ∀ {m : ℕ} (h1 : m = 2) (h2 : 2 = m),
      β.1 x ((![u₁, u₂] ∘ Fin.cast h1) ∘ Fin.cast h2) = β.1 x ![u₁, u₂] := fun h1 _ ↦ by
    subst h1; rfl
  rw [ha0, hβ, curryLeftTopological_apply_apply, curryLeftTopological_apply_apply]; ring

private theorem smoothForm_wedge_self_mid_one (θ η : SmoothForm I M ℝ 1) :
    wedge θ (wedge θ η) = 0 := Subtype.ext <| by
  ext x v; rw [fin3_eq v, wedge_one_two_apply]
  simp only [SmoothForm.wedge_apply_one_one, ZeroMemClass.coe_zero, Pi.zero_apply,
    ContinuousAlternatingMap.coe_zero]; ring

private theorem smoothForm_wedge_self_left_one (df θ : SmoothForm I M ℝ 1) :
    wedge θ (wedge df θ) = 0 := by
  rw [smoothForm_wedge_one_comm df θ, map_neg, smoothForm_wedge_self_mid_one, neg_zero]

private theorem smoothForm_wedge_self_right_one (θ η : SmoothForm I M ℝ 1) :
    wedge (wedge θ η) η = 0 := Subtype.ext <| by
  ext x v; have ha := SmoothForm.wedge_assoc_apply θ η η x v
  rw [smoothForm_wedge_self_one, map_zero] at ha
  simpa only [ZeroMemClass.coe_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero] using ha

/-- Frobenius integrability is invariant under multiplication by a nowhere-vanishing smooth scalar
function `f : C^∞⟮I, M; ℝ⟯`. -/
theorem isIntegrableOneForm_funSMul_iff (f : C^∞⟮I, M; ℝ⟯) (hf : ∀ x : M, f x ≠ 0)
    (θ : SmoothForm I M ℝ 1) : IsIntegrableOneForm (funSMulₗ f θ) ↔ IsIntegrableOneForm θ := by
  have hne : (∀ x : M, (funSMulₗ f θ).1 x ≠ 0) ↔ ∀ x : M, θ.1 x ≠ 0 :=
    forall_congr' fun x ↦ by rw [SmoothForm.coe_funSMulₗ, smul_ne_zero_iff, and_iff_right (hf x)]
  have hw : wedge (funSMulₗ f θ) (mextDerivₗ I 1 (funSMulₗ f θ)) =
      funSMulₗ (f * f) (wedge θ (mextDerivₗ I 1 θ)) := by
    rw [mextDerivₗ_funSMul_one', map_add, smoothForm_wedge_funSMul_left,
      smoothForm_wedge_self_left_one, map_zero, zero_add, smoothForm_wedge_funSMul_left,
      smoothForm_wedge_funSMul_right]
    exact Subtype.ext <| by ext x v; simp only [SmoothForm.coe_funSMulₗ,
      ContinuousAlternatingMap.smul_apply, ContMDiffMap.coe_mul, Pi.mul_apply, smul_eq_mul]; ring
  refine and_congr hne ⟨fun h0 ↦ Subtype.ext <| by
    rw [hw] at h0; ext x v; have hx := congrArg (fun γ : SmoothForm I M ℝ 3 ↦ γ.1 x v) h0
    simp only [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, ContMDiffMap.coe_mul,
      Pi.mul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply,
      ContinuousAlternatingMap.coe_zero] at hx
    exact (mul_eq_zero.mp hx).resolve_left (mul_ne_zero (hf x) (hf x)),
    fun h0 ↦ by rw [hw, h0, map_zero]⟩

/-- Smooth pullback preserves `IsIntegrableOneForm` whenever the pullback remains nowhere zero. -/
theorem isIntegrableOneForm_mpullback {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' ∞ M'] (f : M → M') (hf : ContMDiff I I' ∞ f) {θ : SmoothForm I' M' ℝ 1}
    (hθ : IsIntegrableOneForm θ) (hne : ∀ x : M, (mpullback f hf θ).1 x ≠ 0) :
    IsIntegrableOneForm (mpullback f hf θ) :=
  ⟨hne, by rw [SmoothForm.mextDerivₗ_mpullback, ← SmoothForm.mpullback_wedge, hθ.2, map_zero]⟩

private theorem contMDiffWithinAt_eval_one {θ : SmoothForm I M ℝ 1} {Z : Π y : M, TangentSpace I y}
    {s : Set M} {x : M} {n : ℕ∞ω} (hn : n ≤ ∞) (hZ : ContMDiffWithinAt I I.tangent n (T% Z) s x) :
    ContMDiffWithinAt I 𝓘(ℝ) n (fun z ↦ θ.1 z ![Z z]) s x := by
  have h := (((SmoothForm.degreeOneEquiv θ).contMDiff x).of_le hn).contMDiffWithinAt
    |>.clm_bundle_apply (E₂ := Trivial M ℝ) hZ
  rw [contMDiffWithinAt_section_iff] at h
  simpa only [Trivial.eq_trivialization M ℝ, Trivial.trivialization_apply,
    SmoothForm.degreeOneEquiv_apply_apply_vec] using h

private theorem exists_smooth_transverse_of_riemannian [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {θ : SmoothForm I M ℝ 1} (hθ_ne : ∀ x : M, θ.1 x ≠ 0) :
    ∃ ξ : Π x : M, TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% ξ) ∧ ∀ x : M, θ.1 x ![ξ x] = 1 := by
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    rw [show ((∞ : ℕ∞ω) + 1) = ∞ by simp]; infer_instance
  let V (x : M) := Riemannian.Tensor.rieszDual (I := I) x (SmoothForm.degreeOneEquiv θ x)
  have hV_s : ContMDiff I I.tangent ∞ (T% V) := fun x ↦
    Riemannian.Tensor.contMDiffAt_rieszDual (I := I) (n := ∞) x (mem_chart_source H x)
      (Φ := fun y ↦ SmoothForm.degreeOneEquiv θ y) fun j ↦ by
        have hfr := (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) x j)
          |>.contMDiffAt (by simpa [TangentBundle.trivializationAt_baseSet] using
            (chartAt H x).open_source.mem_nhds (mem_chart_source H x))
        simpa only [SmoothForm.degreeOneEquiv_apply_apply_vec] using
          (contMDiffWithinAt_eval_one (θ := θ) le_rfl hfr.contMDiffWithinAt).contMDiffAt univ_mem
  have hV_pos (x : M) : 0 < ‖SmoothForm.degreeOneEquiv θ x‖ ^ 2 :=
    sq_pos_of_pos <| norm_pos_iff (a := SmoothForm.degreeOneEquiv θ x).mpr fun h0 ↦ hθ_ne x <|
      SmoothForm.degreeOneEquiv_coe_eq_zero_iff.mp (congrArg ContinuousLinearMap.toLinearMap h0)
  have hV_ev (x : M) : θ.1 x ![V x] = ‖SmoothForm.degreeOneEquiv θ x‖ ^ 2 := by
    rw [Riemannian.Tensor.norm_sq_eq_apply_rieszDual (I := I) (SmoothForm.degreeOneEquiv θ x),
      SmoothForm.degreeOneEquiv_apply_apply_vec]
  have hinvN : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ (‖SmoothForm.degreeOneEquiv θ x‖ ^ 2)⁻¹) := fun x ↦
    ((contMDiffWithinAt_eval_one (θ := θ) le_rfl (hV_s x).contMDiffWithinAt).contMDiffAt univ_mem
      |>.inv₀ (by rw [hV_ev]; exact (hV_pos x).ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp only [hV_ev])
  exact ⟨fun x ↦ (‖SmoothForm.degreeOneEquiv θ x‖ ^ 2)⁻¹ • V x, hinvN.smul_section hV_s, fun x ↦ by
    rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul, smul_eq_mul,
      SmoothForm.degreeOneEquiv_apply_apply_vec, hV_ev, inv_mul_cancel₀ (hV_pos x).ne']⟩

/-- **Frobenius Integrability Equivalence (1-Form Version)**: if `ω` admits a smooth transverse
vector field `ξ` (`ω(ξ) = 1`), then `ω` is nonsingular integrable iff `dω = ω ∧ η` for some smooth
`1`-form `η`. -/
theorem isIntegrableOneForm_iff_exists_wedge {θ : SmoothForm I M ℝ 1}
    (ξ : Π x : M, TangentSpace I x) (hξ : ContMDiff I I.tangent ∞ (T% ξ))
    (hθξ : ∀ x : M, θ.1 x ![ξ x] = 1) :
    IsIntegrableOneForm θ ↔
      (∀ x : M, θ.1 x ≠ 0) ∧ ∃ η : SmoothForm I M ℝ 1, mextDerivₗ I 1 θ = wedge θ η := by
  have hne : ∀ x : M, θ.1 x ≠ 0 := fun x h0 ↦ by
    have h1 := hθξ x; rw [h0] at h1; exact (one_ne_zero (α := ℝ)) (by simpa using h1.symm)
  refine ⟨fun hθ ↦ ⟨hne, ?_⟩, fun ⟨h1, η, hη⟩ ↦ ⟨h1, hη ▸ smoothForm_wedge_self_mid_one θ η⟩⟩
  let dω := mextDerivₗ I 1 θ
  refine ⟨⟨RoughForm.interior ξ dω.1, (dω.isSmoothForm.interior hξ).mem_smoothBundleForms⟩,
    SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_⟩
  rw [SmoothBundleForm.eval₂_apply, SmoothForm.eval₂_wedge_one_one]
  have h3 : (wedge θ dω).1 x ![ξ x, u, v] = 0 := by rw [hθ.2]; rfl
  rw [wedge_one_two_apply, hθξ x, one_mul] at h3
  change _ = θ.1 x ![u] * RoughForm.interior ξ dω.1 x ![v] -
    θ.1 x ![v] * RoughForm.interior ξ dω.1 x ![u]
  rw [RoughForm.interior_apply, RoughForm.interior_apply]; linarith

/-- **Frobenius Integrability Equivalence (Riemannian Version)**: on a finite-dimensional smooth
Riemannian manifold `M`, `ω` is nonsingular integrable iff `ω ≠ 0` everywhere and `dω = ω ∧ η`. -/
theorem isIntegrableOneForm_iff_exists_wedge_of_riemannian [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (θ : SmoothForm I M ℝ 1) :
    IsIntegrableOneForm θ ↔
      (∀ x : M, θ.1 x ≠ 0) ∧ ∃ η : SmoothForm I M ℝ 1, mextDerivₗ I 1 θ = wedge θ η := by
  by_cases hne : ∀ x : M, θ.1 x ≠ 0
  · obtain ⟨ξ, hξ, hθξ⟩ := exists_smooth_transverse_of_riemannian hne
    exact isIntegrableOneForm_iff_exists_wedge ξ hξ hθξ
  · exact ⟨fun h ↦ False.elim (hne h.1), fun h ↦ False.elim (hne h.1)⟩

/-- **Frobenius Integrability Theorem (Distribution Equivalence)**: a nowhere-vanishing smooth
`1`-form `ω` satisfies `ω ∧ dω = 0` iff its kernel distribution `ω.kerDistribution` is
involutive. -/
theorem isIntegrableOneForm_iff_isInvolutiveDistribution (θ : SmoothForm I M ℝ 1) :
    IsIntegrableOneForm θ ↔
      (∀ x : M, θ.1 x ≠ 0) ∧ IsInvolutiveDistribution I θ.kerDistribution := by
  have hne_imp (hne : ∀ x : M, θ.1 x ≠ 0) :
      wedge θ (mextDerivₗ I 1 θ) = 0 ↔ IsInvolutiveDistribution I θ.kerDistribution := by
    have hmvf_zero : ∀ {U : Set M} {x : M} (_ : IsOpen U) (_ : x ∈ U)
        (Z : Π y : M, TangentSpace I y) (_ : ∀ y ∈ U, Z y ∈ θ.kerDistribution y)
        (v : TangentSpace I x), mvfderiv I (fun y ↦ θ.1 y ![Z y]) x v = 0 :=
      fun {_ x} hU hx Z hZ v ↦ by
        have hev : (fun y ↦ θ.1 y ![Z y]) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ SmoothForm.mem_kerDistribution.mp (hZ y hy)
        rw [hev.mvfderiv_eq, mvfderiv_const]; rfl
    have hproj_mem (y : M) (u w : TangentSpace I y) (hw : θ.1 y ![w] ≠ 0) :
        u - (θ.1 y ![u] / θ.1 y ![w]) • w ∈ θ.kerDistribution y := by
      rw [SmoothForm.mem_kerDistribution, ← SmoothForm.degreeOneEquiv_apply_apply_vec, map_sub,
        map_smul, smul_eq_mul, SmoothForm.degreeOneEquiv_apply_apply_vec,
        SmoothForm.degreeOneEquiv_apply_apply_vec, div_mul_cancel₀ _ hw, sub_self]
    refine ⟨fun hwedge ↦ isInvolutiveDistribution_iff.mpr fun U hU V W hV hW hVD hWD x hx ↦ ?_,
      fun hinv ↦ ?_⟩
    · rw [SmoothForm.mem_kerDistribution]; obtain ⟨ξ, hξ⟩ := RoughForm.exists_apply_ne_zero (hne x)
      have h3 : (wedge θ (mextDerivₗ I 1 θ)).1 x ![ξ, V x, W x] = 0 := by rw [hwedge]; rfl
      rw [wedge_one_two_apply, SmoothForm.mem_kerDistribution.mp (hVD x hx),
        SmoothForm.mem_kerDistribution.mp (hWD x hx), zero_mul, sub_zero, zero_mul, add_zero,
        mextDerivₗ_apply, mul_eq_zero] at h3
      have hdVW : mextDeriv θ.1 x ![V x, W x] = 0 := h3.resolve_left hξ
      rwa [SmoothForm.mextDeriv_apply_one (hV.mdifferentiableAt (hU.mem_nhds hx))
        (hW.mdifferentiableAt (hU.mem_nhds hx)), hmvf_zero hU hx W hWD (V x),
        hmvf_zero hU hx V hVD (W x), sub_self, zero_sub, neg_eq_zero] at hdVW
    · apply Subtype.ext; ext x v; rw [fin3_eq v, wedge_one_two_apply]
      obtain ⟨ξ, hξ⟩ := RoughForm.exists_apply_ne_zero (hne x)
      let c (u : TangentSpace I x) : ℝ := θ.1 x ![u] / θ.1 x ![ξ]
      have hd_ker (a b : TangentSpace I x) (ha : a ∈ θ.kerDistribution x)
          (hb : b ∈ θ.kerDistribution x) : (mextDerivₗ I 1 θ).1 x ![a, b] = 0 := by
        have h_ext (w : TangentSpace I x) :
            ∃ U, IsOpen U ∧ x ∈ U ∧ ContMDiffOn I I.tangent 1 (T% (FiberBundle.extend E w)) U := by
          obtain ⟨U, hU, _, hcd⟩ := (FiberBundle.contMDiffAt_extend (k := ∞) I E w).contMDiffOn
            (m := 1) (by simp) (by simp)
          rw [insert_eq_of_mem (mem_univ x), nhdsWithin_univ] at hU
          obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
          exact ⟨V, hVo, hxV, fun y hy ↦ (hcd y (hVU hy)).mono hVU⟩
        obtain ⟨V₁, hV₁, hx₁, hA₀⟩ := h_ext a; obtain ⟨V₂, hV₂, hx₂, hB₀⟩ := h_ext b
        obtain ⟨V₃, hV₃, hx₃, hΞ₀⟩ := h_ext ξ; let Ξ₀ := FiberBundle.extend E ξ
        obtain ⟨V₀, hV₀_sub, hV₀, hx₀⟩ := mem_nhds_iff.mp
          (((contMDiffWithinAt_eval_one (by simp) (hΞ₀ x hx₃)).contMDiffAt
            (hV₃.mem_nhds hx₃)).continuousAt.eventually_ne (by simpa only [Ξ₀,
              FiberBundle.extend_apply_self]))
        let W := V₀ ∩ V₁ ∩ V₂ ∩ V₃; have hW : IsOpen W := ((hV₀.inter hV₁).inter hV₂).inter hV₃
        have hxW : x ∈ W := ⟨⟨⟨hx₀, hx₁⟩, hx₂⟩, hx₃⟩
        let proj (Z : Π y : M, TangentSpace I y) (y : M) :=
          Z y - (θ.1 y ![Z y] / θ.1 y ![Ξ₀ y]) • Ξ₀ y
        have hpm (Z : Π y : M, TangentSpace I y) (y : M) (hy : y ∈ W) :=
          hproj_mem y (Z y) (Ξ₀ y) (hV₀_sub hy.1.1.1)
        have hps (Z : Π y : M, TangentSpace I y) (hZ : ContMDiffOn I I.tangent 1 (T% Z) W) :
            ContMDiffOn I I.tangent 1 (T% (fun y ↦ proj Z y)) W := fun y hy ↦ by
          have hΞ := (hΞ₀ y hy.2).mono fun z (hz : z ∈ W) ↦ hz.2
          exact (hZ y hy).sub_section (((contMDiffWithinAt_eval_one (by simp) (hZ y hy)).div₀
            (contMDiffWithinAt_eval_one (by simp) hΞ) (hV₀_sub hy.1.1.1)).smul_section hΞ)
        have hA_s := hps _ fun y hy ↦ (hA₀ y hy.1.1.2).mono fun z (hz : z ∈ W) ↦ hz.1.1.2
        have hB_s := hps _ fun y hy ↦ (hB₀ y hy.1.2).mono fun z (hz : z ∈ W) ↦ hz.1.2
        have hpx (u : TangentSpace I x) (hu : u ∈ θ.kerDistribution x) :
            proj (FiberBundle.extend E u) x = u := by
          simp only [proj, FiberBundle.extend_apply_self, SmoothForm.mem_kerDistribution.mp hu,
            zero_div, zero_smul, sub_zero]
        have hbr : θ.1 x ![VectorField.mlieBracket I (proj (FiberBundle.extend E a))
            (proj (FiberBundle.extend E b)) x] = 0 := SmoothForm.mem_kerDistribution.mp <|
          hinv.mlieBracket_mem hW (fun y hy ↦ (hA_s y hy).mdifferentiableWithinAt (by simp))
            (fun y hy ↦ (hB_s y hy).mdifferentiableWithinAt (by simp)) (hpm _) (hpm _) hxW
        rw [mextDerivₗ_apply, ← hpx a ha, ← hpx b hb, SmoothForm.mextDeriv_apply_one
          ((hA_s x hxW).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt (hW.mem_nhds hxW))
          ((hB_s x hxW).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt (hW.mem_nhds hxW)),
          hmvf_zero hW hxW _ (hpm _) _, hmvf_zero hW hxW _ (hpm _) _, hbr, sub_zero, sub_zero]
      let dω := mextDerivₗ I 1 θ
      have hd_split (a b : TangentSpace I x) :
          dω.1 x ![a, b] = c a * dω.1 x ![ξ, b - c b • ξ] - c b * dω.1 x ![ξ, a - c a • ξ] := by
        open SmoothBundleForm in
        conv_lhs => rw [← sub_add_cancel a (c a • ξ), ← sub_add_cancel b (c b • ξ)]
        rw [← eval₂_apply, eval₂_add_left, eval₂_add_right, eval₂_add_right, eval₂_smul_left,
          eval₂_smul_right, eval₂_smul_left, eval₂_smul_right, eval₂_self,
          eval₂_swap dω x (a - c a • ξ) ξ]
        simp only [eval₂_apply]; rw [hd_ker _ _ (hproj_mem x a ξ hξ) (hproj_mem x b ξ hξ)]; ring
      change θ.1 x ![v 0] * dω.1 x ![v 1, v 2] - θ.1 x ![v 1] * dω.1 x ![v 0, v 2] +
          θ.1 x ![v 2] * dω.1 x ![v 0, v 1] = 0
      rw [hd_split (v 1) (v 2), hd_split (v 0) (v 2), hd_split (v 0) (v 1)]
      simp only [c]; field_simp [hξ]; ring
  exact ⟨fun h ↦ ⟨h.1, (hne_imp h.1).mp h.2⟩, fun h ↦ ⟨h.1, (hne_imp h.1).mpr h.2⟩⟩

/-- **Negative Frobenius witness**: `TauCeti.standardContactForm` fails `IsIntegrableOneForm`. -/
theorem not_isIntegrableOneForm_standardContactForm :
    ¬ IsIntegrableOneForm TauCeti.standardContactForm := fun hint ↦
  TauCeti.not_isInvolutiveDistribution_standardContactDistribution <|
    TauCeti.kerDistribution_standardContactForm ▸
      ((isIntegrableOneForm_iff_isInvolutiveDistribution _).mp hint).2
end IntegrableOneForms

/-! ### 2. Godbillon–Vey `3`-Form, Gauge & Conformal Exactness, and Pullback Naturality -/
section GodbillonVeyInvariant
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
section
variable {M : Type*} {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
private theorem mextDerivₗ_twice_zero {k : ℕ} (φ : SmoothForm I M ℝ k) :
    mextDerivₗ I (k + 1) (mextDerivₗ I k φ) = 0 := by
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ (I := I) (M := M) (F := ℝ) k) φ

private theorem mextDerivₗ_wedge_eq_zero_of_frob {θ η : SmoothForm I M ℝ 1}
    (hFrob : mextDerivₗ I 1 θ = wedge θ η) : wedge θ (mextDerivₗ I 1 η) = 0 := by
  have hd2 : mextDerivₗ I (1 + 1) (wedge θ η) = 0 := hFrob ▸ mextDerivₗ_twice_zero θ
  rw [SmoothForm.mextDerivₗ_wedge, hFrob, smoothForm_wedge_self_right_one, map_zero, zero_add,
    pow_one, cast_smoothForm_self] at hd2; simpa using hd2

private theorem wedge_three_cyclic (α β γ : SmoothForm I M ℝ 1) :
    wedge α (wedge β γ) = wedge β (wedge γ α) := Subtype.ext <| by
  ext x v; rw [fin3_eq v, wedge_one_two_apply, wedge_one_two_apply]
  simp only [SmoothForm.wedge_apply_one_one]; ring

private theorem godbillonVey_mem_closedForms {θ η : SmoothForm I M ℝ 1}
    (ξ : Π x : M, TangentSpace I x) (hθξ : ∀ x : M, θ.1 x ![ξ x] = 1)
    (hFrob : mextDerivₗ I 1 θ = wedge θ η) : wedge η (mextDerivₗ I 1 η) ∈ closedForms I M 3 := by
  rw [mem_closedForms_iff_mextDerivₗ_eq_zero]
  change mextDerivₗ I (1 + 2) (wedge η (mextDerivₗ I 1 η)) = 0
  rw [SmoothForm.mextDerivₗ_wedge, mextDerivₗ_twice_zero η, map_zero, map_zero, smul_zero, add_zero]
  have hθdη := mextDerivₗ_wedge_eq_zero_of_frob hFrob
  let dη := mextDerivₗ I 1 η; let β : RoughForm I M ℝ 1 := RoughForm.interior ξ dη.1
  have hdη_eq : dη.1 = RoughForm.wedge θ.1 β := by
    ext x v; rw [fin2_eq v, RoughForm.wedge_apply_one_one]
    have h3 : (wedge θ dη).1 x ![ξ x, v 0, v 1] = 0 := by rw [hθdη]; rfl
    rw [wedge_one_two_apply, hθξ x, one_mul] at h3
    have hβ (w : TangentSpace I x) : β x ![w] = dη.1 x ![ξ x, w] := RoughForm.interior_apply ..
    rw [hβ (v 0), hβ (v 1)]; linarith
  have hdη2 : wedge dη dη = 0 := Subtype.ext <| by
    ext x v; rw [SmoothForm.coe_wedge]
    have hβθ : RoughForm.wedge θ.1 β = (-1 : ℝ) • RoughForm.wedge β θ.1 := by
      ext y w; simpa only [mul_one, pow_one, show (w ∘ Fin.cast (Nat.add_comm 1 1)) = w from
        funext fun i ↦ by fin_cases i <;> rfl, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply] using RoughForm.wedge_comm θ.1 β y w
    have h1 : RoughForm.wedge dη.1 dη.1 =
        (-1 : ℝ) • RoughForm.wedge (RoughForm.wedge β θ.1) dη.1 := by
      conv_lhs => arg 1; rw [hdη_eq, hβθ]
      rw [RoughForm.wedge_smul_left]
    have h0 : RoughForm.wedge θ.1 dη.1 = 0 := by rw [← SmoothForm.coe_wedge, hθdη]; rfl
    rw [h1, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, RoughForm.wedge_assoc, h0,
      RoughForm.wedge_zero_right]; simp
  rw [hdη2, map_zero]

private theorem godbillonVey_gauge_exact {θ η : SmoothForm I M ℝ 1}
    (hFrob : mextDerivₗ I 1 θ = wedge θ η) (g : C^∞⟮I, M; ℝ⟯) :
    let η₁ := η + funSMulₗ g θ; mextDerivₗ I 1 θ = wedge θ η₁ ∧
    wedge η₁ (mextDerivₗ I 1 η₁) - wedge η (mextDerivₗ I 1 η) ∈ exactForms I M 3 := by
  intro η₁; refine ⟨by rw [show η₁ = η + funSMulₗ g θ from rfl, map_add,
      smoothForm_wedge_funSMul_right, smoothForm_wedge_self_one, map_zero, add_zero, hFrob], ?_⟩
  rw [exactForms_succ, LinearMap.mem_range]; refine ⟨funSMulₗ g (mextDerivₗ I 1 θ), ?_⟩
  let dg := mextDerivₗ I 0 (ofFunction g)
  have hlhs : mextDerivₗ I 2 (funSMulₗ g (mextDerivₗ I 1 θ)) = wedge dg (wedge θ η) := by
    have h := mextDerivₗ_funSMul_one g (mextDerivₗ I 1 θ)
    rw [mextDerivₗ_twice_zero θ, map_zero, add_zero, cast_smoothForm_self] at h
    exact h.trans (by rw [hFrob])
  have hdη₁ : mextDerivₗ I 1 η₁ = mextDerivₗ I 1 η + (wedge dg θ + funSMulₗ g (wedge θ η)) := by
    rw [show η₁ = η + funSMulₗ g θ from rfl, map_add, mextDerivₗ_funSMul_one' g θ, hFrob]
  have hηt : wedge η (mextDerivₗ I 1 η₁) = wedge η (mextDerivₗ I 1 η) + wedge η (wedge dg θ) := by
    rw [hdη₁, map_add, map_add, smoothForm_wedge_funSMul_right,
      smoothForm_wedge_self_left_one θ η, map_zero, add_zero]
  have hgθ : wedge (funSMulₗ g θ) (mextDerivₗ I 1 η₁) = 0 := by
    rw [hdη₁]; simp only [map_add, smoothForm_wedge_funSMul_left, smoothForm_wedge_funSMul_right,
      mextDerivₗ_wedge_eq_zero_of_frob hFrob, smoothForm_wedge_self_mid_one, map_zero, add_zero,
      zero_add]; rw [smoothForm_wedge_self_left_one, map_zero]
  rw [hlhs, show η₁ = η + funSMulₗ g θ from rfl, map_add, LinearMap.add_apply, hηt, hgθ, add_zero,
    add_sub_cancel_left, wedge_three_cyclic dg θ η, wedge_three_cyclic θ η dg]

private theorem godbillonVey_conformal_exact {θ η : SmoothForm I M ℝ 1}
    (hFrob : mextDerivₗ I 1 θ = wedge θ η) (u : C^∞⟮I, M; ℝ⟯) :
    let expU : C^∞⟮I, M; ℝ⟯ :=
      ⟨fun x ↦ Real.exp (u x), Real.contDiff_exp.comp_contMDiff u.contMDiff⟩
    let θ' := funSMulₗ expU θ; let η' := η - mextDerivₗ I 0 (ofFunction u)
    mextDerivₗ I 1 θ' = wedge θ' η' ∧
    wedge η' (mextDerivₗ I 1 η') - wedge η (mextDerivₗ I 1 η) ∈ exactForms I M 3 := by
  intro expU θ' η'; let du := mextDerivₗ I 0 (ofFunction u)
  have hdexpU : mextDerivₗ I 0 (ofFunction expU) = funSMulₗ expU du := Subtype.ext <| by
    ext x v; rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, SmoothForm.coe_funSMulₗ,
      mextDerivₗ_apply, SmoothForm.coe_ofFunction]
    exact congrArg (fun φ ↦ φ v) (mextDeriv_ofFunction_comp_of_hasDerivAt (I := I) (f := u)
      (g := Real.exp) (g' := Real.exp (u x))
      (u.contMDiff.mdifferentiable (by simp) x) (Real.hasDerivAt_exp (u x)))
  refine ⟨by rw [show θ' = funSMulₗ expU θ from rfl, mextDerivₗ_funSMul_one' expU θ, hdexpU,
      smoothForm_wedge_funSMul_left, smoothForm_wedge_one_comm du θ, map_neg, hFrob,
      show η' = η - du from rfl, map_sub, smoothForm_wedge_funSMul_left,
      smoothForm_wedge_funSMul_left]; abel, ?_⟩
  rw [exactForms_succ, LinearMap.mem_range]; refine ⟨-wedge η du, ?_⟩
  have hd_du : mextDerivₗ I 1 du = 0 := mextDerivₗ_twice_zero (ofFunction u)
  have hleib := SmoothForm.mextDerivₗ_wedge (I := I) η du
  rw [hd_du, map_zero, map_zero, smul_zero, add_zero, cast_smoothForm_self] at hleib
  have hcomm : wedge (mextDerivₗ I 1 η) du = wedge du (mextDerivₗ I 1 η) := Subtype.ext <| by
    ext x v; have hc := SmoothForm.wedge_comm (mextDerivₗ I 1 η) du x v
    rwa [show (v ∘ Fin.cast (Nat.add_comm 1 2)) = v from funext fun i ↦ by fin_cases i <;> rfl,
      pow_two, neg_one_mul, neg_neg, one_smul] at hc
  rw [map_neg]; change -mextDerivₗ I (1 + 1) (wedge η du) = _
  rw [hleib, hcomm, show η' = η - du from rfl, map_sub (mextDerivₗ I 1), hd_du, sub_zero,
    map_sub, LinearMap.sub_apply, sub_sub_cancel_left]

/-- **Godbillon–Vey Closedness, Gauge Exactness, and Conformal Exactness Theorem**:
for `dω = ω ∧ η` with transverse field `ξ` (`ω(ξ) = 1`): (1) `η ∧ dη` is closed; (2) shifting
`η ↦ η + g • ω` changes `η ∧ dη` by an exact `3`-form; (3) rescaling `ω ↦ e^u • ω` with
`η' = η - du` changes `η ∧ dη` by `d(-(η ∧ du))`. -/
theorem godbillonVeyThreeForm_closed_gaugeExact {θ η : SmoothForm I M ℝ 1}
    (ξ : Π x : M, TangentSpace I x) (hθξ : ∀ x : M, θ.1 x ![ξ x] = 1)
    (hFrob : mextDerivₗ I 1 θ = wedge θ η) :
    (wedge η (mextDerivₗ I 1 η) ∈ closedForms I M 3) ∧
    (∀ g : C^∞⟮I, M; ℝ⟯, let η₁ := η + funSMulₗ g θ; mextDerivₗ I 1 θ = wedge θ η₁ ∧
      wedge η₁ (mextDerivₗ I 1 η₁) - wedge η (mextDerivₗ I 1 η) ∈ exactForms I M 3) ∧
    (∀ u : C^∞⟮I, M; ℝ⟯,
      let expU : C^∞⟮I, M; ℝ⟯ :=
        ⟨fun x ↦ Real.exp (u x), Real.contDiff_exp.comp_contMDiff u.contMDiff⟩
      let θ' := funSMulₗ expU θ; let η' := η - mextDerivₗ I 0 (ofFunction u)
      mextDerivₗ I 1 θ' = wedge θ' η' ∧
      wedge η' (mextDerivₗ I 1 η') - wedge η (mextDerivₗ I 1 η) ∈ exactForms I M 3) :=
  ⟨godbillonVey_mem_closedForms ξ hθξ hFrob, godbillonVey_gauge_exact hFrob,
    godbillonVey_conformal_exact hFrob⟩
end
/-- **Godbillon–Vey cohomology class** `gv(ω) = [η ∧ dη] ∈ H³_dR(M)`. -/
def godbillonVeyCohomologyClass (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {θ η : SmoothForm I M ℝ 1}
    (ξ : Π x : M, TangentSpace I x) (hθξ : ∀ x : M, θ.1 x ![ξ x] = 1)
    (hFrob : mextDerivₗ I 1 θ = wedge θ η) : deRhamCohomology I M 3 :=
  deRhamCohomology.mk I 3
    ⟨wedge η (mextDerivₗ I 1 η), (godbillonVeyThreeForm_closed_gaugeExact ξ hθξ hFrob).1⟩
variable {M : Type*} {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
/-- Definitional unfolding of `godbillonVeyCohomologyClass`. -/
theorem godbillonVeyCohomologyClass_def {θ η : SmoothForm I M ℝ 1}
    (ξ : Π x : M, TangentSpace I x) (hθξ : ∀ x : M, θ.1 x ![ξ x] = 1)
    (hFrob : mextDerivₗ I 1 θ = wedge θ η) :
    godbillonVeyCohomologyClass I M ξ hθξ hFrob = deRhamCohomology.mk I 3
      ⟨wedge η (mextDerivₗ I 1 η), (godbillonVeyThreeForm_closed_gaugeExact ξ hθξ hFrob).1⟩ := by
  rw [godbillonVeyCohomologyClass]

/-- Independence of `godbillonVeyCohomologyClass` from the choice of auxiliary `1`-form `η`. -/
theorem godbillonVeyCohomologyClass_eq_of_eq_wedge {θ η η' : SmoothForm I M ℝ 1}
    (ξ : Π x : M, TangentSpace I x) (hθξ : ∀ x : M, θ.1 x ![ξ x] = 1)
    (hFrob : mextDerivₗ I 1 θ = wedge θ η) (hFrob' : mextDerivₗ I 1 θ = wedge θ η') :
    godbillonVeyCohomologyClass I M ξ hθξ hFrob' = godbillonVeyCohomologyClass I M ξ hθξ hFrob := by
  have hθ_ne : ∀ x : M, θ.1 x ≠ 0 := fun x h0 ↦ by
    have h1 := hθξ x; rw [h0] at h1; exact (one_ne_zero (α := ℝ)) (by simpa using h1.symm)
  have hker : ∀ x : M, RoughForm.ker θ.1 x ≤ RoughForm.ker (η' - η).1 x := fun x v hv ↦ by
    rw [RoughForm.mem_ker] at hv ⊢; obtain ⟨w, hw⟩ := RoughForm.exists_apply_ne_zero (hθ_ne x)
    have h0 : (wedge θ (η' - η)).1 x ![w, v] = 0 := by
      rw [map_sub, ← hFrob', ← hFrob, sub_self]; rfl
    rw [SmoothForm.wedge_apply_one_one, hv, zero_mul, sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left hw
  obtain ⟨g, ⟨hg, hgeq⟩, _⟩ := SmoothForm.existsUnique_fun_smul_of_ker_le hθ_ne hker
  let gC : C^∞⟮I, M; ℝ⟯ := ⟨g, hg⟩
  have hη'_eq : η' = η + funSMulₗ gC θ := Subtype.ext <| funext fun x ↦ by
    rw [Submodule.coe_add, Pi.add_apply, SmoothForm.coe_funSMulₗ]
    exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm, gC] using hgeq x)
  rw [godbillonVeyCohomologyClass_def, godbillonVeyCohomologyClass_def, ← sub_eq_zero, ← map_sub,
    deRhamCohomology.mk_eq_zero_iff]
  change wedge η' (mextDerivₗ I 1 η') - wedge η (mextDerivₗ I 1 η) ∈ exactForms I M 3
  simpa only [← hη'_eq] using (godbillonVeyThreeForm_closed_gaugeExact ξ hθξ hFrob).2.1 gC |>.2

/-- **Naturality of the Godbillon–Vey cohomology class** under smooth maps `f : N → M`. -/
theorem godbillonVeyCohomologyClass_map {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] (f : N → M) (hf : ContMDiff J I ∞ f) {θ η : SmoothForm I M ℝ 1}
    (ξM : Π x : M, TangentSpace I x) (hθξM : ∀ x : M, θ.1 x ![ξM x] = 1)
    (hFrob : mextDerivₗ I 1 θ = wedge θ η) (ξN : Π y : N, TangentSpace J y)
    (hθξN : ∀ y : N, (mpullback f hf θ).1 y ![ξN y] = 1) :
    deRhamCohomology.map f hf 3 (godbillonVeyCohomologyClass I M ξM hθξM hFrob) =
      godbillonVeyCohomologyClass J N ξN hθξN (η := mpullback f hf η) (by
        rw [SmoothForm.mextDerivₗ_mpullback, hFrob, SmoothForm.mpullback_wedge]) := by
  rw [godbillonVeyCohomologyClass_def, godbillonVeyCohomologyClass_def, deRhamCohomology.map_mk]
  congr 1; apply Subtype.ext; rw [closedForms.coe_mpullback]
  simp only [SmoothForm.mextDerivₗ_mpullback]
  exact SmoothForm.mpullback_wedge f hf η (mextDerivₗ I 1 η)
end GodbillonVeyInvariant

/-! ### 3. Roussarie's `SL(2, ℝ)` Anosov Foliation Witness -/
section RoussarieSL2Witness
/-- An **`SL(2, ℝ)` Maurer–Cartan coframe** on `M`: smooth `1`-forms `(θ_H, θ_E, θ_F)` satisfying
`dθ_H = -θ_E ∧ θ_F`, `dθ_E = -2 θ_H ∧ θ_E`, `dθ_F = 2 θ_H ∧ θ_F`, and `θ_H ∧ θ_E ∧ θ_F ≠ 0`. -/
structure SL2MaurerCartanCoframe {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- Cartan `1`-form `θ_H`. -/
  thetaH : SmoothForm I M ℝ 1
  /-- Positive root `1`-form `θ_E`. -/
  thetaE : SmoothForm I M ℝ 1
  /-- Negative root `1`-form `θ_F`. -/
  thetaF : SmoothForm I M ℝ 1
  /-- Structure equation `dθ_H = -(θ_E ∧ θ_F)`. -/
  d_thetaH : mextDerivₗ I 1 thetaH = -wedge thetaE thetaF
  /-- Structure equation `dθ_E = -2 • (θ_H ∧ θ_E)`. -/
  d_thetaE : mextDerivₗ I 1 thetaE = (-2 : ℝ) • wedge thetaH thetaE
  /-- Structure equation `dθ_F = 2 • (θ_H ∧ θ_F)`. -/
  d_thetaF : mextDerivₗ I 1 thetaF = (2 : ℝ) • wedge thetaH thetaF
  /-- Nowhere-vanishing volume form `θ_H ∧ θ_E ∧ θ_F ≠ 0`. -/
  volume_ne_zero : ∀ x : M, (wedge thetaH (wedge thetaE thetaF)).1 x ≠ 0
section CoframeTheorems
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- For any `SL2MaurerCartanCoframe`, `θ_E` is nonsingular integrable with `dθ_E = θ_E ∧ (2 θ_H)`
and Godbillon–Vey `3`-form `-4 • (θ_H ∧ θ_E ∧ θ_F)`. -/
theorem SL2MaurerCartanCoframe.isIntegrableOneForm_thetaE (c : SL2MaurerCartanCoframe I M) :
    IsIntegrableOneForm c.thetaE ∧
    mextDerivₗ I 1 c.thetaE = wedge c.thetaE ((2 : ℝ) • c.thetaH) ∧
    wedge ((2 : ℝ) • c.thetaH) (mextDerivₗ I 1 ((2 : ℝ) • c.thetaH)) =
      (-4 : ℝ) • wedge c.thetaH (wedge c.thetaE c.thetaF) := by
  have hne : ∀ x : M, c.thetaE.1 x ≠ 0 := fun x h0 ↦ c.volume_ne_zero x <| by
    ext v; rw [fin3_eq v, wedge_one_two_apply]; simp [SmoothForm.wedge_apply_one_one, h0]
  have hdE : mextDerivₗ I 1 c.thetaE = wedge c.thetaE ((2 : ℝ) • c.thetaH) := by
    rw [c.d_thetaE, smoothForm_wedge_one_comm c.thetaH c.thetaE, map_smul, smul_neg,
      ← neg_smul, show -(-2 : ℝ) = (2 : ℝ) by norm_num]
  refine ⟨⟨hne, by rw [hdE, map_smul, map_smul, smoothForm_wedge_self_mid_one, smul_zero]⟩, hdE, ?_⟩
  rw [map_smul, LinearMap.smul_apply, map_smul, c.d_thetaH, smul_neg, map_neg, map_smul,
    smul_neg, smul_smul, show (2 : ℝ) * 2 = 4 by norm_num, ← neg_smul]

/-- On any compact, nonempty, boundaryless, Hausdorff smooth 3-manifold `M` carrying an
`SL2MaurerCartanCoframe`, the Godbillon–Vey cohomology class `[GV(θ_E)]` is nonzero in
`deRhamCohomology I M 3`. -/
theorem godbillonVeyCohomologyClass_ne_zero_of_coframe
    [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [Nonempty M]
    (hdim : Module.finrank ℝ E = 3) (c : SL2MaurerCartanCoframe I M) :
    ∃ (ξ : Π x : M, TangentSpace I x) (hξ : ∀ x : M, c.thetaE.1 x ![ξ x] = 1),
      godbillonVeyCohomologyClass I M ξ hξ c.isIntegrableOneForm_thetaE.2.1 ≠ 0 := by
  open TauCeti.Manifold.Orientation in
  have hex (x : M) : ∃ v : TangentSpace I x, c.thetaE.1 x ![v] = 1 :=
    let ⟨w, hw⟩ := RoughForm.exists_apply_ne_zero (c.isIntegrableOneForm_thetaE.1.1 x)
    ⟨(c.thetaE.1 x ![w])⁻¹ • w, by
      rw [← SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul, smul_eq_mul,
        SmoothForm.degreeOneEquiv_apply_apply_vec, inv_mul_cancel₀ hw]⟩
  choose ξ hξ using hex; refine ⟨ξ, hξ, fun h0 ↦ ?_⟩
  let η := (2 : ℝ) • c.thetaH; let Ω := wedge c.thetaH (wedge c.thetaE c.thetaF)
  let hΩs := Ω.isSmoothForm.of_le bot_le; let o := ofTopForm hdim Ω.1 hΩs c.volume_ne_zero
  have hint_pos : 0 < TauCeti.integralTopForm o Ω.1 := by
    obtain ⟨x₀⟩ := ‹Nonempty M›
    have hdx : Module.finrank ℝ (TangentSpace I x₀) = 3 := by
      simpa using finrank_tangentSpace_eq o x₀
    let b₀ := (Module.finBasisOfFinrankEq ℝ (TangentSpace I x₀) hdx).adjustToOrientation
      (o.orientationAt x₀)
    have hpos := fun (x : M) b (hb : b.orientation = o.orientationAt x) ↦
      (orientation_eq_orientationAt_ofTopForm_iff hdim hΩs c.volume_ne_zero b).mp hb
    exact TauCeti.integralTopForm_pos o hΩs
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
      (fun x b hb ↦ (hpos x b hb).le)
      ⟨x₀, b₀, Module.Basis.orientation_adjustToOrientation _ _,
        hpos x₀ b₀ (Module.Basis.orientation_adjustToOrientation _ _)⟩
  have hgv_ne : TauCeti.integralTopForm o (wedge η (mextDerivₗ I 1 η)).1 ≠ 0 := by
    rw [c.isIntegrableOneForm_thetaE.2.2, Submodule.coe_smul, TauCeti.integralTopForm_smul]
    exact mul_ne_zero (by norm_num) hint_pos.ne'
  rw [godbillonVeyCohomologyClass_def, deRhamCohomology.mk_eq_zero_iff] at h0
  change wedge η (mextDerivₗ I 1 η) ∈ exactForms I M 3 at h0
  rw [exactForms_succ, LinearMap.mem_range] at h0; obtain ⟨ψ, hψ⟩ := h0
  rw [← hψ, mextDerivₗ_apply] at hgv_ne
  exact hgv_ne (TauCeti.integralTopForm_mextDeriv_eq_zero o (ψ.isSmoothForm.of_le (by simp))
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)))
end CoframeTheorems
/-! #### Explicit Iwasawa Coframe on `TauCeti.SL2Tilde` -/
private abbrev sl2I := 𝓘(ℝ, ℝ × ℝ × ℝ)

private def sl2Fn (f : ℝ × ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : C^∞⟮sl2I, SL2Tilde; ℝ⟯ :=
  ⟨f ∘ SL2Tilde.toProd,
    hf.contMDiff.comp (SL2Tilde.coe_toProdDiffeomorph ▸ SL2Tilde.toProdDiffeomorph.contMDiff)⟩

private theorem mextDeriv_sl2Fn_apply (f : ℝ × ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (p : SL2Tilde) (u : TangentSpace sl2I p) :
    (mextDerivₗ sl2I 0 (ofFunction (sl2Fn f hf))).1 p ![u] =
      fderiv ℝ f (SL2Tilde.toProd p) (tangentSpaceCastModel sl2I p u) := by
  rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply]
  have h := mfderiv_comp p (hf.contMDiff.mdifferentiable (by simp) (SL2Tilde.toProd p))
    ((SL2Tilde.coe_toProdDiffeomorph ▸ SL2Tilde.toProdDiffeomorph.contMDiff).mdifferentiable
      (by simp) p)
  change mfderiv sl2I 𝓘(ℝ) (f ∘ SL2Tilde.toProd) p u = _
  rw [h, ContinuousLinearMap.comp_apply, SL2Tilde.mfderiv_toProd_apply, mfderiv_eq_fderiv]; rfl

private def sl2Form (f1 f2 f3 : ℝ × ℝ × ℝ → ℝ)
    (hf1 : ContDiff ℝ ∞ f1) (hf2 : ContDiff ℝ ∞ f2) (hf3 : ContDiff ℝ ∞ f3) :
    SmoothForm sl2I SL2Tilde ℝ 1 :=
  funSMulₗ (sl2Fn f1 hf1) (mextDerivₗ sl2I 0 (ofFunction (sl2Fn (·.1) contDiff_fst))) +
    funSMulₗ (sl2Fn f2 hf2)
      (mextDerivₗ sl2I 0 (ofFunction (sl2Fn (·.2.1) (contDiff_fst.comp contDiff_snd)))) +
    funSMulₗ (sl2Fn f3 hf3)
      (mextDerivₗ sl2I 0 (ofFunction (sl2Fn (·.2.2) (contDiff_snd.comp contDiff_snd))))

private theorem fderiv_coord_proj (r v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ q.1) r v = v.1 ∧
    fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.1) r v = v.2.1 ∧
    fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ q.2.2) r v = v.2.2 := by
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := r)
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) r :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1) _ r := hasFDerivAt_fst.comp r hs
  have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2) _ r := hasFDerivAt_snd.comp r hs
  exact ⟨by rw [h1.fderiv]; rfl, by rw [h2.fderiv]; rfl, by rw [h3.fderiv]; rfl⟩

private theorem sl2Form_apply (f1 f2 f3 : ℝ × ℝ × ℝ → ℝ)
    (hf1 : ContDiff ℝ ∞ f1) (hf2 : ContDiff ℝ ∞ f2) (hf3 : ContDiff ℝ ∞ f3)
    (p : SL2Tilde) (u : TangentSpace sl2I p) :
    (sl2Form f1 f2 f3 hf1 hf2 hf3).1 p ![u] =
      f1 (SL2Tilde.toProd p) * (tangentSpaceCastModel sl2I p u).1 +
      f2 (SL2Tilde.toProd p) * (tangentSpaceCastModel sl2I p u).2.1 +
      f3 (SL2Tilde.toProd p) * (tangentSpaceCastModel sl2I p u).2.2 := by
  have hp := fderiv_coord_proj (SL2Tilde.toProd p) (tangentSpaceCastModel sl2I p u)
  rw [sl2Form]; simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    mextDeriv_sl2Fn_apply, hp.1, hp.2.1, hp.2.2]; rfl

private theorem eval₂_mextDeriv_sl2Form (f1 f2 f3 : ℝ × ℝ × ℝ → ℝ)
    (hf1 : ContDiff ℝ ∞ f1) (hf2 : ContDiff ℝ ∞ f2) (hf3 : ContDiff ℝ ∞ f3)
    (p : SL2Tilde) (u w : TangentSpace sl2I p) :
    let u₀ := tangentSpaceCastModel sl2I p u; let w₀ := tangentSpaceCastModel sl2I p w
    (mextDerivₗ sl2I 1 (sl2Form f1 f2 f3 hf1 hf2 hf3)).eval₂ p u w =
      (fderiv ℝ f1 (SL2Tilde.toProd p) u₀ * w₀.1 - fderiv ℝ f1 (SL2Tilde.toProd p) w₀ * u₀.1) +
      (fderiv ℝ f2 (SL2Tilde.toProd p) u₀ * w₀.2.1 - fderiv ℝ f2 (SL2Tilde.toProd p) w₀ * u₀.2.1) +
      (fderiv ℝ f3 (SL2Tilde.toProd p) u₀ * w₀.2.2 -
        fderiv ℝ f3 (SL2Tilde.toProd p) w₀ * u₀.2.2) := by
  intro u₀ w₀; have hu := fderiv_coord_proj (SL2Tilde.toProd p) u₀
  have hw := fderiv_coord_proj (SL2Tilde.toProd p) w₀
  rw [sl2Form, map_add, map_add, mextDerivₗ_funSMul_one', mextDerivₗ_funSMul_one',
    mextDerivₗ_funSMul_one', mextDerivₗ_twice_zero, mextDerivₗ_twice_zero, mextDerivₗ_twice_zero,
    map_zero, map_zero, map_zero, add_zero, add_zero, add_zero, SmoothBundleForm.eval₂_add,
    SmoothBundleForm.eval₂_add, SmoothForm.eval₂_wedge_one_one, SmoothForm.eval₂_wedge_one_one,
    SmoothForm.eval₂_wedge_one_one]
  simp only [mextDeriv_sl2Fn_apply]; dsimp only [u₀, w₀] at hu hw ⊢
  rw [hu.1, hw.1, hu.2.1, hw.2.1, hu.2.2, hw.2.2]

private abbrev sl2FH1 (r : ℝ × ℝ × ℝ) := -(1 / 2 : ℝ) * Real.sin (2 * r.2.2) * Real.exp (-r.2.1)

private abbrev sl2FH2 (r : ℝ × ℝ × ℝ) := (1 / 2 : ℝ) * Real.cos (2 * r.2.2)

private abbrev sl2FE1 (r : ℝ × ℝ × ℝ) := (Real.cos r.2.2) ^ 2 * Real.exp (-r.2.1)

private abbrev sl2FE2 (r : ℝ × ℝ × ℝ) := (1 / 2 : ℝ) * Real.sin (2 * r.2.2)

private abbrev sl2FF1 (r : ℝ × ℝ × ℝ) := -((Real.sin r.2.2) ^ 2) * Real.exp (-r.2.1)

private def sl2ThetaH : SmoothForm sl2I SL2Tilde ℝ 1 :=
  sl2Form sl2FH1 sl2FH2 (fun _ ↦ 0)
    ((contDiff_const.mul (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).sin).mul
      (contDiff_fst.comp contDiff_snd).neg.exp)
    (contDiff_const.mul (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).cos) contDiff_const

private def sl2ThetaE : SmoothForm sl2I SL2Tilde ℝ 1 :=
  sl2Form sl2FE1 sl2FE2 (fun _ ↦ 1)
    (((contDiff_snd.comp contDiff_snd).cos.pow 2).mul (contDiff_fst.comp contDiff_snd).neg.exp)
    (contDiff_const.mul (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).sin) contDiff_const

private def sl2ThetaF : SmoothForm sl2I SL2Tilde ℝ 1 :=
  sl2Form sl2FF1 sl2FE2 (fun _ ↦ -1)
    (((contDiff_snd.comp contDiff_snd).sin.pow 2).neg.mul (contDiff_fst.comp contDiff_snd).neg.exp)
    (contDiff_const.mul (contDiff_const.mul (contDiff_snd.comp contDiff_snd)).sin) contDiff_const

private theorem fderiv_sl2_coeffs (r v : ℝ × ℝ × ℝ) :
    fderiv ℝ sl2FH1 r v = -(1 / 2 : ℝ) * (2 * Real.cos (2 * r.2.2) * v.2.2 * Real.exp (-r.2.1) -
      Real.sin (2 * r.2.2) * Real.exp (-r.2.1) * v.2.1) ∧
    fderiv ℝ sl2FH2 r v = -Real.sin (2 * r.2.2) * v.2.2 ∧
    fderiv ℝ sl2FE1 r v = -2 * Real.cos r.2.2 * Real.sin r.2.2 * Real.exp (-r.2.1) * v.2.2 -
      (Real.cos r.2.2) ^ 2 * Real.exp (-r.2.1) * v.2.1 ∧
    fderiv ℝ sl2FE2 r v = Real.cos (2 * r.2.2) * v.2.2 ∧
    fderiv ℝ sl2FF1 r v = -2 * Real.sin r.2.2 * Real.cos r.2.2 * Real.exp (-r.2.1) * v.2.2 +
      (Real.sin r.2.2) ^ 2 * Real.exp (-r.2.1) * v.2.1 := by
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := r)
  have hdy : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1) _ r := hasFDerivAt_fst.comp r hs
  have hdz : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2) _ r := hasFDerivAt_snd.comp r hs
  have h1 : HasFDerivAt sl2FH1 _ r :=
    ((hdz.const_mul 2).sin.const_mul (-(1 / 2 : ℝ))).mul hdy.neg.exp
  have h2 : HasFDerivAt sl2FH2 _ r := (hdz.const_mul 2).cos.const_mul (1 / 2 : ℝ)
  have h3 : HasFDerivAt sl2FE1 _ r := (hdz.cos.pow 2).mul hdy.neg.exp
  have h4 : HasFDerivAt sl2FE2 _ r := (hdz.const_mul 2).sin.const_mul (1 / 2 : ℝ)
  have h5 : HasFDerivAt sl2FF1 _ r := (hdz.sin.pow 2).neg.mul hdy.neg.exp
  exact ⟨by rw [h1.fderiv]; simp; ring, by rw [h2.fderiv]; simp; ring,
    by rw [h3.fderiv]; simp; ring, by rw [h4.fderiv]; simp; ring, by rw [h5.fderiv]; simp; ring⟩

/-- **Roussarie's Explicit `SL(2, ℝ)` Anosov Coframe on `TauCeti.SL2Tilde`**:
`θ_H = -(1/2) sin(2z) e^{-y} dx + (1/2) cos(2z) dy`,
`θ_E = cos²(z) e^{-y} dx + (1/2) sin(2z) dy + dz`,
`θ_F = -sin²(z) e^{-y} dx + (1/2) sin(2z) dy - dz`. -/
def roussarieSL2TildeCoframe : SL2MaurerCartanCoframe 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.SL2Tilde where
  thetaH := sl2ThetaH; thetaE := sl2ThetaE; thetaF := sl2ThetaF
  d_thetaH := SmoothBundleForm.ext_eval₂ fun p u w ↦ by
    rw [sl2ThetaH, eval₂_mextDeriv_sl2Form, SmoothBundleForm.eval₂_neg,
      SmoothForm.eval₂_wedge_one_one, sl2ThetaE, sl2ThetaF,
      (hasFDerivAt_const (0 : ℝ) (SL2Tilde.toProd p)).fderiv]
    simp only [sl2Form_apply, zero_apply]
    set r := SL2Tilde.toProd p; set a := tangentSpaceCastModel sl2I p u
    set b := tangentSpaceCastModel sl2I p w; have ha := fderiv_sl2_coeffs r a
    have hb := fderiv_sl2_coeffs r b; rw [ha.1, hb.1, ha.2.1, hb.2.1]
    simp only [sl2FE1, sl2FE2, sl2FF1]; rw [Real.sin_two_mul, Real.cos_two_mul', show
      Real.sin r.2.2 ^ 2 = 1 - Real.cos r.2.2 ^ 2 by linarith [Real.cos_sq_add_sin_sq r.2.2]]; ring
  d_thetaE := SmoothBundleForm.ext_eval₂ fun p u w ↦ by
    rw [sl2ThetaE, eval₂_mextDeriv_sl2Form, SmoothForm.eval₂_smul, SmoothForm.eval₂_wedge_one_one,
      sl2ThetaH, (hasFDerivAt_const (1 : ℝ) (SL2Tilde.toProd p)).fderiv]
    simp only [sl2Form_apply, zero_apply, smul_eq_mul]
    set r := SL2Tilde.toProd p; set a := tangentSpaceCastModel sl2I p u
    set b := tangentSpaceCastModel sl2I p w; have ha := fderiv_sl2_coeffs r a
    have hb := fderiv_sl2_coeffs r b; rw [ha.2.2.1, hb.2.2.1, ha.2.2.2.1, hb.2.2.2.1]
    simp only [sl2FH1, sl2FH2, sl2FE1, sl2FE2]; rw [Real.sin_two_mul, Real.cos_two_mul']
    linear_combination Real.exp (-r.2.1) * (Real.cos r.2.2) ^ 2 *
      (a.2.1 * b.1 - a.1 * b.2.1) * Real.cos_sq_add_sin_sq r.2.2
  d_thetaF := SmoothBundleForm.ext_eval₂ fun p u w ↦ by
    rw [sl2ThetaF, eval₂_mextDeriv_sl2Form, SmoothForm.eval₂_smul, SmoothForm.eval₂_wedge_one_one,
      sl2ThetaH, (hasFDerivAt_const (-1 : ℝ) (SL2Tilde.toProd p)).fderiv]
    simp only [sl2Form_apply, zero_apply, smul_eq_mul]
    set r := SL2Tilde.toProd p; set a := tangentSpaceCastModel sl2I p u
    set b := tangentSpaceCastModel sl2I p w; have ha := fderiv_sl2_coeffs r a
    have hb := fderiv_sl2_coeffs r b; rw [ha.2.2.2.2, hb.2.2.2.2, ha.2.2.2.1, hb.2.2.2.1]
    simp only [sl2FH1, sl2FH2, sl2FE2, sl2FF1]; rw [Real.sin_two_mul, Real.cos_two_mul']
    linear_combination Real.exp (-r.2.1) * (Real.sin r.2.2) ^ 2 *
      (a.1 * b.2.1 - a.2.1 * b.1) * Real.cos_sq_add_sin_sq r.2.2
  volume_ne_zero := fun p h0 ↦ by
    let e (v : ℝ × ℝ × ℝ) := (tangentSpaceCastModel sl2I p).symm v
    have hval := congrArg (fun φ ↦ φ ![e (1, 0, 0), e (0, 1, 0), e (0, 0, 1)]) h0
    rw [wedge_one_two_apply] at hval
    simp only [SmoothForm.wedge_apply_one_one, sl2ThetaH, sl2ThetaE, sl2ThetaF, sl2Form_apply,
      e, ContinuousLinearEquiv.apply_symm_apply, ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply, sl2FH1, sl2FH2, sl2FE1, sl2FE2, sl2FF1] at hval
    set r := SL2Tilde.toProd p; rw [Real.sin_two_mul, Real.cos_two_mul'] at hval
    exact (show (1 / 2 : ℝ) * Real.exp (-r.2.1) ≠ 0 from
      mul_ne_zero (by norm_num) (Real.exp_pos (-r.2.1)).ne') (by
      linear_combination hval - (1 / 2 : ℝ) * Real.exp (-r.2.1) *
        (Real.cos r.2.2 ^ 2 + Real.sin r.2.2 ^ 2 + 1) * Real.cos_sq_add_sin_sq r.2.2)

/-- **Roussarie `SL(2, ℝ)` Godbillon–Vey Nontriviality Witness**:
Roussarie's coframe defines an integrable `1`-form `θ_E` with `dθ_E = θ_E ∧ (2 θ_H)` whose
Godbillon–Vey `3`-form `(2 θ_H) ∧ d(2 θ_H)` vanishes nowhere on `TauCeti.SL2Tilde`. -/
theorem roussarieSL2Tilde_godbillonVey_nontrivial :
    let c := roussarieSL2TildeCoframe
    IsIntegrableOneForm c.thetaE ∧
    mextDerivₗ 𝓘(ℝ, ℝ × ℝ × ℝ) 1 c.thetaE = wedge c.thetaE ((2 : ℝ) • c.thetaH) ∧
    (∀ p : TauCeti.SL2Tilde,
      (wedge ((2 : ℝ) • c.thetaH)
        (mextDerivₗ 𝓘(ℝ, ℝ × ℝ × ℝ) 1 ((2 : ℝ) • c.thetaH))).1 p ≠ 0) := by
  refine ⟨roussarieSL2TildeCoframe.isIntegrableOneForm_thetaE.1,
    roussarieSL2TildeCoframe.isIntegrableOneForm_thetaE.2.1, fun p h0 ↦ ?_⟩
  rw [roussarieSL2TildeCoframe.isIntegrableOneForm_thetaE.2.2] at h0
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_zero] at h0
  exact roussarieSL2TildeCoframe.volume_ne_zero p (h0.resolve_left (by norm_num))
end RoussarieSL2Witness

/-! ### 4. Transverse Germinal Holonomy, Reeb Stability, and Thurston Stability -/
section GerminalHolonomyAndStability
/-- Predicate expressing that `f : ℝ → ℝ` is a `C¹` local diffeomorphism fixing `0`. -/
def IsLocalDiffAtZero (f : ℝ → ℝ) : Prop := f 0 = 0 ∧ ContDiffAt ℝ 1 f 0 ∧ deriv f 0 ≠ 0

/-- Definitional unfolding of `IsLocalDiffAtZero`. -/
theorem isLocalDiffAtZero_def (f : ℝ → ℝ) :
    IsLocalDiffAtZero f = (f 0 = 0 ∧ ContDiffAt ℝ 1 f 0 ∧ deriv f 0 ≠ 0) := by
  rw [IsLocalDiffAtZero]

/-- Characterization of `IsLocalDiffAtZero`. -/
@[simp] theorem isLocalDiffAtZero_iff (f : ℝ → ℝ) :
    IsLocalDiffAtZero f ↔ f 0 = 0 ∧ ContDiffAt ℝ 1 f 0 ∧ deriv f 0 ≠ 0 := Iff.rfl

private theorem isLocalDiffAtZero_id : IsLocalDiffAtZero id := ⟨rfl, contDiffAt_id, by simp⟩

private theorem isLocalDiffAtZero_comp {f g : ℝ → ℝ}
    (hf : IsLocalDiffAtZero f) (hg : IsLocalDiffAtZero g) : IsLocalDiffAtZero (f ∘ g) := by
  have hfcd : ContDiffAt ℝ 1 f (g 0) := by rw [hg.1]; exact hf.2.1
  refine ⟨by simp [hf.1, hg.1], hfcd.comp 0 hg.2.1, ?_⟩
  rw [deriv_comp 0 (hfcd.differentiableAt one_ne_zero) (hg.2.1.differentiableAt one_ne_zero), hg.1]
  exact mul_ne_zero hf.2.2 hg.2.2

/-- **Group of `C¹` local diffeomorphism germs `(ℝ, 0) → (ℝ, 0)`**. -/
structure DiffGermAtZero where
  /-- Underlying filter germ at `0 : ℝ`. -/
  germ : Filter.Germ (𝓝 (0 : ℝ)) ℝ
  /-- Existence of a `C¹` local diffeomorphism representative fixing `0`. -/
  isLocalDiff : ∃ f : ℝ → ℝ, (f : Filter.Germ (𝓝 (0 : ℝ)) ℝ) = germ ∧ IsLocalDiffAtZero f

@[ext] theorem DiffGermAtZero.ext {x y : DiffGermAtZero} (h : x.germ = y.germ) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact h

/-- Smart constructor for `DiffGermAtZero` from a representative `f : ℝ → ℝ`. -/
def DiffGermAtZero.ofFun (f : ℝ → ℝ) (hf : IsLocalDiffAtZero f) : DiffGermAtZero :=
  ⟨(f : Filter.Germ (𝓝 (0 : ℝ)) ℝ), ⟨f, rfl, hf⟩⟩

@[simp] theorem DiffGermAtZero.germ_ofFun (f : ℝ → ℝ) (hf : IsLocalDiffAtZero f) :
    (DiffGermAtZero.ofFun f hf).germ = (f : Filter.Germ (𝓝 (0 : ℝ)) ℝ) := by rw [ofFun]

private theorem germ_tendsto_zero {f : ℝ → ℝ} (hf : IsLocalDiffAtZero f) :
    Tendsto f (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by simpa [ContinuousAt, hf.1] using hf.2.1.continuousAt

private theorem diffGermAtZero_exists_rep (g : DiffGermAtZero) :
    ∃ f : ℝ → ℝ, ∃ hf : IsLocalDiffAtZero f, g = DiffGermAtZero.ofFun f hf :=
  let ⟨f, hfg, hf⟩ := g.isLocalDiff; ⟨f, hf, DiffGermAtZero.ext hfg.symm⟩

private theorem diffGermAtZero_ofFun_eq_iff (f g : ℝ → ℝ) (hf : IsLocalDiffAtZero f)
    (hg : IsLocalDiffAtZero g) :
    DiffGermAtZero.ofFun f hf = DiffGermAtZero.ofFun g hg ↔ f =ᶠ[𝓝 (0 : ℝ)] g := by
  rw [DiffGermAtZero.ext_iff, DiffGermAtZero.germ_ofFun, DiffGermAtZero.germ_ofFun, Germ.coe_eq]

private theorem germ_choose_eq (f : ℝ → ℝ) (hf : IsLocalDiffAtZero f) :
    (DiffGermAtZero.ofFun f hf).isLocalDiff.choose =ᶠ[𝓝 (0 : ℝ)] f := Germ.coe_eq.mp <| by
  simpa only [DiffGermAtZero.germ_ofFun] using
    (DiffGermAtZero.ofFun f hf).isLocalDiff.choose_spec.1

/-- Composition of `C¹` local diffeomorphism germs at `0`. -/
def DiffGermAtZero.mul (x y : DiffGermAtZero) : DiffGermAtZero :=
  DiffGermAtZero.ofFun (x.isLocalDiff.choose ∘ y.isLocalDiff.choose)
    (isLocalDiffAtZero_comp x.isLocalDiff.choose_spec.2 y.isLocalDiff.choose_spec.2)

/-- Identity `C¹` local diffeomorphism germ at `0`. -/
def DiffGermAtZero.one : DiffGermAtZero := DiffGermAtZero.ofFun id isLocalDiffAtZero_id

private def localDiffInv {f : ℝ → ℝ} (hf : IsLocalDiffAtZero f) : ℝ → ℝ :=
  HasStrictDerivAt.localInverse f (deriv f 0) 0 (hf.2.1.hasStrictDerivAt_deriv one_ne_zero) hf.2.2

private theorem isLocalDiffAtZero_localDiffInv {f : ℝ → ℝ} (hf : IsLocalDiffAtZero f) :
    IsLocalDiffAtZero (localDiffInv hf) := by
  have hs := hf.2.1.hasStrictDerivAt_deriv one_ne_zero
  have hf' := (hs.hasStrictFDerivAt_equiv hf.2.2).hasFDerivAt
  have h0 : localDiffInv hf (f 0) = 0 := hf.2.1.localInverse_apply_image hf' one_ne_zero
  have hcd : ContDiffAt ℝ 1 (localDiffInv hf) (f 0) := hf.2.1.to_localInverse hf' one_ne_zero
  have hder : HasDerivAt (localDiffInv hf) (deriv f 0)⁻¹ (f 0) :=
    (hs.to_localInverse hf.2.2).hasDerivAt
  rw [hf.1] at h0 hcd hder; exact ⟨h0, hcd, by rw [hder.deriv]; exact inv_ne_zero hf.2.2⟩

/-- Inverse of a `C¹` local diffeomorphism germ at `0`. -/
def DiffGermAtZero.inv (x : DiffGermAtZero) : DiffGermAtZero :=
  DiffGermAtZero.ofFun (localDiffInv x.isLocalDiff.choose_spec.2)
    (isLocalDiffAtZero_localDiffInv x.isLocalDiff.choose_spec.2)

private theorem diffGerm_mul_ofFun (f g : ℝ → ℝ) (hf : IsLocalDiffAtZero f)
    (hg : IsLocalDiffAtZero g) (hfg : IsLocalDiffAtZero (f ∘ g)) :
    DiffGermAtZero.mul (DiffGermAtZero.ofFun f hf) (DiffGermAtZero.ofFun g hg) =
      DiffGermAtZero.ofFun (f ∘ g) hfg :=
  (diffGermAtZero_ofFun_eq_iff _ _ _ _).mpr <|
    ((germ_tendsto_zero (DiffGermAtZero.ofFun g hg).isLocalDiff.choose_spec.2).eventually
      (germ_choose_eq f hf)).mp ((germ_choose_eq g hg).mono fun _ hgt hft ↦ by
        dsimp only [Function.comp_apply]; rw [hft, hgt])

private theorem localDiffInv_left_inv {f : ℝ → ℝ} (hf : IsLocalDiffAtZero f) :
    DiffGermAtZero.mul (DiffGermAtZero.ofFun (localDiffInv hf) (isLocalDiffAtZero_localDiffInv hf))
      (DiffGermAtZero.ofFun f hf) = DiffGermAtZero.one := by
  rw [diffGerm_mul_ofFun _ _ (isLocalDiffAtZero_localDiffInv hf) hf
    (isLocalDiffAtZero_comp (isLocalDiffAtZero_localDiffInv hf) hf)]
  exact (diffGermAtZero_ofFun_eq_iff _ _ _ _).mpr <|
    (hf.2.1.hasStrictDerivAt_deriv one_ne_zero).eventually_left_inverse hf.2.2

instance : Group DiffGermAtZero where
  mul := DiffGermAtZero.mul; one := DiffGermAtZero.one; inv := DiffGermAtZero.inv
  mul_assoc a b c := by
    obtain ⟨f, hf, rfl⟩ := diffGermAtZero_exists_rep a
    obtain ⟨g, hg, rfl⟩ := diffGermAtZero_exists_rep b
    obtain ⟨h, hh, rfl⟩ := diffGermAtZero_exists_rep c
    change DiffGermAtZero.mul (DiffGermAtZero.mul _ _) _ =
      DiffGermAtZero.mul _ (DiffGermAtZero.mul _ _)
    rw [diffGerm_mul_ofFun f g hf hg (isLocalDiffAtZero_comp hf hg),
      diffGerm_mul_ofFun (f ∘ g) h _ hh (isLocalDiffAtZero_comp (isLocalDiffAtZero_comp hf hg) hh),
      diffGerm_mul_ofFun g h hg hh (isLocalDiffAtZero_comp hg hh),
      diffGerm_mul_ofFun f (g ∘ h) hf _ (isLocalDiffAtZero_comp hf (isLocalDiffAtZero_comp hg hh))]
    rfl
  one_mul a := by
    obtain ⟨f, hf, rfl⟩ := diffGermAtZero_exists_rep a
    exact diffGerm_mul_ofFun id f isLocalDiffAtZero_id hf hf
  mul_one a := by
    obtain ⟨f, hf, rfl⟩ := diffGermAtZero_exists_rep a
    exact diffGerm_mul_ofFun f id hf isLocalDiffAtZero_id hf
  inv_mul_cancel a := by
    have ha : a = DiffGermAtZero.ofFun a.isLocalDiff.choose a.isLocalDiff.choose_spec.2 :=
      DiffGermAtZero.ext a.isLocalDiff.choose_spec.1.symm
    change DiffGermAtZero.mul (DiffGermAtZero.ofFun (localDiffInv a.isLocalDiff.choose_spec.2)
      (isLocalDiffAtZero_localDiffInv a.isLocalDiff.choose_spec.2)) a = DiffGermAtZero.one
    conv_lhs => arg 2; rw [ha]
    exact localDiffInv_left_inv a.isLocalDiff.choose_spec.2

@[simp] theorem DiffGermAtZero.one_germ :
    (1 : DiffGermAtZero).germ = ((id : ℝ → ℝ) : Filter.Germ (𝓝 (0 : ℝ)) ℝ) := by
  change DiffGermAtZero.one.germ = _; rw [DiffGermAtZero.one, DiffGermAtZero.germ_ofFun]

theorem DiffGermAtZero.ofFun_mul (f g : ℝ → ℝ) (hf : IsLocalDiffAtZero f)
    (hg : IsLocalDiffAtZero g) (hfg : IsLocalDiffAtZero (f ∘ g)) :
    DiffGermAtZero.ofFun f hf * DiffGermAtZero.ofFun g hg = DiffGermAtZero.ofFun (f ∘ g) hfg :=
  diffGerm_mul_ofFun f g hf hg hfg

private theorem diffGerm_ofFun_eq_one_iff (f : ℝ → ℝ) (hf : IsLocalDiffAtZero f) :
    DiffGermAtZero.ofFun f hf = 1 ↔ f =ᶠ[𝓝 (0 : ℝ)] id := by
  rw [DiffGermAtZero.ext_iff, DiffGermAtZero.germ_ofFun, DiffGermAtZero.one_germ, Germ.coe_eq]

private theorem diffGermAtZero_pow_ofFun (f : ℝ → ℝ) (hf : IsLocalDiffAtZero f) (n : ℕ) :
    (DiffGermAtZero.ofFun f hf) ^ n = DiffGermAtZero.ofFun (f^[n]) (Nat.rec isLocalDiffAtZero_id
      (fun _ ih ↦ by rw [Function.iterate_succ']; exact isLocalDiffAtZero_comp hf ih) n) := by
  have h_it (k : ℕ) : IsLocalDiffAtZero (f^[k]) := Nat.rec isLocalDiffAtZero_id
    (fun _ ih ↦ by rw [Function.iterate_succ']; exact isLocalDiffAtZero_comp hf ih) k
  induction n with
  | zero =>
    rw [pow_zero]
    exact DiffGermAtZero.ext (DiffGermAtZero.one_germ.trans (DiffGermAtZero.germ_ofFun _ _).symm)
  | succ k ih =>
    rw [pow_succ', ih, DiffGermAtZero.ofFun_mul f (f^[k]) hf (h_it k)
      (isLocalDiffAtZero_comp hf (h_it k))]
    exact DiffGermAtZero.ext (by simp only [DiffGermAtZero.germ_ofFun, Function.iterate_succ'])

/-- **Linear holonomy derivative homomorphism** `DiffGermAtZero →* ℝˣ`, `[f] ↦ (f'(0))ˣ`. -/
def linearDerivativeHom : DiffGermAtZero →* ℝˣ where
  toFun x := Units.mk0 (deriv x.isLocalDiff.choose 0) x.isLocalDiff.choose_spec.2.2.2
  map_one' := Units.ext <| by
    have h : (1 : DiffGermAtZero).isLocalDiff.choose =ᶠ[𝓝 (0 : ℝ)] id := Germ.coe_eq.mp
      ((1 : DiffGermAtZero).isLocalDiff.choose_spec.1.trans DiffGermAtZero.one_germ)
    change deriv _ 0 = 1; rw [h.deriv_eq]; simp
  map_mul' a b := Units.ext <| by
    obtain ⟨f, hf, rfl⟩ := diffGermAtZero_exists_rep a
    obtain ⟨g, hg, rfl⟩ := diffGermAtZero_exists_rep b
    have hmul : (DiffGermAtZero.ofFun f hf * DiffGermAtZero.ofFun g hg).isLocalDiff.choose =ᶠ[𝓝 0]
        f ∘ g := Germ.coe_eq.mp <|
      (DiffGermAtZero.ofFun f hf * DiffGermAtZero.ofFun g hg).isLocalDiff.choose_spec.1.trans <| by
        rw [DiffGermAtZero.ofFun_mul f g hf hg (isLocalDiffAtZero_comp hf hg),
          DiffGermAtZero.germ_ofFun]
    have hfd : DifferentiableAt ℝ f (g 0) := by rw [hg.1]; exact hf.2.1.differentiableAt one_ne_zero
    change deriv _ 0 = deriv _ 0 * deriv _ 0
    rw [hmul.deriv_eq, (germ_choose_eq f hf).deriv_eq, (germ_choose_eq g hg).deriv_eq,
      deriv_comp 0 hfd (hg.2.1.differentiableAt one_ne_zero), hg.1]

@[simp] theorem linearDerivativeHom_ofFun (f : ℝ → ℝ) (hf : IsLocalDiffAtZero f) :
    (linearDerivativeHom (DiffGermAtZero.ofFun f hf) : ℝ) = deriv f 0 :=
  (germ_choose_eq f hf).deriv_eq

/-- **Subgroup of orientation-preserving `C¹` local diffeomorphism germs** (`f'(0) > 0`). -/
def DiffGermAtZeroPos : Subgroup DiffGermAtZero where
  carrier := {g : DiffGermAtZero | 0 < (linearDerivativeHom g : ℝ)}
  one_mem' := by simp
  mul_mem' ha hb := by
    change 0 < (linearDerivativeHom (_ * _) : ℝ); rw [map_mul, Units.val_mul]; exact mul_pos ha hb
  inv_mem' ha := by
    change 0 < (linearDerivativeHom _⁻¹ : ℝ); rw [map_inv, Units.val_inv_eq_inv_val]
    exact inv_pos.mpr ha

@[simp] theorem mem_diffGermAtZeroPos_iff (g : DiffGermAtZero) :
    g ∈ DiffGermAtZeroPos ↔ 0 < (linearDerivativeHom g : ℝ) := Iff.rfl

private theorem exists_Ioo_hasDerivAt_mem {f : ℝ → ℝ} (hf : ContDiffAt ℝ 1 f 0)
    {s : Set ℝ} (hs : s ∈ 𝓝 (deriv f 0)) :
    ∃ δ > 0, ∀ x ∈ Ioo (-δ) δ, HasDerivAt f (deriv f x) x ∧ deriv f x ∈ s := by
  obtain ⟨f', u, hu, hc, hd⟩ := contDiffAt_one_iff.mp hf
  have hs' : s ∈ 𝓝 (f' 0 1) := by rwa [(hd 0 (mem_of_mem_nhds hu)).hasDerivAt.deriv.symm]
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), f' x 1 ∈ s :=
    (((hc 0 (mem_of_mem_nhds hu)).clm_apply continuousWithinAt_const).continuousAt hu).eventually
      hs'
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hu hev)
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hsub
  exact ⟨δ, hδ, fun x hx ↦ let h := (hd x (hsub hx).1).hasDerivAt
    ⟨h.deriv ▸ h, h.deriv ▸ (hsub hx).2⟩⟩

/-- **Finite-Order Orientation-Preserving Germ Theorem**: every torsion element in
`DiffGermAtZeroPos` is the identity germ `1`. -/
theorem torsion_diffGermAtZeroPos_eq_one {g : DiffGermAtZero} (hg_pos : g ∈ DiffGermAtZeroPos)
    {n : ℕ} (hn : 0 < n) (hgn : g ^ n = 1) : g = 1 := by
  obtain ⟨f, hf, rfl⟩ := diffGermAtZero_exists_rep g
  rw [mem_diffGermAtZeroPos_iff, linearDerivativeHom_ofFun] at hg_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_Ioo_hasDerivAt_mem hf.2.1 (Ioi_mem_nhds hg_pos)
  have hmono : StrictMonoOn f (Ioo (-δ) δ) := strictMonoOn_of_deriv_pos (convex_Ioo (-δ) δ)
    (fun x hx ↦ (hδ x hx).1.differentiableAt.continuousAt.continuousWithinAt)
    (fun x hx ↦ (hδ x (interior_subset hx)).2)
  have hfn_eq : (f^[n]) =ᶠ[𝓝 (0 : ℝ)] id := by
    rw [diffGermAtZero_pow_ofFun, diffGerm_ofFun_eq_one_iff] at hgn; exact hgn
  have hcont_it (k : ℕ) : ContinuousAt (f^[k]) 0 := Nat.rec continuousAt_id
    (fun j ih ↦ by rw [Function.iterate_succ']; exact ((Function.iterate_fixed hf.1 j).symm ▸
      hf.2.1.continuousAt).comp ih) k
  have hstay : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ k : Fin (n + 1), f^[k.1] x ∈ Ioo (-δ) δ :=
    eventually_all.mpr fun k ↦ (hcont_it k.1).preimage_mem_nhds
      (by rw [Function.iterate_fixed hf.1 k.1]; exact Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos)
  rw [diffGerm_ofFun_eq_one_iff]; filter_upwards [hfn_eq, hstay] with x hfnx hstay_x; by_contra hne
  have horbit (R : ℝ → ℝ → Prop)
      (hR : ∀ a ∈ Ioo (-δ) δ, ∀ b ∈ Ioo (-δ) δ, R a b → R (f a) (f b))
      (htrans : ∀ a b c, R a b → R b c → R a c) (hirr : ∀ a, ¬ R a a) (h0 : R x (f x)) : False := by
    have hstep (k : ℕ) (hk : k < n) : R (f^[k] x) (f^[k + 1] x) := Nat.rec (fun _ ↦ h0)
      (fun j ih hj ↦ by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hR _ (hstay_x ⟨j, by omega⟩) _ (hstay_x ⟨j + 1, by omega⟩) (ih (by omega))) k hk
    have hall (m : ℕ) (hm : m ≤ n) (hm0 : 0 < m) : R x (f^[m] x) :=
      Nat.rec (fun _ h ↦ absurd h (Nat.not_lt_zero _))
        (fun j ih hm' _ ↦ (Nat.eq_zero_or_pos j).elim (fun h ↦ h ▸ hstep 0 hn) fun hj ↦
          htrans _ _ _ (ih (by omega) hj) (hstep j (by omega))) m hm hm0
    exact hirr x (by simpa only [hfnx, id_eq] using hall n le_rfl hn)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact horbit (· > ·) (fun _ ha _ hb h ↦ hmono hb ha h) (fun _ _ _ h1 h2 ↦ lt_trans h2 h1)
      lt_irrefl hlt
  · exact horbit (· < ·) (fun _ ha _ hb h ↦ hmono ha hb h) (fun _ _ _ ↦ lt_trans) lt_irrefl hlt

/-- Every finite subgroup `H : Subgroup DiffGermAtZero` has cardinality at most `2`. -/
theorem card_le_two_of_finite_subgroup_diffGermAtZero
    (H : Subgroup DiffGermAtZero) [Finite H] : Nat.card H ≤ 2 := by
  let signMap : H → Bool := fun h ↦ decide (0 < (linearDerivativeHom h.1 : ℝ))
  have hinj : Function.Injective signMap := fun h₁ h₂ heq ↦ by
    have hpos : (h₁ * h₂⁻¹).1 ∈ DiffGermAtZeroPos := by
      rw [mem_diffGermAtZeroPos_iff, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv,
        Units.val_mul, Units.val_inv_eq_inv_val]
      by_cases h1 : 0 < (linearDerivativeHom h₁.1 : ℝ)
      · exact mul_pos h1 (inv_pos.mpr <| of_decide_eq_true <| by
          simpa only [signMap, h1, decide_true, eq_comm] using heq)
      · exact mul_pos_of_neg_of_neg
          (lt_of_le_of_ne (not_lt.mp h1) (linearDerivativeHom h₁.1).ne_zero)
          (inv_neg''.mpr (lt_of_le_of_ne (not_lt.mp (of_decide_eq_false <| by
            simpa only [signMap, h1, decide_false, eq_comm] using heq))
            (linearDerivativeHom h₂.1).ne_zero))
    exact mul_inv_eq_one.mp <| Subtype.ext <| torsion_diffGermAtZeroPos_eq_one hpos
      (orderOf_pos (h₁ * h₂⁻¹)) (by rw [← Subgroup.coe_pow, pow_orderOf_eq_one]; rfl)
  simpa using Nat.card_le_card_of_injective signMap hinj

/-- **Reeb Stability Theorem (Finite Transverse Holonomy)**:
1. Every homomorphism `ρ : G →* DiffGermAtZeroPos` from a finite group `G` is trivial.
2. Every finite subgroup `H ≤ DiffGermAtZero` satisfies `Nat.card H ≤ 2` and admits arbitrarily
   small `H`-invariant open neighborhoods of `0` on which chosen representatives act compatibly
   and injectively. -/
theorem reebStability_finiteHolonomy :
    (∀ (G : Type*) [Group G] [Finite G] (ρ : G →* DiffGermAtZeroPos), ρ = 1) ∧
    (∀ (H : Subgroup DiffGermAtZero) [Finite H]
      (rep : H → (ℝ → ℝ)), (∀ h : H, ∃ hf : IsLocalDiffAtZero (rep h),
        (h : DiffGermAtZero) = DiffGermAtZero.ofFun (rep h) hf) →
      Nat.card H ≤ 2 ∧
      ∀ ε > 0, ∃ U : Set ℝ, IsOpen U ∧ (0 : ℝ) ∈ U ∧ U ⊆ Set.Ioo (-ε) ε ∧
        (∀ h : H, Set.MapsTo (rep h) U U) ∧
        (∀ h₁ h₂ : H, Set.EqOn (rep (h₁ * h₂)) (rep h₁ ∘ rep h₂) U) ∧
        (∀ h : H, Set.InjOn (rep h) U) ∧ (∀ h : H, rep h 0 = 0)) := by
  refine ⟨fun G _ _ ρ ↦ MonoidHom.ext fun g ↦ Subtype.ext <|
    torsion_diffGermAtZeroPos_eq_one (ρ g).2 (orderOf_pos g)
      (by have h : ρ g ^ orderOf g = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
          rw [← Subgroup.coe_pow, h]; rfl), fun H _ rep hrep ↦
    ⟨card_le_two_of_finite_subgroup_diffGermAtZero H, fun ε hε ↦ ?_⟩⟩
  have h_agree (h₁ h₂ : H) : ∀ᶠ x in 𝓝 (0 : ℝ), rep (h₁ * h₂) x = rep h₁ (rep h₂ x) := by
    obtain ⟨hf₁, hh₁⟩ := hrep h₁; obtain ⟨hf₂, hh₂⟩ := hrep h₂
    obtain ⟨hf₁₂, hh₁₂⟩ := hrep (h₁ * h₂)
    exact (diffGermAtZero_ofFun_eq_iff _ _ hf₁₂ (isLocalDiffAtZero_comp hf₁ hf₂)).mp <| by
      rw [← hh₁₂, Subgroup.coe_mul, hh₁, hh₂, DiffGermAtZero.ofFun_mul]
  have hcont (h : H) : ∃ V : Set ℝ, V ∈ 𝓝 (0 : ℝ) ∧ ContinuousOn (rep h) V :=
    let ⟨hf, _⟩ := hrep h; let ⟨V, hV, hcd⟩ := hf.2.1.contDiffOn (m := 1) le_rfl (by simp)
    ⟨V, hV, hcd.continuousOn⟩
  choose V hV_nhds hV_cont using hcont
  obtain ⟨η₀, hη₀_pos, hη₀_sub⟩ := Metric.mem_nhds_iff.mp <|
    (eventually_all.mpr fun h₁ ↦ eventually_all.mpr (h_agree h₁)).and
      (((let ⟨hf1, hh1⟩ := hrep 1; (diffGerm_ofFun_eq_one_iff _ hf1).mp (by rw [← hh1]; rfl))).and
        (eventually_all.mpr hV_nhds))
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hη₀_sub
  let δ₁ := min ε η₀; have hδ₁_pos : 0 < δ₁ := lt_min hε hη₀_pos; let J := Ioo (-δ₁) δ₁
  have hJ_η₀ : J ⊆ Ioo (-η₀) η₀ := Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  let U : Set ℝ := ⋂ h : H, J ∩ (rep h) ⁻¹' J
  have hU_J : U ⊆ J := fun _ hx ↦ (mem_iInter.mp hx 1).1
  refine ⟨U, isOpen_iInter_of_finite fun h ↦
      ((hV_cont h).mono fun x hx ↦ (hη₀_sub (hJ_η₀ hx)).2.2 h).isOpen_inter_preimage
        isOpen_Ioo isOpen_Ioo,
    mem_iInter.mpr fun h ↦ ⟨⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩, by
      rw [mem_preimage, (hrep h).1.1]; exact ⟨neg_lt_zero.mpr hδ₁_pos, hδ₁_pos⟩⟩,
    hU_J.trans (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)),
    fun g x hx ↦ mem_iInter.mpr fun h ↦ ⟨(mem_iInter.mp hx g).2, by
      rw [mem_preimage, ← (hη₀_sub (hJ_η₀ (hU_J hx))).1 h g]; exact (mem_iInter.mp hx (h * g)).2⟩,
    fun h₁ h₂ x hx ↦ (hη₀_sub (hJ_η₀ (hU_J hx))).1 h₁ h₂, fun h x hx y hy hxy ↦ ?_,
    fun h ↦ (hrep h).1.1⟩
  have hinv (z : ℝ) (hz : z ∈ U) : rep h⁻¹ (rep h z) = z := by
    have hrel := hη₀_sub (hJ_η₀ (hU_J hz)); rw [← hrel.1 h⁻¹ h, inv_mul_cancel, hrel.2.1]; rfl
  rw [← hinv x hx, ← hinv y hy, hxy]

private theorem norm_sub_self_le_of_deriv_eq_one {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 1 f 0) (hf1 : deriv f 0 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ Ioo (-δ) δ, ∀ b ∈ Ioo (-δ) δ, |(f a - a) - (f b - b)| ≤ ε * |a - b| := by
  let h := f - id
  have hh0 : deriv h 0 = 0 := ((hf.differentiableAt one_ne_zero).hasDerivAt.sub
    (hasDerivAt_id 0)).deriv.trans (by rw [hf1, sub_self])
  obtain ⟨δ, hδ, hsub⟩ := exists_Ioo_hasDerivAt_mem (hf.sub contDiffAt_id)
    (show Ioo (-ε) ε ∈ 𝓝 (deriv h 0) by rw [hh0]; exact Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)
  refine ⟨δ, hδ, fun a ha b hb ↦ ?_⟩
  simpa only [Real.norm_eq_abs, h, Pi.sub_apply, id_eq] using
    Convex.norm_image_sub_le_of_norm_deriv_le (s := Ioo (-δ) δ) (f := h) (C := ε)
      (fun x hx ↦ (hsub x hx).1.differentiableAt)
      (fun x hx ↦ by rw [Real.norm_eq_abs, abs_le]; exact ⟨(hsub x hx).2.1.le, (hsub x hx).2.2.le⟩)
      (convex_Ioo (-δ) δ) hb ha

/-- **Thurston's `C¹` Stability Theorem**: if `G` is finitely generated and admits no nontrivial
homomorphism `G →* Multiplicative ℝ`, then every `ρ : G →* DiffGermAtZeroPos` is trivial. -/
theorem thurstonStability_trivial_of_fg_hom_trivial (G : Type*) [Group G] [Group.FG G]
    (hH1 : ∀ ψ : G →* Multiplicative ℝ, ψ = 1) (ρ : G →* DiffGermAtZeroPos) : ρ = 1 := by
  have hderiv_one (g : G) : (linearDerivativeHom (ρ g).1 : ℝ) = 1 := by
    let ψ : G →* Multiplicative ℝ :=
      { toFun := fun x ↦ Multiplicative.ofAdd (Real.log (linearDerivativeHom (ρ x).1 : ℝ))
        map_one' := by simp
        map_mul' := fun g₁ g₂ ↦ by
          simp only [map_mul, Subgroup.coe_mul, Units.val_mul]
          rw [Real.log_mul (ρ g₁).2.ne' (ρ g₂).2.ne']; rfl }
    have hg := DFunLike.congr_fun (hH1 ψ) g
    change Multiplicative.ofAdd (Real.log (linearDerivativeHom (ρ g).1 : ℝ)) = 1 at hg
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, Real.log_eq_zero] at hg
    have hpos : 0 < (linearDerivativeHom (ρ g).1 : ℝ) := (ρ g).2
    rcases hg with h | h | h <;> linarith
  obtain ⟨S, hS⟩ := Group.exists_of_isMulFG (G := G)
  have h_all_one : ∀ g ∈ S, (ρ g).1 = 1 := by
    by_contra hne; push Not at hne; obtain ⟨g₀, hg₀S, hg₀_ne⟩ := hne
    choose repG hrepG_diff hrepG_eq using fun g : G ↦ diffGermAtZero_exists_rep (ρ g).1
    have hrepG_deriv (g : G) : deriv (repG g) 0 = 1 := by
      have h1 := hderiv_one g; rwa [hrepG_eq g, linearDerivativeHom_ofFun] at h1
    have hnot_eq : ¬ (repG g₀ =ᶠ[𝓝 (0 : ℝ)] id) := fun heq ↦
      hg₀_ne (by rw [hrepG_eq g₀, diffGerm_ofFun_eq_one_iff]; exact heq)
    rw [eventuallyEq_iff_exists_mem] at hnot_eq
    simp only [EqOn, not_exists, not_and, not_forall] at hnot_eq
    choose x hx_ball hx_ne_fix using fun n : ℕ ↦
      hnot_eq (Metric.ball (0 : ℝ) (1 / ((n : ℝ) + 1))) (Metric.ball_mem_nhds 0 (by positivity))
    have hS_ne : S.Nonempty := ⟨g₀, hg₀S⟩; let disp (n : ℕ) (s : S) := |repG s.1 (x n) - x n|
    let M (n : ℕ) : ℝ := Finset.sup' S.attach (Finset.attach_nonempty_iff.mpr hS_ne) (disp n)
    have hM_pos (n : ℕ) : 0 < M n := lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr (hx_ne_fix n)))
      (Finset.le_sup' (disp n) (Finset.mem_attach S ⟨g₀, hg₀S⟩))
    let q (g : G) (n : ℕ) : ℝ := (repG g (x n) - x n) / M n
    let U : Ultrafilter ℕ := Ultrafilter.of atTop
    have hx_U : Tendsto x U (𝓝 0) := (Metric.tendsto_atTop.mpr fun ε hε ↦
      let ⟨N, hN⟩ := exists_nat_one_div_lt hε
      ⟨N, fun n hn ↦ lt_trans (hx_ball n) (lt_of_le_of_lt (one_div_le_one_div_of_le
        (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)) hN)⟩).mono_left <|
      Ultrafilter.of_le _
    obtain ⟨c, _, hc_lim⟩ := (isCompact_univ_pi fun _ : S ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      |>.ultrafilter_le_nhds (U.map fun n s ↦ q s.1 n)
      (le_principal_iff.mpr (U.eventually_map.mpr (Eventually.of_forall fun n s _ ↦ by
        rw [mem_Icc, abs_le.symm, abs_div, abs_of_pos (hM_pos n)]
        exact div_le_one_of_le₀ (Finset.le_sup' (disp n) (Finset.mem_attach S s)) (hM_pos n).le)))
    have hs₀_ex : ∃ s₀ : S, |c s₀| = 1 := by
      choose s_max hs_max using fun n ↦
        Finset.exists_mem_eq_sup' (Finset.attach_nonempty_iff.mpr hS_ne) (disp n)
      have ⟨s₀, hs₀⟩ : ∃ s₀ : S, ∀ᶠ n in U, s_max n = s₀ := by
        by_contra hnot; push Not at hnot
        obtain ⟨n, hn⟩ := U.nonempty_of_mem (iInter_mem.mpr fun s : S ↦ hnot s)
        exact mem_iInter.mp hn (s_max n) rfl
      refine ⟨s₀, ?_⟩
      have hlim_s₀ : Tendsto (fun n ↦ |q s₀.1 n|) U (𝓝 |c s₀|) :=
        (continuous_abs.comp (continuous_apply s₀)).continuousAt.tendsto.comp hc_lim
      rw [tendsto_congr' (hs₀.mono fun n hn ↦ by
        simp only [q, abs_div, abs_of_pos (hM_pos n)]
        change disp n s₀ / M n = 1; rw [← hn, ← (hs_max n).2, div_self (hM_pos n).ne']),
        tendsto_const_nhds_iff] at hlim_s₀; exact hlim_s₀.symm
    have hbd_of_lim {g : G} {L : ℝ} (hL : Tendsto (q g) U (𝓝 L)) :
        ∀ᶠ n in U, |repG g (x n) - x n| / M n ≤ |L| + 1 :=
      ((continuous_abs.continuousAt.tendsto.comp hL).eventually
        (Iio_mem_nhds (lt_add_one |L|))).mono fun n hn ↦ by
          dsimp only [Function.comp_apply, q] at hn
          simpa only [abs_div, abs_of_pos (hM_pos n)] using hn.le
    have hdiff_zero (g : G) (a b : ℕ → ℝ) (B : ℝ) (hB : 0 < B) (ha : Tendsto a U (𝓝 0))
        (hb : Tendsto b U (𝓝 0)) (hbd : ∀ᶠ n in U, |a n - b n| / M n ≤ B) :
        Tendsto (fun n ↦ ((repG g (a n) - a n) - (repG g (b n) - b n)) / M n) U (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨δ, hδ_pos, hδ_mvt⟩ := norm_sub_self_le_of_deriv_eq_one
        (hrepG_diff g).2.1 (hrepG_deriv g) (show 0 < ε / (2 * B) by positivity)
      have hIoo := Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos
      filter_upwards [ha.eventually hIoo, hb.eventually hIoo, hbd] with n han hbn hbn_le
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hM_pos n)]
      have h1 := div_le_div_of_nonneg_right (hδ_mvt _ han _ hbn) (hM_pos n).le
      have h2 : ε / (2 * B) * (|a n - b n| / M n) ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_left hbn_le (by positivity)).trans_eq (by field_simp)
      rw [mul_div_assoc] at h1; exact lt_of_le_of_lt (h1.trans h2) (half_lt_self hε)
    have hmul_lim {g₁ g₂ : G} {L₁ L₂ : ℝ} (hL₁ : Tendsto (q g₁) U (𝓝 L₁))
        (hL₂ : Tendsto (q g₂) U (𝓝 L₂)) : Tendsto (q (g₁ * g₂)) U (𝓝 (L₁ + L₂)) := by
      have hcomp_eq : repG (g₁ * g₂) =ᶠ[𝓝 (0 : ℝ)] repG g₁ ∘ repG g₂ :=
        (diffGermAtZero_ofFun_eq_iff _ _ (hrepG_diff _)
          (isLocalDiffAtZero_comp (hrepG_diff g₁) (hrepG_diff g₂))).mp <| by
          rw [← hrepG_eq (g₁ * g₂), map_mul, Subgroup.coe_mul, hrepG_eq g₁, hrepG_eq g₂,
            DiffGermAtZero.ofFun_mul]
      have hsum := ((hdiff_zero g₁ (fun n ↦ repG g₂ (x n)) x (|L₂| + 1) (by positivity)
        ((germ_tendsto_zero (hrepG_diff g₂)).comp hx_U) hx_U (hbd_of_lim hL₂)).add hL₁).add hL₂
      rw [zero_add] at hsum; exact hsum.congr' ((hx_U.eventually hcomp_eq).mono fun n hn ↦ by
        simp only [q]; rw [hn, Function.comp_apply]; ring)
    have hone_lim : Tendsto (q 1) U (𝓝 0) := tendsto_const_nhds.congr' ((hx_U.eventually <|
      (diffGerm_ofFun_eq_one_iff _ (hrepG_diff 1)).mp (by rw [← hrepG_eq 1, map_one]; rfl)).mono
        fun _ hn ↦ by simp only [q, hn, id_eq, sub_self, zero_div])
    let H : Subgroup G :=
      { carrier := {g : G | ∃ L : ℝ, Tendsto (q g) U (𝓝 L)}
        one_mem' := ⟨0, hone_lim⟩
        mul_mem' := fun ⟨L₁, hL₁⟩ ⟨L₂, hL₂⟩ ↦ ⟨L₁ + L₂, hmul_lim hL₁ hL₂⟩
        inv_mem' := fun {g} ⟨L, hL⟩ ↦ ⟨-L, by
          let y (n : ℕ) : ℝ := repG g⁻¹ (x n)
          have hy_U := (germ_tendsto_zero (hrepG_diff g⁻¹)).comp hx_U
          have hright : repG g ∘ repG g⁻¹ =ᶠ[𝓝 (0 : ℝ)] id :=
            (diffGerm_ofFun_eq_one_iff _
              (isLocalDiffAtZero_comp (hrepG_diff g) (hrepG_diff g⁻¹))).mp <| by
              rw [← DiffGermAtZero.ofFun_mul _ _ (hrepG_diff g) (hrepG_diff g⁻¹), ← hrepG_eq g,
                ← hrepG_eq g⁻¹, ← Subgroup.coe_mul, ← map_mul, mul_inv_cancel, map_one]; rfl
          obtain ⟨δ, hδ_pos, hδ_mvt⟩ := norm_sub_self_le_of_deriv_eq_one
            (hrepG_diff g).2.1 (hrepG_deriv g) (by norm_num : (0 : ℝ) < 1 / 2)
          have hIoo := Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos
          have hbd_y : ∀ᶠ n in U, |y n - x n| / M n ≤ 2 * (|L| + 1) := by
            filter_upwards [hx_U.eventually hIoo, hy_U.eventually hIoo, hx_U.eventually hright,
              hbd_of_lim hL] with n hxn hyn hgy hbx
            have hm := hδ_mvt (y n) hyn (x n) hxn; rw [show repG g (y n) = x n from hgy] at hm
            have htri := abs_sub_abs_le_abs_sub (x n - y n) (repG g (x n) - x n)
            rw [abs_sub_comm (x n) (y n)] at htri
            exact (div_le_div_of_nonneg_right (show |y n - x n| ≤ 2 * |repG g (x n) - x n| by
              linarith) (hM_pos n).le).trans (by rw [mul_div_assoc]; linarith)
          have hneg := ((hdiff_zero g y x (2 * (|L| + 1)) (by positivity) hy_U hx_U hbd_y).neg.congr
            (f₂ := fun n ↦ -((repG g (y n) - y n) - (repG g (x n) - x n)) / M n)
            fun _ ↦ by ring).sub hL
          rw [neg_zero, zero_sub] at hneg
          exact hneg.congr' ((hx_U.eventually hright).mono fun n hn ↦ by
            simp only [q]; rw [show repG g (y n) = x n from hn]; ring)⟩ }
    choose φ hφ using fun g : G ↦ (hS ▸ (Subgroup.closure_le H).mpr fun s hs ↦
      ⟨c ⟨s, hs⟩, (continuous_apply (⟨s, hs⟩ : S)).continuousAt.tendsto.comp hc_lim⟩ : ⊤ ≤ H)
        (Subgroup.mem_top g)
    let ψ' : G →* Multiplicative ℝ :=
      ⟨⟨fun g ↦ Multiplicative.ofAdd (φ g),
          congrArg Multiplicative.ofAdd (tendsto_nhds_unique (hφ 1) hone_lim)⟩,
        fun g₁ g₂ ↦ congrArg Multiplicative.ofAdd
          (tendsto_nhds_unique (hφ (g₁ * g₂)) (hmul_lim (hφ g₁) (hφ g₂)))⟩
    obtain ⟨s₀, hs₀⟩ := hs₀_ex
    have hφs₀ : φ s₀.1 = 0 := Multiplicative.ofAdd.injective <| by
      simpa [ψ'] using DFunLike.congr_fun (hH1 ψ') s₀.1
    rw [← tendsto_nhds_unique (hφ s₀.1) ((continuous_apply s₀).continuousAt.tendsto.comp hc_lim),
      hφs₀, abs_zero] at hs₀; exact zero_ne_one hs₀
  exact MonoidHom.ext fun g ↦
    ((Subgroup.closure_le ρ.ker).mpr fun s hs ↦ Subtype.ext (h_all_one s hs))
      (hS.symm ▸ Subgroup.mem_top g)

private theorem mpullback_apply_one {E H M E' H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] (f : N → M) (hf : ContMDiff J I ∞ f)
    (α : SmoothForm I M ℝ 1) (y : N) (v : TangentSpace J y) :
    (mpullback f hf α).1 y ![v] = α.1 (f y) ![mfderiv J I f y v] := by
  rw [SmoothForm.coe_mpullback, mpullback_apply]; congr 1; exact fin1_eq _

/-- **Thurston's First-Cohomology Linear-Holonomy Criterion**:
for `dω = ω ∧ η` (`ω ≠ 0`) and leaf `i : N → M` (`i^* ω = 0`), `i^* η` is closed; any smooth loop
`γ` with nonzero period `∫_γ i^* η ≠ 0` yields `[i^* η] ≠ 0 ∈ H¹_dR(N)` and an infinite-order
linear holonomy germ with derivative `exp(-∫_γ i^* η) ≠ 1`. -/
theorem firstCohomology_nontrivial_linearHolonomy
    {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {θ η : SmoothForm I M ℝ 1} (hθ_ne : ∀ x : M, θ.1 x ≠ 0)
    (hFrob : mextDerivₗ I 1 θ = wedge θ η) (i : N → M) (hi : ContMDiff J I ∞ i)
    (hi_leaf : ∀ y : N, ∀ v : TangentSpace J y, (mpullback i hi θ).1 y ![v] = 0) :
    ∃ hclosed : mpullback i hi η ∈ closedForms J N 1,
      ∀ (γ : ℝ → N), ContMDiff 𝓘(ℝ, ℝ) J 1 γ → γ 0 = γ 1 →
        TauCeti.pathIntegral (mpullback i hi η).1 γ 0 1 ≠ 0 →
        deRhamCohomology.mk J 1 ⟨mpullback i hi η, hclosed⟩ ≠ 0 ∧
        let lam := Real.exp (-TauCeti.pathIntegral (mpullback i hi η).1 γ 0 1)
        lam ≠ 1 ∧ ∃ g : DiffGermAtZeroPos,
          (linearDerivativeHom g.1 : ℝ) = lam ∧ ∀ n : ℕ, 0 < n → g ^ n ≠ 1 := by
  have hclosed : mpullback i hi η ∈ closedForms J N 1 := by
    rw [mem_closedForms_iff_mextDerivₗ_eq_zero, SmoothForm.mextDerivₗ_mpullback]
    refine SmoothBundleForm.ext_eval₂ fun y v w ↦ ?_
    obtain ⟨u, hu⟩ := RoughForm.exists_apply_ne_zero (hθ_ne (i y))
    have h3 : (wedge θ (mextDerivₗ I 1 η)).1 (i y) ![u, mfderiv J I i y v, mfderiv J I i y w] =
        0 := by rw [mextDerivₗ_wedge_eq_zero_of_frob hFrob]; rfl
    have hv := hi_leaf y v; rw [mpullback_apply_one] at hv
    have hw := hi_leaf y w; rw [mpullback_apply_one] at hw
    rw [wedge_one_two_apply, hv, hw, zero_mul, sub_zero, zero_mul, add_zero, mul_eq_zero] at h3
    rw [SmoothBundleForm.eval₂_apply, SmoothForm.coe_mpullback, mpullback_apply,
      show (fun k ↦ mfderiv J I i y (![v, w] k)) = ![mfderiv J I i y v, mfderiv J I i y w] from
        funext fun k ↦ by fin_cases k <;> rfl, h3.resolve_left hu]
    simp [SmoothBundleForm.eval₂_apply]
  have hlam_ne1 {γ : ℝ → N} (hper : TauCeti.pathIntegral (mpullback i hi η).1 γ 0 1 ≠ 0) :
      Real.exp (-TauCeti.pathIntegral (mpullback i hi η).1 γ 0 1) ≠ 1 := fun h1 ↦ by
    rw [Real.exp_eq_one_iff, neg_eq_zero] at h1; exact hper h1
  refine ⟨hclosed, fun γ hγ hloop hper ↦ ⟨fun hz ↦ hper <|
    TauCeti.pathIntegral_eq_zero_of_mem_exactForms ((deRhamCohomology.mk_eq_zero_iff J 1 _).mp hz)
      hγ hloop, hlam_ne1 hper, ?_⟩⟩
  let lam := Real.exp (-TauCeti.pathIntegral (mpullback i hi η).1 γ 0 1)
  have hf_d : deriv (fun t : ℝ ↦ lam * t) 0 = lam := by simp
  have hf : IsLocalDiffAtZero (fun t : ℝ ↦ lam * t) := ⟨mul_zero lam,
    (contDiff_const.mul contDiff_id).contDiffAt, by rw [hf_d]; exact (Real.exp_pos _).ne'⟩
  let g : DiffGermAtZeroPos := ⟨DiffGermAtZero.ofFun (fun t ↦ lam * t) hf, by
    rw [mem_diffGermAtZeroPos_iff, linearDerivativeHom_ofFun, hf_d]; exact Real.exp_pos _⟩
  refine ⟨g, by rw [show g.1 = DiffGermAtZero.ofFun _ hf from rfl,
      linearDerivativeHom_ofFun, hf_d], fun n hn hgn ↦ hlam_ne1 hper ?_⟩
  have := congrArg (fun x : DiffGermAtZero ↦ (linearDerivativeHom x : ℝ))
    (torsion_diffGermAtZeroPos_eq_one g.2 hn (by rw [← Subgroup.coe_pow, hgn]; rfl))
  simpa only [g, linearDerivativeHom_ofFun, hf_d, map_one, Units.val_one] using this

/-- **Suspension Foliation Nontrivial Linear-Holonomy Witness**:
on `ℝ × AddCircle p` (`p > 0`, `c ≠ 0`), `ω = dx + c x dθ` satisfies `dω = ω ∧ (c dθ)` with leaf
`{0} × AddCircle p`, period `c p ≠ 0`, `[i^* (c dθ)] ≠ 0`, and holonomy `exp(-c p) ≠ 1`. -/
theorem suspensionLinearHolonomyWitness (p : ℝ) [Fact (0 < p)] (c : ℝ) (hc : c ≠ 0) :
    ∃ (θ η : SmoothForm (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × AddCircle p) ℝ 1) (_ : IsIntegrableOneForm θ)
      (_ : mextDerivₗ (𝓘(ℝ).prod 𝓘(ℝ)) 1 θ = wedge θ η)
      (hclosed : mpullback (fun t : AddCircle p ↦ ((0 : ℝ), t))
        (contMDiff_const.prodMk contMDiff_id) η ∈ closedForms 𝓘(ℝ) (AddCircle p) 1),
      let i : AddCircle p → ℝ × AddCircle p := fun t ↦ (0, t)
      let hi : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ i := contMDiff_const.prodMk contMDiff_id
      let γ : ℝ → AddCircle p := fun t ↦ ((p * t : ℝ) : AddCircle p)
      (∀ t v, (mpullback i hi θ).1 t ![v] = 0) ∧
      TauCeti.pathIntegral (mpullback i hi η).1 γ 0 1 = c * p ∧
      deRhamCohomology.mk 𝓘(ℝ) 1 ⟨mpullback i hi η, hclosed⟩ ≠ 0 ∧
      Real.exp (-TauCeti.pathIntegral (mpullback i hi η).1 γ 0 1) ≠ 1 := by
  let I := 𝓘(ℝ).prod 𝓘(ℝ); let xFn : C^∞⟮I, ℝ × AddCircle p; ℝ⟯ := ⟨Prod.fst, contMDiff_fst⟩
  let dx := mextDerivₗ I 0 (ofFunction xFn)
  let dθ : SmoothForm I (ℝ × AddCircle p) ℝ 1 :=
    mpullback Prod.snd contMDiff_snd (AddCircle.timeForm p)
  let cxFn : C^∞⟮I, ℝ × AddCircle p; ℝ⟯ := ⟨fun q ↦ c * q.1, contMDiff_const.mul contMDiff_fst⟩
  let θ := dx + funSMulₗ cxFn dθ; let η := c • dθ
  have hdx (q : ℝ × AddCircle p) (v : TangentSpace I q) : dx.1 q ![v] = v.1 := by
    rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply]
    change mfderiv I 𝓘(ℝ) Prod.fst q v = v.1; rw [mfderiv_fst]; rfl
  have hdθ (q : ℝ × AddCircle p) (v : TangentSpace I q) : dθ.1 q ![v] = v.2 := by
    rw [mpullback_apply_one, AddCircle.timeForm_apply]
    change mfderiv I 𝓘(ℝ) Prod.snd q v = v.2; rw [mfderiv_snd]; rfl
  have hddθ : mextDerivₗ I 1 dθ = 0 := by
    rw [SmoothForm.mextDerivₗ_mpullback, (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero
      (AddCircle.timeForm p)).mp (AddCircle.isClosed_timeForm p), map_zero]
  have hdcx : mextDerivₗ I 0 (ofFunction cxFn) = c • dx := by
    rw [← map_smul]; congr 1; exact Subtype.ext <| by
      rw [SmoothForm.coe_ofFunction, Submodule.coe_smul, SmoothForm.coe_ofFunction]; ext q v
      simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        TauCeti.RoughForm.ofFunction_apply]; rfl
  have hFrob : mextDerivₗ I 1 θ = wedge θ η := by
    rw [show θ = dx + funSMulₗ cxFn dθ from rfl, map_add, mextDerivₗ_twice_zero, zero_add,
      mextDerivₗ_funSMul_one' cxFn dθ, hddθ, map_zero, add_zero, hdcx, show η = c • dθ from rfl,
      map_add, LinearMap.add_apply, smoothForm_wedge_funSMul_left, map_smul (wedge dθ),
      smoothForm_wedge_self_one, smul_zero, map_zero, add_zero, map_smul, LinearMap.smul_apply,
      map_smul]
  have hθ_ne : ∀ q : ℝ × AddCircle p, θ.1 q ≠ 0 := fun q h0 ↦ by
    let v₁ : TangentSpace I q := (1, 0)
    have hθ1 : θ.1 q ![v₁] = 1 := by
      simp only [θ, Submodule.coe_add, Pi.add_apply, SmoothForm.coe_funSMulₗ,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        hdx q v₁, hdθ q v₁]; change (1 : ℝ) + _ * (0 : ℝ) = 1; ring
    exact one_ne_zero (hθ1.symm.trans (by rw [h0]; rfl))
  let i : AddCircle p → ℝ × AddCircle p := fun t ↦ (0, t)
  have hi : ContMDiff 𝓘(ℝ) I ∞ i := contMDiff_const.prodMk contMDiff_id
  have hmf_i (t : AddCircle p) (v : TangentSpace 𝓘(ℝ) t) : mfderiv 𝓘(ℝ) I i t v = (0, v) := by
    have h := mfderiv_prodMk (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (I'' := 𝓘(ℝ))
      ((contMDiffAt_const (n := 1) (c := (0 : ℝ))).mdifferentiableAt one_ne_zero)
      ((contMDiffAt_id (n := 1)).mdifferentiableAt one_ne_zero) (x := t)
    change mfderiv 𝓘(ℝ) I (fun s ↦ (0, id s)) t v = (0, v); rw [h, mfderiv_const, mfderiv_id]; rfl
  have hi_leaf : ∀ t v, (mpullback i hi θ).1 t ![v] = 0 := fun t v ↦ by
    rw [mpullback_apply_one]; simp only [θ, Submodule.coe_add, Pi.add_apply,
      SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [hdx, hmf_i]; change (0 : ℝ) + (c * (0 : ℝ)) * _ = 0; ring
  obtain ⟨hclosed, hcrit⟩ := firstCohomology_nontrivial_linearHolonomy hθ_ne hFrob i hi hi_leaf
  let γ : ℝ → AddCircle p := fun t ↦ ((p * t : ℝ) : AddCircle p)
  have hpull_η : mpullback i hi η = c • AddCircle.timeForm p := Subtype.ext <| funext fun t ↦
    ContinuousAlternatingMap.ext fun v ↦ by
      rw [fin1_eq v, mpullback_apply_one]; simp only [η, Submodule.coe_smul, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, AddCircle.timeForm_apply]
      rw [hdθ, hmf_i]; rfl
  have hper_val : TauCeti.pathIntegral (mpullback i hi η).1 γ 0 1 = c * p := by
    rw [hpull_η, Submodule.coe_smul, TauCeti.pathIntegral_smul, smul_eq_mul]
    have hcomp := TauCeti.pathIntegral_comp_mul_add ((AddCircle.timeForm p).isSmoothForm.of_le
      bot_le) (AddCircle.contMDiff_coe (p := p) 1) p 0 0 1
    simp only [add_zero, mul_zero, mul_one] at hcomp
    rw [show γ = fun t ↦ ((p * t : ℝ) : AddCircle p) from rfl, hcomp,
      AddCircle.pathIntegral_timeForm_coe, sub_zero]
  obtain ⟨hcoh_ne, hlam_ne, _⟩ := hcrit γ
    ((AddCircle.contMDiff_coe (p := p) 1).comp (contMDiff_const.mul contMDiff_id))
    (by simp only [γ, mul_zero, mul_one, QuotientAddGroup.mk_zero, AddCircle.coe_period])
    (by rw [hper_val]; exact mul_ne_zero hc (Fact.out : (0 : ℝ) < p).ne')
  exact ⟨θ, η, ⟨hθ_ne, hFrob ▸ smoothForm_wedge_self_mid_one θ η⟩, hFrob, hclosed, hi_leaf,
    hper_val, hcoh_ne, hlam_ne⟩
end GerminalHolonomyAndStability
end LowDimTopology.ContactFoliationJSJ
